-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0179
import OAI.Fused.W0141
import OAI.Fused.W0128
import OAI.Fused.W0066
import OAI.Fused.W0185
import OAI.Fused.W0180
import OAI.Fused.W0183
import OAI.Fused.W0167
import OAI.Fused.W0161
import OAI.Fused.W0076

-- SOURCE OAI.Computability.BorderVNP.DiagonalDeployedJointClock
section
/-! # The original supported native team clocks on the deployed signed site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BigOperators

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r rw pinWidth pc a link ec axes d : ℕ}
    (reader : ChosenReader chart (R+1) r rw rw rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
local notation "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)

variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (L : Routing.WireLayout (R+1) r link) {reserve o field : ℕ}
    (t : Table (Fin reserve ⊕ Fin 0) o field) (task : SignedTaskArena.Layout) (exteriorBudget : ℕ)

local notation "tiles" => GridHosts.tileCount axes d
local notation "capacity" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "desc" => seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget capacity)
local notation3 (prettyPrint := false) "A₀" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local notation "dir" => freeDirectory R r (StartupArena.literal A₀) link tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) desc
local notation "gap" => 7*(Directory.Layout.candidates dir)
local notation "fresh" => StartupArena.next A₀+gap
local notation "origin" => Allocation.dest fresh reserve (Table.size t) o field
local notation "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth rw (paid.Entry ⊕ ι))
local notation "guesses" => Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
  (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
local notation3 (prettyPrint := false) "ordinary" => SignedTaskArena.withOrdinary S (fun _ => task) A₀
  (fun _ => origin) (fun _ => 0) (fun _ => query) (fun _ => guesses) (fun _ => reader.gates)
local notation3 (prettyPrint := false) "routed" => routingExtension (signedBudgetWords rw exteriorBudget)
  dir origin task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "places" u => reader.frozenTaskPlacement task A₀ u routed
local notation3 (prettyPrint := false) "pinned" u => CubeHeaderInstall.pinFields (places u).extension
  (Allocation.stop fresh reserve (Table.size t) o field rw) task.cube.header.d (task.cube.n+1)
  (task.cube.h*task.cube.b) task.cube.header.blocks reserve
  (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
local notation "first" => freeStartWith physical r 32 64 rw (k+1)


open RoutingISA.Evaluator JointHeader BorderVNP.Cube RoutingISA.CompactMachine

local notation3 (prettyPrint := false) "actual" => reader.deployedFrozenSites physical P S fit W pos sites edges ports copies bundles
  headerFactor L t task exteriorBudget
local notation3 (prettyPrint := false) "sewn" => SewnTape.wiring (regs:=64) (w:=rw) (ec:=ec) (width:=rw+1) physical fit
  ((actual).enrichedFree physical P (k+1) ec link) indexWidth
local notation3 (prettyPrint := false) "adOff" => adviceOffsetWith physical r 32 64 rw (k+1)
local notation3 (prettyPrint := false) "rawBase" => SignedTaskArena.rawAddress A₀ task.cube.header.profile task.cube.n
  task.cube.header.d task.cube.header.cap
local notation3 (prettyPrint := false) "off" => (A₀).literal/4
local notation3 (prettyPrint := false) "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
local notation3 (prettyPrint := false) "st" => Allocation.stripe fresh reserve (Table.size t) o field off ell
local notation3 (prettyPrint := false) "installed" u => Allocation.fields (pinned u) fresh reserve (Table.size t) o field off ell
local notation3 (prettyPrint := false) "loc" u => ReaderPlacement.inArena A₀ (places u).valuation (places u).entry (places u).totals (installed u)
local notation3 (prettyPrint := false) "pk" u => reader.packetAt (loc u)
local notation3 (prettyPrint := false) "args" => fun u : Fin (R+1) => (A₀).unitAddresses adOff (pk u)
local notation3 (prettyPrint := false) "geomBits" => GeometryAdvice.serialized (GeometryAdvice.packet (w:=rw) fresh
  (Allocation.packed fresh reserve (Table.size t) o field rw) t (fun i => (A₀).broadcastBase+1+Fin.val i))
local notation3 (prettyPrint := false) "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord) sites edges ports
  copies bundles (headerFactor*logWidth r (k+1))
local notation3 (prettyPrint := false) "frame" u => (sewn).transferFrame u L.header (A₀).broadcastBase
local notation3 (prettyPrint := false) "full" u => signedProfileExtension task (signedBudgetWords rw exteriorBudget) dir origin
  task.cube.cables task.cube.cells rawBase (Fin.val u) rw fresh reserve (Table.size t) o field off ell


open RoutingISA.Evaluator.ScheduleClock RoutingISA.SignedTaskArena CellMacro.Generator

/-- Every actual supported boot runs with the same length-only phase budget.
The local observations concern arbitrary pre-call prefixes and native finish
returns, before checking their signed reports. The lead reader is charged
from the actual installed chosen packet, and every nonlead reads its retained
team word and exits. -/
theorem ChosenReader.deployedFrozenSites_joint_clock (fixed : Routing.Block (R+1))
    (regions : JointRoom dir first a (signedBootStripe first) st) (copiesFit : reader.packetBitCount≤r)
    (memFit : (A₀).next<2^rw) (hw : 0<rw) (three : 2<R+1) (hdr : 0<L.header) (cap : L.header≤r*link)
    (clock : ∀ u, packetUnitBudget ((args) u).advice.count rw (frame u)
      ((sewn).pinLayout u ((args) u).ibase ((args) u).hbase ((args) u).starbase)≤S.limit.val)
    (param : task.p.parameters=pairedTableParameters (k+1) s)
    (gadgets : Fintype.card (paid.Entry ⊕ ι)=task.p.report.gadgets) (teams : task.cube.teams=R+1)
    (teamFit : R+1<2^rw) (position : (A₀).next≤task.cube.header.header)
    (endRoom : task.endAddress rw query guesses reader.gates < 2^rw)
    (rectangle : 512*((R+1)+1)*(pairedTableParameters (k+1) s+Fintype.card (paid.Entry ⊕ ι)+1)*(rw+1)+
      (7+reader.charge) ≤ r)
    (global localRoom routeK fixedTicks emitted visits : ℕ) :
    let chosen := reader.deployedFrozenSites_boots physical P S fit W pos sites edges ports copies bundles headerFactor L
      t task exteriorBudget fixed regions copiesFit memFit hw three hdr cap clock
    let cost := uniformWindows r (R+1) exteriorBudget global localRoom routeK fixedTicks emitted visits
    ∀ (pin : Fin indexWidth → Bool)
        (x : {z // PositiveExterior sewn args pin rw z ∧
          PinStart.preCallSupport (fun y u => (chosen.2.choose pin y u).start) task.id z}),
      let B := chosen.2.choose pin ⟨x.val,x.property.1⟩
      let U := fun u => (B u).start
      (∀ (a : PinStart.JointPrefix task.id U) u, let v := PinStart.visits task.id U (a u)
        (B u).used+traceCost ((B u).pins (a u).1).val.1+traceCost v.profile.val.1+traceCost v.routing.val.1 ≤
          cost.core+cost.before) →
      (∀ (a : PinStart.JointPrefix task.id U) u, let input := PinStart.afterRoute task.id U (a u)
        traceCost input.val.1+privateDirectoryTicks ((actual).publicWords u) input.val.2.2 ≤ cost.argumentsCalls) →
      (∀ (a : PinStart.JointPrefix task.id U) u, let p := a u
        let mac := install SparseExterior.driver (k+1) (U u).routines
        ReaderKept A₀ (6+3*reader.gates+query) indexWidth (B u).memory ((B u).pins p.1).val.2.2 p.2.val.2.2 ∧
        ∀ call : Returns callOwnedCells ((actual).publicWords u) mac p.2.val.2.1 p.2.val.2.2,
          ∀ z : Returns (finishExpansion signedOccurrences) ((actual).publicWords u) mac call.val.2.1 call.val.2.2,
            Nonempty (PinStart.PhysicalPost (teams:=R+1) (d:=pairedTableParameters (k+1) s+Fintype.card (paid.Entry ⊕ ι))
              (width:=rw) u task global localRoom emitted visits ((actual).publicWords u) mac call.val.2.1 call.val.2.2 z)) →
      PinStart.JointClock task.id U (fun u => (B u).used) cost := by
  intro chosen cost pin x B U early arguments post
  have base (u : Fin (R+1)) : ((actual).publicWords u 0).val=(A₀).frame :=
    (reader.siteOperandsWith physical P ordinary (fun v => loc v) fit L.header u).frameBase_word
      ((ordinary).publicWords u)
      (reader.arena_fitsWith physical P ordinary fit (fun v => (places v).valuation)
        (fun v => (places v).entry) (fun v => (places v).totals) (fun v => installed v) L u hdr copiesFit memFit).1
  refine PinStart.JointClock.ofPhysicalPost task.id U (fun u => (B u).used) (fun _ => task) (fun _ => A₀)
    r exteriorBudget global localRoom fixedTicks routeK emitted visits
    (pairedTableParameters (k+1) s+Fintype.card (paid.Entry ⊕ ι)) rw reader.charge early arguments
    (fun a u => (post a u).2) base (fun _ => position) ?_ rectangle ?_
  · intro a u p call
    rw [CellDispatch.memory_after_owned_calls call.property]
    exact ((post a u).1).teamAt (base u) (chosen.2.choose_spec pin ⟨x.val,x.property.1⟩ u).2.1.frame.pins
  · intro a p call z receipt ret
    exact reader.deployedLeadClock physical P S fit W pos sites edges ports copies bundles headerFactor L t task
      exteriorBudget fixed regions hdr copiesFit memFit hw teamFit param gadgets teams position endRoom clock
      pin ⟨x.val,x.property.1⟩ (B 0) (a 0) (post a 0).1 call z receipt ret


set_option maxRecDepth 7000 in
set_option maxHeartbeats 2400000 in
/-- The joint clock problem on the chosen all-pin boot. Keeping this type named
prevents the full physical history and evaluator from expanding during installation. -/
def ChosenReader.DeployedClockRequest (fixed : Routing.Block (R+1))
    (regions : JointRoom dir first a (signedBootStripe first) st) (copiesFit : reader.packetBitCount≤r)
    (memFit : (A₀).next<2^rw) (hw : 0<rw) (three : 2<R+1) (hdr : 0<L.header) (cap : L.header≤r*link)
    (clock : ∀ u, packetUnitBudget ((args) u).advice.count rw (frame u)
      ((sewn).pinLayout u ((args) u).ibase ((args) u).hbase ((args) u).starbase)≤S.limit.val)
    (global localRoom routeK fixedTicks emitted visits : ℕ) : Prop :=
    let chosen := reader.deployedFrozenSites_boots physical P S fit W pos sites edges ports copies bundles headerFactor L
      t task exteriorBudget fixed regions copiesFit memFit hw three hdr cap clock
    let cost := uniformWindows r (R+1) exteriorBudget global localRoom routeK fixedTicks emitted visits
    ∀ (pin : Fin indexWidth → Bool)
        (x : {z // PositiveExterior sewn args pin rw z ∧
          PinStart.preCallSupport (fun y u => (chosen.2.choose pin y u).start) task.id z}),
      let B := chosen.2.choose pin ⟨x.val,x.property.1⟩
      let U := fun u => (B u).start
      (∀ (a : PinStart.JointPrefix task.id U) u, let v := PinStart.visits task.id U (a u)
        (B u).used+traceCost ((B u).pins (a u).1).val.1+traceCost v.profile.val.1+traceCost v.routing.val.1 ≤
          cost.core+cost.before) →
      (∀ (a : PinStart.JointPrefix task.id U) u, let input := PinStart.afterRoute task.id U (a u)
        traceCost input.val.1+privateDirectoryTicks ((actual).publicWords u) input.val.2.2 ≤ cost.argumentsCalls) →
      (∀ (a : PinStart.JointPrefix task.id U) u, let p := a u
        let mac := install SparseExterior.driver (k+1) (U u).routines
        ReaderKept A₀ (6+3*reader.gates+query) indexWidth (B u).memory ((B u).pins p.1).val.2.2 p.2.val.2.2 ∧
        ∀ call : Returns callOwnedCells ((actual).publicWords u) mac p.2.val.2.1 p.2.val.2.2,
          ∀ z : Returns (finishExpansion signedOccurrences) ((actual).publicWords u) mac call.val.2.1 call.val.2.2,
            Nonempty (PinStart.PhysicalPost (teams:=R+1) (d:=pairedTableParameters (k+1) s+Fintype.card (paid.Entry ⊕ ι))
              (width:=rw) u task global localRoom emitted visits ((actual).publicWords u) mac call.val.2.1 call.val.2.2 z)) →
      PinStart.JointClock task.id U (fun u => (B u).used) cost

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2400000 in
/-- The original joint-clock proof with its full dependent output kept as
the named request until a concrete prefix is supplied. -/
theorem ChosenReader.deployedFrozenSites_clockRequest (fixed : Routing.Block (R+1))
    (regions : JointRoom dir first a (signedBootStripe first) st) (copiesFit : reader.packetBitCount≤r)
    (memFit : (A₀).next<2^rw) (hw : 0<rw) (three : 2<R+1) (hdr : 0<L.header) (cap : L.header≤r*link)
    (clock : ∀ u, packetUnitBudget ((args) u).advice.count rw (frame u)
      ((sewn).pinLayout u ((args) u).ibase ((args) u).hbase ((args) u).starbase)≤S.limit.val)
    (param : task.p.parameters=pairedTableParameters (k+1) s)
    (gadgets : Fintype.card (paid.Entry ⊕ ι)=task.p.report.gadgets) (teams : task.cube.teams=R+1)
    (teamFit : R+1<2^rw) (position : (A₀).next≤task.cube.header.header)
    (endRoom : task.endAddress rw query guesses reader.gates < 2^rw)
    (rectangle : 512*((R+1)+1)*(pairedTableParameters (k+1) s+Fintype.card (paid.Entry ⊕ ι)+1)*(rw+1)+
      (7+reader.charge) ≤ r)
    (global localRoom routeK fixedTicks emitted visits : ℕ) :
    reader.DeployedClockRequest physical P S fit W pos sites edges ports copies bundles headerFactor L
      t task exteriorBudget fixed regions copiesFit memFit hw three hdr cap clock global localRoom routeK fixedTicks emitted visits := by
  unfold DeployedClockRequest
  exact @ChosenReader.deployedFrozenSites_joint_clock K _ D m ι _ paid aux q k s ord C chart _ _
    R r rw pinWidth pc a link ec axes d reader physical P S fit gridOrder W pos ns ne np sites edges ports
    copies bundles headerFactor L reserve o field t task exteriorBudget fixed regions copiesFit memFit hw three hdr cap clock
    param gadgets teams teamFit position endRoom rectangle global localRoom routeK fixedTicks emitted visits

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalChargedDeployedBoot
section
/-! # Charging all supported boots from the original bare visits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BigOperators

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r rw pinWidth pc a link ec axes d : ℕ}
    (reader : ChosenReader chart (R+1) r rw rw rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
local notation "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)

variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (L : Routing.WireLayout (R+1) r link) {reserve o field : ℕ}
    (t : Table (Fin reserve ⊕ Fin 0) o field) (task : SignedTaskArena.Layout) (exteriorBudget : ℕ)

local notation "tiles" => GridHosts.tileCount axes d
local notation "capacity" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "desc" => seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget capacity)
local notation3 (prettyPrint := false) "A₀" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local notation "dir" => freeDirectory R r (StartupArena.literal A₀) link tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) desc
local notation "gap" => 7*(Directory.Layout.candidates dir)
local notation "fresh" => StartupArena.next A₀+gap
local notation "origin" => Allocation.dest fresh reserve (Table.size t) o field
local notation "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth rw (paid.Entry ⊕ ι))
local notation "guesses" => Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
  (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
local notation3 (prettyPrint := false) "ordinary" => SignedTaskArena.withOrdinary S (fun _ => task) A₀
  (fun _ => origin) (fun _ => 0) (fun _ => query) (fun _ => guesses) (fun _ => reader.gates)
local notation3 (prettyPrint := false) "routed" => routingExtension (signedBudgetWords rw exteriorBudget)
  dir origin task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "places" u => reader.frozenTaskPlacement task A₀ u routed
local notation3 (prettyPrint := false) "pinned" u => CubeHeaderInstall.pinFields (places u).extension
  (Allocation.stop fresh reserve (Table.size t) o field rw) task.cube.header.d (task.cube.n+1)
  (task.cube.h*task.cube.b) task.cube.header.blocks reserve
  (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
local notation "first" => freeStartWith physical r 32 64 rw (k+1)


open RoutingISA.Evaluator JointHeader BorderVNP.Cube RoutingISA.CompactMachine

local notation3 (prettyPrint := false) "actual" => reader.deployedFrozenSites physical P S fit W pos sites edges ports copies bundles
  headerFactor L t task exteriorBudget
local notation3 (prettyPrint := false) "sewn" => SewnTape.wiring (regs:=64) (w:=rw) (ec:=ec) (width:=rw+1) physical fit
  ((actual).enrichedFree physical P (k+1) ec link) indexWidth
local notation3 (prettyPrint := false) "adOff" => adviceOffsetWith physical r 32 64 rw (k+1)
local notation3 (prettyPrint := false) "rawBase" => SignedTaskArena.rawAddress A₀ task.cube.header.profile task.cube.n
  task.cube.header.d task.cube.header.cap
local notation3 (prettyPrint := false) "off" => (A₀).literal/4
local notation3 (prettyPrint := false) "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
local notation3 (prettyPrint := false) "st" => Allocation.stripe fresh reserve (Table.size t) o field off ell
local notation3 (prettyPrint := false) "installed" u => Allocation.fields (pinned u) fresh reserve (Table.size t) o field off ell
local notation3 (prettyPrint := false) "loc" u => ReaderPlacement.inArena A₀ (places u).valuation (places u).entry (places u).totals (installed u)
local notation3 (prettyPrint := false) "pk" u => reader.packetAt (loc u)
local notation3 (prettyPrint := false) "args" => fun u : Fin (R+1) => (A₀).unitAddresses adOff (pk u)
local notation3 (prettyPrint := false) "geomBits" => GeometryAdvice.serialized (GeometryAdvice.packet (w:=rw) fresh
  (Allocation.packed fresh reserve (Table.size t) o field rw) t (fun i => (A₀).broadcastBase+1+Fin.val i))
local notation3 (prettyPrint := false) "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord) sites edges ports
  copies bundles (headerFactor*logWidth r (k+1))
local notation3 (prettyPrint := false) "frame" u => (sewn).transferFrame u L.header (A₀).broadcastBase
local notation3 (prettyPrint := false) "full" u => signedProfileExtension task (signedBudgetWords rw exteriorBudget) dir origin
  task.cube.cables task.cube.cells rawBase (Fin.val u) rw fresh reserve (Table.size t) o field off ell


open RoutingISA.Evaluator.ScheduleClock RoutingISA.SignedTaskArena CellMacro.Generator

/-- Charge data on each tuple of reached original prefixes of the selected
boot. Local report proposals may take any of their physically attained values. -/
def ChosenReader.DeployedBareVisitCharges
    (fixed : Routing.Block (R+1))
    (regions : JointRoom dir first a (signedBootStripe first) st) (copiesFit : reader.packetBitCount≤r)
    (memFit : (A₀).next<2^rw) (hw : 0<rw) (three : 2<R+1) (hdr : 0<L.header) (cap : L.header≤r*link)
    (clock : ∀ u, packetUnitBudget ((args) u).advice.count rw (frame u)
      ((sewn).pinLayout u ((args) u).ibase ((args) u).hbase ((args) u).starbase)≤S.limit.val)
    (global localRoom routeK fixedTicks emitted visits : ℕ)
    (pin : Fin indexWidth → Bool) : Prop :=
  let chosen := reader.deployedFrozenSites_boots physical P S fit W pos sites edges ports copies bundles headerFactor L
    t task exteriorBudget fixed regions copiesFit memFit hw three hdr cap clock
  let B := chosen.2.choose pin
  let cost := uniformWindows r (R+1) exteriorBudget global localRoom routeK fixedTicks emitted visits
  BootedPinStart.AllBootChargedVisits B task.id cost task A₀ (6+3*reader.gates+query) indexWidth
    (pairedTableParameters (k+1) s+Fintype.card (paid.Entry ⊕ ι)) rw global localRoom emitted visits

/-- Each productive exterior at the fixed pin obeys the signed phase clock
on the same original per-team boot before any report consistency checks. -/
def ChosenReader.DeployedClockAtPin
    (fixed : Routing.Block (R+1))
    (regions : JointRoom dir first a (signedBootStripe first) st) (copiesFit : reader.packetBitCount≤r)
    (memFit : (A₀).next<2^rw) (hw : 0<rw) (three : 2<R+1) (hdr : 0<L.header) (cap : L.header≤r*link)
    (clock : ∀ u, packetUnitBudget ((args) u).advice.count rw (frame u)
      ((sewn).pinLayout u ((args) u).ibase ((args) u).hbase ((args) u).starbase)≤S.limit.val)
    (global localRoom routeK fixedTicks emitted visits : ℕ)
    (pin : Fin indexWidth → Bool) : Prop :=
  let chosen := reader.deployedFrozenSites_boots physical P S fit W pos sites edges ports copies bundles headerFactor L
    t task exteriorBudget fixed regions copiesFit memFit hw three hdr cap clock
  let B := chosen.2.choose pin
  let cost := uniformWindows r (R+1) exteriorBudget global localRoom routeK fixedTicks emitted visits
  BootedPinStart.SupportedBootClock B task.id cost

set_option cleanup.letToHave false in
set_option maxHeartbeats 1600000 in
/-- On the actual deployed geometry, the three bills consumed by the reader
come from one original charged visit of that team. -/
theorem ChosenReader.clockOfDeployedChargedVisits
    (fixed : Routing.Block (R+1))
    (regions : JointRoom dir first a (signedBootStripe first) st) (copiesFit : reader.packetBitCount≤r)
    (memFit : (A₀).next<2^rw) (hw : 0<rw) (three : 2<R+1) (hdr : 0<L.header) (cap : L.header≤r*link)
    (clock : ∀ u, packetUnitBudget ((args) u).advice.count rw (frame u)
      ((sewn).pinLayout u ((args) u).ibase ((args) u).hbase ((args) u).starbase)≤S.limit.val)
    (global localRoom routeK fixedTicks emitted visits : ℕ)
    (pin : Fin indexWidth → Bool)
    (request : reader.DeployedClockRequest physical P S fit W pos sites edges ports copies bundles headerFactor L
      t task exteriorBudget fixed regions copiesFit memFit hw three hdr cap clock global localRoom routeK fixedTicks emitted visits)
    (charges : reader.DeployedBareVisitCharges physical P S fit W pos sites edges ports copies bundles headerFactor L
      t task exteriorBudget fixed regions copiesFit memFit hw three hdr cap clock global localRoom routeK fixedTicks emitted visits pin) :
    reader.DeployedClockAtPin physical P S fit W pos sites edges ports copies bundles headerFactor L
      t task exteriorBudget fixed regions copiesFit memFit hw three hdr cap clock global localRoom routeK fixedTicks emitted visits pin := by
  intro x
  let positive : {e // PositiveExterior sewn args pin rw e} := ⟨x.val,x.property.1⟩
  exact request pin x (fun a u => (charges positive a u).1)
    (fun a u => (charges positive a u).2.1) (fun a u => (charges positive a u).2.2)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedOriginalPrefixRuns
section
/-! # Native prefix runs of the candidate selected by the original issued cells -/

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
    (plan : SeedPlan S (k+1) r d T copies header work) (cube : FixedCube F)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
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
local notation3 (prettyPrint := false) "dir" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count Sum.inl num hp
local notation3 (prettyPrint := false) "put" => (Sum.inr : TableEntry cube.pred cube.b cube.h cube.copies cube.width → scalarIDs)



open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CellMacro.Generator TeamContraction.JointHeader TeamContraction.ProcessorSlots
open BorderVNP.Epoch.Round

open BorderVNP.Cube.Physical BorderVNP.Cube.Physical.NativeLedger RoutingISA.CellDispatch
open RoutingISA.CompactMachine DiagonalTallyCellReports Packing.DeckGrid Packing.RoutingOutputs.NativeDemands

variable (arenaBase profileBits frame origin : ℕ)
local notation3 (prettyPrint := false) "Raw" => Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool
local notation3 (prettyPrint := false) "dim" => pairedTableParameters (k+1) s + Fintype.card (scalarIDs)
local notation3 (prettyPrint := false) "dirsOf" => fun h : Hist => dir h cube α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "packets" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap
local notation3 (prettyPrint := false) "labels" => ParseTable.numberedLabelEquiv ord k s
local notation3 (prettyPrint := false) "scalars" => Fintype.equivFin (scalarIDs)
local notation3 (prettyPrint := false) "gid" => (scalars) ∘ put
local notation3 (prettyPrint := false) "seedCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation3 (prettyPrint := false) "seedBlock" => GridHosts.inputBlockWidth r (k+1) axes d
local notation3 (prettyPrint := false) "desc" => seedDescriptionWidth (k+1) r axes d (header*logWidth r (k+1)) (BottomGridBank.bodyBudget seedCap)
local notation3 (prettyPrint := false) "deliveries" => freeDirectory R r ((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))
  link tiles seedBlock ((fan S)^T*tiles) desc
local notation3 (prettyPrint := false) "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "theTask" => SignedTaskArena.Layout.mk arena (cube.cubeID e) params
local notation3 (prettyPrint := false) "control" =>
  RoutingOutputs.controlsBase origin (arena).cables cells (deliveries).entries ((R+1)*tiles)
local notation3 (prettyPrint := false) "networks" => EnrichedTape.network («pins» := pins) p fit position free count M leaf rfl
local notation3 (prettyPrint := false) "receipt" => plan.signedReceivedRows p fit W position code sites edges ports table
  words good seeds free count (Sum.inl : e.Entry → scalarIDs) num hp
local notation3 (prettyPrint := false) "rows" => fun (_ : Raw) (h : Hist) (v : ((dirsOf) h).Route cube.width) =>
  receipt h cube α ξ calibrated lit hd number params arenaBase profileBits (fun _ => frame) (fun _ => origin) (Subtype.val v)
/-- The team layout of the actual received report directory. -/
private abbrev issuedLayout {t c : ℕ} {L : Fin t → ReportLayout} (_ : ReceivedRows L c) := L
local notation3 (prettyPrint := false) "shape" => fun i h v => issuedLayout (rows i h v)
local notation3 (prettyPrint := false) "cellOwner" => fun h : Hist => ((dirsOf) h).owner
local notation3 (prettyPrint := false) "original" => fun h : Hist => plan.signedCellBundles p fit W position code sites edges ports table
  words good seeds free count (Sum.inl : e.Entry → scalarIDs) num hp h cube α ξ calibrated lit hd number params arenaBase profileBits
local notation3 (prettyPrint := false) "teamOf" => fun (h : Hist) (v : ((dirsOf) h).Route cube.width) (c : Fin ((dirsOf h).cells)) =>
  (dirsOf h).owners v.val.1 ((packets h).label c (chosen cube.b cube.width v.val.1))
local notation3 (prettyPrint := false) "owns" => fun (_ : Raw) h v u j => plan.signedReceivedRows_owner p fit W position
  code sites edges ports table words good seeds free count (Sum.inl : e.Entry → scalarIDs) num hp h cube α ξ calibrated
  lit hd number params arenaBase profileBits (fun _ => frame) (fun _ => origin) v.val u j
local notation3 (prettyPrint := false) "fields(" digits ")" =>
  PreparedFields Raw Hist (Fin ((R+1)*dim*digits) → Bool) (fun h => (dirsOf h).Route cube.width)
    (CoreDirectory.Proposals dirsOf shape rows)
local notation3 (prettyPrint := false) "pathOf(" h "," v ")" =>
  rawPath (networks h) (dirsOf h).cell (dirsOf h).edgeID (dirsOf h).programs (dirsOf h).owners (v).1.val (v).2
local notation3 (prettyPrint := false) "nativeMap(" i "," h "," v ")" =>
  (rows i h (v).1).physicalReportEquiv (networks h) (dirsOf h).cell (dirsOf h).siteID (dirsOf h).edgeID
    (dirsOf h).portID (dirsOf h).programs (dirsOf h).owners (dirsOf h).slot (banks i) (cellOwner h)
    (original h) (v).1.val (v).2 (rows i h (v).1).cells (fun _ => rfl)

/-- Every original issued prefix uses its own physical report assignment. The
canonical reports of the resulting candidate return at those same prefixes
at all subtotal choices and on every processor. -/
noncomputable def signedReceivedPrefixRunsOfIssuedSource
    {X₀ : Type} {w digits reserve groups capacity : ℕ}
    (teams : X₀ → Fin (R+1) → PositiveTeam (cube.cubeID e) SparseExterior.driver (k+1) w)
    (prep : JointBeforeCells teams ≃ fields(digits))
    (base : fields(digits) → Fin (R+1) → ℕ)
    (ownerTable : ∀ (f : fields(digits)) t, let start := prep.symm f
      OwnerTable (teams start.1 t).pub ((teams start.1 t).postMemory (start.2 t))
        ⟨t.val,base f t,(dirsOf f.2.1).cells⟩ (PositiveTeam.ownerWord (teamOf f.2.1 f.2.2.1)))
    (issued : ∀ f,CoreDirectory.Issued dirsOf banks cellOwner original shape rows teams prep f)
    (i : Raw) (q : Hist) (v : (dirsOf q).Route cube.width × (dirsOf q).Bank)
    (hdr : PositiveFields reserve cube.pred groups capacity (R+1) dim digits)
    (startup : Fin (R+1) → StartupArena)
    (source : ∀ (src : CoreDirectory.Proposals dirsOf shape rows i q v.1) (cc : Fin ((R+1)*dim*digits) → Bool) t,
      let start := prep.symm ⟨i,q,v.1,cc,src⟩
      OriginalPrefixRun theTask hdr gid ((dirsOf q).owners v.1.val.1) (pathOf(q,v)) frame control (params).siteWidth
        (params).bodyCap startup (rows i q v.1) t (teams start.1 t) (start.2 t) src cc) :
    let A := (CoreDirectory.preparedRoutedRows dirsOf banks cellOwner original shape rows teams prep teamOf owns
      base ownerTable issued i q v).candidate
    let same := CoreDirectory.preparedRoutedRows_source dirsOf banks cellOwner original shape rows teams prep teamOf owns
      base ownerTable issued i q v
    ∀ pubFrame : ∀ (ok : ∀ u c,c∈A.assigned u → c.Passing w (k+1)) cc t,
      frame=((A.team (canonicalReports A.assigned ok) cc t).pub 0).val,
    plan.signedReceivedPrefixRuns p fit W position params labels scalars sites edges ports table words good seeds
      free count Sum.inl hp q cube α ξ calibrated lit hd number arenaBase profileBits frame origin (banks i)
      v.1 v.2 A hdr same.1 same.2 startup gid pubFrame := by
  intro A same pubFrame
  let work := OriginalPrefixRun (gen:=SparseExterior.driver) (n:=k+1) (w:=w) theTask hdr gid
    ((dirsOf q).owners v.1.val.1) (pathOf(q,v)) frame control (params).siteWidth (params).bodyCap startup (rows i q v.1)
  have lifted := CoreDirectory.preparedRoutedRows_originalRuns dirsOf banks cellOwner original shape rows teams prep
    teamOf owns base ownerTable issued i q v same.1 same.2 work source
  exact prefixRunsOfOriginalReturns theTask hdr gid ((dirsOf q).owners v.1.val.1) (pathOf(q,v)) frame control
    (params).siteWidth (params).bodyCap startup (rows i q v.1) A
    (fun r => (nativeMap(i,q,v)).symm (reportsOfSameRows same.1 same.2 r)) lifted pubFrame

local notation3 (prettyPrint := false) "rowsAt(" fs ")" =>
  fun (_ : Raw) (h : Hist) (v : ((dirsOf) h).Route cube.width) => receipt h cube α ξ calibrated lit hd number
    params arenaBase profileBits fs (fun _ => origin) (Subtype.val v)
local notation3 (prettyPrint := false) "shapeAt(" fs ")" => fun i h v => issuedLayout (rowsAt(fs) i h v)
local notation3 (prettyPrint := false) "fieldsAt(" fs "," digits ")" =>
  PreparedFields Raw Hist (Fin ((R+1)*dim*digits) → Bool) (fun h => (dirsOf h).Route cube.width)
    (CoreDirectory.Proposals dirsOf (shapeAt(fs)) (rowsAt(fs)))
local notation3 (prettyPrint := false) "ownsAt(" fs ")" =>
  fun (_ : Raw) h v u j => plan.signedReceivedRows_owner p fit W position code sites edges ports table words
    good seeds free count (Sum.inl : e.Entry → scalarIDs) num hp h cube α ξ calibrated lit hd number params
    arenaBase profileBits fs (fun _ => origin) v.val u j
local notation3 (prettyPrint := false) "proposalAt(" fs "," i "," h "," v ")" =>
  CoreDirectory.Proposals dirsOf (shapeAt(fs)) (rowsAt(fs)) i h v
local notation3 (prettyPrint := false) "staticCells(" i "," h "," v ")" =>
  signedAssignedCells plan p fit W position code sites edges ports table words good seeds free count Sum.inl num hp
    h cube α ξ calibrated lit hd number params arenaBase profileBits (fun _ => frame) (fun _ => origin)
    (banks i) v (dirsOf h).owner

/-- The original prepared inverse already carries the ordered guarded cells.
Their complete layout and report directory agree with the common-frame source,
before any local finishing evidence is required. -/
theorem signedIssuedUsesRowsOfPhysicalFrames
    {X₀ : Type} {w digits : ℕ}
    (physicalFrames : Fin (R+1) → ℕ) (alignment : physicalFrames=fun _ => frame)
    (teams : X₀ → Fin (R+1) → PositiveTeam (cube.cubeID e) SparseExterior.driver (k+1) w)
    (prep : JointBeforeCells teams ≃ fieldsAt(physicalFrames,digits))
    (base : fieldsAt(physicalFrames,digits) → Fin (R+1) → ℕ)
    (ownerTable : ∀ (f : fieldsAt(physicalFrames,digits)) t, let start := prep.symm f
      OwnerTable (teams start.1 t).pub ((teams start.1 t).postMemory (start.2 t))
        ⟨t.val,base f t,(dirsOf f.2.1).cells⟩ (PositiveTeam.ownerWord (teamOf f.2.1 f.2.2.1)))
    (issued : ∀ f,CoreDirectory.Issued dirsOf banks cellOwner original (shapeAt(physicalFrames))
      (rowsAt(physicalFrames)) teams prep f)
    (i : Raw) (q : Hist) (v : (dirsOf q).Route cube.width × (dirsOf q).Bank) :
    let A := (CoreDirectory.preparedRoutedRows dirsOf banks cellOwner original (shapeAt(physicalFrames))
      (rowsAt(physicalFrames)) teams prep teamOf (ownsAt(physicalFrames)) base ownerTable issued i q v).candidate
    A.UsesRows (staticCells(i,q,v)) := by
  subst physicalFrames
  exact CoreDirectory.preparedRoutedRows_source dirsOf banks cellOwner original shape rows teams prep teamOf owns
    base ownerTable issued i q v

/-- The native team frames of the issued execution all read the common
control base. Rewriting this one family carries each physical proposal to
the common chart while the prefix itself still comes from the original
inverse preparation on the unreindexed reports. -/
noncomputable def signedReceivedPrefixRunsOfPhysicalFrames
    {X₀ : Type} {w digits reserve groups capacity : ℕ}
    (physicalFrames : Fin (R+1) → ℕ) (alignment : physicalFrames=fun _ => frame)
    (teams : X₀ → Fin (R+1) → PositiveTeam (cube.cubeID e) SparseExterior.driver (k+1) w)
    (prep : JointBeforeCells teams ≃ fieldsAt(physicalFrames,digits))
    (base : fieldsAt(physicalFrames,digits) → Fin (R+1) → ℕ)
    (ownerTable : ∀ (f : fieldsAt(physicalFrames,digits)) t, let start := prep.symm f
      OwnerTable (teams start.1 t).pub ((teams start.1 t).postMemory (start.2 t))
        ⟨t.val,base f t,(dirsOf f.2.1).cells⟩ (PositiveTeam.ownerWord (teamOf f.2.1 f.2.2.1)))
    (issued : ∀ f,CoreDirectory.Issued dirsOf banks cellOwner original (shapeAt(physicalFrames))
      (rowsAt(physicalFrames)) teams prep f)
    (i : Raw) (q : Hist) (v : (dirsOf q).Route cube.width × (dirsOf q).Bank)
    (hdr : PositiveFields reserve cube.pred groups capacity (R+1) dim digits)
    (startup : Fin (R+1) → StartupArena)
    (source : ∀ (src : proposalAt(physicalFrames,i,q,v.1)) (cc : Fin ((R+1)*dim*digits) → Bool) t,
      let start := prep.symm ⟨i,q,v.1,cc,src⟩
      let tape := cast (congrArg (fun fs => proposalAt(fs,i,q,v.1)) alignment) src
      OriginalPrefixRun theTask hdr gid ((dirsOf q).owners v.1.val.1) (pathOf(q,v)) frame control (params).siteWidth
        (params).bodyCap startup (rows i q v.1) t (teams start.1 t) (start.2 t) tape cc) :
    let A := (CoreDirectory.preparedRoutedRows dirsOf banks cellOwner original (shapeAt(physicalFrames))
      (rowsAt(physicalFrames)) teams prep teamOf (ownsAt(physicalFrames)) base ownerTable issued i q v).candidate
    ∀ (same : A.UsesRows (staticCells(i,q,v))) (pubFrame : ∀ (ok : ∀ u c,c∈A.assigned u → c.Passing w (k+1)) cc t,
      frame=((A.team (canonicalReports A.assigned ok) cc t).pub 0).val),
    plan.signedReceivedPrefixRuns p fit W position params labels scalars sites edges ports table words good seeds
      free count Sum.inl hp q cube α ξ calibrated lit hd number arenaBase profileBits frame origin (banks i)
      v.1 v.2 A hdr same.1 same.2 startup gid pubFrame := by
  subst physicalFrames
  intro A same pubFrame
  exact plan.signedReceivedPrefixRunsOfIssuedSource cube ord p fit W position sites edges ports table words
    good seeds free count hp α ξ calibrated lit hd number reportArena dirs bundles marked expBits reportWord
    headerSize body arenaBase profileBits frame origin teams prep base ownerTable issued i q v hdr startup source pubFrame

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedIssuedFrame
section
/-! # The public frame of every issued source prefix -/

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
    (plan : SeedPlan S (k+1) r d T copies header work) (cube : FixedCube F)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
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
local notation3 (prettyPrint := false) "dir" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count Sum.inl num hp
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CellMacro.Generator TeamContraction.JointHeader TeamContraction.ProcessorSlots
open BorderVNP.Epoch.Round

open BorderVNP.Cube.Physical BorderVNP.Cube.Physical.NativeLedger RoutingISA.CellDispatch
open RoutingISA.CompactMachine DiagonalTallyCellReports Packing.DeckGrid Packing.RoutingOutputs.NativeDemands

variable (arenaBase profileBits frame origin : ℕ)
local notation3 (prettyPrint := false) "Raw" => Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool
local notation3 (prettyPrint := false) "dim" => pairedTableParameters (k+1) s + Fintype.card (scalarIDs)
local notation3 (prettyPrint := false) "dirsOf" => fun h : Hist => dir h cube α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "packets" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap
local notation3 (prettyPrint := false) "receipt" => plan.signedReceivedRows p fit W position code sites edges ports table
  words good seeds free count (Sum.inl : e.Entry → scalarIDs) num hp
/-- The team layout of the actual received report directory. -/
private abbrev frameLayout {t c : ℕ} {L : Fin t → ReportLayout} (_ : ReceivedRows L c) := L
local notation3 (prettyPrint := false) "cellOwner" => fun h : Hist => ((dirsOf) h).owner
local notation3 (prettyPrint := false) "original" => fun h : Hist => plan.signedCellBundles p fit W position code sites edges ports table
  words good seeds free count (Sum.inl : e.Entry → scalarIDs) num hp h cube α ξ calibrated lit hd number params arenaBase profileBits
local notation3 (prettyPrint := false) "teamOf" => fun (h : Hist) (v : ((dirsOf) h).Route cube.width) (c : Fin ((dirsOf h).cells)) =>
  (dirsOf h).owners v.val.1 ((packets h).label c (chosen cube.b cube.width v.val.1))
local notation3 (prettyPrint := false) "rowsAt(" fs ")" =>
  fun (_ : Raw) (h : Hist) (v : ((dirsOf) h).Route cube.width) => receipt h cube α ξ calibrated lit hd number
    params arenaBase profileBits fs (fun _ => origin) (Subtype.val v)
local notation3 (prettyPrint := false) "shapeAt(" fs ")" => fun i h v => frameLayout (rowsAt(fs) i h v)
local notation3 (prettyPrint := false) "fieldsAt(" fs "," digits ")" =>
  PreparedFields Raw Hist (Fin ((R+1)*dim*digits) → Bool) (fun h => (dirsOf h).Route cube.width)
    (CoreDirectory.Proposals dirsOf (shapeAt(fs)) (rowsAt(fs)))
local notation3 (prettyPrint := false) "ownsAt(" fs ")" =>
  fun (_ : Raw) h v u j => plan.signedReceivedRows_owner p fit W position code sites edges ports table words
    good seeds free count (Sum.inl : e.Entry → scalarIDs) num hp h cube α ξ calibrated lit hd number params
    arenaBase profileBits fs (fun _ => origin) v.val u j

local notation3 (prettyPrint := false) "staticCells(" i "," h "," v ")" =>
  signedAssignedCells plan p fit W position code sites edges ports table words good seeds free count Sum.inl num hp
    h cube α ξ calibrated lit hd number params arenaBase profileBits (fun _ => frame) (fun _ => origin)
    (banks i) v (dirsOf h).owner

/-- The issued candidate reads its family's common public frame on every
returned report and subtotal at the original prepared exterior. -/
theorem signedIssuedFrameOfPhysicalFrames
    {X₀ : Type} {w digits : ℕ}
    (physicalFrames : Fin (R+1) → ℕ)
    (teams : X₀ → Fin (R+1) → PositiveTeam (cube.cubeID e) SparseExterior.driver (k+1) w)
    (prep : JointBeforeCells teams ≃ fieldsAt(physicalFrames,digits))
    (base : fieldsAt(physicalFrames,digits) → Fin (R+1) → ℕ)
    (ownerTable : ∀ (f : fieldsAt(physicalFrames,digits)) t, let start := prep.symm f
      OwnerTable (teams start.1 t).pub ((teams start.1 t).postMemory (start.2 t))
        ⟨t.val,base f t,(dirsOf f.2.1).cells⟩ (PositiveTeam.ownerWord (teamOf f.2.1 f.2.2.1)))
    (issued : ∀ f,CoreDirectory.Issued dirsOf banks cellOwner original (shapeAt(physicalFrames))
      (rowsAt(physicalFrames)) teams prep f)
    (i : Raw) (q : Hist) (v : (dirsOf q).Route cube.width × (dirsOf q).Bank)
    (stable : ∀ x u,((teams x u).pub 0).val=frame) :
    let A := (CoreDirectory.preparedRoutedRows dirsOf banks cellOwner original (shapeAt(physicalFrames))
      (rowsAt(physicalFrames)) teams prep teamOf (ownsAt(physicalFrames)) base ownerTable issued i q v).candidate
    ∀ (rr : NativeReports A.assigned) (cc : Fin ((R+1)*dim*digits) → Bool) (u : Fin (R+1)),
      frame=((A.team rr cc u).pub 0).val :=
  CoreDirectory.preparedRoutedRows_frame dirsOf banks cellOwner original (shapeAt(physicalFrames))
    (rowsAt(physicalFrames)) teams prep teamOf (ownsAt(physicalFrames)) base ownerTable issued i q v frame stable

/-- Canonical passing reports carry the same original frame at every subtotal. -/
theorem signedIssuedCanonicalFrameOfPhysicalFrames
    {X₀ : Type} {w digits : ℕ}
    (physicalFrames : Fin (R+1) → ℕ)
    (teams : X₀ → Fin (R+1) → PositiveTeam (cube.cubeID e) SparseExterior.driver (k+1) w)
    (prep : JointBeforeCells teams ≃ fieldsAt(physicalFrames,digits))
    (base : fieldsAt(physicalFrames,digits) → Fin (R+1) → ℕ)
    (ownerTable : ∀ (f : fieldsAt(physicalFrames,digits)) t, let start := prep.symm f
      OwnerTable (teams start.1 t).pub ((teams start.1 t).postMemory (start.2 t))
        ⟨t.val,base f t,(dirsOf f.2.1).cells⟩ (PositiveTeam.ownerWord (teamOf f.2.1 f.2.2.1)))
    (issued : ∀ f,CoreDirectory.Issued dirsOf banks cellOwner original (shapeAt(physicalFrames))
      (rowsAt(physicalFrames)) teams prep f)
    (i : Raw) (q : Hist) (v : (dirsOf q).Route cube.width × (dirsOf q).Bank)
    (stable : ∀ x u,((teams x u).pub 0).val=frame) :
    let A := (CoreDirectory.preparedRoutedRows dirsOf banks cellOwner original (shapeAt(physicalFrames))
      (rowsAt(physicalFrames)) teams prep teamOf (ownsAt(physicalFrames)) base ownerTable issued i q v).candidate
    ∀ (ok : ∀ u c,c∈A.assigned u → c.Passing w (k+1)) cc t,
      frame=((A.team (canonicalReports A.assigned ok) cc t).pub 0).val := by
  intro A ok cc t
  exact CoreDirectory.preparedRoutedRows_frame dirsOf banks cellOwner original (shapeAt(physicalFrames))
    (rowsAt(physicalFrames)) teams prep teamOf (ownsAt(physicalFrames)) base ownerTable issued i q v
    frame stable (canonicalReports A.assigned ok) cc t

/-- The same issued candidate has the selected ordered cells and the original
public frame on every canonical passing report. -/
theorem signedIssuedRowsAndFrameOfPhysicalFrames
    {X₀ : Type} {w digits : ℕ}
    (physicalFrames : Fin (R+1) → ℕ) (alignment : physicalFrames=fun _ => frame)
    (teams : X₀ → Fin (R+1) → PositiveTeam (cube.cubeID e) SparseExterior.driver (k+1) w)
    (prep : JointBeforeCells teams ≃ fieldsAt(physicalFrames,digits))
    (base : fieldsAt(physicalFrames,digits) → Fin (R+1) → ℕ)
    (ownerTable : ∀ (f : fieldsAt(physicalFrames,digits)) t, let start := prep.symm f
      OwnerTable (teams start.1 t).pub ((teams start.1 t).postMemory (start.2 t))
        ⟨t.val,base f t,(dirsOf f.2.1).cells⟩ (PositiveTeam.ownerWord (teamOf f.2.1 f.2.2.1)))
    (issued : ∀ f,CoreDirectory.Issued dirsOf banks cellOwner original (shapeAt(physicalFrames))
      (rowsAt(physicalFrames)) teams prep f)
    (i : Raw) (q : Hist) (v : (dirsOf q).Route cube.width × (dirsOf q).Bank)
    (stable : ∀ x u,((teams x u).pub 0).val=frame) :
    let A := (CoreDirectory.preparedRoutedRows dirsOf banks cellOwner original (shapeAt(physicalFrames))
      (rowsAt(physicalFrames)) teams prep teamOf (ownsAt(physicalFrames)) base ownerTable issued i q v).candidate
    A.UsesRows (staticCells(i,q,v)) ∧ ∀ (ok : ∀ u c,c∈A.assigned u → c.Passing w (k+1)) cc t,
      frame=((A.team (canonicalReports A.assigned ok) cc t).pub 0).val :=
  ⟨plan.signedIssuedUsesRowsOfPhysicalFrames cube ord p fit W position sites edges ports table words good
    seeds free count hp α ξ calibrated lit hd number reportArena dirs bundles marked expBits reportWord
    headerSize body arenaBase profileBits frame origin physicalFrames alignment teams prep base ownerTable issued i q v,
   plan.signedIssuedCanonicalFrameOfPhysicalFrames cube ord p fit W position sites edges ports table words good
    seeds free count hp α ξ calibrated lit hd number reportArena dirs bundles marked expBits reportWord
    headerSize body arenaBase profileBits frame origin physicalFrames teams prep base ownerTable issued i q v stable⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedPhysicalRunRequest
section
/-! # The types left after fixing the physical source of the signed evaluator -/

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
    (plan : SeedPlan S (k+1) r d T copies header work) (cube : FixedCube F)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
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
local notation3 (prettyPrint := false) "dir" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count Sum.inl num hp
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CellMacro.Generator TeamContraction.JointHeader TeamContraction.ProcessorSlots
open BorderVNP.Epoch.Round

open BorderVNP.Cube.Physical BorderVNP.Cube.Physical.NativeLedger RoutingISA.CellDispatch
open RoutingISA.CompactMachine DiagonalTallyCellReports Packing.DeckGrid Packing.RoutingOutputs.NativeDemands

variable (arenaBase profileBits frame origin : ℕ)
variable {X₀ : Type} {w digits reserve groups capacity : ℕ}
    (physicalFrames : Fin (R+1) → ℕ) (alignment : physicalFrames=fun _ => frame)
    (teams : X₀ → Fin (R+1) → PositiveTeam (cube.cubeID e) SparseExterior.driver (k+1) w)

local notation3 (prettyPrint := false) "rawRequestAt" =>
  @signedReceivedPrefixRunsOfPhysicalFrames D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work
  plan cube ord p fit order W position ns ne np sites edges ports table words good seeds free count hp
  α ξ calibrated lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body
  arenaBase profileBits frame origin X₀ w digits reserve groups capacity physicalFrames alignment teams

/-- After the site data are fixed, its pointwise raw run constructor has
this residual type. The native header capacity is supplied by the history. -/
noncomputable def PhysicalRunRequest : Type _ := type_of% (rawRequestAt)

/-- The actual constructor on the specified positive family and physical frames. -/
noncomputable def physicalRunRequest :
    @PhysicalRunRequest D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work
  plan cube ord p fit order W position ns ne np sites edges ports table words good seeds free count hp
  α ξ calibrated lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body
  arenaBase profileBits frame origin X₀ w digits reserve groups capacity physicalFrames alignment teams :=
  rawRequestAt

local notation3 (prettyPrint := false) "frameFactsAt" =>
  @signedIssuedRowsAndFrameOfPhysicalFrames D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work
  plan cube ord p fit order W position ns ne np sites edges ports table words good seeds free count hp
  α ξ calibrated lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body
  arenaBase profileBits frame origin X₀ w digits physicalFrames alignment teams

/-- Original report assignments and public words have both required identities
at each prepared candidate on the specified physical family. -/
noncomputable def IssuedRowsFrameFormula : Prop := type_of% (frameFactsAt)

include alignment in
/-- Return the two actual observations on the same prepared route. -/
theorem issuedRowsFrameProof :
    @IssuedRowsFrameFormula D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work
  plan cube ord p fit order W position ns ne np sites edges ports table words good seeds free count hp
  α ξ calibrated lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body
  arenaBase profileBits frame origin X₀ w digits physicalFrames teams :=
  frameFactsAt

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedRunWithSourceFacts
section
/-! # The raw run and source identities on the same prepared route -/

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
    (plan : SeedPlan S (k+1) r d T copies header work) (cube : FixedCube F)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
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
local notation3 (prettyPrint := false) "dir" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count Sum.inl num hp
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CellMacro.Generator TeamContraction.JointHeader TeamContraction.ProcessorSlots
open BorderVNP.Epoch.Round

open BorderVNP.Cube.Physical BorderVNP.Cube.Physical.NativeLedger RoutingISA.CellDispatch
open RoutingISA.CompactMachine DiagonalTallyCellReports Packing.DeckGrid Packing.RoutingOutputs.NativeDemands

variable (arenaBase profileBits frame origin : ℕ)
variable {X₀ : Type} {w digits reserve groups capacity : ℕ}
    (physicalFrames : Fin (R+1) → ℕ) (alignment : physicalFrames=fun _ => frame)
    (teams : X₀ → Fin (R+1) → PositiveTeam (cube.cubeID e) SparseExterior.driver (k+1) w)

variable {plan cube ord p fit W position sites edges ports table words good seeds free count hp α ξ calibrated
  lit hd number reportArena dirs bundles marked expBits reportWord headerSize body arenaBase profileBits frame origin
  physicalFrames alignment teams}

local notation3 (prettyPrint := false) "runRequest" =>
  @PhysicalRunRequest D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work
  plan cube ord p fit order W position ns ne np sites edges ports table words good seeds free count hp
  α ξ calibrated lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body
  arenaBase profileBits frame origin X₀ w digits reserve groups capacity physicalFrames alignment teams
local notation3 (prettyPrint := false) "knownRows" =>
  @IssuedRowsFrameFormula D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work
  plan cube ord p fit order W position ns ne np sites edges ports table words good seeds free count hp
  α ξ calibrated lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body
  arenaBase profileBits frame origin X₀ w digits physicalFrames teams
local notation3 (prettyPrint := false) "nativeRequest" =>
  @physicalRunRequest D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work
  plan cube ord p fit order W position ns ne np sites edges ports table words good seeds free count hp
  α ξ calibrated lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body
  arenaBase profileBits frame origin X₀ w digits reserve groups capacity physicalFrames alignment teams
local notation3 (prettyPrint := false) "nativeFacts" =>
  @issuedRowsFrameProof D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work
  plan cube ord p fit order W position ns ne np sites edges ports table words good seeds free count hp
  α ξ calibrated lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body
  arenaBase profileBits frame origin X₀ w digits physicalFrames alignment teams

private noncomputable def applyKnownSource (runner : runRequest) (facts : knownRows)
    (stable : ∀ x u, ((teams x u).pub 0).val = frame) :=
  fun prep base ownerTable issued i q v hdr startup source =>
    let known := facts prep base ownerTable issued i q v stable
    runner prep base ownerTable issued i q v hdr startup source known.1 known.2

/-- The remaining source on a prepared route has one width and one owner
table. Its visible words and the canonical report refer to the same team. -/
noncomputable def SourceBackedRuns (stable : ∀ x u, ((teams x u).pub 0).val = frame) : Type _ :=
  type_of% (applyKnownSource nativeRequest nativeFacts stable)

/-- Attach already proved source-row and public-frame facts to the raw source.
The owner table and issued assignment are supplied only once. -/
noncomputable def PhysicalRunRequest.withSourceFacts (runner : runRequest) (facts : knownRows)
    (stable : ∀ x u, ((teams x u).pub 0).val = frame) :
    @SourceBackedRuns D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work
  plan cube ord p fit order W position ns ne np sites edges ports table words good seeds free count hp
  α ξ calibrated lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body
  arenaBase profileBits frame origin X₀ w digits reserve groups capacity physicalFrames alignment teams stable :=
  applyKnownSource runner facts stable

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end
