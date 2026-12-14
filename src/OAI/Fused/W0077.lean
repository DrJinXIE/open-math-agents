-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0059
import OAI.Fused.W0035
import OAI.Fused.B0076x4
import OAI.Fused.W0066
import OAI.Fused.W0061
import OAI.Fused.B0324
import OAI.Fused.B0281x1
import OAI.Fused.B0232
import OAI.Fused.B0254
import OAI.Fused.B0339
import OAI.Fused.B0382x1
import OAI.Fused.W0044
import OAI.Fused.W0060

-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedPhaseWindows
section
/-! # One signed clock window on the physical team sequence before the stretch is chosen -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Packing Cover Epoch PackedHistoryCircuit.Normalized TeamScales
open RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock

variable {D m : ℕ} [NeZero D] {L : Type*} [Field L] {e : PaidIdentity L D m} {S : SiteSchedule e}
    {a extra : ℕ} (s : EpochScales S a extra)

/-- The five signed phase windows at the actual team count and per-team batch size.
Each window is shared by all substitutions and profile branches at that length. -/
noncomputable def EpochScales.signedWindows (degree K fixed F H n r : ℕ) : PhaseCharges :=
  let R := teams s.α s.τ (epochCopies S) n
  let ξ := (s.τ:ℝ)/5
  uniformWindows r R (exterior ξ r n) ⌈publicWork a s.α r n R⌉₊
    ⌈localWork a degree s.α ξ r n R⌉₊ K fixed F H

/-- Choose the allowed interval of processor exponents before the candidate circuit or
the public geometry branches are supplied. It pays every phase of the signed evaluator
at the same physical length, batch size and team count. -/
theorem EpochScales.signed_clock_range (degree K fixed F H : ℕ) (ha : 1 ≤ a) :
    ∃ ν : ℝ, 0 < ν ∧ AdmissibleRange ν (fun n r =>
      let c := s.signedWindows degree K fixed F H n r
      c.core+c.before+c.argumentsCalls+c.finish+c.reader ≤ ticks ((s.τ:ℝ)/5) r n) := by
  have ht : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have hα : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  obtain ⟨ν,pos,windows⟩ := eventually_uniformWindows a degree K fixed F H ha hα.le s.alpha_cube
    (by positivity : 0 < (s.τ:ℝ)/5) (by linarith [s.tau_small,s.alpha_small])
  refine ⟨ν,pos,?_⟩
  filter_upwards [windows,eventually_many_teams hα (s.τ:ℝ) (epochCopies_pos S) 1,eventually_ge_atTop 1]
    with n fit enough hn
  intro r hr cap
  exact fit r _ hr enough cap (teams_le (epochCopies_pos S) hn ht.le s.copy_rate)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedSourceWindows
section
/-! # The measured signed source on the selected physical team and grid parameters -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Epoch Packing PackedHistoryCircuit.Normalized TeamScales
open RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock BorderVNP.Cube
open scoped Classical

variable {F : Type} [Field F] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {a extra E d Q A B j : ℕ} {s : EpochScales S a extra}

/-- The genuine source emitter includes the two sorted packet sections after the
routing and control columns. Bounding its interpreter therefore pays their full
word widths, even when most entries are padding. The finish scan may process a
different number of report words on this history. -/
theorem signed_emitted_and_report_words {p d gates pins cables route cells original controls field w reportWords : ℕ}
    {budget : ℝ} (width : 1≤w) (bits : 1≤field)
    (finish : (w+1)*reportWords≤⌈budget⌉₊) :
    let output := cables*3+(route+((cells+(original+cells))+(controls+CellPacketGeometry.Total p d)))
    (GeometryAdviceRate.ticks gates pins output field w : ℝ) ≤ budget →
    (w+1)*max (2^p+2^d) reportWords ≤ ⌈budget⌉₊ ∧ output ≤ ⌈budget⌉₊ := by
  intro output geometry
  have cost : GeometryAdviceRate.ticks gates pins output field w ≤ ⌈budget⌉₊ := by
    exact_mod_cast geometry.trans (Nat.le_ceil budget)
  have columns : CellPacketGeometry.Total p d ≤ output :=
    (Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _)))
  obtain ⟨words,out⟩ := geometrySubarrays_le (k:=gates) (u:=pins) width bits columns
  refine ⟨?_,out.trans cost⟩
  rcases le_total (2^p+2^d) reportWords with h | h
  · simpa only [max_eq_right h] using finish
  · simpa only [max_eq_left h] using words.trans cost

/-- At the chosen grid depth, actual team count, physical word width and stretched
batch, the measured source charges fit the very windows used by the positive
continuation. The public report field can have the sparse scanner's actual size.
The threshold precedes the substituted pin, every public receipt and all reader data. -/
theorem JointSchedule.eventually_signed_source_windows (b : JointSchedule s (E+1) d Q A B j)
    (degree bits rowFactor fixed emitted H : ℕ) (exponent : E+2 ≤ degree) :
    ∀ᶠ n : ℕ in atTop,
    let r := stretch b.ρ n
    let R := b.physical.teamsPred n+1
    let w := b.physical.word n
    let ξ := (s.τ:ℝ)/5
    let V := CoverScale.sites (Cube D) (CoverScale.initialDepth (Cube D) r n)
    let M := max ((epochGrowth S extra)^epochs s.τ n) R
    let Z := Routing.labelCount a s.α n
    let X := exterior ξ r n
    let P := RoutingISA.Evaluator.publicWork a s.α r n R
    let windows := s.signedWindows degree (512*(a+bits+1)) fixed emitted H n r
    ∀ (words k pins outputs field entries cells bundles core powers rectangle reader : ℕ)
        (l : LabelIndex.Layout) (mem : ℕ → ℕ) (weights : GroupWeights.Layout) (teams : TeamNative.Layout)
        (header : HeaderDecode.Layout),
      let geo := GeometryAdviceRate.ticks k pins outputs field w
      let costs := phaseCharges core geo fixed R V entries cells bundles
        (descriptorTicks l mem (Z-1) a weights teams) (declarationTicks header (a-1) bits) l.cableCount (Z^2+X+1)
        emitted H w words powers X rectangle reader
      1+l.cells+l.cableCount+l.deliveryCount ≤ rowFactor*(V+1)*(M+1) → l.labels=Z → 1≤Z →
      weights.cells=l.cells → teams.groups=weights.groups → teams.r+1≤weights.groups → weights.groups≤l.labels →
      header.d=weights.groups → header.a=a → header.cw≤w → header.rw≤w →
      (w+1)*words≤⌈P⌉₊ → outputs≤⌈P⌉₊ → (geo:ℝ)≤P → entries≤R*V → cells≤outputs → bundles≤outputs →
      powers≤r*logWidth r n → rectangle+reader≤r →
      core≤2048*(X+(R+1)^3+(l.deliveryCount+weights.groups.choose 2)+r+1) →
      costs.core≤windows.core ∧ costs.before≤windows.before ∧ costs.argumentsCalls≤windows.argumentsCalls ∧
        costs.finish≤windows.finish ∧ costs.reader≤windows.reader := by
  have hα : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have hτ : 0 ≤ (s.τ:ℝ) := by exact_mod_cast s.tau_pos.le
  have phases := eventually_measuredSourceWindows hα hτ (by linarith [s.tau_small,s.alpha_small] : (s.τ:ℝ)/5 ≤ 1)
    a degree bits rowFactor 1 fixed emitted H s.alpha_cube s.alpha_small.le (by omega) (epochGrowth S extra)
    (epochCopies S) (epochGrowth_bounds S extra).1 (epochCopies_pos S) s.growth.le s.copy_rate
  filter_upwards [phases,b.eventually_lengths 0,eventually_ge_atTop 1] with n all lengths pos
  intro r R w ξ V M Z X P windows words k pins outputs field entries cells bundles core powers rectangle reader
    l mem weights teams header geo costs rows labels alphabet cellsEq groups team groupCount dEq axes cw rw wordCharge
    out paid privateRows cellFit bundlesFit powerFit readerFit coreFit
  have same := (b.sizes pos).1
  have rr : 1 ≤ r := stretch_one ..
  have rM : R ≤ max ((epochGrowth S extra)^epochs s.τ n) (TeamScales.teams s.α s.τ (epochCopies S) n) :=
    same.le.trans (le_max_right ..)
  have cap : (V:ℝ) ≤ (1:ℕ)*r*(n:ℝ)^(9/10:ℝ) := by
    simpa only [Nat.cast_one,one_mul] using lengths.cover.2.2.2.1
  have wordFit : w ≤ logWidth r n^degree := Nat.pow_le_pow_right (GeometryAdviceRate.indexWidths rr pos).1 exponent
  have actual := all r R V (Z-1) w words k pins outputs field entries cells bundles core powers rectangle reader
    l mem weights teams header rr (Nat.succ_pos _) rM cap (by simpa only [←same] using rows) labels (by omega)
    cellsEq groups team groupCount dEq axes cw rw wordFit wordCharge out paid privateRows cellFit bundlesFit powerFit readerFit coreFit
  change _ ≤ (uniformWindows r R X _ _ _ fixed emitted H).core ∧ _ at actual
  simpa only [costs,windows,EpochScales.signedWindows,←same] using actual

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativePositiveSupport
section
/-! # Joint reachability of the complete pre-call stage on the signed exterior -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM CompactMachine CellMacro.Generator BorderVNP.Cube

variable {dim box lanes selectors symbols n w R : ℕ} {gen : Fragment IO}
    (id : TableEntry dim box lanes selectors symbols → ℕ)
local notation "groups" => scheduleGroups dim (Tally.selectorWidth dim selectors lanes)
local notation "args" => signedInputs id (TeamRows.ownedGroups dim box lanes selectors symbols)

/-- Every genuinely accepting evaluation has a complete returning pin and public
preparation. This extraction is independent of the evaluator clock or reader value. -/
noncomputable def prefixOfBody (U : PinStart gen n w)
    (body : Returns (signedBody id) U.pub (install gen n U.routines) U.bank U.memory) : U.Prefix id := by
  let mac := install gen n U.routines
  let parts := (evaluateReturnEquiv U.pub mac epochPlacement groups args signedOccurrences U.bank U.memory U.pins).symm body
  let pin := U.pins parts.1
  let rest := (expansionReturnEquiv U.pub mac pin.val.2.1 pin.val.2.2 epochPlacement groups args signedOccurrences).symm parts.2.1
  exact ⟨parts.1,rest.1⟩

/-- On the joint support any complete local preparation can be used in a full
tuple of genuine preparations at the same exterior. Its report need not agree
with the later private checker or the broadcast subtotal. -/
theorem jointSupport_extend (U : Fin (R+1) → PinStart gen n w) (supported : jointSupport id U)
    (u : Fin (R+1)) (localPrefix : (U u).Prefix id) :
    ∃ all : (v : Fin (R+1)) → (U v).Prefix id, all u=localPrefix := by
  classical
  exact ⟨Function.update (fun v => (supported v).some) u localPrefix,Function.update_self ..⟩

/-- The upper-bound hypothesis for the actual argument return can be established
by considering it in a full tuple on the same supported exterior. -/
theorem jointSupport_extend_arguments (U : Fin (R+1) → PinStart gen n w) (supported : jointSupport id U)
    (u : Fin (R+1)) (b : Fin (U u).guessWidth → Bool) :
    let T := U u
    let mac := install gen n T.routines
    ∀ pre : Returns (beforeRoute epochPlacement groups) T.pub mac (T.pins b).val.2.1 (T.pins b).val.2.2,
    ∀ routeRun : Returns route T.pub mac pre.val.2.1 pre.val.2.2,
    ∀ input : Returns args T.pub mac routeRun.val.2.1 routeRun.val.2.2,
      ∃ all : (v : Fin (R+1)) → (U v).Prefix id,
        (all u).2.val.1 = pre.val.1++(routeRun.val.1++input.val.1) ∧
        (all u).2.val.2=input.val.2 := by
  intro T mac pre routeRun input
  let tail := routeRun.property.seq input.property
  have full := (Runs.block_append_iff (a := [epochPlacement,Packing.Directory.ISA.program,groups]) (b := [route,args])
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)).mpr (pre.property.seq tail)
  let joinedPrefix : T.Prefix id := ⟨b,⟨(pre.val.1++(routeRun.val.1++input.val.1),input.val.2),full⟩⟩
  obtain ⟨all,eqn⟩ := jointSupport_extend id U supported u joinedPrefix
  exact ⟨all,eqn ▸ rfl,eqn ▸ rfl⟩

end RoutingISA.Evaluator.PinStart

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine CellMacro.Generator
open BorderVNP.Cube PackedHistoryCircuit

variable {dim box lanes selectors symbols R r t d link inner n w : ℕ} {Edge : Type}
    (id : TableEntry dim box lanes selectors symbols → ℕ) (gen : Fragment IO)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w)
    (reg : Fin (R+1) → Bank w) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
local notation "mac" => TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)

/-- A team with no complete pre-call prefix contributes zero to the positive signed
product for every cutoff. The proof extracts the prefix from any accepted machine path.
It does not require a cost bound on malformed received packet bytes. -/
theorem positiveMasked_zero_of_prefix_empty (u : Fin (R+1)) (ticks burst clock : ℕ)
    (U : PinStart gen n w) (trace : List (TeamRAM.Event w)) (z : Bank w) (saved : Memory w) :
    let ad := args u
    let F := G.processorFields u pin ext ad.ibase ad.hbase ad.starbase
    let f := G.transferFrame u ad.header ad.dst
    Runs (pub u) mac JointHeader.bootHeader (reg u) (processorMemory F w) trace z saved →
    f.Stable (readings z) → (saved f.dst).val ≠ 0 →
    U.pub=pub u → U.routines=mac → U.bank=Function.update z 10 (saved f.dst) → U.memory=saved →
    ¬ Nonempty (U.Prefix id) → positiveMaskedNativeValue G (signedBody id) mac pub reg args pin ticks burst clock ext u=0 := by
  intro ad F f boot stable positive publicEq routines start memory empty
  by_cases tag : modeTag (w := w) G args pin ext u=0
  · exact ite_eq_left tag
  rw [positiveMaskedNativeValue,ite_eq_right tag]
  let M := processorMachine (signedProgram id) (pub u) mac (reg u) F
  have impossible : IsEmpty (NativePath M ticks burst clock) := by
    constructor
    intro path
    obtain ⟨⟨v,mv,run⟩,_⟩ := (signedProgram_execute_iff id).mp path.property.1
    obtain ⟨z',mz,first,head,_,initial,copy⟩ := Runs.seq_iff.mp boot
    obtain ⟨bs,_,body⟩ := (evaluation_startup_iff f (signedBody id) initial copy stable positive).mp run
    apply empty
    apply Nonempty.intro ∘ U.prefixOfBody id
    refine ⟨(bs,v,mv),?_⟩
    rw [publicEq,routines,start,memory,←siteLibrary_installed gen n]
    exact body
  change nativeValue M ticks burst clock=0
  simp [nativeValue]

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeBootPinStart
section
/-! # The booted signed evaluator before authenticating its shared exterior

The header and each team's pin substitution are available immediately after
the physical copy. The records below can therefore be chosen on every
positive exterior before asking whether all teams reach their private calls.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator RoutingISA.CompactMachine
open PackedHistoryCircuit BorderVNP.Cube CellMacro.Generator JointHeader Routing
open scoped Classical

section Boot

variable {R r t d link inner n w : ℕ} {Edge : Type}
    (gen : Fragment IO) (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w)
    (reg : Fin (R+1) → Bank w) (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (u : Fin (R+1))

local notation3 (prettyPrint := false) "mac" => TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
local notation3 (prettyPrint := false) "ad" => args u
local notation3 (prettyPrint := false) "loc" => G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
local notation3 (prettyPrint := false) "f" => G.transferFrame u (args u).header (args u).dst
local notation3 (prettyPrint := false) "F" => G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase

/-- Actual incoming RAM, header trace and complete pin-return dictionary of one team. -/
structure BootedPinStart where
  /-- Trace of the executed scalar and packet startup and the common-header copy. -/
  trace : List (TeamRAM.Event w)
  /-- Registers after the copy. -/
  out : Bank w
  /-- Memory after the copy. -/
  memory : Memory w
  /-- Execution begins at the actual tape and native initial registers. -/
  boot : Runs (pub u) mac bootHeader (reg u) (processorMemory F w) trace out memory
  /-- Copy registers identify the physical partner and source. -/
  stable : (f).Stable (readings out)
  /-- The first copied word selects evaluation. -/
  positive : (memory (f).dst).val ≠ 0
  /-- The physical mask selects the positive branch. -/
  tagged : modeTag (w := w) G args pin ext u ≠ 0
  /-- The native dispatch prefix's addresses fit the processor word. -/
  frameFit : (pub u 0).val+15 < 2^w
  /-- Pin choices and all native pin returns correspond in both directions. -/
  pins : (Fin (loc).guessWidth → Bool) ≃
    Pins.Return (pub u) (install gen n mac) (Function.update out 10 (memory (f).dst)) memory
  /-- Each pin's actual prepared memory, trace spelling and cost. -/
  outputs : PositivePinOutputs loc pins

variable {gen G pub reg args pin ext u}
variable (B : BootedPinStart gen G pub reg args pin ext u)

/-- The pre-call pin state on the original shared exterior. -/
noncomputable def BootedPinStart.start : PinStart gen n w :=
  ⟨pub u,mac,Function.update B.out 10 (B.memory (f).dst),B.memory,(loc).guessWidth,B.pins⟩

/-- Actual ticks spent at entry to the positive evaluation branch. -/
def BootedPinStart.used : ℕ := traceCost B.trace+2

variable {dim box lanes selectors symbols : ℕ}
    (id : TableEntry dim box lanes selectors symbols → ℕ)

/-- A missing complete pre-call preparation makes this team's native value zero at
every cutoff, including on corrupt exterior payloads. -/
theorem BootedPinStart.zero_of_empty (ticks burst clock : ℕ) (empty : ¬ Nonempty (B.start.Prefix id)) :
    positiveMaskedNativeValue G (signedBody id) mac pub reg args pin ticks burst clock ext u = 0 :=
  positiveMasked_zero_of_prefix_empty id gen G pub reg args pin ext u ticks burst clock B.start
    B.trace B.out B.memory B.boot B.stable B.positive rfl rfl rfl rfl empty

/-- On a jointly reachable exterior the same startup determines the bounded
value of the physically certified team. -/
theorem BootedPinStart.team_value (limit burst : ℕ) (small : B.used ≤ limit)
    (cap : TeamScales.width n (1/2) ≤ burst)
    (C : PositiveContinuation id gen n (pub u) mac B.start.bank B.memory B.pins B.used limit) :
    let team := C.team burst cap B.frameFit
    positiveMaskedNativeValue G (signedBody id) mac pub reg args pin limit burst (n^25) ext u =
      boundedValue (signedBody id) team.pub (install gen n team.routines) team.bank team.memory
        (team.limit-team.used) team.burst (n^25) :=
  positiveMasked_at_boot id gen G pub reg args pin ext u limit burst cap B.trace B.out B.memory
    B.boot B.stable B.positive B.tagged small B.frameFit B.pins C

variable (gen G pub reg args pin ext u)

/-- Construct the actual pre-call state from the executed packet boot. Reads
the mode bit from its copied word and preserves the same returned registers,
memory, and authentic pin guesses for subsequent history decoding. -/
theorem bootedPinStart_of_header {packet : ReferencePacket w d} {offset : ℕ} (tail : List Bool)
    (ready : (ad).Fitted G u packet (pub u) offset) (loops : LoopFits w loc)
    (tag : modeTag (w := w) G args pin ext u ≠ 0) (trace : List (TeamRAM.Event w))
    (out : Bank w) (mem : Memory w)
    (run : Runs (pub u) mac bootHeader (reg u) (processorMemory F w) trace out mem)
    (paid : traceCost trace ≤ jointBudget (ad).advice.count w+(f).readTicks)
    (header : BootHeaderState F f (ad).advice packet (pub u) (true::tail) out mem) :
    ∃ B : BootedPinStart gen G pub reg args pin ext u,
      B.used ≤ jointBudget (ad).advice.count w+(f).readTicks+2 ∧
      B.trace=trace ∧ B.out=out ∧ B.memory=mem := by
  have front := ready.physical.frame
  have endAddr := ready.physical.out
  change (pub u 0).val+31 ≤ (args u).dst at front
  change (args u).dst+(args u).header < 2^w at endAddr
  have regFit : readings (pub u) 0+24 < 2^w := by change (pub u 0).val+24 < 2^w; omega
  have one : 1 < 2^w := by change (pub u 0).val+24 < 2^w at regFit; omega
  have bit := header.header ⟨0,by simp⟩
  change mem ((f).dst+0) = DiagonalResidueRAM.word w 1 at bit
  have positive : (mem (f).dst).val ≠ 0 := by
    rw [Nat.add_zero] at bit
    rw [bit]
    change 1 % 2^w ≠ 0
    rw [Nat.mod_eq_of_lt one]
    decide
  obtain ⟨stride,count,width,_⟩ := ready.pinRoom
  obtain ⟨pins,outputs⟩ := preparePins_exact loc (pub u) (install gen n mac) mem (Function.update out 10 (mem (f).dst))
    header.frame.pins regFit (show 0 < (loc).teams by change 0 < R+1; omega) stride count width loops
  exact ⟨⟨trace,out,mem,run,header.registers,positive,tag,by change (pub u 0).val+24 < 2^w at regFit; omega,
    pins,outputs⟩,Nat.add_le_add_right paid 2,rfl,rfl,rfl⟩

end Boot

section Installed

variable {dim box lanes selectors symbols R r w d link n ec a : ℕ}

/-- Run the actual startup for a shared positive header on the complete
physical exterior. The remaining link bits are unrestricted. Both the
pre-call pin state and the typed packet refer to this same native trace. -/
theorem bootedPinStart_of_common (physical : UniversalMachine.Program)
    (id : TableEntry dim box lanes selectors symbols → ℕ) (gen : Fragment IO)
    (data : SiteData R r 64 32 w a) (packet : Fin (R+1) → ReferencePacket w d)
    (fit : fitsWith physical 64 32 r w a R link n ec) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link) (ext : Exterior R r link → Bool) (u : Fin (R+1))
    (tail : List Bool) (length : (true::tail).length=L.header)
    (common : ∀ b, (L.exteriorEquiv ext).broadcast b = headerBits (true::tail) length) :
    let P := (withStartup (signedBody id)).program
    let G := wiringWith physical P (data.withPacket packet) d link n ec fit
    let ad := args u
    let f := G.transferFrame u ad.header ad.dst
    let loc := G.pinLayout u ad.ibase ad.hbase ad.starbase
    let F := G.processorFields u pin ext ad.ibase ad.hbase ad.starbase
    let pub := data.publicWords
    ad.header=L.header → ad.Fitted G u (packet u) (pub u) (adviceOffsetWith physical r 32 64 w n) →
    LoopFits w loc → modeTag (w := w) G args pin ext u ≠ 0 →
    (pub u 0).val+112 ≤ ad.dst →
    (ad.advice.dst+(packet u).bits.length ≤ ad.dst ∨ ad.dst+ad.header ≤ ad.advice.dst) →
    ∃ B : BootedPinStart gen G pub data.registers args pin ext u,
      B.used ≤ jointBudget ad.advice.count w+f.readTicks+2 ∧
      BootHeaderState F f ad.advice (packet u) (pub u) (true::tail) B.out B.memory := by
  intro P G ad f loc F pub size ready loops tag frameBefore apart
  let mac := TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
  obtain ⟨es,z,mz,run,cost,_,post⟩ := packet_header_runCommonWith physical P data packet link n ec fit u pin
    L (true::tail) length ext common ad.ibase ad.hbase ad.starbase ad.dst (pub u) mac (data.registers u) ad.advice
    (size ▸ ready.operands) (size ▸ ready.physical) (size ▸ ready.gather) ready.extended ready.literalOffset
    ready.packet ready.reference frameBefore (size ▸ apart)
  rw [←size] at cost post
  obtain ⟨B,paid,_,hout,hmem⟩ := bootedPinStart_of_header gen G pub data.registers args pin ext u tail
    ready loops tag es z mz run cost post
  exact ⟨B,paid,hout ▸ hmem ▸ post⟩

end Installed

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenReturnInputs
section
/-! # The retained input of a returned geometry computation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM TeamContraction

/-- Change proven-equal machine inputs without transporting the event list,
final bank or final memory. -/
def Returns.changeInputs {w : ℕ} {c : Code} {p q : Arg → Word w} {a b : TeamOpcode.Macros w 8}
    {s t : Bank w} {m n : Memory w} (ret : Returns c p a s m)
    (publicWords : p=q) (macros : a=b) (registers : s=t) (memory : m=n) :
    Returns c q b t n :=
  ⟨ret.val,by subst q b t n; exact ret.property⟩

/-- The observations used by every later call are the very original ones. -/
theorem Returns.changeInputs_val {w : ℕ} {c : Code} {p q : Arg → Word w} {a b : TeamOpcode.Macros w 8}
    {s t : Bank w} {m n : Memory w} (ret : Returns c p a s m)
    (pub : p=q) (mac : a=b) (bank : s=t) (ram : m=n) :
    (ret.changeInputs pub mac bank ram).val=ret.val := rfl

end RoutingISA.Evaluator

namespace TeamContraction

open VPVNP BurstRAM RoutingISA.Evaluator RoutingISA.Pins

variable {R r t d link inner n w : ℕ} {Edge : Type}
    {G H : Wiring R r t d link inner n Edge} (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool)

/-- A team’s substituted pin width only uses its index and the fixed pin count. -/
theorem Wiring.pinLayout_guessWidth_at (i₀ h₀ s₀ i₁ h₁ s₁ : ℕ) :
    (G.pinLayout u i₀ h₀ s₀).guessWidth=(H.pinLayout u i₁ h₁ s₁).guessWidth := rfl

/-- The literal, exterior and supplied pin bits form the initial memory.
The three later scratch addresses may be chosen independently on both sides. -/
theorem Wiring.processorMemory_at (same : G=H) (i₀ h₀ s₀ i₁ h₁ s₁ : ℕ) :
    let fields := G.processorFields u pin ext i₀ h₀ s₀
    RAMMemory.initialMemory fields.header.length (TeamTapeInputEmit.headerWord w fields.header) =
      processorMemory (H.processorFields u pin ext i₁ h₁ s₁) w := by
  subst H
  rfl

end TeamContraction

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine CellMacro.Generator

/-- The installed evaluator uses the same native routines at the raw startup
and at the pin continuation, independently of the chosen boot witness. -/
theorem BootedPinStart.installed_routines_at {R r t d link inner n w : ℕ} {Edge : Type}
    {gen : Fragment IO} {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w}
    {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses} {pin : Fin d → Bool}
    {ext : Exterior R r link → Bool} {u : Fin (R+1)} (B : BootedPinStart gen G pub reg args pin ext u) :
    install gen n (TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)) =
      install gen n B.start.routines := rfl

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBootedPinLibrary
section
/-! # The installed library of a returned native pin -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator RoutingISA.CompactMachine
open PackedHistoryCircuit BorderVNP.Cube CellMacro.Generator JointHeader Routing

variable {R r t d link inner n w : ℕ} {Edge : Type} {gen : Fragment IO}
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w}
    {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses} {pin : Fin d → Bool}
    {ext : Exterior R r link → Bool} {u : Fin (R+1)} (B : BootedPinStart gen G pub reg args pin ext u)

/-- The installed instruction routines are fixed before any guesses are read. -/
theorem BootedPinStart.start_routines :
    B.start.routines = TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n) := rfl

/-- Identify the installed library by its routines without expanding the instructions. -/
theorem BootedPinStart.installed_routines :
    install gen n B.start.routines = install gen n (TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)) :=
  B.installed_routines_at.symm

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBootedRawPin
section
/-! # The raw substituted row at all the booted signed pin returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open RoutingISA RoutingISA.Pins RoutingISA.Evaluator VPVNP.BurstRAM CellMacro.Generator ProcessorSlots
open scoped Classical

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (ib hb sb : Fin (R+1) → ℕ)

/-- A raw row is guessed by the lead team. The others have an empty local
guess and physically write zero on their entire inactive substitution array. -/
theorem Wiring.substitution_jointGuess (raw : Fin d → Bool) (u : Fin (R+1)) (m : Memory w) :
    let L := G.pinLayout u (ib u) (hb u) (sb u)
    SubstitutionAt L (extendGuess ((G.jointGuess ib hb sb).symm raw u)) m ↔
      SubstitutionAt L (extendGuess raw) m := by
  intro L
  by_cases lead : u=0
  · subst u
    rfl
  · have inactive (i : ℕ) : ¬ L.active i := fun h => lead (Fin.ext h.1)
    simp only [SubstitutionAt,ite_eq_right (inactive _)]

variable {gen : Fragment IO} {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w}
    {args : Fin (R+1) → UnitAddresses} {col : Fin d → Bool} {ext : Exterior R r link → Bool}
    (B : ∀ u, BootedPinStart gen G pub reg args col ext u)

local notation3 (prettyPrint := false) "sub" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "live" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "ref" => fun u => (args u).starbase
local notation3 (prettyPrint := false) "layout" => fun u => G.pinLayout u ((args u).ibase) ((args u).hbase) ((args u).starbase)
local notation3 (prettyPrint := false) "digits" => (G.jointGuess sub live ref).symm

/-- The original raw row of (11.2) is physically present at the exact pin
returns in the joint exterior prefix decomposition. The calling column is
independent of these substituted row bits. -/
theorem ProcessorSlots.BootedPinStart.raw_substitution (raw : Fin d → Bool) (u : Fin (R+1))
    (apart : Separated (layout u)) :
    SubstitutionAt (layout u) (extendGuess raw) ((B u).pins (digits raw u)).val.2.2 := by
  apply (G.substitution_jointGuess sub live ref raw u _).mp
  rw [((B u).outputs (digits raw u)).2.2.2.2]
  intro i hi
  exact preparedMemory_substitute (layout u) _ _ apart le_rfl hi

/-- The immutable raw row survives the actual geometry return at every booted
team when its scratch region starts after the two pin arrays. -/
theorem ProcessorSlots.BootedPinStart.raw_geometry (raw : Fin d → Bool) (u : Fin (R+1))
    (apart : Separated (layout u)) {fresh dest clock o : ℕ} {outputs : Fin o → ℕ}
    {trace : List (TeamRAM.Event w)} {last : Bank w} {mem : Memory w} :
    let chosen := (B u).pins (digits raw u)
    PackedHistoryCircuit.GeometryReturn (pub u) (RoutingISA.CompactMachine.install gen n (B u).start.routines)
      chosen.val.2.1 chosen.val.2.2 fresh dest clock outputs trace last mem →
    (layout u).ibase+(layout u).count ≤ fresh → SubstitutionAt (layout u) (extendGuess raw) mem := by
  intro chosen returned upper
  exact Diagonal.ExternalSew.substitution_geometry (BootedPinStart.raw_substitution G B raw u apart) returned upper

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalParsedProfileReturn
section
/-! # Geometry returns forced by a jointly prepared exterior -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r link : ℕ} {L : WireLayout (R+1) r link} {hdr : List Bool}

/-- All copied broadcast bits equal the parsed header on this exterior, for
arbitrary relay and payload wires. -/
theorem HeaderExterior.broadcast_eq (ext : HeaderExterior L hdr) (len : hdr.length = L.header) (b : Block (R+1)) :
    (L.exteriorEquiv ext.val).broadcast b = headerBits hdr len := by
  funext j
  have whole := ext.property b
  change List.ofFn ((L.exteriorEquiv ext.val).broadcast b) = hdr at whole
  have entry := List.getElem_of_eq (i := j.val) whole (by simp)
  simpa only [List.getElem_ofFn, headerBits] using entry

namespace ProcessorSlots
open RoutingISA.CompactMachine PackedHistoryCircuit

variable {t d inner n w axes box lanes selectors symbols : ℕ} {Edge : Type}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w}
    {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses} {pin : Fin d → Bool}
    {ext : Exterior R r link → Bool} {u : Fin (R+1)}
    (B : BootedPinStart gen G pub reg args pin ext u)

/-- The genuine pin and preparation at this booted team contain a returning
execution of the installed guarded geometry, starting at its actual time-zero RAM. -/
theorem BootedPinStart.profileOfPrefix (p : B.start.Prefix id) :
    let ad := args u
    let fields := G.processorFields u pin ext ad.ibase ad.hbase ad.starbase
    let native := TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
    Nonempty (Returns (withStartup pinGeometry) (pub u) native (reg u) (processorMemory fields w)) := by
  intro ad fields native
  have run : Runs (pub u) (install gen n native) bootHeader (reg u) (processorMemory fields w)
      B.trace B.out B.memory := by
    rw [←siteLibrary_installed gen n]
    exact B.boot
  have geometry := profile_from_preparation (G.transferFrame u ad.header ad.dst) run B.stable B.positive
    B.pins p.1 p.2
  rw [←siteLibrary_installed gen n] at geometry
  exact geometry

end ProcessorSlots
end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPinnedPublicationReturn
section
/-! # The geometry and directory prefix tested by signed declaration guards -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP.BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator RoutingISA.CompactMachine
open PackedHistoryCircuit Packing CellMacro.Generator BorderVNP.Cube JointHeader
open private before_iff from OAI.Fused.W0033

variable {w k : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s : Bank w} {initial : Memory w} {trace out saved} (f : BroadcastFrame)
variable (boot : Runs pub mac bootHeader s initial trace out saved) (stable : f.Stable (readings out))
    (positive : (saved f.dst).val ≠ 0)
    (pins : (Fin k → Bool) ≃ Pins.Return pub mac (Function.update out 10 (saved f.dst)) saved)
    (pinChoices : ∀ v, (pins v).val.1.flatMap TeamRAM.Event.choices = List.ofFn v)
    (profile : (Fin k → Bool) ≃ Returns (withStartup pinGeometry) pub mac s initial)
    (readChoices : ∀ v, (profile v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v)

include boot stable positive pinChoices readChoices in
/-- Publish the authenticated geometry at the actual start of a recorded
preparation. The resulting prefix has empty choice stream, even if the
unchecked declaration or later report will be rejected. -/
theorem pinnedPublicationRun {dim bits : ℕ} (v : Fin k → Bool)
    (p : Returns (beforeRoute epochPlacement (scheduleGroups dim bits)) pub mac (pins v).val.2.1 (pins v).val.2.2)
    {publication : List (TeamRAM.Event w)} {dest : Bank w} {memory : Memory w}
    (publish : Runs pub mac (.seq PrivatePlacement.program Directory.ISA.program)
      (profile v).val.2.1 (profile v).val.2.2 publication dest memory) :
    ∃ es, Runs pub mac (.seq epochPlacement Directory.ISA.program)
      (pins v).val.2.1 (pins v).val.2.2 es dest memory ∧ es.flatMap TeamRAM.Event.choices=[] := by
  obtain ⟨z,m,gs,_,_,geometry,_⟩ := Runs.seq_iff.mp ((before_iff dim bits).mp p.property)
  obtain ⟨state,none,_⟩ := profile_at_pin_return f boot stable positive pins pinChoices profile readChoices v
    ⟨(gs,z,m),geometry⟩
  obtain ⟨z',m',es,ds,eq,slot,directory⟩ := Runs.seq_iff.mp publish
  change (profile v).val.2 = (z,m) at state
  rw [state] at slot
  refine ⟨(gs++es)++ds,(geometry.seq slot).seq directory,?_⟩
  have silent : publication.flatMap TeamRAM.Event.choices = [] :=
    List.flatMap_eq_nil_iff.mpr (fun a ha => (publish.unsigned_events (by decide) a ha).1)
  simpa only [eq, List.flatMap_append, none, List.nil_append] using silent

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPreparedBroadcastGuards
section
/-! # Raw declaration checks on a signed pre-call path at its published directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally LocalRow CubeArena CubeHeaderInstall
open TeamContraction TeamContraction.JointHeader TeamContraction.ProcessorSlots Transmission DiagonalResidueRAM
open CellMacro.Generator PackedHistoryCircuit

variable {w n k : ℕ} {pub : Arg → Word w} {baseMac : TeamOpcode.Macros w 8} {gen : Fragment IO}
    {s : Bank w} {initial : Memory w} {trace out saved} (f : BroadcastFrame)
variable (boot : Runs pub (CompactMachine.install gen n baseMac) bootHeader s initial trace out saved) (stable : f.Stable (readings out))
    (positive : (saved f.dst).val ≠ 0)
    (pinRun : (Fin k → Bool) ≃ Pins.Return pub (CompactMachine.install gen n baseMac) (Function.update out 10 (saved f.dst)) saved)
    (pinChoices : ∀ v, (pinRun v).val.1.flatMap TeamRAM.Event.choices = List.ofFn v)
    (profile : (Fin k → Bool) ≃ Returns (withStartup pinGeometry) pub (CompactMachine.install gen n baseMac) s initial)
    (readChoices : ∀ v, (profile v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v)
variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pins : Pins.Layout} {slotted : Memory w} {base : ℕ}
    {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {widths : I → ℕ}
    (P : SlottedWriter ar D pp lp pins pub slotted base cell id widths)
    (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (rawDecl : Broadcast ar.n ar.header.d ar.header.cap)
    (R X : ℕ)
    (room : PinnedRawInput (ar := ar) (D := D) (pp := pp) (lp := lp) (pub := pub) (slotted := slotted) (base := base)
      f old fresh gates outputs width off ell controls G claims pad rawDecl R X)
local notation3 (prettyPrint := false) "published" => Packing.Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp)
local notation3 (prettyPrint := false) "mac" => CompactMachine.install gen n baseMac

include P room boot stable positive pinChoices readChoices in
/-- A complete pinned native preparation on an arbitrary raw cube broadcast
passes the physical range, minimum and load checks at its actual published
slotted writer, even if the remaining private tests fail. -/
theorem prepared_raw_guards (table : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (v : Fin k → Bool)
    (prep : SignedPreps table pub baseMac gen n _ saved pinRun v)
    {events : List (TeamRAM.Event w)} {reg : Bank w}
    (directory : Runs pub mac (.seq PrivatePlacement.program Packing.Directory.ISA.program)
      (profile v).val.2.1 (profile v).val.2.2 events reg published) :
    declarationInRange rawDecl ∧ declaredMinimum rawDecl ∧ ∃ tr mid selected,
      Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg published tr mid selected ∧
      (∀ j < ar.publicBase, readings selected j=readings published j) ∧
      capacities (weightLayout ar (pub 0).val (readCode (ar.n+1) rawDecl.1)) (teamLayout ar R) X
        (powerHeaderImage ar f.dst (readings selected)) := by
  let stages := (visitsEquiv table pub mac (pinRun v).val.2.1 (pinRun v).val.2.2).symm prep
  obtain ⟨_,run,silent⟩ := pinnedPublicationRun f boot stable positive pinRun pinChoices profile readChoices v
    stages.profile directory
  exact raw_guards P f old fresh gates outputs width off ell controls G claims pad rawDecl R X room run silent stages.profile

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointBootedSupport
section
/-! # The signed processor on the actual jointly prepared exterior -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator RoutingISA.CompactMachine
open PackedHistoryCircuit BorderVNP.Cube CellMacro.Generator JointHeader Routing
open scoped Classical BigOperators

variable {R r t d link inner n w : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))

/-- At every positive shared exterior the header observed on the fixed physical
block starts with the evaluation bit. Every other block supplies these same
digits, including on exteriors which later fail a route or directory check. -/
theorem positive_common_boot_header (hw : 0 < w) (size : ∀ i, (args i).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ i, (G.transferFrame i (args i).header (args i).dst).Fits w (base i))
    (ext : Exterior R r link → Bool) (positive : PositiveExterior G args pin w ext) :
    ∃ tail : List Bool, observed L ext fixed=true::tail ∧
      ∃ length : (true::tail).length=L.header,
        ∀ b, (L.exteriorEquiv ext).broadcast b = headerBits (true::tail) length := by
  obtain ⟨equal,tag,_⟩ := observed_positive G args pin ext L hw size base fit (fun u => (positive u).2) (positive 0).1 fixed
  cases shape : observed L ext fixed with
  | nil => simp [shape] at tag
  | cons v tail =>
    have on : v=true := Option.some.inj (show some v=some true by simpa only [shape,List.head?_cons] using tag)
    subst v
    have length := (congrArg List.length shape).symm.trans (observed_length ..)
    refine ⟨tail,rfl,length,fun b => (equal b).trans ?_⟩
    have digits := observed_bits L ext fixed
    let get := fun s : {l : List Bool // l.length=L.header} => headerBits s.val s.property
    exact digits.symm.trans (congrArg get (Subtype.ext shape : (⟨_,observed_length L ext fixed⟩ : {l : List Bool // l.length=L.header}) = ⟨_,length⟩))

section Installed

variable {dim box lanes selectors symbols a ec : ℕ}

/-- Execute and retain the true boot and pin dictionary on every startup-admitted
exterior, before deciding whether all teams can reach the private call. The stored
header is exactly the original block's observed bits, with no canonicality
requirement on any payload or unused link position. -/
theorem exists_joint_booted_starts (physical : UniversalMachine.Program)
    (id : TableEntry dim box lanes selectors symbols → ℕ) (gen : Fragment IO)
    (data : SiteData R r 64 32 w a) (packet : Fin (R+1) → ReferencePacket w d)
    (fit : fitsWith physical 64 32 r w a R link n ec) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1)) (hw : 0 < w) :
    let G := wiringWith physical (withStartup (signedBody id)).program (data.withPacket packet) d link n ec fit
    let frame := fun u => G.transferFrame u (args u).header (args u).dst
    let loc := fun u => G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
    (∀ u, (args u).header=L.header) →
    (∀ u, (args u).Fitted G u (packet u) (data.publicWords u) (adviceOffsetWith physical r 32 64 w n)) →
    (∀ u, LoopFits w (loc u)) → (∀ u, (data.publicWords u 0).val+112 ≤ (args u).dst) →
    (∀ u, (args u).advice.dst+(packet u).bits.length ≤ (args u).dst ∨
      (args u).dst+(args u).header ≤ (args u).advice.dst) →
    ∃ B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
        BootedPinStart gen G data.publicWords data.registers args pin x.val u,
      ∀ x u, (B x u).used ≤ jointBudget (args u).advice.count w+(frame u).readTicks+2 ∧
        BootHeaderState (G.processorFields u pin x.val (args u).ibase (args u).hbase (args u).starbase)
          (frame u) (args u).advice (packet u) (data.publicWords u) (observed L x.val fixed) (B x u).out (B x u).memory := by
  intro G frame loc size ready loops front apart
  have result (x : {ext // PositiveExterior G args pin w ext}) (u : Fin (R+1)) :
      ∃ B : BootedPinStart gen G data.publicWords data.registers args pin x.val u,
        B.used ≤ jointBudget (args u).advice.count w+(frame u).readTicks+2 ∧
          BootHeaderState (G.processorFields u pin x.val (args u).ibase (args u).hbase (args u).starbase)
            (frame u) (args u).advice (packet u) (data.publicWords u) (observed L x.val fixed) B.out B.memory := by
    obtain ⟨tail,same,length,header⟩ := positive_common_boot_header G args pin L fixed hw size
      (fun u => (data.publicWords u 0).val) (fun u => (ready u).physical) x.val x.property
    rw [same]
    exact bootedPinStart_of_common physical id gen data packet fit args pin L x.val u tail length header
      (size u) (ready u) (loops u) (x.property u).1 (front u) (apart u)
  exact ⟨fun x u => (result x u).choose,fun x u => (result x u).choose_spec⟩

end Installed

namespace BootedPinStart

variable {dim box lanes selectors symbols : ℕ} {gen : Fragment IO}
    (id : TableEntry dim box lanes selectors symbols → ℕ)
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w}
    {args : Fin (R+1) → UnitAddresses} {pin : Fin d → Bool}
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)
local notation "mac" => TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)

/-- The real positive masked contribution of a shared input vanishes when
even one team cannot complete its pre-call preparation. -/
theorem product_zero (limit burst clock : ℕ) (ext : Exterior R r link → Bool)
    (agrees : PositiveExterior G args pin w ext)
    (outside : ¬ PinStart.preCallSupport (fun x u => (B x u).start) id ext) :
    (∏ u, positiveMaskedNativeValue G (signedBody id) mac pub reg args pin limit burst clock ext u)=0 := by
  apply PinStart.product_zero_off_support (fun x u => (B x u).start) ext agrees outside
  exact fun u h => (B ⟨ext,agrees⟩ u).zero_of_empty id limit burst clock h

local notation "active" => PinStart.preCallSupport (fun x u => BootedPinStart.start (B x u)) id
local notation "X" => {ext // PositiveExterior G args pin w ext ∧ active ext}

variable (limit burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (x : {ext // PositiveExterior G args pin w ext ∧
        PinStart.preCallSupport (fun z u => (B z u).start) id ext}) (u : Fin (R+1)),
      let boot := B ⟨x.val,x.property.1⟩ u
      PositiveContinuation id gen n (pub u) (TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n))
        boot.start.bank boot.memory boot.pins boot.used limit)

/-- Use the calibrated continuation only after the tuple of physical prefixes
establishes joint reachability. All earlier pin states and traces are retained. -/
noncomputable def supportedTeam (x : X) (u : Fin (R+1)) : PositiveTeam id gen n w :=
  (next x u).team burst cap (B ⟨x.val,x.property.1⟩ u).frameFit

/-- The supported team has the original booted registers, memory and pin dictionary. -/
theorem supportedTeam_start (x : X) (u : Fin (R+1)) :
    (supportedTeam id B limit burst cap next x u).start = (B ⟨x.val,x.property.1⟩ u).start := rfl

/-- The true signed positive branch, with its exact remaining clock after
bootstrap, on each shared exterior used by the private decoder. -/
theorem supportedTeam_value (paid : ∀ x u, (B x u).used ≤ limit) (x : X) (u : Fin (R+1)) :
    let T := supportedTeam id B limit burst cap next x u
    positiveMaskedNativeValue G (signedBody id) mac pub reg args pin limit burst (n^25) x.val u =
      boundedValue (signedBody id) T.pub (install gen n T.routines) T.bank T.memory
        (T.limit-T.used) T.burst (n^25) :=
  (B ⟨x.val,x.property.1⟩ u).team_value id limit burst (paid _ u) cap (next x u)

end BootedPinStart
end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end
