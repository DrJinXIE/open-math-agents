-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0031
import OAI.Fused.W0040
import OAI.Fused.B0370x1
import OAI.Fused.B0343
import OAI.Fused.W0037
import OAI.Fused.B0294x2
import OAI.Fused.B0308x1
import OAI.Fused.B0305x1
import OAI.Fused.W0036
import OAI.Computability.BorderVNP.CubePhysicalAlignedClaims
import OAI.Fused.B0368x0
import OAI.Fused.B0339
import OAI.Fused.B0382x0
import OAI.Fused.W0008
import OAI.Fused.B0382x1

-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedPublishedInputs
section
/-! # All scheduler input banks on a physically published signed profile -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs LocalRow

variable {w d : ℕ} (task : SignedTaskArena.Layout) (a : StartupArena) (u : Fin a.teams)
    (slot : ℕ) (p : ReferencePacket w d)

/-- Updating ordinary operand nine to the seven-word demand stream commutes
with installing the cube's allocator controls. -/
theorem withDemandBase_routeBank (other : Arg → Word w) (next : ℕ) :
    withDemandBase (task.routeBank a.frame other) next = task.routeBank a.frame (withDemandBase other next) := by
  funext j
  by_cases h : j=9
  · subst j
    simp [withDemandBase,SignedTaskArena.Layout.routeBank,SignedTaskArena.Layout.bootOperand,CubeArena.Layout.bootOperand]
  · simp only [withDemandBase,Function.update_of_ne h,SignedTaskArena.Layout.routeBank]

variable {k : ℕ} {f : BroadcastFrame} {advice : AdviceLayout} {mac : TeamOpcode.Macros w 8}
    {bits : List Bool} {bank : Bank w} {initial prof placed : Memory w} {g : Fin k → Bool}

set_option maxHeartbeats 1200000 in
/-- The actual writer's demand-base update and directory publication preserve
the copied pin source, reference packet, raw header and all five table pointers.
The pointer count can be chosen later from the real published descriptors. -/
theorem BootResidence.signedPublishedInputs (other : Arg → Word w) (origin edges cells gap : ℕ)
    (dir : Directory.Layout) (dst : f.dst=a.broadcastBase) (len : bits.length=a.header)
    (room : task.cube.stop<2^w) (reserve : a.next+7*dir.candidates≤origin) :
    let B := a.operands u slot p
    let pub := B.bank (core (withDemandBase (task.routeBank a.frame other) a.next) origin edges cells)
    let pl := privateLayout a.frame origin edges cells dir.entries dir.description gap
    let tabs := bases origin edges cells dir.entries
    let rows := dir.directory (Directory.ISA.placement (readings placed) tabs.privatePairs)
      (Directory.ISA.placement (readings placed) tabs.livePairs)
    let out := Directory.ISA.publish placed a.frame a.next rows
    B.Fits w → ∀ (F : Pins.ProcessorFields B.layout),
    BootResidence (F:=F) a u slot p f advice pub mac bits initial bank g prof →
    pl.Image (readings prof) dir.entries (readings placed) →
    ProfileRouteInputs F f pub (Pins.extendGuess g) out ∧ BootPins pub f p.extension bits out ∧
      F.header.length=(pub 0).val ∧ ∀ count, TablePointers (task.cube.table a.frame count) (readings out) := by
  intro B pub pl tabs rows out fits F path img
  have base : (pub 0).val=a.frame := B.frameBase_word _ fits
  refine ⟨path.demandInputs a u slot p base dir img reserve,
    path.publishedPins a u slot p base dst len dir img ((Nat.le_add_right ..).trans reserve),
    (routeInput_room a u slot p F).1.trans base.symm,?_⟩
  have same : pub = B.bank (core (task.routeBank a.frame (withDemandBase other a.next)) origin edges cells) :=
    congrArg (fun reg => B.bank (core reg origin edges cells)) (withDemandBase_routeBank task a other a.next)
  rw [same] at path
  intro count
  exact path.demandPointers task a u slot p count (withDemandBase other a.next) origin edges cells room fits img
    ((Nat.le_add_right ..).trans reserve) rows

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeTimedModes
section
/-! # The two physical broadcast modes in the timed signed diagonal contraction -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator TeamScales Filter Diagonal.Layout
open scoped Classical BigOperators

variable {R r t d link inner n w : ℕ} {Edge : Type}

/-- True native value of the installed startup and evaluator, on the original
header determined by the processor input and the external wire assignment. -/
noncomputable def packetNative (G : Wiring R r t d link inner n Edge) (eval : Code) (mac : TeamOpcode.Macros w 8)
    (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (ticks burst clock : ℕ) (ext : Exterior R r link → Bool) (u : Fin (R+1)) : ℤ :=
  let a := args u
  let F := G.processorFields u pin ext a.ibase a.hbase a.starbase
  nativeValue (processorMachine (withStartup eval) (pub u) mac (reg u) F) ticks burst clock

/-- Only the positive branch tag contributes to the evaluator term. Its signed
integer counts the same native program with the same original charged cutoff. -/
noncomputable def positiveMaskedNativeValue (G : Wiring R r t d link inner n Edge) (eval : Code) (mac : TeamOpcode.Macros w 8)
    (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (ticks burst clock : ℕ) (ext : Exterior R r link → Bool) (u : Fin (R+1)) : ℤ :=
  if modeTag (w:=w) G args pin ext u=0 then 0 else packetNative G eval mac pub reg args pin ticks burst clock ext u

/-- On each true physical packet, every nonzero signed native value forces the common
broadcast guard. The proof covers both tags and uses no assumption about success. -/
theorem packetNative_guarded (physical : UniversalMachine.Program) {a e : ℕ} (eval : Code)
    (mac : TeamOpcode.Macros w 8) (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
    (fit : fitsWith physical 64 32 r w a R link n e) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (u : Fin (R+1))
    (he : eval.withoutAccept = true) :
    let P := (withStartup eval).program
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let a := args u
    let f := G.transferFrame u a.header a.dst
    let L := G.pinLayout u a.ibase a.hbase a.starbase
    a.Fitted G u (pack u) (S.publicWords u) (adviceOffsetWith physical r 32 64 w n) →
    packetUnitBudget a.advice.count w f L ≤ S.limit.val →
    packetNative G eval mac S.publicWords S.registers args pin S.limit.val S.burst.val (n^25) ext u ≠ 0 →
      f.Agrees (readings (modeMemory (w:=w) G args pin ext u)) := by
  intro P G a f L ready time nonzero
  let p := pack u
  by_cases zero : modeTag (w:=w) G args pin ext u = 0
  · obtain ⟨stride,count,cap,identity⟩ := ready.pinRoom
    have unit := jointPacket_unit_valueWith physical P S pack link n e fit u pin ext a.header a.dst a.ibase a.hbase a.starbase
      (S.publicWords u) mac (S.registers u) a.advice eval he S.limit.val S.burst.val (n^25)
      ready.operands ready.physical ready.gather ready.extended ready.literalOffset ready.packet ready.reference zero
      stride count cap ready.apart (fun _ => identity) time
    apply mode_agrees_of_unit G args pin ext p.reference ready.physical
    by_contra failed
    exact nonzero (unit.trans (ite_eq_right failed))
  · have small : jointBudget a.advice.count w+f.readTicks+2 ≤ S.limit.val := by
      unfold packetUnitBudget at time
      omega
    have checked := jointPacket_eval_valueWith physical P S pack link n e fit u pin ext a.header a.dst a.ibase a.hbase a.starbase
      (S.publicWords u) mac (S.registers u) a.advice eval he S.limit.val S.burst.val (n^25)
      ready.operands ready.physical ready.gather ready.extended ready.literalOffset ready.packet ready.reference zero small
    by_contra failed
    exact nonzero (checked.1 failed)

/-- A nonzero positive masked coefficient actually ran the selected evaluator
after the common packet copy. Its remaining tick allowance subtracts the physical
prefix already consumed, and the copied header and reference are available in RAM. -/
theorem positiveMasked_residual (physical : UniversalMachine.Program) {a e : ℕ} (eval : Code)
    (mac : TeamOpcode.Macros w 8) (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
    (fit : fitsWith physical 64 32 r w a R link n e) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (u : Fin (R+1)) (he : eval.withoutAccept = true) :
    let P := (withStartup eval).program
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let a := args u
    let f := G.transferFrame u a.header a.dst
    let L := G.pinLayout u a.ibase a.hbase a.starbase
    let F := G.processorFields u pin ext a.ibase a.hbase a.starbase
    let scalar := positiveMaskedNativeValue G eval mac S.publicWords S.registers args pin S.limit.val S.burst.val (n^25) ext u
    a.Fitted G u (pack u) (S.publicWords u) (adviceOffsetWith physical r 32 64 w n) →
    packetUnitBudget a.advice.count w f L ≤ S.limit.val → scalar ≠ 0 →
    modeTag (w:=w) G args pin ext u ≠ 0 ∧ f.Agrees (readings (modeMemory (w:=w) G args pin ext u)) ∧
    ∃ used b mb, used ≤ jointBudget a.advice.count w+f.readTicks+2 ∧ F.ContainsInput mb ∧
      Frame L (readings (S.publicWords u)) (readings mb) ∧
      (∀ j < a.header, readings mb (a.dst+j) = readings (modeMemory (w:=w) G args pin ext u) (f.addr f.partner j)) ∧
      scalar = boundedValue eval (S.publicWords u) mac b mb (S.limit.val-used) S.burst.val (n^25) := by
  intro P G a f L F scalar ready time nonzero
  have tag : modeTag (w:=w) G args pin ext u ≠ 0 := fun zero => nonzero (ite_eq_left zero)
  have live : scalar = packetNative G eval mac S.publicWords S.registers args pin S.limit.val S.burst.val (n^25) ext u :=
    ite_eq_right tag
  have guard := packetNative_guarded physical eval mac S pack fit args pin ext u he ready time (live ▸ nonzero)
  have small : jointBudget a.advice.count w+f.readTicks+2 ≤ S.limit.val := by unfold packetUnitBudget at time; omega
  have replay := jointPacket_eval_valueWith physical P S pack link n e fit u pin ext a.header a.dst a.ibase a.hbase a.starbase
    (S.publicWords u) mac (S.registers u) a.advice eval he S.limit.val S.burst.val (n^25) ready.operands ready.physical
    ready.gather ready.extended ready.literalOffset ready.packet ready.reference tag small
  obtain ⟨used,b,mb,ticks,input,frame,copied,_,eq⟩ := replay.2 guard
  exact ⟨tag,guard,used,b,mb,ticks,input,frame,copied,live.trans eq⟩

/-- The native sum has one reference column and an independent positive-evaluator
contribution. All physical zero-tag and positive-tag products come from actual
finite RAM executions on real installed wires, and mixed successful tags are impossible. -/
theorem eventually_packet_modes {ξ η : ℝ} (hξ : 0 < ξ) (small : ξ ≤ 1) (eta : η ≤ 1-ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ (physical : UniversalMachine.Program) (R r w a d e : ℕ) (eval : Code)
      (mac : TeamOpcode.Macros w 8) (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
      (fit : fitsWith physical 64 32 r w a R (TeamScales.link ξ (R+1) n) n e)
      (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool), eval.withoutAccept = true →
      R+1 ≤ width n η → ticks ξ r n ≤ S.limit.val →
      let G := wiringWith physical (withStartup eval).program (S.withPacket pack) d (TeamScales.link ξ (R+1) n) n e fit
      (∀ u, (args u).Fitted G u (pack u) (S.publicWords u) (adviceOffsetWith physical r 32 64 w n)) →
      (∑ ext, ∏ u, packetNative G eval mac S.publicWords S.registers args pin S.limit.val S.burst.val (n^25) ext u) =
        (if pin = (pack 0).reference then 1 else 0) +
        ∑ ext, ∏ u, positiveMaskedNativeValue G eval mac S.publicWords S.registers args pin S.limit.val S.burst.val (n^25) ext u := by
  filter_upwards [eventually_wired_unit_columnWith hξ small eta,eventually_packetUnitBudget_le_ticks hξ small eta] with n unit budget
  intro physical R r w a d e eval mac S pack fit args pin he bound cutoff G fitted
  let V := packetNative G eval mac S.publicWords S.registers args pin S.limit.val S.burst.val (n^25)
  have agreed (ext : Exterior R r (TeamScales.link ξ (R+1) n) → Bool) (u : Fin (R+1)) (hz : V ext u ≠ 0) :
      (G.transferFrame u (args u).header (args u).dst).Agrees (readings (modeMemory (w:=w) G args pin ext u)) := by
    let a := args u
    let f := G.transferFrame u a.header a.dst
    let L := G.pinLayout u a.ibase a.hbase a.starbase
    have team : (f.teams:ℝ) ≤ (n:ℝ)^η :=
      (Nat.cast_le.mpr bound).trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    have h := fitted u
    have time := budget w d ((S.publicWords u) 0).val (pack u) a.advice f L h.physical rfl team h.packet h.gather.count rfl
    exact packetNative_guarded physical eval mac S pack fit args pin ext u he h (time.trans cutoff) hz
  have split := sum_mode_products G pin args (fun u => ((S.publicWords u) 0).val) (fun u => (fitted u).physical) V agreed
  apply split.trans
  apply congrArg₂ (· + ·)
  · exact unit physical R r w a d e eval mac S pack fit args pin he bound cutoff fitted
  · rfl

/-- Apply the mode decomposition to the sewn signed contraction of the genuine
trusted-clock packet program. The unit-tag part is the Kronecker reference column;
the positive part retains exactly the original finite RAM path clocks and weights. -/
theorem eventually_sewn_packet_modes {Q Γ : Type} [Fintype Q] {m g : ℕ} {ξ η : ℝ}
    (hξ : 0 < ξ) (small : ξ ≤ 1) (eta : η ≤ 1-ξ) (eval : Code) (he : eval.withoutAccept = true)
    (lib : Fin 8 → TeamSite.Macro Q Γ m g) (mark : Fin 8 → Γ) (distinct : ∀ j, (lib j).alphabet.blank ≠ mark j) :
    let P := (withStartup eval).program
    let physical := TeamSite.TimedProcessor.machine P lib mark
    ∀ᶠ t : ℕ in atTop, ∀ (R r w a d e : ℕ) (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
      (fit : fitsWith physical 64 32 r w a R (TeamScales.link ξ (R+1) (t+1)) (t+1) e) (_hr : 0 < r)
      (_geo : TeamSiteConsistency.Geometry r (t+1) ((withStartup eval).slots+1) w S.block.val S.burst.val S.limit.val e),
      w+1 ≤ t+1 → 2+e+Nat.clog 2 r ≤ t+1 →
      TeamTapeInputRoute.comparisonSize (Nat.clog 2 r) e (w+1) ≤ t+1 → S.block.val ≤ t+1 →
      R+1 ≤ width (t+1) η → ticks ξ r (t+1) ≤ S.limit.val →
      ∀ (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool),
        let G := wiringWith physical P (S.withPacket pack) d (TeamScales.link ξ (R+1) (t+1)) (t+1) e fit
        (∀ u, (args u).Fitted G u (pack u) (S.publicWords u) (adviceOffsetWith physical r 32 64 w (t+1))) →
        (∀ ext u j, ((G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase).row j).length ≤ 3*S.block.val) →
        Diagonal.signedContraction G.slot pin =
          (if pin=(pack 0).reference then 1 else 0) +
          ∑ ext, ∏ u, positiveMaskedNativeValue G eval (TeamSiteEvents.macros lib ((t+1)^25+1))
            S.publicWords S.registers args pin S.limit.val S.burst.val ((t+1)^25) ext u := by
  intro P physical
  filter_upwards [TeamSite.TimedProcessor.eventually_sewn_contraction P lib mark distinct,
    (tendsto_add_atTop_nat 1).eventually (eventually_packet_modes hξ small eta)] with t sewn modes
  intro R r w a d e S pack fit hr geo hw hd hL hblock hteams hlimit args pin G fitted own
  let mac : TeamOpcode.Macros w 8 := TeamSiteEvents.macros lib ((t+1)^25+1)
  have machineValue := sewn R r w a d (TeamScales.link ξ (R+1) (t+1)) e (S.withPacket pack) fit hr geo hw hd hL hblock pin
    (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) own
  have split := modes physical R r w a d e eval mac S pack fit args pin he hteams hlimit fitted
  exact machineValue.trans split

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveHeaderRead
section
/-! # All common-header coordinates of a nonzero physical evaluation product -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Pins RoutingISA.Evaluator ProcessorSlots Routing
open scoped BigOperators Classical

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
  (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)

/-- Original RAM word at a given position in the team's physical reference block. -/
noncomputable def headerReading (u : Fin (R+1)) (i : ℕ) : ℕ :=
  let f := G.transferFrame u (args u).header (args u).dst
  readings (modeMemory (w:=w) G args pin ext u) (f.addr f.partner i)

/-- Two accepted broadcasts agree at each physically reserved coordinate, through
the actual words shared by the two team input images. -/
theorem headerReading_eq {u v : Fin (R+1)} {base : ℕ} (i : ℕ)
    (fu : (G.transferFrame u (args u).header (args u).dst).Fits w base)
    (iu : i < (args u).header) (iv : i < (args v).header)
    (hu : (G.transferFrame u (args u).header (args u).dst).Agrees (readings (modeMemory (w:=w) G args pin ext u)))
    (hv : (G.transferFrame v (args v).header (args v).dst).Agrees (readings (modeMemory (w:=w) G args pin ext v))) :
    headerReading (w:=w) G args pin ext u i = headerReading (w:=w) G args pin ext v i := by
  by_cases same : u=v
  · rw [same]
  let p : Fin (r*link) := ⟨i,by simpa only [BroadcastFrame.capacity,Wiring.transferFrame,Nat.mul_comm] using iu.trans_le fu.cap⟩
  let A := G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase
  let B := G.processorFields v pin ext (args v).ibase (args v).hbase (args v).starbase
  have shared := G.read_exterior_swap u v same pin ext _ _ _ _ _ _ (processorMemory A w) (processorMemory B w)
    (A.containsInput_initial w) (B.containsInput_initial w) p
  exact (hu v v.isLt (fun eq => same (Fin.ext eq.symm)) i iu).symm.trans
    ((congrArg Fin.val shared).trans (hv u u.isLt (fun eq => same (Fin.ext eq)) i iv))

/-- Every reference word is the bit of any chosen physical block, on the genuine
initial RAM image of the team. Hence there is one common entire bit list. -/
theorem headerReading_observed (L : WireLayout (R+1) r link) (hw : 0 < w)
    (width : ∀ u, (args u).header = L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (guard : ∀ u, (G.transferFrame u (args u).header (args u).dst).Agrees (readings (modeMemory (w:=w) G args pin ext u)))
    (fixed : Block (R+1)) (u : Fin (R+1)) (i : Fin L.header) :
    headerReading (w:=w) G args pin ext u i = ((L.exteriorEquiv ext).broadcast fixed i).toNat := by
  let lo := fixed.val.1
  let hi := fixed.val.2
  have lohi : lo < hi := fixed.property
  have near := headerReading_eq G args pin ext i.val (fit u) (i.isLt.trans_eq (width u).symm)
    (i.isLt.trans_eq (width lo).symm) (guard u) (guard lo)
  let A := G.processorFields lo pin ext (args lo).ibase (args lo).hbase (args lo).starbase
  have read := G.read_message_header L lo hi lohi.ne pin ext _ _ _ (processorMemory A w) (A.containsInput_initial w) hw i
  have edge : blockOf lo hi lohi.ne = fixed := by apply Subtype.ext; simp [blockOf,lohi,lo,hi]
  rw [edge] at read
  have same := guard lo hi hi.isLt (fun eq => lohi.ne (Fin.ext eq.symm)) i.val (i.isLt.trans_eq (width lo).symm)
  exact near.trans (same.symm.trans read)

/-- All positive agreeing teams read the same observed list, beginning with the
positive tag. Every equality refers to the original physical processor RAM. -/
theorem observed_positive (L : WireLayout (R+1) r link) (hw : 0<w)
    (sizes : ∀ i, (args i).header = L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ i, (G.transferFrame i (args i).header (args i).dst).Fits w (base i))
    (guards : ∀ i, (G.transferFrame i (args i).header (args i).dst).Agrees (readings (modeMemory (w:=w) G args pin ext i)))
    (tag : modeTag (w:=w) G args pin ext 0 ≠ 0) (fixed : Block (R+1)) :
    (∀ b, (L.exteriorEquiv ext).broadcast b = (L.exteriorEquiv ext).broadcast fixed) ∧
      (JointHeader.observed L ext fixed).head? = some true ∧
      ∀ u (j : Fin L.header), headerReading (w:=w) G args pin ext u j = ((L.exteriorEquiv ext).broadcast fixed j).toNat := by
  have read := headerReading_observed G args pin ext L hw sizes base fit guards
  have room := (fit 0).branch.trans_eq (sizes 0)
  have first := read fixed 0 ⟨0,room⟩
  change modeTag (w:=w) G args pin ext 0 = _ at first
  have on : (L.exteriorEquiv ext).broadcast fixed ⟨0,room⟩ = true := by
    cases z : (L.exteriorEquiv ext).broadcast fixed ⟨0,room⟩ with
    | false => exact (tag (first.trans (congrArg Bool.toNat z))).elim
    | true => rfl
  refine ⟨?_,?_,read fixed⟩
  · intro b
    funext j
    exact (show Function.Injective Bool.toNat by decide) ((read b 0 j).symm.trans (read fixed 0 j))
  · change (List.ofFn ((L.exteriorEquiv ext).broadcast fixed)).head? = some true
    rw [List.head?_eq_some_head (by simp [room.ne']),List.head_ofFn]
    exact congrArg some on

namespace ProcessorSlots

/-- A nonzero product of the actual positive evaluators determines the full common
header on every unordered block. Every true residual native machine received exactly
that copied list, with the tick charge subtracted from its original window. -/
theorem positive_product_header (physical : UniversalMachine.Program) {a e : ℕ} (eval : Code)
    (mac : TeamOpcode.Macros w 8) (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
    (fit : fitsWith physical 64 32 r w a R link n e) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (L : WireLayout (R+1) r link)
    (fixed : Block (R+1)) (hw : 0 < w) (width : ∀ u, (args u).header = L.header) (he : eval.withoutAccept = true) :
    let P := (withStartup eval).program
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let val := positiveMaskedNativeValue G eval mac S.publicWords S.registers args pin S.limit.val S.burst.val (n^25) ext
    let bits := JointHeader.observed L ext fixed
    (∀ u, (args u).Fitted G u (pack u) (S.publicWords u) (adviceOffsetWith physical r 32 64 w n)) →
    (∀ u, packetUnitBudget (args u).advice.count w (G.transferFrame u (args u).header (args u).dst)
      (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase) ≤ S.limit.val) →
    (∏ u, val u) ≠ 0 →
    (∀ b, (L.exteriorEquiv ext).broadcast b = JointHeader.headerBits bits (JointHeader.observed_length ..)) ∧
      bits.head? = some true ∧ ∀ u, let f := G.transferFrame u (args u).header (args u).dst
        ∃ used bank mem, used ≤ jointBudget (args u).advice.count w+f.readTicks+2 ∧
          (G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase).ContainsInput mem ∧
          Frame (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase) (readings (S.publicWords u)) (readings mem) ∧
          JointHeader.FlatAt mem (args u).dst bits ∧
          val u = boundedValue eval (S.publicWords u) mac bank mem (S.limit.val-used) S.burst.val (n^25) := by
  intro P G val bits fitted time nz
  have live (u : Fin (R+1)) : val u ≠ 0 := fun hz => nz (Finset.prod_eq_zero (Finset.mem_univ u) hz)
  have residual := fun u => positiveMasked_residual physical eval mac S pack fit args pin ext u he (fitted u) (time u) (live u)
  obtain ⟨common,active,read⟩ := observed_positive G args pin ext L hw width (fun u => ((S.publicWords u) 0).val)
    (fun u => (fitted u).physical) (fun u => (residual u).2.1) (residual 0).1 fixed
  refine ⟨fun b => (common b).trans (JointHeader.observed_bits ..).symm,active,?_⟩
  · intro u f
    obtain ⟨used,bank,mem,ticks,physical',frame,copied,eq⟩ := (residual u).2.2
    refine ⟨used,bank,mem,ticks,physical',frame,JointHeader.flatAt_of_values hw mem (args u).dst bits ?_,eq⟩
    intro i
    have j : i.val < L.header := i.isLt.trans_eq (JointHeader.observed_length ..)
    exact (copied i.val (j.trans_eq (width u).symm)).trans ((read u ⟨i.val,j⟩).trans (by simp [bits,JointHeader.observed]))

end ProcessorSlots
end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveHeaderSyntax
section
/-! # Parsing the full physical positive header at its exact reserved width -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP.BurstRAM Cube.Physical Cube.DeclarationBits

/-- The three fields after the positive tag. The cube declaration uses only its
actual upper-triangle spelling. The final bank has one word per team and tally coordinate. -/
@[ext] structure PositiveFields (reserve axes groups cap teams dim tally : ℕ) where
  /-- Padded profile bank read by the geometry guard. -/
  profile : Fin reserve → Bool
  /-- Raw coordinate and all compact row declarations, before semantic checks. -/
  cube : Broadcast axes groups cap
  /-- All transmitted little-endian subtotal bits in row-major order. -/
  subtotals : Fin (teams*dim*tally) → Bool

namespace PositiveFields

variable {reserve axes groups cap teams dim tally : ℕ}
local notation "Fields" => PositiveFields reserve axes groups cap teams dim tally

/-- Full positive-header length including its single branch bit. -/
def width (reserve axes groups cap teams dim tally : ℕ) :=
  1+reserve+Cube.DeclarationBits.length axes groups cap+teams*dim*tally

/-- Raw input bits of this header, before evaluating any guessed field. -/
def bits (p : Fields) : List Bool :=
  true :: (List.ofFn p.profile ++ (Cube.DeclarationBits.spelling p.cube ++ List.ofFn p.subtotals))

theorem bits_length (p : Fields) : p.bits.length = width reserve axes groups cap teams dim tally := by
  simp only [bits,List.length_cons,List.length_append,List.length_ofFn,Cube.DeclarationBits.spelling_length,width]
  omega

private def listWord {width : ℕ} (xs : List Bool) (h : xs.length = width) (j : Fin width) : Bool :=
  xs[j.val]'(j.isLt.trans_eq h.symm)

private theorem ofFn_listWord {width : ℕ} (xs : List Bool) (h : xs.length = width) : List.ofFn (listWord xs h) = xs := by
  subst width
  exact List.ofFn_get xs

private theorem ofFn_wordEquiv (c : Broadcast axes groups cap) :
    List.ofFn (Cube.DeclarationBits.wordEquiv axes groups cap c) = Cube.DeclarationBits.spelling c :=
  ofFn_listWord _ (Cube.DeclarationBits.spelling_length c)

/-- Equal complete physical headers have equal raw profile, cube fields and subtotal bits. -/
theorem bits_injective : Function.Injective (bits (reserve:=reserve) (axes:=axes) (groups:=groups) (cap:=cap)
    (teams:=teams) (dim:=dim) (tally:=tally)) := by
  intro p q h
  have eq := (List.cons.inj h).2
  have cut := List.append_inj eq (by simp)
  have rest := List.append_inj cut.2 (by simp [Cube.DeclarationBits.spelling_length])
  exact PositiveFields.ext (List.ofFn_inj.mp cut.1) (Cube.DeclarationBits.spelling_injective rest.1)
    (List.ofFn_inj.mp rest.2)

/-- Every positive physical header of exactly the specified length has precisely
one raw parse, even when its cube codes or tally numbers are invalid. -/
theorem unique_parse (raw : List Bool) (size : raw.length = width reserve axes groups cap teams dim tally)
    (tag : raw.head? = some true) : ∃! p : Fields, p.bits = raw := by
  cases raw with
  | nil => simp at tag
  | cons first rest =>
    obtain rfl : first = true := by simpa using tag
    let D := Cube.DeclarationBits.length axes groups cap
    let x := rest.take reserve
    let y := (rest.drop reserve).take D
    let z := (rest.drop reserve).drop D
    have len : rest.length = reserve + D + teams*dim*tally := by simp only [List.length_cons,width] at size; dsimp [D]; omega
    have hx : x.length = reserve := by simp [x,len]; omega
    have hy : y.length = D := by simp [y,len]; omega
    have hz : z.length = teams*dim*tally := by simp [z,len]
    let cube := (Cube.DeclarationBits.wordEquiv axes groups cap).symm (listWord y hy)
    let p : Fields := ⟨listWord x hx,cube,listWord z hz⟩
    have hc : Cube.DeclarationBits.spelling cube = y := by
      rw [← ofFn_wordEquiv cube]
      exact (congrArg List.ofFn ((Cube.DeclarationBits.wordEquiv axes groups cap).apply_symm_apply _)).trans
        (ofFn_listWord y hy)
    have whole : p.bits = true :: rest := by
      change true :: (List.ofFn (listWord x hx) ++ (Cube.DeclarationBits.spelling cube ++ List.ofFn (listWord z hz))) = _
      rw [ofFn_listWord,hc,ofFn_listWord]
      simp [x,y,z]
    exact ⟨p,whole,fun q h => bits_injective (h.trans whole.symm)⟩

/-- The actual row-major fields fed to the tally bit decoder. -/
def tallyWords (p : Fields) := splitFields tally (teams*dim) (List.ofFn p.subtotals)

theorem tallyWords_flatten (p : Fields) : p.tallyWords.flatten = List.ofFn p.subtotals :=
  splitFields_flatten tally (teams*dim) _ List.length_ofFn

theorem tallyWords_length (p : Fields) : p.tallyWords.length = teams*dim := by simp [tallyWords,splitFields]

theorem tallyWords_width (p : Fields) : ∀ xs ∈ p.tallyWords, xs.length = tally :=
  splitFields_width tally (teams*dim) _ List.length_ofFn

/-- Read all three fields at the real addresses written by the physical startup copy. -/
theorem copied {w : ℕ} (hw : 0<w) (p : Fields) {mem : Memory w} {dst : ℕ} (h : FlatAt mem dst p.bits) :
    PackedHistoryCircuit.profileRAM mem dst = p.profile ∧
      FlatAt mem (dst+1+reserve) (Cube.DeclarationBits.spelling p.cube) ∧
      DiagonalTallyBits.WordsAt mem (dst+1+reserve+Cube.DeclarationBits.length axes groups cap) p.tallyWords := by
  have tail := FlatAt.right (xs:=[true]) (ys:=List.ofFn p.profile ++ (Cube.DeclarationBits.spelling p.cube ++ List.ofFn p.subtotals)) h
  have dcl : FlatAt mem (dst+1+reserve) (Cube.DeclarationBits.spelling p.cube ++ List.ofFn p.subtotals) := by
    simpa only [List.length_ofFn,List.length_cons,List.length_nil] using tail.right
  refine ⟨?_,dcl.left,?_⟩
  · funext i
    have hi := tail.left ⟨i.val,by simp⟩
    change mem (dst+1+i.val) = DiagonalResidueRAM.word w (List.ofFn p.profile)[i.val].toNat at hi
    simp only [List.getElem_ofFn] at hi
    change decide ((mem (dst+1+i.val)).val=1) = p.profile i
    rw [hi,DiagonalResidueRAM.word_val _ _ ((Bool.toNat_lt _).trans_le (Nat.one_lt_two_pow hw.ne'))]
    cases p.profile i <;> rfl
  · apply fieldsFromFlat hw
    rw [tallyWords_flatten]
    simpa only [Cube.DeclarationBits.spelling_length] using dcl.right

end PositiveFields
end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallySignedHeaderSeed
section
/-! # The real signed reference packet and copied subtotal header at startup -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM DiagonalTallyRAM DiagonalResidueRAM PackedHistoryCircuit
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader Packing

variable {w reserve axes groups cap width : ℕ} (l : Layout)
variable (p : PositiveFields reserve axes groups cap l.cube.teams l.dim width)
variable (pub : Arg → Word w) (raw team : ℕ)

/-- All post-cell reads supplied by the parsed boot image, apart from the packet
lookup tables and count published by subsequent native stages. -/
structure HeaderSeed (mem : Memory w) : Prop where
  /-- Length-only allocator words, including the machine's real word width. -/
  seed : SelectedSeed l.after pub mem raw l.dim l.cube.teams team width
  /-- The true dimension preceding the scalar positions in the cube suffix. -/
  parameters : (mem ((pub 0).val+95)).val=l.p.parameters
  /-- The entire transmitted claim in its native packed-word input format. -/
  subtotal : DiagonalTallyBits.WordsAt mem raw p.tallyWords

/-- Physical addresses read from the original signed header before the tally
evaluation. The second interval contains one RAM word per transmitted bit. -/
def headerSeedRead (frame raw length x : ℕ) : Prop :=
  (∃ i ∈ [33,34,36,38,39,40,44,95,101], x=frame+i) ∨ (raw ≤ x ∧ x<raw+length)

theorem headerSeedRead_below {frame raw length x floor : ℕ} (read : headerSeedRead frame raw length x)
    (frameFit : frame+112 ≤ floor) (rawFit : raw+length ≤ floor) : x<floor := by
  rcases read with ⟨i,hi,rfl⟩ | bounds
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    omega
  · omega

theorem headerSeedRead_other {frame raw length x j : ℕ} (read : headerSeedRead frame raw length x)
    (lower : frame+112 ≤ raw) (small : j<112) (away : j ∉ [33,34,36,38,39,40,44,95,101]) : x≠frame+j := by
  rcases read with ⟨i,hi,rfl⟩ | bounds
  · exact fun eq => away (Nat.add_left_cancel eq ▸ hi)
  · omega

/-- The retained original words suffice even on a history with an arbitrary
common claim. The last column has exactly the width in the parsed header. -/
theorem HeaderSeed.transfer {m mt : Memory w} (s : HeaderSeed l p pub raw team m)
    (kept : ∀ x,headerSeedRead (pub 0).val raw (l.cube.teams*l.dim*width) x → mt x=m x) :
    HeaderSeed l p pub raw team mt := by
  have field (i : ℕ) (hi : i ∈ [33,34,36,38,39,40,44,95,101]) :
      mt ((pub 0).val+i)=m ((pub 0).val+i) := kept _ (Or.inl ⟨i,hi,rfl⟩)
  obtain ⟨⟨dim,localAddr⟩,⟨rawAddr,teams,teamID,wid⟩,⟨descriptors,machineWidth⟩⟩ := s.seed
  refine ⟨⟨⟨field 33 (by decide) ▸ dim,field 34 (by decide) ▸ localAddr⟩,
    ⟨field 36 (by decide) ▸ rawAddr,field 38 (by decide) ▸ teams,field 39 (by decide) ▸ teamID,field 40 (by decide) ▸ wid⟩,
    ⟨field 44 (by decide) ▸ descriptors,field 101 (by decide) ▸ machineWidth⟩⟩,field 95 (by decide) ▸ s.parameters,?_⟩
  apply DiagonalTallyBits.words_congr _ _ raw width _ s.subtotal p.tallyWords_width
  intro x lo hi
  exact kept x (Or.inr ⟨lo,p.tallyWords_length ▸ hi⟩)

/-- The actual return of the positive-header boot installs all tally fields
and copies the arbitrary parsed bits from the physical reference blocks. -/
theorem headerSeed_boot {d : ℕ} {L : Pins.Layout} {F : Pins.ProcessorFields L} {f : BroadcastFrame}
    {A : AdviceLayout} {ref : ReferencePacket w d} {state : Bank w} {mem : Memory w}
    (old : Fin 81 → Word w) (D : Directory.Layout) (origin edges cells fresh profile gates outputs geomWidth off ell : ℕ)
    (rawAt : raw=f.dst+1+reserve+Cube.DeclarationBits.length axes groups cap)
    (literal : ref.extension = signedProfileExtension l old D origin edges cells raw team width fresh profile gates outputs geomWidth off ell)
    (boot : BootHeaderState F f A ref pub p.bits state mem)
    (dimFit : l.dim<2^w) (localFit : l.after.localBase<2^w) (rawFit : raw<2^w)
    (teamsFit : l.cube.teams<2^w) (member : team<l.cube.teams) (widthFit : width ≤ w) (wpos : 0<w) :
    HeaderSeed l p pub raw team mem := by
  let previous := fun k => (l.cube.extension old ⟨min (k-31) 80,by omega⟩).val
  have atField (i : Fin 81) (h : i.val+31 ∈ [33,34,35,36,38,39,40,44,45,46,71,80,89,90,95])
      (fit : l.reportFields raw team width previous (31+i.val)<2^w) :
      (mem ((pub 0).val+(31+i.val))).val=l.reportFields raw team width previous (31+i.val) := by
    rw [←Nat.add_assoc,boot.extension,literal]
    exact signedProfileExtension_report l old D origin edges cells raw team width fresh profile gates outputs geomWidth off ell i h fit
  have machine : (mem ((pub 0).val+101)).val=w := by
    change (mem ((pub 0).val+31+(70 : Fin 81).val)).val=w
    rw [boot.extension,literal,signedProfileExtension_geometry]
    exact Nat.mod_eq_of_lt Nat.lt_two_pow_self
  have addr : l.after.descriptors < 2^w := by
    apply lt_of_le_of_lt _ localFit
    unfold DiagonalTallyAllocation.AfterTasks.localBase DiagonalTallyAllocation.AfterTasks.fresh
    omega
  refine ⟨⟨⟨atField 2 (by decide) dimFit,atField 3 (by decide) localFit⟩,
    ⟨atField 5 (by decide) rawFit,atField 7 (by decide) teamsFit,atField 8 (by decide) (member.trans teamsFit),
      atField 9 (by decide) (widthFit.trans_lt Nat.lt_two_pow_self)⟩,⟨atField 13 (by decide) addr,machine⟩⟩,?_,?_⟩
  · exact atField 64 (by decide) ((Nat.le_add_right l.p.parameters l.p.report.gadgets).trans_lt dimFit)
  · exact rawAt ▸ (p.copied wpos boot.header).2.2

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveHeaderClaims
section
/-! # Header fields forced by actual distributed declaration and subtotal scans -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader.PositiveFields

open VPVNP.BurstRAM RoutingISA _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Physical.Owned Cube.TeamRows DiagonalResidueRAM
open DiagonalTallyMaterialize (Operand)

variable {reserve axes groups cap teams dim tally w : ℕ}
local notation "Fields" => PositiveFields reserve axes groups cap teams dim tally

/-- Numerical contents of the proposed physical subtotal words, including guesses
that a subsequent tally check will reject. -/
def rawCounts (p : Fields) (u : Fin teams) (c : Fin dim) : ℕ :=
  (DiagonalTallyRAM.fieldWord tally p.tallyWords u c).val

/-- Every exact-width raw subtotal suffix is already the little-endian encoding
of its unverified numerical values. This allows geometry reconstruction to run
on an arbitrary parsed header before any claimed subtotal has been checked. -/
theorem tallyWords_rawCounts (p : Fields) : p.tallyWords = DiagonalTallyRAM.broadcast tally p.rawCounts := by
  have bound (u : Fin teams) (c : Fin dim) : p.rawCounts u c < 2^tally :=
    (DiagonalTallyRAM.fieldWord tally p.tallyWords u c).isLt
  have eq (u : Fin teams) (c : Fin dim) : DiagonalTallyRAM.fieldWord tally p.tallyWords u c = word tally (p.rawCounts u c) :=
    Fin.ext (word_val _ _ (bound u c)).symm
  apply (DiagonalTallyRAM.unique_broadcast p.rawCounts le_rfl bound).unique
  · exact ⟨p.tallyWords_length,p.tallyWords_width,eq⟩
  · exact ⟨field_count p.rawCounts tally,field_width p.rawCounts tally,DiagonalTallyRAM.fieldWord_broadcast _ bound⟩

/-- No extra bit follows the last subtotal digit in the parsed positive branch. -/
theorem bits_eq_emitted (p : Fields) :
    p.bits = Cube.RouteRecords.emittedHeader p.profile p.cube tally p.rawCounts 0 := by
  simp only [bits,Cube.RouteRecords.emittedHeader,padded,evaluation,JointHeader.spelling,
    List.replicate_zero,List.append_nil,List.append_assoc,← tallyWords_rawCounts,tallyWords_flatten]

/-- Native signed allocator and subtotal returns at every team force all of the
original received words, including every transmitted digit of every local count. -/
theorem tally_of_returns (p : Fields) (rows : Fin teams → Fin dim → ℕ)
    (fit : tally ≤ w) (bounded : ∀ i c, rows i c < 2^tally) (arenas : Fin teams → DiagonalTallyRAM.Arena)
    (pub : Fin teams → Arg → Word w) (mac : Fin teams → TeamOpcode.Macros w 8) (state : Fin teams → Bank w)
    (mem : Fin teams → Memory w) (os : Fin teams → List Operand) (ptr : Fin teams → ℕ)
    (dimensions : ∀ i, (arenas i).dim = dim) (team : ∀ i, (arenas i).team = i.val)
    (source : ∀ i, DiagonalTallyRAM.AlignedAllocationInput (arenas i) (pub i) (mem i) (os i) p.tallyWords (ptr i))
    (actual : ∀ i (c : Fin dim), (arenas i).localRow (os i) c.val = rows i c)
    (returns : ∀ i, ∃ es t mt, Runs (pub i) (mac i) DiagonalTallyRAM.alignedAllocateAndEvaluate (state i) (mem i) es t mt) :
    List.ofFn p.subtotals = (DiagonalTallyRAM.broadcast tally rows).flatten := by
  rw [← tallyWords_flatten]
  exact congrArg List.flatten (DiagonalTallyRAM.broadcast_of_aligned_runs rows p.tallyWords p.tallyWords_length
    p.tallyWords_width fit bounded arenas pub mac state mem os ptr dimensions team source actual returns)

variable {blocks b h K s : ℕ}
local notation "cubeCap" => declarationCap axes groups blocks b h s

/-- The native row checks and the returned public least-coordinate scan force
every raw cube declaration bit, including when a code word has surplus range. -/
theorem cube_of_returns (p : PositiveFields reserve axes groups cubeCap teams dim tally)
    (select : Packet axes groups blocks → Selector axes K h) (axis : Fin (axes+1))
    (coord : readCode (axes+1) p.cube.1 = axis.val) (owner : Fin groups → Fin teams)
    (pub : Fin teams → Arg → Word w) (mac : Fin teams → TeamOpcode.Macros w 8)
    (checks : CheckedScans owner pub mac (axis,fun row j => readCode _ (p.cube.2 row j)) select b s)
    (labels : groups^(axes+1) ≤ 2^w) (packets : packetTrials axes groups blocks*(h*s) < 2^w)
    (capacity : cubeCap < 2^w) {arg : Arg → Word w} {routines : TeamOpcode.Macros w 8}
    {r : Bank w} {m : Memory w} {es t mt}
    (minimum : Runs arg routines CubeLengths.publicMinimum r m es t mt) (fit : CubeLengths.Fits w (readings arg) (readings m))
    (shape : (CubeLengths.layout (readings arg) (readings m)).entries = groups*groups*(axes+1))
    (directions : (CubeLengths.layout (readings arg) (readings m)).coordinates = axes+1)
    (index : (CubeLengths.layout (readings arg) (readings m)).chosen = axis.val)
    (table : CubeLengths.StoredRows (readings m) (CubeLengths.layout (readings arg) (readings m)).claimed
      (fun row j => readCode _ (p.cube.2 row j))) : p.cube = Cube.Physical.broadcast b s select :=
  (passesBroadcast_iff b s select p.cube).mp ⟨axis,coord,
    (checks.passes labels packets capacity minimum fit shape directions index table).1⟩

/-- Fixed reconstructed source history, selector tuple and actual subtotal rows
determine the entire physical header. -/
theorem emitted_of_checked {I : Type*} {valid : (Fin reserve → Bool) → Prop} (encode : I ≃ {x // valid x})
    (p : PositiveFields reserve axes groups cubeCap teams dim tally) (history : I) (accept : valid p.profile)
    (source : encode.symm ⟨p.profile,accept⟩ = history) (select : Packet axes groups blocks → Selector axes K h)
    (rows : Fin teams → Fin dim → ℕ) (cube : p.cube = Cube.Physical.broadcast b s select)
    (bank : List.ofFn p.subtotals = (DiagonalTallyRAM.broadcast tally rows).flatten) :
    p.bits = Cube.RouteRecords.emittedHeader (encode history).val (Cube.Physical.broadcast b s select) tally rows 0 := by
  have profile := congrArg Subtype.val ((encode.symm_apply_eq).mp source).symm
  simp only [bits,Cube.RouteRecords.emittedHeader,padded,evaluation,JointHeader.spelling,
    List.replicate_zero,List.append_nil,List.append_assoc,profile,cube,bank]

end TeamContraction.JointHeader.PositiveFields

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveHeaderProfile
section
/-! # Recovery of the source profile from a genuine positive geometry return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader.PositiveFields

open VPVNP BurstRAM RoutingISA VerifierNetwork PackedHistoryCircuit TeamContraction ProcessorSlots
open GeometryAdvice GeometryFrameEncoding DiagonalResidueRAM

variable {σ S V I : Type*} [Fintype σ] [Fintype S] [Fintype V]
variable {reserve active axes groups cap teams dim tally w o b d : ℕ} {L : Pins.Layout}
local notation "Fields" => PositiveFields reserve axes groups cap teams dim tally

/-- Every actual successful geometry reconstruction on the parsed physical packet
determines a unique original history for its checked profile encoding. The output
bank, choice tape and signed contribution belong to the same native return. -/
theorem profile_of_return (p : Fields) (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active)
    (fits : active ≤ reserve) (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool)
    (encode : I ≃ {v : Fin reserve → Bool // validProfile order fits (fun g => history.eval (Sum.elim x g) (.inr ()) = true) v})
    (P : Pins.ProcessorFields L) (f : BroadcastFrame) (A : AdviceLayout) (rp : ReferencePacket w d)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (mem : Memory w)
    (post : ProfileOperands P f A rp pub p.bits mem) (D : Packing.Directory.Layout) (head free team : ℕ)
    (boot : Stripe) (bootBits : List Bool) (strings : Fin D.entries → Fin D.description → Bool)
    (fresh off ell : ℕ) (old : Fin 81 → Word w) (froom : f.Fits w (pub 0).val) :
    let t := geometryTable history order fits emit x
    let st := Allocation.stripe fresh reserve t.size o b off ell
    let packed := Allocation.packed fresh reserve t.size o b w
    let bits := serialized (packet (w:=w) fresh packed t (profileSources f))
    let fs := Allocation.fields old fresh reserve t.size o b off ell
    JointImage D head free boot st bootBits bits strings team P → rp.extension = fs →
    (pub 0).val+112 ≤ f.dst → f.dst+1+reserve ≤ fresh → b ≤ w → 0 < ell →
    off+ell ≤ f.literal → GeometryOutput.packetCount reserve t.size o b*w ≤ f.processors*ell →
    Allocation.stop fresh reserve t.size o b w < 2^w → ∀ {es after result},
      Runs pub mac reconstruct bank mem es after result →
      (∃! q : I, (encode q).val = p.profile) ∧
        GeometryReturn pub mac bank mem fresh (Allocation.dest fresh reserve t.size o b)
          (GeometryAdviceRate.ticks t.size reserve o b w) (emittedWords history order fits emit x p.profile) es after result := by
  intro t st packed bits fs image extension past before width positive literal budget room es after result run
  have copied : ProfileOperands P f A rp pub (Cube.RouteRecords.emittedHeader p.profile p.cube tally p.rawCounts 0) mem :=
    p.bits_eq_emitted ▸ post
  obtain ⟨check,complete⟩ := checked_geometry_runs history order fits emit x P f A rp pub mac bank mem p.profile
    (Cube.DeclarationBits.spelling p.cube) tally 0 p.rawCounts copied D head free team boot bootBits strings
    fresh off ell old froom image extension past before width positive literal budget room
  have valid := check.mp ⟨es,_,run.execute⟩
  let q := encode.symm ⟨p.profile,valid⟩
  have correct : (encode q).val = p.profile := congrArg Subtype.val (encode.apply_symm_apply _)
  obtain ⟨trace,z,mz,success⟩ := complete valid
  have same := (success.unique _ es).mp run.execute
  obtain rfl := same.1
  obtain ⟨_,rfl,rfl⟩ := run.eq_of_shared_events success.run (tail:=[]) (tail':=[]) rfl
  exact ⟨⟨q,correct,fun z hz => encode.injective (Subtype.ext (hz.trans correct.symm))⟩,success⟩

end TeamContraction.JointHeader.PositiveFields

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveHeaderInstalled
section
/-! # Positive header fields in every actual residual native evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Pins RoutingISA.Evaluator Routing JointHeader
open scoped BigOperators Classical

variable {R r d link n w reserve axes groups cap dim tally : ℕ}
local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally

/-- A nonzero native positive product has exactly one raw field tuple. Each team's
charged residual evaluator has these actual profile, cube and tally fields in RAM.
The allocation ends at the last subtotal bit. -/
theorem positive_product_parsed (physical : UniversalMachine.Program) {a e : ℕ} (eval : Code)
    (mac : TeamOpcode.Macros w 8) (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
    (fit : fitsWith physical 64 32 r w a R link n e) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (L : WireLayout (R+1) r link)
    (fixed : Block (R+1)) (hw : 0 < w) (width : ∀ u, (args u).header = L.header)
    (exactWidth : L.header = PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (he : eval.withoutAccept = true) :
    let P := (withStartup eval).program
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let val := positiveMaskedNativeValue G eval mac S.publicWords S.registers args pin S.limit.val S.burst.val (n^25) ext
    (∀ u, (args u).Fitted G u (pack u) (S.publicWords u) (adviceOffsetWith physical r 32 64 w n)) →
    (∀ u, packetUnitBudget (args u).advice.count w (G.transferFrame u (args u).header (args u).dst)
      (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase) ≤ S.limit.val) →
    (∏ u, val u) ≠ 0 → ∃! p : Fields,
      (∀ block : Block (R+1), JointHeader.observed L ext block = p.bits) ∧
      ∀ u, let a := args u
        ∃ used bank mem, used ≤ jointBudget a.advice.count w+(G.transferFrame u a.header a.dst).readTicks+2 ∧
          (G.processorFields u pin ext a.ibase a.hbase a.starbase).ContainsInput mem ∧
          Frame (G.pinLayout u a.ibase a.hbase a.starbase) (readings (S.publicWords u)) (readings mem) ∧
          FlatAt mem a.dst p.bits ∧ PackedHistoryCircuit.profileRAM mem a.dst = p.profile ∧
          FlatAt mem (a.dst+1+reserve) (Cube.DeclarationBits.spelling p.cube) ∧
          DiagonalTallyBits.WordsAt mem (a.dst+1+reserve+Cube.DeclarationBits.length axes groups cap) p.tallyWords ∧
          val u = boundedValue eval (S.publicWords u) mac bank mem (S.limit.val-used) S.burst.val (n^25) := by
  intro P G val fitted time nonzero
  obtain ⟨common,tag,residual⟩ := positive_product_header physical eval mac S pack fit args pin ext L fixed hw width he
    fitted time nonzero
  let raw := JointHeader.observed L ext fixed
  obtain ⟨p,parse,unique⟩ := PositiveFields.unique_parse raw ((JointHeader.observed_length ..).trans exactWidth) tag
  refine ⟨p,⟨?_,?_⟩,?_⟩
  · intro block
    exact (congrArg List.ofFn ((common block).trans (JointHeader.observed_bits ..))).trans parse.symm
  · intro u a
    obtain ⟨used,bank,mem,cost,input,frame,copy,value⟩ := residual u
    have whole : FlatAt mem a.dst p.bits := parse.symm ▸ copy
    obtain ⟨profile,cube,tallies⟩ := p.copied hw whole
    exact ⟨used,bank,mem,cost,input,frame,whole,profile,cube,tallies,value⟩
  · intro q h
    exact unique q (h.1 fixed).symm

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveHeaderReturns
section
/-! # Per-execution physical header inversion, including zero-valued continuations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator ProcessorSlots Routing JointHeader

variable {R r t d link inner n w reserve axes groups cap dim tally : ℕ} {Edge : Type}
variable {G : Wiring R r t d link inner n Edge} {pin : Fin d → Bool} {ext : Exterior R r link → Bool}
variable {L : WireLayout (R+1) r link}
local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally

/-- The actual initial reference word of a team is the bit in that very team's
reference-partner block. This read precedes all local path weights. -/
theorem modeTag_observed (args : Fin (R+1) → UnitAddresses) (u : Fin (R+1)) (hw : 0<w)
    {base : ℕ} (fit : (G.transferFrame u (args u).header (args u).dst).Fits w base)
    (size : (args u).header = L.header) :
    ∃ (block : Block (R+1)) (positive : 0<L.header),
      modeTag (w:=w) G args pin ext u = ((L.exteriorEquiv ext).broadcast block ⟨0,positive⟩).toNat := by
  let f := G.transferFrame u (args u).header (args u).dst
  obtain ⟨ne,lt⟩ := f.partner_spec L.three
  let v : Fin (R+1) := ⟨f.partner,lt⟩
  have diff : u ≠ v := fun eq => ne (congrArg Fin.val eq.symm)
  let a := args u
  let F := G.processorFields u pin ext a.ibase a.hbase a.starbase
  have bound := fit.branch.trans_eq size
  exact ⟨blockOf u v diff,bound,G.read_message_header L u v diff pin ext a.ibase a.hbase a.starbase
    (processorMemory F w) (F.containsInput_initial w) hw ⟨0,bound⟩⟩

/-- Every collection of actual returning header copies on the positive branch has
one parse. The conclusion is per execution and also applies to a zero-valued
residue continuation or to opposing signs elsewhere in the same coefficient. -/
theorem positive_prefix_parsed (header : ReturnedHeaders G pin ext L w) (args : Fin (R+1) → UnitAddresses)
    (u : Fin (R+1)) (base : ℕ) (hw : 0 < w) (fit : (G.transferFrame u (args u).header (args u).dst).Fits w base)
    (size : (args u).header = L.header) (positive : modeTag (w:=w) G args pin ext u ≠ 0)
    (exactWidth : L.header = PositiveFields.width reserve axes groups cap (R+1) dim tally) :
    ∃! p : Fields, (∀ block, JointHeader.observed L ext block = p.bits) ∧
      ∀ i, let m := (header.returned i).val.2.2
        FlatAt m (header.dest i) p.bits ∧ PackedHistoryCircuit.profileRAM m (header.dest i) = p.profile ∧
        FlatAt m (header.dest i+1+reserve) (Cube.DeclarationBits.spelling p.cube) ∧
        DiagonalTallyBits.WordsAt m (header.dest i+1+reserve+Cube.DeclarationBits.length axes groups cap) p.tallyWords := by
  obtain ⟨fixed,room,bit⟩ := modeTag_observed (G:=G) (pin:=pin) (ext:=ext) args u hw fit size
  have on : (L.exteriorEquiv ext).broadcast fixed ⟨0,room⟩ = true := by
    cases z : (L.exteriorEquiv ext).broadcast fixed ⟨0,room⟩ with
    | false => exact (positive (bit.trans (congrArg Bool.toNat z))).elim
    | true => rfl
  have tag : (JointHeader.observed L ext fixed).head? = some true := by
    change (List.ofFn ((L.exteriorEquiv ext).broadcast fixed)).head? = some true
    rw [List.head?_eq_some_head (by simp [room.ne']),List.head_ofFn]
    exact congrArg some on
  obtain ⟨common,copied⟩ := JointHeader.observed_of_returns fixed header.ibase header.hbase header.starbase header.dest
    header.args header.macros header.regs header.input hw header.physical header.resident header.room header.returned
  obtain ⟨p,parse,unique⟩ := PositiveFields.unique_parse (JointHeader.observed L ext fixed)
    ((JointHeader.observed_length ..).trans exactWidth) tag
  refine ⟨p,⟨fun b => (congrArg List.ofFn (broadcast_eq common b fixed)).trans parse.symm,?_⟩,?_⟩
  · intro i m
    have read : FlatAt m (header.dest i) p.bits := parse.symm ▸ copied i
    exact ⟨read,p.copied hw read⟩
  · intro q h
    exact unique q (h.1 fixed).symm

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointExterior
section
/-! # Joint signed preparations on the full physical shared exterior -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine RoutingISA RoutingISA.Evaluator CompactMachine CellMacro.Generator BorderVNP.Cube
open scoped Classical BigOperators

variable {R r t d link inner n w : ℕ} {Edge : Type}

/-- Every processor selected the positive branch and passed its true
prefix comparison on this shared exterior assignment. -/
def PositiveExterior (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (w : ℕ) (ext : Exterior R r link → Bool) : Prop :=
  ∀ u, modeTag (w:=w) G args pin ext u ≠ 0 ∧
    (G.transferFrame u (args u).header (args u).dst).Agrees (readings (modeMemory (w:=w) G args pin ext u))

/-- A shared assignment that fails even one real startup comparison has
zero contribution to the positive mode. -/
theorem positive_mask_reject (physical : Program) {a e : ℕ} (eval : Code) (mac : TeamOpcode.Macros w 8)
    (data : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
    (fit : fitsWith physical 64 32 r w a R link n e) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (he : eval.withoutAccept = true) :
    let G := wiringWith physical (withStartup eval).program (data.withPacket pack) d link n e fit
    (∀ u, (args u).Fitted G u (pack u) (data.publicWords u) (adviceOffsetWith physical r 32 64 w n)) →
    (∀ u, packetUnitBudget (args u).advice.count w (G.transferFrame u (args u).header (args u).dst)
      (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase) ≤ data.limit.val) →
    ∀ ext, ¬ PositiveExterior G args pin w ext → (∏ u, positiveMaskedNativeValue G eval mac data.publicWords
      data.registers args pin data.limit.val data.burst.val (n^25) ext u) = 0 := by
  intro G ready time ext bad
  by_contra h
  apply bad
  intro u
  have nz : positiveMaskedNativeValue G eval mac data.publicWords data.registers args pin data.limit.val
      data.burst.val (n^25) ext u ≠ 0 := fun hz => h (Finset.prod_eq_zero (Finset.mem_univ u) hz)
  have tag : modeTag (w:=w) G args pin ext u ≠ 0 := fun z => nz (ite_eq_left z)
  refine ⟨tag,packetNative_guarded physical eval mac data pack fit args pin ext u he (ready u) (time u) ?_⟩
  simpa only [positiveMaskedNativeValue,ite_eq_right tag] using nz

variable {dim box lanes selectors symbols : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ} {gen : Fragment IO}

/-- An accepting positive path across the entire wired instance. Its exterior
is shared, its team prefixes include the genuine local pin guesses, and its
private cell guesses occur once for each physically owned cell. -/
abbrev AcceptedExterior {X : Type*} (S : X → Fin (R+1) → PositiveTeam id gen n w)
    (joint : ∀ x (a : (u : Fin (R+1)) → (S x u).Prefix), JoinedCells (fun u => (S x u).pub)
      (fun u => (S x u).postMemory) (fun u => (S x u).generated) a) :=
  (x : X) × {a : PositiveAssignment (S x) (joint x) // positivePass (S x) (joint x) a}

/-- Sum over all actual shared wires, followed by all successful private
preparations and passing cells. A mathematically zero residue entry stays
in the accepted domain. The local post-boot state and its cutoff are supplied
by the physical startup execution. -/
theorem sum_accepted_exteriors (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (eval : Code) (mac : TeamOpcode.Macros w 8) (pub : Fin (R+1) → Arg → Word w)
    (reg : Fin (R+1) → Bank w) (limit burst : ℕ) (hn : 1 ≤ n)
    {supported : (Exterior R r link → Bool) → Prop}
    (S : {ext : Exterior R r link → Bool // supported ext} →
      Fin (R+1) → PositiveTeam id gen n w)
    (joint : ∀ x (a : (u : Fin (R+1)) → (S x u).Prefix), JoinedCells (fun u => (S x u).pub)
      (fun u => (S x u).postMemory) (fun u => (S x u).generated) a)
    (reject : ∀ ext, ¬ supported ext →
      (∏ u, positiveMaskedNativeValue G eval mac pub reg args pin limit burst (n^25) ext u) = 0)
    (boot : ∀ x u, positiveMaskedNativeValue G eval mac pub reg args pin limit burst (n^25) x.val u =
      boundedValue (signedBody id) (S x u).pub (install gen n (S x u).routines) (S x u).bank (S x u).memory
        ((S x u).limit-(S x u).used) (S x u).burst (n^25)) :
    (∑ ext, ∏ u, positiveMaskedNativeValue G eval mac pub reg args pin limit burst (n^25) ext u) =
      ∑ a : AcceptedExterior S joint, positiveWeight (S a.1) (joint a.1) a.2.val := by
  let f := fun ext => ∏ u, positiveMaskedNativeValue G eval mac pub reg args pin limit burst (n^25) ext u
  have split := Fintype.sum_subtype_add_sum_subtype (supported) f
  have zero (a : {ext : Exterior R r link → Bool // ¬ supported ext}) : f a.val = 0 :=
    reject a.val a.property
  simp only [zero, Finset.sum_const_zero,add_zero] at split
  refine split.symm.trans ?_
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro x _
  refine (Finset.prod_congr rfl fun u _ => boot x u).trans ?_
  exact joint_accepted_sum (S x) (joint x) hn

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveExteriorHeader
section
/-! # Reindexing all positive physical exteriors by their exact received fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator Routing ProcessorSlots JointHeader

variable {R r t d link inner n w reserve axes groups cap dim tally : ℕ} {Edge : Type}
variable (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
variable (pin : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
variable (hw : 0<w) (size : ∀ i, (args i).header = L.header) (base : Fin (R+1) → ℕ)
variable (fit : ∀ i, (G.transferFrame i (args i).header (args i).dst).Fits w (base i))
variable (width : L.header = PositiveFields.width reserve axes groups cap (R+1) dim tally)
local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally

include fixed hw size base fit width

/-- The positive physical predicate tests exactly one common positive bit string
of the complete specified width. It has no dependency on subsequent run weights. -/
theorem positiveExterior_iff_fields (ext : Exterior R r link → Bool) :
    ProcessorSlots.PositiveExterior G args pin w ext ↔ ∃! p : Fields, ∀ b, observed L ext b = p.bits := by
  constructor
  · intro good
    obtain ⟨common,tag,_⟩ := observed_positive G args pin ext L hw size base fit (fun u => (good u).2) (good 0).1 fixed
    obtain ⟨p,parse,unique⟩ := PositiveFields.unique_parse (observed L ext fixed) ((observed_length ..).trans width) tag
    exact ⟨p,fun b => (congrArg List.ofFn (common b)).trans parse.symm,fun q h => unique q (h fixed).symm⟩
  · rintro ⟨p,common,_⟩ u
    let f := G.transferFrame u (args u).header (args u).dst
    let F := G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase
    obtain ⟨ne,lt⟩ := f.partner_spec L.three
    let partner : Fin (R+1) := ⟨f.partner,lt⟩
    have diff : u ≠ partner := fun eq => ne (congrArg Fin.val eq.symm)
    have read (v : Fin (R+1)) (different : u ≠ v) (i : Fin L.header) :
        readings (modeMemory (w:=w) G args pin ext u) (f.addr v i) =
          ((L.exteriorEquiv ext).broadcast (blockOf u v different) i).toNat :=
      G.read_message_header L u v different pin ext _ _ _ (processorMemory F w) (F.containsInput_initial w) hw i
    have room := (fit u).branch.trans_eq (size u)
    let block := blockOf u partner diff
    have start := congrArg List.head? (common block)
    change (List.ofFn ((L.exteriorEquiv ext).broadcast block)).head? = some true at start
    rw [List.head?_eq_some_head (by simp [room.ne']),List.head_ofFn,Option.some.injEq] at start
    refine ⟨?_,?_⟩
    · have tag := read partner diff ⟨0,room⟩
      change modeTag (w:=w) G args pin ext u = ((L.exteriorEquiv ext).broadcast block ⟨0,room⟩).toNat at tag
      rw [start] at tag
      exact tag.trans_ne (by decide)
    · intro v hv different j hj
      let v' : Fin (R+1) := ⟨v,hv⟩
      have vu : u ≠ v' := fun eq => different (congrArg Fin.val eq.symm)
      let i : Fin L.header := ⟨j,hj.trans_eq (size u)⟩
      have all : (L.exteriorEquiv ext).broadcast (blockOf u v' vu) = (L.exteriorEquiv ext).broadcast block :=
        List.ofFn_inj.mp ((common _).trans (common block).symm)
      exact (read v' vu i).trans ((congrArg Bool.toNat (congrFun all i)).trans (read partner diff i).symm)

/-- Every genuine positive exterior occurs once, indexed by its parsed fields
and its assignment to the remaining physical positions. -/
noncomputable def positiveExteriorFieldsEquiv :
    {ext : Exterior R r link → Bool // ProcessorSlots.PositiveExterior G args pin w ext} ≃
      (Σ p : Fields, HeaderExterior L p.bits) := by
  let domain := {ext : Exterior R r link → Bool // ProcessorSlots.PositiveExterior G args pin w ext}
  let back (z : Σ p : Fields, HeaderExterior L p.bits) : domain :=
    ⟨z.2.val,(positiveExterior_iff_fields G args pin L fixed hw size base fit width z.2.val).mpr
      ⟨z.1,z.2.property,fun q h => PositiveFields.bits_injective ((h fixed).symm.trans (z.2.property fixed))⟩⟩
  refine (Equiv.ofBijective back ⟨?_,?_⟩).symm
  · rintro ⟨a,x⟩ ⟨b,y⟩ same
    have actual : x.val = y.val := congrArg Subtype.val same
    have equal : a=b := PositiveFields.bits_injective ((x.property fixed).symm.trans
      ((congrArg (fun ext => observed L ext fixed) actual).trans (y.property fixed)))
    subst b
    exact congrArg (Sigma.mk a) (Subtype.ext actual)
  · intro x
    obtain ⟨p,common,_⟩ := (positiveExterior_iff_fields G args pin L fixed hw size base fit width x.val).mp x.property
    exact ⟨⟨p,⟨x.val,common⟩⟩,rfl⟩

/-- Forgetting the parsed fields preserves the original value of every physical wire. -/
theorem positiveExteriorFieldsEquiv_symm_val (z : Σ p : Fields, HeaderExterior L p.bits) :
    ((positiveExteriorFieldsEquiv G args pin L fixed hw size base fit width).symm z).val = z.2.val := rfl

/-- Reindex the actual accepted exterior and all its original dependent team
and private-cell witnesses by their parsed fields. Zero-valued continuations
stay in precisely the same acceptance fiber. -/
noncomputable def acceptedExteriorFieldsEquiv {box lanes selectors symbols : ℕ}
    {id : Cube.TableEntry axes box lanes selectors symbols → ℕ} {gen : CellMacro.Generator.Fragment CellMacro.Generator.IO}
    (S : {ext : Exterior R r link → Bool // ProcessorSlots.PositiveExterior G args pin w ext} →
      Fin (R+1) → PositiveTeam id gen n w)
    (joined : ∀ x (a : (u : Fin (R+1)) → (S x u).Prefix), JoinedCells (fun u => (S x u).pub)
      (fun u => (S x u).postMemory) (fun u => (S x u).generated) a) :
    let E := positiveExteriorFieldsEquiv G args pin L fixed hw size base fit width
    AcceptedExterior S joined ≃ Σ p : Fields, (x : HeaderExterior L p.bits) ×
      {a : PositiveAssignment (S (E.symm ⟨p,x⟩)) (joined (E.symm ⟨p,x⟩)) //
        positivePass (S (E.symm ⟨p,x⟩)) (joined (E.symm ⟨p,x⟩)) a} := by
  intro E
  let path (u : Σ p : Fields, HeaderExterior L p.bits) :=
    {a : PositiveAssignment (S (E.symm u)) (joined (E.symm u)) // positivePass (S (E.symm u)) (joined (E.symm u)) a}
  exact (Equiv.sigmaCongrLeft' E).trans (Equiv.sigmaAssoc fun p x => path ⟨p,x⟩)

end TeamContraction

end BorderVNP
end Computability
end OAI
end
