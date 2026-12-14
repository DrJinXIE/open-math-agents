-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0077
import OAI.Fused.W0061
import OAI.Fused.B0339
import OAI.Fused.W0076
import OAI.Fused.B0287x1
import OAI.Fused.W0043
import OAI.Fused.W0081
import OAI.Fused.W0084
import OAI.Fused.W0080

-- SOURCE OAI.Computability.BorderVNP.DiagonalBootedGeometryReturn
section
/-! # Readback on each returning geometry prefix of the physical pin start -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Pins
open RoutingISA.CompactMachine PackedHistoryCircuit DiagonalResidueRAM CellMacro.Generator BorderVNP.Cube.Tally

variable {R r t d link inner n w : ℕ} {Edge : Type} {gen : Fragment IO}
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w}
    {regs : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    {live : Fin d → Bool} {wire : Exterior R r link → Bool} {u : Fin (R+1)}
    (B : BootedPinStart gen G pub regs args live wire u)
local notation3 (prettyPrint := false) "mac" => TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
local notation3 (prettyPrint := false) "installed" => install gen n mac
local notation3 (prettyPrint := false) "L" => G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
local notation3 (prettyPrint := false) "f" => G.transferFrame u (args u).header (args u).dst
local notation3 (prettyPrint := false) "F" => G.processorFields u live wire (args u).ibase (args u).hbase (args u).starbase
local notation3 (prettyPrint := false) "initial" => processorMemory F w

/-- The true full returning startup obtained from this specific reconstructed
geometry. Every fact about the memory of all complete profile returns can be
used at this local prefix, including publication of a typed frozen packet. -/
theorem BootedPinStart.fullGeometryReturn (g : Fin (L).guessWidth → Bool)
    (geo : Returns GeometryAdvice.reconstruct (pub u) installed (B.pins g).val.2.1 (B.pins g).val.2.2) :
    ∃ run : Returns (withStartup pinGeometry) (pub u) installed (regs u) initial, run.val.2 = geo.val.2 := by
  have boot : Runs (pub u) installed JointHeader.bootHeader (regs u) initial B.trace B.out B.memory := by
    rw [←siteLibrary_installed gen n]
    exact B.boot
  obtain ⟨_,_,pre,head,_,start,copy⟩ := Runs.seq_iff.mp boot
  let es := dispatchPrefix f B.memory pre head ++ ((B.pins g).val.1 ++ geo.val.1)
  exact ⟨⟨(es,geo.val.2),(evaluation_startup_iff f pinGeometry start copy B.stable B.positive).mpr
    ⟨_,rfl,(B.pins g).property.seq geo.property⟩⟩,rfl⟩

open private before_iff from OAI.Fused.W0033

/-- Every successful pre-call visit contains this local reconstruction, the
following publisher, and the ensuing group scheduler on its actual memory.
The corresponding full booted return has precisely the reconstruction result. -/
theorem BootedPinStart.preparedGeometryReturn {dim box lanes selectors symbols : ℕ}
    (id : BorderVNP.Cube.TableEntry dim box lanes selectors symbols → ℕ) (prep : B.start.Prefix id) :
    let g := prep.1
    let visit := (SignedPrep.visitsEquiv id (pub u) installed (B.pins g).val.2.1 (B.pins g).val.2.2).symm prep.2
    ∃ geo : Returns GeometryAdvice.reconstruct (pub u) installed (B.pins g).val.2.1 (B.pins g).val.2.2,
    ∃ run : Returns (withStartup pinGeometry) (pub u) installed (regs u) initial,
    ∃ write : Returns (.seq PrivatePlacement.program Packing.Directory.ISA.program) (pub u) installed geo.val.2.1 geo.val.2.2,
    ∃ groups : Returns (scheduleGroups dim (selectorWidth dim selectors lanes)) (pub u) installed write.val.2.1 write.val.2.2,
      run.val.2=geo.val.2 ∧ visit.profile.val.2=groups.val.2 ∧
      visit.profile.val.1=geo.val.1++(write.val.1++groups.val.1) := by
  intro g visit
  obtain ⟨bank,mem,trace,tail,events,reconstruct,rest⟩ :=
    Runs.seq_iff.mp ((before_iff dim (selectorWidth dim selectors lanes)).mp visit.profile.property)
  obtain ⟨next,published,descs,sched,rfl,write,groups⟩ := Runs.seq_iff.mp rest
  let geo : Returns GeometryAdvice.reconstruct (pub u) installed (B.pins g).val.2.1 (B.pins g).val.2.2 :=
    ⟨(trace,bank,mem),reconstruct⟩
  obtain ⟨run,state⟩ := B.fullGeometryReturn g geo
  exact ⟨geo,run,⟨(descs,next,published),write⟩,⟨(sched,visit.profile.val.2),groups⟩,state,rfl,events⟩

/-- Read the actual reconstruct result using the profile run for the same pin digits.
The clock includes the selected pin prefix and the real boot, and the returned memory
is compared to the pin start's own snapshot even if the profile enumerator obtained
its boot trace independently. -/
theorem BootedPinStart.geometryReadback
    (profile : (Fin (L).guessWidth → Bool) ≃ Returns (withStartup pinGeometry) (pub u) installed (regs u) initial)
    (stream : ∀ g, (profile g).val.1.flatMap TeamRAM.Event.choices = List.ofFn g)
    {header : List Bool} {packet : ReferencePacket w d} {next : ℕ}
    (memory : ∀ g, ∃ trace z saved, Runs (pub u) installed JointHeader.bootHeader (regs u) initial trace z saved ∧
      JointHeader.BootHeaderState F f (args u).advice packet (pub u) header z saved ∧
      ∀ i < next, (profile g).val.2.2 i = Pins.preparedMemory L (extendGuess g) saved (L).count i)
    (g : Fin (L).guessWidth → Bool)
    (geo : Returns GeometryAdvice.reconstruct (pub u) installed (B.pins g).val.2.1 (B.pins g).val.2.2) :
    (profile g).val.2 = geo.val.2 ∧
    B.used + traceCost (B.pins g).val.1 + traceCost geo.val.1 = traceCost (profile g).val.1 ∧
    JointHeader.BootHeaderState F f (args u).advice packet (pub u) header B.out B.memory ∧
    ∀ i < next, geo.val.2.2 i = Pins.preparedMemory L (extendGuess g) B.memory (L).count i := by
  have boot : Runs (pub u) installed JointHeader.bootHeader (regs u) initial B.trace B.out B.memory := by
    rw [←siteLibrary_installed gen n]
    exact B.boot
  obtain ⟨eqn,_,cost⟩ := profile_at_pin_return f boot B.stable B.positive B.pins
    (fun a => (B.outputs a).1) profile stream g geo
  obtain ⟨tr,z,saved,runs,headerState,keep⟩ := memory g
  obtain ⟨_,registers,mem⟩ := boot.unique_of_deterministic (by decide) runs
  exact ⟨eqn,cost.symm,registers ▸ mem ▸ headerState,fun i hi => eqn ▸ mem ▸ keep i hi⟩

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBootedGeometryProfile
section
/-! # The actual full geometry return for a fixed booted private pin -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Pins
open RoutingISA.CompactMachine PackedHistoryCircuit DiagonalResidueRAM CellMacro.Generator BorderVNP.Cube.Tally

variable {R r t d link inner n w : ℕ} {Edge : Type} {gen : Fragment IO}
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w}
    {regs : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    {live : Fin d → Bool} {wire : Exterior R r link → Bool} {u : Fin (R+1)}
    (B : BootedPinStart gen G pub regs args live wire u)
local notation3 (prettyPrint := false) "mac" => TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
local notation3 (prettyPrint := false) "installed" => install gen n mac
local notation3 (prettyPrint := false) "L" => G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
local notation3 (prettyPrint := false) "f" => G.transferFrame u (args u).header (args u).dst
local notation3 (prettyPrint := false) "F" => G.processorFields u live wire (args u).ibase (args u).hbase (args u).starbase
local notation3 (prettyPrint := false) "initial" => processorMemory F w

/-- The full return consumed by the frozen packet verifier uses this exact
private pin and reconstructs exactly this native register/memory pair. Its
clock, output row and saved data are read on that same trace. -/
theorem BootedPinStart.profileReturnAt {o time dest : ℕ} {ok : Prop} {words : Fin o → ℕ}
    {resident : (Fin (L).guessWidth → Bool) → Memory w → Prop}
    (paths : ProfilePaths (withStartup pinGeometry) (L).guessWidth (pub u) installed (regs u) initial ok
      time dest words resident) (g : Fin (L).guessWidth → Bool)
    (geo : Returns GeometryAdvice.reconstruct (pub u) installed (B.pins g).val.2.1 (B.pins g).val.2.2) :
    ∃ run : Returns (withStartup pinGeometry) (pub u) installed (regs u) initial,
      run.val.2=geo.val.2 ∧ run.val.1.flatMap TeamRAM.Event.choices=List.ofFn g ∧
      traceCost run.val.1=B.used+traceCost (B.pins g).val.1+traceCost geo.val.1 ∧
      traceCost run.val.1≤time ∧ signedWeight run.val.1=1 ∧ resident g geo.val.2.2 ∧
      ∀ i, readings geo.val.2.2 (dest+i.val)=words i := by
  obtain ⟨full,_⟩ := B.fullGeometryReturn g geo
  obtain ⟨choice,obs⟩ := paths.outputs (paths.passes.mp ⟨full⟩)
  have boot : Runs (pub u) installed JointHeader.bootHeader (regs u) initial B.trace B.out B.memory := by
    rw [←siteLibrary_installed gen n]
    exact B.boot
  obtain ⟨same,_,cost⟩ := profile_at_pin_return f boot B.stable B.positive B.pins
    (fun a => (B.outputs a).1) choice (fun a => (obs a).1) g geo
  have kept := paths.memory (choice g) g (obs g).1
  exact ⟨choice g,same,(obs g).1,cost,(obs g).2.1,(obs g).2.2.1,same ▸ kept,same ▸ (obs g).2.2.2⟩

/-- Read a proved property of all complete startup returns on the particular
physical geometry return. The same private digits still witness the profile's
resident input, even when the property depends on the returned registers. -/
theorem BootedPinStart.allReturns_on_pin {o time dest : ℕ} {ok : Prop} {words : Fin o → ℕ}
    {resident : (Fin (L).guessWidth → Bool) → Memory w → Prop}
    (paths : ProfilePaths (withStartup pinGeometry) (L).guessWidth (pub u) installed (regs u) initial ok
      time dest words resident) (Q : Bank w → Memory w → Prop)
    (every : ∀ run : Returns (withStartup pinGeometry) (pub u) installed (regs u) initial, Q run.val.2.1 run.val.2.2)
    (g : Fin (L).guessWidth → Bool)
    (geo : Returns GeometryAdvice.reconstruct (pub u) installed (B.pins g).val.2.1 (B.pins g).val.2.2) :
    Q geo.val.2.1 geo.val.2.2 ∧ resident g geo.val.2.2 ∧
      B.used+traceCost (B.pins g).val.1+traceCost geo.val.1≤time ∧
      ∀ i, readings geo.val.2.2 (dest+i.val)=words i := by
  obtain ⟨run,same,_,cost,clock,_,saved,read⟩ := B.profileReturnAt paths g geo
  exact ⟨same ▸ every run,saved,cost ▸ clock,read⟩

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBootedNativeReturn
section
/-! # The full native startup on the input tape used by the public header decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Pins
open RoutingISA.CompactMachine PackedHistoryCircuit DiagonalResidueRAM CellMacro.Generator BorderVNP.Cube.Tally

variable {R r t d link inner n w : ℕ} {Edge : Type} {gen : Fragment IO}
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w}
    {regs : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    {live : Fin d → Bool} {wire : Exterior R r link → Bool} {u : Fin (R+1)}
    (B : BootedPinStart gen G pub regs args live wire u)
local notation3 (prettyPrint := false) "mac" => TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
local notation3 (prettyPrint := false) "installed" => install gen n mac
local notation3 (prettyPrint := false) "L" => G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
local notation3 (prettyPrint := false) "f" => G.transferFrame u (args u).header (args u).dst
local notation3 (prettyPrint := false) "F" => G.processorFields u live wire (args u).ibase (args u).hbase (args u).starbase
local notation3 (prettyPrint := false) "initial" => processorMemory F w

private theorem return_on_mac {width : ℕ} {c : Code} {input : Arg → Word width} {s : RoutingISA.Bank width}
    {m : Memory width} {m₀ m₁ : TeamOpcode.Macros width 8} (h : m₀=m₁) (r : Returns c input m₀ s m) :
    ∃ out : Returns c input m₁ s m, out.val=r.val := by
  subst m₁
  exact ⟨r,rfl⟩

/-- Restore the full installed startup on the original public processor tape.
The tape is fixed before any of the three scratch base addresses are used. -/
theorem BootedPinStart.fullNativeGeometryReturnAt (ib hb sb : ℕ) (g : Fin (L).guessWidth → Bool)
    (geo : Returns GeometryAdvice.reconstruct (pub u) installed (B.pins g).val.2.1 (B.pins g).val.2.2) :
    ∃ run : Returns (withStartup pinGeometry) (pub u) mac (regs u)
      (processorMemory (G.processorFields u live wire ib hb sb) w), run.val.2=geo.val.2 := by
  obtain ⟨run,same⟩ := B.fullGeometryReturn g geo
  obtain ⟨out,eqn⟩ := return_on_mac (siteLibrary_installed gen n).symm run
  exact ⟨out,(congrArg Prod.snd eqn).trans same⟩

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedOpaqueReportRetention
section
/-! # Received original descriptions survive arbitrary signed report choices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyAllocation CellPacket CellSparse CellSparse.Packet.Source

variable {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}

/-- Every report store is disjoint from an original descriptor byte following
the sampled tail in the receiving cell. The allocation places every other
cell's stores in its own stride; a cell without a report also satisfies this. -/
theorem ReportAllocation.opaque_word (alloc : ReportAllocation pre post banks l cs q)
    (c : Fin banks.cells) (start : ℕ) (j : ℕ) (room : start+j<banks.stride)
    (reserved : ∀ row∈cs, row.number=c.val → row.supplied+row.tailWidth ≤ start) :
    ∀ z∈prepareWrites cs q, banks.bank c.val+start+j<z.address ∨ z.address+z.data.length≤banks.bank c.val+start+j := by
  have lim := Nat.mul_le_mul_right banks.stride c.isLt
  rw [Nat.succ_mul] at lim
  have before := alloc.bankBefore
  have loc : banks.bank c.val+start+j<pre.start := by dsimp only [CellBanks.Layout.bank]; omega
  have frame := alloc.frameBefore
  have mid : pre.start≤pre.limit := by rw [pre.footprint]; omega
  have packed : post.start≤post.packed ∧ post.packed≤post.refs ∧ post.refs≤post.descriptors := by
    simp only [AfterTasks.descriptors,AfterTasks.refs,AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]
    omega
  intro z hz
  rw [prepareWrites,List.mem_append] at hz
  rcases hz with body|last
  · rcases cellWrites_range cs q z body with stream|⟨other,ho,hc⟩
    · simp only [cursorRange,ReportWrite.within,alloc.initial] at stream
      left
      have := alloc.preBefore
      omega
    · rcases hc with supp|counters|width|tail
      · left
        have bound := supp.1
        rw [alloc.supplement] at bound
        simp only [BeforeTasks.supplement,BeforeTasks.tailWidths] at bound
        omega
      · left
        have bound := counters.1
        rw [alloc.counters] at bound
        simp only [BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths] at bound
        omega
      · left
        have bound := width.1
        rw [alloc.widths] at bound
        change pre.start+other.number≤z.address at bound
        omega
      · obtain ⟨left,right⟩ := tail
        obtain ⟨addr,size⟩ := alloc.receiving other ho
        rcases lt_trichotomy other.number c.val with early|same|later
        · have ord := Nat.mul_le_mul_right banks.stride early
          rw [Nat.succ_mul] at ord
          simp only [CellBanks.Layout.bank] at addr ⊢
          right; omega
        · have tailLength := reserved other ho same
          rw [same] at addr
          right; omega
        · have ord := Nat.mul_le_mul_right banks.stride later
          rw [Nat.succ_mul] at ord
          simp only [CellBanks.Layout.bank] at addr ⊢
          left; omega
  · obtain rfl := List.mem_singleton.mp last
    right
    change l.frame+35+1≤banks.bank c.val+start+j
    simp only [CellBanks.Layout.bank]
    omega

/-- Every actual returning count/use history retains the opaque verifier
header and body already delivered into this receiver's bank. -/
theorem returned_opaque {w description packet : ℕ} {pub : Arg → Word w} {m : Memory w}
    {mac : TeamOpcode.Macros w 8} {s : Bank w} (alloc : ReportAllocation pre post banks l cs q)
    (seed : PreparedReportInput pub m cs q description) (r : Returns prepareCellReports pub mac s m)
    (c : Fin banks.cells) (start head : ℕ) (fs : List Factor)
    (room : start+packet≤banks.stride)
    (tail : ∀ row∈cs, row.number=c.val → row.supplied+row.tailWidth ≤ start)
    (delivered : Delivered (description:=packet) (readings m) (banks.bank c.val+start) head fs) :
    Delivered (description:=packet) (readings r.val.2.2) (banks.bank c.val+start) head fs := by
  let equiv := assignedReportReturnEquiv seed mac s
  let rows := equiv.symm r
  let bits := (reportAssignmentEquiv cs).symm rows
  have same : cellsOfTape cs bits=rows.val := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply rows)
  have actual : ReportAllocation pre post banks l rows.val q := same ▸ alloc.tape _ _
  have tailsFit (row : ReportCell l) (member : row ∈ rows.val) (number : row.number=c.val) : row.supplied+row.tailWidth ≤ start := by
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp member
    let i : Fin cs.length := Fin.cast rows.length j
    have eqn := rows.row_eq i
    have hn := congrArg ReportCell.number eqn
    have hw := congrArg ReportCell.supplied eqn
    have ht := congrArg ReportCell.tailWidth eqn
    simp only [ReportCell.withTape_tailWidth] at ht
    exact (congrArg₂ Nat.add hw ht).le.trans (tail cs[i.val] (List.getElem_mem _) (hn.symm.trans number))
  have image := (assignedReportReturnEquiv_spec seed mac s rows).2
  rw [show assignedReportReturnEquiv seed mac s rows=r from equiv.apply_symm_apply r,prepareWrites_image] at image
  intro j used
  rw [image]
  exact (writes_outside _ _ _ (actual.opaque_word c start j.val (by have := j.isLt; omega) tailsFit)).trans (delivered j used)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedOwnedOpaque
section
/-! # The received original body on the complete signed owned and report suffix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator
open private detOfUnsigned from OAI.Fused.B0323x1

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

open CellSparse.Packet.Source
open private host_order from OAI.Fused.W0047

/-- The actual returned transmission's opaque word range remains available
after the cube constants and local or remote owned-group computation. -/
theorem SharedWriters.owned_delivered (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q)
    (u : Fin (R+1)) (c : Fin ar.cells) (start head description : ℕ) (fs : List CellSparse.Factor)
    (room : start+description≤ar.cellStride)
    (arrived : Delivered (description:=description) (readings (H u).history.val.2.2)
      (ar.cellBank+c.val*ar.cellStride+start) head fs) :
    Delivered (description:=description) (readings (F.output u)) (ar.cellBank+c.val*ar.cellStride+start) head fs := by
  intro bit use
  let addr := ar.cellBank+c.val*ar.cellStride+start+bit.val
  have higher : ar.publicBase≤ar.cellBank := (Nat.le_add_right ..).trans (host_order ar).2.1
  have cap := Nat.mul_le_mul_right ar.cellStride c.isLt
  rw [Nat.succ_mul] at cap
  have upper : addr<ar.stop := by
    change ar.cellBank+c.val*ar.cellStride+start+bit.val<ar.cellBank+ar.cells*ar.cellStride
    have h := bit.isLt
    omega
  have eqn := writer.owned_delivery_word symbols handoff receipt u addr (by dsimp only [addr]; omega) (Or.inl upper)
  exact (congrArg Fin.val eqn).trans (arrived bit use)

end TeamContraction

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM RoutingISA.Evaluator FiniteEvaluator Packing Crossing
open CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs BorderVNP.Cube
open CellSparse.Packet.Source (Delivered)
open private host_order from OAI.Fused.W0047

variable (a : Layout) {team frame offsets control live portCount bundles b bits : ℕ}
    (owner : Fin bundles → Fin a.cube.cells) (header : Fin bundles → BottomReports.BundleHeader)
    {D s m n d k J A origin : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {width : P → ℕ}
    (N : Network D P width) (cell : N.Site → Fin a.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : Fields s m n a.cube.cells d k bits σ) {x : σ → Bool} {original : Fin J → Fin s} {ports : Fin A → Fin n}
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^bits)
    (space : ∀ c, suppliedSize N cell c ≤ a.cube.cellStride)
local notation "H" => a.openInputs team frame offsets control live portCount bundles b owner header

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {entry : Memory w}
    {geo : ℕ → ℕ} (atFrame : (pub 0).val=frame)
    (old : Header frame origin m a.cube.cells J (readings entry)) (image : Image F original ports x origin geo)
    (retained : ∀ z, origin ≤ z → z<origin+5*m → readings entry z=geo z)
    (first : frame+112 ≤ a.cube.header.header)
    (ready : OpenSuffix.Ready (a.openInputs team frame offsets control live portCount bundles b owner header)
      frame (readings entry) w)
    (placed : OpenSuffix.Placement (a.openInputs team frame offsets control live portCount bundles b owner header)
      a.cube a.before frame (readings entry))
    (opened : Returns OpenSuffix.code pub mac reg entry)

open DiagonalTallyCellReports

include rep codes fit space old image retained atFrame first ready placed in
/-- On any returning opening and report trace the delivered verifier
description is readable on the owning team's actual post-report memory,
whether or not the later private check accepts. Each reported tail fits
before the offset at which the original literal was delivered. -/
theorem Layout.reported_delivered {axis : Fin (a.cube.n+1)} {reportDescription packet : ℕ}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    (allocation : ReportAllocation a.before a.after (a.cube.cellWriter frame control axis) l cs q)
    (seed : PreparedReportInput pub opened.val.2.2 cs q reportDescription)
    (report : Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    (c : Fin a.cube.cells) (start head : ℕ) (fs : List CellSparse.Factor)
    (low : suppliedSize N cell c ≤ start) (room : start+packet ≤ a.cube.cellStride)
    (tail : ∀ row∈cs, row.number=c.val → row.supplied+row.tailWidth ≤ start)
    (received : Delivered (description:=packet) (readings entry) (a.cube.cellBank+c.val*a.cube.cellStride+start) head fs) :
    Delivered (description:=packet) (readings report.val.2.2) (a.cube.cellBank+c.val*a.cube.cellStride+start) head fs := by
  have atOpen := a.opened_delivered owner header N cell aux siteID edgeID portID F rep codes fit space
    atFrame old image retained first ready placed opened c start head fs low room received
  exact returned_opaque allocation seed report c start head fs room tail atOpen

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBootedRouteDecoding
section
/-! # The pre-call decoder on the physical signed bodies of all supported teams -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (gen : Fragment IO) (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

/-- The pre-call decoder fixes the entire joint native start before the
post-call clocks, generated cells and paid reader have been chosen. -/
structure PreparedHistoryDecoder where
  /-- Decode and restore the physical exterior and each bare prefix. -/
  bare :
    ∀ (Route : Hist → Type) (Report : (Fin d → Bool) → (q : Hist) → Route q → Type)
    (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
      (Σ c : Physical.Broadcast axes groups cap,
        ParsedPreCall G args pin L fixed hw size base fit headerWidth U ib hb sb guess id i ⟨code q,c,claim⟩) ≃
          Σ v : Route q,Report i q v),
    {decode : ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id)) ≃
      PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report //
      ∀ i q v claim report,
        let z := decode.symm ⟨i,q,v,claim,report⟩
        let recovered := (routed i q claim).symm ⟨v,report⟩
        z.1.val=recovered.2.1.val ∧ ∀ u : Fin (R+1),
          (z.2 u).2.val=(recovered.2.2 u).val ∧ List.ofFn (z.2 u).1=List.ofFn ((G.jointGuess ib hb sb).symm i u)}

section Support

variable {gen id G pub reg pin L headerWidth code args fixed hw size base fit B}

/-- Retain precisely the same joint decoder when the returning teams have
been certified. Its physical-support reindexing only forgets the now witnessed
fact that each team can return. -/
noncomputable def PreparedHistoryDecoder.supported
    (decoder : PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B) :
  ∀ (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ active ext}) (u : Fin (R+1)),
      let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id gen n (pub u) mac node.start.bank node.memory node.pins node.used limit)
    (Route : Hist → Type) (Report : (Fin d → Bool) → (q : Hist) → Route q → Type)
    (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
      (Σ c : Physical.Broadcast axes groups cap,
        ParsedPreCall G args pin L fixed hw size base fit headerWidth U ib hb sb guess id i ⟨code q,c,claim⟩) ≃
          Σ v : Route q,Report i q v),
    {decode : JointBeforeCells (supportedTeam id B limit burst room next) ≃
      PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report //
      ∀ i q v claim report,
        let z := decode.symm ⟨i,q,v,claim,report⟩
        let recovered := (routed i q claim).symm ⟨v,report⟩
        z.1.val=recovered.2.1.val ∧ ∀ u : Fin (R+1),
          (z.2 u).2.val=(recovered.2.2 u).val ∧ List.ofFn (z.2 u).1=List.ofFn ((G.jointGuess ib hb sb).symm i u)}

 := by
  intro limit burst room next Route Report routed
  let team := supportedTeam id B limit burst room next
  have membership (y : {ext // PositiveExterior G args pin w ext}) :=
    PinStart.preCallSupport_iff (id := id) U y.val y.property
  let start := supportedTeam_start id B limit burst room next
  let before := PinStart.positivePrefixes U membership team start
  let bare := decoder.bare Route Report routed
  refine ⟨before.trans bare.val,?_⟩
  intro i q v claim r
  let issued := bare.val.symm ⟨i,q,v,claim,r⟩
  have fields := bare.property i q v claim r
  exact ⟨(PinStart.positivePrefixes_symm_wire U membership team start issued).trans fields.1,
    fun u => ⟨(PinStart.positivePrefixes_symm_return U membership team start issued u).trans ((fields.2 u).1),
      (PinStart.positivePrefixes_symm_digits U membership team start issued u).trans ((fields.2 u).2)⟩⟩

/-- Reading a supported tuple first forgets the certificate that all teams
can return, then invokes the original pre-call decoder. -/
theorem PreparedHistoryDecoder.supported_apply
    (decoder : PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ active ext}) (u : Fin (R+1)),
      let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id gen n (pub u) mac node.start.bank node.memory node.pins node.used limit)
    {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
    (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
      (Σ c : Physical.Broadcast axes groups cap,
        ParsedPreCall G args pin L fixed hw size base fit headerWidth U ib hb sb guess id i ⟨code q,c,claim⟩) ≃
          Σ v : Route q,Report i q v)
    (z : JointBeforeCells (supportedTeam id B limit burst room next)) :
    (decoder.supported limit burst room next Route Report routed).val z =
      (decoder.bare Route Report routed).val
        (PinStart.positivePrefixes U (fun y => PinStart.preCallSupport_iff (id := id) U y.val y.property)
          (supportedTeam id B limit burst room next) (supportedTeam_start id B limit burst room next) z) := rfl

end Support

/-- Recognition on one actual booted team's native preparation decides the
whole published history. The remaining routing inversion works independently
at every valid decoded history, raw pin and proposed subtotal. -/
noncomputable def decodePreparedHistory
    (recognize : ∀ (p : Fields) (z : HeaderExterior L p.bits) (u : Fin (R+1))
      (node : BootedPinStart gen G pub reg args pin z.val u), node.start.Prefix id → ∃ q, code q=p.profile) :
    PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B := by
  constructor
  intro Route Report routed
  have accepted (raw : Fin d → Bool) (p : Fields) (run : ParsedPreCall G args pin L fixed hw size base fit
      headerWidth U ib hb sb guess id raw p) : ∃ q, code q=p.profile := by
    let headers := positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
    let y := headers.symm ⟨p,run.1⟩
    let node := B y 0
    exact recognize p run.1 0 node ⟨(G.jointGuess ib hb sb).symm raw 0,run.2 0⟩
  refine ⟨jointPreparedFields G args pin L fixed hw size base fit headerWidth U ib hb sb guess code accepted routed,?_⟩
  intro i q v claim report
  let prep := jointPreparedFields G args pin L fixed hw size base fit headerWidth U ib hb sb guess code accepted routed
  let z := prep.symm ⟨i,q,v,claim,report⟩
  have row := jointPreparedFields_symm_wire G args pin L fixed hw size base fit headerWidth U ib hb sb guess
    code accepted routed i q v claim report
  refine ⟨row,fun u => ⟨jointPreparedFields_symm_return G args pin L fixed hw size base fit headerWidth U ib hb sb
    guess code accepted routed i q v claim report u,?_⟩⟩
  have digits := jointPreparedFields_symm_pin G args pin L fixed hw size base fit headerWidth U ib hb sb guess
    code accepted routed i q v claim report u
  exact congrArg List.ofFn digits

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBootedProfilePublication
section
/-! # Signed placement and directory outputs of a particular booted physical pin -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank LocalRow BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

open CellMacro.Generator RoutingISA.CompactMachine PackedHistoryCircuit

variable {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits)
    (cell : N.Site → Fin task.cube.cells) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (origin gap : ℕ)
    (f : BroadcastFrame) (hdr : List Bool) (fields : Pins.ProcessorFields (a.operands u slot packet).layout)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (v : Fin g → Bool)
    (postPin : Bank w) (pinMem : Memory w) (preRegs : Bank w) (prePlace : Memory w) (usedPin profCost : ℕ)

local notation "B" => a.operands u slot packet
local notation "loc" => privateLayout a.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
local notation "tabs" => bases origin task.cube.cables task.cube.cells dir.entries
local notation "controlBase" => controlsBase origin task.cube.cables task.cube.cells dir.entries (dir.teams*dir.sites)
local notation3 (prettyPrint := false) "sc" => Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells)
local notation "sw" => Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)
local notation "si" => reserveID (C := task.cube.cells) (suppliedID N cell edgeID portID)

set_option maxRecDepth 5500
set_option maxHeartbeats 2200000

/-- A returned placement followed by the directory writer, at the same pin
and geometry memory. The receipts carry the real routing and label tables. -/
def PublishedPin : Prop :=
    ∃ (epoch : Returns epochPlacement pub mac postPin pinMem)
      (published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2)
      (mid lastMem : Memory w),
      let pp := Directory.ISA.placement (readings mid) (loc).raw
      let lp := Directory.ISA.placement (readings mid) (tabs).livePairs
      let rows := dir.directory pp lp
      let lab := LabelIndex.layout a.frame (readings lastMem)
      epoch.val.2.2=mid ∧ published.val.2.2=lastMem ∧
      epoch.val.1.flatMap TeamRAM.Event.choices=[] ∧ published.val.1.flatMap TeamRAM.Event.choices=[] ∧
      usedPin+traceCost epoch.val.1+traceCost published.val.1 ≤
        profCost+deliveryScanTicks dir.entries dir.teams dir.sites ∧
      lastMem=Directory.ISA.publish mid a.frame a.next rows ∧ (loc).Fits w (readings prePlace) ∧
      (loc).Image (readings prePlace) dir.entries (readings mid) ∧
      ProfileRouteInputs fields f pub (Pins.extendGuess v) lastMem ∧ BootPins pub f packet.extension hdr lastMem ∧
      fields.header.length=(pub 0).val ∧ (∀ count,TablePointers (task.cube.table a.frame count) (readings lastMem)) ∧
      (∃ writer : SlottedWriter task.cube dir pp lp (B).layout pub mid a.next (Sum.elim sc (cell ∘ original))
        (numbered si) (Sum.elim sw (fun _ => dir.description)), ∀ key,
        writer.placement.key key = key.elim Sum.inr (fun j => Sum.inl (Sum.inl (suppliedPort N cell (live j))))) ∧
      (∃ (count : lab.cells=task.cube.cells) (ep : Endpoints lab (readings lastMem))
        (edges : N.CrossingEdge cell ↪ Fin lab.cableCount) (del : Fin rows.length ≃ Fin lab.deliveryCount)
        (recv : Fin rows.length → Fin task.cube.cells), (∀ i,(recv i).val=rows[i.val].cell) ∧
        RowPlacement (networkRows N cell recv (fun i => rows[i.val].width)) (fromTables lab (readings lastMem) ep)
          (finCongr count.symm) (edges.sumMap del.toEmbedding)) ∧
      ∃ scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) pub mac preRegs prePlace,
        scan.val.2=published.val.2 ∧ traceCost scan.val.1≤deliveryScanTicks dir.entries dir.teams dir.sites

section Physical

variable {R r t link inner n : ℕ} {Edge : Type} {gen : Fragment CellMacro.Generator.IO}
    {G : Wiring R r t d link inner n Edge} {pubs : Fin (R+1) → Arg → Word w}
    {registers : Fin (R+1) → RoutingISA.Bank w} {args : Fin (R+1) → UnitAddresses}
    {pin : Fin d → Bool} {wire : Exterior R r link → Bool} {teamID : Fin (R+1)}
    (run : BootedPinStart gen G pubs registers args pin wire teamID)
local notation3 (prettyPrint := false) "mac₀" => TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
local notation3 (prettyPrint := false) "lib" => install gen n mac₀
local notation3 (prettyPrint := false) "L₀" => G.pinLayout teamID (args teamID).ibase (args teamID).hbase (args teamID).starbase
local notation3 (prettyPrint := false) "f₀" => G.transferFrame teamID (args teamID).header (args teamID).dst
local notation3 (prettyPrint := false) "F₀" => G.processorFields teamID pin wire (args teamID).ibase (args teamID).hbase (args teamID).starbase
local notation3 (prettyPrint := false) "initial" => processorMemory F₀ w
local notation3 (prettyPrint := false) "pubs₀" => pubs teamID
local notation3 (prettyPrint := false) "bank₀" => registers teamID
variable {s k b depth : ℕ} {σ : Type} [Fintype σ] (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (F : Fields s task.cube.cables p task.cube.cells depth k b σ) (x : σ → Bool)
    (net : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x) (ids : ∀ c, (F.cells c).val=c.val)
    (wireFit : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^b)
    (liveWidth : ∀ j,bits (live j)=dir.block)
    (other : Arg → Word w) (old : Fin 81 → Word w) (extent raw team subtotalWidth fresh reserve gates outputs width off ell : ℕ)
    (A : AdviceLayout) (guess : Fin (G.pinLayout teamID (args teamID).ibase (args teamID).hbase (args teamID).starbase).guessWidth → Bool)
include net ids wireFit liveWidth in
/-- The concrete boot dictionary authenticates the pin of the geometry
run. All 28 emitted signed controls are available on that same memory. -/
theorem booted_profile_publication {o time : ℕ} {words : Fin o → ℕ}
    (paths : ProfilePaths (withStartup pinGeometry) (L₀).guessWidth pubs₀ lib bank₀ initial True time origin words
      (BootResidence (F:=fields) a u slot packet f₀ A pubs₀ lib hdr initial bank₀))
    (images : ∀ ret : Returns (withStartup pinGeometry) pubs₀ lib bank₀ initial,
      Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings ret.val.2.2) ∧
        ∀ i : Fin 28, readings ret.val.2.2 (controlBase+i.val)=task.controls i.val)
    (pubEq : pubs₀=(B).bank (core (withDemandBase (task.routeBank a.frame other) a.next) origin task.cube.cables task.cube.cells))
    (installed : packet.extension=signedProfileExtension task old dir origin task.cube.cables task.cube.cells
      raw team subtotalWidth fresh reserve gates outputs width off ell)
    (fits : (B).Fits w) (room : task.cube.stop<2^w) (widthOne : 1<2^w) (hk : k≤b) (hw : b≤w)
    (cells : 0<task.cube.cells) (cellsFit : task.cube.cells≤2^w)
    (span : a.next+7*dir.candidates≤origin) (rawRoom : a.next+7*dir.candidates≤task.cube.header.header)
    (dt : dir.teams=a.teams) (dp : dir.processors=a.processors) (dl : dir.literal=a.literal) (ll : dir.link=a.link)
    (fieldsPos : 0<dir.fields) (two : dir.fields≤2) (teamsPos : 0<dir.teams)
    (procs : dir.processors≤dir.sites) (entries : dir.entries≤dir.teams*dir.sites)
    (payload : dir.entries*dir.description≤dir.teams*dir.processors*(dir.literal/2))
    (bounded : dir.DestinationBounds)
    (localRoom : ∀ c, suppliedSize N cell c+gap+(∑ j,if cell (original j)=c then dir.description else 0) ≤ task.cube.cellStride)
    (globalRoom : ∀ c, suppliedSize N cell c+gap+dir.entries*dir.description≤extent)
    (ctrl : controlBase+8<2^w) (wordRoom : Directory.ISA.wordBound (Directory.ISA.placementBound dir (loc).raw (tabs).livePairs extent)<2^w)
    (dst : (f₀).dst=a.broadcastBase) (length : hdr.length=a.header) (gap₀ : task.controls 8=gap) :
    ∃ ret : Returns (withStartup pinGeometry) pubs₀ lib bank₀ initial,
      ret.val.1.flatMap TeamRAM.Event.choices=List.ofFn guess ∧ traceCost ret.val.1≤time ∧
      BootResidence (F:=fields) a u slot packet f₀ A pubs₀ lib hdr initial bank₀ guess ret.val.2.2 ∧
      (∀ i : Fin 28, readings ret.val.2.2 (controlBase+i.val)=task.controls i.val) ∧
      PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f₀ hdr fields pubs₀ lib
        guess (run.pins guess).val.2.1 (run.pins guess).val.2.2 ret.val.2.1 ret.val.2.2
        (run.used+traceCost (run.pins guess).val.1) (traceCost ret.val.1) := by
  obtain ⟨profile,eff⟩ := paths.outputs trivial
  let ret := profile guess
  have read := paths.memory ret guess (eff guess).1
  obtain ⟨img,controls⟩ := images ret
  have gapRead := (controls ⟨8,by decide⟩).trans gap₀
  have boot := run.boot
  rw [siteLibrary_installed gen n] at boot
  refine ⟨ret,(eff guess).1,(eff guess).2.1,read,controls,?_⟩
  exact signed_profile_publication task dir N cell aux siteID edgeID portID F x net ids wireFit original live liveWidth
    a u slot packet other old origin gap extent raw team subtotalWidth fresh reserve gates outputs width off ell
    boot run.stable run.positive run.pins (fun v => (run.outputs v).1) profile (fun v => (eff v).1) guess
    pubEq installed fits room widthOne hk hw cells cellsFit span rawRoom dt dp dl ll fieldsPos two teamsPos procs
    entries payload bounded localRoom globalRoom ctrl wordRoom dst length fields read img gapRead

end Physical
end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalDecodedPrefixOwnership
section
/-! # Recovering every native prefix from the prepared history decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM CellMacro.Generator BorderVNP.Cube
variable {R n w axes box lanes choices symbols : ℕ} {X : Type}
    {id : TableEntry axes box lanes choices symbols → ℕ} {gen : Fragment IO}
    (U : X → Fin (R+1) → PinStart gen n w)

private theorem prefix_ext {S : PinStart gen n w} {a b : S.Prefix id}
    (pins : List.ofFn a.1=List.ofFn b.1) (returns : a.2.val=b.2.val) : a=b := by
  obtain ⟨i,v⟩ := a
  obtain ⟨j,z⟩ := b
  obtain rfl : i=j := List.ofFn_injective pins
  exact congrArg (Sigma.mk i) (Subtype.ext returns)

/-- The exterior, raw pin word and chronological machine return determine the whole native prefix tuple. -/
theorem joint_prefix_ext {a b : Σ x : X,(u : Fin (R+1)) → (U x u).Prefix id}
    (wire : a.1=b.1) (pins : ∀ u, List.ofFn (a.2 u).1=List.ofFn (b.2 u).1)
    (returns : ∀ u, (a.2 u).2.val=(b.2 u).2.val) : a=b := by
  obtain ⟨x,p⟩ := a
  obtain ⟨y,t⟩ := b
  change x=y at wire
  subst y
  apply congrArg (Sigma.mk x)
  exact funext fun u => prefix_ext (pins u) (returns u)

end RoutingISA.Evaluator.PinStart

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (gen : Fragment IO) (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B)

/-- Restore the actual entire native tuple underlying a decoded history. The same exterior and each
team's actual pin and full chronological return are retained. This lets predicates on the complete
owned visit and all subsequent report stages use the returned source tuple directly. -/
theorem PreparedHistoryDecoder.bare_restored (i : Fin d → Bool) (q : Hist) (v : Route q)
    (claim : Fin ((R+1)*dim*tally) → Bool) (rows : Report i q v) :
    let source := (routed i q claim).symm ⟨v,rows⟩
    let x := (headers).symm ⟨(⟨code q,source.1,claim⟩ : Fields),source.2.1⟩
    let actual := fun u => (⟨(G.jointGuess ib hb sb).symm i u, source.2.2 u⟩ : (B x u).start.Prefix id)
    (decoder.bare Route Report routed).val.symm ⟨i,q,v,claim,rows⟩ = ⟨x,actual⟩ := by
  intro source x actual
  have h := (decoder.bare Route Report routed).property i q v claim rows
  apply PinStart.joint_prefix_ext (id:=id) U
  · exact Subtype.ext h.1
  · exact fun u => (h.2 u).2
  · exact fun u => (h.2 u).1

/-- Forgetting support on the restored tuple gives precisely the complete physical bare return
at the same decoded fields, on every team simultaneously. -/
theorem PreparedHistoryDecoder.supported_bare_symm
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ active ext}) (u : Fin (R+1)),
      let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id gen n (pub u) mac node.start.bank node.memory node.pins node.used limit)
    (f : PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report) :
    let P := PinStart.positivePrefixes U (fun y => PinStart.preCallSupport_iff (id:=id) U y.val y.property)
      (supportedTeam id B limit burst room next) (supportedTeam_start id B limit burst room next)
    P ((decoder.supported limit burst room next Route Report routed).val.symm f) =
      (decoder.bare Route Report routed).val.symm f := by
  intro P
  apply (decoder.bare Route Report routed).val.injective
  rw [Equiv.apply_symm_apply]
  exact (decoder.supported_apply limit burst room next routed _).symm.trans (Equiv.apply_symm_apply _ f)

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedPrefixInputs
section
/-! # Issued physical inputs on every bare and supported native tuple -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (gen : Fragment IO) (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {gen id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "Bare" =>
  ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id))
local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
local notation3 (prettyPrint := false) "decode" => (decoder.bare Route Report routed).val

/-- Reindex a physical receipt from each original issued report tuple to all
chronological pre-call tuples. The dependent carrier may refer to the team
states, returned RAM, complete report tape and any source produced there. -/
noncomputable def PreparedHistoryDecoder.issuedInputs (Data : Bare → Sort*)
    (assembled : ∀ f : Issued, Data ((decode).symm f)) (z : Bare) : Data z :=
  (Equiv.piCongrLeft' Data decode).symm assembled z

/-- The construction retains the source value and its dependent physical
witnesses at the exact inverse image of the issued fields. -/
theorem PreparedHistoryDecoder.issuedInputs_symm (Data : Bare → Sort*)
    (assembled : ∀ f : Issued, Data ((decode).symm f)) (f : Issued) :
    decoder.issuedInputs routed Data assembled ((decode).symm f)=assembled f :=
  congrFun ((Equiv.piCongrLeft' Data decode).apply_symm_apply assembled) f

variable (limit burst : ℕ) (privateSize : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ PinStart.preCallSupport (fun x u => (B x u).start) id ext}) (u : Fin (R+1)),
      let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id gen n (pub u) (TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)) node.start.bank node.memory node.pins node.used limit)
local notation3 (prettyPrint := false) "forget" =>
  PinStart.positivePrefixes U (fun x => PinStart.preCallSupport_iff (id:=id) U x.val x.property)
    (supportedTeam id B limit burst privateSize next) (supportedTeam_start id B limit burst privateSize next)
local notation3 (prettyPrint := false) "rest" f =>
  (decoder.supported limit burst privateSize next Route Report routed).val.symm f

/-- The same physical construction on the supported team tuple agrees with the
bare source even when its dependent state or ownership table varies with the
returned pins and report guesses. -/
theorem PreparedHistoryDecoder.issuedInputs_supported (Data : Bare → Type*)
    (assembled : ∀ f : Issued, Data ((decode).symm f)) (f : Issued) :
    (⟨forget (rest f),decoder.issuedInputs routed Data assembled (forget (rest f))⟩ : Sigma Data) =
      ⟨(decode).symm f,assembled f⟩ := by
  rw [PreparedHistoryDecoder.supported_bare_symm gen id G pub reg pin L headerWidth code args fixed hw size base fit B routed decoder limit burst privateSize next f]
  exact congrArg (Sigma.mk ((decode).symm f)) (decoder.issuedInputs_symm routed Data assembled f)

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenHeaderTransport
section
/-! # Transporting a published profile to its emitted header -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots GeometryAdvice
open Packing RoutingOutputs Crossing CellMacro.Generator RoutingISA.CompactMachine

/-- The profile paths and their pin publication survive the identification of the parsed
header with its emitted spelling, on the same hardware, memories and clocks. -/
theorem published_return_at_header {D p w d g o : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {task : SignedTaskArena.Layout} {dir : Directory.Layout} {N : Network D P bits}
    {cell : N.Site → Fin task.cube.cells} {edgeID : N.Edge ↪ Fin task.cube.cables} {portID : P ↪ Fin p}
    {original : Fin dir.entries → N.Site} {live : (Fin dir.teams × Fin dir.sites) ↪ P}
    {a : StartupArena} {u : Fin a.teams} {slot : ℕ} {packet : ReferencePacket w d} {origin gap : ℕ}
    {f : BroadcastFrame} {adv : AdviceLayout} {fields : Pins.ProcessorFields (a.operands u slot packet).layout}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {v : Fin g → Bool}
    {bank postPin preRegs : Bank w} {initial pinMem prePlace : Memory w} {time dest usedPin profCost : ℕ}
    {words : Fin o → ℕ} {old new : List Bool} (same : old = new)
    (paths : ProfilePaths (withStartup pinGeometry) g pub mac bank initial True time dest words
      (BootResidence (F := fields) a u slot packet f adv pub mac old initial bank))
    (published : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f old fields
      pub mac v postPin pinMem preRegs prePlace usedPin profCost) :
    ProfilePaths (withStartup pinGeometry) g pub mac bank initial True time dest words
      (BootResidence (F := fields) a u slot packet f adv pub mac new initial bank) ∧
    PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f new fields
      pub mac v postPin pinMem preRegs prePlace usedPin profCost := by
  cases same
  exact ⟨paths, published⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRoutedIssuedInputs
section
/-! # Native sources on the actual restored broadcast, pins and reports -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (gen : Fragment IO) (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {gen id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "Bare" =>
  ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id))
local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
local notation3 (prettyPrint := false) "decode" => (decoder.bare Route Report routed).val


/-- Original complete tuple from the routed report inverse. In particular the
public bank, register file and final report memory of each team are those of
the actual pinned return. -/
noncomputable def routedBareTuple (f : Issued) : Bare :=
  let i := f.1
  let q := f.2.1
  let v := f.2.2.1
  let claim := f.2.2.2.1
  let rows := f.2.2.2.2
  let source := (routed i q claim).symm ⟨v,rows⟩
  let x := (headers).symm ⟨(⟨code q,source.1,claim⟩ : Fields),source.2.1⟩
  ⟨x,fun u => ⟨(G.jointGuess ib hb sb).symm i u,source.2.2 u⟩⟩

/-- Rewrite the bare decoder inverse to the original physical return even
when the cell directories and their dependent witnesses vary with history. -/
theorem PreparedHistoryDecoder.bare_eq_routed (f : Issued) :
    (decode).symm f = routedBareTuple routed f := by
  rcases f with ⟨i,q,v,claim,reports⟩
  exact PreparedHistoryDecoder.bare_restored gen id G pub reg pin L headerWidth code args fixed hw size base fit B routed decoder i q v claim reports

/-- Read every issued field from the same bare tuple and use the actual
native routed returns as the definitional inverse. -/
noncomputable def PreparedHistoryDecoder.issuedEquiv : Bare ≃ Issued where
  toFun := decode
  invFun := routedBareTuple routed
  left_inv z := (decoder.bare_eq_routed routed ((decode) z)).symm.trans ((decode).symm_apply_apply z)
  right_inv f := (congrArg (decode) (decoder.bare_eq_routed routed f).symm).trans ((decode).apply_symm_apply f)

/-- Assemble native input data on each source tuple, before any team crosses
into a private cell. This covers fields as well as ownership receipts whose
types mention the actual final RAM. -/
noncomputable def PreparedHistoryDecoder.issuedNative (Data : Bare → Sort*)
    (build : ∀ f : Issued, Data (routedBareTuple routed f)) (z : Bare) : Data z :=
  (Equiv.piCongrLeft' Data (decoder.issuedEquiv routed)).symm build z

/-- Reading the recovered tuple returns exactly the physical source payload. -/
theorem PreparedHistoryDecoder.issuedNative_routed (Data : Bare → Sort*)
    (build : ∀ f : Issued, Data (routedBareTuple routed f)) (f : Issued) :
    decoder.issuedNative routed Data build (routedBareTuple routed f) = build f :=
  congrFun ((Equiv.piCongrLeft' Data (decoder.issuedEquiv routed)).apply_symm_apply build) f

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end
