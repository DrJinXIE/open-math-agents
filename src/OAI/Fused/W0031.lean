-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0015
import OAI.Fused.W0016
import OAI.Fused.B0370x0
import OAI.Fused.W0007
import OAI.Fused.W0006
import OAI.Fused.B0368x2
import OAI.Fused.B0341
import OAI.Fused.B0370x1
import OAI.Fused.W0021
import OAI.Computability.BorderVNP.FiniteEvaluatorCubeTripleInverse
import OAI.Fused.B0381x1

-- SOURCE OAI.Computability.BorderVNP.CubeRoutePinnedFrame
section
/-! # Routing-array pointers in the ordinary signed boot bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM TeamContraction TeamContraction.ProcessorSlots Packing RoutingOutputs

/-- The five scheduler pointers supplied by the fixed scalar bank. The count is produced later by the two writers. -/
structure TablePointers (tab : TableLayout) (mem : ℕ → ℕ) : Prop where
  records : mem (tab.frame+12) = tab.records
  widths : mem (tab.frame+16) = tab.widths
  offsets : mem (tab.frame+17) = tab.offsets
  used : mem (tab.frame+18) = tab.used
  ordinals : mem (tab.frame+20) = tab.ordinals

/-- Install the routing and task operands in the caller's public bank. The geometry and packet
encoders subsequently supply their own ordinary fields. -/
noncomputable def _root_.OAI.Computability.BorderVNP.RoutingISA.SignedTaskArena.Layout.routeBank {w : ℕ} (l : SignedTaskArena.Layout)
    (frame : ℕ) (other : Arg → Word w) (j : Arg) : Word w :=
  (l.bootOperand frame j.val).elim (other j) (TeamTapeInputEmit.word w)

variable {w : ℕ}

/-- At the five scheduler pointer positions the complete public argument bank has the
actual cube-arena values, even after the geometry and reference-packet encoders. -/
theorem pinnedTablePointers (arena : SignedTaskArena.Layout) (B : PacketOperands) (frame count : ℕ)
    (other : Arg → Word w) (origin edges cells : ℕ) (m : Memory w)
    (room : arena.cube.stop < 2^w) :
    let pub := B.bank (core (arena.routeBank frame other) origin edges cells)
    (∀ j ∈ [12,16,17,18,20], m (frame+j) = pub (Fin.ofNat 32 (j+1))) →
      TablePointers (arena.cube.table frame count) (readings m) := by
  intro pub hw
  let tab := arena.cube.table frame count
  have endRoom : arena.cube.pairBase < 2^w := by
    have low : arena.cube.pairBase ≤ arena.cube.stop := by
      unfold CubeArena.Layout.stop CubeArena.Layout.cellBank
      omega
    exact low.trans_lt room
  have fit : tab.records < 2^w ∧ tab.widths < 2^w ∧ tab.offsets < 2^w ∧ tab.used < 2^w ∧ tab.ordinals < 2^w := by
    dsimp only [tab,CubeArena.Layout.table,TableLayout.reserve]
    dsimp only [CubeArena.Layout.pairBase,TableLayout.reserveEnd] at endRoom
    omega
  have atArg (j : ℕ) (hj : j ∈ [12,16,17,18,20]) (ptr : ℕ)
      (key : arena.bootOperand frame (j+1) = some ptr) (bound : ptr < 2^w) :
      readings m (frame+j) = ptr := by
    have h := congrArg Fin.val (hw j hj)
    have lo : 7 ≤ (Fin.ofNat 32 (j+1)).val := by simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl <;> decide
    have hi : (Fin.ofNat 32 (j+1)).val ≤ 21 := by simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl <;> decide
    change (m (frame+j)).val = _
    rw [h,show pub _ = core (arena.routeBank frame other) origin edges cells (Fin.ofNat 32 (j+1)) from
      B.bank_passthrough _ _ lo hi]
    have no : core (arena.routeBank frame other) origin edges cells (Fin.ofNat 32 (j+1)) =
        arena.routeBank frame other (Fin.ofNat 32 (j+1)) := by
      simp at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl <;> rfl
    have val : (Fin.ofNat 32 (j+1)).val = j+1 := Nat.mod_eq_of_lt (by simp at hj; omega)
    rw [no,SignedTaskArena.Layout.routeBank,val,key]
    exact Nat.mod_eq_of_lt bound
  exact ⟨atArg 12 (by decide) _ rfl fit.1,atArg 16 (by decide) _ rfl fit.2.1,
    atArg 17 (by decide) _ rfl fit.2.2.1,atArg 18 (by decide) _ rfl fit.2.2.2.1,
    atArg 20 (by decide) _ rfl fit.2.2.2.2⟩

/-- The allocated startup's complete pin/profile computation preserves all five encoded
pointers in the genuine reached RAM. -/
theorem pinnedTablePointers_of_profile {d : ℕ} (task : SignedTaskArena.Layout) (start : StartupArena)
    (team : Fin start.teams) (slot count : ℕ) (p : ReferencePacket w d) (other : Arg → Word w)
    (origin edges cells : ℕ) (guess : ℕ → Bool) {f : BroadcastFrame} {advice : AdviceLayout}
    {bits : List Bool} {bank : Bank w} {saved after : Memory w} (room : task.cube.stop < 2^w) :
    let B := start.operands team slot p
    let pub := B.bank (core (task.routeBank start.frame other) origin edges cells)
    B.Fits w → ∀ {F : Pins.ProcessorFields B.layout}, JointHeader.BootHeaderState F f advice p pub bits bank saved →
      (∀ j < start.next, after j = Pins.preparedMemory B.layout guess saved B.layout.count j) →
        TablePointers (task.cube.table start.frame count) (readings after) := by
  intro B pub fitted F boot resident
  have base : (pub 0).val = start.frame := B.frameBase_word _ fitted
  have kept := (PackedHistoryCircuit.resident_frames start team slot p guess base boot resident).1
  apply pinnedTablePointers task B start.frame count other origin edges cells after room
  intro j hj
  have hj' : j < 31 := by simp at hj; omega
  simpa only [base] using kept ⟨j,hj'⟩

/-- Only the five indicated addresses are needed when a later native pass overwrites other core fields. -/
theorem TablePointers.transfer {tab : TableLayout} {m m' : ℕ → ℕ} (p : TablePointers tab m)
    (keep : ∀ j ∈ [12,16,17,18,20], m' (tab.frame+j) = m (tab.frame+j)) : TablePointers tab m' :=
  ⟨(keep 12 (by decide)).trans p.records,(keep 16 (by decide)).trans p.widths,
    (keep 17 (by decide)).trans p.offsets,(keep 18 (by decide)).trans p.used,(keep 20 (by decide)).trans p.ordinals⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteWriterReadback
section
/-! # True physical inputs and scheduler fields at the native writer return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube RoutingISA.Transmission PackedHistoryCircuit

variable {w n bits : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {r t : Bank w} {m mt : Memory w} {es : List (TeamRAM.Event w)}

/-- The secondary header and all earlier allocations are before the first emitted transmission record. -/
theorem secondary_le_records (ar : CubeArena.Layout) : ar.header.header ≤ ar.records := by
  obtain ⟨start,_,_,_,_,_,power,gap,groups,totals,owners,pairs,host⟩ := ar.group_order
  exact start.trans (power.trans ((Nat.le_add_right ..).trans (gap.trans (groups.trans (totals.trans
    (owners.trans (pairs.trans host)))))))

/-- The public writer return preserves the processor tape, substituted input, and seven transfer
parameters. Its final count comes from the shared appender, while the five scheduler pointers
come from the pinned ordinary boot frame. -/
theorem WriterHistory.routeSources (H : WriterHistory n bits pub mac r m es t mt) (ar : CubeArena.Layout)
    (frame axis num : ℕ) (ok : DataReady pub H.dataInput) (base : (pub 0).val = frame)
    (output : (DataWriter.layout (readings pub) (readings H.dataInput)).output = ar.records)
    (emit : (ar.sharedRows frame axis num).Emitted (readings H.sharedInput) (readings mt))
    (low : frame+112 ≤ ar.header.header) (prior : ∀ x < ar.header.header, H.dataInput x = m x)
    (pins : Pins.Layout) (f : BroadcastFrame) (F : Pins.ProcessorFields pins) (guess : ℕ → Bool)
    (teams : f.teams = ar.teams) (inputRoom : F.header.length ≤ frame)
    (pinRoom : frame+13 < pins.ibase ∧ pins.ibase+pins.count ≤ ar.header.header)
    (sources : ProfileRouteInputs F f pub guess m)
    (pointers : TablePointers (ar.table frame (num+ar.header.d.choose 2)) (readings m)) :
    (ar.table frame (num+ar.header.d.choose 2)).frameFields (readings mt) ∧ ProfileRouteInputs F f pub guess mt := by
  let g := ar.sharedRows frame axis num
  let tab := ar.table frame (num+ar.header.d.choose 2)
  have image := H.dataImage ok
  rw [image] at emit
  have keep (x : ℕ) (hx : x < ar.header.header) (field : x ≠ frame+13) : mt x = m x := by
    have h₁ := CubeArena.emitted_before_records _ pub H.dataInput emit base.symm output.symm x
      (output.symm ▸ hx.trans_le (secondary_le_records ar)) (base.symm ▸ field)
    exact (Fin.ext h₁).trans (prior x hx)
  have fixed (k : ℕ) (hk : k < 112) (hne : k ≠ 13) : mt (frame+k) = m (frame+k) :=
    keep _ ((Nat.add_lt_add_left hk _).trans_le low) (by omega)
  have final := sources.congr (fun x hx => keep x (by omega) (by omega))
    (fun j hj => keep _ (by omega) (by omega)) (fun j hj => by rw [base]; apply fixed <;> simp at hj <;> omega)
  have ptr := pointers.transfer (fun j hj => by
    change readings mt (frame+j) = readings m (frame+j)
    apply congrArg Fin.val
    apply fixed <;> simp at hj <;> omega)
  have teamAt : readings mt (frame+1) = ar.teams := base ▸ final.broadcast.2.1.trans teams
  have countAt : readings mt (frame+13) = num+ar.header.d.choose 2 := emit.count
  exact ⟨⟨teamAt,ptr.records,countAt,ptr.widths,ptr.offsets,ptr.used,ptr.ordinals⟩,final⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRoutePreparedSchedule
section
/-! # Joint transmission preparation at the return of the signed native schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube BorderVNP.Cube.Physical PackedHistoryCircuit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
variable {frame : ℕ} {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
variable {startReg endReg : Fin (R+1) → Bank w} {initial final : Fin (R+1) → Memory w}
variable {log : Fin (R+1) → List (TeamRAM.Event w)} {dst ib hb sb : Fin (R+1) → ℕ}
variable {guess : Fin (R+1) → ℕ → Bool}
local notation "entries" => List.length (D.directory pp lp)
local notation "sharedLayout" => ar.sharedRows frame (Fin.val (Prod.fst decl)) (List.length (D.directory pp lp))
local notation "tab" => ar.table frame (List.length (D.directory pp lp)+ar.header.d.choose 2)
local notation "row" => RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h decl group
local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "PF" => fun u => G.processorFields u pin ext (ib u) (hb u) (sb u)
local notation "BF" => fun u => G.transferFrame u wire.header (dst u)

/-- The group schedule's real consecutive writer returns populate a single common routing
table. Both data and shared records, every assigned receiving bank, the transfer operands,
and every original and substituted input word are certified on the returned memories. -/
theorem SharedRoutePrepared.of_scheduled_writers
    (H : ∀ u, WriterHistory ar.n (Tally.selectorWidth ar.n ar.K ar.h) (pub u) (mac u)
      (startReg u) (initial u) (log u) (endReg u) (final u))
    (demand : ∀ u, DemandInput ar D pp lp owner (pub u) (H u).dataInput)
    (teamCount : R+1 = ar.teams) (enough : 2 < ar.teams)
    (widths : wire.width = tableWidth tab row teamCount)
    (space : entries+ar.header.d.choose 2 ≤ ar.maxRows) (arenaFit : ar.stop < 2^w)
    (rowFit : (tab).RowsFit w row)
    (capacity : ∀ u x y, wire.header+legLoad enough ((tab).widthMatrix row) x y+
      legLoad enough ((tab).widthMatrix row) y x ≤ ((BF) u).capacity)
    (low : frame+112 ≤ ar.header.header) (base : ∀ u, (pub u 0).val = frame)
    (prior : ∀ u x, x < ar.header.header → (H u).dataInput x = initial u x)
    (ptr : ∀ u, TablePointers tab (readings (initial u)))
    (sources : ∀ u, ProfileRouteInputs ((PF) u) ((BF) u) (pub u) (guess u) (initial u))
    (inputLow : ∀ u, ((PF) u).header.length ≤ frame)
    (subLow : ∀ u, frame+13 < ib u ∧ ib u+((PL) u).count ≤ ar.header.header)
    (frameFit : ∀ u, ((BF) u).Fits w (pub u 0).val)
    (fields : ∀ u, (sharedLayout).Fields (readings (H u).sharedInput))
    (fitted : ∀ u, (sharedLayout).Fits w (readings (H u).sharedInput))
    (symbols : ∀ u, SymbolFrame sharedLayout (readings (H u).sharedInput) ar.header.blocks ar.K ar.h decl group)
    (pins : ∀ u, (DataWriter.layout (readings (pub u)) (readings (H u).dataInput)).pins = (PL) u)
    {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (id : I ↪ ℕ) (width : I → ℕ)
    (placement : Packing.Directory.BankPlacement D pp lp I cell id width) (bounds : D.DestinationBounds)
    (slabs : ∀ c, Packing.Directory.DataSlabs.size cell width c ≤ ar.cellStride)
    (processors : D.processors = r) (literal : D.literal = G.program.length+t) :
    SharedRoutePrepared G pin ext wire D pp lp owner ar.cellBank ar.cellStride tab row pub final dst ib hb sb guess ∧
      ∀ u, Runs (pub u) (mac u) (scheduleGroups ar.n (Tally.selectorWidth ar.n ar.K ar.h))
        (startReg u) (initial u) (log u) (endReg u) (final u) ∧ (sharedLayout).Emitted (readings (H u).sharedInput) (readings (final u)) := by
  have below := secondary_le_records ar
  have fr : frame+31 ≤ ar.records := by omega
  have allocated := ar.table_allocated enough fr space arenaFit
  have recLow : ar.records ≤ ar.pairBase := by unfold CubeArena.Layout.pairBase TableLayout.reserveEnd; omega
  have pack (u : Fin (R+1)) := by
    let d := DataWriter.layout (readings (pub u)) (readings (H u).dataInput)
    have dp : D.processors = d.pins.processors := by rw [show d.pins = _ from pins u]; exact processors
    have dl : D.literal = d.pins.literal := by rw [show d.pins = _ from pins u]; exact literal
    have inp : d.pins.processors*d.pins.stride ≤ ar.pairBase := by
      rw [show d.pins = _ from pins u]
      have fit := (frameFit u).input
      have stride : ((PL) u).stride = ((BF) u).stride := by
        dsimp [Wiring.pinLayout,Wiring.transferFrame,Pins.Layout.stride,Pins.Layout.offset,BroadcastFrame.stride]
        omega
      rw [stride]
      exact fit.trans ((base u).symm ▸ ((Nat.le_add_right ..).trans (fr.trans recLow)))
    have sub : d.pins.ibase+d.pins.count ≤ ar.pairBase := by
      rw [show d.pins = _ from pins u]
      exact (subLow u).2.trans (below.trans recLow)
    exact (H u).placed (ar := ar) (g := sharedLayout) (decl := decl) (demand u) (base u) rfl rfl rfl rfl rfl rfl
      enough fr space arenaFit (fields u) (fitted u) (symbols u) cell id width placement bounds slabs dp dl inp sub
  have source (u : Fin (R+1)) := (H u).routeSources ar frame decl.1.val entries (demand u).ready (base u)
    (demand u).records (pack u).1 low (prior u) ((PL) u) ((BF) u) ((PF) u) (guess u) teamCount (inputLow u)
    (subLow u) (sources u) (ptr u)
  refine ⟨⟨teamCount,widths,allocated.1,TableLayout.reserve_ordered fr space,rowFit,base,
    fun u => (source u).1,fun u => (pack u).2.1,fun u => (source u).2.broadcast,frameFit,capacity,
    fun u => (source u).2.physical,fun u => (inputLow u).trans ((Nat.le_add_right ..).trans fr),
    fun u => ?_,fun u => (source u).2.substituted,fun u => (subLow u).2.trans below⟩,fun u => ⟨(H u).runs,(pack u).1⟩⟩
  have pinEq : (DataWriter.layout (readings (pub u)) (readings (H u).dataInput)).pins = G.pinLayout u (ib u) (hb u) (sb u) := pins u
  rw [← pinEq]
  exact (pack u).2.2

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteProfileDataFrame
section
/-! # Actual scalar operands at private placement and demand publication

The pin layout, raw-delivery base and scheduler-record pointer arrive through
the ordinary public bank. The cell directory arrives through the selected
extended packet. Private placement writes above the complete boot frame.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing Packing.RoutingOutputs DiagonalResidueRAM GeometryAdvice CubeHeaderInstall

variable {w d : ℕ}

/-- The demand writer uses public argument nine while the routing table occupies
other arguments. The same public bank can therefore be used for both pinned-frame
theorems, in either allocation order. -/
theorem routeBank_withDemandBase (task : SignedTaskArena.Layout) (frame base : ℕ) (other : Arg → Word w) :
    task.routeBank frame (withDemandBase other base) = withDemandBase (task.routeBank frame other) base := by
  funext j
  by_cases same : j = 9
  · subst j
    change withDemandBase other base 9 = withDemandBase (task.routeBank frame other) base 9
    simp [withDemandBase]
  · simp [SignedTaskArena.Layout.routeBank,withDemandBase,Function.update_of_ne same]

/-- Slot 72 is the host-directory pointer in the genuine joint geometry and cube
extension. Both overlay stages leave its cube-arena operand in place. -/
theorem joint_hostWord (ar : CubeArena.Layout) (old : Fin 81 → Word w)
    (fresh profile gates outputs width off ell : ℕ) (fit : ar.hostDirectory < 2^w) :
    (jointFields (ar.extension old) fresh profile gates outputs width off ell ar.header.d ar.n
      ar.header.blocks ar.b ar.h ar.s (41 : Fin 81)).val = ar.hostDirectory := by
  unfold jointFields
  rw [Allocation.fields_other _ _ _ _ _ _ _ _ 41 (by decide),
    pinFields_other _ _ _ _ _ _ _ _ 41 (by decide)]
  change (TeamTapeInputEmit.word w ar.hostDirectory).val = ar.hostDirectory
  exact Nat.mod_eq_of_lt fit

/-- The signed tally allocator also forwards this cube operand in its reference
extension. Both stored unsigned words represent the same physical address. -/
theorem signed_hostWord (task : SignedTaskArena.Layout) (old : Fin 81 → Word w)
    (raw team subtotalWidth : ℕ) (fit : task.cube.hostDirectory < 2^w) :
    (task.extension raw team subtotalWidth old (41 : Fin 81)).val = task.cube.hostDirectory := by
  change (TeamTapeInputEmit.word w ((TeamTapeInputEmit.word w task.cube.hostDirectory).val)).val = _
  exact (Nat.mod_eq_of_lt (Fin.isLt _)).trans (Nat.mod_eq_of_lt fit)

/-- The pack-history routing, private-directory and geometry overlays preserve the
underlying host word in the literal selected by the signed startup. -/
theorem routed_hostWord (old : Fin 81 → Word w) (D : Directory.Layout)
    (origin edges cells live fresh reserve gates outputs width off ell : ℕ) :
    Allocation.fields (controlsExtension (directoryFields old D) origin edges cells D.entries live)
      fresh reserve gates outputs width off ell (41 : Fin 81) = old 41 := by
  rw [Allocation.fields_other _ _ _ _ _ _ _ _ 41 (by decide),
    controlsExtension_other _ _ _ _ _ _ 41 (by decide),extension_other _ _ _ _ _ 41 (by decide)]
  rfl

/-- The four data compiler inputs at the returned private-slot memory. The selected
substitution and broadcast have already run. Their writes cannot change the ordinary
pin fields or the three physical directory pointers. -/
theorem slotted_dataFrame (task : SignedTaskArena.Layout) (start : StartupArena)
    (team : Fin start.teams) (slot : ℕ) (packet : ReferencePacket w d) (other : Arg → Word w)
    (origin edges cells entries desc gap : ℕ) {f : BroadcastFrame} {A : AdviceLayout} {bits : List Bool}
    {z : Bank w} {saved profile slotted : Memory w} (guess : ℕ → Bool)
    (room : start.next ≤ origin) (nextFit : start.next < 2^w) (outFit : task.cube.records < 2^w)
    (host : (packet.extension (41 : Fin 81)).val = task.cube.hostDirectory) :
    let B := start.operands team slot packet
    let args := core (withDemandBase (task.routeBank start.frame other) start.next) origin edges cells
    let pub := B.bank args
    B.Fits w → ∀ {F : Pins.ProcessorFields B.layout},
      JointHeader.BootHeaderState F f A packet pub bits z saved →
      (∀ j < start.next, profile j = Pins.preparedMemory B.layout guess saved B.layout.count j) →
      (privateLayout start.frame origin edges cells entries desc gap).Image (readings profile) entries (readings slotted) →
      Pins.Frame B.layout (readings pub) (readings slotted) ∧
      readings slotted (start.frame+8) = start.next ∧ readings slotted (start.frame+12) = task.cube.records ∧
      readings slotted (start.frame+72) = task.cube.hostDirectory := by
  intro B args pub fit F boot resident place
  have base : (pub 0).val = start.frame := B.frameBase_word args fit
  obtain ⟨ordinary,extended⟩ := resident_frames start team slot packet guess base boot resident
  have low := (routeInput_room start team slot packet F).2.1
  have kept (k : ℕ) (hk : k < 112) : slotted (start.frame+k) = profile (start.frame+k) :=
    Fin.ext (private_before_ends place _ (by dsimp [bases]; omega))
  have written (i : Fin 31) : slotted ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1)) := by
    have h := kept i.val (by have := i.isLt; omega)
    rw [← base] at h
    exact h.trans (ordinary i)
  have frameEq (i : ℕ) (hi : i < 31) :
      frameField (readings pub) (readings slotted) i = frameField (readings pub) (readings saved) i :=
    congrArg Fin.val ((written ⟨i,hi⟩).trans (boot.core ⟨i,hi⟩).symm)
  have field8 := written 8
  have field12 := written 12
  have field72 := extended (41 : Fin 81)
  rw [base] at field8 field12 field72
  refine ⟨(boot.frame.congr frameEq).pins,?_,?_,?_⟩
  · refine (congrArg Fin.val field8).trans ?_
    change (B.bank args 9).val = start.next
    rw [B.bank_passthrough args 9 (by decide) (by decide)]
    change (withDemandBase _ start.next 9).val = start.next
    rw [withDemandBase,Function.update_self,word_val _ _ nextFit]
  · refine (congrArg Fin.val field12).trans ?_
    change (B.bank args 13).val = task.cube.records
    rw [B.bank_passthrough args 13 (by decide) (by decide)]
    change (withDemandBase (task.routeBank start.frame other) start.next 13).val = _
    rw [withDemandBase,Function.update_of_ne (by decide : (13 : Arg) ≠ 9)]
    exact Nat.mod_eq_of_lt outFit
  · have h : profile (start.frame+72) = packet.extension 41 := by simpa only [Nat.add_assoc,show 31+(41 : Fin 81).val = 72 by decide] using field72
    exact (congrArg Fin.val ((kept 72 (by decide)).trans h)).trans host

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteJointPacket
section
/-! # One extended literal for signed geometry, routing, cube and tally

The chosen reader supplies one 81-word reference-packet extension. Its geometry
words and demand-directory pointers occupy positions disjoint from the cube,
lookup and tally operands. The two representations below give the same packet
word for word, so both native startup proofs apply to one physical execution.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA CubeHeaderInstall Packing RoutingOutputs GeometryAdvice

variable {w : ℕ}

/-- The nine words that belong to routing geometry and the positive-width delivery
directory within the complete reference extension. -/
private def routingFields : List ℕ := [64,65,66,67,68,69,70,87,92]

/-- The complete placement and demand operands on an otherwise supplied reference. -/
def routingExtension (old : Fin 81 → Word w) (D : Directory.Layout) (origin edges cells : ℕ) : Fin 81 → Word w :=
  controlsExtension (directoryFields old D) origin edges cells D.entries (D.teams*D.sites)

private theorem routingExtension_other (old : Fin 81 → Word w) (D : Directory.Layout)
    (origin edges cells : ℕ) (i : Fin 81) (h : i.val+31 ∉ routingFields) :
    routingExtension old D origin edges cells i = old i := by
  simp only [routingFields,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  rw [routingExtension,controlsExtension_other _ _ _ _ _ _ _ (by tauto),
    extension_other _ _ _ _ _ _ (by simp only [List.mem_cons,List.not_mem_nil,or_false]; tauto)]
  unfold directoryFields
  split <;> simp_all

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
/-- The natural-valued tally frame already contains each original cube operand.
A second cube overlay recovers the same stored machine word, including its residue. -/
theorem cube_over_signed (task : SignedTaskArena.Layout) (raw team subtotalWidth : ℕ) (old : Fin 81 → Word w) :
    task.cube.extension (task.extension raw team subtotalWidth old) = task.extension raw team subtotalWidth old := by
  have repack (x : Word w) : TeamTapeInputEmit.word w x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  funext i
  fin_cases i <;> first | rfl | exact (repack (TeamTapeInputEmit.word w _)).symm

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
/-- Geometry/placement and static cube/header overlays commute on every one of
the 81 positions. This calculation depends only on the published address layout. -/
private theorem commute (ar : CubeArena.Layout) (old : Fin 81 → Word w) (D : Directory.Layout)
    (origin edges cells header d a bc blocks profile cap : ℕ) :
    pinFields (ar.extension (routingExtension old D origin edges cells)) header d a bc blocks profile cap =
      routingExtension (pinFields (ar.extension old) header d a bc blocks profile cap) D origin edges cells := by
  funext i
  fin_cases i <;> rfl

/-- The one literal vector used by the chosen reader in the signed profile, cube
and sparse report. The initial length-dependent values include the task windows,
report arena, host and pair directories, and the originally supplied fields. -/
noncomputable def signedProfileExtension (task : SignedTaskArena.Layout) (old : Fin 81 → Word w)
    (D : Directory.Layout) (origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell : ℕ) :
    Fin 81 → Word w :=
  jointFields (task.cube.extension (routingExtension (task.extension raw team subtotalWidth old) D origin edges cells))
    fresh profile gates outputs width off ell task.cube.header.d task.cube.n task.cube.header.blocks
    task.cube.b task.cube.h task.cube.s

/-- The chosen packet is exactly the extension required by the profile's geometry,
private placement, and populated directory. Its remaining words are the same
tally/cube packet with the secondary cube bootstrap operands installed. -/
theorem signedProfileExtension_geometry (task : SignedTaskArena.Layout) (old : Fin 81 → Word w)
    (D : Directory.Layout) (origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell : ℕ) :
    signedProfileExtension task old D origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell =
      Allocation.fields (controlsExtension (directoryFields
        (pinFields (task.extension raw team subtotalWidth old) (Allocation.stop fresh profile gates outputs width w)
          task.cube.header.d (task.cube.n+1) (task.cube.h*task.cube.b) task.cube.header.blocks profile
          (Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)) D)
        origin edges cells D.entries (D.teams*D.sites)) fresh profile gates outputs width off ell := by
  unfold signedProfileExtension jointFields
  rw [commute,cube_over_signed]
  rfl

/-- Every lookup, fixed task and tally word outside the geometry, directory and
secondary-header writes has exactly the stored signed-task value in the same vector. -/
theorem signedProfileExtension_taskWord (task : SignedTaskArena.Layout) (old : Fin 81 → Word w)
    (D : Directory.Layout) (origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell : ℕ)
    (i : Fin 81) (unused : i.val+31 ∉ [59,60,61,63,64,65,66,67,68,69,70,87,92,96,97,98,99,100,101,104,105,106,107,108,109,110,111]) :
    signedProfileExtension task old D origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell i =
      task.extension raw team subtotalWidth old i := by
  rw [signedProfileExtension_geometry,Allocation.fields_other _ _ _ _ _ _ _ _ i (by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; tauto)]
  change routingExtension _ D origin edges cells i = _
  rw [routingExtension_other _ _ _ _ _ _ (by
    simp only [routingFields,List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; tauto)]
  exact pinFields_other _ _ _ _ _ _ _ _ i (by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at unused ⊢; tauto)

/-- The physical group budget (frame 31) stays in the caller's first
reference-extension word, including in the baseline passed to the native
cube scheduler. -/
theorem routingExtension_budgetWord (task : SignedTaskArena.Layout) (old : Fin 81 → Word w)
    (D : Directory.Layout) (origin edges cells raw team subtotalWidth : ℕ) :
    routingExtension (task.extension raw team subtotalWidth old) D origin edges cells 0 = old 0 := by
  rw [routingExtension_other _ _ _ _ _ _ (by decide)]
  apply Fin.ext
  exact Nat.mod_eq_of_lt (old 0).isLt

/-- The selected routing extension sets the indirect control pointer used by the
cell writer; the geometry overlay does not replace this routing slot. -/
theorem signedProfileExtension_controlPointer (task : SignedTaskArena.Layout) (old : Fin 81 → Word w)
    (D : Directory.Layout) (origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell : ℕ)
    (fit : controlsBase origin edges cells D.entries (D.teams*D.sites) < 2^w) :
    (signedProfileExtension task old D origin edges cells raw team subtotalWidth fresh profile gates outputs
      width off ell (61 : Fin 81)).val = controlsBase origin edges cells D.entries (D.teams*D.sites) := by
  rw [signedProfileExtension_geometry,Allocation.fields_other _ _ _ _ _ _ _ _ 61 (by decide)]
  exact Nat.mod_eq_of_lt fit

/-- The five lookup operands and the four native deck operands all survive as the
same signed-task words in the selected reference packet. Indices count from zero
inside the 81-word literal, whose first word goes to frame position 31. -/
theorem signedProfileExtension_lookupWord (task : SignedTaskArena.Layout) (old : Fin 81 → Word w)
    (D : Directory.Layout) (origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell : ℕ)
    (i : Fin 81) (field : i.val ∈ [14,40,49,52,53,16,48,50,51]) :
    signedProfileExtension task old D origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell i =
      task.extension raw team subtotalWidth old i := by
  apply signedProfileExtension_taskWord
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at field ⊢
  omega

/-- Each signed report operand at its specified position is the allocator's
actual unsigned value when it fits in the selected reader word. -/
theorem signedProfileExtension_report (task : SignedTaskArena.Layout) (old : Fin 81 → Word w)
    (D : Directory.Layout) (origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell : ℕ)
    (i : Fin 81) (report : i.val+31 ∈ [33,34,35,36,38,39,40,44,45,46,71,80,89,90,95]) :
    let previous := fun k => (task.cube.extension old ⟨min (k-31) 80,by omega⟩).val
    let value := task.reportFields raw team subtotalWidth previous (31+i.val)
    value < 2^w → (signedProfileExtension task old D origin edges cells raw team subtotalWidth fresh profile
      gates outputs width off ell i).val = value := by
  intro previous value fit
  rw [signedProfileExtension_taskWord]
  · exact Nat.mod_eq_of_lt fit
  · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at report ⊢
    omega

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteAllTaskControls
section
/-! # All 37 signed-task control words in the actual published directory state

The real geometry output has 28 primary controls followed by nine sparse
argument controls. The reference-packet extension points to that output and
the directory reserves its compact demand stream below it.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM VerifierNetwork RoutingISA GeometryFrameEncoding ParseBatchSort
open Packing RoutingOutputs TeamContraction ProcessorSlots Diagonal.ExternalSew.FieldExport

variable {w d : ℕ}

/-- The native signed profile return retains the pointer encoded in its own reference
packet. The pointer addresses the same geometry controls as the literal circuit. -/
theorem BootResidence.selected_controlPointer (a : StartupArena) (u : Fin a.teams) (slot : ℕ)
    (packet : ReferencePacket w d) (task : SignedTaskArena.Layout) (old : Fin 81 → Word w)
    (D : Directory.Layout) (origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell : ℕ)
    {F : Pins.ProcessorFields (a.operands u slot packet).layout} {f : BroadcastFrame} {A : AdviceLayout}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bits : List Bool} {bank : Bank w}
    {initial after : Memory w} {k : ℕ} {g : Fin k → Bool}
    (path : BootResidence (F := F) a u slot packet f A pub mac bits initial bank g after)
    (base : (pub 0).val = a.frame)
    (selected : packet.extension = signedProfileExtension task old D origin edges cells raw team subtotalWidth
      fresh profile gates outputs width off ell)
    (fit : controlsBase origin edges cells D.entries (D.teams*D.sites) < 2^w) :
    readings after (a.frame+92) = controlsBase origin edges cells D.entries (D.teams*D.sites) := by
  obtain ⟨_,_,_,_,boot,resident⟩ := path
  have ext := (resident_frames a u slot packet (Pins.extendGuess g) base boot resident).2 (61 : Fin 81)
  rw [base,Nat.add_assoc,show 31+(61 : Fin 81).val = 92 by decide,selected] at ext
  exact (congrArg Fin.val ext).trans (signedProfileExtension_controlPointer task old D _ _ _ _ _ _ _ _ _ _ _ _ _ fit)

/-- The entire 37-word control vector lies before the cube header placed at the
end of the signed geometry allocation. The output arity is the true cable prefix,
directory columns, private markers, controls and the remaining geometry words. -/
theorem taskControls_before_header (fresh profile gates width wordSize edges cells entries live remaining : ℕ) :
    let outputs := edges*3+(RoutingOutputs.count edges cells entries live+
      ((cells+(entries+cells))+(28+(9+remaining))))
    let origin := GeometryAdvice.Allocation.dest fresh profile gates outputs width
    controlsBase origin edges cells entries live+37 ≤
      GeometryAdvice.Allocation.stop fresh profile gates outputs width wordSize := by
  intro outputs origin
  have used : controlsBase origin edges cells entries live+37+remaining = origin+outputs := by
    dsimp [outputs,controlsBase,bases,RoutingOutputs.count]
    omega
  unfold GeometryAdvice.Allocation.stop GeometryAdvice.Allocation.packed GeometryAdvice.Allocation.dense
  change _ ≤ origin+outputs+_+_
  omega

/-- A common control vector at all absolute positions from zero through 36. -/
noncomputable def allTaskControls (task : SignedTaskArena.Layout) (bits : ℕ)
    (fits : ∀ i : Fin 37, task.controls i.val < 2^bits) (i : Fin 37) : Fin (2^bits) :=
  ⟨task.controls i.val,fits i⟩

/-- The literal circuit emits the caller's full allocated task geometry. Both contiguous
parts survive demand publication. This includes the two cell-bank words, the four
bundle ordinal operands, the sparse report bases and the fragment directory controls. -/
theorem profile_published_taskControls {S Z : Type*} [Fintype S] [Fintype Z]
    {s edges n cells e k b o origin frame next gap : ℕ} {profile placed : Memory w}
    (D : Directory.Layout) (task : SignedTaskArena.Layout) (fits : ∀ i : Fin 37, task.controls i.val < 2^b)
    (F : CellAddressCircuit.Fields s edges n cells e k b (S ⊕ Bool)) (hk : k ≤ b)
    (old : Fin D.entries → Fin s) (ports : Fin (D.teams*D.sites) → Fin n)
    (rest : VerifierNetwork.Frame (S ⊕ Bool) (Outputs o b)) (source : VerifierNetwork.Frame Z S) (input : Z → Bool)
    (width : b ≤ w) (lower : frame+112 ≤ next) (room : next+7*D.candidates ≤ origin)
    (place : (privateLayout frame origin edges cells D.entries D.description gap).Image
      (readings profile) D.entries (readings placed))
    (pointer : readings profile (frame+92) = controlsBase origin edges cells D.entries (D.teams*D.sites)) :
    let c := allTaskControls task b fits
    let head := fun i : Fin 28 => c (i.castAdd 9)
    let tail := fun i : Fin 9 => c (Fin.natAdd 28 i)
    let t := bases origin edges cells D.entries
    let rows := D.directory (Directory.ISA.placement (readings placed) t.privatePairs)
      (Directory.ISA.placement (readings placed) t.livePairs)
    let mem := readings (Directory.ISA.publish placed frame next rows)
    let addr := controlsBase origin edges cells D.entries (D.teams*D.sites)
    (∀ i, readings profile (origin+i.val) = value (fun j =>
      (controlEmitter F hk old ports (withControls tail rest) source head).eval input (i,j))) →
      mem (frame+92) = addr ∧ ∀ i : Fin 37, mem (addr+i.val) = task.controls i.val := by
  intro c head tail t rows mem addr out
  obtain ⟨primary,extra,_⟩ := sparse_argument_controls F hk old ports rest source head tail input origin profile width out
  obtain ⟨ptr,_⟩ := directoryPublished_controls D _ _ (fun i => task.controls i.val) lower room place pointer primary
  refine ⟨ptr,?_⟩
  have len : 7*rows.length ≤ 7*D.candidates := Nat.mul_le_mul_left 7 (D.directory_length_le _ _)
  have keep (i : Fin 37) : mem (addr+i.val) = readings profile (addr+i.val) :=
    congrArg Fin.val (directoryPublished_control (live := D.teams*D.sites) rows place lower (by omega) i.val)
  intro i
  rw [keep i]
  refine Fin.addCases (m := 28) (n := 9) (motive := fun j => readings profile (addr+j.val) = task.controls j.val)
    (fun j => primary j) (fun j => ?_) i
  have e : readings profile (addr+28+j.val) = task.controls (28+j.val) := extra j
  simpa only [Fin.val_natAdd,Nat.add_assoc] using e

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRoutePublishedPointers
section
/-! # Pinned scheduler pointers after the actual delivery-directory publication -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction TeamContraction.ProcessorSlots Packing RoutingOutputs

variable {w d : ℕ} (task : SignedTaskArena.Layout) (start : StartupArena) (team : Fin start.teams)
variable (slot : ℕ) (p : ReferencePacket w d)

/-- The true time-zero public scalar choices are still the routing table pointers at the
entry of the group schedule, after private placement and publishing the compacted delivery rows. -/
theorem BootResidence.demandPointers {k entries desc gap : ℕ} (count : ℕ) (other : Arg → Word w)
    (origin edges cells : ℕ) {f : BroadcastFrame} {advice : AdviceLayout} {mac : TeamOpcode.Macros w 8}
    {bits : List Bool} {bank : Bank w} {initial after placed : Memory w} {g : Fin k → Bool}
    (room : task.cube.stop < 2^w) :
    let B := start.operands team slot p
    let pub := B.bank (core (task.routeBank start.frame other) origin edges cells)
    B.Fits w → ∀ {F : Pins.ProcessorFields B.layout},
      BootResidence (F := F) start team slot p f advice pub mac bits initial bank g after →
      (privateLayout start.frame origin edges cells entries desc gap).Image (readings after) entries (readings placed) →
      start.next ≤ origin → ∀ rows : List Directory.Row,
      TablePointers (task.cube.table start.frame count) (readings (Directory.ISA.publish placed start.frame start.next rows)) := by
  intro B pub fits F history placement reserve rows
  obtain ⟨_,_,_,_,boot,resident⟩ := history
  have old := pinnedTablePointers_of_profile task start team slot count p other origin edges cells
    (Pins.extendGuess g) room fits boot resident
  apply old.transfer
  intro j hj
  have small : j < 112 ∧ j ≠ 9 := by simp at hj; omega
  have low : start.frame+j < start.next := by
    dsimp only [StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]
    omega
  exact congrArg Fin.val (directoryPublished_low rows placement reserve (start.frame+j) low (fun eq => small.2 (Nat.add_left_cancel eq)))

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedGeometryPacket
section
/-! # One extension for the signed geometry, routing directory and cube cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA CubeHeaderInstall Packing RoutingOutputs GeometryAdvice

variable {w : ℕ}

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2200000 in
/-- Installing the directory in the supplied old words before building a signed
task gives the same 81-word array as the physical directory and cube overlays.
Every surviving old word is preserved at its original address. -/
theorem signed_routing_extension (task : SignedTaskArena.Layout) (old : Fin 81 → Word w) (D : Directory.Layout)
    (origin edges cells raw team subtotalWidth : ℕ) :
    task.extension raw team subtotalWidth (routingExtension old D origin edges cells) =
      task.cube.extension (routingExtension (task.extension raw team subtotalWidth old) D origin edges cells) := by
  have repack (v : Word w) : TeamTapeInputEmit.word w v.val = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
  funext i
  fin_cases i <;> first | rfl | exact repack _

/-- The geometry packet's pinned input vector, including the routing words,
is exactly the signed extension read by native demand publication. -/
theorem signed_geometry_packet (task : SignedTaskArena.Layout) (old : Fin 81 → Word w) (D : Directory.Layout)
    (origin edges cells raw team subtotal fresh profile gates outputs width off ell : ℕ) :
    Allocation.fields
      (pinFields (task.extension raw team subtotal (routingExtension old D origin edges cells))
        (Allocation.stop fresh profile gates outputs width w) task.cube.header.d (task.cube.n+1)
        (task.cube.h*task.cube.b) task.cube.header.blocks profile
        (Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s))
      fresh profile gates outputs width off ell =
      signedProfileExtension task old D origin edges cells raw team subtotal fresh profile gates outputs width off ell := by
  rw [signed_routing_extension]
  rfl

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterReturnedOwnedFamily
section
/-! # Recovering the routed assignment from the returning native machines

The public minimum and all actual owned scans decode the raw shared rows.
The declaration now fixes the greedy schedule for the decoded selectors.
Replay then uses exactly the original owned entry memories, register banks,
and event lists. Its one recovered assignment accounts for the private tapes
and the final endpoint and vertex banks of those same runs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter
open TeamRows Scatter.Assignment DiagonalTallyPacketEmit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}

/-- The fitted physical inputs and consecutive returns from transmission, installation,
and the owned traversal. The last installer registers and memory are the actual
entry state of the runs recorded in `F`. -/
structure OwnedHandoff (f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins)
    (g : SharedRows.Layout) (src : Fin (R+1) → ℕ → ℕ) (ar : CubeArena.Layout)
    (decl : LengthDeclaration ar.n ar.header.d) (group : Fin ar.header.d → Fin (R+1))
    (template : Frame) (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (count : ℕ)
    (F : TeamRows.Returns (Fin (R+1)) ar w) : Prop where
  /-- The public argument bank is the one used by the completed transmission. -/
  pub : ∀ u, F.pub u = (H u).pub
  /-- The macro bank stays fixed between the two native stages. -/
  macros : ∀ u, F.macros u = (H u).macros
  /-- The row-view bank base and spacing agree with the scanner's allocation. -/
  banks : g.banks = ar.pairBase
  /-- The physical stride at every directed view. -/
  spacing : g.stride = ar.pairStride
  /-- Fitted arithmetic and scratch allocation of each team. -/
  room : ∀ u, ar.ReplayRoom w (readings (H u).pub 0)
  /-- The table checked by the actual returned delivery is the scanner's table. -/
  table : ∀ u, f.table = ar.table (readings (H u).pub 0) count
  /-- The returned primary frame is the physical shared writer's primary frame. -/
  frame : ∀ u, g.frame = readings (H u).pub 0
  /-- The shared writer's source contains the advertised declaration and owner words. -/
  source : ∀ u, ar.ScannerWords (readings (H u).pub 0) u.val decl.1.val (fun x => (group x).val)
    (readings (H u).pub) (src u) decl.2
  /-- Constant table entries and their physical placement fit the word width. -/
  fits : ∀ u, CubeConstants.Fits (CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s)
    w (readings (H u).pub 0) (CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s) id
  /-- Actual received memory contains the constant installer fields. -/
  fields : ∀ u, CubeConstants.Fields (CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s)
    (readings (H u).pub 0) (CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s)
    (readings (H u).history.val.2.2)
  /-- The actual installer path starts at the route's returned registers and RAM,
  and ends at the owned scanner's input registers and RAM. -/
  install : ∀ u, ∃ es, Runs (H u).pub (H u).macros (CubeConstants.install id)
    (H u).history.val.2.1 (H u).history.val.2.2 es (F.initialRegs u) (F.input u)

open private loads_congr from OAI.Fused.B0299x2

/-- The native schedule's stored owner words agree with the least-load rule
on the advertised declaration itself, before any selector tuple is decoded. -/
theorem declared_owner_of_native_schedule {l : GroupWeights.Layout} {teams : TeamNative.Layout}
    {before after : ℕ → ℕ} (result : GroupWeights.ScheduleResult l teams before after)
    {a blocks b K h : ℕ} (advertised : LengthDeclaration a l.groups) {Data : Type*} [Fintype Data]
    (label : Fin l.cells → Label (a+1) l.groups) (recv : Data → Fin l.cells) (dataWidth : Data → ℕ)
    (image : GroupWeights.PhysicalImage l before blocks b K h advertised label recv dataWidth)
    (group : Fin l.groups → Fin (teams.r+1)) (stored : ∀ x, after (teams.owners+x.val) = (group x).val) :
    group = fun x => TeamNative.owner teams.r
      (declarationWeight blocks b K h advertised label recv dataWidth) x.val := by
  funext x
  apply Fin.ext
  rw [←stored x,result.owners x.val x.isLt]
  apply congrArg Fin.val
  apply congrArg firstMinimum
  apply loads_congr
  intro j hj
  have hk := hj.trans x.isLt
  exact (image.weight_eq ⟨j,hk⟩).trans (by simp [declarationWeight,hk])

variable (ar : CubeArena.Layout) (decl : LengthDeclaration ar.n ar.header.d)
variable {Cell Data : Type*} [Fintype Data]
variable (label : Cell → Label (ar.n+1) ar.header.d) (recv : Data → Cell) (dataWidth : Data → ℕ)

/-- Team ownership computed directly from the advertised row and incoming volumes. -/
def declaredTeam (R : ℕ) (x : Fin ar.header.d) : Fin (R+1) :=
  TeamNative.owner R (declarationWeight ar.header.blocks ar.b ar.K ar.h decl label recv dataWidth) x.val

private theorem declaredTeam_eq (shared : DeclaredShared ar.header.blocks ar.b ar.h ar.K ar.s decl) :
    declaredTeam ar decl label recv dataWidth R = greedyOwner R ar.b ar.s label recv dataWidth shared.1.val := by
  have actual := (passesLengths_iff ar.b ar.s shared.1.val decl).mp shared.1.property
  funext x
  simp only [declaredTeam,greedyOwner,actual]

variable (group : Fin ar.header.d → Fin (R+1))
variable (F : TeamRows.Returns (Fin (R+1)) ar w)
variable (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))

/-- A single assignment spells all original shared and private observations,
has their actual owner allocation and tape lengths, and satisfies the physical
trace, cost and endpoint conclusions for the original returning states. -/
structure ObservedOwned (raw : Symbols ar.header.d → List Bool)
    (q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners) : Prop where
  /-- The recovered selectors use the scheduler's original owner function. -/
  allocation : owners q.1 = group
  /-- Exact lengths of the original private tapes. -/
  lengths : ∀ u, (F.tape ar u).length = (teamPrivateKeys ar.b ar.s q.1 decl.1 group u).length
  /-- Exact raw common rows and chronological native choices. -/
  observed : Routed.Realizes owners Fin.valEmbedding (F.layout ar Fin.valEmbedding decl)
    (fun _ => ar.header.packetBase) (fun _ => ar.singleBank) q (F.observed ar decl raw)
  /-- The original returns provide the decoded endpoint banks and full traversal conclusions. -/
  recovered : TeamRows.Recovered ar owners Fin.valEmbedding F decl q

variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

private theorem recover_decoded (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    (shared : DeclaredShared ar.header.blocks ar.b ar.h ar.K ar.s decl)
    (emits : sharedWords decl shared = f.receivedRows g group)
    (scheduled : group = owners shared.1.val) :
    ∃! q, ObservedOwned ar decl group F owners (f.receivedRows g group) q := by
  choose _ install using handoff.install
  have inputs u := writer.replayInputs_after_install ar decl group symbols u template id count
      handoff.banks handoff.spacing (handoff.room u) (handoff.table u) (handoff.frame u) (handoff.source u)
      (handoff.fits u) (handoff.fields u) (install u)
  have room u : ar.ReplayRoom w (readings (F.pub u) 0) := handoff.pub u ▸ handoff.room u
  have words u := (inputs u).1
  have views u := (inputs u).2
  obtain ⟨sizes, q, ⟨hs,real,rec⟩, _⟩ :=
    F.recover ar owners Fin.valEmbedding decl (f.receivedRows g group) shared emits room f.word
      (fun u => by simpa only [handoff.pub, ←scheduled, Function.comp_def, Fin.valEmbedding, Function.Embedding.coeFn_mk] using words u)
      (fun u => by simpa only [handoff.pub, ←scheduled, Function.comp_def, Fin.valEmbedding, Function.Embedding.coeFn_mk] using views u)
  let z := F.observed ar decl (f.receivedRows g group)
  have accepts := Routed.accepts_of_decoded owners z shared emits sizes
  have unique := (Routed.accepts_iff_unique_dispatch owners Fin.valEmbedding (F.layout ar Fin.valEmbedding decl)
    (fun _ => ar.header.packetBase) (fun _ => ar.singleBank) (fun _ => rfl) (fun _ => rfl) z).mp accepts
  refine ⟨q,⟨hs ▸ scheduled.symm, ?_,real,rec⟩, fun q' h => unique.unique h.observed real⟩
  intro u
  rw [hs,scheduled]
  exact sizes u

/-- Decode the shared rows from the actual native header/minimum and team
returns, then reconstruct the unique greedy-owned private assignment on the
very same team histories. The scalar header hypotheses specify the locations
and word bounds of the actual instructions' operands. -/
theorem SharedWriters.recover_owned_family (writer : SharedWriters f g src)
    (scheduled : group = declaredTeam ar decl label recv dataWidth R)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F) (copies : 1 ≤ ar.K)
    (labels : ar.header.d^(ar.n+1) ≤ 2^w)
    (packets : Physical.Owned.packetTrials ar.n ar.header.d ar.header.blocks*(ar.h*ar.s) < 2^w)
    (dyn : HeaderDecode.Layout) {p : Arg → Word w} {mc : TeamOpcode.Macros w 8}
    {reg : Bank w} {m : Memory w} {es u mu fs out final}
    (decode : Runs p mc HeaderDecode.program reg m es u mu)
    (minimum : Runs p mc CubeLengths.minimum u mu fs out final)
    (fits : HeaderDecode.Fits dyn w) (atFrame : HeaderDecode.AtFrame dyn (readings p) (readings m))
    (primary : readings p 0+63 < 2^w) (header : dyn.header+12 < 2^w) (totalsRoom : dyn.totals+dyn.a ≤ 2^w)
    (separate : dyn.dense+dyn.entries ≤ dyn.totals ∨ dyn.totals+dyn.a ≤ dyn.dense)
    (sumRoom : dyn.d*dyn.d*dyn.cap < 2^w) (radix : dyn.d = ar.header.d) (axes : dyn.a = ar.n+1) :
    let l := CubeLengths.layout (readings p) (readings mu)
    CubeLengths.Fits w (readings p) (readings mu) → l.claimed = dyn.dense → l.totals = dyn.totals →
      l.coordinates = dyn.a → l.chosen = decl.1.val → CubeLengths.StoredRows (readings mu) l.claimed decl.2 →
      (∃! q, ObservedOwned ar decl group F (greedyOwner R ar.b ar.s label recv dataWidth) (f.receivedRows g group) q) ∧
        ∀ j : Fin (ar.n+1), readings mu (l.totals+j.val) = ∑ row, decl.2 row j := by
  intro l bounds claimed totals coords chosen stored
  obtain ⟨scans⟩ := writer.physical_scans ar decl group symbols template id count handoff.banks handoff.spacing
    copies handoff.room handoff.table handoff.frame handoff.source handoff.fits handoff.fields (fun u => by
      obtain ⟨events,install⟩ := handoff.install u
      exact ⟨events,F.initialRegs u,F.input u,F.events u,F.finalRegs u,F.output u,install,
        by simpa only [handoff.pub,handoff.macros] using F.path u⟩)
  obtain ⟨⟨shared,emits,_⟩,sums⟩ := writer.decode_raw_scheduled symbols scans labels packets (handoff.room anchor).capFit
    dyn decode minimum fits atFrame primary header totalsRoom separate sumRoom radix axes bounds claimed totals coords chosen stored
  exact ⟨recover_decoded ar decl group F _ writer symbols handoff shared emits
    (scheduled.trans (declaredTeam_eq ar decl label recv dataWidth shared)),sums⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterReturnedOwnedDirectory
section
/-! # The exact rank-indexed lookup column of the recovered physical assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator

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

/-- Actual installed scanner input of the one recovered assignment, on the real handoff state. -/
theorem SharedWriters.owned_setup (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q) (u : Fin (R+1)) :
    PhysicalSetup (l := F.layout ar Fin.valEmbedding decl u)
      (bankData q.2 ar.header.packetBase ar.singleBank) (Fin.valEmbedding ∘ owners q.1) ar.powerBase ar.vertexBase
      ar.publicBase (ar.header.header+13) (ar.header.header+13+ar.header.entries) decl.2 (F.pub u) (F.input u) := by
  obtain ⟨_,installed⟩ := handoff.install u
  obtain ⟨words,views⟩ := writer.replayInputs_after_install ar decl group symbols u template id count
    handoff.banks handoff.spacing (handoff.room u) (handoff.table u) (handoff.frame u) (handoff.source u)
    (handoff.fits u) (handoff.fields u) installed
  have room : ar.ReplayRoom w (readings (F.pub u) 0) := handoff.pub u ▸ handoff.room u
  exact ar.replaySetup owners Fin.valEmbedding q u (F.pub u) (F.input u) decl (f.receivedRows g group)
    receipt.observed.1 receipt.observed.2.1 room
    (by simpa only [handoff.pub,receipt.allocation,Function.comp_def,Fin.valEmbedding,Function.Embedding.coeFn_mk] using words)
    (by simpa only [handoff.pub,receipt.allocation,Function.comp_def,Fin.valEmbedding,Function.Embedding.coeFn_mk] using views)

/-- All real returned lookup triples, including their compact chronological ranks,
name the one recovered assignment. Its physically owned singleton and vertex words
and the entire higher constant deck reside in the same returned memory. -/
theorem SharedWriters.owned_readback (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q) (u : Fin (R+1)) :
    CubeTriple.Readback (l := F.layout ar Fin.valEmbedding decl u)
      (bankData q.2 ar.header.packetBase ar.singleBank) (Fin.valEmbedding ∘ owners q.1)
      ar.powerBase ar.vertexBase ar.publicBase (F.input u) (F.output u) := by
  have setup := writer.owned_setup symbols handoff receipt u
  obtain ⟨_,_,column⟩ := CubeTriple.native_return setup (F.path u)
  exact ⟨column.count,column.pointer,column.triples,(receipt.recovered.completion u).views,column.sourceWords,column.above⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterReturnedOwnedDeck
section
/-! # Genuine field-deck contents and allocated lookup pointers at the owned entry -/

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
variable {src : Fin (R+1) → ℕ → ℕ} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {T : TeamRows.Returns (Fin (R+1)) ar w}
variable {template : Frame} {count : ℕ} {F : Type*} [Fintype F]
variable (table : TableEntry ar.n ar.b ar.h ar.K ar.s → F)

/-- The actual natural-word installer in the route-to-owned handoff determines the fixed
lookup words, independently of the number of packet vertices on this team. -/
theorem OwnedHandoff.installed_words {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    (handoff : OwnedHandoff f g src ar decl group template id count T)
    (u : Fin (R+1)) (lookupFrame : Frame) :
    CubeDeck.WordsAt lookupFrame ar.stop id (readings (T.input u)) := by
  let layout := CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s
  let base := CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s
  let hist := H u
  obtain ⟨_,installed⟩ := handoff.install u
  have test := CubeConstants.install_run hist.pub hist.macros hist.history.val.2.1 hist.history.val.2.2
    layout base id (handoff.fits u) (handoff.fields u)
  have det := detOfUnsigned _ (CubeConstants.install_unsigned id).1
  have image := ((test.asTest det).sound installed).2
  have values := CubeConstants.image_values layout id (readings hist.history.val.2.2) (handoff.fits u) rfl rfl
  have deck : CubeDeck.WordsAt template ar.stop id (readings (T.input u)) := by
    change readings (T.input u) = CubeConstants.image layout base id (readings hist.history.val.2.2) at image
    rw [image]; exact ⟨values.1,values.2.1,values.2.2.1,values.2.2.2⟩
  exact CubeDeck.WordsAt.preserve template ar.stop id deck lookupFrame (fun _ _ _ => rfl)

/-- Read back the finite field framing from its actual native initializer. -/
theorem OwnedHandoff.installed_deck
    (handoff : OwnedHandoff f g src ar decl group template (CubeDeck.entry table) count T)
    (u : Fin (R+1)) (lookupFrame : Frame) :
    CubeDeck.At table lookupFrame ar.stop (readings (T.input u)) := handoff.installed_words u lookupFrame

omit [Fintype F] in
/-- Transfer a physical primary frame word through the shared writer, real transmission,
and native constant installation. The emitter publishes its count at slot thirteen. -/
theorem SharedWriters.owned_input_word (writer : SharedWriters f g src) {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    (handoff : OwnedHandoff f g src ar decl group template id count T) (u : Fin (R+1))
    (j : ℕ) (bounded : j < 112) (separate : j ≠ 13) :
    readings (T.input u) (readings (T.pub u) 0+j) = src u (readings (T.pub u) 0+j) := by
  rw [handoff.pub]
  let frame := readings (H u).pub 0
  have before : frame+j < ar.header.header := (Nat.add_lt_add_left bounded frame).trans_le (handoff.room u).primary
  obtain ⟨_,install⟩ := handoff.install u
  let l := ar.scanner frame u.val decl.1.val ar.rowSelectorBits
  have cell : frame+j ∈ TeamRowSources.source l ar.powerBase ar.n :=
    TeamRowSources.primary (l := l) bounded
  have installed := TeamHistory.install_scanner_source (H u) ar u.val decl.1.val ar.rowSelectorBits template id
    (handoff.room u).primary (handoff.room u).axes (handoff.fits u) (handoff.fields u) install _ cell
  have old := writer.returned_static ar frame count (handoff.table u) u (frame+j)
    (before.trans_le (Evaluator.secondary_le_records ar)) (by rw [handoff.frame]; exact Nat.add_left_cancel.mt separate)
  exact (congrArg Fin.val installed).trans old

/-- Five scalar lookups determined by the allocation of the task and operand arrays.
The pointer to the actual owned triples and the four installed deck pointers are
provided separately by the returned route and the native constant initializer. -/
structure LookupPointers (frame : Frame) (dst base : ℕ) (m : ℕ → ℕ) : Prop where
  descriptors : m (base+45) = frame.descriptors
  destination : m (base+71) = dst
  references : m (base+80) = frame.refs
  width : m (base+83) = frame.width
  vertices : m (base+84) = frame.vertices

/-- The actual constant installer and real sender metadata provide all boot conditions
for reading the recovered field cube in the owned scanner's memory. -/
theorem SharedWriters.owned_word_boot {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} (writer : SharedWriters f g src)
    (handoff : OwnedHandoff f g src ar decl group template id count T)
    (u : Fin (R+1)) (frame : Frame) (dst : ℕ)
    (triples : frame.triples = ar.vertexBase) (recipe : frame.recipes = ar.stop+2)
    (zero : frame.zeroAddr = ar.stop) (one : frame.oneAddr = ar.stop+1) :
    let pub := T.pub u
    let mem := T.input u
    LookupPointers frame dst (readings pub 0) (src u) →
      CubeDeck.WordsAt frame ar.stop id (readings mem) ∧
      Frame.resident {frame with count := readings mem (readings pub 0+46)} (readings pub) (readings mem) ∧
      readings mem (readings pub 0+47) = CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s ∧
      readings mem (readings pub 0+71) = dst := by
  intro pub mem ptr
  have got (j : ℕ) (bound : j < 112) (other : j ≠ 13) := writer.owned_input_word handoff u j bound other
  let hist := H u
  let fr := readings hist.pub 0
  obtain ⟨_,install⟩ := handoff.install u
  have prev (j : ℕ) (bound : j < 112) : readings mem (readings pub 0+j) = readings hist.history.val.2.2 (fr+j) := by
    have cell : fr+j ∈ TeamRowSources.source (ar.scanner fr u.val decl.1.val ar.rowSelectorBits) ar.powerBase ar.n :=
      TeamRowSources.primary (l := ar.scanner fr u.val decl.1.val ar.rowSelectorBits) bound
    have preserved := TeamHistory.install_scanner_source hist ar u.val decl.1.val ar.rowSelectorBits template id
      (handoff.room u).primary (handoff.room u).axes (handoff.fits u) (handoff.fields u) install _ cell
    dsimp only [pub]; rw [handoff.pub]; exact congrArg Fin.val preserved
  obtain ⟨z,o,rec,ids⟩ := handoff.fields u
  have vertex : src u (readings pub 0+78) = ar.vertexBase := by
    dsimp only [pub]; rw [handoff.pub]; exact (handoff.source u).triples
  exact ⟨handoff.installed_words u frame,⟨rfl,(got 78 (by decide) (by decide)).trans (vertex.trans triples.symm),
    (prev 79 (by decide)).trans (rec.trans recipe.symm),(got 80 (by decide) (by decide)).trans ptr.references,
    (got 45 (by decide) (by decide)).trans ptr.descriptors,(prev 81 (by decide)).trans (z.trans zero.symm),
    (prev 82 (by decide)).trans (o.trans one.symm),(got 83 (by decide) (by decide)).trans ptr.width,
    (got 84 (by decide) (by decide)).trans ptr.vertices⟩,(prev 47 (by decide)).trans ids,
    (got 71 (by decide) (by decide)).trans ptr.destination⟩

/-- Physical lookup pointers and deck for the field-framed specialization. -/
theorem SharedWriters.owned_lookup_boot (writer : SharedWriters f g src)
    (handoff : OwnedHandoff f g src ar decl group template (CubeDeck.entry table) count T)
    (u : Fin (R+1)) (frame : Frame) (dst : ℕ)
    (triples : frame.triples = ar.vertexBase) (recipe : frame.recipes = ar.stop+2)
    (zero : frame.zeroAddr = ar.stop) (one : frame.oneAddr = ar.stop+1) :
    let pub := T.pub u
    let mem := T.input u
    LookupPointers frame dst (readings pub 0) (src u) →
      CubeDeck.At table frame ar.stop (readings mem) ∧
      Frame.resident {frame with count := readings mem (readings pub 0+46)} (readings pub) (readings mem) ∧
      readings mem (readings pub 0+47) = CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s ∧
      readings mem (readings pub 0+71) = dst :=
  writer.owned_word_boot handoff u frame dst triples recipe zero one

end TeamContraction

end BorderVNP
end Computability
end OAI
end
