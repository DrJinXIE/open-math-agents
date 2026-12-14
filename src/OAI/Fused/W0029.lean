-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0015
import OAI.Fused.B0368x2
import OAI.Fused.B0251x0
import OAI.Fused.B0339
import OAI.Fused.W0013
import OAI.Fused.B0384ba
import OAI.Fused.B0324
import OAI.Fused.B0321x1
import OAI.Fused.W0014b
import OAI.Computability.BorderVNP.CubeScatterArenaAllocation
import OAI.Fused.W0018a
import OAI.Fused.B0382x1
import OAI.Fused.W0016
import OAI.Fused.B0325
import OAI.Fused.W0020
import OAI.Fused.B0255x0

-- SOURCE OAI.Computability.BorderVNP.RoutingISACubeArenaGuardFrame
section
/-! # Protected primary, secondary and powers words of the real padding invocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM Transmission Evaluator BorderVNP.Cube BorderVNP.Cube.Tally
open BorderVNP.Cube.Padding BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRowSources

/-- Every literal header word below the substitution and live scratch arrays survives
pin preparation, the actual geometric reconstruction, private-slot placement and
the native publication of the raw delivery directory. -/
theorem epoch_word {w o : ℕ} (pins : Pins.Layout) (guess : ℕ → Bool) (before : Memory w)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s t : Bank w} {fresh dest clock : ℕ}
    {out : Fin o → ℕ} {es geom slotted}
    (geometry : PackedHistoryCircuit.GeometryReturn pub mac s (Pins.preparedMemory pins guess before pins.count)
      fresh dest clock out es t geom)
    (l : PrivatePlacement.Layout) (image : l.Image (readings geom) l.entries (readings slotted))
    (base : ℕ) (rows : List Packing.Directory.Row) {x : ℕ}
    (inputs : x < pins.ibase ∧ x < pins.hbase) (hg : x < fresh)
    (privateSlot : x < l.raw ∧ x < l.scratch) (raw : x < base) (cnt : x ≠ (pub 0).val+9) :
    Packing.Directory.ISA.publish slotted (pub 0).val base rows x = before x := by
  rw [Packing.Directory.ISA.publish,Function.update_of_ne cnt,
    Packing.Directory.ISA.putWords_outside _ _ _ _ (Or.inl raw)]
  apply (Fin.ext (image.outside x (fun _ _ => by omega) (Or.inl privateSlot.2))).trans
  exact (geometry.preserved x hg).trans
    (Pins.preparedMemory_other pins guess before pins.count x (fun _ _ => by omega) (fun _ _ _ => by omega))

/-- The initial packet bank and all decoder writes end before the public group tables. -/
theorem Layout.packet_before_public (L : Layout) : L.header.packetBase ≤ L.publicBase := by
  dsimp only [Layout.publicBase,Layout.vertexBase,Layout.singleBank,Layout.packetEnd,CubeHeaderInstall.bankStop]
  omega

/-- A word in the installed power table is still its true power after both stages
of declaration preparation and the complete greedy and directory passes. -/
theorem Layout.power_after_group (L : Layout) (input : ℕ → ℕ) (bits broadcast : ℕ)
    {g : GroupWeights.Layout} {team : TeamNative.Layout} {c : CellBanks.Layout} {p : PairDirectory.Layout}
    {scheduled final : ℕ → ℕ}
    (weights : GroupWeights.ScheduleResult g team ((L.header.decoder broadcast).finalImage
      (L.header.image L.n bits (CubePowers.image L.header.d L.powerBase (L.n+1) input))) scheduled)
    (pairs : PairDirectory.Image p (c.written scheduled c.cells) p.count final)
    (fields : g.weights=L.groupWeights ∧ team.totals=L.teamTotals ∧ team.owners=L.ownerBase ∧
      c.dest=L.hostDirectory ∧ p.table=L.pairDirectory) (i : Fin (L.n+1)) :
    final (L.powerBase+i.val) = CubePowers.image L.header.d L.powerBase (L.n+1) input (L.powerBase+i.val) := by
  obtain ⟨_,_,_,_,_,_,power,group,_⟩ := L.group_order
  have high := L.packet_before_public.trans power
  unfold CubeHeaderInstall.Inputs.packetBase at high
  rw [scheduled_before L weights pairs fields (by have := i.isLt; omega),(L.header.decoder broadcast).finalOutside]
  · simp only [CubeHeaderInstall.Inputs.image,ite_eq_right (show ¬(L.header.header ≤ L.powerBase+i.val ∧
      L.powerBase+i.val < L.header.header+13) by omega)]
  · change L.powerBase+i.val ≠ L.header.header+5; omega
  · right; change L.header.header+13+L.header.entries+L.header.entries ≤ L.powerBase+i.val; omega
  · right; change L.header.header+13+2*L.header.entries+L.header.a ≤ L.powerBase+i.val; omega

/-- All consumed primary literals and selected secondary/power words survive the
row writers, complete routing, immutable table installation and the physical owned
traversal. The resulting `Published` can be passed directly to `Published.decode`. -/
theorem Layout.padding_published {w : ℕ} (L : Layout) (pub : Arg → Word w) (emit : DataWriter.Layout)
    {g : SharedRows.Layout} {m preRoute postRoute installed final : Memory w}
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) (readings preRoute))
    (primaryFrame : g.frame=(pub 0).val) (records : g.records=emit.output) (arena : emit.output=L.records)
    (routed : ∀ x < L.records, postRoute x=preRoute x)
    (f : DiagonalTallyPacketEmit.Frame) (id : TableEntry L.n L.b L.h L.K L.s → ℕ)
    (written : readings installed = CubeConstants.image (CubeConstants.inArena f L.stop L.n L.b L.h L.K L.s)
      (CubeConstants.idBase L.stop L.n L.b L.h L.K L.s) id (readings postRoute))
    (team : ℕ) (axis : Fin (L.n+1)) (selectors : ℕ)
    {A : Data L.n L.header.d L.header.blocks L.b L.h L.K L.s} {owner : Fin L.header.d → ℕ}
    (returned : FiniteEvaluator.CubeTriple.Readback (l := L.scanner (pub 0).val team axis.val selectors)
      A owner L.powerBase L.vertexBase L.publicBase installed final)
    (B : Bootstrap w)
    (header : B.stat L.header.d L.n L.header.blocks L.b L.h L.s = L.header)
    (pre : Published (arenaPointers L) B pub m team axis L.header.d L.header.blocks L.b L.h L.K L.s)
    (low : (pub 0).val+112 ≤ L.header.header) :
    Published (arenaPointers L) B pub final team axis L.header.d L.header.blocks L.b L.h L.K L.s := by
  let scanner := L.scanner (pub 0).val team axis.val selectors
  obtain ⟨_,_,_,_,_,_,pw,gw,gt,tot,od,ph,hr⟩ := L.group_order
  have headLo := L.packet_before_public
  unfold CubeHeaderInstall.Inputs.packetBase at headLo
  have keep (x : ℕ) (below : x < L.records) (ct : x ≠ (pub 0).val+13)
      (src : x ∈ source scanner L.powerBase L.n) (pubCt : x ≠ (pub 0).val+46) :
      final x = m x :=
    L.padding_word pub emit shared primaryFrame records arena routed f id written returned below ct (Or.inl ⟨src,pubCt⟩)
  have fixed (k : ℕ) (hk : k=0 ∨ k∈fixedFields) : final ((pub 0).val+k) = m ((pub 0).val+k) := by
    obtain ⟨src,ct46,ct13⟩ := primary_padding_read (scanner:=scanner) (power:=L.powerBase) (n:=L.n) hk
    have under : k < 112 := by rcases hk with rfl | h; decide; simp [fixedFields] at h; omega
    exact keep _ (by omega) ct13 src ct46
  have secondary (j : ℕ) (hj : j < 13) : final (L.header.header+j) = m (L.header.header+j) := by
    apply keep _ (by omega) (by omega) _ (by omega)
    exact Or.inr (Or.inl (Or.inl (Or.inr ⟨Nat.le_add_right ..,Nat.add_lt_add_left hj _⟩)))
  have power : final (L.powerBase+axis.val) = m (L.powerBase+axis.val) := by
    have ix := axis.isLt
    apply keep _ (by omega) (by omega) _ (by omega)
    exact Or.inr (Or.inl (Or.inr ⟨Nat.le_add_right ..,by change L.powerBase+axis.val < L.powerBase+L.n+1; omega⟩))
  constructor
  · have h : final ((pub 0).val) = m ((pub 0).val) := by simpa only [Nat.add_zero] using fixed 0 (Or.inl rfl)
    exact (congrArg Fin.val h).trans pre.core
  · intro j hj
    have h : final ((pub 0).val+31+j.val) = m ((pub 0).val+31+j.val) := by
      simpa only [Nat.add_assoc] using fixed (31+j.val) (Or.inr hj)
    exact h.trans (pre.extended j hj)
  · exact pre.literal
  · have h := secondary 5 (by decide)
    rw [← header] at h
    exact (congrArg Fin.val h).trans pre.axisWord
  · obtain ⟨dst,old,hs⟩ := pre.secondary
    refine ⟨dst,old,fun j hj => ?_⟩
    have read := hs j hj
    have keepH := secondary j (by simp at hj; omega)
    rw [← header] at keepH
    exact (congrArg Fin.val keepH).trans read
  · obtain ⟨input,h⟩ := pre.power
    exact ⟨input,(congrArg Fin.val power).trans h⟩

end RoutingISA.CubeArena

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator Routing

/-- Each genuine complete native return preserves the original public prefix.
All safety and capacity premises come from the common prepared table. -/
theorem SharedRoutePrepared.before_records {R r t d link inner n w : ℕ} {Edge : Type}
    {G : Wiring R r t d link inner n Edge} {pin : Fin d → Bool} {ext : Exterior R r link → Bool}
    {L : WireLayout (R+1) r link} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {owner : ℕ → Fin (R+1)} {origin stride : ℕ} {tab : TableLayout} {row : ℕ → TableRow}
    {pub : Fin (R+1) → Arg → Word w} {before : Fin (R+1) → Memory w} {dst ib hb sb : Fin (R+1) → ℕ}
    {guess : Fin (R+1) → ℕ → Bool}
    (h : SharedRoutePrepared G pin ext L D pp lp owner origin stride tab row pub before dst ib hb sb guess)
    (u : Fin (R+1)) {mac : TeamOpcode.Macros w 8} {s : Bank w}
    (z : Returns route (pub u) mac s (before u)) (a : ℕ) (ha : a < tab.records) :
    z.val.2.2 a = before u a :=
  CubeArena.route_before_records tab row (pub u) mac s (before u) h.allocated h.ordered h.rowFit
    (h.base u) (h.fields u) (h.records u) _ (h.frame u) (h.fit u) h.teams (h.capacity u) (h.written u).route z ha

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockArguments
section
/-! # Finite argument and probe charges at every actual preparing return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally

private theorem constantField_slots (f : Word 8) (xs : List ℕ) : (Constants.atField f xs).unitCostPath=true := by
  have literal (bs : List Bool) : (Constants.literal bs).unitCostPath=true := by
    induction bs with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [Constants.literal,Code.unitCostPath,ih]
  have words : (Constants.emitWords xs).unitCostPath=true := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp only [Constants.emitWords,Constants.emitWord,Code.unitCostPath,literal,ih,Bool.and_self]
  change (true && (true && (Constants.emitWords xs).unitCostPath))=true
  rw [words]; rfl

/-- Installing the fixed cube lookup table uses its static number of
instructions, even before making any assertion about the data words. -/
theorem constants_charge {w n b h K s : ℕ} (id : TableEntry n b h K s → ℕ)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r m es t mt}
    (run : Runs pub mac (CubeConstants.install id) r m es t mt) :
    traceCost es ≤ (CubeConstants.install id).slots :=
  run.cost_le_slots (by simp only [CubeConstants.install,Code.block,Code.unitCostPath,constantField_slots,Bool.and_self])

open CellPacket.Supplement.Batch CellDispatch CompactMachine CellSparse

/-- The probes budgeted for the *next* private call directory is already
controlled by the physical argument lengths in this return, even when
a later private call rejects. This is the bound required before the
private histories are enumerated. -/
theorem preparedDirectory_charge {w count table controls n : ℕ} {Site : Type}
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (owned : ℕ → Owned Site) (cells : ℕ → CellInput) (frame : (pub 0).val+92 < 2^w)
    (pointer : readings m ((pub 0).val+92)+11 < 2^w)
    (width : readings m ((pub 0).val+30)=w) (len : readings m ((pub 0).val+90)=count)
    (base : readings m ((pub 0).val+89)=table) (ctrl : readings m (readings m ((pub 0).val+92)+11)=controls)
    (taskFit : table+7*count ≤ 2^w) (controlFit : controls+4*count ≤ 2^w)
    (init : ∀ i < count, Initial (owned i) table controls i m)
    (alloc : Allocation (pub 0).val table controls count w owned) :
    let rows := fun i => (owned i).typed
    let patched := written m (fun i => (owned i).cell) count
    let f := Frame.ofMemory pub patched
    TypedBatch.PlacedRows pub patched rows count n cells → TypedBatch.ControlLayout pub patched rows count →
    ∀ {es t mt}, Runs pub mac prepareArguments s m es t mt →
      traceCost es+privateDirectoryTicks pub mt ≤ nativeCharge owned f mt count := by
  intro rows patched f placed control es t mt run
  obtain ⟨fs,u,first,cost,_,_⟩ := prepareArguments_run (pub:=pub) (mac:=mac) s m owned frame pointer width len base ctrl
    taskFit controlFit init alloc
  obtain ⟨events,_,image⟩ := run.unique_of_deterministic (by decide) first
  subst mt
  rw [events]
  have burst := placed.total_burst_le alloc.typed (fun i hi => (init i hi).typedRoom.2) control
  have survives := control.survives.1
  unfold privateDirectoryTicks
  change traceCost fs + (17+7*(Frame.ofMemory pub (TypedBatch.written patched rows count)).count+
    4*((Frame.ofMemory pub (TypedBatch.written patched rows count)).ownedRows _ 0
      (Frame.ofMemory pub (TypedBatch.written patched rows count)).count).length+
    (_ : List ℕ).sum) ≤ _
  rw [survives]
  exact Nat.add_le_add cost (Nat.add_le_add_left burst _)

/-- The preparing windows contain all public bundle and task directory
instructions, local cube work, reports and subsequent private probes. -/
theorem argument_window {w p d X R params expWidth global localCount units prep reports
    fixed owned pad host bundle controls taskDir bundles cables F U : ℕ}
    (cube : owned+pad+host ≤ 82*cables+F*U)
    (bundleCap : bundle ≤ Packing.BundleDirectory.setup.slots+16*global+30*bundles+1)
    (controlsCap : controls ≤ CellControlRows.setup.slots+global*(CellControlRows.body.slots+1)+1+CellControlRows.finish.slots)
    (tasksCap : taskDir ≤ TypedTaskBuilder.setup.slots+global*(TypedTaskBuilder.body.slots+1)+2)
    (globalFit : global ≤ 2^p) (localFit : localCount ≤ global)
    (unitFit : units ≤ 2*(w+1)*(2^p+2^d)+18*(w+1)*X+3*X+2*(1000000*X/256)+R*(params*expWidth))
    (preparing : prep ≤ 64+11*global+100*localCount+308*units)
    (report : reports ≤ 54+79*localCount+105*2^p+516*X+131*(R*(params*expWidth))) :
    fixed+owned+pad+host+bundle+controls+reports+taskDir+prep ≤
      fixed+argumentDirectory global bundles+(82*cables+F*U)+cellWork w (2^p+2^d) (R*(params*expWidth)) X := by
  have cell := signed_cell_charge globalFit localFit unitFit preparing report
  unfold argumentDirectory cellWork
  omega

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockSparseCalls
section
/-! # Native argument and directory charges after sparse exterior encoding

The supplemental descriptor writer executes first. The exterior encoder reads
its output and replaces the external pointer and length of each owned task.
The last initializer reads these replacements and publishes the actual bursts
in the private directory. The charge applies at the end of initialization,
including paths whose subsequent private calls reject.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch CompactMachine CellSparse Finset

/-- The typed entry's instruction count plus the private directory traversals
and reads of the published packed arguments. -/
def typedDirectoryTicks {w : ℕ} (tasks : ℕ → TypedBatch.Task) (f : Frame) (mt : Memory w) (count : ℕ) :=
  TypedBatch.loadDirectory.slots+TypedBatch.setup.slots+
    (∑ i ∈ range count, TypedBatch.rowCharge (fun j => (tasks j).cell.cost w) i)+1+
    (17+7*f.count+4*(f.ownedRows mt 0 f.count).length+∑ i ∈ range count, ((tasks i).cell.burst w).length)

/-- At any return from the physical typed entry the cost of its event stream
and the probe lengths in its resulting directory are bounded together. -/
theorem typedDirectory_charge {w table count n : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es t mt} {tasks : ℕ → TypedBatch.Task} {cells : ℕ → CellInput}
    (input : TypedDirectoryInput pub m table count n tasks cells) (run : Runs pub mac TypedBatch.entry s m es t mt) :
    traceCost es+privateDirectoryTicks pub mt ≤ typedDirectoryTicks tasks (Frame.ofMemory pub m) mt count := by
  obtain ⟨fs,u,first,cost,_⟩ := TypedBatch.entry_run pub mac s m tasks input.frame input.width input.base input.length
    input.space input.allocated input.stored input.room
  obtain ⟨events,_,image⟩ := run.unique_of_deterministic (by decide) first
  subst mt
  rw [events]
  have burst := input.placed.total_burst_le input.allocated (fun i hi => (input.room i hi).2) input.control
  unfold privateDirectoryTicks typedDirectoryTicks
  simp only [input.control.survives.1]
  exact Nat.add_le_add cost (Nat.add_le_add_left burst _)

open CellPacket.Supplement.Batch

/-- The instruction allowance of the consecutive supplemental and sparse passes,
plus the typed and private argument-directory charge on their real output. -/
def sparseCallTicks {w : ℕ} (l : SparseExterior.Layout) (owned : ℕ → SparseExterior.Owned)
    (tasks : ℕ → TypedBatch.Task) (f : Frame) (mt : Memory w) (count : ℕ) :=
  (17+62*count)+(SparseExterior.setup.slots+(∑ i ∈ range l.count, (owned i).charge w)+1)+
    typedDirectoryTicks tasks f mt count

/-- The actual compressed initializer charge is the supplemental native
charge for those rewritten placements together with the exterior pass. -/
theorem sparseCallTicks_eq_nativeCharge {w : ℕ} {Site : Type} (l : SparseExterior.Layout)
    (os : ℕ → SparseExterior.Owned) (source : ℕ → Owned Site) (f : Frame) (mt : Memory w) (count : ℕ) :
    sparseCallTicks l os (fun i => (os i).typed l (source i).typed) f mt count =
      nativeCharge (fun i => (os i).supplemental l (source i)) f mt count+
      (SparseExterior.setup.slots+(∑ i ∈ range l.count, (os i).charge w)+1) := by
  dsimp only [sparseCallTicks,typedDirectoryTicks,nativeCharge,SparseExterior.Owned.supplemental_typed]
  omega

/-- Replay the three native programs in their actual order. The sparse pass
reads the descriptor-writer output and the typed initializer uses the rewritten
task table in the exterior writer's precise memory image. -/
theorem sparse_preparedDirectory_charge {w table controls count n : ℕ} {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {s m es t mt} (merge : ℕ → CellPacket.Supplement.Batch.Cell)
    (frame : (pub 0).val+92 < 2^w) (pointer : readings m ((pub 0).val+92)+11 < 2^w)
    (len : readings m ((pub 0).val+90)=count) (base : readings m ((pub 0).val+89)=table)
    (ctrl : readings m (readings m ((pub 0).val+92)+11)=controls) (space : table+7*count ≤ 2^w)
    (controlSpace : controls+4*count ≤ 2^w)
    (source : ∀ i < count, Stored (merge i) table controls i m ∧ Room (merge i) w)
    (apart : ∀ i < count, ∀ j < i, ∀ a ∈ (merge i).sources table controls i, (merge j).Outside a)
    (l : SparseExterior.Layout) (owned : ℕ → SparseExterior.Owned) (tasks : ℕ → TypedBatch.Task)
    (cells : ℕ → CellInput) (fp : (pub 0).val=l.frame) (header : l.control+36 < 2^w) :
    let patched := written m merge count
    l.Loaded (readings patched) → (∀ i < l.count, (owned i).Initial l i patched) →
    (∀ i < l.count, ∀ j < i, ∀ a, (owned i).Source l i a → (owned j).Outside l j a) →
    ∀ (compressed : Memory w), readings compressed=SparseExterior.written l owned (readings patched) l.count →
      TypedDirectoryInput pub compressed table count n tasks cells →
      Runs pub mac (.block [entry,SparseExterior.prepare,TypedBatch.entry]) s m es t mt →
      traceCost es+privateDirectoryTicks pub mt ≤ sparseCallTicks l owned tasks (Frame.ofMemory pub compressed) mt count := by
  intro patched loaded initial safe compressed image typed run
  obtain ⟨xs,u,first,cx,_,_⟩ := entry_run (pub:=pub) (mac:=mac) s m merge frame pointer len base ctrl
    space controlSpace source apart
  obtain ⟨ys,v,mv,second,cy,updated,_⟩ := SparseExterior.prepare_run (pub:=pub) (mac:=mac) u patched l owned fp loaded
    (fp ▸ frame) header initial safe
  have actual : mv=compressed := funext fun a => Fin.ext (congrFun (updated.trans image.symm) a)
  subst mv
  obtain ⟨zs,z,last,_,_⟩ := TypedBatch.entry_run pub mac v compressed tasks typed.frame typed.width typed.base typed.length
    typed.space typed.allocated typed.stored typed.room
  have ct := typedDirectory_charge typed last
  have all := first.seq (second.seq last)
  obtain ⟨events,_,out⟩ := run.unique_of_deterministic (by decide) all
  rw [events,out]
  simp only [Transmission.cost_append,sparseCallTicks]
  omega

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorProgramCharge
section
/-! # The signed cell clock on the native sparse call and report programs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open BorderVNP.Cube Cube.Physical Cube.TeamRowClock Crossing Packing.CellAddresses Packing.Directory
open CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source CellPacketGeometry
open DiagonalTallyCellReports Diagonal.ExternalSew.Fragments VPVNP.BurstRAM

/-- Identify the native compact task ordinals with the global cells selected by
the actual group-schedule owner words. -/
noncomputable def programOrder {C : ℕ} (l : CellControlRows.Layout) (mem : ℕ → ℕ)
    (owner : Fin C → ℕ) (team : ℕ) (cellCount : l.cells=C) (teamId : l.team=team)
    (owners : ∀ c : Fin C, l.owner mem c.val=owner c) :
    Fin (l.before mem l.cells) ≃ {c : Fin C // owner c=team} :=
  (TypedTaskBuilder.ownedOrder l.toLayout mem).symm.trans ((finCongr cellCount).subtypeEquiv
    (fun c => by change l.owner mem c.val=l.team ↔ owner (Fin.cast cellCount c)=team
                 rw [←owners,teamId]; rfl))

/-- The numeric ordinal used by the exterior encoder and the report scan is the
global cell returned by the seven-word row producer. -/
theorem programOrder_val {C : ℕ} (l : CellControlRows.Layout) (mem : ℕ → ℕ)
    (owner : Fin C → ℕ) (team : ℕ) (cellCount : l.cells=C) (teamId : l.team=team)
    (owners : ∀ c : Fin C, l.owner mem c.val=owner c) (i : Fin (l.before mem l.cells)) :
    ((programOrder l mem owner team cellCount teamId owners i).val).val =
      TypedTaskBuilder.globalCell l.toLayout mem i.val := by
  rw [TypedTaskBuilder.globalCell,dite_eq_left i.isLt]
  rfl

/-- Bound the three native argument passes, the probes of their published bursts,
and report preparation in the true compact cell order. All encoded and expanded
loads are charged to the crossing ends, installed deliveries and original power slots. -/
theorem programCharge_le {Site E I A P : Type} [Fintype A] [Fintype P]
    {s dim blocks b K h z ne np nc : ℕ} {bits : P → ℕ}
    {g : GroupWeights.Layout} {teams : TeamNative.Layout} {orig assigned : ℕ → ℕ}
    {D : LengthDeclaration dim g.groups} {label : Fin g.cells → Label (dim+1) g.groups}
    {recv : A → Fin g.cells} {incoming : A → ℕ}
    (schedule : GroupWeights.ScheduleResult g teams orig assigned)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming)
    (team : Fin (teams.r+1)) (X w description : ℕ) (hw : 0 < w) (positive : 1 ≤ description)
    (pass : TeamNative.unscale (assigned (teams.totals+team.val)) ≤ (X:ℚ)/256)
    (N : Network z P bits) (host : N.Site → Fin g.cells) (edgeID : N.Edge ↪ Fin ne)
    (portID : P ↪ Fin np) (ord : N.CrossingEdge host ≃ Fin nc)
    (cables : HostScatter.Layout) (bank supplied : ℕ → ℕ) (rows : List Row) (data : ℕ → ℕ → Bool)
    (rect : CableRows N host edgeID portID cables bank)
    (installed : RowLocations rows (Fin.val : Fin g.cells → ℕ) recv incoming)
    (cap : ∀ pair, load (cablePair ord (crossSrc N host) (crossDst N host) label)
      (crossWidth N host ∘ ord.symm) pair ≤ blocks*(h*b))
    (l : CellControlRows.Layout) (mem : ℕ → ℕ) (sl : Layout) (cells : ℕ → Owned)
    (places : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record)
    (cellCount : l.cells=g.cells) (teamId : l.team=team.val) (rowCount : sl.count=l.before mem l.cells)
    (source : ∀ c : Fin g.cells, assigned (teams.owners+(label c D.1).val)=team.val → (cells c.val).field.spans=spans (stream cables bank supplied rows) data c.val)
    (ordered : ∀ c : Fin g.cells, assigned (teams.owners+(label c D.1).val)=team.val → Ordered (cells c.val).field.width 0 (cells c.val).field.spans)
    (width : ∀ c : Fin g.cells, assigned (teams.owners+(label c D.1).val)=team.val → (cells c.val).field.width<2^w)
    (T : LiveWords.Template E I Site s (g.cells+1)) (site : Fin s → Fin (g.cells+1)) (arg : E → ℕ)
    (fields : Fin s → I → ℕ)
    (shape : TypedBatch.SourceFootprint (fun c => places c.val) (T.directory site arg fields))
    (p d : ℕ) (pf : (g.cells+1)+T.atoms.length+(g.cells+1) ≤ 2^p)
    (df : (g.cells+1)+(Schema.coords T.chunkLabels.length).length+(g.cells+1) ≤ 2^d)
    (rl : ReportLayout) (r : Fin g.cells → ReportCell rl) (cursor : Fin g.cells → LocalReportCursor)
    (bundleBase : Fin g.cells → ℕ) (memory : Fin g.cells → ℕ → ℕ)
    (rc : ∀ c : Fin g.cells, (places c.val).reports.length=rl.gadgets)
    (digits : ∀ c : Fin g.cells, ∀ v ∈ (places c.val).reports, v.length=rl.countWidth)
    (tail : ∀ c : Fin g.cells, assigned (teams.owners+(label c D.1).val)=team.val → (cells c.val).field.tail.length=(r c).tailWidth)
    (hidden : BitDelivery (fun j : (c : Fin g.cells) × Fin ((places c.val).boxes.filterMap Sum.getRight?).length => j.1)
      (fun _ => description) recv incoming)
    (bundles : BitDelivery (fun j : (c : Fin g.cells) × Fin (r c).bundles.length => j.1)
      (fun _ => description) recv incoming)
    (pub : Arg → Word w) (m mt : Memory w) (frameCount : (CellDispatch.Frame.ofMemory pub m).count=g.cells)
    (stored : ∀ i < l.before mem l.cells, (supplementalRow l mem sl cells places geom extra i).typed.cell.Stored m)
    (body : ∀ c < l.cells, l.owner mem c=l.team → ∀ j,
      (places c).headerWidth+(boxBody ((places c).factors j)).length ≤ description)
    (R H B : ℕ) (q : ReportCursor) (base : ℕ) (reportMem : ℕ → ℕ) :
    let owner := fun c : Fin g.cells => assigned (teams.owners+(label c D.1).val)
    ∀ owners : ∀ c : Fin g.cells, l.owner mem c.val=owner c,
    let order := programOrder l mem owner team.val cellCount teamId owners
    let reportRows := List.ofFn (fun i => r (order i).val)
    let os := fun i => cells (TypedTaskBuilder.globalCell l.toLayout mem i)
    let tasks := fun i => (supplementalRow l mem sl cells places geom extra i).typed
    (∀ c, owner c=team.val → extra c.val=bindingRows (r c).bundles (cursor c)) →
    (∀ c, owner c=team.val → bundleInputs w rl description (r c).bundles (cursor c) (bundleBase c) (memory c)) →
    (((c : {c : Fin g.cells // owner c=team.val}) × UsePositions (r c.val).bundles) ↪
      Diagonal.CellEntries.PowerSlot (Fin R) (Fin H) B) →
    cellInputs w description reportRows q base reportMem →
    Evaluator.ScheduleClock.sparseCallTicks sl os tasks (CellDispatch.Frame.ofMemory pub m) mt (l.before mem l.cells)+
      (prepareSetup.slots+cellTicks reportRows q+(writeFrame 32 60 61 35).slots) ≤
      5000*((w+1)*(2^p+2^d))+700000000*((w+1)*X)+500*(R*(H*B)) := by
  intro owner owners order reportRows os tasks bindings bundleInput original reportInput
  let field (c : Fin g.cells) := (cells c.val).field
  let volume := 2*(1000000*X/256)+X
  let limit := assignedSum owner team.val (fun c => (field c).prefix.length)
  have spansEq (c : Fin g.cells) (hc : owner c=team.val) : (field c).spans = _ := source c hc
  have active : assignedSum owner team.val (fun c => activeWidth (field c).spans) ≤ volume := by
    apply le_trans _ (active_load N host edgeID portID ord cables bank supplied rows data rect installed schedule image team X pass cap)
    rw [TypedBatch.assigned_eq_sum,TypedBatch.assigned_eq_sum]
    exact Finset.sum_le_sum fun c hc => (congrArg activeWidth (spansEq c (Finset.mem_filter.mp hc).2)).le
  have pos (c : Fin g.cells) (hc : owner c=team.val) (s : Span) (hs : s ∈ (field c).spans) : 0 < s.bits.length :=
    stream_positive cables bank supplied rows data c.val s (spansEq c hc ▸ hs)
  have prefixBound := team_prefix owner team.val w volume field ordered width pos active
  obtain ⟨publicWords,_⟩ := TypedBatch.real_geometry_counts_of_footprint T site arg fields places shape pf df owner team.val
  have tails : assignedSum owner team.val (fun c => (field c).tail.length) ≤ 2^p+R*(H*B) := by
    change assignedSum owner team.val (fun c => (cells c.val).field.tail.length) ≤ _
    apply le_trans _ (team_tails owner team.val order rl r (fun c => places c.val) rc digits publicWords original)
    rw [TypedBatch.assigned_eq_sum,TypedBatch.assigned_eq_sum]
    exact Finset.sum_le_sum fun c hc => (tail c (Finset.mem_filter.mp hc).2).le
  have rowFields (i : Fin (l.before mem l.cells)) : (os i.val).field=field (order i).val := by
    dsimp only [os,field]
    rw [programOrder_val l mem owner team.val cellCount teamId owners i]
  have compression := team_prepare owner team.val w volume (2^p+R*(H*B)) order field os rowFields pos active tails
  have native := prepared_nativeCharge_le schedule image team X w description hw positive pass l mem sl cells places geom
    extra cellCount teamId T site arg fields shape p d pf df rl r cursor bundleBase memory rc digits tail hidden bundles
    (CellDispatch.Frame.ofMemory pub m) m mt stored body limit R H B owners le_rfl bindings bundleInput original
  rw [frameCount] at native
  have incomingLoad := (assigned_input_bounds schedule image team X pass).1
  have reports := occurrence_charge owner team.val w description X positive order rl r recv incoming incomingLoad bundles
    (fun c => places c.val) publicWords rc digits R H B original q base reportMem reportInput
  have charged := Evaluator.sparse_cell_charge (by omega : g.cells≤2^p)
    ((l.before_le mem l.cells).trans_eq cellCount) prefixBound le_rfl native compression reports
  have actual : tasks = fun i => (os i).typed sl (Supplement.Batch.produced l mem places geom extra i).typed := rfl
  rw [actual,Evaluator.ScheduleClock.sparseCallTicks_eq_nativeCharge sl os (Supplement.Batch.produced l mem places geom extra),
    rowCount]
  exact charged

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowGroupFields
section
/-! # Reading all three group-scheduling frames after the actual declaration bootstrap -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally CubeHeaderInstall
open private label_arena_order from OAI.Fused.W0014b

/-- The three real frame loads see the installed cube dimensions, selected coordinate and power,
physical address literals, initial team count and exterior-budget word. The cell count is the
value published by the geometry prefix, preserved through its label and declaration passes. -/
theorem groupFields_of_decoded {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame)
    (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh profile gates outputs width off ell : ℕ)
    (bits : List Bool) (selected m : Memory w) (regs : Bank w)
    (decl : Broadcast a.n a.header.d a.header.cap) (r X : ℕ)
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits selected)
    (decoded : DecodedRows a (readings pub) f.dst decl (readings selected) (.ofWords regs m))
    (axis : readCode (a.n+1) decl.1 < a.n+1) (base : (pub 0).val+112 ≤ a.header.header)
    (extent : f.dst+bits.length ≤ a.header.header) (count : readings selected ((pub 0).val+11) = a.cells)
    (teams : f.teams = r+1) (budget : (old 0).val = X) (high : a.stop < 2^w) :
    let frame := (pub 0).val
    let l := weightLayout a frame (readCode (a.n+1) decl.1)
    let t := teamLayout a r
    l.Fields (readings m) ∧ t.Frame frame (readings m) ∧
      (⟨r+1,X,a.teamTotals⟩ : TeamBudget.Layout).Fields frame (readings m) := by
  intro frame l t
  obtain ⟨image,loaded,_,claimed,chosen,_,_⟩ := decoded
  change readings m = powerHeaderImage a f.dst (readings selected) at image
  have atBoot := pins.powerHeader a image base extent
  have order := label_arena_order a
  have source := a.source_order
  have apart := a.separated
  have group : a.groupWeights ≤ a.teamTotals ∧ a.teamTotals ≤ a.ownerBase := ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩
  have numeric (k v : ℕ) (hk : a.operand k = some v) (hv : v ≤ a.stop) : readings m (frame+k) = v :=
    atBoot.arenaOperand a old fresh profile gates outputs width off ell hk (hv.trans_lt high)
  have pubBase := numeric 48 a.publicBase rfl (by omega)
  have demand := numeric 51 a.demands rfl (by omega)
  have alphabet := numeric 56 a.alphabet rfl (by omega)
  have weights := numeric 75 a.groupWeights rfl (by omega)
  have totals := numeric 76 a.teamTotals rfl (by omega)
  have owners := numeric 77 a.ownerBase rfl (by omega)
  have size : readings m (frame+11) = a.cells := by
    rw [image]
    unfold powerHeaderImage
    rw [headerImage_outside _ _ _ _ _ _ (.inl (show frame+11 < a.header.header by dsimp only [frame]; omega))]
    simp only [CubePowers.image,show ¬ a.powerBase ≤ frame+11 by dsimp only [frame]; omega,false_and,ite_false]
    exact count
  have num := numeric 74 a.header.d rfl (by have := source.2.2; omega)
  have rows : readings m (a.header.header+6) = a.header.volume a.n (selectorWidth a.n a.K a.h) := by
    rw [image,powerHeaderImage,headerImage_field _ _ _ _ _ _ (by decide) (by decide)]
    rfl
  have nr : readings m (frame+1) = r+1 := atBoot.teams.trans teams
  exact ⟨⟨loaded.d,loaded.axes,loaded.header,weights,size,pubBase,demand,loaded.power,alphabet,
    loaded.bc,chosen,claimed,rows,loaded.blocks,loaded.powers _ (Nat.le_of_lt_succ axis)⟩,
    ⟨nr,num,weights,totals,owners⟩,⟨nr,(atBoot.budgetWord a old fresh profile gates outputs width off ell).trans budget,totals⟩⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowGroupCheckedFrame
section
/-! # Constructing the actual frame for the seventh public scheduling instruction -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally CubeHeaderInstall
open TeamContraction.JointHeader Finset

/-- The computed histogram, greedy team assignment and capacity guard all start
from the physical header and the fixed arena. The word bounds concern the real
aggregate histogram and exterior volume. -/
theorem checkedFrame_of_decoded {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame)
    (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh profile gates outputs width off ell : ℕ)
    (bits : List Bool) (selected m : Memory w) (regs : Bank w)
    (decl : Broadcast a.n a.header.d a.header.cap) (r X : ℕ)
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits selected)
    (decoded : DecodedRows a (readings pub) f.dst decl (readings selected) (.ofWords regs m))
    (axis : readCode (a.n+1) decl.1 < a.n+1) (axes : a.header.a = a.n+1)
    (primary : (pub 0).val+112 ≤ a.header.header) (extent : f.dst+bits.length ≤ a.header.header)
    (count : readings selected ((pub 0).val+11) = a.cells)
    (teams : f.teams = r+1) (reserved : a.teams = r+1) (budget : (old 0).val = X)
    (alpha : 0 < a.header.d) (high : a.stop < 2^w) (million : 1000000 < 2^w)
    (scaled : 1000000*X*(r+1) < 2^w) :
    let frame := (pub 0).val
    let l := weightLayout a frame (readCode (a.n+1) decl.1)
    (∑ i ∈ range a.header.d, l.weight (readings m) i) < 2^w →
      GroupWeights.CheckedFrame l (teamLayout a r) (readings m) w X := by
  intro frame l mass
  obtain ⟨hist,assign,guard⟩ := groupFields_of_decoded pub f a old fresh profile gates outputs width off ell
    bits selected m regs decl r X pins decoded axis primary extent count teams budget high
  have fit := weightFits_of_arena a w frame _ (readings m) axes alpha axis high mass
  have room := weightSetup_of_arena a w frame _ (readings m) primary axis high million fit
  have cap := budgetFits_of_arena a w frame r X reserved primary high million scaled
  have frameBound : frame+77 < 2^w := by
    have header := header_le_publicBase a
    have before := a.separated
    dsimp only [frame] at *
    omega
  refine ⟨hist,room,fit,teamAllocated_of_arena a w r reserved high,frameBound,assign,rfl,rfl,?_,guard,cap,?_⟩
  · intro k hk i _
    simp at hk
    exact (groupFrame_ne a frame primary k (by omega)).1 i
  · intro k hk
    simp at hk
    obtain ⟨one,two,three⟩ := groupFrame_ne a frame primary k (by omega)
    exact ⟨fun i _ => one i,fun j => two j.val,fun i _ => three i⟩

/-- From the actual return of the label and interval passes, execute the fitted powers
and declaration programs and recover the checked scheduling frame on their exact image.
The declaration needs only its intrinsic binary range checks here. -/
theorem checkedFrame_of_pins {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame)
    (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh gates outputs width off ell : ℕ)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (selected : Memory w)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (decl : Broadcast a.n a.header.d a.header.cap)
    (r X : ℕ) :
    let frame := (pub 0).val
    let l := weightLayout a frame (readCode (a.n+1) decl.1)
    let input := powerHeaderImage a f.dst (readings selected)
    let raw := padded (TeamContraction.JointHeader.spelling (G++DeclarationBits.spelling decl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    BootPins pub f (jointFields (a.extension old) fresh G.length gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) raw selected → a.header = physical →
    frame+112 ≤ a.header.header → f.dst+raw.length ≤ a.header.header → readings selected (frame+11) = a.cells →
    f.teams = r+1 → a.teams = r+1 → (old 0).val = X → 0 < a.header.d → 0 < a.header.blocks →
    0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w → 1000000 < 2^w → 1000000*X*(r+1) < 2^w →
    declarationInRange decl → (∑ i ∈ range a.header.d, l.weight input i) < 2^w →
    GroupWeights.CheckedFrame l (teamLayout a r) input w X := by
  intro frame l input raw physical pins eq primary extent count teams reserved budget alpha blocks stride high million scaled valid mass
  have check := publicBoot_pinned a old fresh gates outputs width off ell mac reg G claims pad decl
    pins eq primary extent alpha blocks stride high
  obtain ⟨_,out,m,_,_,decoded⟩ := check.complete valid
  have image : readings m = input := decoded.1
  rw [← image] at mass ⊢
  exact checkedFrame_of_decoded pub f a old fresh G.length gates outputs width off ell raw selected m out decl
    r X pins decoded valid.1 (congrArg Inputs.a eq) primary extent count teams reserved budget alpha high million scaled mass

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockArgumentVisits
section
/-! # Chronological clock of the arguments stage after report emission

The sparse public directory, owned task producer, and three consecutive
argument writers run on successive physical memories. Their combined
charge also includes the word lengths published for the following private
calls, whether or not those calls eventually succeed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch CellSparse CompactMachine
open private bounded_cost from OAI.Fused.W0013

variable {w : ℕ}

/-- The two consecutive public array layouts read by the fragment emitter
and stable bucket after the reports have been placed. -/
structure FragmentDirectoryInput (pub : Arg → Word w) (m : Memory w) where
  /-- The three input scans and their common output bank. -/
  layout : FragmentRows.Layout
  /-- The stable per-cell bucketing arrays. -/
  bucket : FragmentBucket.Layout
  /-- Address of the indirect scalar control table. -/
  control : ℕ
  /-- Actual frame words consumed by the emitter. -/
  loaded : layout=FragmentRows.Layout.fromFrame (readings pub 0) (readings m)
  /-- All source intervals and quadruple destinations fit. -/
  fit : layout.Fits w (readings m)
  /-- The stable sort reads the emitter's output base. -/
  base : bucket.quads=layout.quads
  /-- Its row count is precisely the number of emitted quadruples. -/
  rows : bucket.rows=(layout.stream (readings m)).length
  /-- Both programs use the same number of cell bins. -/
  cells : bucket.cells=layout.cells
  /-- The occupied sort inputs and output bins are disjoint. -/
  room : bucket.Fits w
  /-- The stable sort's inputs are loaded from the post-emission memory. -/
  header : bucket.Header (readings pub 0) control (layout.image (readings m))
  /-- The frame operand for the indirect control address fits. -/
  frame : readings pub 0+92 < 2^w
  /-- Every scalar input to the bucket pass fits. -/
  controlRoom : control+33 < 2^w

/-- Source rows and physical reservations for the supplemental, exterior
and typed passes. The compressed word memory is their intermediate native
image, before the last initializer. -/
structure SparseCallInput (pub : Arg → Word w) (m : Memory w) where
  /-- Seven-word task table. -/
  table : ℕ
  /-- Four-word supplemental controls. -/
  controls : ℕ
  /-- Number of tasks owned by this processor. -/
  count : ℕ
  /-- Input length determining the private burst cap. -/
  n : ℕ
  /-- The supplemental section of each compact row. -/
  merge : ℕ → CellPacket.Supplement.Batch.Cell
  /-- Addressable root frame and indirect supplemental pointer. -/
  frame : (pub 0).val+92 < 2^w
  /-- Indirect control row pointer fits. -/
  pointer : readings m ((pub 0).val+92)+11 < 2^w
  /-- The compact task count comes from the published owner scan. -/
  length : readings m ((pub 0).val+90)=count
  /-- The root frame addresses the original task table. -/
  base : readings m ((pub 0).val+89)=table
  /-- The indirect control table addresses the supplemental rows. -/
  indirect : readings m (readings m ((pub 0).val+92)+11)=controls
  /-- Seven words per owned task. -/
  taskRoom : table+7*count ≤ 2^w
  /-- Four control words per owned task. -/
  controlRoom : controls+4*count ≤ 2^w
  /-- The initial supplemental descriptor, sidecar counts and live sources. -/
  source : ∀ i < count, CellPacket.Supplement.Batch.Stored (merge i) table controls i m ∧
    CellPacket.Supplement.Batch.Room (merge i) w
  /-- Earlier supplemental writes preserve every later supplemental source. -/
  apart : ∀ i < count, ∀ j < i, ∀ a ∈ (merge i).sources table controls i, (merge j).Outside a
  /-- Address and length of the occupied sparse tables. -/
  layout : SparseExterior.Layout
  /-- Actual occupied spans and report tails. -/
  owned : ℕ → SparseExterior.Owned
  /-- The sparse writer shares the processor's root frame. -/
  root : (pub 0).val=layout.frame
  /-- Its last indirect scalar operand fits. -/
  header : layout.control+36 < 2^w
  /-- The real task and bucket pointers survive the preceding descriptor pass. -/
  loaded : layout.Loaded (readings (CellPacket.Supplement.Batch.written m merge count))
  /-- The addressed live bits, report tail and destinations satisfy the sparse writer. -/
  initial : ∀ i < layout.count, (owned i).Initial layout i (CellPacket.Supplement.Batch.written m merge count)
  /-- Earlier sparse writes preserve every later sparse source. -/
  independent : ∀ i < layout.count, ∀ j < i, ∀ a, (owned i).Source layout i a → (owned j).Outside layout j a
  /-- Real word memory after writing the encoded exterior and updating the pointers. -/
  compressed : Memory w
  /-- Exact native postimage of the two preceding passes. -/
  image : readings compressed=SparseExterior.written layout owned (readings (CellPacket.Supplement.Batch.written m merge count))
    layout.count
  /-- Typed task contents in the resulting physical memory. -/
  tasks : ℕ → TypedBatch.Task
  /-- Compact physical arguments named by the published call directory. -/
  cells : ℕ → CellInput
  /-- The final initializer reads these compacted sources and publishes their bursts. -/
  typed : TypedDirectoryInput pub compressed table count n tasks cells

private abbrev fragmentProgram : Code := .seq FragmentRows.program FragmentBucket.program
private abbrev sparseProgram : Code := .block [CellPacket.Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]

/-- The three successive native returns that comprise the actual arguments stage. -/
abbrev ArgumentVisits (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :=
  Σ first : Returns fragmentProgram pub mac s m,
  Σ second : Returns TypedTaskBuilder.program pub mac first.val.2.1 first.val.2.2,
    Returns sparseProgram pub mac second.val.2.1 second.val.2.2

/-- Every actual return splits at the emitter/bucket and typed task producer boundaries. -/
noncomputable def argumentVisitsEquiv (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :
    ArgumentVisits pub mac s m ≃ Returns SignedPrep.arguments pub mac s m := by
  let a := [FragmentRows.program,FragmentBucket.program]
  let b := [TypedTaskBuilder.program,CellPacket.Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]
  exact (Equiv.sigmaCongrRight fun f : Returns fragmentProgram pub mac s m =>
    seqReturnEquiv TypedTaskBuilder.program sparseProgram pub mac f.val.2.1 f.val.2.2).trans
    ((seqReturnEquiv (.block a) (.block b) pub mac s m).trans
      (Equiv.subtypeEquivRight fun _ => (Runs.block_append_iff (a:=a) (b:=b) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)).symm))

/-- Concatenation of the native events and the actual final bank and memory. -/
theorem argumentVisitsEquiv_val (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (v : ArgumentVisits pub mac s m) : (argumentVisitsEquiv pub mac s m v).val=
      (v.1.val.1++(v.2.1.val.1++v.2.2.val.1),v.2.2.val.2) := rfl

/-- The complete native argument return fits its three real loop allowances
and already pays for the private probes in its resulting call directory. -/
theorem arguments_source_charge {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m}
    (x : Returns SignedPrep.arguments pub mac s m) (fr : FragmentDirectoryInput pub m) :
    let parts := (argumentVisitsEquiv pub mac s m).symm x
    ∀ (b : TypedTaskBuilder.Layout), (pub 0).val=b.frame → b.Fields (readings parts.1.val.2.2) →
      b.Room (readings parts.1.val.2.2) w → ∀ src : SparseCallInput pub parts.2.1.val.2.2,
      traceCost x.val.1+privateDirectoryTicks pub x.val.2.2 ≤ fragmentDirectoryTicks fr.layout (readings m)+
        (TypedTaskBuilder.setup.slots+b.cells*(TypedTaskBuilder.body.slots+1)+2)+
        sparseCallTicks src.layout src.owned src.tasks (Frame.ofMemory pub src.compressed) x.val.2.2 src.count := by
  intro parts b fp fields room src
  have fragment := fragmentDirectory_return (fragmentDirectory_run pub mac s m fr.layout fr.bucket fr.control fr.loaded fr.fit
    fr.base fr.rows fr.cells fr.room fr.header fr.frame fr.controlRoom) parts.1.property
  have builder := bounded_cost parts.2.1.property (by decide) (TypedTaskBuilder.program_run pub mac parts.1.val.2.1
    parts.1.val.2.2 b fp fields room)
  have tail := sparse_preparedDirectory_charge src.merge src.frame src.pointer src.length src.base src.indirect src.taskRoom
    src.controlRoom src.source src.apart src.layout src.owned src.tasks src.cells src.root src.header src.loaded src.initial
    src.independent src.compressed src.image src.typed parts.2.2.property
  have same := argumentVisitsEquiv_val pub mac s m parts
  rw [show argumentVisitsEquiv pub mac s m parts=x from Equiv.apply_symm_apply ..] at same
  rw [same]
  simp only [Transmission.cost_append]
  omega

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepArguments
section
/-! # Realization of the complete sparse argument builder on physical data -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM ScheduleClock CellDispatch CompactMachine DiagonalTallyCellReports

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The supplemental splice, sparse exterior construction and typed serialization
all return on their actual chronological memory images. -/
theorem sparseCall_returns {s : Bank w} {m : Memory w} (src : SparseCallInput pub m) :
    Nonempty (Returns (.block [CellPacket.Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]) pub mac s m) := by
  let patched := CellPacket.Supplement.Batch.written m src.merge src.count
  obtain ⟨xs,u,first,_,_,_⟩ := CellPacket.Supplement.Batch.entry_run (pub := pub) (mac := mac) s m src.merge
    src.frame src.pointer src.length src.base src.indirect src.taskRoom src.controlRoom src.source src.apart
  obtain ⟨ys,v,mv,second,_,updated,_⟩ := SparseExterior.prepare_run (pub:=pub) (mac:=mac) u patched
    src.layout src.owned src.root src.loaded (src.root ▸ src.frame) src.header src.initial src.independent
  have equal : mv=src.compressed := funext fun i => Fin.ext (congrFun (updated.trans src.image.symm) i)
  subst mv
  obtain ⟨zs,z,last,_,_⟩ := TypedBatch.entry_run pub mac v src.compressed src.tasks src.typed.frame src.typed.width
    src.typed.base src.typed.length src.typed.space src.typed.allocated src.typed.stored src.typed.room
  exact ⟨⟨(_,_,_),first.seq (second.seq last)⟩⟩

/-- Actual fitted public inputs of the argument writers, at the post-report memory.
The first phase publishes the bucket directory. The task builder reads from its
return and writes the pure published memory used by the three final stages. -/
structure ArgumentInput (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) where
  /-- The real sparse rows and stable bucket on the post-report memory. -/
  fragments : FragmentDirectoryInput pub m
  /-- The native seven-word task directory and arena addresses. -/
  tasks : TypedTaskBuilder.Layout
  frame : (pub 0).val=tasks.frame
  fields : ∀ x : Returns (.seq FragmentRows.program FragmentBucket.program) pub mac s m, tasks.Fields (readings x.val.2.2)
  room : ∀ x : Returns (.seq FragmentRows.program FragmentBucket.program) pub mac s m, tasks.Room (readings x.val.2.2) w
  /-- Supplemental and compressed task inputs on the published builder memory. -/
  sparse : ∀ x : Returns (.seq FragmentRows.program FragmentBucket.program) pub mac s m, ∀ result : Memory w,
    readings result=tasks.published (readings x.val.2.2) → SparseCallInput pub result

/-- The native code, including the six sparse fragments, supplies the entire
serializer return from its actual numeric and memory conditions. -/
theorem arguments_returns {s : Bank w} {m : Memory w} (src : ArgumentInput pub mac s m) :
    Nonempty (Returns arguments pub mac s m) := by
  let fr := src.fragments
  obtain ⟨a,v,mv,ra,_,_⟩ := fragmentDirectory_run pub mac s m fr.layout fr.bucket fr.control fr.loaded fr.fit
    fr.base fr.rows fr.cells fr.room fr.header fr.frame fr.controlRoom
  let first : Returns (.seq FragmentRows.program FragmentBucket.program) pub mac s m := ⟨(a,v,mv),ra⟩
  obtain ⟨b,z,mz,rb,_,im⟩ := TypedTaskBuilder.program_run pub mac v mv src.tasks src.frame (src.fields first) (src.room first)
  let second : Returns TypedTaskBuilder.program pub mac v mv := ⟨(b,z,mz),rb⟩
  obtain ⟨endRun⟩ := sparseCall_returns (s := z) (mac := mac) (src.sparse first mz im)
  exact ⟨argumentVisitsEquiv pub mac s m ⟨first,second,endRun⟩⟩

/-- On these physical allocations every report contributes exactly one preparation
return. The checked per-cell report fiber therefore needs no accepted-tail predicate. -/
noncomputable def fittedReportTailEquiv {s : Bank w} {m : Memory w} (d : Returns controls pub mac s m)
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {description : ℕ}
    (seed : PreparedReportInput pub d.val.2.2 cs q description)
    (fitted : ∀ rows : ReportAssignments cs, let r := assignedReportReturnEquiv seed mac d.val.2.1 rows
      ArgumentInput pub mac r.val.2.1 r.val.2.2) :
    LocalTail pub mac s m ≃ ReportAssignments cs :=
  allReportTailEquiv pub mac d seed fun rows => arguments_returns (fitted rows)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepJoint
section
/-! # The actual joint route inside the signed preparations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally
open private prepared schedule_native preparation_iff cut from OAI.Fused.W0018a

variable {dim b h K sym w : ℕ} (id : TableEntry dim b h K sym → ℕ)

private noncomputable abbrev inputs := signedInputs id (TeamRows.ownedGroups dim b h K sym)

variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}

/-- At a valid fitted profile, erase its sole public return and separate the real
route from every subsequent local packet, report and private argument preparation. -/
noncomputable def fixedScheduleEquiv (p : Returns (schedule dim K h) pub mac s m)
    (empty : p.val.1.flatMap TeamRAM.Event.choices=[]) :
    (Σ r : Returns route pub mac p.val.2.1 p.val.2.2, Returns (inputs id) pub mac r.val.2.1 r.val.2.2) ≃
      Returns (prepared id) pub mac s m := by
  let go (v : Σ r : Returns route pub mac p.val.2.1 p.val.2.2, Returns (inputs id) pub mac r.val.2.1 r.val.2.2) :
      Returns (prepared id) pub mac s m :=
    ⟨(p.val.1++(v.1.val.1++v.2.val.1),v.2.val.2),
      (preparation_iff id pub mac).mpr (p.property.seq (v.1.property.seq v.2.property))⟩
  refine Equiv.ofBijective go ⟨?_,?_⟩
  · rintro ⟨r,z⟩ ⟨r',z'⟩ eq
    have same : (p.val.1++(r.val.1++z.val.1),z.val.2) = (p.val.1++(r'.val.1++z'.val.1),z'.val.2) :=
      congrArg Subtype.val eq
    obtain ⟨head,last⟩ := Prod.mk.inj same
    obtain ⟨rfl,h⟩ := cut pub mac r r' (List.append_cancel_left head)
    exact congrArg (Sigma.mk r) (Subtype.ext (Prod.ext h last))
  · rintro ⟨⟨es,z,mz⟩,run⟩
    obtain ⟨t,mt,a,rest,rfl,start,later⟩ := Runs.seq_iff.mp ((preparation_iff id pub mac).mp run)
    have same := congrArg Subtype.val (return_eq_of_empty pub mac (schedule_native ..) p ⟨(a,t,mt),start⟩ empty)
    change p.val = (a,t,mt) at same
    obtain ⟨u,mu,b,c,rfl,rt,localRun⟩ := Runs.seq_iff.mp later
    let routeReturn : Returns route pub mac p.val.2.1 p.val.2.2 :=
      ⟨(b,u,mu),by rw [same]; exact rt⟩
    let suffix : Returns (inputs id) pub mac routeReturn.val.2.1 routeReturn.val.2.2 := ⟨(c,z,mz),localRun⟩
    exact ⟨⟨routeReturn,suffix⟩,Subtype.ext (by change (p.val.1++(b++c),z,mz) = _; rw [same])⟩

/-- Reindex pointwise chosen routes and their continuations by one all-team
route family and one local continuation on each team's own post-route state. -/
private def simultaneous {U : Type*} {Route : U → Type*} {Local : ∀ u, Route u → Type*} :
    ((u : U) → Σ r : Route u, Local u r) ≃ Σ r : (u : U) → Route u, (u : U) → Local u (r u) where
  toFun p := ⟨fun u => (p u).1,fun u => (p u).2⟩
  invFun p u := ⟨p.1 u,p.2 u⟩
  left_inv p := by funext u; rfl
  right_inv _ := rfl

variable {U : Type*} {pubs : U → Arg → Word w} {macs : U → TeamOpcode.Macros w 8}
    {banks : U → Bank w} {mems : U → Memory w}

/-- For each actually routed assignment, the remaining fibers contain exactly
the local owned-group and report paths on its physically realized memory. -/
noncomputable def jointRouteCut (publicRun : ∀ u, Returns (schedule dim K h) (pubs u) (macs u) (banks u) (mems u))
    (empty : ∀ u, (publicRun u).val.1.flatMap TeamRAM.Event.choices=[]) :
    ((u : U) → Returns (prepared id) (pubs u) (macs u) (banks u) (mems u)) ≃
      (Σ z : (u : U) → Returns route (pubs u) (macs u) (publicRun u).val.2.1 (publicRun u).val.2.2,
        (u : U) → Returns (inputs id) (pubs u) (macs u) (z u).val.2.1 (z u).val.2.2) :=
  (Equiv.piCongrRight fun u => (fixedScheduleEquiv id (publicRun u) (empty u)).symm).trans simultaneous

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveExteriorPrepare
section
/-! # The exterior and route cut on the original signed preparation program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Scatter Cube.Tally

variable {R r t d link inner n w : ℕ} {Edge : Type}
variable (G : Wiring R r t d link inner n Edge) (L : WireLayout (R+1) r link)
variable (tab : TableLayout) (row : ℕ → TableRow) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
variable (guess : Fin (R+1) → ℕ → Bool) (g : SharedRows.Layout)
variable {axes groups blocks K h b symbols : ℕ} (decl : LengthDeclaration axes groups)
variable (fixed : Block (R+1)) (header : List Bool) (len : header.length = L.header)
variable (id : TableEntry axes b h K symbols → ℕ)

local notation "Input" => signedInputs id (TeamRows.ownedGroups axes b h K symbols)
local notation "Prepared" => prepareExpansion epochPlacement (scheduleGroups axes (selectorWidth axes K h)) Input
local notation "Domain" => HeaderExterior L header
set_option quotPrecheck false in
local notation "Raw" => {z : Symbols groups → List Bool // ∀ p, (z p).length = SharedRows.reserved blocks K h decl p}

/-- At a fixed source header, the complete joint signed preparation on every
physical exterior is equivalent to its shared row words and the remaining native
input builders on the unique routed exterior. All chronological branch and
post-route memory dependencies of the original signed program are retained. -/
noncomputable def exteriorPreparedEquiv {pin : Fin d → Bool} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {dst ib hb sb : Fin (R+1) → ℕ} {src : HeaderExterior L header → Fin (R+1) → ℕ → ℕ}
    {group : Fin groups → Fin (R+1)} {anchor : Fin (R+1)}
    (pub : Domain → Fin (R+1) → Arg → Word w) (mac : Domain → Fin (R+1) → TeamOpcode.Macros w 8)
    (bank : Domain → Fin (R+1) → Bank w) (mem : Domain → Fin (R+1) → Memory w)
    (schedule : ∀ x u, Returns (SignedPrep.schedule axes K h) (pub x u) (mac x u) (bank x u) (mem x u))
    (empty : ∀ x u, (schedule x u).val.1.flatMap TeamRAM.Event.choices = [])
    (initialized : ∀ x : Domain, SharedRoutePrepared G pin x.val L D pp lp owner origin stride tab row (pub x)
      (fun u => (schedule x u).val.2.2) dst ib hb sb guess)
    (copies : ∀ x : Domain, ReturnedHeaders G pin x.val L w)
    (emitted : ∀ x u, g.Emitted (src x u) (readings (schedule x u).val.2.2)) (fitted : ∀ x u, g.Fits w (src x u))
    (records : tab.records = g.records) (count : tab.count = g.dataCount+g.groups.choose 2)
    (dataCount : (D.directory pp lp).length = g.dataCount) (room : g.banks+g.stride*g.groups^2 ≤ 2^w)
    (frame : ∀ x, SymbolFrame g (src x anchor) blocks K h decl group) :
    let E := exteriorNativeRoutesEquiv G L tab row D pp lp guess g decl fixed header len pub mac
      (fun x u => (schedule x u).val.2.1) (fun x u => (schedule x u).val.2.2) initialized copies
      emitted fitted records count dataCount room frame
    (Σ x : Domain, ∀ u, Returns Prepared (pub x u) (mac x u) (bank x u) (mem x u)) ≃
      Σ z : Raw, let replay := E.symm z
        ∀ u, Returns Input (pub replay.1 u) (mac replay.1 u) (replay.2 u).val.2.1 (replay.2 u).val.2.2 := by
  intro E
  let routes (x : Domain) := ∀ u, Returns route (pub x u) (mac x u) (schedule x u).val.2.1 (schedule x u).val.2.2
  let rest (x : Domain) (z : routes x) := ∀ u, Returns Input (pub x u) (mac x u) (z u).val.2.1 (z u).val.2.2
  let cut := Equiv.sigmaCongrRight fun x : Domain => SignedPrep.jointRouteCut id (schedule x) (empty x)
  exact cut.trans ((Equiv.sigmaAssoc rest).symm.trans (Equiv.sigmaCongrLeft' E))

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedReaderImage
section
/-! # The chosen chart reader on the real signed post-tally memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier
open DiagonalResidueRAM ResidueRates VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader
open scoped Classical BigOperators

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
    [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
    {T r mult w pin : ℕ} (reader : ChosenReader chart (T+1) r mult w w pin)

local notation "par" => pairedTableParameters (k+1) s
local notation "J" => G.Entry ⊕ ι
local notation "query" => Board.Physical par pin w J
local notation "guess" => Guess (Fin par) reader.gridRank (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)
local notation "bits" => (par+2)*pin

/-- Derive the complete reader receipt from the original loaded gate literal,
the actual chronological pin-preparation return, the protected source reads,
and the native serializer's column sums. Specializing `tally` to the routed
path tally gives the formal monomial and gadget multiplicities directly. -/
noncomputable def readerImageOfPacketTally {sites t link inner length B : ℕ} {Edge : Type}
    (l : SignedTaskArena.Layout) (A : StartupArena) (pdim : l.p.parameters=par)
    (gdim : Fintype.card J=l.p.report.gadgets) (extension : Fin 81 → Word w)
    (W : Wiring T sites t bits link inner length Edge) (star : ℕ) (ext : Exterior T sites link → Bool)
    (row col : Fin bits → Bool) (f : BroadcastFrame) (off copied : ℕ) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (hdr : List Bool) (bank : Bank w) (boot out : Memory w)
    (selected : Pins.Return pub mac bank boot) (tape : selected.val.1.flatMap TeamRAM.Event.choices=List.ofFn row)
    (tally : Tally (Fin (T+1)) (Fin par) (Fin (Fintype.card J)) B) :
    let u := Fintype.card query
    let v := Fintype.card guess
    let start := l.entry w u v reader.gates
    let packet := reader.nativePacket (l.valuation w) start A.ibase A.hbase l.tallyBits extension
    let source := W.processorFields 0 col ext A.ibase A.hbase star
    let pins := W.pinLayout 0 A.ibase A.hbase star
    BootHeaderState source f ⟨off,copied,A.dense⟩ packet pub hdr bank boot →
    pub 20=word w start → (pub 0).val=A.frame → A.frame+30<2^w →
    pins.stride<2^w → sites*(W.program.length+t)<2^w → bits ≤ sites*(W.program.length+t) →
    Pins.LoopFits w pins → Pins.Separated pins →
    ReaderKept A packet.entry.length bits boot selected.val.2.2 out →
    A.ibase+bits ≤ l.tallyBits → A.hbase+bits ≤ l.tallyBits →
    A.dense+(6+3*reader.gates+u)*w ≤ l.tallyBits → l.endAddress w u v reader.gates < 2^w →
    (∀ c : Fin (par+Fintype.card J), ∀ j<w,
      out (l.tallyBits+(c.val*w+j)) = word w (((∑ a : Fin (T+1),DiagonalTallyRAM.tallyRow tally a c).testBit j).toNat)) →
      ReaderImage reader pub out row col tally.exponents (fun x ↦ ∑ a : Fin (T+1),tally.counts a (Fintype.equivFin J x)) := by
  intro u v start packet source pins loaded op frame fr stride total room fits sep kept rowRoom colRoom denseRoom endRoom sums
  have pklen : packet.entry.length = 6+3*reader.gates+u :=
    payload_length ..
  have small : readings pub 0+24<2^w := by change (pub 0).val+24<2^w; omega
  have pinSource := SignedTaskArena.lead_pin_words W col row ext A.ibase A.hbase star pub mac boot bank
    loaded.input loaded.frame.pins small stride total room fits sep selected tape
  have control := SignedTaskArena.reader_packet_after loaded op
    (fun k hk ↦ frame ▸ kept.control k (List.mem_cons_of_mem 0 hk)) (fun j hj ↦ kept.dense j hj)
  have addr := l.reader_layout (w:=w) (pin:=pin) (row:=A.ibase) (col:=A.hbase) (dense:=A.dense)
    (v:=v) (k:=reader.gates) gdim (by simpa only [pdim] using rowRoom) (by simpa only [pdim] using colRoom)
  rw [pdim] at addr
  refine ⟨l.valuation w,start,A.dense,A.ibase,A.hbase,l.tallyBits,extension,
    addr denseRoom endRoom,frame ▸ fr,pklen ▸ control.1,control.2,?_,?_,?_,?_⟩
  · intro j
    exact (kept.row j.val j.isLt).trans (pinSource.1 j)
  · intro j
    exact (kept.col j.val j.isLt).trans (pinSource.2 j)
  · intro i j
    have b := sums (Fin.castAdd (Fintype.card J) i) j.val j.isLt
    simpa only [Fin.val_castAdd,Nat.add_assoc,DiagonalTallyRAM.tallyRow_parameter,word,wordBit] using b
  · intro x j
    have b := sums (Fin.natAdd par (Fintype.equivFin J x)) j.val j.isLt
    simpa only [Fin.val_natAdd,Nat.add_assoc,DiagonalTallyRAM.tallyRow_gadget,word,wordBit] using b

/-- Specialization to the basic signed task extension. -/
noncomputable abbrev readerImageOfTally {sites t link inner length B : ℕ} {Edge : Type}
    (l : SignedTaskArena.Layout) (A : StartupArena) (pdim : l.p.parameters=par)
    (gdim : Fintype.card J=l.p.report.gadgets) (raw team subt : ℕ) (old : Fin 81 → Word w) :=
  readerImageOfPacketTally (sites := sites) (t := t) (link := link) (inner := inner) (length := length)
    (B := B) (Edge := Edge) reader l A pdim gdim (l.extension raw team subt old)

end Diagonal

end BorderVNP
end Computability
end OAI
end
