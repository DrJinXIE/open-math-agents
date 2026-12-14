-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0029
import OAI.Fused.W0039
import OAI.Fused.W0015
import OAI.Fused.B0325
import OAI.Fused.W0028
import OAI.Fused.W0010
import OAI.Fused.W0036
import OAI.Fused.B0356
import OAI.Fused.B0321x1
import OAI.Fused.W0035
import OAI.Fused.B0384a
import OAI.Fused.B0374x0
import OAI.Fused.W0017

-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedReaderRoom
section
/-! # Uniform startup and continuation addresses for the actual lead reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open TeamContraction.ProcessorSlots

/-- All four startup sources lie below the true serialized totals bank
whenever the true geometric workspace follows startup. -/
theorem Layout.reader_room (l : Layout) (A : StartupArena) {w u v gates pins : ℕ}
    (geometry : A.next ≤ l.cube.header.header) (indices : pins ≤ A.count)
    (packet : (6+3*gates+u)*w ≤ A.copied) (endFit : l.endAddress w u v gates < 2^w) :
    A.frame+30<2^w ∧ A.ibase+pins ≤ l.tallyBits ∧ A.hbase+pins ≤ l.tallyBits ∧
      A.dense+(6+3*gates+u)*w ≤ l.tallyBits := by
  have H : A.next ≤ l.cube.packetEnd := by
    unfold CubeArena.Layout.packetEnd CubeHeaderInstall.bankStop CubeHeaderInstall.Inputs.packetBase
    omega
  have start : A.next ≤ l.before.start := by
    have sep := l.cube.separated
    have upto : A.next ≤ l.cube.stop := by
      have pb : l.cube.pairBase ≤ l.cube.cellBank := by unfold CubeArena.Layout.cellBank; omega
      omega
    apply (upto.trans _).trans l.constants_le_before
    unfold CubeConstants.arenaEnd CubeConstants.idBase
    omega
  have free : l.before.start ≤ l.after.fresh := by
    have before : l.before.start ≤ l.before.limit := by rw [l.before.footprint]; omega
    have between : l.before.limit ≤ l.after.start := by
      change l.before.limit ≤ l.before.limit+3*l.cube.cells+7*l.cube.cells+
        l.p.scratchStride*l.cube.cells+l.p.burstStride*l.cube.cells
      omega
    have after : l.after.start ≤ l.after.fresh := by rw [l.after.footprint]; omega
    exact before.trans (between.trans after)
  have next : A.next ≤ l.tallyBits := (start.trans free).trans (by
    unfold tallyBits DiagonalTallyAllocation.AfterTasks.localBase
    omega)
  have last : l.tallyBits < 2^w := by
    unfold endAddress entry valuation DiagonalResidueRAM.gateBase at endFit
    omega
  have dense : A.dense+A.copied ≤ A.next := by
    unfold StartupArena.next StartupArena.hbase StartupArena.ibase StartupArena.broadcastBase
    omega
  have hI : A.ibase+pins ≤ A.next := by unfold StartupArena.next StartupArena.hbase; omega
  have hH : A.hbase+pins ≤ A.next := by unfold StartupArena.next; omega
  have f : A.frame+30 ≤ A.dense := by unfold StartupArena.dense; omega
  exact ⟨f.trans_lt ((Nat.le_add_right A.dense A.copied).trans dense |>.trans next |>.trans_lt last),
    hI.trans next,hH.trans next,((Nat.add_le_add_left packet A.dense).trans dense).trans next⟩

end RoutingISA.SignedTaskArena

namespace RoutingISA.Evaluator.PositiveTeam

open VPVNP.BurstRAM CompactMachine CellMacro.Generator BorderVNP.Cube

variable {dim b h K s n w : ℕ} {id : TableEntry dim b h K s → ℕ} {gen : Fragment IO}

/-- A positive team's actual selected completion reaches the same bank as
the chronological natural-column computation on its prepared input. -/
theorem finish_matches (S : PositiveTeam id gen n w) (p : S.Prefix) (ok : S.tallyReturns p)
    {es t mt} (run : Runs S.pub (install gen n S.routines) (finishExpansion signedOccurrences)
      (cellBank S.pub (install gen n S.routines) p.2.val.2.1 p.2.val.2.2) p.2.val.2.2 es t mt) :
    (S.finish p ok).val.1=es ∧ (S.finish p ok).val.2.1=t ∧ (S.finish p ok).val.2.2=mt :=
  (S.finish p ok).property.unique_of_deterministic (by decide) run

end RoutingISA.Evaluator.PositiveTeam

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACubeArenaGuardBoot
section
/-! # Recovering the real padding frame from the native public group prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube BorderVNP.Cube.Padding BorderVNP.Cube.Tally VPVNP.BurstRAM
open LocalRow

/-- The actual public group return supplies the chosen axis, both secondary
bank scalars and the full powers table. Its protected boot words survive
the two subsequent directory writers. These are the pre-transmission inputs
to `Layout.padding_published`. -/
theorem Layout.published_before_writers {w : ℕ} (a : Layout) (pub : Arg → Word w) (f : BroadcastFrame)
    (B : Bootstrap w) (axis : Fin (a.n+1)) {raw : List Bool} {entry final : Memory w}
    {scheduled : ℕ → ℕ} (old : Fin 81 → Word w) (baseFields : B.old=a.extension old)
    (boot : BootPins pub f (B.extension a.header.d a.n a.header.blocks a.b a.h a.s) raw entry)
    (stat : B.stat a.header.d a.n a.header.blocks a.b a.h a.s = a.header)
    (room : a.stop < 2^w) (bankFit : bankWidth a.n a.b a.h a.K a.s < 2^w)
    (low : (pub 0).val+112 ≤ a.header.header)
    {owner : Fin a.header.d → ℕ} {rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ}
    (scanned : a.ScannerWords (readings pub 0) f.team axis.val owner (readings pub) scheduled rows)
    (prefixWords : ∀ x < a.header.header, scheduled x = readings entry x)
    (controls : ℕ)
    (pair : PairDirectory.Image (a.pairWriter (pub 0).val)
      ((a.cellWriter (pub 0).val controls axis).written scheduled a.cells)
      (a.pairWriter (pub 0).val).count (readings final)) :
    Published (arenaPointers a) B pub final f.team axis a.header.d a.header.blocks a.b a.h a.K a.s := by
  obtain ⟨_,_,_,_,_,_,power,gw,gt,ot,op,ph,_⟩ := a.group_order
  have headerLow := a.writer_order.1
  have keep (x : ℕ) (hx : x < a.pairDirectory) : readings final x = scheduled x :=
    (pair.outside x (Or.inl hx)).trans ((a.cellWriter _ controls axis).written_outside scheduled a.cells x
      (Or.inl (hx.trans_le ph)))
  constructor
  · exact (keep (readings pub 0) (by change (pub 0).val < _; omega)).trans scanned.teamID
  · intro j _
    have under : (pub 0).val+31+j.val < a.header.header := by have := j.isLt; omega
    apply Fin.ext
    exact (keep _ (by omega)).trans ((prefixWords _ under).trans (congrArg Fin.val (boot.extension j)))
  · intro j v hv
    rw [baseFields]
    exact arena_literal a old room bankFit j v hv
  · rw [stat]
    exact (keep _ (by omega)).trans scanned.chosen
  · refine ⟨f.dst,readings entry,?_⟩
    intro j hj
    rw [stat]
    obtain ⟨seven,eight⟩ := secondary_banks a.header a.n (selectorWidth a.n a.K a.h) f.dst (readings entry)
    rcases List.mem_cons.mp hj with rfl | hj
    · exact (keep _ (by omega)).trans (scanned.setup.blocks.trans seven.symm)
    · have e : j=8 := List.mem_singleton.mp hj
      subst j
      exact (keep _ (by omega)).trans (scanned.setup.bank.trans eight.symm)
  · refine ⟨readings entry,?_⟩
    have val : axis.val ≤ a.n := by have := axis.isLt; omega
    exact (keep (a.powerBase+axis.val) (by omega)).trans
      ((scanned.setup.powers axis.val val).trans (installed_power (readings entry) axis).symm)

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedReaderKeepInputs
section
/-! # Actual signed evaluator preparation preserves the chosen reader's inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.ReaderKept

open VPVNP.BurstRAM TeamContraction.ProcessorSlots
open BorderVNP.Cube BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRows
open BorderVNP.FiniteEvaluator DiagonalTallyCellReports DiagonalTallyAllocation
open CellPacket.Supplement.Batch

variable {w : ℕ} {A : StartupArena} {entries pins : ℕ} {boot pinMem : Memory w}

/-- A startup word below both placement arrays and the emitted directory survives every epoch and publication, except the true row count. -/
theorem afterEpochs_word {o : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r t : Bank w}
    {fresh dest clock : ℕ} {out : Fin o → ℕ} {es geom slotted}
    (geometry : PackedHistoryCircuit.GeometryReturn pub mac r pinMem fresh dest clock out es t geom)
    (l : PrivatePlacement.Layout) (image : l.Image (readings geom) l.entries (readings slotted))
    (base : ℕ) (rows : List Packing.Directory.Row) (floor x : ℕ)
    (low : floor ≤ fresh ∧ floor ≤ l.raw ∧ floor ≤ l.scratch ∧ floor ≤ base)
    (lo : x<floor) (ct : x≠(pub 0).val+9) :
    Packing.Directory.ISA.publish slotted (pub 0).val base rows x=pinMem x := by
  rw [Packing.Directory.ISA.publish,Function.update_of_ne ct,Packing.Directory.ISA.putWords_outside _ _ _ _ (.inl (by omega))]
  exact (Fin.ext (image.outside x (fun _ _ => by omega) (.inl (by omega)))).trans (geometry.preserved _ (by omega))

/-- The real epoch decoder, private-slot writer and raw directory publisher act
above the boot, gate and index banks except for the published raw row count. -/
theorem afterEpochs {o : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r t : Bank w}
    {fresh dest clock : ℕ} {out : Fin o → ℕ} {es geom slotted}
    (geometry : PackedHistoryCircuit.GeometryReturn pub mac r pinMem fresh dest clock out es t geom)
    (l : PrivatePlacement.Layout) (image : l.Image (readings geom) l.entries (readings slotted))
    (base : ℕ) (rows : List Packing.Directory.Row) (start : ReaderKept A entries pins boot pinMem pinMem)
    (frame : (pub 0).val=A.frame) (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (low : A.next ≤ fresh ∧ A.next ≤ l.raw ∧ A.next ≤ l.scratch ∧ A.next ≤ base) :
    ReaderKept A entries pins boot pinMem (Packing.Directory.ISA.publish slotted (pub 0).val base rows) := by
  apply start.advance
  intro x hx
  exact afterEpochs_word geometry l image base rows A.next x low (hx.below packet index)
    (frame ▸ hx.ne_field (by decide) (by decide))

/-- The complete checked public route keeps every addressed low word except the published transmission count. -/
theorem afterRoute_word (a : CubeArena.Layout) (pub : Arg → Word w) (emit : Transmission.DataWriter.Layout)
    {g : SharedRows.Layout} {start preData preRoute routed : Memory w} {scheduled : ℕ → ℕ}
    (ctrl : ℕ) (axis : Fin (a.n+1)) (group : ∀ x < a.header.header, scheduled x=readings start x)
    (pair : PairDirectory.Image (a.pairWriter (pub 0).val)
      ((a.cellWriter (pub 0).val ctrl axis).written scheduled a.cells)
      (a.pairWriter (pub 0).val).count (readings preData))
    (shared : g.Emitted (readings (Transmission.DataWriter.publish emit pub preData)) (readings preRoute))
    (gf : g.frame=(pub 0).val) (gr : g.records=emit.output) (ar : emit.output=a.records)
    (path : ∀ x < a.records, routed x=preRoute x)
    (x : ℕ) (under : x<a.header.header) (count : x≠(pub 0).val+13) : routed x=start x := by
  obtain ⟨hd,_,_,_,_,_,pw,gw,gt,ot,op,ph,hr⟩ := a.group_order
  rw [path _ (by omega)]
  apply Fin.ext
  exact (CubeArena.emitted_before_records emit pub preData shared gf gr x (by omega) count).trans
    ((pair.outside x (.inl (by change x<a.pairDirectory; omega))).trans
      (((a.cellWriter _ ctrl axis).written_outside scheduled a.cells x (.inl (by change x<a.hostDirectory; omega))).trans
        (group x under)))

/-- Low-memory readback of the actual checked public prefix, the installed cell
banks, pair-directory writer, both row emitters and complete returning route. -/
theorem afterRoute (a : CubeArena.Layout) (pub : Arg → Word w) (emit : Transmission.DataWriter.Layout)
    {g : SharedRows.Layout} {start preData preRoute routed : Memory w} {scheduled : ℕ → ℕ}
    (ctrl : ℕ) (axis : Fin (a.n+1)) (group : ∀ x < a.header.header, scheduled x=readings start x)
    (pair : PairDirectory.Image (a.pairWriter (pub 0).val)
      ((a.cellWriter (pub 0).val ctrl axis).written scheduled a.cells)
      (a.pairWriter (pub 0).val).count (readings preData))
    (shared : g.Emitted (readings (Transmission.DataWriter.publish emit pub preData)) (readings preRoute))
    (gf : g.frame=(pub 0).val) (gr : g.records=emit.output) (ar : emit.output=a.records)
    (path : ∀ x < a.records, routed x=preRoute x)
    (old : ReaderKept A entries pins boot pinMem start)
    (frame : (pub 0).val=A.frame) (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (floor : A.next ≤ a.header.header) : ReaderKept A entries pins boot pinMem routed := by
  apply old.advance
  intro x hx
  exact afterRoute_word a pub emit ctrl axis group pair shared gf gr ar path x
    ((hx.below packet index).trans_le floor) (frame ▸ hx.ne_field (by decide) (by decide))

/-- An address below all four control and host outputs survives every actual opening-suffix run, except the owned cell count. -/
theorem afterControls_word (H : OpenSuffix.Inputs) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {r m es t mt} (ready : OpenSuffix.Ready H (pub 0).val (readings m) w)
    (run : Runs pub mac OpenSuffix.code r m es t mt) (floor x : ℕ) (low : x<floor)
    (away : x≠(pub 0).val+90)
    (host : let l := HostScatter.Layout.fromFrame (pub 0).val (readings m)
      ∀ i < l.count, ∀ side, l.Owned (readings m) i side → floor ≤ l.dest (readings m) i side)
    (tables : OpenSuffix.AfterDeck H floor) : mt x=m x := by
  have image : readings mt=H.image (pub 0).val (readings m) := ((OpenSuffix.run H ready).sound run).2
  apply Fin.ext
  change readings mt x=readings m x
  rw [image]
  apply OpenSuffix.image_outside
  · dsimp only
    intro i hi side own; exact .inl (low.trans_le (host i hi side own))
  · exact .inl (low.trans_le tables.ranges)
  · exact .inl (low.trans_le tables.bundles)
  · have four := tables.four
    have six := tables.six
    have frameAt := ready.controlBase
    unfold CellControlRows.Layout.outputs
    omega

/-- The four output tables of the padding, host cable, bundle and control block
precede the report scan. The true cable destination of each owned endpoint is
above the reader's inputs. Only field 90 is published in the old frame. -/
theorem afterControls (H : OpenSuffix.Inputs) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {r m es t mt} (ready : OpenSuffix.Ready H (pub 0).val (readings m) w)
    (run : Runs pub mac OpenSuffix.code r m es t mt) (old : ReaderKept A entries pins boot pinMem m)
    (frame : (pub 0).val=A.frame) (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (host : let l := HostScatter.Layout.fromFrame (pub 0).val (readings m)
      ∀ i < l.count, ∀ side, l.Owned (readings m) i side → A.next ≤ l.dest (readings m) i side)
    (tables : OpenSuffix.AfterDeck H A.next) : ReaderKept A entries pins boot pinMem mt := by
  apply old.advance
  intro x hx
  exact afterControls_word H ready run A.next x (hx.below packet index)
    (frame ▸ hx.ne_field (by decide) (by decide)) host tables

/-- Every word below the receiving cells remains available after the true report guesses, except the sparse descriptor count. -/
theorem afterReports_word {pre : BeforeTasks} {post : AfterTasks} {bank : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {m mt : Memory w}
    (alloc : ReportAllocation pre post bank l cs q) (image : readings mt=applyWrites (readings m) (prepareWrites cs q))
    (x : ℕ) (lower : x<bank.bankStart) (ne : x≠l.frame+35) : mt x=m x := by
  apply Fin.ext
  change readings mt x=readings m x
  rw [image]
  apply writes_outside
  intro store hs
  rw [prepareWrites,List.mem_append] at hs
  rcases hs with hc | hc
  · exact Or.inl (lower.trans_le (alloc.aboveBankStart store hc))
  · have eq := List.mem_singleton.mp hc
    subst store
    change x < l.frame+35 ∨ l.frame+35+1 ≤ x
    omega

/-- The actual report writes occupy each assigned cell or a later report bank;
their final one-word publication is at frame field 35. -/
theorem afterReports {pre : BeforeTasks} {post : AfterTasks} {bank : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {m mt : Memory w}
    (alloc : ReportAllocation pre post bank l cs q) (image : readings mt=applyWrites (readings m) (prepareWrites cs q))
    (old : ReaderKept A entries pins boot pinMem m) (frame : l.frame=A.frame)
    (packet : entries*w ≤ A.copied) (index : pins ≤ A.count) (space : A.next ≤ bank.bankStart) :
    ReaderKept A entries pins boot pinMem mt := by
  apply old.advance
  intro x hx
  exact afterReports_word alloc image x ((hx.below packet index).trans_le space)
    (frame ▸ hx.ne_field (k:=35) (by decide) (by decide))

end RoutingISA.ReaderKept

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedReaderKeepPackets
section
/-! # The row and gate operands through owned rows, sparse exterior and typed calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.ReaderKept

open VPVNP.BurstRAM TeamContraction.ProcessorSlots BorderVNP.Cube BorderVNP.Cube.Tally
open BorderVNP.Cube.TeamRows BorderVNP.Cube.Padding.Banks BorderVNP.FiniteEvaluator
open CellPacket.Supplement.Batch

variable {w : ℕ} {A : StartupArena} {entries pins : ℕ} {boot pinMem : Memory w}

/-- The fixed cube installer and genuine owned traversal retain every earlier word apart from the physical vertex count. -/
theorem afterOwned_word (a : CubeArena.Layout) (f : DiagonalTallyPacketEmit.Frame)
    (id : TableEntry a.n a.b a.h a.K a.s → ℕ) {before installed final : Memory w}
    (image : readings installed=CubeConstants.image (CubeConstants.inArena f a.stop a.n a.b a.h a.K a.s)
      (CubeConstants.idBase a.stop a.n a.b a.h a.K a.s) id (readings before))
    {l : TeamRowPrepare.Layout} {blocks : ℕ} {data : Data a.n l.d blocks a.b a.h a.K a.s}
    {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ}
    {rows : Sym2 (Fin l.d) → Fin (a.n+1) → ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {r es t} (P : PhysicalSetup data owner power base stop actual claimed rows pub installed)
    (run : Runs pub mac (ownedGroups a.n a.b a.h a.K a.s) r installed es t final)
    (x : ℕ) (low : x<actual ∧ x<a.stop) (ne : x≠l.frame+46) : final x=before x := by
  rw [CubeTriple.native_return_low P run x low.1 ne]
  apply Fin.ext
  change readings installed x=readings before x
  rw [image,a.constants_before f id (readings before) low.2]

/-- The genuine constant installer and an arbitrary returning owned traversal leave
the reader's ordinary controls and both pin arrays in place. The owned traversal
writes its result count at frame 46. -/
theorem afterOwned (a : CubeArena.Layout) (f : DiagonalTallyPacketEmit.Frame)
    (id : TableEntry a.n a.b a.h a.K a.s → ℕ) {before installed final : Memory w}
    (image : readings installed=CubeConstants.image (CubeConstants.inArena f a.stop a.n a.b a.h a.K a.s)
      (CubeConstants.idBase a.stop a.n a.b a.h a.K a.s) id (readings before))
    {l : TeamRowPrepare.Layout} {blocks : ℕ} {data : Data a.n l.d blocks a.b a.h a.K a.s}
    {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ}
    {rows : Sym2 (Fin l.d) → Fin (a.n+1) → ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {r es t} (P : PhysicalSetup data owner power base stop actual claimed rows pub installed)
    (run : Runs pub mac (ownedGroups a.n a.b a.h a.K a.s) r installed es t final)
    (old : ReaderKept A entries pins boot pinMem before) (frame : l.frame=A.frame)
    (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (bounds : A.next ≤ actual ∧ A.next ≤ a.stop) : ReaderKept A entries pins boot pinMem final := by
  apply old.advance
  intro x hx
  have low := hx.below packet index
  exact afterOwned_word a f id image P run x ⟨low.trans_le bounds.1,low.trans_le bounds.2⟩
    (frame ▸ hx.ne_field (k:=46) (by decide) (by decide))

/-- The native task-row publisher and supplemental descriptor splice retain all lower words except the owned-cell count. -/
theorem afterSupplement_word {Site : Type} (rows : CellControlRows.Layout) (m m₁ : Memory w)
    (placed : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (room : rows.toLayout.Room (readings m) w) (image : readings m₁=rows.toLayout.published (readings m))
    (span : ∀ c < rows.cells, readings m (rows.sorted+rows.padded+(rows.stops+c))-readings m (rows.sorted+rows.padded+c)-1 =
      3*((placed c).parts.length+3))
    (floor x : ℕ) (lo : x<floor) (ne : x≠rows.frame+90)
    (reserved : floor ≤ rows.calls ∧ floor ≤ rows.tasks ∧ floor ≤ rows.sorted ∧ floor ≤ rows.merged) :
    let owned := produced rows (readings m) placed geom extra
    let count := rows.before (readings m) rows.cells
    written m₁ (fun i => (owned i).cell) count x=m x := by
  intro owned count
  apply (preserve m₁ _ (i:=0) (Nat.zero_le count) x ?_).trans
  · apply Fin.ext
    change readings m₁ x=readings m x
    rw [image,task_published_outside _ _ x]
    change ¬((rows.tasks ≤ x ∧ x < rows.tasks+7*rows.cells) ∨
      (∃ c < rows.cells, x=rows.calls+3*c) ∨ x=rows.frame+90)
    rintro (⟨h,_⟩ | ⟨c,_,eq⟩ | eq) <;> omega
  · intro i _ hi
    obtain ⟨merged,_,_,tail⟩ := SignedTaskArena.produced_addresses rows (readings m) placed geom extra room hi span
    change x≠(owned i).layout.merged ∧ (x<(owned i).layout.tail ∨ (owned i).layout.tail+12 ≤ x)
    change (owned i).layout.merged=rows.merged+_ at merged
    change rows.sorted ≤ (owned i).layout.tail at tail
    omega

/-- The owned-row header and supplemental splice preserve the earlier advice and
indexes before exterior compression. They only alter high task, merged-count
and sorted descriptor tables, plus frame field 90. -/
theorem afterSupplement {Site : Type} (rows : CellControlRows.Layout) (m m₁ : Memory w)
    (placed : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (room : rows.toLayout.Room (readings m) w) (image : readings m₁=rows.toLayout.published (readings m))
    (span : ∀ c < rows.cells, readings m (rows.sorted+rows.padded+(rows.stops+c))-readings m (rows.sorted+rows.padded+c)-1 =
      3*((placed c).parts.length+3))
    (old : ReaderKept A entries pins boot pinMem m) (frame : rows.frame=A.frame)
    (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (reserved : A.next ≤ rows.calls ∧ A.next ≤ rows.tasks ∧ A.next ≤ rows.sorted ∧ A.next ≤ rows.merged) :
    let owned := produced rows (readings m) placed geom extra
    let count := rows.before (readings m) rows.cells
    ReaderKept A entries pins boot pinMem (written m₁ (fun i => (owned i).cell) count) := by
  intro owned count
  apply old.advance
  intro x hx
  exact afterSupplement_word rows m m₁ placed geom extra room image span A.next x (hx.below packet index)
    (frame ▸ hx.ne_field (k:=90) (by decide) (by decide)) reserved

/-- All words below the sparse exterior compressor’s three output banks survive its exact write image. -/
theorem afterSparse_word (l : SparseExterior.Layout) (owned : ℕ → SparseExterior.Owned) {m mt : Memory w}
    (image : readings mt=SparseExterior.written l owned (readings m) l.count)
    (floor x : ℕ) (low : x<floor) (room : floor ≤ l.compact ∧ floor ≤ l.tasks ∧ floor ≤ l.counts) : mt x=m x := by
  apply Fin.ext
  change readings mt x=readings m x
  rw [image]
  apply SparseExterior.written_preserve l owned (readings m) (i:=0) (Nat.zero_le l.count) x
  intro i _ _
  simp only [SparseExterior.Owned.Outside,SparseExterior.Owned.dest]
  exact ⟨Or.inl (by omega),by omega,by omega,by omega⟩

/-- The real sparse exterior compressor only writes inside the per-cell byte
banks, two high task columns and the per-cell counts. -/
theorem afterSparse (l : SparseExterior.Layout) (owned : ℕ → SparseExterior.Owned) {m mt : Memory w}
    (image : readings mt=SparseExterior.written l owned (readings m) l.count)
    (old : ReaderKept A entries pins boot pinMem m)
    (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (room : A.next ≤ l.compact ∧ A.next ≤ l.tasks ∧ A.next ≤ l.counts) : ReaderKept A entries pins boot pinMem mt := by
  apply old.advance
  intro x hx
  exact afterSparse_word l owned image A.next x (hx.below packet index) room

/-- The true typed argument writer and every private call retain each addressed word below the call directory. -/
theorem afterTypedCalls_word (l : TypedTaskBuilder.Layout) (oldTable : ℕ → ℕ) {tasks : ℕ → TypedBatch.Task}
    (ar : l.Arenas oldTable w tasks) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {m : Memory w}
    {s es t mf} (called : Runs pub mac callOwnedCells s (TypedBatch.written m tasks (l.before oldTable l.cells)) es t mf)
    (x : ℕ) (low : x<l.calls) : mf x=m x := by
  rw [CellDispatch.memory_after_owned_calls called]
  apply TypedBatch.preserve m tasks (i:=0) (Nat.zero_le _) x
  intro i _ hi
  exact TypedTaskBuilder.below l oldTable ar hi (by have := ar.calls; omega) (Or.inl low)

/-- Both the typed field packer and all possible private-call returns preserve
the lower words. This applies to the newly compressed exterior tasks as well. -/
theorem afterTypedCalls (l : TypedTaskBuilder.Layout) (oldTable : ℕ → ℕ) {tasks : ℕ → TypedBatch.Task}
    (ar : l.Arenas oldTable w tasks) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {m : Memory w}
    {s es t mf} (called : Runs pub mac callOwnedCells s (TypedBatch.written m tasks (l.before oldTable l.cells)) es t mf)
    (old : ReaderKept A entries pins boot pinMem m) (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (room : A.next ≤ l.calls) : ReaderKept A entries pins boot pinMem mf := by
  apply old.advance
  intro x hx
  exact afterTypedCalls_word l oldTable ar called x ((hx.below packet index).trans_le room)

end RoutingISA.ReaderKept

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockReports
section
/-! # The clock of an arbitrary native report choice

The report input is measured before its private choices. Its count fields
occupy the public geometry array, its original sidecar descriptions are
delivered by the real incoming bits, and each expanded occurrence uses a
distinct original power slot. These same quantities charge every returning
choice of count and use bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM DiagonalTallyCellReports BorderVNP.Cube.TeamRowClock
open private tapeOriginal from OAI.Fused.W0035
open private tape_map from OAI.Fused.B0374x0

private theorem bundleTicks_tape (l : ReportLayout) (a : ℕ → Bool) (p : ℕ) (bs : List ReportBundle)
    (q : LocalReportCursor) : bundleTicks l (tapeBundles a p bs) q=bundleTicks l bs q := by
  induction bs generalizing p q with
  | nil => rfl
  | cons b bs ih =>
    change 1+b.cost l q+bundleTicks l (tapeBundles a (p+b.useCount) bs) (q.advance b)=_
    rw [ih]
    rfl

private theorem bundleCursor_tape (a : ℕ → Bool) (p : ℕ) (bs : List ReportBundle) (q : ReportCursor) :
    (tapeBundles a p bs).foldl ReportCursor.afterBundle q=bs.foldl ReportCursor.afterBundle q := by
  induction bs generalizing p q with
  | nil => rfl
  | cons b bs ih => exact ih (p+b.useCount) (q.afterBundle b)

/-- Changing only the count and use bits leaves each native report loop's
instruction allowance unchanged, including its cursor for the next cell. -/
theorem cellTicks_tape {l : ReportLayout} (a : ℕ → Bool) (p : ℕ) (cs : List (ReportCell l)) (q : ReportCursor) :
    cellTicks (tapeCells a p cs) q=cellTicks cs q := by
  induction cs generalizing p q with
  | nil => rfl
  | cons c cs ih =>
    have after : (c.withTape a p).after q=c.after q := bundleCursor_tape ..
    have work : (c.withTape a p).work q=c.work q := by
      unfold ReportCell.work ReportCell.prefixCost
      simp only [ReportCell.bits_length,ReportCell.withTape_tailWidth]
      change _+(c.countFrame q).cost .count+bundleTicks l (tapeBundles a (p+l.gadgets*l.countWidth) c.bundles)
        (c.localStart q)+_+_ = _
      rw [bundleTicks_tape]
    simp only [tapeCells,cellTicks,work,after,ih]

/-- Every actual native report return fits the original report array's
instruction count, independent of the values read from its private tape. -/
theorem report_return_original {w description : ℕ} {l : ReportLayout} {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {s m} {cs : List (ReportCell l)} {q : ReportCursor}
    (seed : PreparedReportInput pub m cs q description) (x : Returns prepareCellReports pub mac s m) :
    traceCost x.val.1 ≤ prepareSetup.slots+cellTicks cs q+(writeFrame 32 60 61 35).slots := by
  let tape := (reportReturnEquiv seed mac s).symm x
  have bound := (reportReturnEquiv_spec seed mac s tape).2.1
  simpa only [tape,Equiv.apply_symm_apply,cellsOfTape,cellTicks_tape] using bound

/-- Charge the actual returning trace by the disjoint source description
bits, the true report-field capacities, and the individually indexed
original weighted uses. These source bounds hold before its tape is chosen. -/
theorem report_return_charge {A : Type} [Fintype A] {w C count p R H B X description : ℕ}
    {l : ReportLayout} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m}
    (owner : Fin C → ℕ) (team : ℕ) (order : Fin count ≃ {c : Fin C // owner c=team})
    (r : Fin C → ReportCell l) (recv : A → Fin C) (incoming : A → ℕ)
    (load : assignedSum (owner ∘ recv) team incoming ≤ X)
    (bundles : BitDelivery (fun j : (c : Fin C) × Fin (r c).bundles.length => j.1) (fun _ => description) recv incoming)
    (original : ((c : {c : Fin C // owner c=team}) × UsePositions (r c.val).bundles) ↪
      Diagonal.CellEntries.PowerSlot (Fin R) (Fin H) B)
    (publicCounts : count*(l.gadgets+l.gadgets*l.countWidth) ≤ 2^p) (positive : 1 ≤ description)
    (q : ReportCursor) :
    let cs := List.ofFn (fun i => r (order i).val)
    PreparedReportInput pub m cs q description → ∀ x : Returns prepareCellReports pub mac s m,
    traceCost x.val.1 ≤ 54+79*count+105*2^p+516*X+131*(R*(H*B)) := by
  intro cs seed x
  let a : ℕ → Bool := fun _ => false
  have sized := original_team_le (tapeCells a 0 cs) q l.headers (readings m) (seed.inputs a)
  simp only [teamOriginal,tape_map a (fun c => originalFields c.bundles) (fun _ _ => tapeOriginal ..) cs 0,
    tape_map a (fun c => c.bundles.length) (fun _ _ => tapeBundles_length ..) cs 0] at sized
  change teamOriginal cs*(l.fieldWidth+1) ≤ 2*(description+1)*(cs.map (fun c => c.bundles.length)).sum at sized
  have del := (bundles.ordinal_load (fun c => (r c).bundles.length) description owner team).trans load
  have reindex := report_sum owner team order r (fun c => c.bundles.length)
  change (cs.map (fun c => c.bundles.length)).sum=assignedSum owner team (fun c => (r c).bundles.length) at reindex
  rw [←reindex] at del
  have one := Nat.le_mul_of_pos_left (cs.map (fun c => c.bundles.length)).sum positive
  rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul] at sized
  have originals : teamOriginal cs*(l.fieldWidth+1) ≤ 4*X := by omega
  have corr := report_sum owner team order r (fun c => weightedCopies c.bundles)
  change teamWeighted cs=_ at corr
  have powers := corr.trans_le (owned_use_le owner team (fun c => (r c).bundles) original)
  have seen := reportReturnEquiv_clock seed mac s ((reportReturnEquiv seed mac s).symm x)
  simp only [Equiv.apply_symm_apply,show cs.length=count from List.length_ofFn] at seen
  have digits : (105*l.gadgets+16*(l.gadgets*l.countWidth))*count ≤ 105*2^p := by
    apply le_trans _ (Nat.mul_le_mul_left 105 publicCounts)
    calc
      _ ≤ (105*(l.gadgets+l.gadgets*l.countWidth))*count := Nat.mul_le_mul_right count (by omega)
      _ = _ := by ring
  nlinarith only [seen,originals,powers,digits]

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASparseReportSources
section
/-! # Actual sparse report sources and the native cell clock

The report emitter reads the ordered owned cells and the three argument writers
publish their compressed tasks in the private directory. Charging those two
visits together counts each scheduled delivery and original power slot in the
same cell order as the native writers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical Cube.TeamRowClock Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source
open CellPacketGeometry BorderVNP.FiniteEvaluator.OpenSuffix

private theorem originalInputs {w description : ℕ} {l : ReportLayout} {pub : Arg → Word w} {m}
    {cs : List (ReportCell l)} {q : ReportCursor} (seed : PreparedReportInput pub m cs q description) :
    cellInputs w description cs q l.headers (readings m) := by
  let original : ReportAssignments cs := ⟨cs,rfl⟩
  let tape := (reportAssignmentEquiv cs).symm original
  have same : cellsOfTape cs tape=cs := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply original)
  rw [←same]
  exact seed.inputs _

section Cells

variable {Site E I A P : Type} [Fintype A] [Fintype P] {w : ℕ}
    {a : CubeArena.Layout} {D : LengthDeclaration a.n a.header.d} {label : Fin a.cells → Label (a.n+1) a.header.d}
    {recv : A → Fin a.cells} {incoming : A → ℕ} {pub : Arg → Word w}

set_option quotPrecheck false

/-- Read a cell's owner word at its selected product label. -/
def scheduledCellOwner (a : CubeArena.Layout) (D : LengthDeclaration a.n a.header.d)
    (label : Fin a.cells → Label (a.n+1) a.header.d) (assigned : ℕ → ℕ) (c : Fin a.cells) :=
  assigned (a.ownerBase+(label c D.1).val)

/-- Physical source data for the sparse writer and report emitter on a single
native path. The exterior spans refer to the real fragment emitter's stream,
and the ordinal in the sparse and typed task rows is the builder's global cell. -/
structure SparseReportSources (Site E I P : Type) [Fintype P] {A : Type}
    (a : CubeArena.Layout) (D : LengthDeclaration a.n a.header.d) (label : Fin a.cells → Label (a.n+1) a.header.d)
    (recv : A → Fin a.cells) (incoming : A → ℕ) (assigned : ℕ → ℕ) (team description p d R H B : ℕ)
    {pub : Arg → Word w} {m : Memory w} (src : SparseCallInput pub m)
    (f : FragmentRows.Layout) (bank : ℕ → ℕ) (l : CellControlRows.Layout) (mem : ℕ → ℕ) where
  /-- Dimension of the sewn network. -/
  z : ℕ
  /-- Number of Boolean lanes in each sewn exterior block. -/
  bits : P → ℕ
  /-- Sewn network for the sampled public history. -/
  network : Network z P bits
  /-- Receiving cell for every attained site. -/
  host : network.Site → Fin a.cells
  /-- Capacity of the numbered sewn edge directory. -/
  ne : ℕ
  /-- Capacity of the exterior port directory. -/
  np : ℕ
  /-- Number of crossing cables in the attained network. -/
  nc : ℕ
  /-- Sewn edge ordinal used by the fragment emitter. -/
  edgeID : network.Edge ↪ Fin ne
  /-- Physical port ordinal used by the fragment emitter. -/
  portID : P ↪ Fin np
  /-- The selected order of crossing cables. -/
  order : network.CrossingEdge host ≃ Fin nc
  cables : CableRows network host edgeID portID f.host bank
  /-- Physical cell and width of each transmitted directory row. -/
  installed : RowLocations ((List.range f.count).map (f.row bank)) (Fin.val : Fin a.cells → ℕ) recv incoming
  capacity : ∀ pair, load (cablePair order (crossSrc network host) (crossDst network host) label)
    (crossWidth network host ∘ order.symm) pair ≤ a.header.blocks*(a.h*a.b)
  /-- Sparse call task indexed by global cell. -/
  cells : ℕ → SparseExterior.Owned
  /-- Original opaque sources and public geometry of each cell. -/
  places : ℕ → Placed Site
  /-- Position of the geometry suffix in the task packet. -/
  geometry : ℕ → ℕ
  /-- Native source-weight bindings appended to the directory. -/
  extra : ℕ → List Record
  cellCount : l.cells=a.cells
  teamID : l.team=team
  count : src.count=l.before mem l.cells
  sparseCount : src.layout.count=l.before mem l.cells
  /-- Supplied bit at each addressed receiving slot. -/
  data : ℕ → ℕ → Bool
  spans : ∀ c : Fin a.cells, scheduledCellOwner a D label assigned c=team → (cells c.val).field.spans=Diagonal.ExternalSew.Fragments.spans (f.stream bank) data c.val
  ordered : ∀ c : Fin a.cells, scheduledCellOwner a D label assigned c=team → SparseExterior.Ordered (cells c.val).field.width 0 (cells c.val).field.spans
  width : ∀ c : Fin a.cells, scheduledCellOwner a D label assigned c=team → (cells c.val).field.width<2^w
  /-- Size of the static site rectangle. -/
  sites : ℕ
  /-- Live public geometry template for the attained history. -/
  template : LiveWords.Template E I Site sites (a.cells+1)
  /-- Cell field of each native site row. -/
  site : Fin sites → Fin (a.cells+1)
  /-- Value of a public expression in the current geometry branch. -/
  arg : E → ℕ
  /-- Values of the sparse fields in each static site row. -/
  fields : Fin sites → I → ℕ
  shape : TypedBatch.SourceFootprint (fun c => places c.val) (template.directory site arg fields)
  publicRoom : (a.cells+1)+template.atoms.length+(a.cells+1) ≤ 2^p
  descriptorRoom : (a.cells+1)+(Schema.coords template.chunkLabels.length).length+(a.cells+1) ≤ 2^d
  /-- Native width and cell-header layout of the report scanner. -/
  layout : ReportLayout
  /-- Proposed counts and individual uses indexed by global cell. -/
  reports : Fin a.cells → ReportCell layout
  /-- Local cursor for constructing the source-weight bindings. -/
  cursor : Fin a.cells → LocalReportCursor
  /-- Address of the first bundle header in each cell. -/
  bundleBase : Fin a.cells → ℕ
  /-- Actual RAM words used to authenticate original bundle records. -/
  memory : Fin a.cells → ℕ → ℕ
  reportCount : ∀ c : Fin a.cells, (places c.val).reports.length=layout.gadgets
  digits : ∀ c : Fin a.cells, ∀ v ∈ (places c.val).reports, v.length=layout.countWidth
  tails : ∀ c : Fin a.cells, scheduledCellOwner a D label assigned c=team → (cells c.val).field.tail.length=(reports c).tailWidth
  /-- Disjoint delivered bit positions for the original opaque boxes. -/
  hidden : BitDelivery (fun j : (c : Fin a.cells) × Fin ((places c.val).boxes.filterMap Sum.getRight?).length => j.1)
    (fun _ => description) recv incoming
  /-- Disjoint delivered bit positions for the original bundle descriptions. -/
  bundles : BitDelivery (fun j : (c : Fin a.cells) × Fin (reports c).bundles.length => j.1)
    (fun _ => description) recv incoming
  frameCount : (CellDispatch.Frame.ofMemory pub src.compressed).count=a.cells
  body : ∀ c < l.cells, l.owner mem c=l.team → ∀ j, (places c).headerWidth+(boxBody ((places c).factors j)).length ≤ description
  owners : ∀ c : Fin a.cells, l.owner mem c.val=scheduledCellOwner a D label assigned c
  binding : ∀ c, scheduledCellOwner a D label assigned c=team → extra c.val=bindingRows (reports c).bundles (cursor c)
  bundleInput : ∀ c, scheduledCellOwner a D label assigned c=team → bundleInputs w layout description (reports c).bundles (cursor c) (bundleBase c) (memory c)
  /-- Original team, parameter and binary place of every issued use position. -/
  original : ((c : {c : Fin a.cells // scheduledCellOwner a D label assigned c=team}) × UsePositions (reports c.val).bundles) ↪
    Diagonal.CellEntries.PowerSlot (Fin R) (Fin H) B
  sparseRows : src.owned=fun i => cells (TypedTaskBuilder.globalCell l.toLayout mem i)
  typedRows : src.tasks=fun i => (SparseExterior.supplementalRow l mem src.layout cells places geometry extra i).typed

variable {assigned orig : ℕ → ℕ} {r description p d R H B : ℕ} {team : Fin (r+1)}
    {m : Memory w} {src : SparseCallInput pub m} {f : FragmentRows.Layout} {bank : ℕ → ℕ}
    {l : CellControlRows.Layout} {mem : ℕ → ℕ}
    (S : SparseReportSources Site E I P a D label recv incoming assigned team.val description p d R H B src f bank l mem)

local notation "weights" => LocalRow.weightLayout a (pub 0).val D.1.val
local notation "teams" => LocalRow.teamLayout a r

omit [Fintype A] in
/-- Charge each visited real cell to the full public sort and descriptor sort,
including the sentinel position allocated in both physical tables. -/
theorem SparseReportSources.geometryCounts (owner : Fin a.cells → ℕ) (u : ℕ) :
    assignedSum owner u (fun c => ((S.places c.val).parts.flatMap Part.publicBuffer).length) ≤ 2^p ∧
      assignedSum owner u (fun c => (S.places c.val).boxes.length+6) ≤ 2^d :=
  TypedBatch.real_geometry_counts_of_footprint S.template S.site S.arg S.fields S.places S.shape S.publicRoom S.descriptorRoom owner u

include S in
omit [Fintype A] in
/-- The physical public sort reserves both boundaries of each allocated cell. -/
theorem SparseReportSources.cellFit : a.cells≤2^p := by
  have fit := S.publicRoom
  omega

/-- The report rows in the same compact order as the sparse and typed arguments. -/
noncomputable def SparseReportSources.reportRows :=
  List.ofFn fun i => S.reports (SparseExterior.programOrder l mem (scheduledCellOwner a D label assigned) team.val S.cellCount S.teamID S.owners i).val

/-- Charge the native compressed initializer, its probes and the original
report loops from the shared schedule, public geometry and delivered site records. -/
theorem SparseReportSources.charge {X : ℕ} (schedule : GroupWeights.ScheduleResult weights teams orig assigned)
    (image : GroupWeights.PhysicalImage weights orig a.header.blocks a.b a.K a.h D label recv incoming)
    (hw : 0<w) (positive : 1 ≤ description) (pass : (TeamBudget.Layout.mk (r+1) X a.teamTotals).Passes assigned)
    {reportMem : Memory w} {q : ReportCursor} (seed : PreparedReportInput pub reportMem S.reportRows q description)
    (final : Memory w) :
    sparseCallTicks src.layout src.owned src.tasks (CellDispatch.Frame.ofMemory pub src.compressed) final src.count+
      (prepareSetup.slots+cellTicks S.reportRows q+(writeFrame 32 60 61 35).slots) ≤ cellWork w (2^p+2^d) (R*(H*B)) X := by
  have stored (i : ℕ) (hi : i<l.before mem l.cells) :
      (SparseExterior.supplementalRow l mem src.layout S.cells S.places S.geometry S.extra i).typed.cell.Stored src.compressed := by
    have st := (src.typed.stored i (S.count ▸ hi)).2
    rwa [S.typedRows] at st
  have localLoad := ((TeamBudget.Layout.mk (r+1) X a.teamTotals).passes_iff_rational assigned).mp pass |>.1 team.val team.isLt
  rw [S.sparseRows,S.typedRows,S.count]
  exact SparseExterior.programCharge_le schedule image team X w description hw positive localLoad
    S.network S.host S.edgeID S.portID S.order f.host bank (fun c => bank (f.supplied+c)) ((List.range f.count).map (f.row bank))
    S.data S.cables S.installed S.capacity l mem src.layout S.cells S.places S.geometry S.extra S.cellCount S.teamID S.sparseCount
    S.spans S.ordered S.width S.template S.site S.arg S.fields S.shape p d S.publicRoom S.descriptorRoom S.layout S.reports
    S.cursor S.bundleBase S.memory S.reportCount S.digits S.tails S.hidden S.bundles pub src.compressed final S.frameCount stored
    S.body R H B q S.layout.headers (readings reportMem) S.owners S.binding S.bundleInput S.original (originalInputs seed)

end Cells

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockInputVisits
section
/-! # The signed input window at its actual native returns

The report emitter reads the ordered owned cells and the three argument writers
publish their compressed tasks in the private directory. Charging those two
visits together counts each scheduled delivery and original power slot in the
same cell order as the native writers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical Cube.TeamRowClock Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source
open CellPacketGeometry BorderVNP.FiniteEvaluator.OpenSuffix

private theorem inputTicks_le {c o k r a probes fixed cables cableBound cube bundles bundleCells controlCells global
    bundleSetup controlSetup controlStep controlFinish taskSetup taskStep fr desc sparse reports cells : ℕ}
    (constant : c ≤ fixed)
    (control : o+k ≤ 82*cables+cube+(bundleSetup+16*bundleCells+30*bundles+1)+
      (controlSetup+controlCells*controlStep+1+controlFinish))
    (report : r ≤ reports) (args : a+probes ≤ fr+(taskSetup+controlCells*taskStep+2)+sparse)
    (fragment : fr ≤ 32*desc) (cell : sparse+reports ≤ cells)
    (cableFit : cables ≤ cableBound) (bundleFit : bundleCells ≤ global) (controlFit : controlCells=global) :
    c+(o+(k+(r+a)))+probes ≤ fixed+(bundleSetup+16*global+30*bundles+1+
      (controlSetup+global*controlStep+1+controlFinish+(taskSetup+global*taskStep+2)))+32*desc+
      (82*cableBound+cube)+cells := by
  subst global
  omega

section Inputs

variable {Site E I A P : Type} [Fintype A] [Fintype P] {w r X width p d R H B description : ℕ}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {a : CubeArena.Layout} {orig assigned : ℕ → ℕ} {D : LengthDeclaration a.n a.header.d} {team : Fin (r+1)}
    {label : Fin a.cells → Label (a.n+1) a.header.d} {recv : A → Fin a.cells} {incoming : A → ℕ}

set_option quotPrecheck false

local notation "head" => (pub 0).val
local notation "weights" => LocalRow.weightLayout a head D.1.val
local notation "teams" => LocalRow.teamLayout a r
local notation "owner" => (fun z : Fin a.header.d => assigned (a.ownerBase+z.val))
local notation "owned" => TeamRows.ownedGroups a.n a.b a.h a.K a.s

/-- The five successive native returns following the completed routing passes. -/
abbrev InputVisits (id : TableEntry a.n a.b a.h a.K a.s → ℕ) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :=
  Σ c : Returns (CubeConstants.install id) pub mac s m,
  Σ o : Returns owned pub mac c.val.2.1 c.val.2.2,
  Σ d : Returns SignedPrep.controls pub mac o.val.2.1 o.val.2.2,
  Σ r : Returns prepareCellReports pub mac d.val.2.1 d.val.2.2,
    Returns SignedPrep.arguments pub mac r.val.2.1 r.val.2.2

/-- The physical data and charge at the named input cuts. Naming the family
allows transport from the inverse of the seven-stage execution to an explicit
visited tuple without reindexing individual memory-dependent arrays. -/
def InputVisitCost (id : TableEntry a.n a.b a.h a.K a.s → ℕ)
    (desc : LabelIndex.Layout) (before : ℕ → ℕ) (z axes : ℕ)
    {s m} (x : Returns (signedInputs id owned) pub mac s m)
    (v : InputVisits (a:=a) id pub mac s m) : Prop :=
    let constantsMem := v.1.val.2.2
    let ownedMem := v.2.1.val.2.2
    let reportMem := v.2.2.1.val.2.2
    let argumentMem := v.2.2.2.1.val.2.2
    let args := (argumentVisitsEquiv pub mac v.2.2.2.1.val.2.1 argumentMem).symm v.2.2.2.2
    let host := HostScatter.Layout.fromFrame head (readings ownedMem)
    let pad := Padding.Layout.fromFrame head (readings ownedMem)
    a.ScannerWords head team.val D.1.val owner (readings pub) (readings constantsMem) D.2 →
    LocalReceived a head team.val D owner constantsMem →
    ∀ used : ℕ → ℕ, Padding.TailHeader D.1 owner (Function.Embedding.refl ℕ) team.val pad (readings ownedMem) used
      a.header.blocks a.b a.h a.K a.s →
    host.team=team.val → host.ScheduledCables (readings ownedMem) (a.header.blocks*(a.h*a.b)) D.1 owner →
    host.count ≤ desc.cableCount →
    ∀ L : BorderVNP.FiniteEvaluator.OpenSuffix.Inputs, Ready L head (readings ownedMem) w → L.bundles.cells ≤ a.cells →
    ∀ fr : FragmentDirectoryInput pub argumentMem, fr.layout.host.count ≤ desc.cableCount →
    fr.layout.count ≤ desc.deliveryCount → fr.layout.cells ≤ desc.cells →
    L.control.toLayout.Fields (readings args.1.val.2.2) → L.control.toLayout.Room (readings args.1.val.2.2) w →
    ∀ (src : SparseCallInput pub args.2.1.val.2.2)
      (S : SparseReportSources Site E I P a D label recv incoming assigned team.val description p d R H B
        src fr.layout (readings argumentMem) L.control (readings args.1.val.2.2))
      (q : ReportCursor), PreparedReportInput pub reportMem S.reportRows q description →
      traceCost x.val.1+privateDirectoryTicks pub x.val.2.2 ≤
        (CubeConstants.install id).slots+argumentDirectory a.cells L.bundles.bundles+32*descriptorTicks desc before z axes weights teams+
        (82*desc.cableCount+cubeCoefficient a.n a.b a.h a.K a.s width*(a.alphabet^2+X+1))+cellWork w (2^p+2^d) (R*(H*B)) X

set_option maxHeartbeats 2000000 in
/-- Charge every returning signed input and all private argument probes in its
actual final directory. All layout and delivery conditions refer to the native
cut memories of this return. The next private call may still reject. -/
theorem signedInputs_source_charge (id : TableEntry a.n a.b a.h a.K a.s → ℕ)
    (copies : 1 ≤ a.K) (room : a.ReplayRoom w head)
    (schedule : GroupWeights.ScheduleResult weights teams orig assigned)
    (image : GroupWeights.PhysicalImage weights orig a.header.blocks a.b a.K a.h D label recv incoming)
    (positive : 0<a.h*a.b) (alphabet : 0<a.header.d)
    (pass : (TeamBudget.Layout.mk (r+1) X a.teamTotals).Passes assigned)
    (hw : 0<w) (descPositive : 1 ≤ description)
    (desc : LabelIndex.Layout) (before : ℕ → ℕ) (z axes : ℕ)
    {s m} (x : Returns (signedInputs id owned) pub mac s m) :
    InputVisitCost (Site:=Site) (E:=E) (I:=I) (A:=A) (P:=P) (team:=team) (X:=X) (width:=width)
      (p:=p) (d:=d) (R:=R) (H:=H) (B:=B) (description:=description) (label:=label) (recv:=recv)
      (incoming:=incoming) (assigned:=assigned) (D:=D) id desc before z axes x
      ((SignedPrep.inputVisitsEquiv id pub mac owned s m).symm x) := by
  let v := (SignedPrep.inputVisitsEquiv id pub mac owned s m).symm x
  unfold InputVisitCost
  intro constantsMem ownedMem reportMem argumentMem args host pad words views used tails teamID cables hostCount
    L ready bundleCount fr frCables frRows frCells builderFields builderRoom src S q seed
  have constant := constants_charge id v.1.property
  have control := (ownedControls_charge (width:=width) copies room words views schedule image positive alphabet pass used
    tails teamID cables L ready v.2.1.property v.2.2.1.property).1
  have report := report_return_original seed v.2.2.2.1
  have argCost := arguments_source_charge v.2.2.2.2 fr L.control.toLayout ready.controlBase.symm builderFields builderRoom src
  have fragment := fragmentDirectory_le fr.layout (readings argumentMem) desc before z axes weights teams frCables frRows frCells
  have cell := S.charge schedule image hw descPositive pass seed v.2.2.2.2.val.2.2
  have vals := SignedPrep.inputVisitsEquiv_val id pub mac owned v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2
  change (SignedPrep.inputVisitsEquiv id pub mac owned s m v).val=_ at vals
  rw [show SignedPrep.inputVisitsEquiv id pub mac owned s m v=x from Equiv.apply_symm_apply ..] at vals
  rw [vals]
  simp only [Transmission.cost_append]
  exact inputTicks_le constant control report argCost fragment cell hostCount bundleCount S.cellCount

end Inputs

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSupportedPostSources
section
/-! # Charged subtotal records in the positive branch's actual compact task order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical Cube.TeamRowClock Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source
open CellPacketGeometry BorderVNP.FiniteEvaluator.OpenSuffix

variable {Site E I A P : Type} [Fintype P] {w : ℕ}
    {a : CubeArena.Layout} {D : LengthDeclaration a.n a.header.d} {label : Fin a.cells → Label (a.n+1) a.header.d}
    {recv : A → Fin a.cells} {incoming : A → ℕ} {pub : Arg → Word w}
    {assigned : ℕ → ℕ} {r description p d R H B : ℕ} {team : Fin (r+1)}
    {m : Memory w} {src : SparseCallInput pub m} {f : FragmentRows.Layout} {bank : ℕ → ℕ}
    {l : CellControlRows.Layout} {mem : ℕ → ℕ}
    (S : SparseReportSources Site E I P a D label recv incoming assigned team.val description p d R H B src f bank l mem)

/-- The two tally scans use the published count fields and the original
power slots owned by this team, on its native compact report array. -/
theorem SparseReportSources.finish_sizes :
    S.reportRows.length*(S.layout.gadgets+S.layout.gadgets*S.layout.countWidth) ≤ 2^p+2^d ∧
      teamWeighted S.reportRows ≤ R*(H*B) := by
  let owner := scheduledCellOwner a D label assigned
  let order := SparseExterior.programOrder l mem owner team.val S.cellCount S.teamID S.owners
  have loads := S.geometryCounts owner team.val
  have count := count_public_capacity owner team.val order S.layout (fun c => S.places c.val) S.reportCount S.digits loads.1
  have size : S.reportRows.length=l.before mem l.cells := List.length_ofFn
  have cost := owned_use_le owner team.val (fun c => (S.reports c).bundles) S.original
  have total := report_sum owner team.val order S.reports (fun c => weightedCopies c.bundles)
  change teamWeighted S.reportRows = _ at total
  exact ⟨size ▸ count.trans (Nat.le_add_right ..),total.trans_le cost⟩

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEnrichedKernelPins
section
/-! # Reindexing a physical stage's occupied rows and histogram wires for the named history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.NamedKernel

open Crossing Cover Cover.Frame Cover.AddressCircuit Epoch Packing Shortening Shortening.Adaptive
open Shortening.PublicRelative Shortening.PublicSegments Shortening.PreparedBins Shortening.StaticRows Physical
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

/-- The occupied cable directory and the raw table stored at one layer. -/
noncomputable abbrev Pins {D : ℕ} (S : Finset (HyperbolicHost (Cube D))) (l V E w : ℕ) :=
  Fin E ⊕ Raw (ProductSlots (Fintype.card (Cube D)) l ⊕ ↥S) V E w w

/-- Express the same native row pin using its schedule's level, catalog and rectangle sizes. -/
def outputPin {D V E V' E' l l' w : ℕ} {S S' : Finset (HyperbolicHost (Cube D))}
    (hl : l'=l) (hs : S'=S) (hv : V'=V) (he : E'=E) : Pins S' l' V' E' w → Pins S l V E w := by
  cases hl; cases hs; cases hv; cases he
  exact id

/-- Store the literal site and cable numbers in the equal schedule rectangle. -/
def directoryAt {D V E V' E' lev : ℕ} {K : Type*} {P : Type} {bits : P → ℕ}
    {pack : PlacedPack D P bits K (Cube D) lev} (hv : V'=V) (he : E'=E) (dir : Directory pack V E) :
    Directory pack V' E' := by cases hv; cases he; exact dir

/-- The numeric public site address is preserved by a rectangle cast. -/
theorem directoryAt_site {D V E V' E' lev : ℕ} {K : Type*} {P : Type} {bits : P → ℕ}
    {pack : PlacedPack D P bits K (Cube D) lev} (hv : V'=V) (he : E'=E) (dir : Directory pack V E)
    (v : pack.pack.layout.Site) : ((directoryAt hv he dir).sites v).val = (dir.sites v).val := by
  cases hv; cases he; rfl

/-- Reindexing to the scheduled dimensions retains every numerical cable row. -/
theorem directoryAt_cable {D V E V' E' lev : ℕ} {K : Type*} {P : Type} {bits : P → ℕ}
    {pack : PlacedPack D P bits K (Cube D) lev} (hv : V'=V) (he : E'=E) (dir : Directory pack V E)
    (z : pack.pack.layout.Edge) : ((directoryAt hv he dir).cables z).val = (dir.cables z).val := by
  cases hv; cases he; rfl

/-- Dense save reads the same physical row data after the source path's
depth, catalog and rectangle equalities. -/
theorem directoryAt_reads {D V E V' E' lev l w : ℕ} {K : Type*} {P : Type} {bits : P → ℕ}
    {S S' : Finset (HyperbolicHost (Cube D))} {pack : PlacedPack D P bits K (Cube D) lev}
    (hl : lev+1=l) (hs : S'=S) (hv : V'=V) (he : E'=E) (dir : Directory pack V E)
    (y : Pins S l V E w → Bool) (h : dir.dense.Reads S (segmentField (factorEnum D) S hl) y) :
    (directoryAt hv he dir).dense.Reads S' (segmentField (factorEnum D) S' rfl)
      (y ∘ outputPin hl hs hv he) := by
  cases hl; cases hs; cases hv; cases he
  exact h

variable {X Y G T T' : Type} [Fintype X] [Fintype Y] [Fintype G] [Fintype T] [Fintype T']

/-- Relabel the physical guesses and stored rows by their scheduled public
pins. The selected physical computation and guard share their original gates. -/
noncomputable def scheduled (f : Frame (X ⊕ Y) (T ⊕ Unit)) (guess : Y → G) (out : T' → T) :
    Frame (X ⊕ G) (T' ⊕ Unit) :=
  (f.subst (Frame.initial (Sum.map id guess))).select (Sum.map out id)

/-- The complete literal native gate count is preserved. -/
theorem scheduled_size (f : Frame (X ⊕ Y) (T ⊕ Unit)) (guess : Y → G) (out : T' → T) :
    (scheduled f guess out).size = f.size := by simp [scheduled]

/-- A scheduled assignment is read at the native histogram word coordinates. -/
theorem scheduled_eval (f : Frame (X ⊕ Y) (T ⊕ Unit)) (guess : Y → G) (out : T' → T)
    (x : X → Bool) (g : G → Bool) :
    (scheduled f guess out).eval (Sum.elim x g) = (f.eval (Sum.elim x (g ∘ guess))) ∘ Sum.map out id := by
  have hread : (Frame.initial (Sum.map (id : X → X) guess)).eval (Sum.elim x g) = Sum.elim x (g ∘ guess) := by
    funext j
    cases j <;> simp
  funext j
  simp only [scheduled,Frame.select_eval,Frame.subst_eval,hread,Function.comp_apply]

variable {D m b k : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {e : PaidIdentity K D m} {B : Fin b → Type} [∀ i, Fintype (B i)] {lev w : ℕ → ℕ}

omit [NeZero D] [∀ i, Fintype (B i)] in
/-- Native count bits use the same index and physical seed as the history codec. -/
theorem fields_at_pin (i : Fin b) (g : Pin (Cube D) B lev e.count w i.val → Bool)
    (a : Seed (Cube D) B lev i) (t : Fin e.count) (j : Fin (w i.val)) :
    (g ∘ pinEquiv (e := e) w i) (a,t,j) = fields (e := e) w i g a t j := rfl

/-- The actual histogram encoded through scheduled pins pulls back to the
very word emitted by the physical branch encoder. -/
theorem word_at_pin (i : Fin b) {child : Fin k → PlacedPack D P bits K (Cube D) (lev i.val)}
    (s : Stage m (B i) (lev (i.val+1)) child) (room : ∀ a, s.matched a < 2^(w i.val)) (hist : s.Index e) :
    let g := (fields (B := B) (I := Cube D) (depth := lev) (e := e) w i).symm
      ((BankCircuit.branches e s.matched room).symm hist).val
    g ∘ pinEquiv (e := e) w i = NamedReceipt.word s room hist := by
  intro g
  funext ⟨a,t,j⟩
  rw [fields_at_pin]
  exact congrFun (congrFun (congrFun ((fields (e := e) w i).apply_symm_apply _) a) t) j

end PackedHistoryCircuit.Normalized.NamedKernel

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicNamedOperands
section
/-! # Installing the selected numerical population and geometry on the same named child states -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.NamedReceipt

open Cover Cover.Frame Cover.AddressCircuit Crossing Packing Shortening StaticRows CombiningStep
open Epoch Catalog PreparedBins PublicDenseReceipt PublicSegments PublicParallel PublicDirectory
open PublicRelative ParseBatchSort BankCircuit VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)
    {lev d k V E seeds w : ℕ} {Data P : Type} [Fintype Data] {bits : P → ℕ} {Extra : Type*}

set_option maxHeartbeats 1500000 in
/-- Choose the certified stage at one fixed array of named inputs. The returned
flag and next directory work for all guesses at those very inputs, and each saved
state uses the actual output words. The closure and stage receipts refer to this
same chosen crossing, with the sparse row IDs of the actual child states. -/
theorem install_operands_at_named (hm : 0 < m) (level : lev+1=d+2*src.word) (hk : 0<k)
    (seed : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds)
    (child : Fin k → Child (src := src) (P := P) (bits := bits) (Data := Data)
      (lev := lev) (V := V) (E := E) (w := w) (Extra := Extra))
    (O : Operands (Fin k × (Fin E ⊕ Raw Data V E w w)) (Seed src.bins lev) D (k*E) w)
    (f : Frame ((Fin k × (Fin E ⊕ Raw Data V E w w)) ⊕ Words (PublicDenseReceipt.Seed src.bins lev) e.count w)
      (PublicDenseReceipt.Result src.bins e d src.word k V E seeds w))
    (read : OperandNodeReads src O level hk seed (fun i => (child i).placed) (fun i => (child i).names.sites)
      (fun i => (child i).names.cables) (fun i => (child i).names.dummy) (fun z => (child z.1).words z.2) f)
    (W : ℕ) (widths : ∀ i, (∑ z, (child i).placed.pack.layout.width z) ≤ W) (fits : k*W < 2^w) :
    let input := fun i => (child i).placed
    let oldWords := fun z : Fin k × (Fin E ⊕ Raw Data V E w w) => (child z.1).words z.2
    let slot := parallelName (fun i => (child i).names.cables)
    ∃ (sel : src.SelectionAt (d := lev) rfl input hk) (stage : Stage m src.bins.Bin lev input)
      (names : ∀ hist : stage.Index e, Directory (stage.result e hist)
        (siteCapacity e (k*V) seeds) (edgeCapacity e (k*E) seeds)),
      src.ReceiptAt rfl input hk sel ⟨k*E,slot⟩ stage ∧
      (∀ hist, (names hist).sites = siteRows e stage.input (parallelName fun i => (child i).names.sites)
        ((seedLevel level).trans seed).toEmbedding) ∧
      (∀ hist z, ((names hist).cables z).val = stage.cableNumber e ((seedLevel level).trans seed).toEmbedding hist z) ∧
      O.OnStage e stage (parallelName fun i => (child i).names.sites) slot ((seedLevel level).trans seed) oldWords ∧
      ∃ room : ∀ a, stage.matched a < 2^w,
        (∀ z, f.eval (Sum.elim oldWords z) (.inr ()) = true ↔ Accepted e stage.matched (fun a t j => z (a,t,j))) ∧
        ∀ hist : stage.Index e,
          let dir := names hist
          let bits' := f.eval (Sum.elim oldWords (word stage room hist)) ∘ Sum.inl
          dir.dense.Reads (src.bins.successorSites src.word e)
            (segmentField (factorEnum D) (src.bins.successorSites src.word e) level) bits' ∧
          PlacedAt (src.bins.successorSites src.word e) h ((stage.result e hist).dense dir.cables) := by
  intro input oldWords slot
  obtain ⟨L,ω,g,dev,⟨R⟩,operands,run⟩ := read
  let stage := src.bins.densePlacedStep input L ω slot g
  let id := (seedLevel level).trans seed
  let dummy := nextDummy e (Normalized.raw input) slot (parallelDummy fun i => (child i).names.dummy) id
  let dir := stage.directory e (parallelName fun i => (child i).names.sites) id.toEmbedding dummy
  let sel : src.Selection input hk := ⟨L,ω,dev⟩
  let room := room_of_total stage hm W widths fits
  refine ⟨sel,stage,dir,⟨R⟩,fun _ => rfl,fun _ _ => rfl,operands,room,fun z => (run z).1,?_⟩
  intro hist
  exact ⟨(run (word stage room hist)).2 hist (word_value stage room hist),
    (R.closure hist).dense (dir hist).cables⟩

end PackedHistoryCircuit.Normalized.NamedReceipt

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEnrichedNode
section
/-!
# Scheduled named-state form of the actual selected combining circuit

The occupied site/cable input and the output use the depth and catalog of
their own schedule level. Equality of public depths and rectangle dimensions
identifies the literal serializer rows. The physical guard and the saved
directory refer to the stage selected from the exact assigned child bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourceTemplate

open Crossing Cover Cover.Frame Cover.AddressCircuit Epoch Hecke Packing Shortening Shortening.Adaptive
open Shortening.PublicRelative Shortening.PublicSegments Shortening.PublicDenseReceipt Shortening.PublicParallel
open Shortening.PreparedBins Shortening.StaticRows BankCircuit NamedKernel
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

universe u v
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)
    {P : Type} {bits : P → ℕ}

/-- A single exact physical stage on canonical named state pins at arbitrary
scheduled levels. All child arrays and directories are supplied literally. -/
def NodeRun {old lev k V E V' E' w : ℕ} (hold : old = lev+2*src.word)
    (hk : 0 < k) (S' : Finset (HyperbolicHost (Cube D))) (widthCap : ℕ)
    (f : Frame ((Fin k × Pins S (old+1) V E w) ⊕ Words (Seed src.bins lev) e.count w)
      (Pins S' (lev+1) V' E' w ⊕ Unit)) : Prop :=
  ∃ seeds : ℕ, ∃ seed : Seed src.bins lev ≃ Fin seeds,
  ∃ O : Operands (Fin k × Pins S (old+1) V E w) (Seed src.bins lev) D (k*E) w,
    O.keyBits = operandBits D src.bins.Bin lev ∧ O.frame.size ≤ f.size ∧
  ∀ {Extra : Type v} (child : Fin k → NamedState D P bits K old V E (Pins S (old+1) V E w) Extra),
    (∀ i, Catalog.PlacedAt S h (child i).placed) →
    (∀ i, (child i).names.Reads S (segmentField (factorEnum D) S rfl) (child i).words) →
    (∀ i, (∑ a, (child i).placed.pack.layout.width a) ≤ widthCap) →
    let input := fun i => (child i).placed
    let oldWords := fun z : Fin k × Pins S (old+1) V E w => (child z.1).words z.2
    let before : CableSlots (raw input) := ⟨k*E,parallelName fun i => (child i).names.cables⟩
    ∃ (sel : src.SelectionAt hold input hk) (s : Stage m src.bins.Bin lev input)
      (dir : ∀ hist : s.Index e, Directory (s.result e hist) V' E'),
      src.ReceiptAt hold input hk sel before s ∧
      (∀ hist v,
        ((dir hist).sites v).val = (siteRows e s.input (parallelName fun i => (child i).names.sites) seed.toEmbedding v).val) ∧
      (∀ hist z, ((dir hist).cables z).val = s.cableNumber e seed.toEmbedding hist z) ∧
      O.OnStage e s (parallelName fun i => (child i).names.sites) before.number seed oldWords ∧
      ∃ room : ∀ a, s.matched a < 2^w,
      (∀ z, f.eval (Sum.elim oldWords z) (.inr ()) = true ↔ Accepted e s.matched (fun a t j => z (a,t,j))) ∧
      ∀ hist : s.Index e, (dir hist).dense.Reads S' (segmentField (factorEnum D) S' rfl)
        (f.eval (Sum.elim oldWords (NamedReceipt.word s room hist)) ∘ Sum.inl)

/-- Install the actual compiled receipt on canonical named pins. It uses the
native stage's exact number of gates and accepts exactly the same word tuples. -/
theorem node_from_native {lev d k V E seeds w widthCap : ℕ} (hm : 0 < m) (hk : 0 < k)
    (level : lev+1=d+2*src.word) (seed : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds)
    {S' : Finset (HyperbolicHost (Cube D))} (hs : S'=src.bins.successorSites src.word e)
    {V' E' : ℕ} (hv : V'=siteCapacity e (k*V) seeds) (he : E'=edgeCapacity e (k*E) seeds)
    (fits : k*widthCap < 2^w)
    (f : Frame ((Fin k × Pins S (lev+2*src.word+1) V E w) ⊕ Words (Seed src.bins lev) e.count w)
      (PublicDenseReceipt.Result src.bins e d src.word k V E seeds w))
    (O : Operands (Fin k × Pins S (lev+2*src.word+1) V E w) (Seed src.bins lev) D (k*E) w)
    (keySize : O.keyBits = operandBits D src.bins.Bin lev) (work : O.frame.size ≤ f.size)
    (native : ∀ {Extra : Type v} (child : Fin k → NamedState D P bits K (lev+2*src.word) V E
        (Pins S (lev+2*src.word+1) V E w) Extra), (∀ i, Catalog.PlacedAt S h (child i).placed) →
      (∀ i, (child i).names.Reads S (segmentField (factorEnum D) S rfl) (child i).words) →
      (∀ i, (∑ a, (child i).placed.pack.layout.width a) ≤ widthCap) →
      OperandNodeReads src O level hk seed (fun i => (child i).placed) (fun i => (child i).names.sites)
        (fun i => (child i).names.cables) (fun i => (child i).names.dummy) (fun z => (child z.1).words z.2) f) :
    ∃ f' : Frame ((Fin k × Pins S (lev+2*src.word+1) V E w) ⊕ Words (Seed src.bins lev) e.count w)
        (Pins S' (lev+1) V' E' w ⊕ Unit),
      f'.size = f.size ∧ NodeRun.{u,v} (P := P) (bits := bits) src rfl hk S' widthCap f' := by
  let back := outputPin (w := w) level hs hv he
  let kernel := scheduled f id back
  refine ⟨kernel,scheduled_size f id back,?_⟩
  refine ⟨seeds,(seedLevel level).trans seed,O,keySize,work.trans_eq (scheduled_size f id back).symm,?_⟩
  intro Extra child prep ready cap
  obtain ⟨sel,s,dir,receipt,sites,cables,operands,room,guard,next⟩ := NamedReceipt.install_operands_at_named src hm level hk seed child O f
    (native child prep ready cap) widthCap cap fits
  let oldWords := fun z : Fin k × Pins S (lev+2*src.word+1) V E w => (child z.1).words z.2
  refine ⟨sel,s,fun q => directoryAt hv he (dir q),receipt,?_,?_,operands,room,?_,?_⟩
  · intro hist v
    exact (directoryAt_site hv he (dir hist) v).trans (congrArg (fun rows => (rows v).val) (sites hist))
  · intro hist z
    exact (directoryAt_cable hv he (dir hist) z).trans (cables hist z)
  · intro z
    have hx : kernel.eval (Sum.elim oldWords z) (.inr ()) = f.eval (Sum.elim oldWords z) (.inr ()) :=
      congrFun (scheduled_eval f id back oldWords z) (.inr ())
    rw [hx]
    exact guard z
  · intro hist
    let z := NamedReceipt.word s room hist
    let data := f.eval (Sum.elim oldWords z) ∘ Sum.inl
    have bitsOut : kernel.eval (Sum.elim oldWords z) ∘ Sum.inl = data ∘ back := by
      funext j
      exact congrFun (scheduled_eval f id back oldWords z) (.inl j)
    rw [bitsOut]
    exact directoryAt_reads level hs hv he (dir hist) data (next hist).1

end PackedHistoryCircuit.Normalized.SourceTemplate

end BorderVNP
end Computability
end OAI
end
