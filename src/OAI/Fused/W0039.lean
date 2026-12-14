-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0006
import OAI.Computability.BorderVNP.CubeISALocalRowPinnedBoot
import OAI.Fused.B0382x0
import OAI.Fused.B0269x0
import OAI.Fused.B0308x1
import OAI.Fused.W0014b
import OAI.Computability.BorderVNP.CubeGroupDirectoryBalances
import OAI.Fused.B0346
import OAI.Computability.BorderVNP.CubeTeamOwnedLabelWords
import OAI.Computability.BorderVNP.CubeTeamOwnedArenaFacts
import OAI.Fused.W0015
import OAI.Fused.B0279x8
import OAI.Fused.B0357
import OAI.Fused.B0370x0
import OAI.Fused.W0010
import OAI.Fused.W0017

-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedScheduledWords
section
/-! # Scanner metadata in the returned native group schedule

The decoder writes the claimed row array and its chosen coordinate. The
minimum check is read-only. The group schedule writes only the three arrays
beginning at the end of the powers table. Consequently every earlier
scanner operand retains its decoded or pinned value, and the owner array
contains exactly the schedule's greedy owners.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open LocalRow CubeHeaderInstall TeamContraction.ProcessorSlots

/-- Addresses below the weight array precede each of the three arrays written
by the native group schedule. -/
theorem Layout.schedule_before (a : Layout) {wl : GroupWeights.Layout} {tl : TeamNative.Layout}
    {before after : ℕ → ℕ} (run : GroupWeights.ScheduleResult wl tl before after)
    (weights : wl.weights = a.groupWeights) (totals : tl.totals = a.teamTotals)
    (owners : tl.owners = a.ownerBase) {x : ℕ} (hx : x < a.groupWeights) : after x = before x := by
  have ht : a.groupWeights ≤ a.teamTotals := Nat.le_add_right ..
  have ho : a.teamTotals ≤ a.ownerBase := Nat.le_add_right ..
  apply run.other
  · intro k _; rw [weights]; omega
  · intro k; rw [totals]; omega
  · intro k _; rw [owners]; omega

private theorem primary_image (a : Layout) (saved : ℕ) (orig : ℕ → ℕ) {x : ℕ}
    (hx : x < a.header.header) : powerHeaderImage a saved orig x = orig x := by
  have ex := arenaExtents a
  have hp : a.header.header ≤ a.header.packetBase := by unfold Inputs.packetBase; omega
  have bank : a.header.packetBase ≤ a.packetEnd := ex.1
  have power : a.packetEnd+8+a.h ≤ a.powerBase := ex.2.1
  unfold powerHeaderImage
  rw [headerImage_outside _ _ _ _ _ _ (.inl hx)]
  simp [CubePowers.image,show ¬ a.powerBase ≤ x by omega]

/-- The exact native boot postcondition and the subsequent minimum and group
schedule returns supply every word needed by the team scanner. Rows and coordinate
are the actual raw broadcast readings, even before identifying a passing tuple. -/
theorem Layout.scannerWords_of_schedule {w : ℕ} (a : Layout) (pub : Arg → Word w)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh profile gates outputs width off ell : ℕ)
    {bits : List Bool} {orig : Memory w}
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits orig)
    (decl : Broadcast a.n a.header.d a.header.cap)
    {bootRegs : Bank w} {bootMem : Memory w}
    (decoded : DecodedRows a (readings pub) f.dst decl (readings orig) (.ofWords bootRegs bootMem))
    {mac : TeamOpcode.Macros w 8} {es minRegs minMem}
    (minimum : Runs pub mac CubeLengths.minimum bootRegs bootMem es minRegs minMem)
    (wl : GroupWeights.Layout) (tl : TeamNative.Layout) {final : ℕ → ℕ}
    (scheduled : GroupWeights.ScheduleResult wl tl (readings minMem) final)
    (groups : wl.groups = a.header.d) (weights : wl.weights = a.groupWeights)
    (totals : tl.totals = a.teamTotals) (owners : tl.owners = a.ownerBase)
    (axes : a.header.a = a.n+1) (primary : (pub 0).val+112 ≤ a.header.header)
    (positive : 0 < a.header.d) (stopFit : a.stop < 2^w) (labelsFit : a.alphabet < 2^w) :
    a.ScannerWords (readings pub 0) f.team (readCode (a.n+1) decl.1)
      (fun g => (TeamNative.owner tl.r (wl.weight (readings minMem)) g.val).val) (readings pub) final
      (fun p j => readCode (a.header.cap+1) (decl.2 p j)) := by
  have same : minMem = bootMem := minimum.memory_eq_of_storeFree (by decide)
  subst minMem
  obtain ⟨image,loaded,actual,claimed,axis,rows,_⟩ := decoded
  change readings bootMem = powerHeaderImage a f.dst (readings orig) at image
  have keep (x : ℕ) (hx : x < a.groupWeights) : final x = readings bootMem x :=
    a.schedule_before scheduled weights totals owners hx
  have dec := a.declaration_before_schedule axes
  have denseEnd : a.header.header+13+a.header.entries+a.header.d*a.header.d*(a.n+1) ≤ a.groupWeights :=
    dec.trans (min_le_left ..)
  have primaryKeep (k : ℕ) (hk : k < 112) : final ((pub 0).val+k) = readings bootMem ((pub 0).val+k) :=
    keep _ (by omega)
  have fieldKeep (k : ℕ) (hk : k < 13) : final (a.header.header+k) = readings bootMem (a.header.header+k) :=
    keep _ (by omega)
  have prim (k : ℕ) (hk : k < 112) : final ((pub 0).val+k) = readings orig ((pub 0).val+k) := by
    rw [primaryKeep k hk,image]
    exact primary_image _ _ _ (by omega)
  obtain ⟨_,single,vertex,publicLe,cell,stop⟩ := a.separated
  have vpub : a.vertexBase ≤ a.publicBase := Nat.le_add_right ..
  have views : a.pairBase ≤ a.stop := (Nat.le_add_right ..).trans (cell ▸ stop)
  have own : a.ownerBase ≤ a.pairBase := (Nat.le_add_right ..).trans a.source_order.2.2
  have strideBound : a.pairStride ≤ a.stop := by
    have lo := Nat.le_mul_of_pos_right a.pairStride (pow_pos positive 2)
    exact lo.trans ((Nat.le_add_left ..).trans a.orderedViews_before_tables)
  have pinned (k v : ℕ) (hk : k < 112) (operand : a.operand k = some v) (fits : v < 2^w) :
      final ((pub 0).val+k) = v := (prim k hk).trans
    (pins.arenaOperand a old fresh profile gates outputs width off ell operand fits)
  have setup : (rowLayout a.header a.b a.h a.powerBase).Loaded a.n (readings pub) final :=
    ⟨(primaryKeep 59 (by decide)).trans loaded.d,(primaryKeep 60 (by decide)).trans loaded.axes,
      (primaryKeep 61 (by decide)).trans loaded.bc,(primaryKeep 62 (by decide)).trans loaded.power,
      (primaryKeep 63 (by decide)).trans loaded.header,(fieldKeep 7 (by decide)).trans loaded.blocks,
      (fieldKeep 8 (by decide)).trans loaded.bank,fun j hj => (keep (a.powerBase+j) (by
        change a.powerBase+j < a.powerBase+(a.n+1); omega)).trans (loaded.powers j hj)⟩
  have static : readings bootMem (a.header.header+6) = a.rowSelectorBits := by
    rw [image,powerHeaderImage,headerImage_field _ _ _ _ _ _ (by decide) (by decide)]
    rfl
  refine ⟨rfl,setup,(fieldKeep 0 (by decide)).trans actual,(fieldKeep 1 (by decide)).trans claimed,?_,
    (prim 0 (by decide)).trans pins.team,pinned 56 _ (by decide) rfl labelsFit,
    pinned 77 _ (by decide) rfl (own.trans_lt (views.trans_lt stopFit)),
    pinned 78 _ (by decide) rfl ((vpub.trans publicLe).trans_lt (views.trans_lt stopFit)),
    pinned 85 _ (by decide) rfl (views.trans_lt stopFit),pinned 86 _ (by decide) rfl (strideBound.trans_lt stopFit),
    pinned 88 _ (by decide) rfl ((single.trans (vpub.trans publicLe)).trans_lt (views.trans_lt stopFit)),
    (fieldKeep 5 (by decide)).trans axis,(fieldKeep 6 (by decide)).trans static,?_⟩
  · intro x y j
    let k := (CubeLengths.entryOrder a.header.d (a.n+1) ((x,y),j)).val
    have hk : k < a.header.d*a.header.d*(a.n+1) := (CubeLengths.entryOrder _ _ ((x,y),j)).isLt
    exact (keep (a.header.header+13+a.header.entries+k) (by omega)).trans (rows x y j)
  · intro g
    rw [← owners]
    exact scheduled.owners g.val (g.isLt.trans_le groups.ge)

open private read_write from OAI.Fused.B0197x1

private theorem canonicalRead {n d blocks b h K s cap : ℕ}
    (select : Packet n d blocks → Selector n K h) (decl : Broadcast n d cap)
    (size : cap = declarationCap n d blocks b h s)
    (spelling : (size ▸ decl : Broadcast n d (declarationCap n d blocks b h s)) = broadcast b s select) :
    readCode (n+1) decl.1 = (chosen b s select).val ∧
    (fun p j => readCode (cap+1) (decl.2 p j)) = subtotals itemRow (crossCount b s select) (chosen b s select) := by
  subst cap
  change decl = broadcast b s select at spelling
  subst decl
  simp only [broadcast,read_write,and_self]

/-- On the canonical passing broadcast, the words available at the end of scheduling
give the physical chosen coordinate and the complete array of true subtotals. -/
theorem Layout.ScannerWords.of_canonicalBroadcast (a : Layout) {frame team : ℕ}
    {owner : Fin a.header.d → ℕ} {pub : Arg → ℕ} {mem : ℕ → ℕ}
    (select : Packet a.n a.header.d a.header.blocks → Selector a.n a.K a.h)
    (decl : Broadcast a.n a.header.d a.header.cap)
    (size : a.header.cap = declarationCap a.n a.header.d a.header.blocks a.b a.h a.s)
    (spelling : (size ▸ decl : Broadcast a.n a.header.d
      (declarationCap a.n a.header.d a.header.blocks a.b a.h a.s)) = broadcast a.b a.s select)
    (words : a.ScannerWords frame team (readCode (a.n+1) decl.1) owner pub mem
      (fun p j => readCode (a.header.cap+1) (decl.2 p j))) :
    a.ScannerWords frame team (Physical.chosen a.b a.s select).val owner pub mem
      (subtotals itemRow (crossCount a.b a.s select) (Physical.chosen a.b a.s select)) := by
  obtain ⟨axis,rows⟩ := canonicalRead select decl size spelling
  rwa [axis,rows] at words

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedCheckedWords
section
/-! # Capacity and scanner metadata on the actual checked schedule

The physical histogram, greedy owner writes and native capacity comparisons
all run on the memory returned by the minimum check. Their returning traces
supply both the scheduled arrays and the scanner's public operands.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open RoutingISA VPVNP.BurstRAM

/-- From an actual checked frame, the native schedule returns precisely when
the loads it computes meet the per-team and aggregate limits. -/
theorem checked_test_of_frame {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (wl : Layout) (tl : TeamNative.Layout) (X : ℕ)
    (base : readings pub 0 = wl.frame) (frame : CheckedFrame wl tl (readings m) w X)
    (sumFits : ∑ k ∈ Finset.range wl.groups, wl.weight (readings m) k < 2^w) :
    let budget : TeamBudget.Layout := ⟨tl.r+1,X,tl.totals⟩
    TestRun pub mac checkedSchedule r m
      (ticks wl+TeamNative.assignmentTicks tl+(TeamBudget.setup.slots+(tl.r+1)*(TeamBudget.row.slots+1)+1))
      ((∀ j, TeamNative.loads tl.r (wl.weight (readings m)) wl.groups j ≤ budget.teamLimit) ∧
        (∑ k ∈ Finset.range wl.groups, wl.weight (readings m) k) ≤ budget.totalLimit)
      (fun z => ScheduleResult wl tl (readings m) z.mem) := by
  intro budget
  have scheduled := run_schedule pub mac wl tl r m base frame.fields frame.setup frame.fits frame.allocated
    frame.frameFit frame.frame frame.groups frame.weights frame.keepAssign sumFits
  exact checked_test pub mac wl tl r m X scheduled budget rfl
    (base ▸ frame.budgetFields) (base ▸ frame.budgetFits) (base ▸ frame.keepBudget)

end Cube.GroupWeights

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical LocalRow CubeHeaderInstall TeamContraction.ProcessorSlots

/-- Every returning checked schedule produces its real greedy owner array and all
scanner words for this team. Conversely, meeting the two native capacity limits
gives an execution with these same outputs at the indicated clock bound. -/
theorem Layout.checkedScanner_test {w : ℕ} (a : Layout) (pub : Arg → Word w)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh profile gates outputs width off ell : ℕ)
    {bits : List Bool} {orig : Memory w}
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits orig)
    (decl : Broadcast a.n a.header.d a.header.cap)
    {bootRegs : Bank w} {bootMem : Memory w}
    (decoded : DecodedRows a (readings pub) f.dst decl (readings orig) (.ofWords bootRegs bootMem))
    {mac : TeamOpcode.Macros w 8} {es minRegs minMem}
    (minimum : Runs pub mac CubeLengths.minimum bootRegs bootMem es minRegs minMem)
    (wl : GroupWeights.Layout) (tl : TeamNative.Layout) (X : ℕ)
    (base : readings pub 0 = wl.frame) (frame : GroupWeights.CheckedFrame wl tl (readings minMem) w X)
    (sumFits : ∑ k ∈ Finset.range wl.groups, wl.weight (readings minMem) k < 2^w)
    (groups : wl.groups = a.header.d) (weights : wl.weights = a.groupWeights)
    (totals : tl.totals = a.teamTotals) (owners : tl.owners = a.ownerBase)
    (axes : a.header.a = a.n+1) (primary : (pub 0).val+112 ≤ a.header.header)
    (positive : 0 < a.header.d) (stopFit : a.stop < 2^w) (labelsFit : a.alphabet < 2^w) :
    let budget : TeamBudget.Layout := ⟨tl.r+1,X,tl.totals⟩
    TestRun pub mac GroupWeights.checkedSchedule minRegs minMem
      (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+(TeamBudget.setup.slots+(tl.r+1)*(TeamBudget.row.slots+1)+1))
      ((∀ j, TeamNative.loads tl.r (wl.weight (readings minMem)) wl.groups j ≤ budget.teamLimit) ∧
        (∑ k ∈ Finset.range wl.groups, wl.weight (readings minMem) k) ≤ budget.totalLimit)
      (fun z => GroupWeights.ScheduleResult wl tl (readings minMem) z.mem ∧
        a.ScannerWords (readings pub 0) f.team (readCode (a.n+1) decl.1)
          (fun g => (TeamNative.owner tl.r (wl.weight (readings minMem)) g.val).val)
          (readings pub) z.mem (fun p j => readCode (a.header.cap+1) (decl.2 p j))) := by
  intro budget
  apply (GroupWeights.checked_test_of_frame pub mac minRegs minMem wl tl X base frame sumFits).mono le_rfl Iff.rfl
  exact fun z hz => ⟨hz,a.scannerWords_of_schedule pub f old fresh profile gates outputs width off ell
    pins decl decoded minimum wl tl hz groups weights totals owners axes primary positive stopFit labelsFit⟩

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedPublicPrefix
section
/-! # Public preparation through the actual checked greedy group schedule

The seven consecutive native stages compute the physical label table, its
intervals, powers, declaration, minimum, and team owners. A passing path
produces the actual scalar and declaration words consumed by the subsequent
writers and by the owned-row machine.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open CubeHeaderInstall TeamContraction.JointHeader

private theorem sequenceWithRun {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {a b : Code} {r : Bank w} {m : Memory w} {ca cb : ℕ} {oa ob : Prop} {P Q : NatState → Prop}
    (first : TestRun pub mac a r m ca oa P)
    (next : ∀ es u mu, Runs pub mac a r m es u mu → P (.ofWords u mu) → TestRun pub mac b u mu cb ob Q) :
    TestRun pub mac (.seq a b) r m (ca+cb) (oa ∧ ob) Q := by
  constructor
  · rintro ⟨p,q⟩
    obtain ⟨es,u,mu,ra,wa,pa⟩ := first.complete p
    obtain ⟨fs,v,mv,rb,wb,pb⟩ := (next es u mu ra pa).complete q
    exact ⟨_,v,mv,ra.seq rb,(by rw [traceCost,VPVNP.RAMBuckets.cost_append]; exact Nat.add_le_add wa wb),pb⟩
  · intro es u mu run
    obtain ⟨v,mv,fs,gs,_,ra,rb⟩ := Runs.seq_iff.mp run
    have ha := first.sound ra
    have hb := (next fs v mv ra ha.2).sound rb
    exact ⟨⟨ha.1,hb.1⟩,hb.2⟩

private theorem joinBlocks {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (a b : List Code) (ha : a ≠ []) (hb : b ≠ []) {r : Bank w} {m : Memory w}
    {ticks : ℕ} {ok : Prop} {P : NatState → Prop}
    (ret : TestRun pub mac (.seq (.block a) (.block b)) r m ticks ok P) :
    TestRun pub mac (.block (a++b)) r m ticks ok P := by
  constructor
  · intro passed
    obtain ⟨es,t,mt,run,cost,p⟩ := ret.complete passed
    exact ⟨es,t,mt,(Runs.block_append_iff ha hb).mpr run,cost,p⟩
  · intro es t mt run
    exact ret.sound ((Runs.block_append_iff ha hb).mp run)

/-- Actual seven-stage prefix of the evaluator's public group scheduler. -/
def groupPrefix (n width : ℕ) : Code := .block [LabelIndex.directoryProgram,NativeIntervals.prepare,
  CubePowers.install,install n width,HeaderDecode.program,CubeLengths.minimum,GroupWeights.checkedSchedule]

/-- The two numerical acceptance conditions of the native checked group assignment. -/
def capacities (wl : GroupWeights.Layout) (tl : TeamNative.Layout) (X : ℕ) (input : ℕ → ℕ) : Prop :=
  let budget : TeamBudget.Layout := ⟨tl.r+1,X,tl.totals⟩
  (∀ j, TeamNative.loads tl.r (wl.weight input) wl.groups j ≤ budget.teamLimit) ∧
    (∑ j ∈ Finset.range wl.groups, wl.weight input j) ≤ budget.totalLimit

/-- Reached RAM after the real label and interval phase determines the entire
scheduler input. All further successful returns have the true checked owner
and declaration arrays. The three success predicates use the actual parsed
fields, least-minimizer convention and load budget. -/
theorem groupPrefix_pinned {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame)
    (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh gates outputs width off ell : ℕ)
    (mac : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (decl : Broadcast a.n a.header.d a.header.cap) :
    let raw := padded (TeamContraction.JointHeader.spelling (G++DeclarationBits.spelling decl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s
    let labelTicks := labelPrefixCost (pub 0).val (readings m)
    BootPins pub f ext raw m → a.header = physical → (pub 0).val+112 ≤ a.header.header →
      f.dst+raw.length ≤ a.header.header → 0 < a.header.d → 0 < a.header.blocks →
      0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w →
      LabelPrefixFits (pub 0).val w (readings m) →
      ∃ tr mid selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) r m tr mid selected ∧
        traceCost tr ≤ labelTicks ∧ BootPins pub f ext raw selected ∧
        ∀ (wl : GroupWeights.Layout) (tl : TeamNative.Layout) (X : ℕ),
        let input := powerHeaderImage a f.dst (readings selected)
        let groupNo := fun g : Fin a.header.d => (TeamNative.owner tl.r (wl.weight input) g.val).val
        let rows := fun p j => readCode (a.header.cap+1) (decl.2 p j)
        readings pub 0 = wl.frame → GroupWeights.CheckedFrame wl tl input w X →
          (∑ k ∈ Finset.range wl.groups, wl.weight input k) < 2^w → wl.groups = a.header.d →
          wl.weights = a.groupWeights → tl.totals = a.teamTotals → tl.owners = a.ownerBase →
          TestRun pub mac (groupPrefix a.n (selectorWidth a.n a.K a.h)) r m
            ((labelTicks+publicBootCost a f.dst)+(minimumCost a.n+
              (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+
                (TeamBudget.setup.slots+(tl.r+1)*(TeamBudget.row.slots+1)+1))))
            (declarationInRange decl ∧ declaredMinimum decl ∧ capacities wl tl X input)
            (fun z => GroupWeights.ScheduleResult wl tl input z.mem ∧
              a.ScannerWords (readings pub 0) f.team (readCode (a.n+1) decl.1) groupNo (readings pub) z.mem rows ∧
              ∀ x < a.header.header, z.mem x = readings m x) := by
  intro raw physical ext labelTicks pins phys primary copied alphabet blocks stride high fitted
  obtain ⟨es,t,mt,label,cost,belowLabel,atLabel,first⟩ := labelBoot_pinned pub f a old fresh gates outputs width off ell
    mac r m G claims pad decl pins phys primary copied alphabet blocks stride high fitted
  refine ⟨es,t,mt,label,cost,atLabel,?_⟩
  intro wl tl X input groupNo rows base frame sumFit groups weights totals owners
  let firstFive := [LabelIndex.directoryProgram,NativeIntervals.prepare,CubePowers.install,
    install a.n (selectorWidth a.n a.K a.h),HeaderDecode.program]
  let finalTwo := [CubeLengths.minimum,GroupWeights.checkedSchedule]
  have axes : a.header.a = a.n+1 := by rw [phys]; rfl
  have labelsFit : a.alphabet < 2^w := by
    have ch := LocalRow.arenaExtents a
    have above : a.alphabet ≤ a.packetEnd := by
      have low : a.header.d ≤ a.header.d*a.header.d := Nat.le_mul_of_pos_right _ alphabet
      have cells := Nat.pow_le_pow_left low (a.n+1)
      have raw : (a.header.d*a.header.d)^(a.n+1) ≤ (a.header.d*a.header.d)^(a.n+1)*2*a.header.blocks*
          bankWidth a.n a.b a.h a.K a.s := by
        calc _ ≤ _*2 := by omega
             _ ≤ _*a.header.blocks := Nat.le_mul_of_pos_right _ blocks
             _ ≤ _*bankWidth a.n a.b a.h a.K a.s := Nat.le_mul_of_pos_right _ stride
      exact cells.trans (raw.trans (Nat.le_add_left _ _))
    have en : a.packetEnd+8+a.h ≤ a.powerBase := ch.2.1
    omega
  change TestRun pub mac (.block (firstFive++finalTwo)) r m _ _ _
  apply joinBlocks firstFive finalTwo (by simp [firstFive]) (by simp [finalTwo])
  apply first.seq
  intro bootRegs bootMem decoded
  have guard := DecodedRows.minimum_run pub mac a f.dst decl (readings mt) bootRegs bootMem decoded axes primary high
  apply sequenceWithRun guard
  intro fs minRegs minMem minimum kept
  have image : readings minMem = input := kept.1.trans decoded.1
  have actual := a.checkedScanner_test pub f old fresh G.length gates outputs width off ell atLabel decl
    decoded minimum wl tl X base (image ▸ frame) (image ▸ sumFit) groups weights totals owners axes
    primary alphabet high labelsFit
  have classified := actual
  rw [image] at classified
  apply classified.mono le_rfl Iff.rfl
  rintro z ⟨schedule,words⟩
  refine ⟨schedule,words,?_⟩
  intro x hx
  have hb := header_le_publicBase a
  have hp := a.source_order.1
  have wg : a.powerBase ≤ a.groupWeights := Nat.le_add_right _ _
  have tt : a.groupWeights ≤ a.teamTotals := Nat.le_add_right _ _
  have ow : a.teamTotals ≤ a.ownerBase := Nat.le_add_right _ _
  have final := schedule.other x (fun j _ => by rw [weights]; omega)
    (fun j => by rw [totals]; omega) (fun j _ => by rw [owners]; omega)
  rw [final]
  change headerImage a.header a.n _ _ (CubePowers.image a.header.d a.powerBase (a.n+1) (readings mt)) x = _
  rw [headerImage_outside _ _ _ _ _ _ (.inl hx)]
  have skip : ¬ a.powerBase ≤ x := by omega
  simp only [CubePowers.image,skip,false_and,ite_false]
  exact belowLabel x (hx.trans_le hb)

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedPhysicalCapacity
section
/-! # Capacity of the greedy teams with the actual public label and delivery arrays

The public label optimizer bounds the incoming group load of each physical
seven-word row. Its total width is bounded by the original compact processor
and live-field inventory. At the rounded paper dimensions, the native group
histogram fits a word and satisfies both actual checked limits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Crossing Physical MeanChoice LabelIndex TeamScales Filter RoutingISA VPVNP.BurstRAM

universe u v t

/-- Uniform eventual bounds for the true label-coded histogram on the actual
published directory. The second assertion uses the real unchecked schedule to
identify the arithmetic greedy loads and then proves both checks on them. -/
theorem PacketFormat.eventually_directory_capacity {F : Type u} [Field F] {n : ℕ} {η α ξ : ℝ}
    (p : PacketFormat F n η) (hη : 0 < η) (fixed : 100*(2/Real.sqrt (n+1)+η) < 1/10^6)
    (hα : 0 < α) (hξ : ξ < α/3) (hgap : 8*α*(n+1) < 1-ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ {netDim : ℕ} {P : Type v} {bits : P → ℕ} {Cell : Type}
      [Fintype Cell] [DecidableEq Cell] {A : Type t} [Fintype A] (r w : ℕ) (l : GroupWeights.Layout) (teams : TeamNative.Layout)
      (blocks : ℕ) (dir : LabelIndex.Layout) (producer : Packing.Directory.Layout)
      (pp lp : ℕ → ℕ × ℕ) (head : ℕ) (initial : Memory w)
      (N : Network netDim P bits) (cell : N.Site → Cell) (recv : A → Cell) (size : A → ℕ)
      (cellNum : Cell ≃ Fin dir.cells) (edgeOrd : N.CrossingEdge cell ↪ Fin dir.cableCount)
      (dataOrd : A ↪ Fin dir.deliveryCount) (M : ℕ)
      (D : LengthDeclaration n l.groups) (select : Packet n l.groups blocks → Selector n p.K p.h)
      (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (regs : Bank w) (mem : Memory w),
      let old := readings (Packing.Directory.ISA.publish initial head dir.deliveries (producer.directory pp lp))
      let X := exterior ξ r k
      ∀ (ep : Endpoints dir old) (cells : l.cells = dir.cells) (hd : 0 < l.groups),
        RowPlacement (networkRows N cell recv size) (fromTables dir old ep) cellNum (edgeOrd.sumMap dataOrd) →
        PackedLabelBudget N cell recv size ((X*(teams.r+1) : ℕ) : ℝ) M (l.groups^(n+1)) →
        producer.teams = teams.r+1 → producer.processors = r → producer.literal = literal α k →
        0 < producer.fields → 0 < producer.block → producer.fields ≤ 2 →
        producer.entries*producer.description ≤ producer.teams*producer.processors*(producer.literal/2) →
        dir.deliveryCount = (producer.directory pp lp).length → head+9 < dir.deliveries →
        (∀ j : Fin (producer.directory pp lp).length, ∀ t ∈ (producer.directory pp lp)[j.val].words, t < 2^w) →
        1 ≤ r → (teams.r+1 : ℝ) ≤ (k : ℝ)^(2*α) → l.groups = alphabet α k →
        blocks = blocksFor (X*(teams.r+1) : ℕ) (p.h*p.b) (l.groups^(n+1)) →
        passesLengths p.b p.s select D →
        PhysicalImage l (readings mem) blocks p.b p.K p.h D (directoryLabel cells hd ep n)
          (directoryRecv cells ep) (fun j => (deliveryAt dir old j.val).2) →
        readings pub 0 = l.frame →
        (⟨teams.r+1,X,teams.totals⟩ : TeamBudget.Layout).Fits l.frame w →
        ((∑ j ∈ Finset.range l.groups, l.weight (readings mem) j) < 2^w → CheckedFrame l teams (readings mem) w X) →
        (∑ j ∈ Finset.range l.groups, l.weight (readings mem) j) < 2^w ∧
          LocalRow.capacities l teams X (readings mem) := by
  have gap : 8*α*((n+1 : ℕ) : ℝ) < 1-ξ := by simpa only [Nat.cast_add,Nat.cast_one] using hgap
  filter_upwards [p.eventually_budget_passes hη fixed hα hξ hgap,
    eventually_group_charge_room hα hξ (n+1) (p.h*p.b) p.expansion p.blockPositive gap] with k caps room
  intro netDim P bits Cell _ _ A _ r w l teams blocks dir producer pp lp head initial N cell recv size cellNum edgeOrd dataOrd M D select pub mac regs mem
    old X ep cells hd place labelBudget nteams proc lit fields block f2 tails count after fitted hr hR groups blockCount
    pass image base budgetFit mkFrame
  let widths := fun j : Fin dir.deliveryCount => (deliveryAt dir old j.val).2
  let label := directoryLabel cells hd ep n
  let dst := directoryRecv cells ep
  have balanced (u : Label (n+1) l.groups) :
      Balancing.load (Balancing.datum (fun j : Balancing.Bits widths => dst j.1) u) label ≤
      4*((X*(teams.r+1) : ℕ) : ℝ)/((l.groups^(n+1) : ℕ) : ℝ) :=
    directory_data_balanced N cell recv size cellNum place cells n hd labelBudget u
  have pos : 0 < producer.processors := proc ▸ hr
  have width := Packing.CableTriples.published_deliveryWidth_le dir initial producer pp lp head pos fields block f2 tails
    count after fitted
  have volume : (∑ j, widths j) ≤ 3*(teams.r+1)*r*literal α k := by
    simpa only [widths,old,nteams,proc,lit] using width
  obtain ⟨small,_,pad,charges⟩ := room r (teams.r+1) hr (by omega) (by exact_mod_cast hR)
  rw [← groups] at small pad
  rw [← blockCount] at pad
  have total := sum_jointCost_le_volume (label := label) (recv := dst) p.s select pass
    (X*(teams.r+1)) hd η hη.le fixed p.width p.selector
    (by simpa only [Nat.cast_add,Nat.cast_one] using small) pad (charges _ volume)
  have sumFits := histogram_sum_fits image total budgetFit
  have frame := mkFrame sumFits
  obtain ⟨_,_,_,_,_,result⟩ := run_schedule pub mac l teams regs mem base frame.fields frame.setup frame.fits frame.allocated
    frame.frameFit frame.frame frame.groups frame.weights frame.keepAssign sumFits
  exact ⟨sumFits,(result.passes_iff X).mp (caps r l teams blocks (readings mem) _ (Fin dir.deliveryCount)
    D select label dst widths hr hR groups blockCount result image pass balanced volume)⟩

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedGroupImage
section
/-! # Physical load image from the chosen native labels and the actual decoded row table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open GroupWeights CubeHeaderInstall TeamContraction.JointHeader

/-- The packed label table and incoming demand array precede the powers.
The power and header writes consequently retain both chooser outputs. -/
theorem arena_label_arrays (a : CubeArena.Layout) : a.header.packetBase ≤ a.publicBase ∧
    a.publicBase+a.cells ≤ a.powerBase ∧ a.publicBase ≤ a.demands ∧
    a.demands+a.cells ≤ a.widthBase ∧ a.widthBase ≤ a.powerBase := by
  have s := a.separated
  have e : a.header.packetBase ≤ a.packetEnd := Nat.le_add_right _ _
  simp only [CubeArena.Layout.powerBase,CubeArena.Layout.ordinalBase,CubeArena.Layout.widthBase,
    CubeArena.Layout.dataMean,CubeArena.Layout.cableMean,CubeArena.Layout.demands,CubeArena.Layout.nodes,
    CubeArena.Layout.heads,CubeArena.Layout.publicBase,CubeArena.Layout.vertexBase,CubeArena.Layout.singleBank] at *
  omega

/-- The addressed winning cell codes and incoming widths in the seven-stage
prefix input equal the actual native chooser's mathematical outputs. -/
theorem directoryImage_pinned {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (f : BroadcastFrame) (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh profile gates outputs width off ell : ℕ)
    {bits : List Bool} (r : Bank w) (m : Memory w) {es mid selected}
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits m)
    (run : Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) r m es mid selected)
    (fitted : LabelPrefixFits (pub 0).val w (readings m)) (endRoom : a.stop < 2^w) (labelFit : a.alphabet < 2^w)
    (cells : readings m ((pub 0).val+11) = a.cells) :
    let dir := LabelIndex.layout (pub 0).val (readings m)
    let input := powerHeaderImage a f.dst (readings selected)
    a.cells = dir.cells ∧ a.demands = dir.data ∧
      DirectoryWords dir (readings m) fitted.endpoints (a.alphabet-1) a.publicBase input := by
  intro dir input
  have ar := arena_label_arrays a
  have pe := (arenaExtents a).2.2
  have lim : a.powerBase < 2^w := by omega
  have p48 := pins.arenaOperand a old fresh profile gates outputs width off ell (k := 48) rfl (by omega : a.publicBase < 2^w)
  have p51 := pins.arenaOperand a old fresh profile gates outputs width off ell (k := 51) rfl (by omega : a.demands < 2^w)
  have p56 := pins.arenaOperand a old fresh profile gates outputs width off ell (k := 56) rfl labelFit
  have p57 := pins.arenaOperand a old fresh profile gates outputs width off ell (k := 57) rfl (by omega : a.widthBase < 2^w)
  have ed : dir.data = a.demands := p51
  have ec : dir.cells = a.cells := cells
  have ez : dir.labels = a.alphabet := p56
  change readings m ((pub 0).val+48) = a.publicBase at p48
  change readings m ((pub 0).val+57) = a.widthBase at p57
  have fromLabel := labelDirectoryWords_of_run pub mac r m run fitted (by change dir.data+dir.cells ≤ _; rw [ed,ec,p57]; exact ar.2.2.2.1)
  change DirectoryWords dir (readings m) fitted.endpoints (dir.labels-1) (readings m ((pub 0).val+48)) (readings selected) at fromLabel
  rw [ez,p48] at fromLabel
  have keep (x : ℕ) (after : a.publicBase ≤ x) (before : x < a.powerBase) : input x = readings selected x := by
    change headerImage a.header a.n _ _ (CubePowers.image a.header.d a.powerBase (a.n+1) (readings selected)) x = _
    rw [headerImage_outside _ _ _ _ _ _ (.inr (ar.1.trans after))]
    simp [CubePowers.image,show ¬ a.powerBase ≤ x by omega]
  refine ⟨ec.symm,ed.symm,fromLabel.congr (fun j => ?_) (fun j => ?_)⟩
  · have hj := j.isLt
    exact keep _ (by omega) (by omega)
  · have hj := j.isLt
    exact keep _ (by omega) (by omega)

/-- Real public label and interval execution and genuine native declaration
decoding furnish the complete histogram input image for the actual cells and
every seven-word delivery. -/
theorem groupImage_pinned {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (f : BroadcastFrame) (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh profile gates outputs width off ell : ℕ)
    {bits : List Bool} (r : Bank w) (m : Memory w) {es mid selected}
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits m)
    (run : Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) r m es mid selected)
    (fitted : LabelPrefixFits (pub 0).val w (readings m)) (endRoom : a.stop < 2^w) (labelFit : a.alphabet < 2^w)
    (cells : readings m ((pub 0).val+11) = a.cells) (positive : 0 < a.header.d) (i : Fin (a.n+1))
    (decl : Broadcast a.n a.header.d a.header.cap) (z : NatState)
    (decoded : DecodedRows a (readings pub) f.dst decl (readings selected) z) :
    let dir := LabelIndex.layout (pub 0).val (readings m)
    let wl := weightLayout a (pub 0).val i.val
    let D : LengthDeclaration a.n a.header.d := (i,fun p j => readCode (a.header.cap+1) (decl.2 p j))
    let label := directoryLabel (l := wl) (dir := dir) (before := readings m) cells.symm positive fitted.endpoints a.n
    let recv := directoryRecv (l := wl) (dir := dir) (before := readings m) cells.symm fitted.endpoints
    let widthAt := fun j : Fin dir.deliveryCount => (LabelIndex.deliveryAt dir (readings m) j.val).2
    PhysicalImage wl (powerHeaderImage a f.dst (readings selected)) a.header.blocks a.b a.K a.h D label recv widthAt := by
  intro dir wl D label recv widthAt
  obtain ⟨ec,ed,words⟩ := directoryImage_pinned pub mac f a old fresh profile gates outputs width off ell r m pins run fitted
    endRoom labelFit cells
  have stored : CubeLengths.StoredRows (powerHeaderImage a f.dst (readings selected)) wl.rows D.2 :=
    decoded.1 ▸ decoded.2.2.2.2.2.1
  apply DirectoryWords.toPhysicalImage (l := wl) (dir := dir) (before := readings m) (ep := fitted.endpoints) (n := a.n) (blocks := a.header.blocks) (b := a.b) (K := a.K) (h := a.h) D positive ec ed words rfl rfl stored
  · exact a.rowSelectorBits_eq
  · rfl
  · rfl
  · rfl

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteDataFields
section
/-! # Public fields for the cell-bank and pair writers at the checked group return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube LocalRow VPVNP.BurstRAM CubeHeaderInstall

/-- The checked scheduler supplies the selected coordinate and divisor, labels,
cell count, group count and owner array. The two output pointers and the three
control-directory words are the other reads of the following native writers. -/
theorem Layout.writer_fields (a : Layout) (frame controls : ℕ) (axis : Fin (a.n+1))
    {R w X : ℕ} {orig scheduled : ℕ → ℕ}
    (checked : GroupWeights.CheckedFrame (weightLayout a frame axis.val) (teamLayout a R) orig w X)
    (out : GroupWeights.ScheduleResult (weightLayout a frame axis.val) (teamLayout a R) orig scheduled)
    (frameLow : frame+112 ≤ a.header.header)
    (host : scheduled (frame+72)=a.hostDirectory) (pair : scheduled (frame+91)=a.pairDirectory)
    (controlsAt : scheduled (frame+92)=controls) (banks : scheduled (controls+9)=a.cellBank)
    (stride : scheduled (controls+10)=a.cellStride) :
    (a.cellWriter frame controls axis).Fields scheduled ∧ (a.pairWriter frame).Fields scheduled := by
  obtain ⟨head,_,_,_,_,_,_,_⟩ := a.writer_order
  obtain ⟨_,_,_,_,_,_,pw,gw,gt,tot,_⟩ := a.group_order
  have keep (x : ℕ) (hx : x < a.groupWeights) : scheduled x = orig x := by
    apply out.other
    · change ∀ j < a.header.d, x ≠ a.groupWeights+j; omega
    · change ∀ j : Fin (R+1), x ≠ a.teamTotals+j.val; omega
    · change ∀ j < a.header.d, x ≠ a.ownerBase+j; omega
  have primary (k : ℕ) (hk : k < 112) := keep (frame+k) (by omega)
  have secondary (k : ℕ) (hk : k < 13) := keep (a.header.header+k) (by omega)
  have power := keep (a.powerBase+axis.val) (by have := axis.isLt; omega)
  have f := checked.fields
  constructor
  · exact ⟨(primary 11 (by decide)).trans f.cells,(primary 74 (by decide)).trans checked.frame.groupCount,
      (primary 48 (by decide)).trans f.labels,(primary 77 (by decide)).trans checked.frame.ownerBase,host,
      (primary 62 (by decide)).trans f.powers,(primary 63 (by decide)).trans f.header,controlsAt,
      (secondary 5 (by decide)).trans f.axis,power.trans f.place,banks,stride⟩
  · exact ⟨(primary 56 (by decide)).trans f.alphabet,(primary 59 (by decide)).trans f.groups,
      (primary 60 (by decide)).trans f.axes,(primary 63 (by decide)).trans f.header,
      (secondary 7 (by decide)).trans f.blocks,pair⟩

/-- Read the destination and pair-directory pointers from the actual 81-word boot
extension. The genuine geometry return supplies the controls pointer and the two
fixed cell-bank words in the lower region before the group prefix starts. -/
theorem Layout.writer_fields_from_boot {w : ℕ} (a : Layout) (pub : Arg → Word w) (f : BroadcastFrame)
    (old : Fin 81 → Word w) (fresh profile gates outputs width off ell : ℕ)
    {bits : List Bool} {entry : Memory w}
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits entry)
    (controls : ℕ) (axis : Fin (a.n+1)) {R X : ℕ} {orig scheduled : ℕ → ℕ}
    (checked : GroupWeights.CheckedFrame (weightLayout a (pub 0).val axis.val) (teamLayout a R) orig w X)
    (out : GroupWeights.ScheduleResult (weightLayout a (pub 0).val axis.val) (teamLayout a R) orig scheduled)
    (frameLow : (pub 0).val+112 ≤ a.header.header) (ctrlLow : controls+10 < a.header.header)
    (room : a.stop < 2^w) (kept : ∀ x < a.header.header, scheduled x = readings entry x)
    (controlsAt : readings entry ((pub 0).val+92)=controls)
    (banks : readings entry (controls+9)=a.cellBank) (stride : readings entry (controls+10)=a.cellStride) :
    (a.cellWriter (pub 0).val controls axis).Fields scheduled ∧ (a.pairWriter (pub 0).val).Fields scheduled := by
  obtain ⟨_,_,_,_,ph,hr,rp,ps⟩ := a.writer_order
  have hostFit : a.hostDirectory < 2^w := by omega
  have pairFit : a.pairDirectory < 2^w := by omega
  exact a.writer_fields (pub 0).val controls axis checked out frameLow
    ((kept _ (by omega)).trans (pins.arenaOperand a old fresh profile gates outputs width off ell rfl hostFit))
    ((kept _ (by omega)).trans (pins.arenaOperand a old fresh profile gates outputs width off ell rfl pairFit))
    ((kept _ (by omega)).trans controlsAt) ((kept _ (by omega)).trans banks) ((kept _ ctrlLow).trans stride)

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteDirectoryPass
section
/-! # Native assignment of each receiving cell followed by the complete label-pair directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube VPVNP.BurstRAM LocalRow

variable (ar : Layout) (frame controls : ℕ) (axis : Fin (ar.n+1)) (R : ℕ)
local notation "banks" => ar.cellWriter frame controls axis
local notation "pairs" => ar.pairWriter frame
local notation "wl" => LocalRow.weightLayout ar frame axis.val
local notation "tl" => LocalRow.teamLayout ar R

/-- Select the first least-loaded physical team for the grouping digit of this cell's real label. -/
def Layout.receivingOwner (input : ℕ → ℕ) (c : ℕ) : Fin (R+1) :=
  TeamNative.owner R ((wl).weight input) ((wl).symbol input c)

/-- The postcondition of the two native directory stages, with all raw demand and pin words retained. -/
structure DirectoryImage (input scheduled after : ℕ → ℕ) : Prop where
  /-- The three-word label-pair directory, including all of its outside words. -/
  pairRows : PairDirectory.Image pairs ((banks).written scheduled (banks).cells) (pairs).count after
  /-- The physical owner and bank address for every placed cell. -/
  hostRows : ∀ c < ar.cells, after (ar.hostDirectory+c*2) = (ar.receivingOwner frame axis R input c).val ∧
    after (ar.hostDirectory+c*2+1) = ar.cellBank+c*ar.cellStride
  /-- All words below the secondary header remain as they were at the grouping exit. -/
  beforeHeader : ∀ j < ar.header.header, after j=scheduled j

private theorem Layout.pair_fields_after_cells (m : ℕ → ℕ)
    (old : (pairs).Fields m) (low : frame+112 ≤ ar.header.header) : (pairs).Fields ((banks).written m (banks).cells) := by
  obtain ⟨head,lab,grp,own,pair,host,rec,stop⟩ := ar.writer_order
  have earlier (j : ℕ) (h : j < ar.hostDirectory) :=
    (banks).written_outside m (banks).cells j (Or.inl h)
  constructor <;> first | exact (earlier _ (by change frame+56 < _; omega)).trans old.alphabet |
    exact (earlier _ (by change frame+59 < _; omega)).trans old.symbols |
    exact (earlier _ (by change frame+60 < _; omega)).trans old.axes |
    exact (earlier _ (by change frame+63 < _; omega)).trans old.header |
    exact (earlier _ (by change ar.header.header+7 < _; omega)).trans old.blocks |
    exact (earlier _ (by change frame+91 < _; omega)).trans old.table

/-- The group assignment's stored owners and actual chosen label words determine every receiving-team lookup. -/
theorem Layout.receivingOwner_eq (input scheduled : ℕ → ℕ)
    (res : GroupWeights.ScheduleResult wl tl input scheduled) (pos : 0 < ar.header.d)
    (c : ℕ) (hc : c < ar.cells) : (banks).owner scheduled c = (ar.receivingOwner frame axis R input c).val := by
  obtain ⟨_,lab,grp,_,_,_,_,_⟩ := ar.writer_order
  have ts : ar.groupWeights ≤ ar.teamTotals := Nat.le_add_right ..
  have keep := res.other (ar.publicBase+c)
    (fun _ _ => by change _ ≠ ar.groupWeights+_; omega)
    (fun _ => by change _ ≠ ar.teamTotals+_; omega)
    (fun _ _ => by change _ ≠ ar.ownerBase+_; omega)
  change scheduled (ar.ownerBase+(scheduled (ar.publicBase+c)/ar.header.d^axis.val)%ar.header.d) = _
  rw [keep]
  exact res.owners ((wl).symbol input c) (Nat.mod_lt _ pos)

/-- A true run of the cell-bank installer and the pair writer. Its cost is linear in the
number of cells plus the number of ordered label pairs times their dimension. -/
theorem Layout.directoryPass_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (input : ℕ → ℕ) (res : GroupWeights.ScheduleResult wl tl input (readings m))
    (base : (pub 0).val = frame) (cf : (banks).Fields (readings m)) (pf : (pairs).Fields (readings m))
    (two : 2 ≤ ar.header.d) (bank : 0 < Cube.Tally.bankWidth ar.n ar.b ar.h ar.K ar.s)
    (low : frame+112 ≤ ar.header.header) (ctl : controls+10 < ar.header.header) (room : ar.stop < 2^w) :
    BoundedRun pub mac (.seq CellBanks.install PairDirectory.directory) s m
      ((CellBanks.setup.slots+ar.cells*15+1)+(30+(pairs).count*(24+27*(ar.n+1))))
      (fun z => DirectoryImage ar frame controls axis R input (readings m) z.mem) := by
  have pos : 0 < ar.header.d := by omega
  have pairFit := ar.pairWriter_fits frame two bank low room
  have first := CellBanks.install_run pub mac banks s m base cf (ar.cellWriter_fits frame controls axis pos low ctl room)
  apply first.seq
  intro t mt hm
  change readings mt = (banks).written (readings m) (banks).cells at hm
  have fs := ar.pair_fields_after_cells frame controls axis (readings m) pf low
  rw [← hm] at fs
  obtain ⟨es,u,mu,run,_,_⟩ := PairDirectory.run_directory pub mac pairs t mt pairFit base fs
  obtain ⟨cost,im⟩ := PairDirectory.directory_image_of_run pub mac pairs pairFit base fs run
  have image := im.image
  change PairDirectory.Image pairs (readings mt) (pairs).count (readings mu) at image
  rw [hm] at image
  refine ⟨es,u,mu,run,cost,image,?_,?_⟩
  · intro c hc
    have h := (banks).written_at (readings m) (i:=(banks).cells) (c:=c) hc
    have start : (pairs).table+3*(pairs).count = ar.hostDirectory := by
      change ar.pairDirectory+3*(ar.alphabet*ar.alphabet) = ar.pairDirectory+3*ar.alphabet^2
      rw [pow_two]
    have word₀ := image.outside (ar.hostDirectory+c*2) (.inr (by omega))
    have word₁ := image.outside (ar.hostDirectory+c*2+1) (.inr (by omega))
    rw [Nat.mul_comm c 2] at word₀ word₁ ⊢
    exact ⟨word₀.trans (h.1.trans (ar.receivingOwner_eq frame controls axis R input _ res pos c hc)),word₁.trans h.2⟩
  · intro j hj
    obtain ⟨hh,lab,grp,own,pair,_,_,_⟩ := ar.writer_order
    exact (image.outside j (.inl (by change j < ar.pairDirectory; omega))).trans
      ((banks).written_outside _ _ j (.inl (by change j < ar.hostDirectory; omega)))

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeHostDest
section
/-! # Owned host scatter destinations in the allocated receiving-cell banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeAllocation

open BorderVNP.Cube RoutingISA Packing Crossing

variable (a : CubeArena.Layout) (frame : ℕ) (mem : ℕ → ℕ)

local notation "H" => HostScatter.Layout.fromFrame frame mem

/-- Every owned endpoint interval stays in the receiving allocation when its decoded
cell and relative interval fit the physical two-word cell directory. -/
theorem host_dest (ptr : mem (frame+72) = a.hostDirectory)
    (bank : ∀ c < a.cells, mem (a.hostDirectory+2*c+1) = a.cellBank+c*a.cellStride)
    (ends : ∀ i < (H).count, ∀ side, (H).Owned mem i side →
      (H).cell mem i side < a.cells ∧ mem ((H).relative+2*i+side.toNat)+(H).width mem i ≤ a.cellStride) :
    ∀ i < (H).count, ∀ side, (H).Owned mem i side →
      a.cellBank ≤ (H).dest mem i side ∧ (H).dest mem i side+(H).width mem i ≤ a.stop := by
  intro i hi side owned
  obtain ⟨hc, hr⟩ := ends i hi side owned
  let c := (H).cell mem i side
  have step := Nat.mul_le_mul_right a.cellStride (Nat.succ_le_of_lt hc)
  change (c+1)*a.cellStride ≤ a.cells*a.cellStride at step
  rw [Nat.succ_mul] at step
  change a.cellBank ≤ mem (mem (frame+72)+2*c+1) + mem ((H).relative+2*i+side.toNat) ∧
    mem (mem (frame+72)+2*c+1) + mem ((H).relative+2*i+side.toNat) + (H).width mem i ≤
      a.cellBank+a.cells*a.cellStride
  rw [ptr,bank c hc]
  omega

/-- A preserved bank-pointer column of the actual cell writer gives all absolute
destination bases consumed by the host scatter. -/
theorem host_banks_written (controls : ℕ) (axis : Fin (a.n+1)) (old : ℕ → ℕ)
    (keep : ∀ c < a.cells, mem (a.hostDirectory+2*c+1) =
      (a.cellWriter frame controls axis).written old a.cells (a.hostDirectory+2*c+1)) :
    ∀ c < a.cells, mem (a.hostDirectory+2*c+1) = a.cellBank+c*a.cellStride := by
  intro c hc
  exact (keep c hc).trans ((a.cellWriter frame controls axis).written_at old hc).2

open CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs

/-- On the published sparse geometry, every positive-width row comes from a true crossing edge.
Its actual endpoint and last lane lie in that cell's supplied input prefix. -/
theorem host_ends_supplied {D s m n d k w J A origin : ℕ} {P σ : Type*} [Fintype P] [Fintype σ]
    {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin a.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : Fields s m n a.cells d k w σ) {x : σ → Bool} {old : Fin J → Fin s} {ports : Fin A → Fin n}
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)
    {geo : ℕ → ℕ}
    (hdr : RoutingOutputs.Header frame origin m a.cells J mem) (img : RoutingOutputs.Image F old ports x origin geo)
    (keep : ∀ z, origin ≤ z → z < origin+5*m → mem z = geo z) :
    ∀ i < (H).count, ∀ side, (H).width mem i ≠ 0 →
      ∃ c : Fin a.cells, (H).cell mem i side=c.val ∧
        mem ((H).relative+2*i+side.toNat)+(H).width mem i ≤ suppliedSize N cell c := by
  intro i hi side nz
  have count : (H).count = m := hdr.edges
  let j : Fin m := ⟨i, count ▸ hi⟩
  have cable : (H).cables = origin := hdr.cables
  have relative : (H).relative = (bases origin m a.cells J).ends := hdr.ends
  have col (u : Fin 3) : mem ((H).cables+3*i+u.val) = CableTriples.get (CableTriples.row F x j) u := by
    rw [cable,Nat.mul_comm 3 i]
    have him : i < m := j.isLt
    have hu := u.isLt
    rw [keep _ (by omega) (by omega)]
    exact img.cable j u
  have wid : (H).width mem i = (CableTriples.row F x j).width := col 2
  rw [wid] at nz
  have found : j ∈ Set.range (CableTriples.wireOrd N cell edgeID) := by
    by_contra missing
    exact nz (congrArg Cube.LabelIndex.Cable.width (CableTriples.row_unused N cell aux siteID edgeID portID F rep codes j missing))
  obtain ⟨e, he⟩ := found
  have row := CableTriples.row_crossing N cell aux siteID edgeID portID F rep codes e
  rw [he] at row
  have positive : N.width e.val ≠ 0 := by
    intro zero
    rw [ite_eq_left zero] at row
    exact nz (congrArg Cube.LabelIndex.Cable.width row)
  rw [ite_eq_right positive] at row
  have actual := wid.trans (congrArg Cube.LabelIndex.Cable.width row)
  let last : Fin (N.width e.val) := ⟨N.width e.val-1,by omega⟩
  have offset (u : Fin 2) : mem ((H).relative+2*i+u.val) =
      ParseBatchSort.value (fun b => (SuppliedOffsets.frame F).eval x (.inl (endpoint (edgeID e.val) u),b)) := by
    rw [relative,Nat.mul_comm 2 i]
    have him : i < m := j.isLt
    have hu := u.isLt
    rw [keep _ (by dsimp [bases]; omega) (by dsimp [bases]; omega)]
    have eq : edgeID e.val = j := he
    rw [eq]
    exact img.endAt j u
  have lastEnd (off : ℕ) (c : Fin a.cells) (small : off+last.val < suppliedSize N cell c) :
      off+(H).width mem i ≤ suppliedSize N cell c := by
    change (H).width mem i = N.width e.val at actual
    dsimp only [last] at small
    omega
  cases side with
  | false =>
    have src : (H).cell mem i false = (cell (N.src e.val)).val :=
      (col 0).trans (congrArg (fun z => CableTriples.get z 0) row)
    refine ⟨cell (N.src e.val),src, lastEnd _ (cell (N.src e.val)) ?_⟩
    change mem ((H).relative+2*i+(0 : Fin 2).val)+last.val < _
    rw [offset 0]
    have lane := SuppliedOffsets.source_lane N cell aux siteID edgeID portID F rep fit e last
    exact lane.trans_lt (suppliedOrdinal N cell _ edgeID portID (.inl ⟨e,.inl rfl⟩) last).isLt
  | true =>
    have dst : (H).cell mem i true = (cell (N.dst e.val)).val :=
      (col 1).trans (congrArg (fun z => CableTriples.get z 1) row)
    refine ⟨cell (N.dst e.val),dst, lastEnd _ (cell (N.dst e.val)) ?_⟩
    change mem ((H).relative+2*i+(1 : Fin 2).val)+last.val < _
    rw [offset 1]
    have lane := SuppliedOffsets.dest_lane N cell aux siteID edgeID portID F rep fit e last
    exact lane.trans_lt (suppliedOrdinal N cell _ edgeID portID (.inl ⟨e,.inr rfl⟩) last).isLt

/-- On the published sparse geometry, every positive-width row comes from a true crossing edge.
Its last supplied lane fits the stride of the physical endpoint's cell. -/
theorem host_ends_positive {D s m n d k w J A origin : ℕ} {P σ : Type*} [Fintype P] [Fintype σ]
    {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin a.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : Fields s m n a.cells d k w σ) {x : σ → Bool} {old : Fin J → Fin s} {ports : Fin A → Fin n}
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)
    (room : ∀ c, suppliedSize N cell c ≤ a.cellStride) {geo : ℕ → ℕ}
    (hdr : RoutingOutputs.Header frame origin m a.cells J mem) (img : RoutingOutputs.Image F old ports x origin geo)
    (keep : ∀ z, origin ≤ z → z < origin+5*m → mem z = geo z) :
    ∀ i < (H).count, ∀ side, (H).width mem i ≠ 0 →
      (H).cell mem i side < a.cells ∧ mem ((H).relative+2*i+side.toNat)+(H).width mem i ≤ a.cellStride := by
  intro i hi side nz
  obtain ⟨c,hc,bound⟩ := host_ends_supplied a frame mem N cell aux siteID edgeID portID F
    rep codes fit hdr img keep i hi side nz
  exact ⟨hc ▸ c.isLt,bound.trans (room c)⟩

/-- On the published sparse geometry, every owned row comes from a true crossing edge.
Its last supplied lane fits the stride of the physical endpoint's cell. -/
theorem host_ends_geometry {D s m n d k w J A origin : ℕ} {P σ : Type*} [Fintype P] [Fintype σ]
    {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin a.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : Fields s m n a.cells d k w σ) {x : σ → Bool} {old : Fin J → Fin s} {ports : Fin A → Fin n}
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)
    (room : ∀ c, suppliedSize N cell c ≤ a.cellStride) {geo : ℕ → ℕ}
    (hdr : RoutingOutputs.Header frame origin m a.cells J mem) (img : RoutingOutputs.Image F old ports x origin geo)
    (keep : ∀ z, origin ≤ z → z < origin+5*m → mem z = geo z) :
    ∀ i < (H).count, ∀ side, (H).Owned mem i side →
      (H).cell mem i side < a.cells ∧ mem ((H).relative+2*i+side.toNat)+(H).width mem i ≤ a.cellStride :=
  fun i hi side owned => host_ends_positive a frame mem N cell aux siteID edgeID portID F rep codes fit room hdr img keep i hi side owned.1

/-- Containment for the real post-directory host pass. Later stages need only retain
the emitted geometry's cable and offset columns and the writer's bank-pointer column. -/
theorem host_dest_of_publication {D s m n d k w J A origin controls R : ℕ} {P σ : Type*}
    [Fintype P] [Fintype σ] {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin a.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : Fields s m n a.cells d k w σ) {x : σ → Bool} {old : Fin J → Fin s} {ports : Fin A → Fin n}
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)
    (room : ∀ c, suppliedSize N cell c ≤ a.cellStride) {geo input scheduled written : ℕ → ℕ}
    (hdr : RoutingOutputs.Header frame origin m a.cells J mem) (img : RoutingOutputs.Image F old ports x origin geo)
    (keepGeo : ∀ z, origin ≤ z → z < origin+5*m → mem z = geo z) (axis : Fin (a.n+1))
    (pub : CubeArena.DirectoryImage a frame controls axis R input scheduled written)
    (ptr : mem (frame+72) = a.hostDirectory)
    (keepBank : ∀ c < a.cells, mem (a.hostDirectory+c*2+1) = written (a.hostDirectory+c*2+1)) :
    ∀ i < (H).count, ∀ side, (H).Owned mem i side →
      a.cellBank ≤ (H).dest mem i side ∧ (H).dest mem i side+(H).width mem i ≤ a.stop := by
  apply host_dest a frame mem ptr _ (host_ends_geometry a frame mem N cell aux siteID edgeID portID
    F rep codes fit room hdr img keepGeo)
  intro c hc
  rw [Nat.mul_comm 2 c,keepBank c hc]
  exact (pub.hostRows c hc).2

end FiniteEvaluator.CubeAllocation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRoutePreparedEntry
section
/-! # The checked group prefix and the genuine native transmission-data entry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open BorderVNP.Cube CubeHeaderInstall LocalRow CubeArena VPVNP.BurstRAM Transmission Packing.Directory

variable {w R X ticks width : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {s : Bank w} {m : Memory w} {ok : Prop}

/-- All five remaining operands for the cell and pair writers, measured at the raw directory publication. -/
structure DirectoryPointers (a : CubeArena.Layout) (frame controls : ℕ) (m : ℕ → ℕ) : Prop where
  host : m (frame+72)=a.hostDirectory
  pair : m (frame+91)=a.pairDirectory
  controlsAt : m (frame+92)=controls
  bank : m (controls+9)=a.cellBank
  stride : m (controls+10)=a.cellStride

/-- The two actual fixed public operands are read from the joint boot extension. The control
pointer and its two target words are supplied by the published geometry output. -/
theorem DirectoryPointers.of_boot (a : CubeArena.Layout) (old : Fin 81 → Word w)
    (fresh profile gates outputs bits off ell controls : ℕ) {f : BroadcastFrame} {raw : List Bool}
    (h : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs bits off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) raw m)
    (control : readings m ((pub 0).val+92)=controls ∧ readings m (controls+9)=a.cellBank ∧
      readings m (controls+10)=a.cellStride) (room : a.stop < 2^w) :
    DirectoryPointers a (pub 0).val controls (readings m) := by
  obtain ⟨_,_,_,_,pair,host,rec,stop⟩ := a.writer_order
  exact ⟨h.arenaOperand a old fresh profile gates outputs bits off ell rfl (by omega),
    h.arenaOperand a old fresh profile gates outputs bits off ell rfl (by omega),control.1,control.2.1,control.2.2⟩

/-- The two native directory runs preserve the reached schedule and its exact relation
to the original raw rows, including the physical receiving teams and absolute cell addresses. -/
structure NativeEntry (a : CubeArena.Layout) (frame controls : ℕ) (axis : Fin (a.n+1)) (R : ℕ)
    (input original after : ℕ → ℕ) : Prop where
  /-- Actual owner and label-pair images of an intermediate team schedule. -/
  image : ∃ scheduled, GroupWeights.ScheduleResult (weightLayout a frame axis.val) (teamLayout a R) input scheduled ∧
    DirectoryImage a frame controls axis R input scheduled after
  /-- Every protected raw demand and public scalar word comes from the original memory. -/
  low : ∀ j < a.header.header, after j=original j

/-- Both intermediate word memories of the physical directory installers, retaining
the verified property of the checked schedule's returned memory. -/
def DirectorySources (a : CubeArena.Layout) (frame controls : ℕ) (axis : Fin (a.n+1))
    (P : (ℕ → ℕ) → Prop) (w : ℕ) (after : ℕ → ℕ) : Prop :=
  let banks := a.cellWriter frame controls axis
  let pairs := a.pairWriter frame
  ∃ scheduled cells : Memory w, P (readings scheduled) ∧
    readings cells=banks.written (readings scheduled) banks.cells ∧
    PairDirectory.Image pairs (readings cells) pairs.count after

/-- Compose the actual seven-stage checked grouping program with the two directory programs.
The nine-stage code is exactly the prefix executed by the signed evaluator. -/
theorem beforeWriters_test (a : CubeArena.Layout) (controls : ℕ) (axis : Fin (a.n+1)) (input : ℕ → ℕ) (P : (ℕ → ℕ) → Prop)
    (checked : GroupWeights.CheckedFrame (weightLayout a (pub 0).val axis.val) (teamLayout a R) input w X)
    (first : TestRun pub mac (groupPrefix a.n width) s m ticks ok (fun z =>
      GroupWeights.ScheduleResult (weightLayout a (pub 0).val axis.val) (teamLayout a R) input z.mem ∧
      P z.mem ∧ ∀ x < a.header.header, z.mem x=readings m x))
    (pointers : DirectoryPointers a (pub 0).val controls (readings m))
    (two : 2 ≤ a.header.d) (bank : 0 < Cube.Tally.bankWidth a.n a.b a.h a.K a.s)
    (low : (pub 0).val+112 ≤ a.header.header) (ctl : controls+10 < a.header.header) (room : a.stop < 2^w) :
    TestRun pub mac (.block (beforeWriters a.n width)) s m
      (ticks+((CellBanks.setup.slots+a.cells*15+1)+(30+(a.pairWriter (pub 0).val).count*(24+27*(a.n+1)))))
      ok (fun z => NativeEntry a (pub 0).val controls axis R input (readings m) z.mem ∧
        DirectorySources a (pub 0).val controls axis P w z.mem) := by
  let codes := [LabelIndex.directoryProgram,NativeIntervals.prepare,CubePowers.install,CubeHeaderInstall.install a.n width,
    HeaderDecode.program,CubeLengths.minimum,GroupWeights.checkedSchedule]
  let tail := [CellBanks.install,PairDirectory.directory]
  let post := fun z : NatState => NativeEntry a (pub 0).val controls axis R input (readings m) z.mem
    ∧ DirectorySources a (pub 0).val controls axis P w z.mem
  have combined := first.seq (b:=Code.block tail) (ob:=True) (Q:=post) (fun t mt hs => by
    obtain ⟨schedule,property,keep⟩ := hs
    have fs := a.writer_fields (pub 0).val controls axis checked schedule low
      ((keep _ (by omega)).trans pointers.host) ((keep _ (by omega)).trans pointers.pair)
      ((keep _ (by omega)).trans pointers.controlsAt) ((keep _ (by omega)).trans pointers.bank)
      ((keep _ ctl).trans pointers.stride)
    have written := a.directoryPass_run (pub 0).val controls axis R pub mac t mt input schedule rfl fs.1 fs.2 two bank low ctl room
    obtain ⟨es,u,mu,run,cost,img⟩ := written
    obtain ⟨c,mc,_,_,_,rc,rp⟩ := Runs.seq_iff.mp run
    have cell := ((CellBanks.install_run pub mac (a.cellWriter (pub 0).val controls axis) t mt rfl fs.1
      (a.cellWriter_fits (pub 0).val controls axis (by omega) low ctl room)).asTest (by decide)).sound rc
    have im := img.pairRows
    have cm := cell.2
    change readings mc = _ at cm
    rw [← cm] at im
    have bounded : BoundedRun pub mac (.block tail) t mt _ post :=
      ⟨es,u,mu,run,cost,⟨⟨readings mt,schedule,img⟩,fun j hj => (img.beforeHeader j hj).trans (keep j hj)⟩,
        mt,mc,property,cm,im⟩
    exact bounded.asTest (by decide))
  change TestRun pub mac (.block (codes++tail)) s m _ ok post
  constructor
  · intro good
    obtain ⟨es,t,mt,run,cost,out⟩ := combined.complete ⟨good,trivial⟩
    exact ⟨es,t,mt,(Runs.block_append_iff (by simp [codes]) (by simp [tail])).mpr run,cost,out⟩
  · intro es t mt run
    obtain ⟨h,out⟩ := combined.sound ((Runs.block_append_iff (by simp) (by simp [tail])).mp run)
    exact ⟨h.1,out⟩

/-- The actual input state of any returning nine-stage prefix satisfies the native data compiler's
complete arithmetic and column specification. The same statement applies to the forward return. -/
theorem NativeEntry.demand (a : CubeArena.Layout) (controls : ℕ) (axis : Fin (a.n+1)) (input : ℕ → ℕ)
    (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (L : Pins.Layout) (slotted entry : Memory w) (base : ℕ)
    (native : NativeEntry a (pub 0).val controls axis R input
      (readings (Packing.Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp))) (readings entry))
    (pinFrame : Pins.Frame L (readings pub) (readings slotted))
    (pointers : readings slotted ((pub 0).val+8) = base ∧ readings slotted ((pub 0).val+12) = a.records ∧
      readings slotted ((pub 0).val+72) = a.hostDirectory)
    (low : (pub 0).val+112 ≤ base) (endRaw : base+(D.directory pp lp).length*7 ≤ a.header.header)
    (sameTeams : D.teams=L.teams) (fields : 0<D.fields) (tails : D.entries*D.description ≤ D.teams*D.processors*(D.literal/2))
    (rows : (D.directory pp lp).length ≤ a.maxRows) (room : a.stop < 2^w)
    (teams : 0 < L.teams) (processors : D.processors = L.processors) (literal : D.literal = L.literal)
    (inputLow : L.processors*L.stride ≤ a.pairBase) (sub : L.ibase+L.count ≤ a.pairBase)
    {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {widths : I → ℕ}
    (place : BankPlacement D pp lp I cell id widths) (bound : D.DestinationBounds)
    (fitBank : ∀ c, DataSlabs.size cell widths c ≤ a.cellStride) :
    DemandInput a D pp lp (a.receivingOwner (pub 0).val axis R input) pub entry ∧
    (DataWriter.layout (readings pub) (readings entry)).pins=L := by
  obtain ⟨_,_,actual⟩ := native.image
  exact DemandInput.of_publication a L slotted entry base _ pinFrame pointers native.low actual.hostRows low endRaw
    sameTeams fields tails rows room teams processors literal inputLow sub place bound fitBank

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeOriginalDirectory
section
/-! # Retained original-description pairs at the entered signed writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM _root_.OAI.Computability.BorderVNP.Cube Packing RoutingOutputs

/-- After grouping and host installation, each compact private pair retains
both original words, and every host entry gives its complete cell bank. -/
theorem NativeEntry.original_directory {w frame ctl R next origin : ℕ} {ar : CubeArena.Layout}
    {axis : Fin (ar.n+1)} {input after : ℕ → ℕ} (D : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (mid : Memory w)
    (entry : NativeEntry ar frame ctl axis R input (readings (Directory.ISA.publish mid frame next (D.directory pp lp))) after)
    (start : frame+112≤next) (scratch : next+7*D.candidates≤origin)
    (low : controlsBase origin ar.cables ar.cells D.entries (D.teams*D.sites)≤ar.header.header) :
    (∀ j : Fin D.entries, let raw := (bases origin ar.cables ar.cells D.entries).privatePairs
      after (raw+2*j.val)=readings mid (raw+2*j.val) ∧ after (raw+2*j.val+1)=readings mid (raw+2*j.val+1)) ∧
    ∀ c : Fin ar.cells, after (ar.hostDirectory+2*c.val+1)=ar.cellBank+c.val*ar.cellStride := by
  have preserved (z : ℕ) (lo : origin≤z) (hi : z<ar.header.header) : after z=readings mid z := by
    have length := Nat.mul_le_mul_left 7 (D.directory_length_le pp lp)
    exact (entry.low z hi).trans (congrArg Fin.val (CableTriples.published_outside mid frame next (D.directory pp lp) z
      (by omega) (.inr (by omega))))
  constructor
  · intro j raw
    dsimp only [controlsBase,bases] at raw low
    have hj := j.isLt
    dsimp only [raw,bases]
    exact ⟨preserved _ (by omega) (by omega),preserved _ (by omega) (by omega)⟩
  · intro c
    obtain ⟨_,_,directory⟩ := entry.image
    simpa only [Nat.mul_comm 2 c.val] using (directory.hostRows c.val c.isLt).2

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeOpenReadback
section
/-! # Opening the physical cube evaluator on the returned private word

The native owner traversal publishes the true directory count and packet
banks. The four following stages use the actual receiving-cell bank and
packed cable widths. The same cube lookup is ready at the end of the open
phase on every returning path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OpenSuffix

open VPVNP.BurstRAM BorderVNP.Cube RoutingISA

/-- Exact decomposition of the finite evaluator's opening code. -/
theorem openCells_eq {n b h K s : ℕ} {F : Type*} [Fintype F] (table : TableEntry n b h K s → F) :
    openCells table = .seq (CubeDeck.install table) (.seq (TeamRows.ownedGroups n b h K s) code) := rfl

/-- All four suffix stages run without consuming further private choices or sign bits. -/
theorem unsigned : code.unsigned = true := by decide

/-- Readable numerical controls for the receiving cells and compact output arrays. -/
structure Placement (H : Inputs) (a : CubeArena.Layout) (allocated : DiagonalTallyAllocation.BeforeTasks)
    (base : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Frame word 72 points to the real two-word receiving-cell directory. -/
  pointer : mem (base+72) = a.hostDirectory
  /-- Each second directory word is the address of its actual receiving-cell bank. -/
  bank : ∀ c < a.cells, mem (a.hostDirectory+2*c+1)=a.cellBank+c*a.cellStride
  /-- Every owned endpoint of a delivered cable fits the assigned receiving-cell stride. -/
  ends : let host := HostScatter.Layout.fromFrame base mem
    ∀ i < host.count, ∀ side, host.Owned mem i side →
      host.cell mem i side < a.cells ∧ mem (host.relative+2*i+side.toNat)+host.width mem i ≤ a.cellStride
  /-- Compacted per-cell range directory in the report reservation. -/
  ranges : H.bundles.ranges = allocated.ranges
  /-- Six-word bundle rows in the same report reservation. -/
  bundles : H.bundles.output = allocated.bundleTable
  /-- Four-word owned-cell control array. -/
  four : H.control.four = allocated.four
  /-- Six-word owned-cell control array. -/
  six : H.control.six = allocated.six

variable {w n b h K d : ℕ} {F : Type*} (H : Inputs) (a : CubeArena.Layout)
variable (allocated : DiagonalTallyAllocation.BeforeTasks) (deckEnd : ℕ)
variable (P : CubePacket.Inputs n b h K d F) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {r z : Bank w} {mem out : Memory w} {es : List (TeamRAM.Event w)}

/-- Physical receiving-cell geometry and a report reservation anywhere past the
field deck suffice for all the addressed inputs, including on the signed task arena. -/
theorem placed_words (ready : Ready H (pub 0).val (readings mem) w)
    (placed : Placement H a allocated (pub 0).val (readings mem))
    (returned : Runs pub mac code r mem es z out)
    (low : (pub 0).val+112 ≤ a.header.packetBase) (past : a.stop ≤ deckEnd) (start : deckEnd ≤ allocated.start)
    (location : ∀ x, CubePacket.ReadAt P pub x → (∃ j ∈ CubePacket.frameWords, x=(pub 0).val+j) ∨
      (a.header.packetBase ≤ x ∧ x<a.cellBank) ∨ (a.stop ≤ x ∧ x<deckEnd)) :
    ∀ x, CubePacket.ReadAt P pub x → out x=mem x :=
  cube_words H P a deckEnd ready returned low past location
    (CubeAllocation.host_dest a (pub 0).val (readings mem) placed.pointer placed.bank placed.ends)
    (afterDeck_of_allocation H allocated start placed.ranges placed.bundles placed.four placed.six)

/-- On the genuine memory from the owned traversal the padding test supplies
the precise success condition. The remainder uses no private choices, and
its final memory retains the complete lookup. -/
theorem placed_run [Fintype F] (original : CubePacket.Prepared P pub mem)
    (ready : Ready H (pub 0).val (readings mem) w)
    (placed : Placement H a allocated (pub 0).val (readings mem))
    (valid : (Padding.Layout.fromFrame (pub 0).val (readings mem)).Valid (readings mem))
    (low : (pub 0).val+112 ≤ a.header.packetBase) (past : a.stop ≤ deckEnd) (start : deckEnd ≤ allocated.start)
    (location : ∀ x, CubePacket.ReadAt P pub x → (∃ j ∈ CubePacket.frameWords, x=(pub 0).val+j) ∨
      (a.header.packetBase ≤ x ∧ x<a.cellBank) ∨ (a.stop ≤ x ∧ x<deckEnd)) :
    Owned.TraceRun pub mac code r mem [] (H.cost (pub 0).val (readings mem))
      (fun _ mt => readings mt=H.image (pub 0).val (readings mem) ∧ CubePacket.Prepared P pub mt) := by
  obtain ⟨events,last,mt,path,ok,cost,image⟩ := Owned.traceRun_unsigned ((run H ready).complete valid) unsigned
  exact ⟨events,last,mt,path,ok,cost,image,original.transfer P
    (placed_words H a allocated deckEnd P ready placed path low past start location)⟩

end FiniteEvaluator.OpenSuffix

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical FiniteEvaluator RoutingISA VPVNP.BurstRAM DiagonalTallyPacketEmit
open scoped Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R) (t : Fin (R+1))
variable (header profile cells cables maxRows stride : ℕ)
variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
variable (B : DiagonalTallyAllocation.Bounds) (l : TypedTaskBuilder.Layout) (sw bw : ℕ)
variable (pub : Arg → Word w)

local notation "arena" => planArena L R header profile cells cables maxRows stride
local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "number" => Fin.val ∘ V.owners R (Sigma.fst (Prod.fst raw))
local notation "packet" => CubeHeaderInstall.Inputs.packetBase (CubeArena.Layout.header arena)
local notation "single" => CubeArena.Layout.singleBank arena
local notation "A" => bankData V R raw packet single
local notation "scan" => CubeArena.Layout.scanner arena (Fin.val (pub 0)) (Fin.val t) (Fin.val axis) (CubeArena.Layout.rowSelectorBits arena)
local notation "vbase" => CubeArena.Layout.vertexBase arena
local notation "stop" => CubeArena.Layout.publicBase arena
local notation "power" => CubeArena.Layout.powerBase arena
local notation "fresh" => CubeArena.Layout.stop arena
local notation "f" => CubeAllocation.frame arena table B l sw bw (List.length (teamPairs V R raw t))
local notation "dst" => DiagonalTallyAllocation.AfterTasks.ids (CubeAllocation.after arena table B l sw bw)
local notation "ptr" => CubeConstants.idBase fresh L.dimension L.bitWidth L.copies L.alternatives L.supply
local notation "Y" => cubeInputs V R raw t packet f rfl table fresh dst
local notation "deckEnd" => CubeConstants.arenaEnd fresh (CubeDeck.entry table)
local notation "reports" => CubeAllocation.before arena table B

variable (H : OpenSuffix.Inputs)
variable {mac : TeamOpcode.Macros w 8} {r z : Bank w} {es : List (TeamRAM.Event w)} {mem out : Memory w}

/-- Every word needed for the actual routed lookup survives all four stages of
the opening suffix, using the word addresses of its assigned host and report banks. -/
theorem open_cube_words (first : (pub 0).val+112 ≤ header)
    (ready : OpenSuffix.Ready H (pub 0).val (readings mem) w)
    (placed : OpenSuffix.Placement H arena reports (pub 0).val (readings mem))
    (returned : Runs pub mac OpenSuffix.code r mem es z out) :
    ∀ x, CubePacket.ReadAt Y pub x → out x = mem x := by
  have low : (pub 0).val+112 ≤ packet := first.trans (by unfold CubeHeaderInstall.Inputs.packetBase; change header ≤ header+13+2*_+_; omega)
  have past : fresh ≤ deckEnd := by unfold CubeConstants.arenaEnd CubeConstants.idBase; omega
  exact OpenSuffix.placed_words H arena reports deckEnd Y ready placed returned low past le_rfl
    (fun _ read => V.cubeRead_location R raw t header profile cells cables maxRows stride table B l sw bw pub read)

/-- The end of the actual owned-group scan and any return through all remaining
opening instructions together supply the complete pre-cell lookup in its final
word memory. All operand addresses are recovered from the given routed word. -/
theorem cube_ready_after_open (initial : Memory w)
    (observed : CubeTriple.Readback (l:=scan) A number power vbase stop initial mem)
    (boot : CubeDeck.At table f fresh (readings initial))
    (initialFrame : Frame.resident {f with count:=readings initial ((pub 0).val+46)} (readings pub) (readings initial))
    (tableWord : readings initial ((pub 0).val+47)=ptr) (dstWord : readings initial ((pub 0).val+71)=dst)
    (first : (pub 0).val+112 ≤ header) (word : (CubeAllocation.after arena table B l sw bw).packed ≤ 2^w)
    (ready : OpenSuffix.Ready H (pub 0).val (readings mem) w)
    (placed : OpenSuffix.Placement H arena reports (pub 0).val (readings mem))
    (returned : Runs pub mac OpenSuffix.code r mem es z out) :
    CubePacket.Prepared Y pub out ∧ CubePacket.Sources Y (CubeAllocation.tasks arena table B l sw bw) := by
  obtain ⟨original,sources⟩ := V.cube_ready_of_readback R raw t header profile cells cables maxRows stride table B l sw bw
    pub initial mem observed boot initialFrame tableWord dstWord first word
  exact ⟨original.transfer Y (V.open_cube_words R raw t header profile cells cables maxRows stride table B l sw bw
    pub H first ready placed returned),sources⟩

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI
end
