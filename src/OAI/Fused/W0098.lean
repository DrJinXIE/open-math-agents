-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0076
import OAI.Fused.B0370x1
import OAI.Fused.W0016
import OAI.Fused.W0081
import OAI.Fused.W0087
import OAI.Fused.W0035
import OAI.Fused.W0078
import OAI.Fused.W0088
import OAI.Fused.W0064b
import OAI.Computability.BorderVNP.PackedHistoryMeasuredMachine
import OAI.Fused.W0002
import OAI.Computability.BorderVNP.PackedHistoryNormalizedGrid
import OAI.Computability.BorderVNP.PackedHistoryNormalizedGridBirth
import OAI.Fused.W0024
import OAI.Fused.B0305x1
import OAI.Fused.B0339
import OAI.Fused.W0049
import OAI.Fused.W0075
import OAI.Fused.W0044
import OAI.Fused.B0342x1
import OAI.Fused.B0223
import OAI.Fused.B0365
import OAI.Fused.W0080
import OAI.Fused.W0051
import OAI.Fused.W0086

-- SOURCE OAI.Computability.BorderVNP.FragmentTaskRetainedRanks
section
/-! # Task marker ranks on the native geometry and control returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open CellPacketGeometry CellPacketGeometry.LiveWords ParseBatchSort VPVNP.VerifierNetwork
open Packing Packing.CellAddressCircuit GeometryFrameEncoding
open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM RoutingISA.SignedTaskArena

variable {X Y V Z H E I Orig Pins : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype Z] [Fintype H]
    [Fintype E] [Fintype I] [Fintype Pins]
variable {s m n C d k w J P W active reserve v sites cells q : ℕ}
    (F : Fields s m n C d k w (Z ⊕ Bool)) (hk : k ≤ w) (old : Fin J → Fin s) (ports : Fin P → Fin n)
    (controls : Fin v → Fin (2^w)) (sewn : Frame ((X ⊕ Fin reserve) ⊕ V) (Z ⊕ Bool))
    (keep : Frame ((X ⊕ Fin reserve) ⊕ V) H) (hist : Frame (X ⊕ Y) (V ⊕ Unit))
    (ord : Y ≃ Fin active) (fit : active ≤ reserve) (x : X → Bool) (word : Fin reserve → Bool)
variable (T : Template E I Orig sites cells) (up : Frame Pins (Base sites k w E I))
    (anchors : Frame Pins (Fin sites × Fin q)) (baseOwner : Fin sites → Fin cells) (pin : Orig → T.Fields)
    (pad : sites < 2^q) (feed : Frame ((Z ⊕ Bool) ⊕ H) Pins) (hdr preceding bundleBits : ℕ)
variable {pub : Arg → Word W} {mac : TeamOpcode.Macros W 8} {reg after : RoutingISA.Bank W} {mem result : Memory W}
    {fresh dest clock : ℕ} {es : List (TeamRAM.Event W)}
local notation3 "wordBase" => packetBase dest m C J P v
local notation3 "packet" => (T.orderedFrame up anchors baseOwner pin pad wordBase hdr).subst feed

/-- The actual native return of the joined terminal emitter supplies the
numeric task bounds at the published descriptor inverse addresses. The
word-sorted and descriptor-sorted banks occupy different ranges in that
one physical output. -/
theorem packet_return_taskRanks (width : w≤W) (wide : 2^T.chunkDepth ≤ 2^w)
    (run : GeometryReturn pub mac reg mem fresh dest clock
      (emittedWords hist ord fit (emitter F hk old ports (privateControls F old controls packet) sewn keep) x word)
      es after result) :
    (GeometryDirectories.published wordBase T.publicDepth T.chunkDepth cells T.chunkLabels.length
      (RoutingOutputs.controlsBase dest m C J P) preceding bundleBits).MarkerBounds cells (readings result) := by
  let input := branch hist ord fit x word
  let words := (packet_return hk old ports keep hist ord fit x word F controls packet sewn width run).2
  apply T.publishedTaskRanks up anchors baseOwner pin pad wordBase hdr _ preceding bundleBits
    (feed.eval (Sum.elim (sewn.eval input) (keep.eval input))) wide
  intro i
  exact (words i).trans (congrArg value (funext fun j => Frame.subst_eval ..))

/-- The saved index and advice words end before both the 37-word controller
and the actual inverse descriptor bank written by this terminal emitter. -/
theorem packet_reader_floor (floor fresh profile gates words digit m C J P controls p d cells chunks preceding bundleBits : ℕ)
    (before : floor ≤ fresh) :
    let origin := GeometryAdvice.Allocation.dest fresh profile gates words digit
    let ctl := RoutingOutputs.controlsBase origin m C J P
    let dir := GeometryDirectories.published (packetBase origin m C J P controls) p d cells chunks ctl preceding bundleBits
    floor ≤ ctl ∧ floor ≤ dir.sorted := by
  intro origin ctl dir
  have freshOutput : fresh ≤ origin := by dsimp only [origin,GeometryAdvice.Allocation.dest,GeometryAdvice.Allocation.temp]; omega
  have controlsAfter : origin ≤ ctl := by dsimp only [ctl,RoutingOutputs.controlsBase,RoutingOutputs.bases]; omega
  have low := before.trans (freshOutput.trans controlsAfter)
  exact ⟨low, (low.trans (Nat.le_add_right ctl controls)).trans (Nat.le_add_right _ (2^p+2^p))⟩

/-- The native output count places the entire descriptor inverse array after
the controller and before the cube header at the end of reconstruction. -/
theorem packet_descriptor_room {fresh profile gates words digit W m C J P controls p d : ℕ}
    (head geomCells chunks preceding bundleBits : ℕ) (frame : head+112 ≤ fresh) (fixed : 37 ≤ controls)
    (emitted : m*3+(RoutingOutputs.count m C J P+((C+(J+C))+(controls+Total p d))) ≤ words) :
    let origin := GeometryAdvice.Allocation.dest fresh profile gates words digit
    let ctl := RoutingOutputs.controlsBase origin m C J P
    let dir := GeometryDirectories.published (packetBase origin m C J P controls) p d geomCells chunks ctl preceding bundleBits
    head+112 ≤ dir.sorted ∧ ctl+37 ≤ dir.sorted ∧ dir.sorted+2*dir.padded ≤ GeometryAdvice.Allocation.stop fresh profile gates words digit W := by
  intro origin ctl dir
  have first : fresh ≤ origin := by dsimp only [origin,GeometryAdvice.Allocation.dest,GeometryAdvice.Allocation.temp]; omega
  have originCtl : origin ≤ ctl := by
    dsimp only [ctl,RoutingOutputs.controlsBase,RoutingOutputs.bases]
    omega
  have afterCtl : ctl+37 ≤ dir.sorted := by
    change ctl+37 ≤ ctl+controls+(2^p+2^p)
    exact (Nat.add_le_add_left fixed ctl).trans (Nat.le_add_right ..)
  refine ⟨frame.trans (first.trans (originCtl.trans ((Nat.le_add_right ..).trans afterCtl))),afterCtl,?_⟩
  have finish : dir.sorted+2*dir.padded = origin+
      (m*3+(RoutingOutputs.count m C J P+((C+(J+C))+(controls+Total p d)))) := by
    dsimp only [dir,GeometryDirectories.published,packetBase,descriptorBank,ctl,RoutingOutputs.controlsBase,
      RoutingOutputs.bases,RoutingOutputs.count,Total]
    ring
  rw [finish]
  apply (Nat.add_le_add_left emitted origin).trans
  change origin+words ≤ origin+words+_+_
  exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)

end PackedHistoryCircuit.Retained

namespace RoutingISA.SignedTaskArena

open FiniteEvaluator VPVNP.BurstRAM Packing

/-- The actual private-slot writes and the compacted seven-word demand rows
preserve the inverse bank, which follows all original and live pair slots. -/
theorem GeometryDirectories.MarkerBounds.after_directory {g : GeometryDirectories} {cells width frame origin edges C next gap : ℕ}
    (D : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) {profile placed : Memory width}
    (ranks : g.MarkerBounds cells (readings profile))
    (slots : (RoutingOutputs.privateLayout frame origin edges C D.entries D.description gap).Image
      (readings profile) D.entries (readings placed))
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin)
    (before : RoutingOutputs.controlsBase origin edges C D.entries (D.teams*D.sites) ≤ g.sorted) :
    g.MarkerBounds cells (readings (Directory.ISA.publish placed frame next (D.directory pp lp))) := by
  let ctl := RoutingOutputs.controlsBase origin edges C D.entries (D.teams*D.sites)
  change ctl ≤ g.sorted at before
  have used := Nat.mul_le_mul_left 7 (D.directory_length_le pp lp)
  apply ranks.retained le_rfl
  intro a lower _
  have addr : a = ctl+(a-ctl) := by omega
  rw [addr]
  exact congrArg Fin.val (PackedHistoryCircuit.directoryPublished_control (live := D.teams*D.sites)
    (D.directory pp lp) slots low (by omega) (a-ctl))

variable {g : GeometryDirectories} {cells count w : ℕ} (t : Layout)
    {team frame offsets ctl live ports bundles b : ℕ} (owner : Fin bundles → Fin t.cube.cells)
    (header : Fin bundles → BottomReports.BundleHeader)
local notation3 "opening" => t.openInputs team frame offsets ctl live ports bundles b owner header

/-- Ownership, host scatter, the compact bundle writer and the actual cell
control writer preserve the earlier inverse descriptor rank columns. -/
theorem Layout.open_return_markerBounds {initial written : ℕ → ℕ} {input output : Memory w}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {regs endRegs : Bank w} {es : List (TeamRAM.Event w)}
    (base : (pub 0).val=frame)
    (retention : CubeAllocation.HostRetention t.cube frame initial written (readings input))
    (place : OpenSuffix.Placement opening t.cube t.before frame (readings input))
    (ready : OpenSuffix.Ready opening frame (readings input) w)
    (run : Runs pub mac OpenSuffix.code regs input es endRegs output)
    (ranks : g.MarkerBounds cells initial) (size : count ≤ cells)
    (lo : frame+112 ≤ g.sorted+g.padded) (hi : g.sorted+2*g.padded ≤ t.cube.header.header) :
    g.MarkerBounds count (readings output) := by
  have real : OpenSuffix.Ready opening (pub 0).val (readings input) w := base ▸ ready
  have image := ((OpenSuffix.run opening real).sound run).2
  change readings output= (opening).image (pub 0).val (readings input) at image
  have upper := t.open_table_order.1
  apply ranks.retained size
  intro a low high
  rw [image,base,t.open_image_low owner header place a (by omega) (by omega)]
  exact retention.lower a (high.trans_le hi) (by omega) (by omega)

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentTaskReportPublication
section
/-! # Physical task-source geometry of every returned native report tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.FragmentRows RoutingISA.SignedTaskArena
open Packing Packing.RoutingOutputs GeometryAdvice DiagonalTallyAllocation

variable {a : SignedTaskArena.Layout} {w : ℕ} {pub : Arg → Word w} {m : Memory w}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {banks : CellBanks.Layout}
    {description fresh profile gates outputs bits J A descriptorColumn : ℕ}

local notation "frame" => readings pub 0
local notation "origin" => Allocation.dest fresh profile gates outputs bits
local notation "offsets" => Bases.ends (bases origin a.cube.cables a.cube.cells J)
local notation "ctl" => controlsBase origin a.cube.cables a.cube.cells J A
local notation "dir" => GeometryDirectories.mk a.p.sorted a.p.padded a.p.stops a.p.bundlePayload a.p.bundleInverse

/-- At each tape's genuine native report return, the geometry columns,
descriptor inverse and report extent publication give the exact task source
certificate used by the subsequent fragment and task builder. -/
theorem reportReturn_task_geometry
    (alloc : ReportAllocation a.before a.after banks l cs q) (seed : PreparedReportInput pub m cs q description)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (tape : ReportTape cs)
    (start : frame+112 ≤ fresh) (cap : a.cube.cells ≤ a.p.report.cells)
    (total : a.cube.cables*3+(RoutingOutputs.count a.cube.cables a.cube.cells J A+
      ((a.cube.cells+(J+a.cube.cells))+(37+(descriptorColumn+2*a.p.padded)))) ≤ outputs)
    (cube : a.cube.header.header=Allocation.stop fresh profile gates outputs bits w)
    (sorted : a.p.sorted=ctl+37+descriptorColumn)
    (ranks : (dir).MarkerBounds a.cube.cells (readings m))
    (frameAt : l.frame=frame) (bank : banks.bankStart=a.cube.cellBank)
    (cells : banks.cells=a.cube.cells) (stride : banks.stride=a.cube.cellStride)
    (counts : ∀ r∈cs, readings m (offsets+2*a.cube.cables+r.number)=r.supplied)
    (full : ∀ c : Fin banks.cells, readings m (offsets+2*a.cube.cables+c.val)≤banks.stride)
    (blank : ∀ c : Fin banks.cells, readings m (a.before.tailWidths+c.val)=0) :
    a.SparsePlacement frame ctl ∧ TaskSourceGeometry a frame offsets ctl (readings (reportReturnEquiv seed mac reg tape).val.2.2) := by
  have low : frame+112 ≤ origin := by dsimp only [Allocation.dest,Allocation.temp]; omega
  have endGeom : origin+outputs ≤ a.cube.header.header := by
    rw [cube]; dsimp only [Allocation.stop,Allocation.packed,Allocation.dense]; omega
  have hBank := a.open_table_order.1
  have ends : frame+112 ≤ offsets ∧ offsets+2*a.cube.cables+a.cube.cells ≤ ctl ∧
      ctl+37+descriptorColumn+2*a.p.padded ≤ origin+outputs := by
    dsimp only [controlsBase,bases,RoutingOutputs.count] at total ⊢
    omega
  have r := alloc.reportReturn_markerBounds seed mac reg tape dir ranks le_rfl
    (by change l.frame+35 < a.p.sorted+a.p.padded; omega)
    (by change a.p.sorted+2*a.p.padded ≤ banks.bankStart; omega)
  have ext := reportReturnEquiv_task_extents alloc seed mac reg tape offsets cells stride
    (by omega) (by omega) counts full blank
  exact task_geometry_of_publication a _ start cap total cube sorted r.markers r.ranks ext

/-- At each tape's genuine native report return, the geometry columns,
descriptor inverse and report extent publication give the exact task source
certificate used by the subsequent fragment and task builder. -/
theorem reportReturn_task_geometry_owned
    (alloc : ReportAllocation a.before a.after banks l cs q) (seed : PreparedReportInput pub m cs q description)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (tape : ReportTape cs)
    (start : frame+112 ≤ fresh) (cap : a.cube.cells ≤ a.p.report.cells)
    (total : a.cube.cables*3+(RoutingOutputs.count a.cube.cables a.cube.cells J A+
      ((a.cube.cells+(J+a.cube.cells))+(37+(descriptorColumn+2*a.p.padded)))) ≤ outputs)
    (cube : a.cube.header.header=Allocation.stop fresh profile gates outputs bits w)
    (sorted : a.p.sorted=ctl+37+descriptorColumn)
    (ranks : (dir).MarkerBounds a.cube.cells (readings m))
    (frameAt : l.frame=frame) (bank : banks.bankStart=a.cube.cellBank)
    (stride : banks.stride=a.cube.cellStride)
    (counts : ∀ r∈cs, readings m (offsets+2*a.cube.cables+r.number)=r.supplied)
    (team : ℕ) (roster : ∀ c<a.cube.cells, readings m (a.cube.hostDirectory+2*c)=team → ∃ r∈cs,r.number=c) :
    a.SparsePlacement frame ctl ∧ TaskSourceGeometry a frame offsets ctl (readings (reportReturnEquiv seed mac reg tape).val.2.2) (some team) := by
  have low : frame+112 ≤ origin := by dsimp only [Allocation.dest,Allocation.temp]; omega
  have endGeom : origin+outputs ≤ a.cube.header.header := by
    rw [cube]; dsimp only [Allocation.stop,Allocation.packed,Allocation.dense]; omega
  have hBank := a.open_table_order.1
  have ends : frame+112 ≤ offsets ∧ offsets+2*a.cube.cables+a.cube.cells ≤ ctl ∧
      ctl+37+descriptorColumn+2*a.p.padded ≤ origin+outputs := by
    dsimp only [controlsBase,bases,RoutingOutputs.count] at total ⊢
    omega
  have r := alloc.reportReturn_markerBounds seed mac reg tape dir ranks le_rfl
    (by change l.frame+35 < a.p.sorted+a.p.padded; omega)
    (by change a.p.sorted+2*a.p.padded ≤ banks.bankStart; omega)
  obtain ⟨_,_,_,_,_,_,power,powers,group,owner,pairs,hosts,_⟩ := a.cube.group_order
  have first := a.cube.group_order.1
  have hostEnd := a.open_table_order.2.1
  have ext := reportReturnEquiv_owned_extents alloc seed mac reg tape offsets team stride (by omega) (by omega)
    (by omega) (by omega) counts roster
  exact task_geometry_of_publication_at a _ (some team) start cap total cube sorted r.markers r.ranks ext

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryNormalizedSelected
section
/-! # Realizing the physical processor on every sufficiently large input length -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Adaptive Packing PublicCapacity
open Diagonal TeamScales Filter EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}

private theorem transfer_width {X : Type} {f g : Fintype X} {n m : ℕ}
    (h : @Fintype.card X f*n ≤ m) : @Fintype.card X g*n ≤ m :=
  (Subsingleton.elim f g) ▸ h

set_option maxHeartbeats 1500000 in
/-- On the physical processor ranges, every epoch is compiled from its actual
receipts. The global record, word and row bounds are discharged at the
calibrated cover depths, uniformly for every processor count and free port list. -/
theorem eventually_compiled (S : SiteSchedule e) (hm : 0 < m) {a x : ℕ} (scales : EpochScales S a x)
    (physical : ∀ d ≥ S.floor, S.FitsLevels d ∧ S.HasLeaves d ∧ S.RunsEnriched.{max 1 u,u} d) :
    ∃ A a₀ B b C p : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      ∀ base : ℕ, 1+base ≤ TeamScales.width n (1/2:ℝ) →
      ∀ (P : Type) [Fintype P] (bits : P → ℕ),
        let T := epochs scales.τ n
        let start := CoverScale.initialDepth (Cube D) r n
        let w := 60*logWidth r n
        ∃ deep : S.floor+1+S.drop*T ≤ start,
        ∃ R : Compiled bits deep (boundaryBudget S base) (innerCap S base) w, ∀ t (ht : t<T),
          let d := offset S start t
          (R.machine t ht).pre.size ≤ startCost (Fintype.card (Cube D)) (interiors S) A a₀ (fan S)
            (S.high d) w (boundaryShape S start t) ∧
          (R.machine t ht).post.size ≤ finishCost B b d w (boundaryShape S start (t+1)) ∧
          ∀ i : Fin S.rounds, ((R.machine t ht).step i.val i.isLt).size+(2*S.fanIn+4)+
            Fintype.card (Shortening.PublicDenseReceipt.Words
              (Shortening.PublicDenseReceipt.Seed (S.source.pattern i).bins (S.level d (i.val+1))) e.count w) ≤
            rowWork C (CoverScale.sites (Cube D) start) (logWidth r n) p ((before S start t i).parallel S.fanIn) := by
  obtain ⟨A,a₀,B,b,assemble⟩ := Boundary.epoch_of_nodes S
  obtain ⟨C,p,make⟩ := eventually_epoch_nodes.{u,0} S hm scales
  refine ⟨A,a₀,B,b,C,p,?_⟩
  filter_upwards [make,eventually_offsets S scales,eventually_record_words S scales,
    eventually_ranges S scales (fun _ => 0) (fun _ => 0)] with n compile room records ranges
  intro r hr base hbase P fp bits T start w
  have deep : S.floor+1+S.drop*T ≤ start := (room r hr).1
  choose node nodeRun nodeCost using fun (t : ℕ) (ht : t<T) =>
    compile r hr t ht (P := Port (fan S) P t) (bits := Adaptive.width bits (fan S) t)
  have build (t : ℕ) (ht : t<T) := by
    let d := offset S start t
    let v := fun j => (before S start t j).sites
    let edges := fun j => (before S start t j).edges
    obtain ⟨level,leaves,runs⟩ := physical d (levels S deep ht).1
    obtain ⟨startFits,endFits⟩ := boundary_fits S ((ranges r hr).2 t ht)
    exact assemble deep ht level leaves runs (boundaryShape S start) (boundaryBudget S base)
      v edges (innerCap S base t) w rfl rfl rfl startFits endFits (inner_zero S base t).symm.le
      (boundary_next S base t).le P bits (node t ht) (fun _ => (2*n*r)^2) (nodeRun t ht)
      (fun i => transfer_width (X := Cube D → Deck (S.level d i.val+1))
        (records r hr base hbase t ht i.val i.isLt.le)) (inner_next S base t)
  choose atLevel costs using build
  let R : Compiled bits deep (boundaryBudget S base) (innerCap S base) w := ⟨node,atLevel⟩
  refine ⟨deep,R,fun t ht => ⟨(costs t ht).1,(costs t ht).2,?_⟩⟩
  intro i
  rw [R.node_size]
  exact nodeCost t ht i

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryRealizedSchedule
section
/-! # The full realized Boolean history on the calibrated site schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Adaptive Packing PublicCapacity
open Diagonal TeamScales Filter EnrichedOuter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The actual gate and guess size of the concrete calibrated machine, including
subdivision, all selected source frames, terminal motion and the repeated grid
initializer. The schedule chooses all these gate lists before the child's
field tables and before any histogram word is supplied. -/
def WithinHistoryBudget {P : Type} [Fintype P] (bits : P → ℕ) {r n start T : ℕ}
    (deep : S.floor+1+S.drop*T ≤ start) (base Q : ℕ)
    (R : Compiled bits deep (boundaryBudget S base) (innerCap S base) (60*logWidth r n)) : Prop :=
  ∀ {σ : Type} [Fintype σ]
    (f : Frame σ (Boundary.Pins S start (boundaryShape S start) (60*logWidth r n) 0)), f.size≤2 →
    ((Q*(compile R.machine.steps T le_rfl (repeatLeaf (fan S) f T)).size+
      Fintype.card (Slot (fan S) (Machine.Guess S start (fun _ _ => 60*logWidth r n)) T) : ℕ) : ℝ) <
      r*(n:ℝ)^(92/100:ℝ)

set_option maxHeartbeats 1100000 in
/-- Every sufficiently large admissible processor obtains a concrete machine.
Its gate estimate uses the actual measured boundary and source frames supplied
by compilation, and every count pin is charged once at its own node. -/
theorem eventually_realized_sizes (hm : 0 < m) {a x : ℕ} (scales : EpochScales S a x)
    (physical : ∀ d ≥ S.floor, S.FitsLevels d ∧ S.HasLeaves d ∧ S.RunsEnriched.{max 1 u,u} d) (Q : ℕ) :
    ∃ A a₀ B b J j : ℕ, ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      ∀ base : ℕ, 1+base ≤ TeamScales.width n (1/2:ℝ) → ∀ (P : Type) [Fintype P] (bits : P → ℕ),
        let T := epochs scales.τ n
        let start := CoverScale.initialDepth (Cube D) r n
        ∃ deep : S.floor+1+S.drop*T ≤ start,
        ∃ R : Compiled bits deep (boundaryBudget S base) (innerCap S base) (60*logWidth r n),
          Machine.LocalSizes (r:=r) (n:=n) A a₀ B b J j R.machine ∧
          WithinHistoryBudget S (n:=n) (r:=r) bits deep base Q R := by
  obtain ⟨A,a₀,B,b,J,j,source⟩ := eventually_compiled S hm scales physical
  obtain ⟨ω,hω,work⟩ := Machine.eventually_machine_history S A a₀ B b J j Q scales
  refine ⟨A,a₀,B,b,J,j,ω,hω,?_⟩
  filter_upwards [source,work] with n comp bound
  intro r hr room base small P fp bits T start
  obtain ⟨deep,R,raw⟩ := comp r hr base small P bits
  refine ⟨deep,R,?_⟩
  let w := 60*logWidth r n
  have localSize : Machine.LocalSizes (r:=r) (n:=n) A a₀ B b J j R.machine := by
    constructor
    · exact fun t ht => (raw t ht).1
    · exact fun t ht => (raw t ht).2.1
    · intro t ht i hi
      exact (Nat.le_add_right _ _).trans ((raw t ht).2.2 ⟨i,hi⟩)
    · intro t ht i hi
      let z : Fin S.rounds := ⟨i,hi⟩
      have pins := (Fintype.card_congr (Physical.pinEquiv (I := Cube D) (e := e)
        (B := fun i => (S.source.pattern i).bins.Bin) (depth := S.level (offset S start t))
        (fun _ => w) z)).symm
      exact pins.le.trans ((Nat.le_add_left _ _).trans ((raw t ht).2.2 z))
  refine ⟨localSize,?_⟩
  intro σ inst f hf
  exact bound r hr room deep P bits (Boundary.Pins S start (boundaryShape S start) w)
    (fun t => S.source.StatePins S.last (S.high (offset S start t))
      (fun j => (before S start t j).sites) (fun j => (before S start t j).edges) w)
    (Boundary.Good (S:=S) (start:=start) (shape:=boundaryShape S start) (bits:=bits) (w:=w) (boundaryBudget S base))
    R.machine localSize f hf

set_option maxHeartbeats 1100000 in
/-- The calibrated compiler realizes the full physical histogram circuit at every sufficiently large processor length. -/
theorem eventually_realized_history (hm : 0 < m) {a x : ℕ} (scales : EpochScales S a x)
    (physical : ∀ d ≥ S.floor, S.FitsLevels d ∧ S.HasLeaves d ∧ S.RunsEnriched.{max 1 u,u} d) (Q : ℕ) :
    ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      ∀ base : ℕ, 1+base ≤ TeamScales.width n (1/2:ℝ) → ∀ (P : Type) [Fintype P] (bits : P → ℕ),
        let T := epochs scales.τ n
        let start := CoverScale.initialDepth (Cube D) r n
        ∃ deep : S.floor+1+S.drop*T ≤ start,
        ∃ R : Compiled bits deep (boundaryBudget S base) (innerCap S base) (60*logWidth r n),
          WithinHistoryBudget S (n:=n) (r:=r) bits deep base Q R := by
  obtain ⟨A,a₀,B,b,J,j,ω,hω,haveR⟩ := eventually_realized_sizes S hm scales physical Q
  refine ⟨ω,hω,?_⟩
  filter_upwards [haveR] with n result
  intro r hr room base small P fp bits T start
  obtain ⟨deep,R,_,bound⟩ := result r hr room base small P bits
  exact ⟨deep,R,bound⟩

/-- A concrete calibrated schedule exists before the epoch parameters, batch
length, processor count and all input/output fields. At every sufficiently
large admissible size its actual enriched history meets the strict rate. -/
theorem exists_realized_schedule (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ S : SiteSchedule e, ∀ {a x : ℕ} (scales : EpochScales S a x) (Q : ℕ),
      ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
        ∀ base : ℕ, 1+base ≤ TeamScales.width n (1/2:ℝ) → ∀ (P : Type) [Fintype P] (bits : P → ℕ),
          let T := epochs scales.τ n
          let start := CoverScale.initialDepth (Cube D) r n
          ∃ deep : S.floor+1+S.drop*T ≤ start,
          ∃ R : Compiled bits deep (boundaryBudget S base) (innerCap S base) (60*logWidth r n),
            WithinHistoryBudget S (n:=n) (r:=r) bits deep base Q R := by
  obtain ⟨S,physical⟩ := exists_enriched_executions.{max 1 u,u} e hm
  exact ⟨S,fun scales Q => eventually_realized_history S hm scales physical Q⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkGeometryCosts
section
/-! # Geometric cost receipts on the actual selected processor rectangles -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Adaptive Packing PublicCapacity
open Diagonal TeamScales Filter EnrichedOuter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
variable {P : Type} [Fintype P] {bits : P → ℕ} {r n start T : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
variable (R : Compiled bits deep budget cap (60*logWidth r n))

/-- The actual geometric gate lists, child guards and count pins of one chosen processor
obey a single uniform bound per reserved site, cable and tile. -/
structure Compiled.GeometryRows (A p : ℕ) : Prop where
  pre : ∀ t ht, (R.atLevel t ht).pre.size ≤ rowWork A (CoverScale.sites (Cube D) start)
    (logWidth r n) p (boundaryShape S start t)
  post : ∀ t ht, (R.atLevel t ht).post.size ≤ rowWork A (CoverScale.sites (Cube D) start)
    (logWidth r n) p (boundaryShape S start (t+1))
  nodes : ∀ t ht (i : Fin S.rounds),
    (R.nodes t ht i).size+(2*S.fanIn+4)+Fintype.card (Count S start t (fun _ => 60*logWidth r n) i.val) ≤
      rowWork A (CoverScale.sites (Cube D) start) (logWidth r n) p ((before S start t i).parallel S.fanIn)

/-- Increase the common cost coefficient or degree, preserving a per-row upper bound. -/
theorem rowWork_mono {A B p q V L : ℕ} (s : Shape) (hl : 1 ≤ L) (coef : A ≤ B) (exp : p ≤ q) :
    rowWork A V L p s ≤ rowWork B V L q s :=
  Nat.mul_le_mul (Nat.mul_le_mul_right _ coef) (Nat.pow_le_pow_right hl exp)

/-- The processor word range absorbs both geometric boundary polynomials. The
same constants apply to every previously selected compilation with these local receipts. -/
theorem eventually_geometryRows_of_localSizes (S : SiteSchedule e) {a x : ℕ} (scales : EpochScales S a x)
    (A a₀ B b J j : ℕ) :
    ∃ F u : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let T := epochs scales.τ n
      let start := CoverScale.initialDepth (Cube D) r n
      ∀ (deep : S.floor+1+S.drop*T ≤ start) {P : Type} [Fintype P] {bits : P → ℕ}
        {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} (R : Compiled bits deep budget cap (60*logWidth r n)),
        Machine.LocalSizes (r:=r) (n:=n) A a₀ B b J j R.machine → R.GeometryRows (r:=r) (n:=n) F u := by
  obtain ⟨H,h,bound⟩ := boundary_costs (Cube D) 60 (Fintype.card (Cube D)) (interiors S) A a₀ B b (fan S)
  refine ⟨H+2*J,max h j,?_⟩
  filter_upwards [eventually_boundaries S scales,eventually_ge_atTop 1] with n rows hn
  intro r hr T start deep P _ bits budget cap R raw
  have hL : 1 ≤ logWidth r n := by
    rw [public_logWidth]
    exact (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hn hr] : 2≤2*n*r)).trans' (by decide)
  constructor
  · intro t ht
    have hd : S.high (offset S start t) ≤ start+1 := by
      rw [(levels S deep ht).2.2]
      dsimp [EnrichedOuter.depth]
      omega
    have geom := (bound (z:=start+1) (boundaryShape S start t) hr hn ((rows r hr).1 t ht.le) hd le_rfl).1
    exact (raw.subdivision t ht).trans (geom.trans (rowWork_mono _ hL (by omega) (le_max_left ..)))
  · intro t ht
    have hd : offset S start t ≤ start+1 := by dsimp [offset,EnrichedOuter.depth]; omega
    have geom := (bound (z:=start+1) (boundaryShape S start (t+1)) hr hn ((rows r hr).1 (t+1) ht) hd le_rfl).2
    exact (raw.terminal t ht).trans (geom.trans (rowWork_mono _ hL (by omega) (le_max_left ..)))
  · intro t ht i
    have gates := raw.round t ht i.val i.isLt
    rw [R.node_size t ht i] at gates
    let sub := (before S start t i).parallel S.fanIn
    let W := rowWork J (CoverScale.sites (Cube D) start) (logWidth r n) j sub
    have add := Nat.add_le_add gates (raw.counts t ht i.val i.isLt)
    have twice : W+W = rowWork (2*J) (CoverScale.sites (Cube D) start) (logWidth r n) j sub := by
      unfold W rowWork; ring
    exact add.trans (twice.le.trans (rowWork_mono sub hL (by omega) (le_max_right ..)))

/-- All calibrated processors have a single selected compilation realizing the geometric
semantics and uniform rectangular costs. Its gate bounds can be reused when emitting
additional width columns from these same named nodes. -/
theorem eventually_compiled_geometryRows (S : SiteSchedule e) (hm : 0 < m) {a x : ℕ} (scales : EpochScales S a x)
    (physical : ∀ d ≥ S.floor, S.FitsLevels d ∧ S.HasLeaves d ∧ S.RunsEnriched.{1,0} d) :
    ∃ A p : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      ∀ base : ℕ, 1+base ≤ TeamScales.width n (1/2:ℝ) →
      ∀ (P : Type) [Fintype P] (bits : P → ℕ),
        let T := epochs scales.τ n
        let start := CoverScale.initialDepth (Cube D) r n
        ∃ deep : S.floor+1+S.drop*T ≤ start,
        ∃ R : Compiled bits deep (boundaryBudget S base) (innerCap S base) (60*logWidth r n),
          R.GeometryRows (n:=n) (r:=r) A p := by
  obtain ⟨A,a₀,B,b,J,j,make⟩ := eventually_compiled S hm scales physical
  obtain ⟨F,u,measure⟩ := eventually_geometryRows_of_localSizes S scales A a₀ B b J j
  refine ⟨F,u,?_⟩
  filter_upwards [make,measure] with n comp cost
  intro r hr base hbase P _ bits T start
  obtain ⟨deep,R,raw⟩ := comp r hr base hbase P bits
  refine ⟨deep,R,cost r hr deep R ?_⟩
  refine ⟨fun t ht => (raw t ht).1,fun t ht => (raw t ht).2.1,?_,?_⟩
  · intro t ht i hi
    exact (Nat.le_add_right _ _).trans ((raw t ht).2.2 ⟨i,hi⟩)
  · intro t ht i hi
    have pins := (Fintype.card_congr (Physical.pinEquiv (I := Cube D) (e := e)
      (B := fun i => (S.source.pattern i).bins.Bin) (depth := S.level (offset S start t))
      (fun _ => 60*logWidth r n) ⟨i,hi⟩)).symm
    exact pins.le.trans ((Nat.le_add_left _ _).trans ((raw t ht).2.2 ⟨i,hi⟩))

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistorySeedPlan
section
/-! # The complete geometric history on the actual repeated private grid -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch Packing Shortening PublicCapacity Diagonal Diagonal.ExternalSew
open TeamScales Filter EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

local notation "axes" => Fintype.card (Cube D)
local notation "degree" => Fintype.card (DeckGrid.Direction axes)

/-- The realized geometry circuit uses the actual grouped seed port type,
real channel width and immutable tape length on the chosen bottom cover. -/
structure SeedPlan (n r d T copies headerFactor Q : ℕ) where
  /-- Every selected epoch is above the preparation cutoff. -/
  deep : S.floor+1+S.drop*T ≤ d+1
  /-- Concrete compiled sparse histories for the repeated physical grouped grid. -/
  compiled : Compiled (fun _ : Fin (GridHosts.tileCount axes d) => copies*GridHosts.inputBlockWidth r n axes d) deep
    (boundaryBudget S (initialMass (D:=D) n r d copies headerFactor))
    (innerCap S (initialMass (D:=D) n r d copies headerFactor)) (60*logWidth r n)
  /-- Exact initial grid identifiers fit in the common processor word. -/
  fits : GridHosts.tileCount axes d ≤ 2^(60*logWidth r n)
  /-- Every repeated channel width fits in that word. -/
  small : copies*DeckGrid.seedChannelWidth n r axes d < 2^(60*logWidth r n)
  /-- The complete concrete gate list and literal profile bits fit the execution budget. -/
  within : WithinHistoryBudget S (r:=r) (n:=n) _ deep (initialMass (D:=D) n r d copies headerFactor) Q compiled

/-- All geometry programs and their word fits are realized on the true bottom
grid at the selected cover depth. The global seed budget follows from the
publicly padded one-copy tape and physical channel lengths on that grid. -/
theorem eventually_measured_seed (hm : 0 < m) {a x : ℕ} (scales : EpochScales S a x)
    (physical : ∀ d ≥ S.floor, S.FitsLevels d ∧ S.HasLeaves d ∧ S.RunsEnriched.{max 1 u,u} d)
    (headerFactor Q : ℕ) :
    ∃ A a₀ B b J j : ℕ, ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      ∃ plan : SeedPlan S n r (CoverScale.initialDepth (Cube D) r n-1) (epochs scales.τ n)
        (TeamScales.width n scales.α) headerFactor Q,
          Machine.LocalSizes (r:=r) (n:=n) A a₀ B b J j plan.compiled.machine := by
  obtain ⟨A,a₀,B,b,J,j,u,hu,realized⟩ := eventually_realized_sizes S hm scales physical Q
  obtain ⟨v,hv,words⟩ := eventually_initial_words S scales headerFactor
  refine ⟨A,a₀,B,b,J,j,min u v,lt_min hu hv,?_⟩
  filter_upwards [realized,words,eventually_ge_atTop 1] with n haveR fit hn
  intro r hr room
  let start := CoverScale.initialDepth (Cube D) r n
  let d := start-1
  let T := epochs scales.τ n
  let copies := TeamScales.width n scales.α
  let base := initialMass (D:=D) n r d copies headerFactor
  have depth_eq : d+1=start := by
    have hs : 1 ≤ start := Nat.succ_pos _
    dsimp only [d]; omega
  have stretch (i : ℝ) (hi : min u v ≤ i) : (r:ℝ)≤2^((n:ℝ)^i) :=
    room.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1≤(n:ℝ)) hi))
  obtain ⟨hbase,tiles,edges⟩ := fit r hr (stretch v (min_le_right ..))
  let bits := fun _ : Fin (GridHosts.tileCount axes d) => copies*GridHosts.inputBlockWidth r n axes d
  obtain ⟨deep,R,localSize,budget⟩ := haveR r hr (stretch u (min_le_left ..)) base hbase _ bits
  have machine : ∃ h : S.floor+1+S.drop*T ≤ d+1,
      ∃ C : Compiled bits h (boundaryBudget S base) (innerCap S base) (60*logWidth r n),
        Machine.LocalSizes (r:=r) (n:=n) A a₀ B b J j C.machine ∧ WithinHistoryBudget S (r:=r) (n:=n) bits h base Q C := by
    rw [depth_eq]
    exact ⟨deep,R,localSize,budget⟩
  obtain ⟨h,C,localC,hC⟩ := machine
  exact ⟨⟨h,C,tiles,edges,hC⟩,localC⟩

/-- All geometry programs and their word fits are realized on the true bottom
grid at the selected cover depth. The global seed budget follows from the
publicly padded one-copy tape and physical channel lengths on that grid. -/
theorem eventually_seed_plan (hm : 0 < m) {a x : ℕ} (scales : EpochScales S a x)
    (physical : ∀ d ≥ S.floor, S.FitsLevels d ∧ S.HasLeaves d ∧ S.RunsEnriched.{max 1 u,u} d)
    (headerFactor Q : ℕ) :
    ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      Nonempty (SeedPlan S n r (CoverScale.initialDepth (Cube D) r n-1) (epochs scales.τ n)
        (TeamScales.width n scales.α) headerFactor Q) := by
  obtain ⟨A,a₀,B,b,J,j,ω,hω,run⟩ := eventually_measured_seed S hm scales physical headerFactor Q
  refine ⟨ω,hω,?_⟩
  filter_upwards [run] with n h
  intro r hr room
  obtain ⟨plan,_⟩ := h r hr room
  exact ⟨plan⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistorySeedExecution
section
/-! # Accepted physical histories of the actual repeated verifier grid -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Shortening.Adaptive BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Packing.PhysicalEpochs
open Packing.DeckGrid Diagonal Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire
open VPVNP VPVNP.ParseGrammar VPVNP.VerifierNetwork EnrichedOuter TeamScales
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams t pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r t pins link inner n Edge)

local notation "axes" => Fintype.card (Cube D)
local notation "degree" => Fintype.card (Direction axes)
local notation "W" => 60*logWidth r n
local notation "tileWidth" => GridHosts.inputBlockWidth r n axes d
local notation "mass" => initialMass (D:=D) n r d copies headerFactor
local notation "budget" => boundaryBudget S mass
local notation "cap" => seedBoxCapacity n r axes d degree
local notation "dB" => seedDescriptionWidth n r axes d (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
local notation "outerPins" => Boundary.Pins S (d+1) (boundaryShape S (d+1)) W
local notation "proc" => Compiled.machine (SeedPlan.compiled plan)

variable (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (σ : Type) [Fintype σ]

set_option maxHeartbeats 1200000 in
/-- A single seed initializer and a single sparse history circuit work
simultaneously for every private verifier, row assignment and coefficient
table. Their accepted profile words are in bijection with the genuine
physical branches, with exactly the assigned terminal words and tensor sum. -/
theorem execute :
    ∃ f : Frame σ (outerPins 0), f.size≤2 ∧
      ((Q*(compile (proc).steps T le_rfl (repeatLeaf (fan S) f T)).size+
        Fintype.card (Slot (fan S) (Machine.Guess S (d+1) (fun _ _ => W)) T) : ℕ) : ℝ) < r*(n:ℝ)^(92/100:ℝ) ∧
      ∀ {g : ℕ} {len : Fin n} {state : Fin g} (privateInput : WiredWitness G len D axes d order state)
        (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
        (siteID : (privateInput.routedFine position).Site ↪ Fin ns)
        (edgeID : (privateInput.routedFine position).Edge ↪ Fin ne) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np)
        (table : (seedBundle G axes d order position copies).Tables K) (x : σ → Bool),
        let a := Boundary.seedState S G d order position copies table (f.eval x)
        let fields := Boundary.seedBirthFields privateInput position tag siteID edgeID portID copies dB
        ∃ h : Boundary.Good budget 0 a,
          let leaf : Admissible (Boundary.Good (S:=S) (start:=d+1) (w:=W) (shape:=boundaryShape S (d+1))
              (bits:=fun _ : Fin (GridHosts.tileCount axes d) => copies*tileWidth) budget) 0 := ⟨a,h⟩
          let history := packHistory leaf (proc).epoch T
          SiteCap a.route (fields false) false (seedPublicBase degree) ∧ SiteCap a.route (fields true) true mass ∧
          (∃ code : history.Index ≃ {y : Slot (fan S) (Machine.Guess S (d+1) (fun _ _ => W)) T → Bool //
              flag (proc).steps T le_rfl (repeatLeaf (fan S) f T) x y = true},
            ∀ q, output (proc).steps T le_rfl (repeatLeaf (fan S) f T) x (code q).val = (history.term q).val.words) ∧
          ∀ y, (parallelPacks (fun _ : Fin ((fan S)^T) => a.pack)).tensor y =
            ∑ q, (flattenPack T (history.term q).val.pack).tensor y := by
  have hmass : mass ≤ 1+budget 0 := by rw [boundary_zero]; omega
  obtain ⟨f,cost,prepare⟩ := Boundary.exists_seed_birth_frame (d:=d) (G:=G) (order:=order) (w:=W)
    S position copies dB σ plan.fits plan.small budget hmass
  refine ⟨f,cost,plan.within f cost,?_⟩
  intro g len state privateInput tag ns ne np siteID edgeID portID table x a fields
  obtain ⟨ready,sparse,expanded⟩ := prepare privateInput tag siteID edgeID portID table x
  refine ⟨ready,?_⟩
  intro leaf history
  have initial : f.eval x = leaf.val.words := rfl
  let rep := Machine.represents (good := Boundary.Good (S:=S) (start:=d+1) (w:=W) (shape:=boundaryShape S (d+1))
    (bits:=fun _ : Fin (GridHosts.tileCount axes d) => copies*tileWidth) budget)
  let code := acceptedOuterBounded (proc).epoch (fun _ _ => True) (proc).closed ⟨leaf,trivial⟩ (proc).profileCodec
    rep (proc).steps (proc).profileCorrect f x initial
  refine ⟨sparse,expanded,⟨code,?_⟩,fun y => (proc).repeated_tensor leaf T le_rfl y⟩
  intro q
  exact acceptedOuterBounded_state (proc).epoch (fun _ _ => True) (proc).closed ⟨leaf,trivial⟩ (proc).profileCodec
    rep (proc).steps (proc).profileCorrect f x initial q

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSeedRouteHeader
section
/-! # Route capacity of the real sparse seed profile and cube declaration

The seed compiler counts every guess bit on the actual repeated grid. A length-only
reserved profile puts those bits in their native tree order and fills unused positions
with zeros. The independent finite reference packet supplies the word-width and
team-subtotal bounds needed by the joint route header.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch Packing Shortening Diagonal EnrichedOuter TeamScales
open VPVNP VPVNP.VerifierNetwork TeamContraction TeamContraction.ProcessorSlots
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
variable {n r d T copies headerFactor Q : ℕ}

/-- The physical bit positions that are actually counted by the seed compiler. -/
abbrev SeedSlot (S : SiteSchedule e) (n r d T : ℕ) :=
  Slot (fan S) (Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n)) T

/-- All seed choices fit the actual sublinear sparse history bound, independent
of the private field data used by any later history. -/
theorem profile_card_lt (plan : SeedPlan S n r d T copies headerFactor Q) :
    (Fintype.card (SeedSlot S n r d T) : ℝ) < r*(n:ℝ)^(92/100:ℝ) := by
  let f : Frame Unit (Boundary.Pins S (d+1) (boundaryShape S (d+1)) (60*logWidth r n) 0) :=
    Frame.initial (fun _ => ())
  have small : f.size ≤ 2 := by simp [f]
  exact (Nat.cast_le (α := ℝ)).mpr (Nat.le_add_left _ _) |>.trans_lt (plan.within f small)

/-- A uniform reserved profile length depending only on the external length and processor count. -/
noncomputable def profileReserve (r n : ℕ) : ℕ := ⌊(r:ℝ)*(n:ℝ)^(92/100:ℝ)⌋₊

/-- The real child-then-root tree enumeration fits the uniform profile reservation. -/
theorem profile_order_fits (plan : SeedPlan S n r d T copies headerFactor Q) (widths : ℕ → ℕ)
    (order : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) j ≃ Fin (widths j)) :
    broadcastWidth (fan S) widths T ≤ profileReserve r n := by
  have card : Fintype.card (SeedSlot S n r d T) = broadcastWidth (fan S) widths T :=
    (Fintype.card_congr (broadcastOrder (fan S) widths order T)).trans (Fintype.card_fin _)
  rw [← card]
  exact Nat.le_floor (plan.profile_card_lt.le)

/-- The physical seed flags, including private-input-dependent acceptance, are
preserved exactly by the zero-padded encoding used in the header. -/
theorem profile_valid (plan : SeedPlan S n r d T copies headerFactor Q) (widths : ℕ → ℕ)
    (order : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) j ≃ Fin (widths j))
    (bits : SeedSlot S n r d T → Bool) (ok : (SeedSlot S n r d T → Bool) → Prop) (passed : ok bits) :
    let live := broadcastOrder (fan S) widths order T
    validProfile live (plan.profile_order_fits widths order) ok
      (paddedProfile (reserve := profileReserve r n) live bits) :=
  ((acceptedPadded (broadcastOrder (fan S) widths order T) (plan.profile_order_fits widths order) ok) ⟨bits,passed⟩).property

/-- Every complete real seed header, including all padded profile positions, the
binary cube declaration and the true team subtotal array, fits the link bound.
The enumeration and padding are the ones consumed by the native profile RAM. -/
theorem header_capacity (plan : SeedPlan S n r d T copies headerFactor Q) {α : ℝ} {a w pin teams dim tally cap rest : ℕ}
    (fits : BorderVNP.Cube.RouteRecords.HeaderFitsAt α a n) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (packet : ReferencePacket w pin) (room : packet.bits.length+rest+1+teams*(dim*tally) ≤ r) (capFit : cap < 2^w)
    (widths : ℕ → ℕ) (order : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) j ≃ Fin (widths j))
    (bits : SeedSlot S n r d T → Bool) (raw : BorderVNP.Cube.Physical.Broadcast a (BorderVNP.Cube.alphabet α n) cap)
    (claims : Fin teams → Fin dim → ℕ) :
    let live := broadcastOrder (fan S) widths order T
    let profile := paddedProfile (reserve := profileReserve r n) live bits
    validProfile live (plan.profile_order_fits widths order) (fun _ => True) profile ∧
      ((BorderVNP.Cube.RouteRecords.emittedHeader profile raw tally claims 0).length : ℝ) ≤ r*(n:ℝ)^(24/25:ℝ) := by
  intro live profile
  have room' := BorderVNP.Cube.RouteRecords.header_room_of_packet packet room
  have bound : (profileReserve r n : ℝ) ≤ r*(n:ℝ)^(19/20:ℝ) := by
    apply (Nat.floor_le (by positivity : 0 ≤ (r:ℝ)*(n:ℝ)^(92/100:ℝ))).trans
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n) (by norm_num)) (by positivity)
  exact ⟨plan.profile_valid widths order bits (fun _ => True) trivial,
    fits (extra := 0) hr (by simpa using bound) capFit room'.1 room'.2 profile raw claims⟩

/-- For a larger profile used by the selected geometry program, the serialized
input-reference words alone pay for every reserved Boolean profile position. -/
theorem header_capacity_of_geometry {α : ℝ} {a w pin teams dim tally cap rest reserve k o b W : ℕ}
    (fits : BorderVNP.Cube.RouteRecords.HeaderFitsAt α a n) (hr : 1 ≤ r)
    (packet : ReferencePacket w pin) (room : packet.bits.length+rest+1+teams*(dim*tally) ≤ r)
    (capFit : cap < 2^w) (word : 1 ≤ W)
    (geometry : GeometryAdviceRate.packetWords k reserve o b*W ≤ r*width n (95/100:ℝ))
    (profile : Fin reserve → Bool) (raw : BorderVNP.Cube.Physical.Broadcast a (BorderVNP.Cube.alphabet α n) cap)
    (claims : Fin teams → Fin dim → ℕ) :
    ((BorderVNP.Cube.RouteRecords.emittedHeader profile raw tally claims 0).length : ℝ) ≤ r*(n:ℝ)^(24/25:ℝ) := by
  have charged : reserve ≤ r*width n (95/100:ℝ) := by
    have includeBits : reserve ≤ GeometryAdviceRate.packetWords k reserve o b := by unfold GeometryAdviceRate.packetWords; omega
    exact (includeBits.trans (Nat.le_mul_of_pos_right _ word)).trans geometry
  have scale : ((r*width n (95/100:ℝ):ℕ):ℝ) ≤ (r:ℝ)*(n:ℝ)^(19/20:ℝ) := by
    rw [Nat.cast_mul,show (19/20:ℝ) = 95/100 by norm_num]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity)
  have bound := ((Nat.cast_le (α := ℝ)).mpr charged).trans scale
  have room' := BorderVNP.Cube.RouteRecords.header_room_of_packet packet room
  exact fits (extra := 0) hr (by simpa using bound) capFit room'.1 room'.2 profile raw claims

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

namespace Diagonal

open Filter TeamScales Crossing Epoch TeamContraction.ProcessorSlots
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule PackedHistoryCircuit.Normalized.EnrichedOuter
open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical

universe u
variable {D m : ℕ} [NeZero D] {F : Type u} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
variable {extra E dlog Q A B j : ℕ}

/-- The actual simultaneous epoch calibration, rounded packet count, and common
processor word admit every genuine seed profile and compact cube declaration,
with the reference packet and the transmitted team subtotals in their real widths. -/
theorem JointSchedule.eventually_seed_route_header {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let symbols := Cube.alphabet s.α n
      ∀ W : ℝ, W ≤ (R*exterior ((s.τ:ℝ)/5) r n : ℕ) →
      let blocks := blocksFor W (cube.h*cube.b) (symbols^(cube.pred+1))
      ∀ {d T copies headerFactor batch pin dim tally rest : ℕ}
        (_plan : SeedPlan S n r d T copies headerFactor batch)
        (packet : ReferencePacket (b.physical.word n) pin),
        packet.bits.length+rest+1+R*(dim*tally) ≤ r →
        ∀ (widths : ℕ → ℕ)
          (order : ∀ k, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) k ≃ Fin (widths k))
          (bits : SeedPlan.SeedSlot S n r d T → Bool)
          (select : Packet cube.pred symbols blocks → Selector cube.pred cube.copies cube.h)
          (claims : Fin R → Fin dim → ℕ),
          let nativeOrder := broadcastOrder (fan S) widths order T
          let profile := paddedProfile (reserve := SeedPlan.profileReserve r n) nativeOrder bits
          ((RouteRecords.emittedHeader profile (broadcast cube.b cube.width select) tally claims 0).length : ℝ) ≤
            r*(n:ℝ)^(24/25:ℝ) := by
  filter_upwards [s.eventually_routed_headers,b.eventually_declaration_room cube,eventually_ge_atTop 1] with n room cap hn
  intro r R symbols W wire blocks d T copies headerFactor batch pin dim tally rest plan packet packetRoom widths order bits select claims
  have words : declarationCap cube.pred symbols blocks cube.b cube.h cube.width+1 < 2^b.physical.word n := (cap W wire).2
  exact (plan.header_capacity room.1 hn (stretch_one ..) packet packetRoom (Nat.lt_of_succ_lt words) widths order bits
    (broadcast cube.b cube.width select) claims).2

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCommonRouteHeader
section
/-! # A single physically parsed broadcast width before choosing a terminal history

The public volume, block count and declaration bound depend only on the
calibrated length. The reference packet controls the number of true tally
coordinates for each chart. All evaluation branches use the same positive
header format and the unit branch has the same physical width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader.PositiveFields

open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical _root_.OAI.Computability.BorderVNP.Cube.RouteRecords TeamContraction.ProcessorSlots

/-- The encoded branch and the raw native parse use exactly the same full
header width. The three parsed fields exhaust the transmitted positions after the branch bit. -/
theorem emitted_length {a d cap teams dim reserve : ℕ} (profile : Fin reserve → Bool)
    (raw : Broadcast a d cap) (tally : ℕ) (claims : Fin teams → Fin dim → ℕ) :
    (emittedHeader profile raw tally claims 0).length = width reserve a d cap teams dim tally := by
  rw [emittedHeader_length,width]
  omega

/-- At an admitted length, the public width of the raw input header is bounded
before any encoded word, branch selector or subtotal has been chosen. -/
theorem width_le_of_packet {α : ℝ} {a n r teams dim tally w pin cap reserve rest : ℕ}
    (fit : HeaderFitsAt α a n) (hr : 1 ≤ r) (profile : (reserve:ℝ) ≤ r*(n:ℝ)^(19/20:ℝ))
    (p : ReferencePacket w pin) (room : p.bits.length+rest+1+teams*(dim*tally) ≤ r) (capFit : cap < 2^w) :
    (width reserve a (alphabet α n) cap teams dim tally : ℝ) ≤ r*(n:ℝ)^(24/25:ℝ) := by
  have bound := header_room_of_packet p room
  let raw : Broadcast a (alphabet α n) cap := ⟨fun _ => false,fun _ _ _ => false⟩
  let bits : Fin reserve → Bool := fun _ => false
  let claim : Fin teams → Fin dim → ℕ := fun _ _ => 0
  rw [← emitted_length bits raw tally claim]
  exact fit (extra := 0) hr (by simpa using profile) capFit bound.1 bound.2 bits raw claim

end TeamContraction.JointHeader.PositiveFields

namespace Diagonal

open Filter TeamScales Crossing Branch VPVNP VPVNP.BurstRAM
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamContraction.JointHeader TeamContraction.ProcessorSlots _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical

open scoped Classical

universe u
variable {D m : ℕ} [NeZero D] {F : Type u} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
variable {extra E dlog Q A B j : ℕ} {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}

set_option maxRecDepth 4000 in
/-- Choose the same calibrated packet reservation for all physical terminal
histories and then bound the full positive header of every actual field
reader. The threshold is chosen before the ground field, curve and payload. -/
theorem JointSchedule.eventually_common_route_header {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let T := f (adviceScale b.σ b.ρ n)
      let R := b.physical.teamsPred n+1
      let symbols := Cube.alphabet s.α n
      let X := R*exterior ((s.τ:ℝ)/5) r n
      let blocks := blocksFor X (cube.h*cube.b) (symbols^(cube.pred+1))
      let cap := declarationCap cube.pred symbols blocks cube.b cube.h cube.width
      let reserve := SeedPlan.profileReserve r n
      let tally := b.physical.tally n
      cap+1 < 2^b.physical.word n ∧
      ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))} {common : CommonField e aux q l size ord}
        (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart R r (b.physical.multBits n) tally (b.physical.word n) (T+6)),
        reader.charge ≤ c*(T+1)^k →
        let dim := pairedTableParameters (l+1) size+Fintype.card (e.Entry ⊕ ι)
        let len := PositiveFields.width reserve cube.pred symbols cap R dim tally
        0 < len ∧ (len:ℝ) ≤ r*(n:ℝ)^(24/25:ℝ) ∧
          ∀ bits : List Bool, bits.length = len → bits.head? = some true →
            ∃! p : PositiveFields reserve cube.pred symbols cap R dim tally, p.bits = bits := by
  filter_upwards [s.eventually_routed_headers,b.eventually_declaration_room cube,eventually_ge_atTop 1,
    b.physical.eventually_nativePackets (G := e) (aux := aux) (q := q) f hf c k 1] with n header decl hn native
  intro r T R symbols X blocks cap reserve tally
  have word : cap+1 < 2^b.physical.word n := (decl X le_rfl).2
  refine ⟨word,?_⟩
  intro l size ord common chart prime alg reader charge dim len
  let packet := reader.nativePacket 0 0 0 0 0 (fun _ => 0)
  have budget := native chart reader charge 0 0 0 0 0 (fun _ => 0)
  change 1*(packet.bits.length+jointBudget packet.bits.length (b.physical.word n)+reader.charge+1+R*(dim*tally)) < r at budget
  have enough : packet.bits.length+(jointBudget packet.bits.length (b.physical.word n)+reader.charge)+1+R*(dim*tally) ≤ r := by omega
  have profile : (reserve:ℝ) ≤ r*(n:ℝ)^(19/20:ℝ) := by
    exact (Nat.floor_le (by positivity : 0 ≤ (r:ℝ)*(n:ℝ)^(92/100:ℝ))).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast hn : (1:ℝ) ≤ n) (by norm_num)) (by positivity))
  exact ⟨by dsimp only [len,PositiveFields.width]; omega,
    PositiveFields.width_le_of_packet header.1 (stretch_one ..) profile packet enough (Nat.lt_of_succ_lt word),
    fun bits size tag => PositiveFields.unique_parse bits size tag⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenTapeNamed
section
/-! # Immutable rows on the actual named histogram successor

The public slot of every retained site is its child slot plus the stride of the
child rectangle. The same integer is read from the true saved directory after
its edge-only dense reorder. Every inserted seed site lies beyond that retained
rectangle and begins with an empty inherited tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Cover Shortening Shortening.Adaptive Shortening.CombiningStep Shortening.StaticRows Shortening.PublicParallel
open PackedHistoryCircuit PackedHistoryCircuit.Normalized Epoch Epoch.Round Diagonal.ExternalSew Diagonal.CellEntries
open VPVNP.VerifierNetwork (Frame)
open private storedSiteName from OAI.Fused.W0080
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m b k : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {last high : ℕ}
variable {V E cap : ℕ → ℕ} {w : ℕ} {Extra : ℕ → Type*}
variable {keep : ∀ t, path.NamedAt last high V E w P bits k Extra t → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, path.Node last high V E w k i}
variable (run : path.NamedRun last high V E w cap keep hk nodes) (i : Fin b)
variable (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
variable (hist : (run.program.stage i c).Index e)
variable {R B : Type*} [Fintype R] [Fintype B] (S : Schema R B)
variable {d d' : ℕ} (oldRoom : V i.val ≤ 2^d) (newRoom : k*V i.val ≤ 2^d')
variable (f : Frame (Fin k × Pins R B d) (Fin k × Pins R B d'))
variable (carry : Carries (Fin.castLEEmb oldRoom) (Fin.castLEEmb newRoom) f) (x : Fin k × Pins R B d → Bool)
variable (states : ∀ j : Fin k, (c j).val.placed.pack.layout.Site → Site)
variable (image : ∀ j, S.Image (fun z => x (j,z)) ((c j).val.names.sites.trans Fin.valEmbedding) (states j))

omit [Fintype R] [Fintype B] in
include image in
private theorem live_old (j : Fin k) (a : R) (ha : a ∈ S.rows) (enabled : x (j,.inl (a,.inl ())) = true) :
    ∃ u, owner (fun z => x (j,z)) a = ((Fin.castLEEmb oldRoom) u).val := by
  obtain ⟨v,hv⟩ := (image j).owners a ha enabled
  exact ⟨(c j).val.names.sites v,hv⟩

set_option maxHeartbeats 1600000 in
include carry image in
/-- At a retained site of the saved named state, the actual carried public array
contains every old record once, in the same physical order. -/
theorem retained_named (j : Fin k) (v : (c j).val.placed.pack.layout.Site) :
    let a := run.program.advance i c hist
    let store := (normalizedStage e (run.program.stage i c) hist).trans
      (Retains.store (namesStorage run.program run.saveNames i c hist))
    (S.parallel k).atSite ((f.eval x) ∘ parallelPin) (a.val.names.sites (store.site ⟨j,v⟩)).val =
      (states j v).rows.map marked := by
  intro a store
  have names := RowTrace.namedSuccessor_site run i c hist j v
  have key : (a.val.names.sites (store.site ⟨j,v⟩)).val =
      ((Fin.castLEEmb newRoom) (flat j ((c j).val.names.sites v))).val := by
    rw [names]
    change j.val*V i.val + ((c j).val.names.sites v).val = ((c j).val.names.sites v).val + V i.val*j.val
    ac_rfl
  rw [key,S.parallel_at,parallel_rows S (Fin.castLEEmb oldRoom) (Fin.castLEEmb newRoom) f carry x
    (live_old i c S oldRoom x states image) j ((c j).val.names.sites v)]
  exact (image j).records v

set_option maxHeartbeats 1600000 in
include carry image in
/-- A seed-bank site in the saved dense result receives only newly emitted rows.
The carried old rectangles contain no live row with that site's key. -/
theorem seed_named (z : ((Cube D → Deck (path.asPath.depth last high (i.val+1)+1)) × (path.pattern i).bins.Bin))
    (v : TemplateSite e) :
    let a := run.program.advance i c hist
    let st := namesStorage run.program run.saveNames i c hist
    (S.parallel k).atSite ((f.eval x) ∘ parallelPin) (a.val.names.sites (st.site (.inr ⟨z,v⟩))).val = [] := by
  intro a st
  obtain ⟨_,seed,eqn⟩ := run.site_numbers i c
  have key := storedSiteName ((run.program.stage i c).result e hist) a.val.placed (run.directory i c hist)
    a.val.names (run.stored i c hist) (run.saved_names i c hist) (.inr ⟨z,v⟩)
  change (a.val.names.sites (st.site (.inr ⟨z,v⟩))).val = ((run.directory i c hist).sites (.inr ⟨z,v⟩)).val at key
  have bound : k*V i.val ≤ (a.val.names.sites (st.site (.inr ⟨z,v⟩))).val := by
    rw [key,eqn hist (.inr ⟨z,v⟩)]
    exact Nat.le_add_right _ _
  rw [S.parallel_at]
  apply fresh_rows S (Fin.castLEEmb oldRoom) (Fin.castLEEmb newRoom) f carry x
    (live_old i c S oldRoom x states image)
  intro j u
  have fit := (flat j u).isLt
  change (flat j u).val ≠ _
  omega

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedOuterCompiledFieldRows
section
/-! # The compiled outer epoch supplies its complete physical row receipt

The subdivision frame's leaf names and the terminal frame's flattened return
names agree with the actual intrinsic private-program replay. Both are read
from the same completed compilation that generated the geometric pack and
histogram frames.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Diagonal.ExternalSew Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Catalog Adaptive PublicCapacity
open Packing.Inherited
open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

private theorem cable_heq {D n m s t a b : ℕ} {K P : Type} {bits : P → ℕ}
    {p : PlacedPack D P bits K (Cube D) a} {p' : PlacedPack D P bits K (Cube D) b}
    (dir : Directory p s n) (dir' : Directory p' t m)
    (hl : a=b) (hs : s=t) (hm : n=m) (hp : HEq p p') (hd : HEq dir dir') : HEq dir.cables dir'.cables := by
  subst b; subst t; subst m
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hd
  rfl

private theorem same_val {X : Type*} {n m : ℕ} (f : X ↪ Fin n) (g : X ↪ Fin m) (hn : n=m) (he : HEq f g)
    (z : X) : (f z).val = (g z).val := by
  subst m
  obtain rfl := eq_of_heq he
  rfl

private theorem installed_cable_heq {D d j : ℕ} {P K : Type} [CommSemiring K] {bits : P → ℕ} {L h : ℝ}
    (hh : 0<h) (z : PlacedPack D P bits K (Cube D) j) (init : InitialSites z L hh)
    (p : Pack D P bits K) (r : SiteRoutes p (Cube D) d L) (lev : j=d)
    (hp : init.pack=p) (hr : HEq init.routes r) {s : Shape} (row : Rows s p.layout)
    (dummy : Fin s.edges → p.layout.Site) :
    let orig := RowTrace.sameRows (congrArg Pack.layout hp.symm) row
    let leaf := RowTrace.sameRows (congrArg (fun p => p.pack.layout) init.realizes.symm) (orig.siteRoutes init.routes h)
    HEq leaf.edge (RouteRows.initialDirectory p r row dummy hh).cables := by
  subst d; subst p
  obtain rfl := eq_of_heq hr
  rcases init with ⟨pack,route,realizes⟩
  subst z
  rfl

private theorem returned_edge {D n m : ℕ} {K P : Type} {bits : P → ℕ}
    {p : Pack D P bits K} (outer : Shape) (shape : outer = ⟨n,m⟩) (rows : Rows ⟨n,m⟩ p.layout) (z : p.layout.Edge) :
    ((returnedRows (p := p) shape rows).edge z).val = (rows.edge z).val := by
  subst outer
  rfl

variable {D m start T t w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P]
    {bits : P → ℕ} {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {budget V E cap : ℕ → ℕ}
    {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)
    (port : Port (fan S) P t ↪ Fin np)
    (seeds : ∀ i : Fin S.rounds, ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)

local notation3 "dir₀" => A.program.privateSiteRows port seeds
local notation3 "layout₀" => A.program.modelRows port seeds
local notation3 "next₀" => Flat.portRows S.rounds (Parallel.nestedPorts S.fanIn port S.rounds)

/-- The literal geometric compilation discharges every epoch field-row premise.
The next exterior directory uses the actual flattened child-and-port names. -/
noncomputable def Compilation.fieldRows : A.epoch.FieldRows dir₀ port next₀ where
  layout := layout₀
  inputCap c := (A.input c).edgeWidth
  inputRows c i z := by
    let run := (A.returned c).run
    let inp := A.input c
    let placed := (run.flat i).val.placed
    let rootDir := (run.flat i).val.names
    let raw := RouteRows.initialDirectory (c i).val.pack (routes deep ht c i) (c i).val.rows (c i).val.dummy S.radius_pos
    have hnames : HEq rootDir raw := by
      dsimp only [rootDir,run]
      rw [(A.returned c).leaves]
      exact inp.names i
    have hl := S.start_level (offset S start t)
    have hphys := RouteRows.actual_initial S.radius_pos placed (run.initialSites i) (c i).val.pack
      (routes deep ht c i) hl (run.originalPack i) (run.originalRoutes i)
    have h₁ := cable_heq rootDir raw hl inp.siteWidth inp.edgeWidth hphys hnames
    have h₂ := installed_cable_heq S.radius_pos placed (run.initialSites i) (c i).val.pack
      (routes deep ht c i) hl (run.originalPack i) (run.originalRoutes i) (c i).val.rows (c i).val.dummy
    exact same_val rootDir.cables (A.epoch.installedFieldRows c i).edge inp.edgeWidth (h₁.trans h₂.symm) z
  outputCap := congrArg Shape.edges endShape
  outputRows c q z := by
    change (((A.returned c).rows q).edge z).val = _
    rw [(A.returned c).rows_eq q]
    exact returned_edge (p := flattenPack S.rounds (A.epoch.F.terminal (A.epoch.run c).flat q).pack)
      (shape (t+1)) endShape (Terminal.boundaryRows ((A.returned c).run.root q).val.names).flatten z
  inputPortCap := rfl
  inputPorts _ := rfl
  outputPortCap := rfl
  outputPorts _ := rfl

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI
end
