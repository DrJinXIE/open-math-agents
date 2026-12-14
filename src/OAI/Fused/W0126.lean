-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0087
import OAI.Fused.W0115
import OAI.Fused.W0114
import OAI.Fused.W0112
import OAI.Fused.W0075
import OAI.Fused.W0101
import OAI.Fused.B0249x1
import OAI.Fused.W0021
import OAI.Fused.W0110
import OAI.Fused.W0111
import OAI.Computability.BorderVNP.DiagonalPhysicalMeanOwner
import OAI.Fused.B0360
import OAI.Fused.W0103
import OAI.Computability.BorderVNP.PackedFinalAssignedReport

-- SOURCE OAI.Computability.BorderVNP.DiagonalReachedReportCells
section
/-! # Native sparse argument inputs before the report continuation

The fitted cells on the reached task producer supply the sparse input
for the inverse private-report construction. Their rank, descriptor and
bound conditions describe physical rows on the genuine emitted memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

variable {w n : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f orig fit cells) {team frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
    {Site : Type}

set_option quotPrecheck false
local notation "R" => a.controlRows team frame offsets ctl live ports
local notation "raw" => readings e.output
local notation "num" => (R).before raw (R).cells
local notation "idx" => globalCell (R).toLayout raw
variable (patch : SparsePatch (w:=w) Site (a.controlRows team frame offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((a.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
      SparseCell a f orig data i.val)
local notation "src" => Batch.produced R raw patch.placed patch.geometry patch.extra
local notation "field" => SparseEmission.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live)
  (ports:=ports) e row
local notation "os" => fun i => field (idx i)
local notation "sl" => batchLayout a frame ctl num
local notation "task" => fun i => ((os) i).typed sl (src i).typed
local notation "logical" => fun c => SparseExterior.logicalCell (patch.placed c) (patch.extra c) (field c).field

/-- Native row numbering, packed records, word extents and private call budgets
on one actual sparse task image. -/
structure ReachedReportCells (description : ℕ) : Prop where
  ownerOrder : ∀ i, (row i).number.val=idx i.val
  rank : ∀ c c' : Fin (R).cells, c<c' → raw ((R).sorted+(R).padded+((R).stops+c.val)) <
      raw ((R).sorted+(R).padded+c'.val)
  publicEnd : ∀ c < (R).cells, (patch.placed c).publicBase+((patch.placed c).parts.flatMap Part.publicBuffer).length ≤ (R).sorted
  geometry : ∀ c < (R).cells, patch.geometry c=(patch.placed c).publicBase+
      ((prefixParts (patch.placed c)).flatMap Part.publicBuffer).length
  originals : ∀ c < (R).cells, ∀ j, Sum.inr j ∈ (patch.placed c).boxes →
      (R).sorted+(R).padded≤(patch.placed c).slot j ∧ (patch.placed c).slot j+description≤a.fragments.external ∧
      (patch.placed c).headerWidth+(boxBody ((patch.placed c).factors j)).length≤description
  sup : ∀ c < (R).cells, ((patch.extra c).flatMap record).length ≤ (R).stride
  stored : ∀ i < num, MergeFields (src i) (R).tasks (R).four i patch.built
  sizes : ∀ i < num, ((task) i).cell.payload.length≤a.p.scratchStride ∧ (((task) i).cell.burst w).length≤a.p.burstStride
  paid : ∀ c < (R).cells, (R).owner raw c=(R).team →
      (CompactFrame.pack w (Packet.input ((logical) c).directory ((logical) c).privateWires (field c).field.bytes)).length ≤ TeamScales.width n (1/2) ∧
      ((logical) c).directory.ProfileWidths ∧ SparseExterior.clock w ((logical) c).directory ((logical) c).privateWires (field c).field ≤ n^25

/-- Build the sparse source on this reached typed image before running the
last three argument programs. -/
theorem ReachedReportCells.sparseInput {description u v k : ℕ}
    (facts : ReachedReportCells (n:=n) e patch row description) {pub : Arg → Word w}
    (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (place : a.SparsePlacement frame ctl) (geo : SparseGeometry a f offsets ctl)
    (limit : a.endAddress w u v k<2^w) (fp : (pub 0).val=frame)
    (word : readings orig (frame+30)=w) (controls : ∀ i : Fin 37, readings orig (ctl+i.val)=a.controls i.val)
    (fields : (R).toLayout.Fields raw) : Nonempty (SparseCallInput pub patch.built) := by
  obtain ⟨arg,_⟩ := e.signed_call_input mac s patch row place geo limit fp word controls fields facts.ownerOrder
    facts.rank facts.publicEnd facts.geometry description facts.originals facts.sup facts.stored facts.sizes facts.paid
  exact ⟨arg⟩

end RoutingISA.FragmentRows


namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM ScheduleClock FragmentRows SignedTaskArena

variable {w n u v k ctl team offsets live ports : ℕ} {Site : Type} (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (a : SignedTaskArena.Layout)

local notation "head" => readings pub 0
local notation "mem" => readings m
local notation "f" => FragmentRows.Layout.fromFrame head mem
local notation "R" => a.controlRows team head offsets ctl live ports

/-- Construct the post-report argument input from the field rows, packet
descriptors and numerical bounds on the physically reached compact task table.
These conditions can be read before the supplemental, sparse and typed passes. -/
theorem ArgumentInput.ofOwnedCells (fit : (f).Fits w mem) (ptr : mem (head+92)=ctl)
    (words : ∀ i : Fin 37, mem (ctl+i.val)=a.controls i.val)
    (place : a.SparsePlacement head ctl) (geo : SparseGeometry a f offsets ctl)
    (cables : (f).host.count=a.cube.cables) (raw : mem (head+9)≤a.cube.maxRows)
    (cellCount : mem (head+11)=a.cube.cells) (high : a.endAddress w u v k<2^w)
    (outer : (R).Fields mem) (word : mem (head+30)=w)
    (calls : mem (head+14)=a.before.limit) (tasks : mem (head+89)=(a.tasks team head offsets ctl).tasks)
    (geometry : TaskSourceGeometry a head offsets ctl mem (some team)) (description : ℕ)
    (reached : ∀ (first : Returns emitBucket pub mac s m) (e : SparseEmission a f m fit cellCount.symm),
      e.bank=first.val.2.1 → e.output=first.val.2.2 →
      ∀ next : Returns TypedTaskBuilder.program pub mac e.bank e.output,
        readings next.val.2.2=(R).toLayout.published (readings e.output) →
        ∃ (patch : SparsePatch (w:=w) Site (R) (readings e.output)), patch.built=next.val.2.2 ∧
          ∃ (data : ℕ → ℕ → Bool) (rows : (i : Fin ((R).before (readings e.output) (R).cells)) →
            SparseCell a f m data i.val), ReachedReportCells (n:=n) e patch rows description) :
    Nonempty (ArgumentInput pub mac s m) := by
  apply ArgumentInput.ofOwnedTask pub mac s m a fit ptr words place cables raw cellCount high outer calls tasks geometry
  intro first e bank output next image
  obtain ⟨patch,built,data,rows,atRows⟩ := reached first e bank output next image
  rw [←built]
  exact atRows.sparseInput e patch rows mac next.val.2.1 place geo high rfl word words
    (e.task_fields ptr place outer calls tasks words)

/-- Use a fitted geometry on every cell as the geometry of the current owner. -/
theorem ArgumentInput.ofReachedCells (fit : (f).Fits w mem) (ptr : mem (head+92)=ctl)
    (words : ∀ i : Fin 37, mem (ctl+i.val)=a.controls i.val)
    (place : a.SparsePlacement head ctl) (geo : SparseGeometry a f offsets ctl)
    (cables : (f).host.count=a.cube.cables) (raw : mem (head+9)≤a.cube.maxRows)
    (cellCount : mem (head+11)=a.cube.cells) (high : a.endAddress w u v k<2^w)
    (outer : (R).Fields mem) (word : mem (head+30)=w)
    (calls : mem (head+14)=a.before.limit) (tasks : mem (head+89)=(a.tasks team head offsets ctl).tasks)
    (geometry : TaskSourceGeometry a head offsets ctl mem) (description : ℕ)
    (reached : ∀ (first : Returns emitBucket pub mac s m) (e : SparseEmission a f m fit cellCount.symm),
      e.bank=first.val.2.1 → e.output=first.val.2.2 →
      ∀ next : Returns TypedTaskBuilder.program pub mac e.bank e.output,
        readings next.val.2.2=(R).toLayout.published (readings e.output) →
        ∃ (patch : SparsePatch (w:=w) Site (R) (readings e.output)), patch.built=next.val.2.2 ∧
          ∃ (data : ℕ → ℕ → Bool) (rows : (i : Fin ((R).before (readings e.output) (R).cells)) →
            SparseCell a f m data i.val), ReachedReportCells (n:=n) e patch rows description) :
    Nonempty (ArgumentInput pub mac s m) := by
  exact ArgumentInput.ofOwnedCells (Site:=Site) (n:=n) pub mac s m a fit ptr words place geo cables raw cellCount
    high outer word calls tasks (geometry.atTeam team) description reached

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeGeometryWindow
section
/-! # The physical word clock available to the selected public output frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Epoch Packing PackedHistoryCircuit PackedHistoryCircuit.Normalized
open SelectedSchedule EnrichedOuter VPVNP.VerifierNetwork GeometryAdviceRate
open scoped Classical BorderVNP.Epoch.Cube

/-- The outcome of lowering, ceiling-padding, evaluating and writing one
specific geometry frame. The word width is the width used by the native
interpreter, including both sorted original-bundle banks when present. -/
def NativeGeometryReceipt {X Y P : Type} [Fintype X] [Fintype Y] [Fintype P]
    {o active field : ℕ} (U degree n r w teams tiles origins : ℕ)
    (history : Frame (X ⊕ Y) (P ⊕ Unit)) (order : Y ≃ Fin active) (fit : active ≤ SeedPlan.profileReserve r n)
    (output : Frame ((X ⊕ Fin (SeedPlan.profileReserve r n)) ⊕ P) (Fin o × Fin field)) (x : X → Bool) : Prop :=
  let reserve := SeedPlan.profileReserve r n
  let table := geometryTable history order fit output x
  let ceiling := geometryGateCeiling U degree r n
  let bits := packetWords ceiling reserve o field*w
  table.size ≤ ceiling ∧ (table.reserve ceiling).size=ceiling ∧
    (GeometryAdviceRate.ticks ceiling reserve o field w+bits+reserve+deliveryScanTicks origins teams tiles:ℕ) <
      (r:ℝ)*(n:ℝ)^(93/100:ℝ) ∧
    GeometryAdviceRate.ticks ceiling reserve o field w+bits ≤ r*TeamScales.width n (95/100:ℝ)

/-- The schedule supplies this numerical bound for every finite DAG on this
particular length, teams, original sites, and physical word width. -/
def NativeGeometryWindow (U degree n r w teams tiles origins rows : ℕ) : Prop :=
  ∀ {X Y P : Type} [Fintype X] [Fintype Y] [Fintype P] {active o mult : ℕ}
    (history : Frame (X ⊕ Y) (P ⊕ Unit)) (order : Y ≃ Fin active) (fit : active ≤ SeedPlan.profileReserve r n)
    (output : Frame ((X ⊕ Fin (SeedPlan.profileReserve r n)) ⊕ P) (Fin o × Fin w)) (x : X → Bool),
    1 ≤ w → ((mult*history.size+active:ℕ):ℝ) ≤ r*(n:ℝ)^(92/100:ℝ) →
    history.size+output.size+o*w ≤ mult*history.size+U*rows*(logWidth r n)^degree →
    NativeGeometryReceipt U degree n r w teams tiles origins history order fit output x

variable {D m : ℕ} [NeZero D] {F : Type} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
    {a x E dlog Q A B j : ℕ} {scale : EpochScales S a x}

/-- The numerical window for the *chosen* physical sites and actual number
of original bundles. Its constant precedes all geometry runs and field data. -/
theorem JointSchedule.eventually_native_geometry_window (b : JointSchedule scale (E+1) dlog Q A B j)
    (U degree : ℕ) (power : degree+(E+2) ≤ dlog) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let tiles := ExternalSew.GridHosts.tileCount (Fintype.card (Cube D)) d
      let T := epochs scale.τ n
      let C := CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T)
      let R := b.physical.teamsPred n+1
      let J := (fan S)^T*tiles
      let rows := routingRows (boundaryShape S (d+1) T) C J (R*tiles)
      NativeGeometryWindow U degree n r (b.physical.word n) R tiles J rows := by
  filter_upwards [b.eventually_reserved_geometry_charge degree U power] with n clock
  intro r d tiles T C R J rows
  let start := CoverScale.initialDepth (Cube D) r n
  have level : d+1=start := Nat.sub_add_cancel (by change 1 ≤ start; exact Nat.succ_pos _)
  have card : tiles=CoverScale.sites (Cube D) start := (seedPortCount (D:=D) d).trans (congrArg _ level)
  change NativeGeometryWindow U degree n r (b.physical.word n) R tiles ((fan S)^T*tiles)
    (routingRows (boundaryShape S (d+1) T) (CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T))
      ((fan S)^T*tiles) (R*tiles))
  rw [card,level]
  intro X Y P _ _ _ active o mult history order fit output x hw paid bound
  exact clock history order fit output x hw paid bound

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalChargedSignedPacket
section
/-! # Installing the charged physical geometry table on the signed evaluation branch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Branch Crossing Cover VPVNP BurstRAM VerifierNetwork Packing ExternalSew TeamScales
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamContraction TeamContraction.ProcessorSlots JointHeader RoutingISA GeometryAdvice GeometryAdviceRate
open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m} {S : SiteSchedule e}
    {extra E dlog Q A B j : ℕ} (cube : FixedCube K) {s : EpochScales S (cube.pred+1) extra}
    {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}

/-- Literal separation, allocation and branch time for a specified raw gate
count, padded size and word interface on the fixed signed site. -/
def SignedTableStartupAt (b : JointSchedule.{0} s (E+1) dlog Q A B j)
    (physical : UniversalMachine.Program) (adv : ℕ → ℕ) (c k factor n raw gates ceiling o field desc : ℕ) : Prop :=
      let r := stretch b.ρ n
      let W := b.physical.word n
      let R := b.physical.teamsPred n
      let ξ := (s.τ:ℝ)/5
      let link := b.physical.link n
      let lit := literal s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let entries := (epochCopies S)^T*V
      let reserve := SeedPlan.profileReserve r n
      let cap := declarationCap cube.pred (alphabet s.α n)
        (blocksFor ((R+1)*exterior ξ r n : ℕ) (cube.h*cube.b) ((alphabet s.α n)^(cube.pred+1))) cube.b cube.h cube.width
      let input := adv (adviceScale b.σ b.ρ n)
      let first := freeStartWith physical r 32 64 W n
      let free := FieldProcessor.freeWidth physical s.α 32 64 r W n
      ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField e aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart (R+1) r (b.physical.multBits n) (b.physical.tally n) W (input+6)),
        reader.charge ≤ c*(input+1)^k →
        let dim := pairedTableParameters (l+1) size+Fintype.card (e.Entry ⊕ ι)
        let len := PositiveFields.width reserve cube.pred (alphabet s.α n) cap (R+1) dim (b.physical.tally n)
        let arena : StartupArena := ⟨R+1,r,lit,link,len,reader.packetBitCount⟩
        let ell := stripeWidth (packetWords gates reserve o field*W) r
        let dir := freeDirectory R r lit link V (blockWidth (r*n) V) entries desc
        let fresh := arena.next+7*dir.candidates
        raw ≤ ceiling ∧ gates = ceiling ∧ reader.packetBitCount ≤ r ∧ 0 < len ∧
          JointRoom dir first free (signedBootStripe first) (Allocation.stripe fresh reserve gates o field (lit/4) ell) ∧
          Allocation.stop fresh reserve gates o field W < 2^W ∧
          ∀ (loc : ReaderPlacement W) (f : BroadcastFrame) (frame : ℕ), f.Fits W frame →
            f.processors = r → f.teams = R+1 → f.link = TeamScales.link ξ (R+1) n →
            factor*(jointBudget (reader.packetAt loc).bits.length W+f.readTicks+2+((pinSetup.slots+17*(r*lit)+1)+
              GeometryAdviceRate.ticks gates reserve o field W)) ≤ TeamScales.ticks ξ r n

/-- Every concrete evaluator receipt on this length supplies the matching
reader installation for the original output arity and descriptor address. -/
def SignedReaderInstallAt (b : JointSchedule.{0} s (E+1) dlog Q A B j)
    (physical : UniversalMachine.Program) (adv : ℕ → ℕ) (c k factor degree U n : ℕ) : Prop :=
  let r := stretch b.ρ n
  let W := b.physical.word n
  let reserve := SeedPlan.profileReserve r n
  ∀ {X Y P : Type} [Fintype X] [Fintype Y] [Fintype P] {active o field scanTeams scanSites scanEntries : ℕ}
    (hist : Frame (X ⊕ Y) (P ⊕ Unit)) (order : Y ≃ Fin active) (fit : active≤reserve)
    (emit : Frame ((X ⊕ Fin reserve) ⊕ P) (Fin o × Fin field)) (x : X → Bool), 1 ≤ field →
    NativeGeometryReceipt U degree n r W scanTeams scanSites scanEntries hist order fit emit x →
    ∀ desc : ℕ, let ceiling := geometryGateCeiling U degree r n
      let table := geometryTable hist order fit emit x
      SignedTableStartupAt (aux:=aux) (q:=q) cube b physical adv c k factor n
        table.size (table.reserve ceiling).size ceiling o field desc

/-- Use the exact measured gate table as the parameter of its physical reader
deployment. The delivery bounds in the receipt may have counted any number
of scan rows, as the placement needs only the paid table evaluation and writes. -/
theorem SignedReaderInstallAt.startup {b : JointSchedule.{0} s (E+1) dlog Q A B j}
    {physical : UniversalMachine.Program} {adv : ℕ → ℕ} {c k factor degree U n : ℕ}
    (h : SignedReaderInstallAt (aux:=aux) (q:=q) cube b physical adv c k factor degree U n)
    {X Y P : Type} [Fintype X] [Fintype Y] [Fintype P] {active o field scanTeams scanSites scanEntries : ℕ}
    (hist : Frame (X ⊕ Y) (P ⊕ Unit)) (order : Y ≃ Fin active)
    (fit : active ≤ SeedPlan.profileReserve (stretch b.ρ n) n)
    (emit : Frame ((X ⊕ Fin (SeedPlan.profileReserve (stretch b.ρ n) n)) ⊕ P) (Fin o × Fin field))
    (x : X → Bool) (fieldPos : 1 ≤ field) (desc : ℕ)
    (receipt : NativeGeometryReceipt U degree n (stretch b.ρ n) (b.physical.word n)
      scanTeams scanSites scanEntries hist order fit emit x) :
    let raw := geometryTable hist order fit emit x
    let ceiling := geometryGateCeiling U degree (stretch b.ρ n) n
    SignedTableStartupAt (aux:=aux) (q:=q) cube b physical adv c k factor n
      raw.size (raw.reserve ceiling).size ceiling o field desc := by
  exact h hist order fit emit x fieldPos receipt desc

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
/-- Install the very same true table, header, program, literal, common field
packet and free description directory when the evaluator returns its measured
receipt. The share includes the actual lower-memory geometry endpoint. -/
theorem JointSchedule.eventually_install_signed_receipts (b : JointSchedule.{0} s (E+1) dlog Q A B j)
    (physical : UniversalMachine.Program) (adv : ℕ → ℕ) (poly : PolynomiallyBounded adv)
    (c k factor degree U : ℕ) (deg : E+2 ≤ dlog) :
    ∀ᶠ n : ℕ in atTop, SignedReaderInstallAt (aux:=aux) (q:=q) cube b physical adv c k factor degree U n := by
  filter_upwards [b.eventually_common_route_header (aux:=aux) (q:=q) cube adv poly c k,
    b.eventually_signed_profile_placement cube deg physical,
    b.eventually_signed_profile_clock (aux:=aux) (q:=q) adv poly c k factor,
    b.physical.eventually_nativePackets (G:=e) (aux:=aux) (q:=q) adv poly c k 1]
    with n header place clock short
  unfold SignedReaderInstallAt
  intro r₀ W₀ reserve₀ X Y P _ _ _ active o field scanTeams scanSites scanEntries hist order fit emit x fieldPos receipt
    desc ceiling source
  unfold SignedTableStartupAt
  intro r W R ξ link lit start V T entries reserve cap input first free l size ord common chart _ _ reader small
    dim len arena ell dir fresh
  let table := source.reserve ceiling
  have gates : table.size=ceiling := receipt.2.1
  have tablePaid : GeometryAdviceRate.ticks table.size reserve o field W+
      packetWords table.size reserve o field*W ≤ r*width n (95/100:ℝ) := by
    rw [gates]
    exact receipt.2.2.2
  have ready := header.2 chart reader small
  let loc : ReaderPlacement W := ⟨0,0,0,0,0,0,0,0,fun _ => 0⟩
  have bit := short chart reader small loc.valuation loc.entry loc.row loc.column loc.totals loc.extension
  change 1*((reader.packetAt loc).bits.length+_+_+1+_) < r at bit
  rw [one_mul,reader.packetAt_length] at bit
  have copied : reader.packetBitCount ≤ r := by omega
  have fits := place desc len reader.packetBitCount reserve table.size o field ready.2.1 copied fieldPos
    ((Nat.le_add_left ..).trans tablePaid)
  exact ⟨receipt.1,gates,copied,ready.1,fits.1,fits.2,fun L f a mem procs teams peers =>
    clock chart reader small L f a _ mem procs teams peers ((Nat.le_add_right ..).trans tablePaid)⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
/-- The common threshold precedes the chart, the later pins and the emitted
gate choices. The canonical header includes the declarations and *all* team
subtotal words. Its exact reserved table fits the frozen geometry stripe and
native RAM, with the full signed reference packet and arbitrary fixed clock
share. The emitter may contain absolute addresses computed from the ceiling. -/
theorem JointSchedule.eventually_charged_signed_packet (b : JointSchedule.{0} s (E+1) dlog Q A B j)
    (physical : UniversalMachine.Program) (adv : ℕ → ℕ) (poly : PolynomiallyBounded adv)
    (c k factor degree U : ℕ) (power : degree+(E+2) ≤ dlog) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let W := b.physical.word n
      let R := b.physical.teamsPred n
      let ξ := (s.τ:ℝ)/5
      let link := b.physical.link n
      let lit := literal s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let entries := (epochCopies S)^T*V
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let rows := routingRows (boundary S start T) cells entries ((R+1)*V)
      let reserve := SeedPlan.profileReserve r n
      let cap := declarationCap cube.pred (alphabet s.α n)
        (blocksFor ((R+1)*exterior ξ r n : ℕ) (cube.h*cube.b) ((alphabet s.α n)^(cube.pred+1))) cube.b cube.h cube.width
      let input := adv (adviceScale b.σ b.ρ n)
      let first := freeStartWith physical r 32 64 W n
      let free := FieldProcessor.freeWidth physical s.α 32 64 r W n
      ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField e aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart (R+1) r (b.physical.multBits n) (b.physical.tally n) W (input+6)),
        reader.charge ≤ c*(input+1)^k →
        let dim := pairedTableParameters (l+1) size+Fintype.card (e.Entry ⊕ ι)
        let len := PositiveFields.width reserve cube.pred (alphabet s.α n) cap (R+1) dim (b.physical.tally n)
        let arena : StartupArena := ⟨R+1,r,lit,link,len,reader.packetBitCount⟩
        ∀ {X Y P : Type} [Fintype X] [Fintype Y] [Fintype P] {active o field mult : ℕ}
          (hist : Frame (X ⊕ Y) (P ⊕ Unit)) (order : Y ≃ Fin active) (fit : active≤reserve)
          (emit : Frame ((X ⊕ Fin reserve) ⊕ P) (Fin o × Fin field)) (x : X → Bool),
          1 ≤ field → ((mult*hist.size+active:ℕ):ℝ) ≤ r*(n:ℝ)^(92/100:ℝ) →
          hist.size+emit.size+o*field ≤ mult*hist.size+U*rows*(logWidth r n)^degree →
          let ceiling := geometryGateCeiling U degree r n
          let table := (geometryTable hist order fit emit x).reserve ceiling
          let ell := stripeWidth (packetWords table.size reserve o field*W) r
          ∀ desc : ℕ, let dir := freeDirectory R r lit link V (blockWidth (r*n) V) entries desc
            let fresh := arena.next+7*dir.candidates
            table.size = ceiling ∧ reader.packetBitCount ≤ r ∧ 0 < len ∧
              JointRoom dir first free (signedBootStripe first) (Allocation.stripe fresh reserve table.size o field (lit/4) ell) ∧
              Allocation.stop fresh reserve table.size o field W < 2^W ∧
              ∀ (loc : ReaderPlacement W) (f : BroadcastFrame) (frame : ℕ), f.Fits W frame →
                f.processors = r → f.teams = R+1 → f.link = TeamScales.link ξ (R+1) n →
                factor*(jointBudget (reader.packetAt loc).bits.length W+f.readTicks+2+((pinSetup.slots+17*(r*lit)+1)+
                  GeometryAdviceRate.ticks table.size reserve o field W)) ≤ TeamScales.ticks ξ r n := by
  have deg : E+2 ≤ dlog := (Nat.le_add_left ..).trans power
  filter_upwards [b.eventually_install_signed_receipts (aux:=aux) (q:=q) cube physical adv poly c k factor degree U deg,
    b.eventually_reserved_geometry_charge degree U power] with n deploy charge
  intro r W R ξ link lit start V T entries cells rows reserve cap input first free
    l size ord common chart _ _ reader small dim len arena X Y P _ _ _ active o field mult
    hist order fit emit x fieldPos paid cost ceiling table ell desc
  exact (deploy hist order fit emit x fieldPos (charge hist order fit emit x fieldPos paid cost) desc chart reader small).2

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedRawWriterRoom
section
/-! # Unchecked-declaration arithmetic on the actual selected signed cube arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule RoutingISA RoutingISA.CubeArena ExternalSew
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E dlog Q A B j : ℕ}

/-- Arithmetic bounds used before the accepting cube/label tests. In particular they
apply to declarations whose replay returns zero or whose later data checks fail. -/
structure SelectedRawWriterRoom (ar : CubeArena.Layout) (dir : Directory.Layout)
    (w X next profile gates outputs width : ℕ) : Prop where
  template : ar.header = CubeHeaderInstall.geometryInputs (next+7*dir.candidates) profile gates outputs width w
    ar.header.d ar.n ar.header.blocks ar.b ar.h ar.s
  million : 1000000 < 2^w
  scaled : 1000000*X*dir.teams < 2^w
  totalScaled : 1000000*(dir.teams*X)*dir.teams < 2^w
  rawSpace : 1000000*(ar.stop+3*dir.teams*(dir.processors*dir.literal))+2*ar.stop < 2^w
  labels : ∀ wires ≤ 2*dir.teams*X,
    _root_.OAI.Computability.BorderVNP.Cube.LabelIndex.wordEnvelope ar.alphabet
      (wires+dir.teams*((dir.fields+1)*(dir.processors*dir.literal))) < 2^w

  two : 2 ≤ ar.header.d
  replay : ∀ frame, frame+112 ≤ ar.header.header → ar.ReplayRoom w frame

  placement : let origin := GeometryAdvice.Allocation.dest (next+7*dir.candidates) profile gates outputs width
    let tabs := Packing.RoutingOutputs.bases origin ar.cables ar.cells dir.entries
    dir.description ≤ dir.literal →
    ar.cables*3+Packing.RoutingOutputs.count ar.cables ar.cells dir.entries (dir.teams*dir.sites)+
      (ar.cells+(dir.entries+ar.cells)+37) ≤ outputs →
    ∀ extent ≤ ar.cellStride,
      Directory.ISA.wordBound (Directory.ISA.placementBound dir tabs.privatePairs tabs.livePairs extent) < 2^w

/-- The scale selected before the field, chart and raw declaration pays the exact
directory volume of the frozen program, the largest candidate histogram and all
intermediate label-index products. Only the allocated end of the geometry table
enters the address bound; its real gate program can use any index up to that end. -/
theorem JointSchedule.eventually_selected_raw_writer_room {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n
      let w := b.physical.word n
      let ξ := (s.τ:ℝ)/5
      let X := exterior ξ r n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*((R+1)*V)
      ∀ desc next profile gates outputs width : ℕ,
        let dir := freeDirectory R r (literal s.α n) (b.physical.link n) V (blockWidth (r*n) V) ((epochCopies S)^T*V) desc
        let base := GeometryAdvice.Allocation.stop (next+7*dir.candidates) profile gates outputs width w
        let sizes := selectedSizes base (_root_.OAI.Computability.BorderVNP.Cube.alphabet s.α n) ((R+1)*X) cells cables dir.candidates (R+1) r n profile
        base ≤ 2*r*n → SelectedRawWriterRoom (sizes.selected cube.pred cube.b cube.h cube.copies cube.width)
          dir w X next profile gates outputs width := by
  let order := cube.pred+1
  let limit := LocalRow.templateLimit cube.pred cube.b cube.h cube.copies cube.width
  filter_upwards [b.eventually_cube_primitives cube,b.eventually_selected_histogram_room cube,
    b.eventually_word_capacity 1000000 3,b.eventually_word_capacity 9216 (4+6*order),
    b.eventually_word_capacity limit 0,b.eventually_declaration_room cube,b.eventually_selected_placement_words,
    eventually_ge_atTop 2] with n prim hist big env fixed caps placement large
  have hn : 1 ≤ n := by omega
  intro r R w ξ X start V T cells cables desc next profile gates outputs width dir base sizes baseFit
  let Z := r*n+1
  let ar := sizes.selected cube.pred cube.b cube.h cube.copies cube.width
  have hr : 1 ≤ r := stretch_one ..
  have nz : n ≤ Z := (Nat.le_mul_of_pos_left _ hr).trans (Nat.le_succ _)
  have team : R+1 ≤ Z := prim.2.2.1.trans nz
  have traffic : (R+1)*X ≤ Z^2 := prim.2.2.2.2.1
  have aPos : 0 ≤ (s.α:ℝ) := by exact_mod_cast s.alpha_pos.le
  have literalFit : literal s.α n ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n)
      (show (1:ℝ)-(s.α:ℝ)/3 ≤ 1 by linarith)).trans_eq (Real.rpow_one _))
  have volume : (R+1)*(r*literal s.α n) ≤ Z^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul team ((Nat.mul_le_mul_left _ literalFit).trans (Nat.le_succ _))
  have scaled : 1000000*((R+1)*X)*(R+1) < 2^w := by
    have small := Nat.mul_le_mul traffic team
    calc
      _ = 1000000*(((R+1)*X)*(R+1)) := by ring
      _ ≤ 1000000*(Z^2*Z) := Nat.mul_le_mul_left _ small
      _ = 1000000*Z^3 := by ring
      _ < _ := big.2.2.1
  have largeN : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have αpos : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have sy : 2 ≤ ar.header.d := Nat.lt_ceil.mpr (by
    simp only [Nat.cast_one]; exact Real.one_lt_rpow largeN (by linarith only [αpos]))
  refine ⟨rfl,prim.2.2.2.2.2.2.1,?_,scaled,?_,?_,sy,?_,?_⟩
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left X (Nat.succ_pos _)))).trans_lt scaled
  · change 1000000*(ar.stop+3*(R+1)*(r*literal s.α n))+2*ar.stop < 2^w
    have mass := Nat.mul_le_mul_left (3*(R+1)) (Nat.mul_le_mul_left r literalFit)
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left 1000000
      (Nat.add_le_add_left mass ar.stop)) (2*ar.stop)).trans_lt (hist dir next profile gates outputs width baseFit)
  · intro wires fit
    have zy : 1 ≤ Z^order := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have zz : 1 ≤ Z^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have labels : ar.alphabet ≤ Z^order :=
      Nat.pow_le_pow_left (prim.2.1.trans nz) order
    have vol : wires+dir.teams*((dir.fields+1)*(dir.processors*dir.literal))+1 ≤ 6*Z^2 := by
      change wires+((R+1)*(3*(r*literal s.α n)))+1 ≤ _
      change wires ≤ 2*(R+1)*X at fit
      have wide : wires ≤ 2*((R+1)*X) := by simpa [Nat.mul_assoc] using fit
      have v := Nat.mul_le_mul_left 3 volume
      have eqn : (R+1)*(3*(r*literal s.α n)) = 3*((R+1)*(r*literal s.α n)) := by ring
      omega
    change 4*(wires+dir.teams*((dir.fields+1)*(dir.processors*dir.literal))+1)^2*(ar.alphabet+1)^6 < 2^w
    calc
      _ ≤ 4*(6*Z^2)^2*(2*Z^order)^6 := Nat.mul_le_mul
        (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left vol 2)) (Nat.pow_le_pow_left (by omega) 6)
      _ = 9216*Z^(4+6*order) := by rw [pow_add Z 4 (6*order), Nat.mul_comm 6 order, pow_mul Z order 6]; ring
      _ < _ := env.2.2.1
  · intro frame before
    have space : 1000000*(ar.stop+3*(R+1)*(r*n))+2*ar.stop < 2^w :=
      hist dir next profile gates outputs width baseFit
    have fixedWord : limit < 2^w := by simpa using fixed.2.2.1
    have cap := (caps (((R+1)*X:ℕ):ℝ) (le_refl _)).2
    change ar.ReplayRoom w frame
    refine ⟨rfl,by omega,Nat.mul_pos prim.2.2.2.2.2.1 cube.block_pos,
      FixedCube.packet_bank_pos cube,before,by omega,fixedWord,?_⟩
    exact Nat.lt_trans (Nat.lt_succ_self _) cap
  · intro origin tabs short table extent fits
    exact placement desc next profile gates outputs width cables cells (short.trans literalFit) baseFit table extent fits

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeCorePaths
section
/-! # Bijection between actual guarded private cores and the tagged cube paths -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs Diagonal.CellEntries CellSparse
open scoped Classical

set_option maxHeartbeats 1600000

variable {D C ns ne np n d blocks b h K s : ℕ} {P J Param Gadget Team : Type} [Fintype P]
    {bits' : P → ℕ} (N : Network D P bits') (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (state : Site.Programs N)
    (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (birthWidth : ∀ j, (state (host j)).birth.work = mult j*(slabs j).stride)
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits')
    (number : Gadget ↪ ℕ) (tags : BottomChoices slabs mult → N.Tables (Entry Param Gadget))
    (model : ∀ z, TagModels N edgeID portID state (tags z) number (carryPred host (birthPredicate slabs mult z)))

local notation3 "size" => placedSize N state
local notation3 "supply" => pathSupply N cell edgeID portID owners slot ports
local notation3 "Bank" => (c : Fin C) → Fin (externalBase N cell c size) → Bool
local notation3 "passes" => CorePassed N cell siteID edgeID portID state host slabs mult birthWidth owners slot ports number tags model

variable (owner : Fin ns → ℕ) (reports : Fin C → List (List ℕ))

/-- The actual zero padding and successful compact cell guards on a
complete distributed choice and its initially unchecked private vectors. -/
def GuardedCores (q : Routed (b:=b) (s:=s) owners) (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool) :
    Prop :=
  Path.Pins N cell slot (rawPath N cell edgeID state owners q raw) ∧ ∀ c : Fin C, ∃ out,
    (FinalCell.directory owner N (fun v => (cell v).val) siteID edgeID portID (fun v => (state v).program)
      c.val (reports c)).guardedObservations (lookup (bank N cell c size (privateWires N cell size c (raw c))
        (privateStaging N cell size c (raw c)) (supply q c))) = some out

local notation3 "guard" => GuardedCores N cell siteID edgeID portID state owners slot ports owner reports
variable (ho : ∀ v, owner (siteID v)=(cell v).val) (birthLocal : ∀ v, (state v).birth.Local)
    (schema : ∀ v, (state v).program.Schema) (relative : ∀ v, (state v).program.RelativeBoxes)

include ho birthLocal schema relative in
/-- All emitted private directories pass exactly on the canonical staged
vectors of the nonzero mathematical source sites. -/
theorem guardedCores_iff (q : Routed (b:=b) (s:=s) owners) (raw : Bank) :
    guard q raw ↔ passes q raw := by
  constructor
  · rintro ⟨pads,guarded⟩
    refine ⟨pads,?_⟩
    intro c v
    obtain ⟨out,ok⟩ := guarded c
    have result := (tagged_native_cell_guard N cell siteID edgeID portID state host slabs mult birthWidth owners supply
      number tags model q c raw owner (reports c) ho birthLocal schema relative out).mp ok
    exact ⟨result.2.1 v,congrFun result.2.2 v⟩
  · rintro ⟨pads,sites⟩
    refine ⟨pads,?_⟩
    intro c
    let z := extractBottom N cell siteID size owners slabs mult (fun _ j => retainedLocation N state host slabs mult birthWidth j) q raw
    let g := privateWires N cell size c (raw c)
    let read := tagReadAt N cell edgeID portID state host slabs mult owners supply number tags model z q c g
    let out := (FinalCell.sites siteID owner c.val).flatMap (fun v => if hv : cell v=c then (read ⟨v,hv⟩).observations else [])
    refine ⟨out,(tagged_native_cell_guard N cell siteID edgeID portID state host slabs mult birthWidth owners supply
      number tags model q c raw owner (reports c) ho birthLocal schema relative out).mpr ?_⟩
    exact ⟨rfl,fun v => (sites c v).1,funext fun v => (sites c v).2⟩

variable (pos : Packet n d blocks → TableEntry n b h K s → Gadget)

/-- Reindex the genuine physical cell-core domain by precisely the passing
tagged paths of (11.2). Every private original and every allocated packet
choice appears once, even when its eventual field coefficient is zero. -/
noncomputable def nativeCoreEquiv :
    {a : Routed (b:=b) (s:=s) owners × Bank // guard a.1 a.2} ≃
      (Σ z : BottomChoices slabs mult, {p : Path N cell n d blocks b h K s // pathTag N cell slot (tags z) ports pos p ≠ 0}) :=
  (Equiv.subtypeEquivRight (p:=fun a : Routed (b:=b) (s:=s) owners × Bank => guard a.1 a.2)
    (q:=fun a : Routed (b:=b) (s:=s) owners × Bank => passes a.1 a.2) fun a => guardedCores_iff N cell siteID edgeID portID state host slabs mult birthWidth
    owners slot ports number tags model owner reports ho birthLocal schema relative a.1 a.2).trans
    (coreEquiv N cell siteID edgeID portID state host slabs mult birthWidth owners slot ports number tags model pos)

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPinnedGuards
section
/-! # The padded routed domain of the physical private-cell checks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited

variable {D C ns ne np n d blocks b h K s : ℕ} {P Team : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (siteID : N.Site ↪ Fin ns)
    (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (state : Site.Programs N)
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (reports : Fin C → List (List ℕ))

/-- The exact two native padding checks on the shared/private words of a
distributed selector assignment. This is the predicate used by the physical
control-family cut before report and private choices are indexed. -/
def RoutedPins (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (q : Routed (b:=b) (s:=s) owners) : Prop :=
  ∀ i ∉ Set.range slot,readEnd (fun z => Scatter.Assignment.lookup q.2 (.inl z))
    (fun v e j => Scatter.Assignment.lookup q.2 (.inr (.inl (v,e,j)))) false i=false ∧
    readEnd (fun z => Scatter.Assignment.lookup q.2 (.inl z))
      (fun v e j => Scatter.Assignment.lookup q.2 (.inr (.inl (v,e,j)))) true i=false

/-- All proposed original private core vectors at the already pinned routed
assignments. No staging or private cell guard is tested in this domain. -/
abbrev PinnedRaw := {q : Routed (b:=b) (s:=s) owners // RoutedPins N cell owners slot q} ×
  ((c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)

theorem routedPins_iff (q : Routed (b:=b) (s:=s) owners)
    (z : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool) :
    RoutedPins N cell owners slot q ↔ Path.Pins N cell slot (rawPath N cell edgeID state owners q z) := Iff.rfl

local notation3 (prettyPrint := false) "guard" => GuardedCores N cell siteID edgeID portID state owners slot ports owner reports

/-- Subtotal address lists are consumed by the subsequent count check.
The endpoint and local factor guards depend only on the private bank,
the factor boxes, and their ordered records. -/
theorem guardedCores_report_irrel (other : Fin C → List (List ℕ))
    (a : Routed (b := b) (s := s) owners) (z : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool) :
    guard a z ↔ GuardedCores N cell siteID edgeID portID state owners slot ports owner other a z := Iff.rfl

/-- The successful private directory already certifies the endpoint padding of
its routed input. Forgetting the repeated proof preserves both the whole routed
assignment and the original unchecked bank on each physical cell. -/
def pinnedGuardsEquiv :
    {a : PinnedRaw (s := s) N cell state owners slot // guard a.1.val a.2} ≃
      {a : Routed (b:=b) (s:=s) owners × ((c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool) //
        guard a.1 a.2} where
  toFun a := ⟨(a.val.1.val,a.val.2),a.property⟩
  invFun a := ⟨(⟨a.val.1,(routedPins_iff N cell edgeID state owners slot a.val.1 a.val.2).mpr a.property.1⟩,a.val.2),a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeMeanPaths
section
/-! # Recovered original witnesses and passing paths on the selected native cube placement -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs Diagonal.CellEntries
open scoped Classical

set_option maxHeartbeats 1600000

variable {D C ns ne np n d b h K s exp r : ℕ} {P J Param Gadget Team Hidden A : Type}
    [Fintype P] [Fintype Team] [Fintype Param] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (state : Site.Programs N)
    (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (birthWidth : ∀ j, (state (host j)).birth.work = mult j*(slabs j).stride)
    (teams : Fin (r+1) ≃ Team) (recv : A → Fin C) (w : A → ℕ)
    {eCount : ℕ} (ord : N.CrossingEdge cell ≃ Fin eCount) (cs : List (Fin C)) (nodup : cs.Nodup)
    (cover : cs.toFinset=Finset.univ) (hd : 0<d) (hb : 0<h*b) {W : ℝ} {M : ℕ}
    (budget : PackedLabelBudget N cell recv w W M (d^(n+1)))
    (ports : Ports bits) (number : Gadget ↪ ℕ) (hidden : BottomChoices slabs mult ≃ Hidden)
    (terms : Hidden → Tracked Team Param Gadget exp N)
    (model : ∀ z, TagModels N edgeID portID state (terms (hidden z)).tags number (carryPred host (birthPredicate slabs mult z)))
    (owner : Fin ns → ℕ) (reports : Fin C → List (List ℕ))
    (ho : ∀ v, owner (siteID v)=(cell v).val) (birthLocal : ∀ v, (state v).birth.Local)
    (schema : ∀ v, (state v).program.Schema) (relative : ∀ v, (state v).program.RelativeBoxes)
    (pos : TableEntry n b h K s → Gadget)

local notation3 "packet" => PacketPlacement.ofNativeMean (K:=K) teams s N cell recv w ord cs nodup cover hd hb budget
local notation3 "slot" => meanPackedEmbedding N cell recv w ord cs nodup cover n d hd hb budget
local notation3 "owns" => (fun sel : Packet n d (blocksFor W (h*b) (d^(n+1))) → Selector n K h => greedyOwner r b s (meanPackedLabel N cell recv w cs n d hd) recv w sel)
local notation3 "size" => placedSize N state
local notation3 "Bank" => (c : Fin C) → Fin (externalBase N cell c size) → Bool
local notation3 "checks" => GuardedCores N cell siteID edgeID portID state owns slot ports owner reports

/-- For the exact bins and first-minimum ownership scanned by the native
program, recover the original fine witnesses and the full passing packet path.
The team numbering belongs to the mathematical tensor. The routed payloads
use the actual physical team numbers. -/
noncomputable def nativeMeanCoreEquiv :
    {a : Routed (b:=b) (s:=s) owns × Bank // checks a.1 a.2} ≃
      (Σ z : Hidden, PacketPlacement.Passing packet (terms z) ports pos) := by
  let changeWitness := Equiv.sigmaCongrLeft (β:=fun z : Hidden => PacketPlacement.Passing packet (terms z) ports pos) hidden
  exact (nativeCoreEquiv N cell siteID edgeID portID state host slabs mult birthWidth owns slot ports
    number (fun z => (terms (hidden z)).tags) model owner reports ho birthLocal schema relative (fun _ => pos)).trans changeWitness

local notation3 "decoded" => nativeMeanCoreEquiv N cell siteID edgeID portID state host slabs mult birthWidth teams recv w
  ord cs nodup cover hd hb budget ports number hidden terms model owner reports ho birthLocal schema relative pos

/-- The map reads the actual independent original fine bits from the retained
physical work prefixes, in the selected bottom witness enumeration. -/
theorem nativeMeanCoreEquiv_hidden (a : {a : Routed (b:=b) (s:=s) owns × Bank // checks a.1 a.2}) :
    (decoded a).1 = hidden (extractBottom N cell siteID size owns slabs mult
      (fun _ j => retainedLocation N state host slabs mult birthWidth j) a.val.1 a.val.2) := rfl

/-- The recovered path uses the received payload itself and the actually
guessed private wires of every cell. -/
theorem nativeMeanCoreEquiv_path (a : {a : Routed (b:=b) (s:=s) owns × Bank // checks a.1 a.2}) :
    (decoded a).2.val = rawPath N cell edgeID state owns a.val.1 a.val.2 := rfl

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeCoreDirectory
section
/-! # Shared physical coordinates for a signed column on a fixed public history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.Inherited
open scoped Classical

/-- The private sites, rows, live slots, and team scheduler shared by the
public preparation and the path decoder. A concrete signed history computes
all fields from its retained rows and its physical packet. -/
structure CoreDirectory {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (n d blocks b h K r : ℕ) where
  /-- Public reduced cells, including empty cells. -/
  cells : ℕ
  /-- Padded row directories of the terminal machine. -/
  siteRows : ℕ
  /-- Padded number of cable directory entries. -/
  edgeRows : ℕ
  /-- Padded number of external word identifiers. -/
  portRows : ℕ
  /-- Cell ordinal of each present site. -/
  cell : N.Site → Fin cells
  /-- Public sparse names of each present site, cable and external word. -/
  siteID : N.Site ↪ Fin siteRows
  /-- Address of a retained cable. -/
  edgeID : N.Edge ↪ Fin edgeRows
  /-- Address of a placed external word. -/
  portID : P ↪ Fin portRows
  /-- Actual private program, including retained original work ranges. -/
  programs : Site.Programs N
  /-- Team charged for each group on the chosen selectors. -/
  owners : (Packet n d blocks → Selector n K h) → Fin d → Fin (r+1)
  /-- Occupied live slots in the publicly allocated padded block rectangle. -/
  slot : LiveBit N cell ↪ Slot n d blocks (h*b)

namespace CoreDirectory

variable {D n d blocks b h K r : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    (B : CoreDirectory N n d blocks b h K r)

/-- The routed cube bits after the two actual endpoint padding tests. -/
abbrev Route (symbols : ℕ) := {u : Routed (b:=b) (s:=symbols) B.owners // RoutedPins N B.cell B.owners B.slot u}

/-- Arbitrary guessed original wires and proposed retained work bits before the cell checks. -/
abbrev Bank := (c : Fin B.cells) → Fin (externalBase N B.cell c (placedSize N B.programs)) → Bool

/-- Read owners on occupied sparse rows. Empty row addresses have no private cells. -/
noncomputable def owner (i : Fin B.siteRows) : ℕ := ((Function.partialInv B.siteID i).map (fun v => (B.cell v).val)).getD 0

@[simp] theorem owner_site (v : N.Site) : B.owner (B.siteID v) = (B.cell v).val := by
  simp [owner,Function.partialInv_left B.siteID.injective]

/-- At a fixed raw pin the guard tests the routed endpoint bits and each
original ordered factor check on the same local bank. The report count
addresses enter when a returning report is checked against its observations. -/
def Guard {symbols : ℕ} (pin : Ports bits) (x : B.Route symbols × B.Bank) : Prop :=
  GuardedCores N B.cell B.siteID B.edgeID B.portID B.programs B.owners B.slot pin B.owner (fun _ => []) x.1.val x.2

end CoreDirectory
end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalGuardedOwnerCongr
section
/-! # Guard evaluation is independent of unused public owner rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Crossing CellSparse BankBoxOrdinal
open scoped Classical

variable {V : Type} {ns : ℕ} (row : V ↪ Fin ns) (owner owner' : Fin ns → ℕ)
    (same : ∀ v, owner (row v) = owner' (row v))

include same in
/-- Reading a physical owner table in row order selects the same site list
whenever its entries at occupied indices agree. -/
theorem sites_congr_occupied (c : ℕ) : sites row owner c = sites row owner' c := by
  unfold sites
  generalize List.finRange ns = indices
  induction indices with
  | nil => rfl
  | cons i is ih =>
    cases hi : Function.partialInv row i with
    | none =>
      by_cases h : owner i = c <;> by_cases h' : owner' i = c <;> simp [h,h',hi,ih]
    | some v =>
      have live : row v = i := (row.injective.isPartialInv v i).mp hi
      have eqn : owner i = owner' i := live ▸ same v
      by_cases h : owner' i = c <;> simp [eqn,h,hi,ih]

include same in
/-- The stable prefix of boxes counts only occupied slots preceding the
selected site and therefore has the same absolute directory ordinal. -/
theorem firstBox_congr_occupied (state : V → Site) (v : V) :
    firstBox row owner state v = firstBox row owner' state v := by
  unfold firstBox base
  apply Finset.sum_congr rfl
  intro i _
  cases hi : Function.partialInv row i with
  | none => simp [slots,hi]
  | some u =>
    have live : row u = i := (row.injective.isPartialInv u i).mp hi
    rw [←live,same u,same v]

variable {D ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : N.Site → Site)

/-- The whole compiled cell directory is unchanged on varying owner bits
outside the physical site's image. All merged box references remain correct. -/
theorem directory_congr_occupied (owner owner' : Fin ns → ℕ) (agree : ∀ v, owner (siteID v) = owner' (siteID v))
    (c : ℕ) (reports : List (List ℕ)) :
    directory owner N cell siteID edgeID portID state c reports =
      directory owner' N cell siteID edgeID portID state c reports := by
  unfold directory
  rw [sites_congr_occupied siteID owner owner' agree,funext (firstBox_congr_occupied siteID owner owner' agree state)]

/-- The private record guard reads the compiled box and record sections;
changing the later subtotal address vectors leaves its observations equal. -/
theorem guardedObservations_congr_occupied (owner owner' : Fin ns → ℕ) (agree : ∀ v, owner (siteID v) = owner' (siteID v))
    (c : ℕ) (reports reports' : List (List ℕ)) (bank : ℕ → Bool) :
    (directory owner N cell siteID edgeID portID state c reports).guardedObservations bank =
      (directory owner' N cell siteID edgeID portID state c reports').guardedObservations bank := by
  rw [directory_congr_occupied N cell siteID edgeID portID state owner owner' agree c reports]
  rfl

end Packing.Inherited.FinalCell

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.Inherited Diagonal.CellEntries CellSparse
open scoped Classical

variable {D C ns ne np n d blocks b h K s : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (state : Site.Programs N)
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)

/-- The joint raw-bank guard on each real cell can be frozen at the true
owner of each occupied vertex; all unused owner rows and all later tally
address vectors are immaterial to this exact Boolean path predicate. -/
theorem guardedCores_congr_occupied (owner owner' : Fin ns → ℕ) (agree : ∀ v, owner (siteID v) = owner' (siteID v))
    (reports reports' : Fin C → List (List ℕ)) (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool) :
    GuardedCores N cell siteID edgeID portID state owners slot ports owner reports q raw ↔
      GuardedCores N cell siteID edgeID portID state owners slot ports owner' reports' q raw := by
  unfold GuardedCores
  apply and_congr_right
  intro _
  apply forall_congr'
  intro c
  rw [FinalCell.guardedObservations_congr_occupied N (fun v => (cell v).val) siteID edgeID portID
    (fun v => (state v).program) owner owner' agree c.val (reports c) (reports' c)]

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalDirectoryGuardedPaths
section
/-! # Reconstruction inside an addressed private cell directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.CoreDirectory

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs Diagonal.CellEntries
open scoped Classical

variable {D n d blocks b h K s r : ℕ} {P J Param Gadget Hidden : Type} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} (B : CoreDirectory N n d blocks b h K r)

/-- The path guard of the actual addressed slot table, independent of where
the final tally is written. -/
abbrev Passing (table : N.Tables (Entry Param Gadget)) (x : Ports bits) (pos : TableEntry n b h K s → Gadget) :=
  {v : Path N B.cell n d blocks b h K s // pathTag N B.cell B.slot table x (fun _ => pos) v ≠ 0}

variable (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (widths : ∀ j, (B.programs (host j)).birth.work = mult j*(slabs j).stride)
    (num : Gadget ↪ ℕ) (hidden : BottomChoices slabs mult ≃ Hidden)
    (table : Hidden → N.Tables (Entry Param Gadget))
    (model : ∀ z, TagModels N B.edgeID B.portID B.programs (table (hidden z)) num
      (carryPred host (birthPredicate slabs mult z)))
    (legal : ∀ x, (B.programs x).birth.Local ∧ (B.programs x).program.Schema ∧ (B.programs x).program.RelativeBoxes)
    (x : Ports bits) (pos : TableEntry n b h K s → Gadget)

/-- Decode from the common named directory without expanding the public
route's gate or label computation. -/
noncomputable def guardedPathEquiv :
    {u : B.Route s × B.Bank // B.Guard x u} ≃ (Σ z : Hidden, B.Passing (table z) x pos) :=
  (pinnedGuardsEquiv N B.cell B.siteID B.edgeID B.portID B.programs B.owners B.slot x B.owner (fun _ => [])).trans
    ((nativeCoreEquiv N B.cell B.siteID B.edgeID B.portID B.programs host slabs mult widths B.owners B.slot x
      num (fun z => table (hidden z)) model B.owner (fun _ => []) B.owner_site (fun i => (legal i).1)
      (fun i => (legal i).2.1) (fun i => (legal i).2.2) (fun _ => pos)).trans
        (Equiv.sigmaCongrLeft (β := fun z => B.Passing (table z) x pos) hidden))

/-- The retained work and physical route read back from one private bank,
with no evaluation of the finite-field reader or of any scalar. -/
def Reads (v : B.Route s × B.Bank) (z : Hidden) (path : Path N B.cell n d blocks b h K s) : Prop :=
  z = hidden (extractBottom N B.cell B.siteID (placedSize N B.programs) B.owners slabs mult
    (fun _ j => retainedLocation N B.programs host slabs mult widths j) v.1.val v.2) ∧
    path = rawPath N B.cell B.edgeID B.programs B.owners v.1.val v.2

/-- The recovered original and cube coordinates are the retained work prefix
and the routed slot/private-wire payload read from the source bank. -/
theorem guardedPathEquiv_reads (v : {u : B.Route s × B.Bank // B.Guard x u}) :
    let out := B.guardedPathEquiv host slabs mult widths num hidden table model legal x pos v
    out.1 = hidden (extractBottom N B.cell B.siteID (placedSize N B.programs) B.owners slabs mult
      (fun _ j => retainedLocation N B.programs host slabs mult widths j) v.val.1.val v.val.2) ∧
    out.2.val = rawPath N B.cell B.edgeID B.programs B.owners v.val.1.val v.val.2 := ⟨rfl,rfl⟩

end Cube.Physical.NativeAssignments.CoreDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveCoreAbsent
section
/-! # Failed genuine original guards exclude every physical report and private return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.AssignedCell

open CellSparse FiniteDiagonal.CellTrace

variable {l : ReportLayout} (s : AssignedCell l)

/-- A failed original guard gives zero integer weight for every reported
count and use field on the same original core. -/
theorem reportWeight_zero (unsigned : s.initial.SignFree)
    (bad : ∀ tail,s.initial.guardedObservations (lookup (s.pre++tail))=none) (r : ReportCell l) :
    s.reportWeight r=0 := by
  have len : s.pre.length=s.privateWires+s.boundary.length := by simp [pre]
  have h := checked_report_absent r s.initial s.pre s.bundles unsigned (bad r.bits)
  dsimp only at h
  rw [len] at h
  exact h

/-- No individual positive or negative return of the real clocked private
macro is possible on a failed original guard, even on an arbitrary report. -/
theorem no_return {w n : ℕ} (unsigned : s.initial.SignFree)
    (bad : ∀ tail,s.initial.guardedObservations (lookup (s.pre++tail))=none)
    (hw : 0<w) (profile : s.initial.ProfileWidths)
    (clock : ∀ x : Fin s.report.tailWidth → Bool,Copied.FitsClock s.augmented w n s.privateWires (s.boundary++List.ofFn x))
    (r : ReportCell l) (len : r.bits.length=s.report.tailWidth) (residual : List Bool × Bool) :
    ¬ s.Returns w n r residual := by
  let x := fun i : Fin s.report.tailWidth => r.bits.get (Fin.cast len.symm i)
  have eq : List.ofFn x=r.bits := by
    apply List.ext_getElem (List.length_ofFn.trans len.symm)
    intro j hj hj'
    simp [x]
  have absent := fixed_native_absent s.report s.initial s.assignment s.boundary s.bundles unsigned bad hw profile clock
  have run := absent x residual.1 residual.2
  simpa only [eq,Returns,augmented] using run

end DiagonalTallyCellReports.AssignedCell

namespace Packing.Inherited.FinalCell

open Crossing CellAddresses CellSparse

variable {D M np ns C : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (c : Fin C) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin M)
    (portID : P ↪ Fin np) (owner : Fin ns → ℕ) (state : Site.Programs N)

local notation3 "key" => (fun v => (cell v).val)
local notation3 "progs" => (fun v => (state v).program)
local notation3 "size" => (fun v => (state v).program.size)

/-- The original finite core guard and the genuine native owner-numbered
directory give the same result on every trailing report spelling. -/
theorem finite_guarded_tail (reports : List (List ℕ)) (ho : ∀ v,owner (siteID v)=(cell v).val)
    (hin : ∀ v,(state v).program.incoming=incoming N v) (schema : ∀ v,(state v).program.Schema)
    (locality : ∀ v,(state v).program.Local) (relative : ∀ v,(state v).program.RelativeBoxes)
    (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c size) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) (tail : List Bool) :
    let D := directory owner N key siteID edgeID portID progs c.val reports
    let pre := bank N cell c size g a x
    D.guardedObservations (lookup (pre++tail))=D.guardedObservations (lookup pre) := by
  let widths := FinalReports.bank_sizes N cell progs c
  let gn := g ∘ Fin.cast widths.1
  let an := a ∘ Fin.cast widths.2.1
  let xn := x ∘ Fin.cast widths.2.2
  have eq := FinalTies.bank_nat N cell c progs g a x
  change bank N key c.val size gn an xn=bank N cell c size g a x at eq
  have same := guarded_tail N key c.val siteID edgeID portID owner progs reports ho hin schema locality relative gn an xn tail
  change (directory ..).guardedObservations (lookup (bank N key c.val size gn an xn++tail))=
    (directory ..).guardedObservations (lookup (bank N key c.val size gn an xn)) at same
  simpa only [eq] using same

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI
end
