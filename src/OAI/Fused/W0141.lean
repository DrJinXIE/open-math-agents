-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0126
import OAI.Fused.W0044
import OAI.Fused.B0197x1
import OAI.Fused.W0131
import OAI.Fused.W0076
import OAI.Fused.W0112
import OAI.Fused.B0171x8
import OAI.Fused.W0106
import OAI.Fused.W0087
import OAI.Computability.BorderVNP.DiagonalSignedReferenceFrame
import OAI.Fused.W0094
import OAI.Fused.W0090
import OAI.Fused.B0358
import OAI.Fused.W0128
import OAI.Fused.W0085
import OAI.Fused.W0074
import OAI.Fused.W0075
import OAI.Computability.BorderVNP.DiagonalSelectedRouteTable
import OAI.Fused.W0114
import OAI.Fused.B0257x0
import OAI.Fused.B0107x0
import OAI.Fused.W0078
import OAI.Fused.W0077
import OAI.Fused.W0061

-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedProfileHeader
section
/-! # The actual profile and cube declaration of a jointly prepared row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.CoreDirectory

open Crossing TeamContraction.JointHeader

variable {D n d blocks b h K s r : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    (B : CoreDirectory N n d blocks b h K r)

/-- The pinned selectors determine the unique physical cube declaration.
The preparation supplies its original profile verbatim. Each proposed report
claim subsequently overwrites the placeholder subtotal digits. -/
def issuedHeader {reserve dim digits : ℕ} (profile : Fin reserve → Bool) (v : B.Route s × B.Bank) :
    PositiveFields reserve n d (declarationCap n d blocks b h s) (r+1) dim digits :=
  ⟨profile,broadcast b s v.1.val.1,fun _ => false⟩

end Cube.Physical.NativeAssignments.CoreDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenReportBundleRoom
section
/-! # Original signed seed bundles in the frozen report reservation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Cover Packing Packing.DeckGrid PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open Diagonal.ExternalSew Diagonal.CellEntries BorderVNP.Epoch
open TeamScales TeamContraction ParseBatch ParseBatchVerifier Prewire RoutingISA RoutingISA.SignedTaskArena
open DiagonalTallyAllocation DiagonalTallyCellReports VPVNP
open scoped Classical BigOperators BorderVNP.Epoch.Cube

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {sc : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} sc (E+1) dlog Q A B j)
    {k size R r t pins link inner depth J leaves copies : ℕ}
    {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner (k+1) Edge}
    {order : Fin (GridHosts.tileCount (Fintype.card (Epoch.Cube D)) depth) ≃ (Fin (Fintype.card (Epoch.Cube D)) → Deck (depth+2))}
    {state : ParseTable.State (Fin (k+1) × Bool) size}
    (W : WiredWitness G (Fin.last k) D (Fintype.card (Epoch.Cube D)) depth order state)
variable (position : (Fin (Fintype.card (Epoch.Cube D)) → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖≤1})
    (origin : Fin J ≃ Fin leaves × (Fin (Fintype.card (Epoch.Cube D)) → Deck (depth+2)))
    (code : PairedParameters k size ↪ ℕ) {ns ne np qe qa : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (channels : ((Fin (Fintype.card (Epoch.Cube D)) → Deck (depth+2)) × Direction (Fintype.card (Epoch.Cube D))) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount (Fintype.card (Epoch.Cube D)) depth) ↪ Fin qa)
    (slot base : Fin J → ℕ) (bank : Fin J → ℕ → Bool)
    (initial : TeamContraction.ProcessorSlots.StartupArena) (dir : Directory.Layout)
    (headerFactor profile ceiling outputs field : ℕ) (dirs : GeometryDirectories)
local notation3 (prettyPrint := false) "source" => fun j : Fin J =>
  W.seedUseBundle position code sites edges ports channels groups (origin j).2 (slot j) (base j) copies (bank j)
local notation3 (prettyPrint := false) "task" =>
  b.frozenSignedTask cube (k+1) k size headerFactor initial dir profile ceiling outputs field dirs

/-- The actual seed rows fit the three source-side reserves of the frozen task.
Every leaf contributes a full set of unary uses even when several originals share a destination. -/
theorem JointSchedule.frozenReportBundle_room
    (length : r=stretch b.ρ (k+1))
    (chart : CoverScale.initialDepth (Epoch.Cube D) r (k+1)=depth+1)
    (history : leaves=(epochCopies S)^epochs sc.τ (k+1))
    (teams : leaves*copies=b.physical.teamsPred (k+1)+1)
    {C : ℕ} (owner : Fin J → Fin C) :
    (∀ c : Fin C, supplementWords ((BundleDirectory.sourceRows owner c.val).map source) ≤ (task).p.report.supplementStride) ∧
    (∀ j, (source j).positions.length ≤ (task).p.report.marked) ∧
    (∑ j, (source j).useCount) = (task).p.report.uses := by
  let pars := pairedTableParameters (k+1) size
  have labelCount : Fintype.card (PairedParameters k size)=pars :=
    (Fintype.card_congr (ParseTable.numberedLabelEquiv (ParseTable.pairedNumbering (k+1)) k size)).trans (Fintype.card_fin _)
  have reports := b.frozenSignedTask_reports cube (k+1) k size headerFactor initial dir profile ceiling outputs field dirs
  have shape := reports.2.2.2.1
  have uses := reports.2.2.2.2.1
  rw [←length,chart,Nat.add_sub_cancel,←history,←seedPortCount (D:=D) depth] at shape
  rw [←length,←teams] at uses
  obtain ⟨count,marks,total⟩ := WiredWitness.physicalReportInventory (copies:=copies) (fun _ : Fin leaves => W)
    position origin code (fun _ => sites) (fun _ => edges) ports channels groups slot base bank
  rw [←count] at shape
  refine ⟨fun c => ?_,?_,?_⟩
  · rw [shape]
    apply report_supplement
    exact marks
  · rw [shape]
    exact marks
  · change (∑ j, (source j).useCount) = _ at total
    change (∑ j, (source j).useCount) = leaves*Fintype.card (PairedParameters k size)*Nat.clog 2 (r*(2*k+1)+1)*copies at total
    rw [total,labelCount,uses]
    dsimp only [pars]
    ring

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenPostReportWords
section
/-! # The signed control words read on each actual frozen report return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM

/-- The compacted directory and the words returned by the native fragment
launcher on this team's own report memory. -/
abbrev IssuedReportFrame {w : ℕ} (task : SignedTaskArena.Layout) (pub : Arg → Word w) (m : Memory w)
    (offsets ctl rows : ℕ) : Prop :=
  let out := readings m
  ∃ fr : FragmentDirectoryInput pub m,
    (FragmentRows.Layout.fromFrame (pub 0).val out).Fits w out ∧ fr.layout.count=rows ∧
    fr.bucket=task.fragments.bucket (fr.layout.stream out).length ∧ task.fragments.cells=fr.layout.cells ∧
    fr.layout.host.count=task.cube.cables ∧ fr.control=ctl ∧
    (∀ i : Fin 37, out (ctl+i.val)=task.controls i.val) ∧ FragmentRows.SparseGeometry task fr.layout offsets ctl

/-- Read the six post-report conditions directly from the compacted directory
at the returned memory. The row count is the one consumed by the native
fragment program. -/
theorem FragmentDirectoryInput.postReportWords {w : ℕ} {pub : Arg → Word w} {m : Memory w}
    (fr : FragmentDirectoryInput pub m) (task : SignedTaskArena.Layout) {offsets ctl num : ℕ}
    (compacted : fr.layout.count=num) (cells : task.fragments.cells=fr.layout.cells)
    (cables : fr.layout.host.count=task.cube.cables)
    (controls : ∀ i : Fin 37, readings m (ctl+i.val)=task.controls i.val)
    (sparse : FragmentRows.SparseGeometry task fr.layout offsets ctl) (room : num ≤ task.cube.maxRows) :
    let head := (pub 0).val
    let out := readings m
    let actual := FragmentRows.Layout.fromFrame head out
    actual.Fits w out ∧ out (head+92)=ctl ∧ (∀ i : Fin 37, out (ctl+i.val)=task.controls i.val) ∧
      actual.host.count=task.cube.cables ∧ out (head+9)≤task.cube.maxRows ∧ out (head+11)=task.cube.cells := by
  intro head out actual
  have atFrame : fr.layout=actual := fr.loaded
  refine ⟨atFrame ▸ fr.fit, ?_, controls, atFrame ▸ cables, ?_, ?_⟩
  · exact (congrArg FragmentRows.Layout.control atFrame).symm.trans sparse.control
  · exact (congrArg FragmentRows.Layout.count atFrame).symm.le.trans (compacted.trans_le room)
  · exact (congrArg FragmentRows.Layout.cells atFrame).symm.trans cells.symm

end RoutingISA.Evaluator.ScheduleClock

namespace Diagonal

open Branch Crossing Cover Packing ExternalSew PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales Filter DiagonalResidueRAM VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena RoutingISA.CubeArena
open TeamContraction TeamContraction.ProcessorSlots GeometryAdvice BorderVNP.Cube BorderVNP.Cube.Physical
open RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock
open scoped Classical BorderVNP.Epoch.Cube

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)

/-- On the chosen frozen task, the reserved row table contains all public
directory entries. Each returning visited report thus has its complete
fragment frame, including an empty compacted directory. -/
theorem JointSchedule.frozen_post_report_words (n l size headerFactor : ℕ) (initial : StartupArena)
    (dir : Directory.Layout) (profile ceiling outputs field : ℕ) (dirs : GeometryDirectories)
    (pp lp : ℕ → ℕ × ℕ) {offsets ctl R : ℕ}
    (U : Fin (R+1) → PinStart SparseExterior.driver n (b.physical.word n)) :
    let task := b.frozenSignedTask cube n l size headerFactor initial dir profile ceiling outputs field dirs
    ∀ (u : Fin (R+1)) (p : (U u).Prefix task.id),
    let pub := (U u).pub
    let head := (pub 0).val
    let reported := (PinStart.visits task.id U p).reports.val.2.2
    let out := readings reported
    let actual := FragmentRows.Layout.fromFrame head out
    IssuedReportFrame task pub reported offsets ctl (dir.directory pp lp).length →
    actual.Fits (b.physical.word n) out ∧ out (head+92)=ctl ∧ (∀ i : Fin 37, out (ctl+i.val)=task.controls i.val) ∧
      actual.host.count=task.cube.cables ∧ out (head+9)≤task.cube.maxRows ∧ out (head+11)=task.cube.cells := by
  intro task u p pub head reported out actual receipt
  obtain ⟨fr,_,count,_,cells,cables,_,controls,geo⟩ := receipt
  exact fr.postReportWords task count cells cables controls geo
    ((dir.directory_length_le pp lp).trans (Nat.le_add_right dir.candidates (task.cube.header.d.choose 2)))

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedReportNetwork
section
/-! # Native cable bounds in the returned report's offsets pointer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock.IssuedReportFrame

open VPVNP.BurstRAM Packing.RoutingOutputs

/-- The directory offsets in the report and its control pointer come from its registered network size.
An equality of task layouts identifies these two pointers with those computed from
the physical network at the original site. -/
theorem atPhysicalAddresses {w : ℕ} {physical task : SignedTaskArena.Layout}
    (same : physical = task) {pub : Arg → Word w} {m : Memory w} {origin entries ports rows : ℕ}
    (reported : IssuedReportFrame task pub m (bases origin task.cube.cables task.cube.cells entries).ends
      (controlsBase origin task.cube.cables task.cube.cells entries ports) rows) :
    IssuedReportFrame task pub m (bases origin physical.cube.cables physical.cube.cells entries).ends
      (controlsBase origin physical.cube.cables physical.cube.cells entries ports) rows := by
  subst physical
  exact reported

open Lean Meta Elab Term in
/-- Read the public bank, native addresses and memory from the returned report
itself so elaboration keeps the same occurrence. -/
elab "issuedAtPhysicalNetwork%" same:term:max report:term:max : term => do
  let same ← elabTerm same none
  let report ← elabTerm report none
  let some layouts ← whnfUntil (← inferType same) ``Eq
    | throwError "expected equality of native task layouts"
  let some frame ← whnfUntil (← inferType report) ``IssuedReportFrame
    | throwError "expected a returned native report frame"
  let fields := frame.getAppArgs
  let some ends ← whnfUntil fields[4]! ``Bases.ends | throwError "expected the directory's offsets pointer"
  let some rectangle ← whnfUntil ends.getAppArgs.back! ``bases | throwError "expected native routing addresses"
  let some controls ← whnfUntil fields[5]! ``controlsBase | throwError "expected the native control pointer"
  let layout := layouts.getAppArgs
  let base := rectangle.getAppArgs
  return mkAppN (← mkConstWithLevelParams ``atPhysicalAddresses)
    #[fields[0]!, layout[1]!, layout[2]!, same, fields[2]!, fields[3]!, base[0]!, base[3]!,
      controls.getAppArgs.back!, fields[6]!, report]

end RoutingISA.Evaluator.ScheduleClock.IssuedReportFrame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReferenceReaderBanks
section
/-! # Boot and tally fields on the selected reference-writer frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Tally SharedRows PackedHistoryCircuit
open TeamContraction.ProcessorSlots RoutingISA.SignedTaskArena CellMacro.Generator

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (wire : WireLayout (R+1) r link) (ar : CubeArena.Layout) (D : Packing.Directory.Layout)
    (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (decl : LengthDeclaration ar.n ar.header.d)
    (group : Fin ar.header.d → Fin (R+1)) (frame : ℕ) (header : List Bool)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)
local notation "PL" u => G.pinLayout u (ib u) (hb u) (sb u)

variable (pub : HeaderExterior wire header → Fin (R+1) → Arg → Word w) (mac : HeaderExterior wire header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior wire header → Fin (R+1) → Bank w) (mem : HeaderExterior wire header → Fin (R+1) → Memory w)
    (epoch : ∀ x u, Returns epochPlacement (pub x u) (mac x u) (reg x u) (mem x u))
    (published : ∀ x u, Returns Packing.Directory.ISA.program (pub x u) (mac x u)
      (epoch x u).val.2.1 (epoch x u).val.2.2)
    (endReg : HeaderExterior wire header → Fin (R+1) → Bank w) (out : HeaderExterior wire header → Fin (R+1) → Memory w)
    (events : HeaderExterior wire header → Fin (R+1) → List (TeamRAM.Event w))
    (W : ∀ x u, WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) (pub x u) (mac x u)
      (published x u).val.2.1 (published x u).val.2.2 (events x u) (endReg x u) (out x u))

variable (F : PreparationFrame G wire ar decl header pin pub mac reg mem)
  (chosen : PreparationFrame.WriterProjection G wire ar D pp lp owner decl group frame header pin guess dst ib hb sb
    pub mac reg mem epoch published endReg out events W F)

set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

/-- Independently recovered public returns in a native visit are the
very placement and publication used by the reference writer. This also
identifies the intermediate epoch memory, where the private placement
image is certified. -/
theorem pinned_publication_states {bank : Bank w} {m : Memory w} {p : Arg → Word w} {machines : TeamOpcode.Macros w 8}
    (e : Returns epochPlacement p machines bank m)
    (written : Returns Packing.Directory.ISA.program p machines e.val.2.1 e.val.2.2)
    {o clock : ℕ} {output : Fin o → ℕ} {trace : List (TeamRAM.Event w)} {after : Bank w}
    {fresh dest : ℕ} {geo : Memory w} (actual : GeometryReturn p machines bank m fresh dest clock output trace after geo)
    {placed publishedWords : Memory w} {mr fr : Bank w} {es fs : List (TeamRAM.Event w)}
    (slots : Runs p machines PrivatePlacement.program after geo es mr placed)
    (publish : Runs p machines Packing.Directory.ISA.program mr placed fs fr publishedWords) :
    e.val.2=(mr,placed) ∧ written.val.2=(fr,publishedWords) := by
  let recovered : Returns epochPlacement p machines bank m :=
    ⟨(trace++es,mr,placed),Runs.seq_iff.mpr ⟨_,_,trace,es,rfl,actual.run,slots⟩⟩
  have epochEq := SignedPrep.return_eq_of_empty p machines (show epochPlacement.nativeOnly=true by decide) recovered e
    (by change (trace++es).flatMap _=[]; simp [actual.effects.2.2,Pins.noChoices slots (by decide)])
  have during : e.val.2=(mr,placed) := congrArg (fun z => z.val.2) epochEq.symm
  have afterSlots : Runs p machines Packing.Directory.ISA.program e.val.2.1 e.val.2.2 fs fr publishedWords := by
    rw [during]
    exact publish
  let out : Returns Packing.Directory.ISA.program p machines e.val.2.1 e.val.2.2 := ⟨(fs,fr,publishedWords),afterSlots⟩
  have done := SignedPrep.return_eq_of_empty p machines (show Packing.Directory.ISA.program.nativeOnly=true by decide)
    out written (Pins.noChoices publish (by decide))
  exact ⟨during,congrArg (fun z => z.val.2) done.symm⟩

include chosen in
/-- The common frame's source on this actual exterior is the returning
writer's physical memory. Its private copy of the arbitrary claim and its
reader source are those of the very epoch and directory selected by the
reference constructor, with the original routed team's own substituted pin. -/
theorem PreparationFrame.WriterProjection.sourceBanks
    (x : HeaderExterior wire header) (u : Fin (R+1)) (A : StartupArena) (task : SignedTaskArena.Layout)
    (cubeLayout : task.cube=ar) {res side blocks hdrCap digits : ℕ}
    (fields : JointHeader.PositiveFields res side blocks hdrCap task.cube.teams task.dim digits)
    {gen : Fragment IO} (hardware : Fin (R+1) → Bank w) (args : Fin (R+1) → UnitAddresses)
    (B : BootedPinStart gen G (pub x) hardware args pin x.val u)
    (sub : Fin (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase).guessWidth → Bool)
    (memAt : mem x u=(B.pins sub).val.2.2)
    {entryWords count : ℕ} (packet : entryWords*w≤A.copied) (index : count≤A.count)
    (posI : (args u).ibase=A.ibase) (posH : (args u).hbase=A.hbase) (head : (pub x u 0).val=A.frame)
    (size : A.header=JointHeader.PositiveFields.width res side blocks hdrCap task.cube.teams task.dim digits)
    (seed : HeaderSeed task fields (pub x u) (rawAddress A res side blocks hdrCap) u.val B.memory)
    {o clock : ℕ} {output : Fin o → ℕ} {trace : List (TeamRAM.Event w)} {after : Bank w} {geo : Memory w}
    {fresh dest : ℕ} (actual : GeometryReturn (pub x u) (mac x u) (reg x u) (mem x u)
      fresh dest clock output trace after geo)
    (sourceRoom : A.next≤fresh) (outputRoom : A.next≤dest)
    {edgeCap cellCap gap : ℕ}
    (placement : (Packing.RoutingOutputs.privateLayout A.frame dest edgeCap cellCap D.entries D.description gap).Image
      (readings geo) D.entries (readings (epoch x u).val.2.2))
    (publishedAt : (published x u).val.2.2=Packing.Directory.ISA.publish (epoch x u).val.2.2 A.frame A.next (D.directory pp lp))
    (writer : ReturnedWriters ar D pp lp owner decl group (PL u) (W x u))
    (secondary : A.next ≤ ar.header.header) :
    F.source x u=readings (W x u).sharedInput ∧
      ReaderKept A entryWords count B.memory (B.pins sub).val.2.2 (W x u).sharedInput ∧
      HeaderSeed task fields (pub x u) (rawAddress A res side blocks hdrCap) u.val (W x u).sharedInput := by
  -- Read the preserved words of the scheduled geometry interpreter at its actual pin output.
  have resident (j : ℕ) (hj : j<A.next) : geo j=Pins.preparedMemory
      (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase) (Pins.extendGuess sub) B.memory
      (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase).count j := by
    rw [actual.preserved j (hj.trans_le sourceRoom),memAt,(B.outputs sub).2.2.2.2]
  have read := B.readerAfterProfile A entryWords count packet index posI posH sub geo B.memory B.out B.trace B.boot resident
  have claim := B.headerAfterProfile task A fields posI posH head size sub geo B.memory B.out B.trace B.boot resident seed
  have ready := read.directoryPublished (D.directory pp lp) placement outputRoom packet index
  have checked := HeaderSeed.directoryPublished fields claim head size (D.directory pp lp) placement outputRoom
  rw [←publishedAt] at ready checked
  refine ⟨chosen.image x u,ready.sharedInput ar (W x u) writer head secondary packet index,?_⟩
  subst ar
  exact HeaderSeed.sharedInput task A fields u.val head size (W x u) writer checked secondary

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalDeployedReaderHeader
section
/-! # The actual deployed positive boot, live pins and arbitrary subtotal header -/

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

open SignedTaskArena Routing RoutingISA.Evaluator JointHeader BorderVNP.Cube RoutingISA.CompactMachine

local notation3 (prettyPrint := false) "geomOff" => StartupArena.literal A₀/4
local notation3 (prettyPrint := false) "stripeWidth" => GeometryAdviceRate.stripeWidth
  (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
local notation3 (prettyPrint := false) "geom" => Allocation.stripe fresh reserve (Table.size t) o field geomOff stripeWidth
local notation3 (prettyPrint := false) "geometryBits" => fun _ : Fin (R+1) =>
  GeometryAdvice.serialized (GeometryAdvice.packet (w:=rw) fresh (Allocation.packed fresh reserve (Table.size t) o field rw)
    t (fun i => StartupArena.broadcastBase A₀+1+Fin.val i))
local notation3 (prettyPrint := false) "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord) sites edges ports
  copies bundles (headerFactor*logWidth r (k+1))
local notation3 (prettyPrint := false) "deployed" => reader.deployedFrozenSites physical P S fit W pos sites edges ports
  copies bundles headerFactor L t task exteriorBudget
local notation3 (prettyPrint := false) "extra" u => Allocation.fields (pinned u) fresh reserve (Table.size t) o field geomOff stripeWidth
local notation3 (prettyPrint := false) "payload" u => reader.packetAt (ReaderPlacement.inArena A₀
  (places u).valuation (places u).entry (places u).totals (extra u))
local notation3 (prettyPrint := false) "signedRaw" => rawAddress A₀ task.cube.header.profile task.cube.n task.cube.header.d
  task.cube.header.cap

set_option maxHeartbeats 2600000 in
/-- Every positive boot of the deployed site has the true reader packet
and the exact transmitted subtotal on the very memory used to prepare
its pins. The caller can use its own independently enumerated boot on the
same exterior. All permitted pin guesses preserve that arbitrary claim. -/
theorem ChosenReader.deployed_boot_reader
    (fixed : Routing.Block (R+1)) (regions : JointRoom dir first a (signedBootStripe first) geom)
    (copiesFit : reader.packetBitCount ≤ r) (ceiling : (A₀).next < 2^rw) (hw : 0<rw)
    (teams : task.cube.teams=R+1) (teamFit : R+1<2^rw) (secondary : (A₀).next ≤ task.cube.header.header)
    (endFits : task.endAddress rw query guesses reader.gates < 2^rw) :
    let T := deployed
    let G := wiringWith physical P T indexWidth link (k+1) ec fit
    let off := adviceOffsetWith physical r 32 64 rw (k+1)
    let args := fun u => (A₀).unitAddresses off (payload u)
    let frame := fun u => G.transferFrame u (args u).header (args u).dst
    let loc := fun u => G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
    (∀ u, (args u).Fitted G u (payload u) (T.publicWords u) off ∧
      packetUnitBudget (args u).advice.count rw (frame u) (loc u) ≤ T.limit.val) →
    ∀ (pin : Fin indexWidth → Bool) (x : {z // PositiveExterior G args pin rw z}) (u : Fin (R+1))
      (B : BootedPinStart SparseExterior.driver G T.publicWords T.registers args pin x.val u),
      let args₀ := args u
      let F := G.processorFields u pin x.val args₀.ibase args₀.hbase args₀.starbase
      let head := observed L x.val fixed
      B.used ≤ T.limit.val ∧ BootHeaderState F (frame u) args₀.advice (payload u) (T.publicWords u) head B.out B.memory ∧
      JointImage dir first a (signedBootStripe first) geom [] (geometryBits u) strings u.val F ∧
      ∀ p : PositiveFields task.cube.header.profile task.cube.n task.cube.header.d task.cube.header.cap
        task.cube.teams task.dim rw, p.bits=head →
        HeaderSeed task p (T.publicWords u) signedRaw u.val B.memory ∧
        ∀ g : Fin (loc u).guessWidth → Bool, ReaderKept A₀ (6+3*reader.gates+query) indexWidth
          B.memory (B.pins g).val.2.2 (B.pins g).val.2.2 ∧
          HeaderSeed task p (T.publicWords u) signedRaw u.val (B.pins g).val.2.2 := by
  intro T G off args frame loc ready pin x u B args₀ F head
  obtain ⟨boot,good⟩ := reader.booted_positive_sites physical P ordinary fit (fun i => (places i).valuation)
    (fun i => (places i).entry) (fun i => (places i).totals) (fun i => extra i) L dir (signedBootStripe first)
    geom (fun _ => []) geometryBits strings SparseExterior.driver fixed pin regions copiesFit ceiling hw ready
  obtain ⟨paid,loaded,image⟩ := good x u
  have same := (boot x u).boot.unique_of_deterministic (by decide) B.boot
  have traceEq := same.1
  have saved := same.2.2
  have bank := same.2.1
  change BootHeaderState F (frame u) args₀.advice (payload u) (T.publicWords u) head (boot x u).out (boot x u).memory at loaded
  rw [bank,saved] at loaded
  refine ⟨?_,loaded,image,?_⟩
  · change traceCost B.trace+2 ≤ _
    rw [←traceEq]
    exact paid
  intro p actual
  have size : (A₀).header=PositiveFields.width task.cube.header.profile task.cube.n task.cube.header.d
      task.cube.header.cap task.cube.teams task.dim rw := by
    change L.header=_
    exact (observed_length L x.val fixed).symm.trans ((congrArg List.length actual).symm.trans p.bits_length)
  have positive : 0<L.header := by rw [show L.header=(A₀).header from rfl,size]; unfold PositiveFields.width; omega
  have literal : (payload u).extension = signedProfileExtension task (signedBudgetWords rw exteriorBudget) dir origin task.cube.cables task.cube.cells
      signedRaw u.val rw fresh reserve (Table.size t) o field geomOff stripeWidth := by
    apply ChosenReader.deployedFrozenSites_fields
  have seed := B.taskHeader task A₀ p (payload u) (signedBudgetWords rw exteriorBudget) dir origin task.cube.cables task.cube.cells
    fresh reserve (Table.size t) o field geomOff stripeWidth literal (by simpa only [actual] using loaded) rfl size teams secondary endFits
    teamFit le_rfl hw
  have bounds := reader.chosen_packet_pin_bounds physical P T fit (fun i => (places i).valuation)
    (fun i => (places i).entry) (fun i => (places i).totals) (fun i => extra i) L u positive copiesFit ceiling
  refine ⟨seed,fun g => ⟨B.readerAtPin A₀ _ _ bounds.2.2.2.2.2.2 rfl rfl g,?_⟩⟩
  rw [(B.outputs g).2.2.2.2]
  apply HeaderSeed.afterPins task A₀ p (pins := loc u) (Pins.extendGuess g) seed _ rfl rfl size
  let op := reader.siteOperandsWith physical P ordinary (fun i => ReaderPlacement.inArena A₀
    (places i).valuation (places i).entry (places i).totals (extra i)) fit L.header u
  have fitsAll := reader.arena_fitsWith physical P ordinary fit (fun i => (places i).valuation)
    (fun i => (places i).entry) (fun i => (places i).totals) (fun i => extra i) L u positive copiesFit ceiling
  exact op.frameBase_word ((ordinary).publicWords u) fitsAll.1

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalDeployedLeadClock
section
/-! # The lead reader clock on the physically installed frozen signed tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins RoutingISA.Evaluator CompactMachine CellMacro.Generator JointHeader
open scoped Classical BigOperators

set_option maxRecDepth 6000
set_option maxHeartbeats 3500000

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


local notation3 (prettyPrint := false) "held" => reader.deployedFrozenSites physical P S fit W pos sites edges ports
  copies bundles headerFactor L t task exteriorBudget
local notation3 (prettyPrint := false) "off" => StartupArena.literal A₀/4
local notation3 (prettyPrint := false) "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve t.size o field*rw) r
local notation3 (prettyPrint := false) "wordExt" u => Allocation.fields (pinned u) fresh reserve t.size o field off ell
local notation3 (prettyPrint := false) "payloads" => fun _ : Fin (R+1) =>
  GeometryAdvice.serialized (GeometryAdvice.packet (w:=rw) fresh (Allocation.packed fresh reserve t.size o field rw) t
    (fun i => StartupArena.broadcastBase A₀+1+Fin.val i))
local notation3 (prettyPrint := false) "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord) sites edges ports
  copies bundles (headerFactor*logWidth r (k+1))

/-- The actual ordinary operand bank in the signed frozen literal is the
startup allocator's unit, including its exact dense advice count. -/
theorem ChosenReader.deployed_publicOperands (u : Fin (R+1)) :
    let A := A₀
    let packet := reader.nativePacket (task.valuation rw) (task.entry rw query guesses reader.gates)
      A.ibase A.hbase task.tallyBits (wordExt u)
    (held).publicWords u=(A.operands u (adviceOffsetWith physical r 32 64 rw (k+1)) packet).bank
      ((ordinary).publicWords u) := by
  intro A packet
  let vals := fun _ : Fin (R+1) => task.valuation rw
  let entries := fun _ : Fin (R+1) => task.entry rw query guesses reader.gates
  let totals := fun _ : Fin (R+1) => task.tallyBits
  let extensions := fun v : Fin (R+1) => wordExt v
  exact congrArg (fun o : PacketOperands => o.bank ((ordinary).publicWords u))
    (reader.siteOperands_arenaWith physical P ordinary fit vals entries totals extensions L u)

/-- The chosen deployed literal bounds every returning lead reader before
any later machine acceptance is known. The local receipt can contain
arbitrary declared subtotals. -/
theorem ChosenReader.deployedLeadClock
    (fixed : Routing.Block (R+1))
    (regions : JointRoom dir first a (signedBootStripe first) (Allocation.stripe fresh reserve t.size o field off ell))
    (positive : 0 < L.header) (copiesFit : reader.packetBitCount ≤ r)
    (ceiling : (A₀).next < 2^rw) (hw : 0<rw) (teamFit : R+1<2^rw)
    (param : task.p.parameters=pairedTableParameters (k+1) s)
    (gadgets : Fintype.card (paid.Entry ⊕ ι)=task.p.report.gadgets) (teams : task.cube.teams=R+1)
    (position : (A₀).next ≤ task.cube.header.header) (endRoom : task.endAddress rw query guesses reader.gates < 2^rw) :
    let A := A₀
    let z := held
    let wire := wiringWith physical P z indexWidth link (k+1) ec fit
    let pack := fun v : Fin (R+1) => reader.nativePacket (task.valuation rw) (task.entry rw query guesses reader.gates)
      A.ibase A.hbase task.tallyBits (wordExt v)
    let off₀ := adviceOffsetWith physical r 32 64 rw (k+1)
    let args := fun v : Fin (R+1) => A.unitAddresses off₀ (pack v)
    let frame := fun u => wire.transferFrame u (args u).header (args u).dst
    let loc := fun u => wire.pinLayout u (args u).ibase (args u).hbase (args u).starbase
    (∀ u, packetUnitBudget (args u).advice.count rw (frame u) (loc u) ≤ z.limit.val) →
    ∀ (col : Fin indexWidth → Bool) (x : {e // PositiveExterior wire args col rw e})
      (B : BootedPinStart SparseExterior.driver wire z.publicWords z.registers args col x.val 0)
      (p : B.start.Prefix task.id),
      ReaderKept A (6+3*reader.gates+query) indexWidth B.memory (B.pins p.1).val.2.2 p.2.val.2.2 →
      let mac := install SparseExterior.driver (k+1) B.start.routines
      ∀ call : Returns callOwnedCells (z.publicWords 0) mac p.2.val.2.1 p.2.val.2.2,
      ∀ finish : Returns (finishExpansion signedOccurrences) (z.publicWords 0) mac call.val.2.1 call.val.2.2,
      ∀ {P₀ L₀ F H : ℕ},
        PinStart.PhysicalPost (teams:=R+1) (d:=pairedTableParameters (k+1) s+Fintype.card (paid.Entry ⊕ ι))
          (width:=rw) 0 task P₀ L₀ F H (z.publicWords 0) mac call.val.2.1 call.val.2.2 finish →
        ∀ ret : Returns leadEntry (z.publicWords 0) mac finish.val.2.1 finish.val.2.2, traceCost ret.val.1 ≤ 7+reader.charge := by
  intro A z wire pack off₀ args frame loc clock col x B p kept mac call finish P₀ L₀ F H post ret
  let edge : Routing.Block (R+1) := ⟨(⟨0,by have h := L.three; omega⟩,⟨1,by have h := L.three; omega⟩),Nat.zero_lt_one⟩
  have headerCap : L.header≤r*link := by have h := L.fits edge; omega
  have ready (u : Fin (R+1)) : (args u).Fitted wire u (pack u) (z.publicWords u) off₀ ∧
      packetUnitBudget (args u).advice.count rw (frame u) (loc u) ≤ z.limit.val := by
    refine ⟨?_,clock u⟩
    rw [show z.publicWords u=_ from reader.deployed_publicOperands physical P S fit W pos sites edges ports copies bundles headerFactor L t task exteriorBudget u]
    exact fitted_programArena physical P z fit L.header reader.packetBitCount u (pack u) ((ordinary).publicWords u)
      L.three positive headerCap (reader.packetAt_length (ReaderPlacement.inArena A (task.valuation rw)
        (task.entry rw query guesses reader.gates) task.tallyBits (wordExt u))).le copiesFit ceiling
  have loaded := (reader.deployed_boot_reader physical P S fit W pos sites edges ports copies bundles headerFactor L t task
    exteriorBudget fixed regions copiesFit ceiling hw teams teamFit position endRoom ready col x 0 B).2.1
  let values := fun _ : Fin (R+1) => task.valuation rw
  let starts := fun _ : Fin (R+1) => task.entry rw query guesses reader.gates
  let totals := fun _ : Fin (R+1) => task.tallyBits
  let extensions := fun u : Fin (R+1) => wordExt u
  let place := fun u : Fin (R+1) => ReaderPlacement.inArena A (values u) (starts u) (totals u) (extensions u)
  let ops := reader.siteOperandsWith physical P ordinary place fit L.header
  have geom := reader.chosen_packet_pin_bounds physical P z fit values starts totals extensions L 0 positive copiesFit ceiling
  have base := (ops 0).frameBase_word ((ordinary).publicWords 0)
    (reader.arena_fitsWith physical P ordinary fit values starts totals extensions L 0 positive copiesFit ceiling).1
  have receipt := SignedTaskArena.joint_ordinary S (fun _ => task) A (fun _ => origin) (fun _ => 0)
    (fun _ => query) (fun _ => guesses) (fun _ => reader.gates) ops dir first pack
    (signedBootStripe first) (Allocation.stripe fresh reserve t.size o field off ell) (fun _ => []) payloads strings 0
  have length : (pack 0).entry.length=6+3*reader.gates+query := DiagonalResidueRAM.payload_length ..
  exact B.supported_lead_ticks reader p task A param gadgets teams rw (extensions 0) (JointHeader.observed L x.val fixed) rfl rfl rfl base
    geom.1 geom.2.1 geom.2.2.1 geom.2.2.2.1 geom.2.2.2.2.1 position geom.2.2.2.2.2.1
    call finish post.receipt post.location post.retained loaded receipt.2.2.2.2.2
    (length.symm ▸ geom.2.2.2.2.2.2) endRoom (length.symm ▸ kept) ret


end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReferenceOwnedSources
section
/-! # The reference writer's reader and header on the reconstructed physical source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Scatter Scatter.Assignment SignedPrep TeamRows Tally
open DiagonalTallyPacketEmit CellMacro.Generator JointHeader ProcessorSlots SignedTaskArena
set_option maxHeartbeats 1500000
set_option maxRecDepth 7500

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} (sa : SignedTaskArena.Layout) {decl : LengthDeclaration sa.cube.n sa.cube.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w}
    {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks →
      Selector sa.cube.n sa.cube.K sa.cube.h) → Fin sa.cube.header.d → Fin (R+1)}
    (S : SourceReports sa.cube owners) (F : PreparationFrame G L sa.cube decl header pin pub mac reg mem)
    (B : F.Builders fixed sa.id owners) (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared sa.cube owners decl // S.pins v.val}) (reports : S.actual q.val.val)

local notation3 (prettyPrint := false) "full" => (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩
local notation3 (prettyPrint := false) "raw" => declaredWords sa.cube owners decl q.val
local notation3 (prettyPrint := false) "z" => F.replay fixed raw
local notation3 (prettyPrint := false) "physical" => (B raw).owned.symm ⟨q.val.val,q.val.property,rfl⟩
local notation3 (prettyPrint := false) "family" => ownedHistory sa.cube (pub z.1) (mac z.1)
  (fun u => ((B raw).constants u).val.2.1) (fun u => ((B raw).constants u).val.2.2) physical
local notation3 (prettyPrint := false) "visited" => fun u =>
  (visitsEquiv sa.id (pub full.1 u) (mac full.1 u) (reg full.1 u) (mem full.1 u)).symm (full.2 u)

/-- On the canonical inverse of a declared route and its original report
tapes, read both protected snapshots on the very owned state that the
visits of the actual positive team return. The proof uses the recovered
selector of the concrete delivery, including when the following field
computation is zero. -/
theorem PreparationFrame.sourceEquiv_owned_banks
    (template : Frame) (slots : ℕ) {teams : Fin (R+1) → TeamHistory w}
    (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner F.origin F.stride
      teams (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u)))
    (writer : SharedWriters f F.rows (F.source z.1)) (rows : f.receivedRows F.rows F.group=(raw).val)
    (handoff : OwnedHandoff f F.rows (F.source z.1) sa.cube decl F.group template sa.id slots family)
    (observed : ∃ path, ObservedOwned sa.cube decl F.group family owners (f.receivedRows F.rows F.group) path)
    (A : StartupArena) {entries indices reserve axes groups cap digits : ℕ}
    (fields : PositiveFields reserve axes groups cap sa.cube.teams sa.dim digits)
    (u : Fin (R+1)) (prior boot pinMem : Memory w)
    (source : F.source z.1 u=readings prior)
    (keep : ReaderKept A entries indices boot pinMem prior)
    (seed : HeaderSeed sa fields (pub z.1 u) (rawAddress A reserve axes groups cap) u.val prior)
    (head : (pub z.1 u 0).val=A.frame) (placement : A.next ≤ sa.cube.header.header)
    (packet : entries*w ≤ A.copied) (index : indices ≤ A.count)
    (size : A.header=PositiveFields.width reserve axes groups cap sa.cube.teams sa.dim digits) :
    ReaderKept A entries indices boot pinMem (visited u).owned.val.2.2 ∧
      HeaderSeed sa fields (pub full.1 u) (rawAddress A reserve axes groups cap) u.val (visited u).owned.val.2.2 := by
  let seen (v : Symbols sa.cube.header.d → List Bool) := ∃ a, ObservedOwned sa.cube decl F.group family owners v a
  have exactReceipt := (B raw).observedReceipt physical ((congrArg seen rows).mp observed)
  simp only [Equiv.apply_symm_apply] at exactReceipt
  have actual : ObservedOwned sa.cube decl F.group family owners (f.receivedRows F.rows F.group) q.val.val :=
    (congrArg (fun v => ObservedOwned sa.cube decl F.group family owners v q.val.val) rows).mpr exactReceipt
  have first := writer.returned_reader sa (F.frame z.1) handoff actual u prior source keep head placement packet index
  have second := writer.returned_header_seed sa A fields (F.frame z.1) handoff actual u prior head size placement seed
    (fun j _ => congrFun source j)
  have matchHistory := F.sourceEquiv_owned_history fixed S B agree q reports
  let banks (a : TeamRows.Returns (Fin (R+1)) sa.cube w) := ReaderKept A entries indices boot pinMem (a.output u) ∧
    HeaderSeed sa fields (a.pub u) (rawAddress A reserve axes groups cap) u.val (a.output u)
  exact Eq.mpr (congrArg banks matchHistory) ⟨first,second⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSupportedPostRate
section
/-! # Budget of the physical tally rectangle and the lead reader on the same batch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Branch Cover TeamScales PackedHistoryCircuit.Normalized VPVNP
open scoped Classical

variable {F : Type} [Field F] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}
    {S : SiteSchedule G} {a extra E d Q A B j : ℕ} {s : EpochScales S a extra}

/-- A single length threshold pays both the allocator's actual rectangular
team/coordinate/word scan and the native residue reader including its guard.
The size bound on the reader precedes all choices of common field and chart. -/
theorem JointSchedule.eventually_signed_post_rectangle (b : JointSchedule s (E+1) d Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ l, n=l+1 →
      let r := stretch b.ρ n
      let teams := b.physical.teamsPred n+1
      let w := b.physical.word n
      let T := f (adviceScale b.σ b.ρ n)
      ∀ {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart teams r w w w (T+6)), reader.charge ≤ c*(T+1)^k →
          let dim := pairedTableParameters (l+1) size+Fintype.card (G.Entry ⊕ ι)
          512*(teams+1)*(dim+1)*(w+1)+(7+reader.charge) ≤ r := by
  filter_upwards [b.physical.eventually_nativePackets (G:=G) (aux:=aux) (q:=q) f hf c k 4096,
    b.eventually_word_capacity 1 1] with n packets words
  intro l eqn
  subst n
  intro r teams w T size ord common chart prime alg reader bound dim
  have teamPos : 0<teams := Nat.succ_pos _
  have wordPos : 0<w := by
    have room : 1*(r*(l+1)+1)^1 < 2^w := words.2.2.1
    by_contra! no
    rw [show w=0 by omega] at room
    simp at room
  have pPos : 0 < pairedTableParameters (l+1) size := by
    apply Fintype.card_pos_iff.mpr
    exact ⟨Sum.inl (0,⟨0,by omega⟩)⟩
  have dimPos : 0<dim := pPos.trans_le (Nat.le_add_right ..)
  have paid := packets chart reader bound 0 0 0 0 0 (fun _ => 0)
  change 4096*(_+_+reader.charge+1+teams*(dim*w)) < r at paid
  have scaled : 512*(teams+1)*(dim+1)*(w+1) ≤ 4096*(teams*(dim*w)) := by
    calc
      _ ≤ 512*(2*teams)*(2*dim)*(2*w) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 512 (by omega)) (by omega)) (by omega)
      _ = _ := by ring
  omega

open RoutingISA RoutingISA.SignedTaskArena RoutingISA.CubeArena
open PackedHistoryCircuit.Normalized.SelectedSchedule

/-- Both post-call budgets on the very signed arena used in the chosen startup.
Its exponent digits, parameter entries and gadget axes come from the same
field chart and reader as the real header. -/
theorem JointSchedule.eventually_startup_post_rates {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule s (E+1) d Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ l, n=l+1 →
      let r := stretch b.ρ n
      let teams := b.physical.teamsPred n+1
      let w := b.physical.word n
      let T := f (adviceScale b.σ b.ρ n)
      let expBits := Nat.clog 2 (r*(2*l+1)+1)
      ∀ {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart teams r w w w (T+6)), reader.charge ≤ c*(T+1)^k →
        ∀ base traffic cells cables candidates profile bundles marked header body : ℕ,
        let sizes := selectedSizes base (BorderVNP.Cube.alphabet s.α n) traffic cells cables candidates teams r n profile
        let a₀ := sizes.selected cube.pred cube.b cube.h cube.copies cube.width
        ∀ id (geometry : GeometryDirectories),
        let params := physicalParameters a₀ geometry n bundles marked (pairedTableParameters (l+1) size) expBits
          (Fintype.card (G.Entry ⊕ ι)) w header body
        let ar : SignedTaskArena.Layout := ⟨a₀,id,params⟩
        ar.cube.teams*(ar.p.parameters*expBits) ≤ r ∧
          512*(ar.cube.teams+1)*(ar.dim+1)*(w+1)+(7+reader.charge) ≤ r := by
  filter_upwards [b.eventually_signed_post_rectangle (G:=G) (aux:=aux) (q:=q) f hf c k,
    b.eventually_reader_physical_room (G:=G) (aux:=aux) (q:=q) f hf c k] with n rectangle slots
  intro l hn r teams w T expBits size ord common chart fact alg reader charged
    base traffic cells cables candidates profile bundles marked header body sizes a₀ id geometry params ar
  exact ⟨(slots l hn chart reader charged).2.2.le,rectangle l hn chart reader charged⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedScheduleCounts
section
/-! # Physical counts of the signed label and demand scheduler -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Cover Crossing Packing TeamScales Shortening Shortening.PublicCapacity
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {F : Type} [Field F] {e : PaidIdentity F D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {extra a E dlog Q A B j : ℕ} {s : EpochScales S a extra}

/-- A constant depending only on the initial deck dimension, accounting for all
initial directed cables, the four sewn cable slots, and every data candidate. -/
noncomputable def signedRowConstant (D : ℕ) := Fintype.card (DeckGrid.Direction (Fintype.card (Epoch.Cube D)))+18

/-- Count the real terminal cells, padded internal and external cable slots, and
every emitted seven-word data row, before and after reading private placements.
The growth and multiplicity are exactly those used by the calibrated window. -/
theorem JointSchedule.eventually_signed_schedule_counts (b : JointSchedule s E dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let M := max ((epochGrowth S extra)^T) R
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      let J := (epochCopies S)^T*V
      1 ≤ r ∧ 1 ≤ R ∧ R ≤ M ∧ r ≤ V ∧ (V:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) ∧
      J ≤ R*V ∧ R ≤ Cube.alphabet s.α n ∧ ∀ desc,
        let dir := ExternalSew.freeDirectory (b.physical.teamsPred n) r (literal s.α n) (b.physical.link n)
          V (blockWidth (r*n) V) J desc
        dir.candidates ≤ 8*(R*V) ∧ ∀ pp lp,
        1+cells+cables+(dir.directory pp lp).length ≤ signedRowConstant D*(V+1)*(M+1) := by
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 ≤ (s.τ:ℝ) := by exact_mod_cast s.tau_pos.le
  have block := ExternalSew.eventually_block_fields (Epoch.Cube D) α0 s.alpha_small τ0 s.tau_small
    (epochCopies_pos S) s.copy_rate
  filter_upwards [b.eventually_lengths 0,b.eventually_directory_cover,block,
    eventually_compiled_dimensions S s,eventually_ranges S s (fun _ => 0) (fun _ => 0),
    eventually_ge_atTop 1] with n size cover slots dims range hn
  intro r R start V T M cells cables J
  let deg := Fintype.card (DeckGrid.Direction (Fintype.card (Epoch.Cube D)))
  have hr : 1 ≤ r := stretch_one ..
  have hR : 1 ≤ R := Nat.succ_pos _
  have leR : R ≤ M := le_max_right ..
  have vRoom : (V:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) := size.cover.2.2.2.1
  have original : J ≤ R*V := Nat.mul_le_mul_right V cover.2.2
  have realn : (1:ℝ) ≤ n := by exact_mod_cast hn
  have abc : R ≤ Cube.alphabet s.α n := by
    have grow : (R:ℝ) ≤ (n:ℝ)^(3*(s.α:ℝ)) := size.teams.2.trans
      (Real.rpow_le_rpow_of_exponent_le realn (by linarith))
    exact (Nat.cast_le (α := ℝ)).mp (grow.trans (Nat.le_ceil _))
  refine ⟨hr,hR,leR,cover.1,vRoom,original,abc,?_⟩
  intro desc dir
  have short : literal s.α n ≤ n := Nat.floor_le_of_le (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le realn (show 1-(s.α:ℝ)/3 ≤ 1 by linarith))
  have aligned := slots r hr (r*n) (Nat.mul_pos hr hn) le_rfl
  have count := dir.candidates_le aligned.1 le_rfl ((Nat.mul_le_mul_left r short).trans aligned.2.1) cover.1 original
  refine ⟨count,?_⟩
  intro pp lp
  let old := boundary S start T
  let bot := bottom (D:=D) start
  have rows := epochRows_le e S.positiveFanIn S.rounds (interiors S) V (bins S) (seedCount S start)
    (range r hr).1 bot T
  change old.volume V ≤ (epochRowFactor S)^T*bot.volume V at rows
  have bots : bot.volume V ≤ (deg+3)*(V+1) := by
    change V+V*deg+V+1 ≤ (deg+3)*(V+1)
    nlinarith
  have grow : (epochRowFactor S)^T ≤ M+1 := ((Nat.pow_le_pow_left (epochGrowth_bounds S extra).2.2.2.2.1 T).trans
    (le_max_left _ _)).trans (Nat.le_succ M)
  let sizeBound := (V+1)*(M+1)
  have edges : old.edges ≤ (deg+3)*sizeBound := calc
    old.edges ≤ old.volume V := by unfold Shape.volume; omega
    _ ≤ (epochRowFactor S)^T*bot.volume V := rows
    _ ≤ (M+1)*((deg+3)*(V+1)) := Nat.mul_le_mul grow bots
    _ = (deg+3)*sizeBound := by dsimp only [sizeBound]; ring
  have live : R*V ≤ sizeBound :=
    (Nat.mul_le_mul (Nat.le_succ V) (leR.trans (Nat.le_succ M))).trans' (Nat.mul_comm R V).le
  have atLeast : V+1 ≤ sizeBound := Nat.le_mul_of_pos_right (V+1) (Nat.succ_pos M)
  have cellsLow : cells ≤ V := (dims r hr).1
  have emitted : (dir.directory pp lp).length ≤ 8*(R*V) := (dir.directory_length_le pp lp).trans count
  change 1+cells+(old.edges+4*(R*V))+(dir.directory pp lp).length ≤ (deg+18)*(V+1)*(M+1)
  rw [Nat.mul_assoc (deg+18)]
  change _ ≤ (deg+18)*sizeBound
  nlinarith [Nat.mul_le_mul_left 8 live,Nat.mul_le_mul_left 4 live]

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPublishedSourceWindows
section
/-! # The uniform phase windows on the actual signed publication and arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales RoutingISA RoutingISA.Evaluator RoutingISA.LocalRow ScheduleClock _root_.OAI.Computability.BorderVNP.Cube CubeArena
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E d Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra}

set_option maxRecDepth 5000 in
/-- The real four published size words, selected cube address space, and the
physical packet and reader charges put all five signed phases within their
uniform budgets. The history, cell descriptions and actual route image are
chosen only after the length threshold. -/
theorem JointSchedule.eventually_published_source_windows (b : JointSchedule s (E+1) d Q A B j)
    (degree fixed emitted H : ℕ) (exponent : E+2≤degree) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let w := b.physical.word n
      let ξ := (s.τ:ℝ)/5
      let X := exterior ξ r n
      let a := cube.pred+1
      let bitWidth := Tally.selectorWidth cube.pred cube.copies cube.h
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      let J := (epochCopies S)^T*V
      let P := RoutingISA.Evaluator.publicWork a s.α r n R
      let windows := s.signedWindows degree (512*(a+bitWidth+1)) fixed emitted H n r
      ∀ (desc base reserve k outputs field : ℕ),
        let dir := ExternalSew.freeDirectory (b.physical.teamsPred n) r (literal s.α n) (b.physical.link n)
          V (blockWidth (r*n) V) J desc
        let sizes := selectedSizes base (Cube.alphabet s.α n) (R*X) cells cables dir.candidates R r n reserve
        let ar := sizes.selected cube.pred cube.b cube.h cube.copies cube.width
        ∀ pp lp, ∀ (frame saved axis words core powers rectangle reader : ℕ) (after : ℕ → ℕ),
          let rows := dir.directory pp lp
          let l := LabelIndex.layout frame after
          let g := weightLayout ar frame axis
          let t := teamLayout ar (b.physical.teamsPred n)
          let h := ar.header.decoder saved
          let geo := GeometryAdviceRate.ticks k reserve outputs field w
          let costs := phaseCharges core geo fixed R V J cells J (descriptorTicks l after (ar.alphabet-1) a g t)
            (declarationTicks h cube.pred bitWidth) cables (ar.alphabet^2+X+1) emitted H w words powers X rectangle reader
          ar.stop < 2^w → l.cells=ar.cells → l.cableCount=ar.cables → l.deliveryCount=rows.length → l.labels=ar.alphabet →
          (w+1)*words≤⌈P⌉₊ → outputs≤⌈P⌉₊ → (geo:ℝ)≤P → cells≤outputs → J≤outputs →
          powers≤r*logWidth r n → rectangle+reader≤r →
          core≤2048*(X+(R+1)^3+(rows.length+ar.header.d.choose 2)+r+1) →
          costs.core≤windows.core ∧ costs.before≤windows.before ∧ costs.argumentsCalls≤windows.argumentsCalls ∧
            costs.finish≤windows.finish ∧ costs.reader≤windows.reader := by
  let bits := Tally.selectorWidth cube.pred cube.copies cube.h
  have paid := b.eventually_signed_source_windows degree bits (signedRowConstant D) fixed emitted H exponent
  filter_upwards [b.eventually_signed_schedule_counts,b.eventually_cube_primitives cube,b.eventually_lengths 0,paid]
    with n counts primitive sizes₀ run
  intro r R w ξ X a bitWidth start V T cells cables J P windows desc base reserve k outputs field dir sizes ar
    pp lp frame saved axis words core powers rectangle reader after rows l g t h geo costs room
    nativeCells nativeCables nativeDeliveries nativeLabels wordCost outputCost geometry capCells capJ
    paidPowers paidReader paidRoute
  let Z := Routing.labelCount a s.α n
  obtain ⟨_,_,_,_,_,jCap,nTeams,all⟩ := counts
  have labels : l.labels=Z := nativeLabels
  have symbols : 2 ≤ ar.header.d := (show 2 ≤ R from (Nat.le_succ 2).trans sizes₀.teams.1).trans nTeams
  have sys : 1 ≤ Z := Nat.one_le_pow _ _ (show 1 ≤ ar.header.d from by omega)
  have included : g.groups≤l.labels := by
    rw [nativeLabels]
    change ar.header.d ≤ ar.header.d^a
    exact Nat.le_self_pow (by change cube.pred+1≠0; omega) _
  have decoder := PackedHistoryCircuit.signed_decoder_widths ar saved symbols primitive.2.2.2.2.2.1 rfl room
  have total := (all desc).2 pp lp
  have actual := run words k reserve outputs field J cells J core powers rectangle reader l after g t h
    (by rw [nativeCells,nativeCables,nativeDeliveries]; exact total) labels sys nativeCells.symm rfl nTeams included
    rfl rfl decoder.1 decoder.2 wordCost outputCost geometry jCap capCells capJ paidPowers paidReader
    (by rw [nativeDeliveries]; exact paidRoute)
  rw [nativeCables] at actual
  exact actual

end Diagonal

end BorderVNP
end Computability
end OAI
end
