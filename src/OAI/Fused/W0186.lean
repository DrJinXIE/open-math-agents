-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0172
import OAI.Fused.W0161
import OAI.Fused.W0080
import OAI.Fused.W0162
import OAI.Fused.W0143
import OAI.Fused.W0155
import OAI.Fused.W0115
import OAI.Fused.W0131
import OAI.Fused.W0076
import OAI.Fused.W0112
import OAI.Fused.B0171x8
import OAI.Fused.W0095
import OAI.Fused.W0138
import OAI.Fused.W0045
import OAI.Fused.W0035
import OAI.Fused.W0153
import OAI.Fused.W0156
import OAI.Fused.W0117
import OAI.Fused.W0160
import OAI.Fused.W0147

-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedSourcePost
section
/-! # The joint raw prefix's issued argument, complete post and retained reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP VPVNP.BurstRAM FiniteEvaluator DiagonalTallyAllocation DiagonalTallyCellReports
open DiagonalTallyRAM DiagonalTallyMaterialize BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Physical
open BorderVNP.Cube.Padding.Banks TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader
open TeamContraction.JointHeader.PositiveFields ScheduleClock Crossing TeamScales CellPacketGeometry
open RoutingISA.Transmission RoutingISA.CompactMachine CellMacro.Generator Diagonal.Layout
open Diagonal.ExternalSew.Fragments Routing Cube.Scatter Cube.TeamRows Cube.Scatter.Assignment
open DiagonalTallyPacketEmit SignedTaskArena
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500

variable {w R n : ℕ} (a : SignedTaskArena.Layout) (U : Fin (R+1) → PinStart SparseExterior.driver n w)
    (active : JointPrefix a.id U) (teamCount : a.cube.teams=R+1) (teamSlot : Fin (R+1))
    (offsets ctl live ports : ℕ)
local notation3 (prettyPrint := false) "asTeam" => Fin.cast teamCount.symm teamSlot
local notation3 (prettyPrint := false) "pub" => (U teamSlot).pub
local notation3 (prettyPrint := false) "mac" => install SparseExterior.driver n (U teamSlot).routines
local notation3 (prettyPrint := false) "V" => visits a.id U (active teamSlot)

variable {r sites pins link inner : ℕ} {Edge : Type} {G : Wiring R r sites pins link inner n Edge}
    {livePin : Fin pins → Bool} {wire : WireLayout (R+1) r link} {common : List Bool}
    {publicAt : HeaderExterior wire common → Fin (R+1) → Arg → Word w}
    {macroAt : HeaderExterior wire common → Fin (R+1) → TeamOpcode.Macros w 8}
    {regsAt : HeaderExterior wire common → Fin (R+1) → Bank w}
    {memoryAt : HeaderExterior wire common → Fin (R+1) → Memory w}
    {decl : LengthDeclaration a.cube.n a.cube.header.d}
    (F : PreparationFrame G wire a.cube decl common livePin publicAt macroAt regsAt memoryAt)
    (seen : HeaderExterior wire common) (ext : Exterior R r link → Bool)
    {owners : (Packet a.cube.n a.cube.header.d a.cube.header.blocks →
      Selector a.cube.n a.cube.K a.cube.h) → Fin a.cube.header.d → Fin (R+1)}
    {template : DiagonalTallyPacketEmit.Frame} {rows : ℕ} (route : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) owners)
    (atOwned : F.ReturnedOwnershipAt a seen ext template rows route (ownedVisits (ar:=a.cube) U active))

local notation3 (prettyPrint := false) "owner" => Fin.valEmbedding ∘ owners route.1
local notation3 (prettyPrint := false) "A" => bankData route.2 a.cube.header.packetBase a.cube.singleBank
local notation3 (prettyPrint := false) "ctrl" => a.controlRows teamSlot.val ((pub 0).val) offsets ctl live ports
local notation3 (prettyPrint := false) "parts" => (argumentVisitsEquiv pub mac (V).reports.val.2.1 (V).reports.val.2.2).symm (V).arguments
local notation3 (prettyPrint := false) "weights" => LocalRow.weightLayout a.cube (pub 0).val decl.1.val
local notation3 (prettyPrint := false) "teams" => LocalRow.teamLayout a.cube R

variable {Site E I Operand P : Type} [Fintype P] [Fintype Operand] {description wp wd bits : ℕ}
    {label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d}
    {recv : Operand → Fin a.cube.cells} {incoming : Operand → ℕ} {routed : ℕ → ℕ} {f : FragmentRows.Layout}
    {bundles b : ℕ} (bundleOwner : Fin bundles → Fin a.cube.cells)
    (bundleHeader : Fin bundles → Packing.BottomReports.BundleHeader)
local notation3 (prettyPrint := false) "H" => a.openInputs teamSlot.val (pub 0).val offsets ctl live ports bundles b bundleOwner bundleHeader

include teamCount atOwned in
/-- Eliminate the one physical launch at this joint prefix only once. Its
elected RAM, sparse source, proposed rows and prepared submitted scanner work
remain tied together all the way to the argument and post-call clocks. -/
theorem post_on_issued_sources {q : ReportCursor} (axis : Fin (a.cube.n+1))
    (selected : owners route.1 = greedyOwner (blocks:=a.cube.header.blocks) (K:=a.cube.K) (h:=a.cube.h)
      R a.cube.b a.cube.s label recv incoming route.1)
    (outside : ℕ) (positive : 0<a.cube.h*a.cube.b) (alphabet : 0<a.cube.header.d)
    {physicalLayout : ReportLayout} {atCell : Fin a.cube.cells → ReportCell physicalLayout}
    {original sampled : List (ReportCell physicalLayout)} {emitted : ℕ → CellPacket.Placed Site} {geometry : ℕ → ℕ}
    {extra : ℕ → List CellSparse.Record} {submitted : ℕ → SparseExterior.Owned}
    (argumentBudget : ℕ) {emissionMemory : Memory w} (nativeEmission : emissionMemory=(parts).1.val.2.2)
    (issued : ∃ (profile assigned : ℕ → ℕ) (native : SparseSource a.id U (active teamSlot))
      (S : SparseReportSources Site E I P a.cube decl label recv incoming assigned teamSlot.val description wp wd
        a.cube.teams a.p.parameters bits native.source f routed ctrl (readings emissionMemory)),
      GroupWeights.ScheduleResult weights teams profile assigned ∧
      GroupWeights.PhysicalImage weights profile a.cube.header.blocks a.cube.b a.cube.K a.cube.h decl label recv incoming ∧
      (TeamBudget.Layout.mk (R+1) outside (teams).totals).Passes assigned ∧
      ProducedRoster a ctrl (readings emissionMemory) S.places S.geometry S.extra native.source ∧
      PreparedReportInput pub (V).controls.val.2.2 (S.reportRows (team:=teamSlot)) q description ∧
      S.LocalReadback (team:=teamSlot) geometry emitted extra submitted atCell original sampled ∧
      traceCost (afterRoute a.id U (active teamSlot)).val.1+
        privateDirectoryTicks pub (afterRoute a.id U (active teamSlot)).val.2.2 ≤ argumentBudget)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter (pub 0).val ctl axis) physicalLayout original q)
    (demand : ℕ)
    (pointers : ∀ i, LookupPointers (a.lookupFrame i) a.after.ids (pub 0).val (F.source seen teamSlot))
    (openPlace : OpenSuffix.Placement H a.cube a.before (pub 0).val (readings (V).owned.val.2.2))
    (openReady : OpenSuffix.Ready H (pub 0).val (readings (V).owned.val.2.2) w)
    (zero : physicalLayout.zeroAddr=a.cube.stop) (width : physicalLayout.countWidth≤w)
    (marked : ∀ c∈original, ∀ b∈c.bundles, ∀ p∈b.positions, p.parameter<2^w ∧ p.place<w)
    (reported : IssuedReportFrame a pub (V).reports.val.2.2 offsets ctl (F.dataDir.directory F.privatePlacement F.livePlacement).length)
    (directoryRoom : (F.dataDir.directory F.privatePlacement F.livePlacement).length ≤ a.cube.maxRows)
    {reserve axes groups cap subt u v k : ℕ} (startup : StartupArena)
    (addresses : a.FinishAddresses startup ctl reserve axes groups cap subt w u v k)
    (fields : PositiveFields reserve axes groups cap a.cube.teams a.dim subt)
    (headEq : (pub 0).val=startup.frame)
    (layout : physicalLayout.parameters=a.p.parameters ∧ physicalLayout.gadgets=a.p.report.gadgets)
    {boot : Memory w} {entries indices : ℕ}
    (protectedBanks : ReaderKept startup entries indices boot ((U teamSlot).pins (active teamSlot).1).val.2.2
      (V).owned.val.2.2 ∧ HeaderSeed a fields pub (rawAddress startup reserve axes groups cap) teamSlot.val (V).owned.val.2.2)
    (readerCopied : entries*w≤ startup.copied) (readerIndices : indices≤ startup.count)
    {batch length logPower readerTicks : ℕ} {α ξ : ℝ}
    (windows : a.FinishWindows batch w wp wd bits outside
      ⌈publicWork (a.cube.n+1) α batch length (R+1)⌉₊
      ⌈localWork (a.cube.n+1) logPower α ξ batch length (R+1)⌉₊ readerTicks) :
    let publicCost := ⌈publicWork (a.cube.n+1) α batch length (R+1)⌉₊
    let localCost := ⌈localWork (a.cube.n+1) logPower α ξ batch length (R+1)⌉₊
    let gateCost := cubeCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
      (argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s)
    let rowCost := TeamRowClock.physicalCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
    traceCost (afterRoute a.id U (active teamSlot)).val.1+
      privateDirectoryTicks pub (afterRoute a.id U (active teamSlot)).val.2.2 ≤ argumentBudget ∧
      ReaderKept startup entries indices boot ((U teamSlot).pins (active teamSlot).1).val.2.2 (active teamSlot).2.val.2.2 ∧
        ∀ (call : Returns callOwnedCells pub mac (active teamSlot).2.val.2.1 (active teamSlot).2.val.2.2)
          (z : Returns (finishExpansion signedOccurrences) pub mac call.val.2.1 call.val.2.2),
        Nonempty (PinStart.PhysicalPost (d:=a.dim) (width:=subt) teamSlot a publicCost localCost gateCost rowCost
          pub mac call.val.2.1 call.val.2.2 z) := by
  subst emissionMemory
  intro publicCost localCost gateCost rowCost
  obtain ⟨_,_,writer,_,owned,observed⟩ := atOwned
  obtain ⟨profile,assigned,native,S,schedule,image,pass,production,seed,readback,charge⟩ := issued
  have produced : ProducedRoster a ctrl (readings (parts).1.val.2.2) emitted geometry extra native.source := by
    rw [←readback.placedEq,←readback.geometryEq,←readback.extraEq]
    exact production
  refine ⟨charge,?_⟩
  exact post_on_launched_joint_prefix a U active teamCount teamSlot offsets ctl live ports writer (F.frame seen)
    owned observed demand native.source S bundleOwner bundleHeader axis schedule image selected outside positive
    alphabet pass readback seed alloc (pointers _) openPlace openReady zero width marked reported directoryRoom produced
    startup addresses fields protectedBanks.2 headEq layout protectedBanks.1 readerCopied readerIndices windows

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedWriterRetention
section
/-! # The physical original writer and report frame of one issued prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP VPVNP.BurstRAM FiniteEvaluator DiagonalTallyAllocation DiagonalTallyCellReports
open DiagonalTallyRAM DiagonalTallyMaterialize BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Physical
open BorderVNP.Cube.Padding.Banks TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader
open TeamContraction.JointHeader.PositiveFields ScheduleClock Crossing TeamScales CellPacketGeometry
open RoutingISA.Transmission RoutingISA.CompactMachine CellMacro.Generator Diagonal.Layout
open Diagonal.ExternalSew.Fragments Routing Cube.Scatter Cube.TeamRows Cube.Scatter.Assignment
open DiagonalTallyPacketEmit SignedTaskArena
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500

variable {w R n : ℕ} (a : SignedTaskArena.Layout) (U : Fin (R+1) → PinStart SparseExterior.driver n w)
    (active : JointPrefix a.id U) (teamSlot : Fin (R+1))
    (offsets ctl live ports : ℕ)
local notation3 (prettyPrint := false) "pub" => (U teamSlot).pub
local notation3 (prettyPrint := false) "mac" => install SparseExterior.driver n (U teamSlot).routines
local notation3 (prettyPrint := false) "V" => visits a.id U (active teamSlot)

variable {r sites pins link inner : ℕ} {Edge : Type} {G : Wiring R r sites pins link inner n Edge}
    {livePin : Fin pins → Bool} {wire : WireLayout (R+1) r link} {common : List Bool}
    {publicAt : HeaderExterior wire common → Fin (R+1) → Arg → Word w}
    {macroAt : HeaderExterior wire common → Fin (R+1) → TeamOpcode.Macros w 8}
    {regsAt : HeaderExterior wire common → Fin (R+1) → Bank w}
    {memoryAt : HeaderExterior wire common → Fin (R+1) → Memory w}
    {decl : LengthDeclaration a.cube.n a.cube.header.d}
    (F : PreparationFrame G wire a.cube decl common livePin publicAt macroAt regsAt memoryAt)
    (seen : HeaderExterior wire common) (ext : Exterior R r link → Bool)
    {owners : (Packet a.cube.n a.cube.header.d a.cube.header.blocks →
      Selector a.cube.n a.cube.K a.cube.h) → Fin a.cube.header.d → Fin (R+1)}
    {template : DiagonalTallyPacketEmit.Frame} {rows : ℕ} (route : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) owners)
    (atOwned : F.ReturnedOwnershipAt a seen ext template rows route (ownedVisits (ar:=a.cube) U active))


variable {writerReg writerEnd : Bank w} {entered after : Memory w} {events : List (TeamRAM.Event w)}
    (W : WriterHistory a.cube.n (Tally.selectorWidth a.cube.n a.cube.K a.cube.h) (U teamSlot).pub
      (install SparseExterior.driver n (U teamSlot).routines) writerReg entered events writerEnd after)
    (done : ReturnedWriters a.cube F.dataDir F.privatePlacement F.livePlacement F.cellOwner decl F.group
      (G.pinLayout teamSlot (F.inputBase teamSlot) (F.columnBase teamSlot) (F.referenceBase teamSlot)) W)
    (source : F.source seen teamSlot=readings W.sharedInput)

include atOwned done source in
/-- A reached owned scan retains the physical words of its own published
writer. Both sides name the same returned origin even when the selected
preparation uses a different index for it. -/
theorem issued_writer_host :
    CubeAllocation.HostRetention a.cube (pub 0).val (readings entered) (readings W.dataInput)
      (readings (V).owned.val.2.2) := by
  obtain ⟨H,f,writer,_,handoff,observed⟩ := atOwned
  have pubEq : pub=(H teamSlot).pub := handoff.pub teamSlot
  have primary : (pub 0).val+112 ≤ a.cube.header.header := by
    rw [pubEq]
    exact (handoff.room teamSlot).primary
  have frame : F.rows.frame=(pub 0).val :=
    (handoff.frame teamSlot).trans (congrFun (congrArg readings pubEq) 0).symm
  have retained (j : ℕ) (hj : j<a.cube.records)
      (extent : j<a.cube.header.header+13 ∨ a.cube.publicBase≤j)
      (n13 : j≠(pub 0).val+13) (n46 : j≠(pub 0).val+46) :
      readings (V).owned.val.2.2 j=readings W.dataInput j := by
    have kept := writer.owned_output_static (F.frame seen) handoff observed teamSlot j hj extent (frame ▸ n13) n46
    have low : W.sharedInput j=W.dataInput j := by
      rw [W.dataImage done.emission.demand.ready,DataWriter.publish,Function.update_of_ne n13,
        Packing.Directory.ISA.putWords_outside _ _ _ _ (.inl (done.emission.demand.records ▸ hj))]
    exact kept.trans ((congrFun source j).trans (congrArg Fin.val low))
  obtain ⟨_,_,_,_,_,_,_,_⟩ := a.cube.writer_order
  refine ⟨primary,fun j hj n13 n46 => (retained j (by omega) (.inl (by omega)) n13 n46).trans
    (congrArg Fin.val (done.low j hj)),?_⟩
  intro j lo hi
  exact retained j hi (.inr lo) (by omega) (by omega)

local notation3 (prettyPrint := false) "rep" => (V).reports.val.2.2
local notation3 (prettyPrint := false) "frag" => FragmentRows.Layout.fromFrame (pub 0).val (readings rep)

include atOwned done source in
/-- The original arbitrary issued prefix recovers its full fragment frame,
including the precise length of its own preparation frame's routed input
directory. The report may contain any submitted bits. -/
theorem issued_writer_report_frame
    {fit : (FragmentRows.Layout.fromFrame (pub 0).val (readings rep)).Fits w (readings rep)}
    {cells : a.fragments.cells=(FragmentRows.Layout.fromFrame (pub 0).val (readings rep)).cells}
    (e : FragmentRows.SparseEmission a frag rep fit cells)
    (A : StartupArena) {reserve axes groups cap width query guesses gates : ℕ}
    (addresses : a.FinishAddresses A ctl reserve axes groups cap width w query guesses gates)
    (atFrame : (pub 0).val=A.frame) (geometry : FragmentRows.SparseGeometry a frag offsets ctl)
    (controls : ∀ i : Fin 37, readings rep (ctl+i.val)=a.controls i.val)
    {J b : ℕ} (home : Fin J → Fin a.cube.cells) (headers : Fin J → Packing.BottomReports.BundleHeader)
    (ready : OpenSuffix.Ready (a.openInputs teamSlot.val (pub 0).val offsets ctl live ports J b home headers)
      (pub 0).val (readings (V).owned.val.2.2) w)
    (placement : OpenSuffix.Placement (a.openInputs teamSlot.val (pub 0).val offsets ctl live ports J b home headers)
      a.cube a.before (pub 0).val (readings (V).owned.val.2.2))
    {L : ReportLayout} {cs : List (ReportCell L)} {q : ReportCursor} {desc : ℕ}
    (seed : PreparedReportInput pub (V).controls.val.2.2 cs q desc)
    (allocated : ReportAllocation a.before a.after (a.cube.cellWriter (pub 0).val ctl decl.1) L cs q) :
    IssuedReportFrame a pub rep offsets ctl (F.dataDir.directory F.privatePlacement F.livePlacement).length := by
  have kept := issued_writer_host a U active teamSlot F seen ext route atOwned W done source
  have read := a.signed_report_words home headers (V).controls (V).reports seed kept ready placement allocated rfl
  exact e.issuedWriterFrame A addresses atFrame geometry controls W done read

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedWriterOperand
section
/-! # The physical writer at the public operand of an original team -/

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

/-- Read the two placement arrays and their writer from the native epoch and
publication registered by this pin. The resulting locations and writer are
indexed by the public operand of the received team. -/
theorem PublishedPin.writer_at_frame_of_returns
    (sources : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields
      pub mac v postPin pinMem preRegs prePlace usedPin profCost)
    (epoch : Returns epochPlacement pub mac postPin pinMem)
    (published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2)
    (operand : Arg → Word w) (mid : Memory w) (public_eq : operand=pub)
    (head : (operand 0).val=a.frame) (middle_eq : epoch.val.2.2=mid) :
    let loc := privateLayout (operand 0).val origin task.cube.cables task.cube.cells dir.entries dir.description gap
    let tabs := bases origin task.cube.cables task.cube.cells dir.entries
    let pp := Directory.ISA.placement (readings mid) (loc).raw
    let lp := Directory.ISA.placement (readings mid) (tabs).livePairs
    published.val.2.2=Directory.ISA.publish mid (operand 0).val a.next (dir.directory pp lp) ∧
    (loc).Fits w (readings prePlace) ∧ (loc).Image (readings prePlace) dir.entries (readings mid) ∧
    Nonempty (SlottedWriter task.cube dir pp lp (a.operands u slot packet).layout operand mid a.next
      (Sum.elim (Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells))
        (cell ∘ original))
      (numbered (reserveID (C:=task.cube.cells) (suppliedID N cell edgeID portID)))
      (Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)) (fun _ => dir.description))) := by
  subst operand
  simpa only [head, middle_eq] using
    (PublishedPin.actual_slotted task dir N cell edgeID portID original live a u slot packet origin gap f hdr
      fields pub mac v postPin pinMem preRegs prePlace usedPin profCost sources epoch published)

end PackedHistoryCircuit

namespace FiniteEvaluator.CubeAllocation

open RoutingISA Packing VPVNP.BurstRAM

/-- The issued owner retains the writer's published RAM at its physical
address after identifying the native publication with the emitted memory. -/
theorem HostRetention.at_written_memory {w head : ℕ} {ar : CubeArena.Layout}
    {published written : Memory w} {before after : ℕ → ℕ} (same : published=written)
    (kept : HostRetention ar head (readings published) before after) :
    HostRetention ar head (readings written) before after :=
  same ▸ kept

end FiniteEvaluator.CubeAllocation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalVisitedRetainedReportWords
section
/-! # Reading the selected writer's published words on its original report return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP VPVNP.BurstRAM FiniteEvaluator DiagonalTallyAllocation DiagonalTallyCellReports
open BorderVNP.Cube BorderVNP.Cube.Physical Packing Evaluator.ScheduleClock

variable {R n w : ℕ} (task : SignedTaskArena.Layout)
    (U : Fin (R+1) → PinStart SparseExterior.driver n w) {u : Fin (R+1)}
    (active : (U u).Prefix task.id)
local notation3 (prettyPrint := false) "V" => visits task.id U active
local notation3 (prettyPrint := false) "pub" => (U u).pub
local notation3 (prettyPrint := false) "head" => (pub 0).val

/-- The report following the original return reads the initial directory from the
same placed memory using its actual public frame word. -/
theorem retainedReportWords
    {placed : Memory w} {first base : ℕ} {records : List Directory.Row}
    {written : ℕ → ℕ} (frame : first=head)
    (retained : CubeAllocation.HostRetention task.cube head
      (readings (Directory.ISA.publish placed first base records)) written (readings (V).owned.val.2.2))
    {J bankBits offsets ctl live ports : ℕ} (home : Fin J → Fin task.cube.cells)
    (headers : Fin J → BottomReports.BundleHeader)
    (ready : OpenSuffix.Ready (task.openInputs u.val head offsets ctl live ports J bankBits home headers)
      head (readings (V).owned.val.2.2) w)
    (placement : OpenSuffix.Placement (task.openInputs u.val head offsets ctl live ports J bankBits home headers)
      task.cube task.before head (readings (V).owned.val.2.2))
    {L : ReportLayout} {cells : List (ReportCell L)} {q : ReportCursor} {width : ℕ}
    (seed : PreparedReportInput pub (V).controls.val.2.2 cells q width)
    {banks : CellBanks.Layout} (allocation : ReportAllocation task.before task.after banks L cells q)
    (start : banks.bankStart=task.cube.cellBank) :
    SignedTaskArena.ReportWords task head (readings (Directory.ISA.publish placed head base records)) written
      (readings (V).reports.val.2.2) true := by
  subst first
  exact task.signed_report_words home headers (V).controls (V).reports seed retained ready placement allocation start

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedEmissionAtFrame
section
/-! # The fragment emitter on the original joint return's report memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM FragmentRows SignedTaskArena ScheduleClock TeamContraction.ProcessorSlots
open CellMacro.Generator CompactMachine TeamContraction.JointHeader

variable {R w n : ℕ} (a : SignedTaskArena.Layout) (U : Fin (R+1) → PinStart SparseExterior.driver n w)
    (active : JointPrefix a.id U) (u : Fin (R+1)) (offsets ctl rows : ℕ)
local notation3 (prettyPrint := false) "v" => visits a.id U (active u)
local notation3 (prettyPrint := false) "pub" => (U u).pub
local notation3 (prettyPrint := false) "mac" => install SparseExterior.driver n (U u).routines
local notation3 (prettyPrint := false) "m" => (v).reports.val.2.2
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame (pub 0).val (readings m)
local notation3 (prettyPrint := false) "st" => (argumentVisitsEquiv pub mac (v).reports.val.2.1 m).symm (v).arguments

/-- The reported native directory and selected bounds produce the original
emitter and identify its actual register and memory return. Neither a
previous selection of an emitter nor a later cell return is required. -/
theorem issuedEmissionAtFrame (A : StartupArena) {reserve axes groups cap width inputs guesses gates : ℕ}
    (addr : a.FinishAddresses A ctl reserve axes groups cap width w inputs guesses gates)
    (head : (pub 0).val=A.frame) (report : IssuedReportFrame a pub m offsets ctl rows)
    (count : rows≤a.cube.maxRows) :
    ∃ (fit : (f).Fits w (readings m)) (cells : a.fragments.cells=(f).cells) (e : SparseEmission a f m fit cells),
      e.bank=(st).1.val.2.1 ∧ e.output=(st).1.val.2.2 ∧ SparseGeometry a f offsets ctl ∧
      ∀ i : Fin 37, readings m (ctl+i.val)=a.controls i.val := by
  obtain ⟨fr,_,compacted,_,cells,cables,_,words,geom⟩ := report
  have seen := fr.postReportWords a compacted cells cables words geom count
  have low : (pub 0).val+112≤ctl := by rw [head]; exact addr.place.beforeControl
  have below : ctl+37≤a.fragments.quads := (geom.controller.trans (arena_order a).1)
  obtain ⟨e,bank,memory⟩ := FragmentRows.emission_of_return pub mac (v).reports.val.2.1 m a seen.1 seen.2.1
    seen.2.2.1 low below seen.2.2.2.1 seen.2.2.2.2.1 seen.2.2.2.2.2 addr.endFit (st).1.property
  exact ⟨_,_,e,bank,memory,fr.loaded ▸ geom,words⟩

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenReportDirectoryAllocation
section
/-! # The chosen frozen report allocation for one local opening -/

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

open FiniteEvaluator ReportDirectory
variable {frame ctl team offsets live nports bitWidth : ℕ}
local notation "w" => b.physical.word (k+1)
local notation "digits" => Nat.clog 2 (r*(2*k+1)+1)
local notation "axes" => Fintype.card (Epoch.Cube D)

/-- The frozen task has exactly the original tile roster, magnitude-bit
width and hidden leaf/copy cardinality used in the local allocation. -/
theorem JointSchedule.frozenReportAllocation_shape
    (length : r=stretch b.ρ (k+1)) (chart : CoverScale.initialDepth (Epoch.Cube D) r (k+1)=depth+1)
    (history : leaves=(epochCopies S)^epochs sc.τ (k+1)) (copyCount : copies=TeamScales.width (k+1) sc.α) :
    (task).p.report = reportBounds (task).cube (leaves*GridHosts.tileCount axes depth)
        (seedSiteCapacity (k+1) r axes depth) (task).p.parameters digits (task).p.report.gadgets w ∧
      leaves*copies=(task).cube.teams := by
  have shape := (b.frozenSignedTask_reports cube (k+1) k size headerFactor initial dir profile ceiling outputs field dirs).2.2.2.1
  rw [←length,chart,Nat.add_sub_cancel,←history,←seedPortCount (D:=D) depth] at shape
  refine ⟨shape,?_⟩
  have actual := (b.sizes (Nat.succ_pos k)).1
  change b.physical.teamsPred (k+1)+1=TeamScales.width (k+1) sc.α*(epochCopies S)^epochs sc.τ (k+1) at actual
  rw [history,copyCount,mul_comm]
  exact actual.symm

/-- Allocate the actual compact report rows from one returned native
opening. The team embedding and grammar numbering are those of the frozen
seed plan; the private bank contents can be arbitrary. -/
theorem JointSchedule.frozenReportDirectory_allocation
    (length : r=stretch b.ρ (k+1)) (chart : CoverScale.initialDepth (Epoch.Cube D) r (k+1)=depth+1)
    (history : leaves=(epochCopies S)^epochs sc.τ (k+1)) (copyCount : copies=TeamScales.width (k+1) sc.α)
    (home : Fin J → Fin (task).cube.cells) (axis : Fin ((task).cube.n+1)) (owned : ℕ → ℕ)
    (counts : ℕ → Fin (task).p.report.gadgets → Fin (task).p.report.countWidth → Bool)
    (room : (task).OpenRoom frame offsets ctl live nports J (2^bitWidth) w)
    (place : OpenSuffix.Placement ((task).openInputs team frame offsets ctl live nports J bitWidth home
      (ReportBundle.header ∘ source)) (task).cube (task).before frame owned)
    {wp wd X P L reader : ℕ} (windows : (task).FinishWindows r w wp wd digits X P L reader)
    (supplied : ∀ c : Fin (task).cube.cells, owned (offsets+2*(task).cube.cables+c.val) ≤ TeamScales.width (k+1) (1/5)) :
    let directory := (task).bundleLayout frame ctl J
    let rows := (task).controlRows team frame offsets ctl live nports
    let rep := reportLayout (task).before (task).after frame ctl (task).p.parameters (task).p.siteWidth (task).p.bodyCap (task).cube.stop
    let opened := grouped directory home source (OpenSuffix.hostImage frame owned)
    let original := directoryCells directory rows rep home source opened counts
    ReportAllocation (task).before (task).after ((task).cube.cellWriter frame ctl axis) rep original (task).after.reportCursor := by
  have shapes := b.frozenReportAllocation_shape (size:=size) cube initial dir headerFactor profile ceiling outputs field dirs
    length chart history copyCount
  let teamNumbers := (finProdFinEquiv.trans (finCongr shapes.2)).toEmbedding
  let params := (ParseTable.numberedLabelEquiv (ParseTable.pairedNumbering (k+1)) k size).toEmbedding
  have hr : 1≤r := by rw [length]; exact stretch_one b.ρ (k+1)
  have stride : 3*(r*(k+1))^2+1 ≤ (task).cube.cellStride := by rw [length]; rfl
  exact W.localDirectory_allocation position origin code sites edges ports channels groups slot base bank
    task home teamNumbers params axis owned counts room place shapes.1 windows hr stride supplied

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalLocalReportPreparation
section
/-! # Entering the native report traversal on one original control return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM DiagonalTallyCellReports ReportDirectory DiagonalTallyAllocation
open Evaluator FiniteEvaluator Packing.BottomReports DiagonalResidueRAM TeamContraction TeamContraction.JointHeader
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Padding.Banks

variable (task : Layout) {w team frame offsets ctl live ports bundles b : ℕ}
    (home : Fin bundles → Fin task.cube.cells) (payload : Fin bundles → ReportBundle)
    (digits : ℕ → Fin task.p.report.gadgets → Fin task.p.report.countWidth → Bool)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {regs : Bank w} {mem : Memory w}

local notation3 (prettyPrint := false) "rep" => reportLayout task.before task.after frame ctl
  task.p.parameters task.p.siteWidth task.p.bodyCap task.cube.stop
local notation3 (prettyPrint := false) "file" => task.bundleLayout frame ctl bundles
local notation3 (prettyPrint := false) "rows" => task.controlRows team frame offsets ctl live ports
local notation3 (prettyPrint := false) "prog" => task.openInputs team frame offsets ctl live ports bundles b home
  (ReportBundle.header ∘ payload)
local notation3 (prettyPrint := false) "host" => OpenSuffix.hostImage frame (readings mem)
local notation3 (prettyPrint := false) "cs" => directoryCells file rows rep home payload (grouped file home payload host) digits

/-- The executable report's input follows from its original allocated directory,
the retained private literals and the returned host/group/control publication.
The verification of this state precedes every submitted sparse call. -/
theorem Layout.preparedOriginalReportOnReturn (axis : Fin (task.cube.n+1)) (description : ℕ)
    (r : Returns SignedPrep.controls pub mac regs mem)
    {profile : ℕ → ℕ} {supplied : Fin task.cube.cells → ℕ}
    (control : FrozenControlEntry task prog frame (pub 0).val ctl offsets w supplied profile (readings mem))
    (room : task.OpenRoom frame offsets ctl live ports bundles (2^b) w)
    {reserve axes symbols cap width raw : ℕ} {fields : PositiveFields reserve axes symbols cap task.cube.teams task.dim width}
    (header : HeaderSeed task fields pub raw team mem)
    (owner : Fin task.cube.header.d → ℕ) (demand : ℕ)
    (data : Data task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.K task.cube.s)
    (deck : CubePacket.WordPrepared (gadgetLookup task pub owner team demand data) task.id pub mem)
    (allocated : ReportAllocation task.before task.after (task.cube.cellWriter frame ctl axis) rep cs task.after.reportCursor)
    (literals : ∀ j,(∃ c∈cs,(home j).val=c.number) →
      (payload j).delivered rep description host ∧ (payload j).SiteRoom rep w description)
    (intervals : SiteIntervals cs description task.cube.cellStride)
    (privateFit : ∀ c∈cs,c.privateWires+c.supplied+c.tailWidth<2^w)
    (widthFit : task.p.siteWidth≤w) (sourceFit : task.p.siteWidth+task.p.bodyCap<2^w)
    {u v k : ℕ} (endFit : task.endAddress w u v k<2^w) :
    PreparedReportInput pub r.val.2.2 cs task.after.reportCursor description := by
  have returned := (OpenSuffix.control_return_facts prog control.ready r).2.2.2
  rw [control.frame] at returned
  have inputs := task.signedReportWords control.frame header deck rfl
  have apart := control.frameEnd
  obtain ⟨seed,settings⟩ := task.signedReportSeed home payload control.placement room control.controlWord inputs control.controls
  have ctrlTop := room.controlEnd.trans task.open_table_order.1
  have space : task.after.fresh<2^w ∧ task.dim<2^w := by
    unfold Layout.endAddress Layout.entry gateBase Layout.valuation Layout.tallyBits AfterTasks.localBase at endFit
    omega
  exact preparedInput_owned (description:=description) (pub:=pub) (m:=r.val.2.2) (l:=rep)
    (pre:=task.before) (post:=task.after) (banks:=task.cube.cellWriter frame ctl axis) (q:=task.after.reportCursor)
    file rows home payload host digits (task.signedReportBindings room) control.frame
    seed (room.controls_fit team) settings (by change ctl+28≤task.cube.cellBank; omega)
    (.inr (by change frame+96≤ctl; omega)) literals widthFit space.2 sourceFit space.1
    allocated intervals privateFit returned

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenReportPreparation
section
/-! # The submitted report and original allocation on a frozen control return -/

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

open FiniteEvaluator ReportDirectory
variable {frame ctl team offsets live nports bitWidth : ℕ}
local notation "w" => b.physical.word (k+1)
local notation "digits" => Nat.clog 2 (r*(2*k+1)+1)
local notation "axes" => Fintype.card (Epoch.Cube D)


open RoutingOutputs VPVNP.BurstRAM Evaluator TeamContraction TeamContraction.JointHeader
open BorderVNP.Cube.Physical BorderVNP.Cube.Padding.Banks

/-- The physical grouped directory has its own prepared scanner and allocation on
the controls return, before the later sparse emitter assigns global row numbers. -/
theorem JointSchedule.frozenOriginalReportBeforeDispatch
    (length : r=stretch b.ρ (k+1)) (chart : CoverScale.initialDepth (Epoch.Cube D) r (k+1)=depth+1)
    (history : leaves=(epochCopies S)^epochs sc.τ (k+1)) (copiesAt : copies=TeamScales.width (k+1) sc.α)
    (u : Fin (R+1)) (address frame nports bitWidth : ℕ) :
    let ar := task
    let wordLen := b.physical.word (k+1)
    let saved := source
    let tables := bases address ar.cube.cables ar.cube.cells J
    let ctrl := controlsBase address ar.cube.cables ar.cube.cells J nports
    let directory := ar.bundleLayout frame ctrl J
    let rows := ar.controlRows u.val frame tables.ends ctrl tables.livePairs nports
    let rep := reportLayout ar.before ar.after frame ctrl ar.p.parameters ar.p.siteWidth ar.p.bodyCap ar.cube.stop
    ∀ (cell : Fin J → Fin ar.cube.cells),
    let prog := ar.openInputs u.val frame tables.ends ctrl tables.livePairs nports J bitWidth cell (ReportBundle.header ∘ saved)
    ∀ (counts : ℕ → Fin ar.p.report.gadgets → Fin ar.p.report.countWidth → Bool) {pub : Arg → Word wordLen}
        {mac : TeamOpcode.Macros wordLen 8} {owned : Memory wordLen} {regs : Bank wordLen},
    let middle := grouped directory cell saved (OpenSuffix.hostImage frame (readings owned))
    let orig := directoryCells directory rows rep cell saved middle counts
    ∀ (coord : Fin (ar.cube.n+1)) (description : ℕ) (ret : Returns SignedPrep.controls pub mac regs owned)
        (written : ℕ → ℕ) (supplied : Fin ar.cube.cells → ℕ),
      FrozenControlEntry ar prog frame (pub 0).val ctrl tables.ends wordLen supplied written (readings owned) →
      ar.OpenRoom frame tables.ends ctrl tables.livePairs nports J (2^bitWidth) wordLen →
      (∀ c, supplied c ≤ TeamScales.width (k+1) (1/5)) →
      ∀ {wp wd X P L ticks : ℕ}, ar.FinishWindows r wordLen wp wd digits X P L ticks →
      ∀ {reserve nAxis syms cap sub raw : ℕ} {fields₀ : PositiveFields reserve nAxis syms cap ar.cube.teams ar.dim sub},
      HeaderSeed ar fields₀ pub raw u.val owned →
      ∀ (owner : Fin ar.cube.header.d → ℕ) (demand : ℕ)
        (data : Data ar.cube.n ar.cube.header.d ar.cube.header.blocks ar.cube.b ar.cube.h ar.cube.K ar.cube.s),
      CubePacket.WordPrepared (gadgetLookup ar pub owner u.val demand data) ar.id pub owned →
      (∀ j,(∃ c∈orig,(cell j).val=c.number) →
        (saved j).delivered rep description (OpenSuffix.hostImage frame (readings owned)) ∧ (saved j).SiteRoom rep wordLen description) →
      SiteIntervals orig description ar.cube.cellStride →
      (∀ c∈orig,c.privateWires+c.supplied+c.tailWidth<2^wordLen) →
      (ar.p.siteWidth≤wordLen ∧ ar.p.siteWidth+ar.p.bodyCap<2^wordLen) →
      ∀ {inputs guesses gates : ℕ}, ar.endAddress wordLen inputs guesses gates<2^wordLen →
      PreparedReportInput pub ret.val.2.2 orig ar.after.reportCursor description ∧
        ReportAllocation ar.before ar.after (ar.cube.cellWriter frame ctrl coord) rep orig ar.after.reportCursor := by
  intro ar wordLen saved tables ctrl directory rows rep cell prog counts pub mac owned regs middle orig coord description
    ret written supplied frames room sewn wp wd X P L ticks windows reserve nAxis syms cap sub
    raw fields₀ seed owner demand data deck literals intervals privateFit scanner inputs guesses gates endFit
  have bankRoom (c : Fin ar.cube.cells) : readings owned (tables.ends+2*ar.cube.cables+c.val) ≤ TeamScales.width (k+1) (1/5) :=
    (frames.receive c).le.trans (sewn c)
  have allocated := b.frozenReportDirectory_allocation cube W position origin code sites edges ports channels groups slot
    base bank initial dir headerFactor profile ceiling outputs field dirs length chart history copiesAt cell coord
    (readings owned) counts room frames.placement windows bankRoom
  have prepared := ar.preparedOriginalReportOnReturn cell saved counts coord description ret frames room seed owner demand
    data deck allocated literals intervals privateFit scanner.1 scanner.2 endFit
  exact ⟨prepared,allocated⟩

/-- Construct the two actual input facts for the sparse report clock on the
selected wired seed. The publication supplies the three original size columns,
and the returned team alone selects the owner order and the report bits. -/
theorem JointSchedule.frozenPreparedSourceCells
    (length : r=stretch b.ρ (k+1)) (chart : CoverScale.initialDepth (Epoch.Cube D) r (k+1)=depth+1)
    (history : leaves=(epochCopies S)^epochs sc.τ (k+1)) (copiesAt : copies=TeamScales.width (k+1) sc.α)
    (u : Fin (R+1)) (address frame nports bitWidth : ℕ) :
    let ar := task
    let wordLen := b.physical.word (k+1)
    let saved := source
    let tables := bases address ar.cube.cables ar.cube.cells J
    let ctrl := controlsBase address ar.cube.cables ar.cube.cells J nports
    let directory := ar.bundleLayout frame ctrl J
    let rows := ar.controlRows u.val frame tables.ends ctrl tables.livePairs nports
    let rep := reportLayout ar.before ar.after frame ctrl ar.p.parameters ar.p.siteWidth ar.p.bodyCap ar.cube.stop
    ∀ (cell : Fin J → Fin ar.cube.cells),
    let prog := ar.openInputs u.val frame tables.ends ctrl tables.livePairs nports J bitWidth cell (ReportBundle.header ∘ saved)
    ∀ (counts : ℕ → Fin ar.p.report.gadgets → Fin ar.p.report.countWidth → Bool) {pub : Arg → Word wordLen}
        {mac : TeamOpcode.Macros wordLen 8} {owned : Memory wordLen} {regs : Bank wordLen},
    let middle := grouped directory cell saved (OpenSuffix.hostImage frame (readings owned))
    let orig := directoryCells directory rows rep cell saved middle counts
    ∀ (coord : Fin (ar.cube.n+1)) (description : ℕ) (ret : Returns SignedPrep.controls pub mac regs owned)
        (prof initialMem written after : ℕ → ℕ) (supplied : Fin ar.cube.cells → ℕ),
      NativeEntry ar.cube frame ctrl coord R prof initialMem written →
      FrozenControlEntry ar prog frame (pub 0).val ctrl tables.ends wordLen supplied written (readings owned) →
      ar.OpenRoom frame tables.ends ctrl tables.livePairs nports J (2^bitWidth) wordLen →
      (∀ c : Fin ar.cube.cells,rows.owner after c.val=(ar.cube.receivingOwner frame coord R prof c.val).val) →
      (∀ c, supplied c ≤ TeamScales.width (k+1) (1/5)) →
      ∀ {wp wd X P L ticks : ℕ}, ar.FinishWindows r wordLen wp wd digits X P L ticks →
      ∀ {reserve nAxis syms cap sub raw : ℕ} {fields₀ : PositiveFields reserve nAxis syms cap ar.cube.teams ar.dim sub},
      HeaderSeed ar fields₀ pub raw u.val owned →
      ∀ (owner : Fin ar.cube.header.d → ℕ) (demand : ℕ)
        (data : Data ar.cube.n ar.cube.header.d ar.cube.header.blocks ar.cube.b ar.cube.h ar.cube.K ar.cube.s),
      CubePacket.WordPrepared (gadgetLookup ar pub owner u.val demand data) ar.id pub owned →
      (∀ j,(∃ c∈orig,(cell j).val=c.number) →
        (saved j).delivered rep description (OpenSuffix.hostImage frame (readings owned)) ∧ (saved j).SiteRoom rep wordLen description) →
      SiteIntervals orig description ar.cube.cellStride →
      (∀ c∈orig,c.privateWires+c.supplied+c.tailWidth<2^wordLen) →
      (ar.p.siteWidth≤wordLen ∧ ar.p.siteWidth+ar.p.bodyCap<2^wordLen) →
      ∀ {inputs guesses gates : ℕ}, ar.endAddress wordLen inputs guesses gates<2^wordLen →
      let selected := sourceCells rep cell saved u.val (rows.owner after) (fun c => ar.cube.cellBank+c*ar.cube.cellStride)
        (fun c => initialMem (tables.ends+2*ar.cube.cables+c)) (fun c => initialMem (tables.livePairs+2*nports+c)) counts
      PreparedReportInput pub ret.val.2.2 selected ar.after.reportCursor description ∧
        ReportAllocation ar.before ar.after (ar.cube.cellWriter frame ctrl coord) rep selected ar.after.reportCursor := by
  intro ar wordLen saved tables ctrl directory rows rep cell prog counts pub mac owned regs middle orig coord description
    ret prof initialMem written after supplied entry frames room who sewn wp wd X P L ticks windows reserve nAxis syms cap sub
    raw fields₀ seed owner demand data deck literals intervals privateFit scanner inputs guesses gates endFit selected
  obtain ⟨prepared,allocated⟩ := b.frozenOriginalReportBeforeDispatch cube W position origin code sites edges ports
    channels groups slot base bank initial dir headerFactor profile ceiling outputs field dirs length chart history copiesAt
    u address frame nports bitWidth cell counts coord description ret written supplied frames room sewn windows seed owner
    demand data deck literals intervals privateFit scanner endFit
  have kept : CubeAllocation.HostRetention ar.cube frame initialMem written (readings owned) :=
    ⟨frames.retained.primary,fun i hi lo₁ lo₂ => (frames.retained.lower i hi lo₁ lo₂).trans (entry.low i hi),
      frames.retained.tables⟩
  have spelled : orig=selected := ar.localDirectory_sourceCells u coord cell saved prof initialMem written
    (readings owned) entry kept frames.placement room after who counts
  exact spelled ▸ And.intro prepared allocated

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenIssuedReportReadback
section
/-! # The two actual source inputs of the issued sparse report data -/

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

open FiniteEvaluator ReportDirectory
variable {frame ctl team offsets live nports bitWidth : ℕ}
local notation "w" => b.physical.word (k+1)
local notation "digits" => Nat.clog 2 (r*(2*k+1)+1)
local notation "axes" => Fintype.card (Epoch.Cube D)


open RoutingOutputs VPVNP.BurstRAM Evaluator TeamContraction TeamContraction.JointHeader
open BorderVNP.Cube.Physical BorderVNP.Cube.Padding.Banks

open Evaluator.ScheduleClock

/-- Read the actual compact native report and the recovered source candidates on the same team. Both the packet issuer and the consuming argument clock receive their own prepared input, allocation and exact supplemental stream. -/
theorem JointSchedule.frozenIssuedReportReadback
    (length : r=stretch b.ρ (k+1)) (chart : CoverScale.initialDepth (Epoch.Cube D) r (k+1)=depth+1)
    (history : leaves=(epochCopies S)^epochs sc.τ (k+1)) (copiesAt : copies=TeamScales.width (k+1) sc.α)
    (u : Fin (R+1)) (address frame nports bitWidth : ℕ) :
    let ar := task
    let wordLen := b.physical.word (k+1)
    let saved := source
    let tables := bases address ar.cube.cables ar.cube.cells J
    let ctrl := controlsBase address ar.cube.cables ar.cube.cells J nports
    let directory := ar.bundleLayout frame ctrl J
    let rows := ar.controlRows u.val frame tables.ends ctrl tables.livePairs nports
    let rep := reportLayout ar.before ar.after frame ctrl ar.p.parameters ar.p.siteWidth ar.p.bodyCap ar.cube.stop
    ∀ (cell : Fin J → Fin ar.cube.cells),
    let prog := ar.openInputs u.val frame tables.ends ctrl tables.livePairs nports J bitWidth cell (ReportBundle.header ∘ saved)
    ∀ (counts : ℕ → Fin ar.p.report.gadgets → Fin ar.p.report.countWidth → Bool) {pub : Arg → Word wordLen}
        {mac : TeamOpcode.Macros wordLen 8} {owned : Memory wordLen} {regs : Bank wordLen},
    let middle := grouped directory cell saved (OpenSuffix.hostImage frame (readings owned))
    let orig := directoryCells directory rows rep cell saved middle counts
    ∀ (coord : Fin (ar.cube.n+1)) (description : ℕ) (ret : Returns SignedPrep.controls pub mac regs owned)
        (prof initialMem written after : ℕ → ℕ) (supplied : Fin ar.cube.cells → ℕ),
      NativeEntry ar.cube frame ctrl coord R prof initialMem written →
      FrozenControlEntry ar prog frame (pub 0).val ctrl tables.ends wordLen supplied written (readings owned) →
      ar.OpenRoom frame tables.ends ctrl tables.livePairs nports J (2^bitWidth) wordLen →
      (∀ c : Fin ar.cube.cells,rows.owner after c.val=(ar.cube.receivingOwner frame coord R prof c.val).val) →
      (∀ c, supplied c ≤ TeamScales.width (k+1) (1/5)) →
      ∀ {wp wd X P L ticks : ℕ}, ar.FinishWindows r wordLen wp wd digits X P L ticks →
      ∀ {reserve nAxis syms cap sub raw : ℕ} {fields₀ : PositiveFields reserve nAxis syms cap ar.cube.teams ar.dim sub},
      HeaderSeed ar fields₀ pub raw u.val owned →
      ∀ (owner : Fin ar.cube.header.d → ℕ) (demand : ℕ)
        (data : Data ar.cube.n ar.cube.header.d ar.cube.header.blocks ar.cube.b ar.cube.h ar.cube.K ar.cube.s),
      CubePacket.WordPrepared (gadgetLookup ar pub owner u.val demand data) ar.id pub owned →
      (∀ j,(∃ c∈orig,(cell j).val=c.number) →
        (saved j).delivered rep description (OpenSuffix.hostImage frame (readings owned)) ∧ (saved j).SiteRoom rep wordLen description) →
      SiteIntervals orig description ar.cube.cellStride →
      (∀ c∈orig,c.privateWires+c.supplied+c.tailWidth<2^wordLen) →
      (ar.p.siteWidth≤wordLen ∧ ar.p.siteWidth+ar.p.bodyCap<2^wordLen) →
      ∀ {inputs guesses gates : ℕ}, ar.endAddress wordLen inputs guesses gates<2^wordLen →
      let selected := sourceCells rep cell saved u.val (rows.owner after) (fun c => ar.cube.cellBank+c*ar.cube.cellStride)
        (fun c => initialMem (tables.ends+2*ar.cube.cables+c)) (fun c => initialMem (tables.livePairs+2*nports+c)) counts
      ∀ (canonical : List (ReportCell rep)), SignedPrep.SameReportCells orig canonical →
      let atCell := sourceCell rep cell saved (fun c => ar.cube.cellBank+c*ar.cube.cellStride)
        (fun c => initialMem (tables.ends+2*ar.cube.cables+c)) (fun c => initialMem (tables.livePairs+2*nports+c)) counts
      let submitted := visitedReportRows rows after atCell
      PreparedReportInput pub ret.val.2.2 selected ar.after.reportCursor description ∧
        ReportAllocation ar.before ar.after (ar.cube.cellWriter frame ctrl coord) rep selected ar.after.reportCursor ∧
        PreparedReportInput pub ret.val.2.2 canonical ar.after.reportCursor description ∧
        ReportAllocation ar.before ar.after (ar.cube.cellWriter frame ctrl coord) rep canonical ar.after.reportCursor ∧
        ar.before.tailWidths=rep.tailWidths ∧ seedExtras canonical ar.after.reportCursor=seedExtras submitted ar.after.reportCursor := by
  intro ar wordLen saved tables ctrl directory rows rep cell prog counts pub mac owned regs middle orig coord description
    ret prof initialMem written after supplied entry frames room who sewn wp wd X P L ticks windows reserve nAxis syms cap sub
    raw fields₀ seed owner demand data deck literals intervals privateFit scanner inputs guesses gates endFit selected
    canonical same atCell submitted
  have actual := b.frozenPreparedSourceCells cube W position origin code sites edges ports channels groups slot
    base bank initial dir headerFactor profile ceiling outputs field dirs length chart history copiesAt u address frame nports bitWidth
    cell counts coord description ret prof initialMem written after supplied entry frames room who sewn windows seed owner demand
    data deck literals intervals privateFit scanner endFit
  have kept : CubeAllocation.HostRetention ar.cube frame initialMem written (readings owned) :=
    ⟨frames.retained.primary,fun i hi lo₁ lo₂ => (frames.retained.lower i hi lo₁ lo₂).trans (entry.low i hi),
      frames.retained.tables⟩
  have spelling : orig=selected := ar.localDirectory_sourceCells u coord cell saved prof initialMem written
    (readings owned) entry kept frames.placement room after who counts
  have sourceSame : SignedPrep.SameReportCells selected canonical := spelling ▸ same
  have ordered : submitted=selected := visitedReportRows_scan rows after atCell
  exact ⟨actual.1,actual.2,sourceSame.source_seed actual.1,sourceSame.source_allocation actual.2,rfl,
    ordered.symm ▸ (sourceSame.seedExtras_eq actual.2).symm⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalDispatchReportReadback
section
/-! # The actual original and submitted rosters at one reached dispatch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM ScheduleClock SignedTaskArena DiagonalTallyAllocation DiagonalTallyCellReports
open DiagonalTallyCellReports.ReportDirectory FiniteEvaluator FragmentRows TeamContraction
open BorderVNP.Cube Packing.RoutingOutputs

variable {R bundles ports bits w : ℕ} (a : SignedTaskArena.Layout) (u : Fin (R+1)) (address : ℕ)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {regs : Bank w} {memory : Memory w}
    (V : SignedPrep.Visits a.id pub mac regs memory)
    (host : Fin bundles → Fin a.cube.cells) (payload : Fin bundles → ReportBundle)
    (digits : ℕ → Fin a.p.report.gadgets → Fin a.p.report.countWidth → Bool)
    (coord : Fin (a.cube.n+1)) (description : ℕ)

set_option quotPrecheck false
local notation "frame" => (pub 0).val
local notation "tbl" => bases address a.cube.cables a.cube.cells bundles
local notation "ctl" => controlsBase address a.cube.cables a.cube.cells bundles ports
local notation "directory" => a.bundleLayout frame ctl bundles
local notation "rows" => a.controlRows u.val frame (tbl).ends ctl (tbl).livePairs ports
local notation "layout₀" => reportLayout a.before a.after frame ctl a.p.parameters a.p.siteWidth a.p.bodyCap a.cube.stop
local notation "prog" => a.openInputs u.val frame (tbl).ends ctl (tbl).livePairs ports bundles bits host (ReportBundle.header ∘ payload)
local notation "owned" => readings V.owned.val.2.2
local notation "control" => V.controls.val.2.2
local notation "middle" => grouped directory host payload (OpenSuffix.hostImage frame owned)
local notation "original" => directoryCells directory rows layout₀ host payload middle digits
local notation "f" => FragmentRows.Layout.fromFrame frame (readings V.reports.val.2.2)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 6000 in
/-- An independently prepared original directory fixes the actual emitted owners.
Reading the chronological submitted rows at that emitter gives the exact
prepared inputs, allocations and supplemental streams needed by both the
native packet constructor and the prefix clock. -/
theorem Visits.reportsAtDispatch {prof initial written : ℕ → ℕ} {supplied : Fin a.cube.cells → ℕ}
    (entry : NativeEntry a.cube frame ctl coord R prof initial written)
    (frames : FrozenControlEntry a prog frame frame ctl (tbl).ends w supplied written owned)
    (room : a.OpenRoom frame (tbl).ends ctl (tbl).livePairs ports bundles (2^bits) w)
    (seed : PreparedReportInput pub control original a.after.reportCursor description)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter frame ctl coord) layout₀ original a.after.reportCursor)
    (canonical : List (ReportCell layout₀)) (same : SameReportCells original canonical)
    {fit : (f).Fits w (readings V.reports.val.2.2)} {cells : a.fragments.cells=(f).cells}
    (emitted : SparseEmission a f V.reports.val.2.2 fit cells) (ptr : readings V.reports.val.2.2 (frame+92)=ctl) :
    let after := readings emitted.output
    let base := fun c => a.cube.cellBank+c*a.cube.cellStride
    let sup := fun c => initial ((tbl).ends+2*a.cube.cables+c)
    let size := fun c => initial ((tbl).livePairs+2*ports+c)
    let selected := sourceCells layout₀ host payload u.val ((rows).owner after) base sup size digits
    let byCell := sourceCell layout₀ host payload base sup size digits
    let submitted := visitedReportRows rows after byCell
    PreparedReportInput pub control selected a.after.reportCursor description ∧
      ReportAllocation a.before a.after (a.cube.cellWriter frame ctl coord) layout₀ selected a.after.reportCursor ∧
      PreparedReportInput pub control canonical a.after.reportCursor description ∧
      ReportAllocation a.before a.after (a.cube.cellWriter frame ctl coord) layout₀ canonical a.after.reportCursor ∧
      a.before.tailWidths=(layout₀).tailWidths ∧
      seedExtras canonical a.after.reportCursor=seedExtras submitted a.after.reportCursor := by
  intro after base sup size selected byCell submitted
  have keep : CubeAllocation.HostRetention a.cube frame initial written owned :=
    ⟨frames.retained.primary,fun i hi lo₁ lo₂ => (frames.retained.lower i hi lo₁ lo₂).trans (entry.low i hi),
      frames.retained.tables⟩
  have who := V.receivingOwners_at_native_emission a host (ReportBundle.header ∘ payload) coord room frames.placement
    frames.ready seed alloc emitted ptr entry keep
  have spell : original=selected := a.localDirectory_sourceCells u coord host payload prof initial written owned entry
    keep frames.placement room after who digits
  have chosenSeed : PreparedReportInput pub control selected a.after.reportCursor description := spell ▸ seed
  have chosenAlloc : ReportAllocation a.before a.after (a.cube.cellWriter frame ctl coord) layout₀ selected a.after.reportCursor :=
    spell ▸ alloc
  have sourceSame : SameReportCells selected canonical := spell ▸ same
  have chrono : submitted=selected := visitedReportRows_scan rows after byCell
  exact ⟨chosenSeed,chosenAlloc,same.source_seed seed,same.source_allocation alloc,rfl,
    chrono.symm ▸ (sourceSame.seedExtras_eq chosenAlloc).symm⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedBankDispatch
section
/-! # The visited native report rows before and after the actual bank assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM ScheduleClock SignedTaskArena DiagonalTallyAllocation DiagonalTallyCellReports
open DiagonalTallyCellReports.ReportDirectory FiniteEvaluator FragmentRows TeamContraction
open BorderVNP.Cube Packing.RoutingOutputs Packing.BottomReports

variable {R bundles ports bits w : ℕ} (a : SignedTaskArena.Layout) (u : Fin (R+1)) (address : ℕ)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {regs : Bank w} {memory : Memory w}
    (V : SignedPrep.Visits a.id pub mac regs memory)
    (host : Fin bundles → Fin a.cube.cells) (hdr : Fin bundles → BundleHeader)
    (body originalBody : Fin bundles → List CellSparse.Factor) (bank : Fin bundles → ℕ → Bool)
    (digits : ℕ → Fin a.p.report.gadgets → Fin a.p.report.countWidth → Bool)
    (coord : Fin (a.cube.n+1)) (description : ℕ)

set_option quotPrecheck false
local notation "payload" => fun j => physicalBundle (hdr j) (body j) (originalBody j) (bank j)
local notation "unfilled" => fun j => physicalBundle (hdr j) (body j) (originalBody j) (fun _ => false)
local notation "frame" => (pub 0).val
local notation "tbl" => bases address a.cube.cables a.cube.cells bundles
local notation "ctl" => controlsBase address a.cube.cables a.cube.cells bundles ports
local notation "directory" => a.bundleLayout frame ctl bundles
local notation "rows" => a.controlRows u.val frame (tbl).ends ctl (tbl).livePairs ports
local notation "layout₀" => reportLayout a.before a.after frame ctl a.p.parameters a.p.siteWidth a.p.bodyCap a.cube.stop
local notation "prog" => a.openInputs u.val frame (tbl).ends ctl (tbl).livePairs ports bundles bits host (ReportBundle.header ∘ payload)
local notation "owned" => readings V.owned.val.2.2
local notation "control" => V.controls.val.2.2
local notation "middle" => grouped directory host payload (OpenSuffix.hostImage frame owned)
local notation "restored" => directoryCells directory rows layout₀ host payload middle digits
local notation "unfilledRows" => directoryCells directory rows layout₀ host unfilled
  (grouped directory host unfilled (OpenSuffix.hostImage frame owned)) (fun _ _ _ => false)
local notation "f" => FragmentRows.Layout.fromFrame frame (readings V.reports.val.2.2)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
/-- On the original control-return memory, the independently prepared
unfilled directory supplies both seeds and both allocations for the returned
bank. The actual emitter and chronological submitted rows stay fixed. -/
theorem Visits.reportsAtReturnedBank {prof initial written : ℕ → ℕ} {supplied : Fin a.cube.cells → ℕ}
    (entry : NativeEntry a.cube frame ctl coord R prof initial written)
    (frames : FrozenControlEntry a prog frame frame ctl (tbl).ends w supplied written owned)
    (room : a.OpenRoom frame (tbl).ends ctl (tbl).livePairs ports bundles (2^bits) w)
    (prepared : PreparedReportInput pub control unfilledRows a.after.reportCursor description ∧
      ReportAllocation a.before a.after (a.cube.cellWriter frame ctl coord) layout₀ unfilledRows a.after.reportCursor)
    (canonical : List (ReportCell layout₀)) (same : SameReportCells unfilledRows canonical)
    {fit : (f).Fits w (readings V.reports.val.2.2)} {cells : a.fragments.cells=(f).cells}
    (emitted : SparseEmission a f V.reports.val.2.2 fit cells) (ptr : readings V.reports.val.2.2 (frame+92)=ctl) :
    let after := readings emitted.output
    let base := fun c => a.cube.cellBank+c*a.cube.cellStride
    let sup := fun c => initial ((tbl).ends+2*a.cube.cables+c)
    let size := fun c => initial ((tbl).livePairs+2*ports+c)
    let selected := sourceCells layout₀ host payload u.val ((rows).owner after) base sup size digits
    let byCell := sourceCell layout₀ host payload base sup size digits
    let submitted := visitedReportRows rows after byCell
    PreparedReportInput pub control selected a.after.reportCursor description ∧
      ReportAllocation a.before a.after (a.cube.cellWriter frame ctl coord) layout₀ selected a.after.reportCursor ∧
      PreparedReportInput pub control canonical a.after.reportCursor description ∧
      ReportAllocation a.before a.after (a.cube.cellWriter frame ctl coord) layout₀ canonical a.after.reportCursor ∧
      a.before.tailWidths=(layout₀).tailWidths ∧
      seedExtras canonical a.after.reportCursor=seedExtras submitted a.after.reportCursor := by
  have saved (j : Fin bundles) : SameBundleSource (unfilled j) (payload j) :=
    physicalBundle_same_source (hdr j) (body j) (originalBody j) _ _
  have actual := returnedBank_same_reports directory rows layout₀ host (OpenSuffix.hostImage frame owned)
    unfilled payload (fun _ _ _ => false) digits saved
  have canonicalRows : SameReportCells restored canonical := by
    refine ⟨rfl,?_⟩
    exact (show eraseReportBits unfilledRows=eraseReportBits restored from actual.rows).symm.trans same.rows
  exact V.reportsAtDispatch a u address host payload digits coord description entry frames room
    (actual.source_seed prepared.1) (actual.source_allocation prepared.2) canonical canonicalRows emitted ptr

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end
