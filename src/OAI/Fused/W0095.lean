-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0076
import OAI.Fused.W0054
import OAI.Fused.W0035
import OAI.Fused.W0012
import OAI.Fused.W0053
import OAI.Fused.W0082
import OAI.Fused.W0090
import OAI.Fused.W0062
import OAI.Fused.W0030
import OAI.Fused.W0056

-- SOURCE OAI.Computability.BorderVNP.DiagonalSameReportVisits
section
/-! # Actual signed report visits on the source's immutable directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalResidueRAM DiagonalTallyAllocation DiagonalTallyCellReports
open private redecode from OAI.Fused.B0374x0
open private from_cells tape_Received from OAI.Fused.B0374x0

variable {l k : ReportLayout} {cs : List (ReportCell l)} {ds : List (ReportCell k)}
    (same : SameReportCells cs ds) {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {q : ReportCursor} {w description : ℕ} {pub : Arg → Word w} {m : Memory w}

include same

/-- Resetting or guessing different counts and uses on an otherwise
identical directory leaves the genuine allocation valid. -/
theorem SameReportCells.source_allocation (alloc : ReportAllocation pre post banks l cs q) :
    ReportAllocation pre post banks k ds q := by
  obtain ⟨layout,clear⟩ := same
  subst k
  change eraseReportBits cs=eraseReportBits ds at clear
  let z : ReportAssignments cs := ⟨ds,clear.symm⟩
  let tape := (reportAssignmentEquiv cs).symm z
  have equal : cellsOfTape cs tape=ds := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply z)
  rw [←equal]
  exact alloc.tape _ _

/-- Every tape maps to identical chronological scanner inputs on the same
physical control RAM. The prepared source is valid before a report is chosen. -/
theorem SameReportCells.source_seed (seed : PreparedReportInput pub m cs q description) :
    PreparedReportInput pub m ds q description := by
  obtain ⟨layout,clear⟩ := same
  subst k
  change eraseReportBits cs=eraseReportBits ds at clear
  let z : ReportAssignments cs := ⟨ds,clear.symm⟩
  have length : ds.length=cs.length := z.length
  refine ⟨seed.framePointer,seed.first,by simpa only [length] using seed.seeded,seed.frameRoom,seed.controlRoom,
    by simpa only [length] using seed.headerRoom,seed.rawRoom,?_⟩
  intro a
  have equal : tapeCells a 0 cs=tapeCells a 0 ds :=
    (redecode a (fun _ => false) cs 0 0).symm.trans
      ((congrArg (tapeCells a 0) clear).trans (redecode a (fun _ => false) ds 0 0))
  exact equal ▸ seed.inputs a

/-- The sampled tail changes neither the immutable headers nor the occupied
site's delivered operand words and bounds. This also holds on failed proposals. -/
theorem SameReportCells.source_received (m₀ : ℕ → ℕ)
    (held : ∀ c∈cs, c.Received w description m₀) (source : ReportAssignments ds) :
    ∀ c∈source.val, c.Received w description m₀ := by
  obtain ⟨layout,clear⟩ := same
  subst k
  change eraseReportBits cs=eraseReportBits ds at clear
  let z : ReportAssignments cs := ⟨source.val,source.property.trans clear.symm⟩
  let tape := (reportAssignmentEquiv cs).symm z
  have eqn : cellsOfTape cs tape=source.val := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply z)
  intro c h
  rw [←eqn] at h
  obtain ⟨d,hd,offset,rfl⟩ := from_cells _ cs 0 h
  exact tape_Received (held d hd) _ offset

variable (seed : PreparedReportInput pub m cs q description) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (src : ReportAssignments ds)

/-- The inverse report assignment on the physical rows returns exactly the
same trace and memory as running the source row assignment on that control
state. The bit equality is obtained from the program's choice stream. -/
theorem SameReportCells.source_return :
    assignedReportReturnEquiv seed mac s (same.equiv.symm src) =
      assignedReportReturnEquiv (same.source_seed seed) mac s src := by
  apply (reportReturnEquiv (same.source_seed seed) mac s).symm.injective
  apply List.ofFn_injective
  rw [←reportReturnEquiv_recover,←reportReturnEquiv_recover]
  have bits := same.equiv_bits (same.equiv.symm src)
  rw [Equiv.apply_symm_apply] at bits
  exact ((assignedReportReturnEquiv_spec seed mac s (same.equiv.symm src)).1.2.1.trans bits.symm).trans
    (assignedReportReturnEquiv_spec (same.source_seed seed) mac s src).1.2.1.symm

/-- On this actual report return the ledger's source tape is the exact
private report tape read by the machine, including unused or false bits. -/
theorem SameReportCells.returned_source_tape {z : Returns prepareCellReports pub mac s m}
    (ret : z=assignedReportReturnEquiv seed mac s (same.equiv.symm src)) :
    (reportReturnEquiv (same.source_seed seed) mac s).symm z=(reportAssignmentEquiv ds).symm src := by
  rw [ret,same.source_return seed mac s src]
  exact Equiv.symm_apply_apply _ _

/-- The ledger's cell list on that real native visit is exactly the source
proposal. This identifies the addresses, count bits, selections and order
together. -/
theorem SameReportCells.returned_source_rows {z : Returns prepareCellReports pub mac s m}
    (ret : z=assignedReportReturnEquiv seed mac s (same.equiv.symm src)) :
    cellsOfTape ds ((reportReturnEquiv (same.source_seed seed) mac s).symm z)=src.val := by
  rw [same.returned_source_tape seed mac s src ret]
  exact congrArg Subtype.val ((reportAssignmentEquiv ds).apply_symm_apply src)

/-- The binding records, supplemental counters and physical tail bits read
from the report output have the source candidate's exact contents. -/
theorem SameReportCells.returned_source_bindings (alloc : ReportAllocation pre post banks l cs q)
    {z : Returns prepareCellReports pub mac s m} (ret : z=assignedReportReturnEquiv seed mac s (same.equiv.symm src))
    (i : Fin src.val.length) :
    let previous := (src.val.take i.val).foldl (fun a c => c.after a) q
    src.val[i.val].BindingReadback previous (readings z.val.2.2) := by
  rw [ret,same.source_return seed mac s src]
  exact assignedReportReturn_bindingReadback (same.source_allocation alloc) (same.source_seed seed) mac s src i

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSameReportIntervals
section
/-! # Reindex the physical descriptor, bank and word bounds at the report installer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open DiagonalTallyCellReports
open private from_cells from_bundles from OAI.Fused.B0374x0

/-- Transfer the actual source's slot intervals and private-word bound to the
builder's inputs, even if a different tape is installed on its proposed rows. -/
theorem SameReportCells.physicalRoom {l k : ReportLayout} {cs : List (ReportCell l)} {ds : List (ReportCell k)}
    (same : SameReportCells cs ds) {description stride w : ℕ} (intervals : SiteIntervals ds description stride)
    (words : ∀ c∈ds, c.privateWires+c.supplied+c.tailWidth<2^w) :
    SiteIntervals cs description stride ∧ ∀ c∈cs,c.privateWires+c.supplied+c.tailWidth<2^w := by
  obtain ⟨layout,clear⟩ := same
  subst k
  change eraseReportBits cs=eraseReportBits ds at clear
  let rows : ReportAssignments ds := ⟨cs,clear⟩
  let tape := (reportAssignmentEquiv ds).symm rows
  have eq : cellsOfTape ds tape=cs := congrArg Subtype.val ((reportAssignmentEquiv ds).apply_symm_apply rows)
  rw [←eq]
  constructor
  · intro c hc b hb
    obtain ⟨row,hr,i,rfl⟩ := from_cells _ ds 0 hc
    obtain ⟨original,hm,j,rfl⟩ := from_bundles _ row.bundles _ hb
    have seen := intervals row hr original hm
    rw [ReportCell.withTape_tailWidth]
    exact seen
  · intro c hc
    obtain ⟨row,hr,i,rfl⟩ := from_cells _ ds 0 hc
    rw [ReportCell.withTape_tailWidth]
    exact words row hr

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSourceReturnedInputs
section
/-! # Fitted inputs on the observed control and report returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyCellReports ScheduleClock

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s t : Bank w} {m v : Memory w} {l : ReportLayout} {ds : List (ReportCell l)}

/-- The fitted report scanner and argument writer on the same reached states,
together with the actual values of all the report choices. -/
structure ReportArgumentCut (actual : Returns prepareCellReports pub mac t v)
    (src : ReportAssignments ds) (q : ReportCursor) (description : ℕ) where
  /-- The scanner starts at the actual control memory. -/
  seed : PreparedReportInput pub v ds q description
  /-- Its chronological private tape agrees with the original assignment. -/
  chosen : (reportAssignmentEquiv ds).symm src = (reportReturnEquiv seed mac t).symm actual
  /-- The sparse argument program reads the observed report bank and memory. -/
  argument : ArgumentInput pub mac actual.val.2.1 actual.val.2.2

/-- Use equality of the native return values to put both fitted programs
on the observed execution. The source and physical report directories
may differ in all their sampled fields. -/
noncomputable def LocalReportData.observedCut (data : LocalReportData pub mac s m)
    (ctl : Returns controls pub mac s m) (same : SameReportCells data.cells ds)
    (src : ReportAssignments ds) (actual : Returns prepareCellReports pub mac t v)
    (start : (t,v)=ctl.val.2)
    (returned : actual.val=(assignedReportReturnEquiv (data.seed ctl) mac ctl.val.2.1 (same.equiv.symm src)).val) :
    ReportArgumentCut actual src data.cursor data.description := by
  have eqReg : t=ctl.val.2.1 := congrArg Prod.fst start
  have eqMem : v=ctl.val.2.2 := congrArg Prod.snd start
  subst t v
  have run := Subtype.ext returned
  let fit := data.argumentsFit ctl (same.equiv.symm src)
  exact ⟨same.source_seed (data.seed ctl), (same.returned_source_tape (data.seed ctl) mac ctl.val.2.1 src run).symm,
    (congrArg (fun z => ArgumentInput pub mac z.2.1 z.2.2) returned).mpr fit⟩

/-- The typed-task memory seen on the true sparse suffix is the builder's
published image. In particular the writer's fitted sparse source can be
evaluated on this very memory. -/
theorem ArgumentInput.visited_publication (fit : ArgumentInput pub mac s m) (args : Returns arguments pub mac s m) :
    let parts := (argumentVisitsEquiv pub mac s m).symm args
    readings parts.2.1.val.2.2=fit.tasks.published (readings parts.1.val.2.2) := by
  intro parts
  obtain ⟨_,_,_,run,_,image⟩ := TypedTaskBuilder.program_run pub mac parts.1.val.2.1 parts.1.val.2.2
    fit.tasks fit.frame (fit.fields parts.1) (fit.room parts.1)
  exact (congrArg readings (parts.2.1.property.unique_of_deterministic (by decide) run).2.2).trans image

/-- The sparse launcher selected by the checked local builder on the
attained argument history. -/
noncomputable def ArgumentInput.visitedSource (fit : ArgumentInput pub mac s m) (args : Returns arguments pub mac s m) :
    let parts := (argumentVisitsEquiv pub mac s m).symm args
    SparseCallInput pub parts.2.1.val.2.2 :=
  fit.sparse _ _ (fit.visited_publication args)

/-- The fragment emitter's fitted layout is exactly the one loaded from
the observed post-report memory. -/
theorem ReportArgumentCut.fragment_fit {actual : Returns prepareCellReports pub mac t v} {src : ReportAssignments ds}
    {q : ReportCursor} {description : ℕ} (cut : ReportArgumentCut actual src q description) :
    (FragmentRows.Layout.fromFrame (pub 0).val (readings actual.val.2.2)).Fits w (readings actual.val.2.2) :=
  cut.argument.fragments.loaded ▸ cut.argument.fragments.fit

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalLocalTapeDirectory
section
/-! # The native private tape in a single returned directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open RoutingISA TypedTaskBuilder
open private tapeCells_get from OAI.Fused.W0076

variable (dir : Packing.BundleDirectory.Layout) (rows : CellControlRows.Layout) (l : ReportLayout)
    (host : Fin dir.bundles → Fin dir.cells) (sources : Fin dir.bundles → ReportBundle)
    (loaded : ℕ → ℕ) (digits : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)

local notation3 (prettyPrint := false) "cs" => directoryCells dir rows l host sources loaded digits

/-- Position of this global cell in the team's chronological choice tape. -/
noncomputable def localTapePosition (first c : ℕ) : ℕ :=
  first+(((cs).take (rows.before loaded c)).map ReportCell.tailWidth).sum

/-- The local scanner's actual grouped cell with its private selected bits. -/
noncomputable def localTapedCell (tape : ℕ → Bool) (first c : ℕ) : ReportCell l :=
  (directoryCell dir rows l host sources loaded digits c).withTape tape
    (localTapePosition dir rows l host sources loaded digits first c)

/-- The private row at the returned global ordinal uses exactly the bits
following all preceding local rows. No other team's ownership enters. -/
theorem localTapedCell_at (tape : ℕ → Bool) (first : ℕ) (i : Fin (rows.before loaded rows.cells)) :
    localTapedCell dir rows l host sources loaded digits tape first (globalCell rows.toLayout loaded i.val) =
      (tapeCells tape first cs)[i.val]'(by simpa only [tapeCells_length,directoryCells,List.length_ofFn] using i.isLt) := by
  let j : Fin (cs).length := ⟨i.val,by simpa only [directoryCells,List.length_ofFn] using i.isLt⟩
  have which := (global_spec rows.toLayout loaded i.isLt).2.2
  change rows.before loaded (globalCell rows.toLayout loaded i.val)=i.val at which
  rw [localTapedCell,localTapePosition,which,tapeCells_get tape first cs j]
  simp only [directoryCells,List.getElem_ofFn,j]

end DiagonalTallyCellReports.ReportDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkPublicCap
section
/-! # Word room from the public descriptors and separately charged private work -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Epoch Epoch.Round Cover CellAddresses
open private localRecords_mono from OAI.Fused.B0242
open scoped Classical

variable {D : ℕ} {P I : Type} [Fintype P] [Fintype I] {bits : P → ℕ} {K : Type*} {lev : ℕ}
variable (p : PlacedPack D P bits K I lev) (program : Site.Programs p.pack.layout)

/-- The programmed site's numeric extent is bounded using only its public
descriptor prior, its separately charged expanded work, and the physical
incident words. The opaque body syntax is not used in this estimate. -/
theorem size_lt_of_bankWithin {B w : ℕ} (cap : RecordsWithin p program.bankFields true B)
    (word : 2*B < 2^w) (v : p.pack.layout.Site) : (program v).program.size < 2^w := by
  let data := program.bankFields
  let one := localRecords p.pack.layout true data.prior data.payload (fun u => u=v)
  have hw : (program v).program.work ≤ one := by
    apply (Nat.le_add_right _ _ : (program v).program.work ≤ (program v).program.expandedLoad).trans
    change data.payload v ≤ one
    simp [one,localRecords,testedWidth,boxCost,recordCost]
    omega
  have hi : (program v).program.incoming ≤ one := (program v).size.le.trans
    (wireCapacity_le p.pack.layout id v data.prior data.payload)
  have hb : one ≤ B := (localRecords_mono p.pack.layout true data.prior data.payload
    (fun u hu => congrArg (fun z => productAddress lev (p.site z)) (show u=v from hu))).trans
    ((Nat.le_add_left _ 1).trans (cap _))
  exact (Nat.add_le_add (hw.trans hb) (hi.trans hb)).trans_lt ((two_mul B).symm.trans_lt word)

end Packing.Inherited.WorkWords

namespace PackedHistoryCircuit.Normalized.Stage

open Crossing Cover Epoch Epoch.Round Shortening Packing Packing.Inherited InheritedBank
open scoped Classical

variable {D m k d lev : ℕ} [NeZero D] {K P I Bin : Type} [Field K] [Fintype P] [Fintype I] [Fintype Bin]
variable {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d} (s : Stage m Bin lev child)
variable (e : PaidIdentity K D m) (q : s.Index e) (old : ∀ i, Site.Programs (child i).pack.layout)
variable {V E np : ℕ} (site : (s.result e q).pack.layout.Site ↪ Fin V) (edge : (s.result e q).pack.layout.Edge ↪ Fin E)
variable (port : Fin k × P ↪ Fin np) (seeds : ((I → Deck (lev+1)) × Bin) → ℕ) (position : e.Entry → ℕ)
variable (data : ∀ i, RecordData (child i).pack.layout)

/-- The true installed lineage at the selected output obeys its bank field
budget in both modes, before the destination's dense cable reindexing. -/
theorem privatePrograms_bankWithin {C T : ℕ} (cert : s.RecordFactor e C) (ex : Bool) (hT : 0<T)
    (cap : ∀ i, RecordsWithin (child i) (data i) ex T)
    (charge : ∀ i v, (old i v).program.publicNodes ≤ (data i).prior v ∧ (old i v).program.expandedLoad ≤ (data i).payload v) :
    RecordsWithin (s.result e q) (s.privatePrograms e q old site edge port seeds position).bankFields ex
      (loadMultiplier e*C*k*T) := by
  intro t
  have bounded := s.bankRecordData_within e q data cert ex T hT cap t
  have small := bankRecords_le (s.result e q).pack.layout (s.privatePrograms e q old site edge port seeds position)
    (s.bankRecordData e q data) ex (fun v =>
      ⟨s.privatePrograms_public_le e q old data site edge port seeds position (fun i u => (charge i u).1) v,
       s.privatePrograms_expanded_le e q old data site edge port seeds position (fun i u => (charge i u).2) v⟩)
    (fun v => productAddress lev ((s.result e q).site v) = t)
  exact (Nat.add_le_add_left small 1).trans bounded

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSourceReportInputs
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # The fitted source tape and sparse inputs on a decoded preparation -/

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    (S : SourceReports ar owners) (F : PreparationFrame G L ar decl header pin pub mac reg mem)
    (B : F.Builders fixed id owners)

set_option maxHeartbeats 170000
set_option maxRecDepth 6500

/-- At the inverse of the actual source equivalence the scanner on the
source rows chooses exactly the supplied tape. The fitted argument launcher
starts at this same native report return. -/
theorem PreparationFrame.sourceEquiv_report_cut (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared ar owners decl // S.pins v.val}) (reports : S.actual q.val.val) (u : Fin (R+1)) :
    let full := (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩
    let raw := declaredWords ar owners decl q.val
    let a : Matching ar owners decl raw.val := ⟨q.val.val,q.val.property,rfl⟩
    let checked : Subtype (B raw).pins := ⟨a,(agree.pins raw a).mpr q.property⟩
    let data := (B raw).localRows checked u
    let v := (visitsEquiv id (pub full.1 u) (mac full.1 u) (reg full.1 u) (mem full.1 u)).symm (full.2 u)
    Nonempty (ReportArgumentCut v.reports (reports u) data.cursor data.description) := by
  intro full raw a checked data v
  let ctl := (((B raw).paths a).returns.mpr checked.property).some u
  have h := F.sourceEquiv_report_visits fixed S B agree q reports u
  exact ⟨data.observedCut ctl (agree.cells raw checked u) (reports u) v.reports
    (congrArg (fun z => z.1.2) h) (congrArg (fun z => z.2.1) h)⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRoutedReportCutBroadcast
section
/-! # The observed report tape after restoring the physical broadcast -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge) (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (S : SourceReports ar owners)
    (L : RawBroadcast ar → WireLayout (R+1) r link) (fixed : Block (R+1)) (header : RawBroadcast ar → List Bool)
    (pin : Fin d → Bool)

variable (pub : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → Arg → Word w)
    (mac : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → Bank w) (mem : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → Memory w)

/-- The report scanner and argument launcher of one specified joint return.
All native registers and RAM addresses are obtained by splitting that return. -/
def broadcastReportCutAt (u : Fin (R+1)) {l : ReportLayout} {cells : List (ReportCell l)}
    (rows : ReportAssignments cells) (cursor : ReportCursor) (description : ℕ)
    (full : Σ c : RawBroadcast ar, BroadcastPreparations ar id L header pub mac reg mem c) : Prop :=
  let v := (visitsEquiv id (pub full.1 full.2.1 u) (mac full.1 full.2.1 u) (reg full.1 full.2.1 u)
    (mem full.1 full.2.1 u)).symm (full.2.2 u)
  Nonempty (ReportArgumentCut v.reports rows cursor description)

variable (allowed : RawBroadcast ar → Prop)
    (checked : ∀ c : RawBroadcast ar, BroadcastPreparations ar id L header pub mac reg mem c → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners,
      allowed (routeBroadcast ar owners q).val)
    (frames : ∀ c : CheckedBroadcast ar, allowed c.val → PreparationFrame G (L c.val) ar (decodedBroadcast ar c.val)
      (header c.val) pin (pub c.val) (mac c.val) (reg c.val) (mem c.val))
    (builders : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).Builders fixed id owners)
    (source : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).SourceAgreement fixed S (builders c a))

local notation3 (prettyPrint := false) "joint" => allBroadcastPreparedEquiv G ar owners id S L fixed header pin
  pub mac reg mem allowed checked honest frames builders source


local notation3 (prettyPrint := false) "broadcast(" x ")" => routeBroadcast ar owners (Subtype.val x)

set_option maxHeartbeats 350000
set_option maxRecDepth 7500

/-- Decoding the full broadcast preserves the chronological report return.
The sparse launcher on its output and the chosen source tape are fitted to
that same preparation memory. -/
theorem allBroadcastPreparedEquiv_reportCut
    (q : {v : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners // S.pins v}) (reports : S.actual q.val)
    (u : Fin (R+1)) :
    let c := routeBroadcast ar owners q.val
    let raw := declaredWords ar owners (decodedBroadcast ar c.val) ⟨q.val,(decoded_routeBroadcast ar owners q.val).symm⟩
    let B := builders c (honest q.val) raw
    let a : Matching ar owners (decodedBroadcast ar c.val) raw.val := ⟨q.val,(decoded_routeBroadcast ar owners q.val).symm,rfl⟩
    let checkedRows : Subtype B.pins := ⟨a,((source c (honest q.val)).pins raw a).mpr q.property⟩
    let data := B.localRows checkedRows u
    broadcastReportCutAt ar id L header pub mac reg mem u (reports u) data.cursor data.description
      ((joint).symm ⟨q,reports⟩) := by
  intro c raw B a checkedRows data
  let observed := broadcastReportCutAt ar id L header pub mac reg mem u (reports u) data.cursor data.description
  change observed ((joint).symm ⟨q,reports⟩)
  apply (congrArg observed (allBroadcastPreparedEquiv_restored G ar owners id S L fixed header pin pub mac reg mem
    allowed checked honest frames builders source q reports)).mpr
  have sourceCut := PreparationFrame.sourceEquiv_report_cut (G:=G) (L:=L (broadcast(q)).val) (ar:=ar) (decl:=decodedBroadcast ar (broadcast(q)).val)
    (header:=header (broadcast(q)).val) (pin:=pin) (pub:=pub (broadcast(q)).val) (mac:=mac (broadcast(q)).val) (reg:=reg (broadcast(q)).val) (mem:=mem (broadcast(q)).val)
    (id:=id) (owners:=owners) fixed S (frames (broadcast(q)) (honest q.val)) (builders (broadcast(q)) (honest q.val)) (source (broadcast(q)) (honest q.val))
    ⟨⟨q.val,(decoded_routeBroadcast ar owners q.val).symm⟩,q.property⟩ reports u
  dsimp only at sourceCut
  dsimp only [observed,broadcastReportCutAt]
  dsimp only [data,checkedRows,a,B,raw,c] at sourceCut ⊢
  exact sourceCut

/-- Both the initial cursor and the source-description width can be retained
with the fitted inputs when the control frame will subsequently supply their
physical addresses. -/
theorem allBroadcastPreparedEquiv_exists_reportCut
    (q : {v : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners // S.pins v})
    (reports : S.actual q.val) (u : Fin (R+1)) :
    ∃ cur desc, broadcastReportCutAt ar id L header pub mac reg mem u (reports u) cur desc
      ((joint).symm ⟨q,reports⟩) :=
  ⟨_,_,allBroadcastPreparedEquiv_reportCut G ar owners id S L fixed header pin pub mac reg mem
    allowed checked honest frames builders source q reports u⟩


end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkCellRoom
section
/-! # Merged physical address room from the expanded public-program budget -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Epoch Epoch.Round CellAddresses
open scoped Classical

variable {D : ℕ} {P C : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (programs : Site.Programs N) (cell : N.Site → C) (c : C)

/-- The complete cell address range is bounded by the actual public descriptors and
private expanded work at that cell, including every canonical and staged wire. -/
theorem merged_program_capacity :
    guessedSize N cell c + siteSize N cell c (fun v => (programs v).program.size) + suppliedSize N cell c ≤
      3*localRecords N true programs.bankFields.prior programs.bankFields.payload (fun v => cell v=c) := by
  apply stagedCapacity_le N cell c _ _ _ 2
  intro v
  let data := programs.bankFields
  let one := localRecords N true data.prior data.payload (fun u => u=v)
  have hw : (programs v).program.work ≤ one := by
    apply (Nat.le_add_right _ _ : (programs v).program.work ≤ (programs v).program.expandedLoad).trans
    change data.payload v ≤ one
    simp [one,localRecords,testedWidth,boxCost,recordCost]
    omega
  have hi : (programs v).program.incoming ≤ one := (programs v).size.le.trans
    (wireCapacity_le N id v data.prior data.payload)
  exact (Nat.add_le_add hw hi).trans_eq (two_mul _).symm

/-- Word-fit corollary for the address frame on the selected final cell. -/
theorem merged_program_room {bound w : ℕ}
    (cap : localRecords N true programs.bankFields.prior programs.bankFields.payload (fun v => cell v=c) ≤ bound)
    (fit : 3*bound < 2^w) :
    guessedSize N cell c + siteSize N cell c (fun v => (programs v).program.size) + suppliedSize N cell c < 2^w :=
  (merged_program_capacity N programs cell c).trans_lt ((Nat.mul_le_mul_left 3 cap).trans_lt fit)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkInstalled
section
/-! # Exact width outputs for the installed lineage and its physical record budget -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.StaticRows Shortening.PublicParallel Shortening.PublicEndpoints
open Epoch Epoch.Round Cover PackedHistoryCircuit PackedHistoryCircuit.Normalized InheritedBank
open VPVNP.VerifierNetwork
open private cuts from OAI.Fused.W0030
open scoped Classical BorderVNP.Epoch.Cube

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {D m k V E n np w d lev : ℕ} [NeZero D] {K Bin P B σ : Type} [Field K] [Fintype Bin] [Fintype P]
variable [Fintype σ] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K (Cube D) d}
variable (e : PaidIdentity K D m) (s : Stage m Bin lev child) (q : s.Index e)
variable (old : ∀ i, Site.Programs (child i).pack.layout) (names : ∀ i, (child i).pack.layout.Site ↪ Fin V)
variable (pdir : Directory (s.result e q) (siteCapacity e (k*V) n) E)
variable (seed : ((Cube D → Deck (lev+1)) × Bin) ↪ Fin n)
variable (port : Fin k × P ↪ Fin np) (binName : ((Cube D → Deck (lev+1)) × Bin) → ℕ) (position : e.Entry → ℕ)
variable (src : NodeFields (A := ((Cube D → Deck (lev+1)) × Bin)) (k := k) (V := V) (E := E)
  (n := n) (np := np) (w := w) e B σ)
local notation3 "next" => s.privatePrograms e q old pdir.sites pdir.cables port binName position
local notation3 "saved" => ((s.result e q).dense pdir.cables).pack.layout
local notation3 "layers" => cuts e s q pdir.cables port binName
local notation3 "tape" => roundSites e s.input s.label s.perm s.orient (0,false) q binName position
  pdir.sites pdir.cables port (fun z => (old z.1 z.2).program) layers

/-- The selected node computes both actual fields of the canonical
privatePrograms lineage in stable cut order. Word room follows from
the checked physical stage's resource factor and the incoming child
record caps. -/
theorem node_installed (room : ∀ a, s.matched a < 2^w) (x : σ → Bool)
    (site : pdir.sites = siteRows e s.input (parallelName names) seed)
    (childOK : ∀ i, Covers (names i) (fun v => (old i v).program.size)
      (Frame.initial fun z => src.child (i,z)) x)
    (hist : x ∘ src.guess = NamedReceipt.word s room q)
    (ready : PublicEndpoints.Represents saved pdir.dense.sites pdir.dense.cables pdir.dummy (x ∘ src.saved))
    (attach : ∀ p, src.host (port p) = (pdir.dense.sites ((saved).attach p)).val)
    (width : ∀ p, src.width (port p) = bits p.2) (fits : ∀ i, src.width i < 2^w)
    (holes : ∀ i ∉ Set.range port, src.width i = 0)
    (data : ∀ i, RecordData (child i).pack.layout) {C T : ℕ} (hT : 0<T) (cert : s.RecordFactor e C)
    (cap : ∀ i, RecordsWithin (child i) (data i) true T)
    (charge : ∀ i v, (old i v).program.publicNodes ≤ (data i).prior v ∧ (old i v).program.expandedLoad ≤ (data i).payload v)
    (word : 2*(loadMultiplier e*C*k*T) < 2^w) :
    Covers pdir.dense.sites (fun v => (next v).program.work) (column (node e seed src) false) x ∧
      Covers pdir.dense.sites (fun v => (next v).program.size) (column (node e seed src) true) x := by
  have same (v) : (next v).program = tape v := by rcases v with v | z <;> rfl
  have bound := s.privatePrograms_bankWithin e q old pdir.sites pdir.cables port binName position data cert true hT cap charge
  have hfit (v) : (tape v).size < 2^w := by
    rw [← same v]
    exact size_lt_of_bankWithin (s.result e q) next bound word v
  simpa only [same] using node_covers e s names q pdir seed src port position binName
    (fun i v => (old i v).program) layers room x site childOK hist ready attach width fits holes hfit

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkTransport
section
/-! # Transporting the computed widths with a densely saved named state -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Epoch Cover PackedHistoryCircuit.Normalized VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {V w : ℕ} {σ : Type*} [Fintype σ] {N : Type*}

/-- A second circuit reads the same named word when each corresponding bit
agrees on the actual assignment. Both live and unused row facts transfer. -/
theorem Covers.of_bits {τ : Type*} [Fintype τ] {name : N ↪ Fin V} {width : N → ℕ}
    {f : Frame σ (Fin V × Fin w)} {g : Frame τ (Fin V × Fin w)} {x : σ → Bool} {y : τ → Bool}
    (hf : Covers name width f x) (hg : ∀ i j, g.eval y (i,j) = f.eval x (i,j)) : Covers name width g y := by
  constructor
  · intro v; simpa only [hg] using hf.live v
  · intro i hi; simpa only [hg] using hf.hole i hi

/-- Equality of numerical widths survives a change of names between equal
site capacities. The returned field uses the actual integer row. -/
theorem Covers.resize {U : ℕ} (eq : U=V) (id : N ↪ Fin U) {amt : N → ℕ}
    {f : Frame σ (Fin V × Fin w)} {x : σ → Bool} (hf : Covers (id.trans (finCongr eq).toEmbedding) amt f x) :
    Covers id amt (f.select fun z => (Fin.cast eq z.1,z.2)) x := by
  subst V
  exact hf.of_bits (fun _ _ => by simp only [Frame.select_eval,Fin.cast_refl,id_eq])

variable {D lev E : ℕ} {K P : Type} {bits : P → ℕ} {p saved : PlacedPack D P bits K (Cube D) lev}
variable {fin fin' : Fintype P} (dir : Directory p V E) (names : Directory saved V E)
variable (eq : saved = p.dense dir.cables) (named : HEq names dir.dense)
variable (installed : @Site.Programs D P fin bits p.pack.layout) (f : Frame σ (Fin V × Fin w)) (x : σ → Bool)

include named in
/-- Keep the complete numerical width word, including zero holes, while
transporting the installed program through the actual second dense save. -/
theorem Covers.stored (measure : Site → ℕ)
    (h : Covers dir.sites (fun v => measure (installed v).program) f x) :
    Covers names.sites (fun v => measure ((carryPrivatePrograms p saved dir.cables eq (fin' := fin') installed v).program))
      f x := by
  subst saved
  cases eq_of_heq named
  exact h

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkJointImage
section
/-! # Genuine lineage readback on the assembled geometry and width kernel -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.StaticRows Shortening.PublicParallel Shortening.PublicEndpoints
open Epoch Epoch.Round Cover PackedHistoryCircuit PackedHistoryCircuit.Normalized InheritedBank
open VPVNP.VerifierNetwork
open private shape from OAI.Fused.W0053
open scoped Classical BorderVNP.Epoch.Cube

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {D m k V E n np w d lev : ℕ} [NeZero D] {K Bin P B Old : Type} [Field K] [Fintype Bin] [Fintype P]
variable [Fintype B] [Fintype Old] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K (Cube D) d}
variable (e : PaidIdentity K D m) (s : Stage m Bin lev child) (q : s.Index e)
variable (old : ∀ i, Site.Programs (child i).pack.layout) (names : ∀ i, (child i).pack.layout.Site ↪ Fin V)
variable (pdir : Directory (s.result e q) (siteCapacity e (k*V) n) E)
local notation3 "Seeds" => ((Cube D → Deck (lev+1)) × Bin)
variable (seed : ((Cube D → Deck (lev+1)) × Bin) ↪ Fin n) (p : Ports np) (port : P ↪ Fin np)
variable (binName : ((Cube D → Deck (lev+1)) × Bin) → ℕ) (position : e.Entry → ℕ)
local notation3 "sites" => siteCapacity e (k*V) n
local notation3 "nextPorts" => p.parallel k V
local notation3 "portRows" => Parallel.portRows k port
local notation3 "next" => s.privatePrograms e q old pdir.sites pdir.cables portRows binName position
local notation3 "saved" => ((s.result e q).dense pdir.cables).pack.layout
variable (siteFit : siteCapacity e (k*V) n ≤ 2^w)
variable (geom : Frame ((Fin k × Old) ⊕ (((Cube D → Deck (lev+1)) × Bin) × Fin e.count × Fin w)) (SavedPins B (siteCapacity e (k*V) n) E w ⊕ Unit))
variable (y : Fin k → WithWidths Old V w → Bool) (room : ∀ t, s.matched t < 2^w)
local notation3 (prettyPrint := false) "guess" => NamedReceipt.word s room q
local notation3 (prettyPrint := false) "x" => Sum.elim (fun z : Fin k × WithWidths Old V w => y z.1 z.2) guess
local notation3 (prettyPrint := false) "prior" => Sum.elim (fun z : Fin k × Old => y z.1 (.inl z.2)) guess
local notation3 (prettyPrint := false) "f" => jointNode (k := k) (V := V) (E := E) (w := w) (B := B) (Old := Old) e seed (nextPorts).host (nextPorts).width siteFit geom

include geom in
/-- Both true program fields appear at their actual saved site, and the
geometry is exactly the preceding physical pass. Static external pointer
provenance is propagated from the child rectangles. -/
theorem joint_image (site : pdir.sites = siteRows e s.input (parallelName names) seed)
    (input : ∀ i, Covers (names i) (fun v => (old i v).program.size) (assignedColumn true) (y i))
    (ready : PublicEndpoints.Represents saved pdir.dense.sites pdir.dense.cables pdir.dummy
      (fun z : Inputs B sites E w w => geom.eval prior (.inl (.inr (.inr z)))))
    (ports : ∀ i, p.Reads (child i).pack.layout (names i) port)
    (width : ∀ i, p.width i < 2^w) (holes : ∀ i ∉ Set.range port, p.width i = 0)
    (data : ∀ i, RecordData (child i).pack.layout) {C T : ℕ} (hT : 0<T) (cert : s.RecordFactor e C)
    (cap : ∀ i, RecordsWithin (child i) (data i) true T)
    (charge : ∀ i v, (old i v).program.publicNodes ≤ (data i).prior v ∧ (old i v).program.expandedLoad ≤ (data i).payload v)
    (word : 2*(loadMultiplier e*C*k*T) < 2^w) :
    ((fun z : SavedPins B sites E w => (f).eval x (.inl (.inl z))) = fun z => geom.eval prior (.inl z : SavedPins B sites E w ⊕ Unit)) ∧
      ∀ b, Covers pdir.dense.sites (fun v => if b then (next v).program.size else (next v).program.work)
        (assignedColumn b) ((f).eval x ∘ Sum.inl) := by
  let src := jointFields (k := k) (V := V) (w := w) (Old := Old) (A := Seeds) (B := B) (E := E) e (nextPorts).host (nextPorts).width siteFit
  let full : WidthInput Old Seeds k V e.count w ⊕ (SavedPins B sites E w ⊕ Unit) → Bool := Sum.elim x ((shape (k := k) (V := V) (n := n) (E := E) (w := w) (A := Seeds) (B := B) (Old := Old) e geom).eval x)
  have hg : (shape (k := k) (V := V) (n := n) (E := E) (w := w) (A := Seeds) (B := B) (Old := Old) e geom).eval x = geom.eval prior := by
    funext z
    simp only [shape,Frame.subst_eval]
    congr 1
    funext t
    rcases t with t | t <;> simp only [Frame.initial_eval,Sum.map_inl,Sum.map_inr,Sum.elim_inl,Sum.elim_inr,id_eq]
  have selected (i j) : full (src.child (i,j)) = y i (.inr (j.1,true,j.2)) := rfl
  have oldRead (i) : Covers (names i) (fun v => (old i v).program.size)
      (Frame.initial fun z => src.child (i,z)) full :=
    (input i).of_bits (fun _ _ => by simp only [Frame.initial_eval,assignedColumn,selected])
  have ep : PublicEndpoints.Represents saved pdir.dense.sites pdir.dense.cables pdir.dummy (full ∘ src.saved) := by
    have eq : full ∘ src.saved = fun z => geom.eval prior (.inl (.inr (.inr z))) := by
      funext z
      exact congrFun hg (.inl (.inr (.inr z)))
    rwa [eq]
  have hp := Ports.sewn e s q names seed pdir p port site ports holes
  have hz := node_installed e s q old names pdir seed portRows binName position src room full site oldRead rfl ep
    hp.attach hp.size (fun i => width (finProdFinEquiv.symm i).2) hp.hole data hT cert cap charge word
  constructor
  · funext z
    have h := Retained.joint_geometry (Frame.initial id) (shape (k := k) (V := V) (n := n) (E := E) (w := w) (A := Seeds) (B := B) (Old := Old) e geom) (node e seed src) x z
    have hx : (Frame.initial id).eval x = x := funext (Frame.initial_eval id x)
    rw [hx,hg] at h
    exact h
  · intro b
    have he (i j) : (assignedColumn b).eval ((f).eval x ∘ Sum.inl) (i,j) =
        (column (node e seed src) b).eval full (i,j) := by
      simp only [assignedColumn,Frame.initial_eval,Function.comp_apply,column,Frame.select_eval]
      exact jointNode_words (k := k) (V := V) (E := E) (w := w) (B := B) (Old := Old) e seed (nextPorts).host (nextPorts).width siteFit geom x i b j
    cases b
    · exact hz.1.of_bits (he · ·)
    · exact hz.2.of_bits (he · ·)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end
