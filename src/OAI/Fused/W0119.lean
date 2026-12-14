-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0105
import OAI.Fused.W0101
import OAI.Fused.W0095
import OAI.Fused.B0374x0
import OAI.Fused.W0107
import OAI.Fused.W0097
import OAI.Fused.B0384a
import OAI.Fused.B0355x0
import OAI.Fused.W0104b
import OAI.Fused.W0098
import OAI.Fused.W0106
import OAI.Fused.W0092
import OAI.Fused.W0093
import OAI.Fused.W0099
import OAI.Fused.W0088
import OAI.Fused.B0370x1
import OAI.Fused.W0100

-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedSparseFields
section
/-! # Compact signed sparse inputs on every actual returned report row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open VPVNP.BurstRAM Crossing Packing Packing.Directory Packing.CellAddresses Packing.Inherited
open RoutingISA RoutingISA.Evaluator RoutingISA.SparseExterior RoutingISA.CompactMachine
open Cube.Physical DiagonalTallyCellReports DiagonalTallyAllocation CellSparse
open scoped Classical
set_option maxHeartbeats 1400000

variable {D R r literalWidth link V g edges entries desc w : ℕ}
    (arena : SignedTaskArena.Layout) (N : Network D (FreeBlock R V) (fun _ => g))
    (cell : N.Site → Fin arena.fragments.cells) (edgeID : N.Edge ↪ Fin edges)
    (head base : ℕ) (old : Memory w) (actual : Fin arena.fragments.cells → Memory w)
    (hg : 0<g) (room : r*(2*literalWidth+R*link) ≤ V*g) (pp lp : ℕ → ℕ × ℕ)
    (place : LivePlacement N cell edgeID finProdFinEquiv.toEmbedding lp)
    (input : FreePort R r literalWidth → Bool) (ends : Bool → LiveBit N cell → Bool)
    {description : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pub : Arg → Word w} {m : Memory w} {mac : TeamOpcode.Macros w 8} {s : Bank w}
    (banks : CellBanks.Layout) (alloc : ReportAllocation arena.before arena.after banks l cs q)
    (seed : PreparedReportInput pub m cs q description)
    (header : CellPacket.WordsAt (readings m) l.headers (cs.flatMap ReportCell.headerWords))
    (run : Returns prepareCellReports pub mac s m)
local notation3 (prettyPrint := false) "mem" => readings run.val.2.2
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame head (readings run.val.2.2)
local notation3 (prettyPrint := false) "supplied" => fun n : ℕ => mem ((f).supplied+n)
local notation3 (prettyPrint := false) "bank" => fillFree hg room input (fun _ => false)
local notation3 (prettyPrint := false) "data" => endData N cell edgeID finProdFinEquiv.toEmbedding bank ends
local notation3 (prettyPrint := false) "dir" => freeDirectory R r literalWidth link V g entries desc
local notation3 (prettyPrint := false) "publication" =>
  readings (Directory.ISA.publish old head base (Packing.Directory.Layout.directory dir pp lp))
local notation3 (prettyPrint := false) "chosen" => (assignedReportReturnEquiv seed mac s).symm run

open RoutingISA.FragmentRows
set_option maxRecDepth 7200

include place alloc header in
/-- The choices of honest sparse cells made on the *same* returned report memory
assemble into the actual globally indexed fields of the sparse argument writer.
The incoming rows may use every possible count digit and source-box bit. -/
theorem returned_sparse_fields (fits : (f).Fits w mem) (hCells : arena.fragments.cells=(f).cells)
    (e : SparseEmission arena f run.val.2.2 fits hCells) {team offsets ctl live ports : ℕ}
    (src : ReportAssignments cs) (returned : (assignedReportReturnEquiv seed mac s).symm run=src)
    (host : Fin cs.length → Fin arena.fragments.cells)
    (bankStart : banks.bankStart=arena.cube.cellBank) (stride : banks.stride=arena.cube.cellStride)
    (wiring : CableRows N cell edgeID finProdFinEquiv.toEmbedding (f).host mem)
    (counts : ∀ v : Fin arena.fragments.cells, supplied v.val=suppliedSize N cell v)
    (privateAfter : ∀ j : Fin entries, supplied (pp j.val).1≤(pp j.val).2)
    (bases : ∀ v : Fin arena.fragments.cells, mem ((f).host.cells+2*v.val+1)=arena.cube.cellBank+v.val*arena.cube.cellStride)
    (read : SourceWords N cell edgeID finProdFinEquiv.toEmbedding hg room lp arena.cube.cellBank arena.cube.cellStride
      input ends (fun v => readings (actual v)))
    (original : readings old (head+8)=base) (apart : head+9<base)
    (len : ((dir).directory pp lp).length<2^w)
    (words : ∀ j : Fin ((dir).directory pp lp).length, ∀ x∈((dir).directory pp lp)[j.val].words, x<2^w)
    (ptr : mem (head+8)=publication (head+8)) (total : mem (head+9)=publication (head+9))
    (kept : ∀ addr, base≤addr → addr<base+7*((dir).directory pp lp).length → mem addr=publication addr)
    {n : ℕ} (packet : Fin cs.length → CellSparse.Directory) (pw : Fin cs.length → ℕ)
    (hn : 1≤n) (hw : 0<w) (hw' : w≤n) (window : arena.p.scratchStride=SignedTaskArena.scratchWindow n) :
    let R := arena.controlRows team head offsets ctl live ports
    let count := R.toLayout.before (readings e.output) arena.cube.cells
    let proposed := fun i : Fin cs.length => src.val.get (Fin.cast src.length.symm i)
    ∀ (roster : count=cs.length),
    (∀ i : Fin count, (host (Fin.cast roster i)).val=RoutingISA.TypedTaskBuilder.globalCell R.toLayout (readings e.output) i.val) →
    (∀ i, let c := host i; let r := proposed i
      c.val=r.number ∧ actual c=run.val.2.2 ∧ mem ((f).host.cells+2*c.val+1)=r.external ∧ supplied c.val=r.supplied) →
    (∀ i, let c := host i; let rr := proposed i
      let field : SparseExterior.Field := ⟨rr.supplied,spans ((f).stream mem) data c.val,rr.bits⟩
      (CompactFrame.pack w (Packet.input (packet i) (pw i) field.bytes)).length≤TeamScales.width n (1/2)) →
    ∃ rows : (j : Fin count) → SparseCell arena f run.val.2.2 data j.val,
      (∀ j,(rows j).number=host (Fin.cast roster j) ∧ (rows j).tail=(proposed (Fin.cast roster j)).bits) ∧
      ∀ i : Fin cs.length, let c := host i
        ((e.globalCells (team:=team) (frame:=head) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports)
          rows c.val).field).values=
            List.ofFn (Placement.endSupply N cell c edgeID finProdFinEquiv.toEmbedding bank ends)++(proposed i).bits := by
  intro R count proposed roster ownerOrder owned paid
  have all (i : Fin cs.length) :
      ∃ v : SparseCell arena f run.val.2.2 data i.val,
        v.number=host i ∧ v.tail=(proposed i).bits ∧
        (v.owned (fit:=fits) (cells:=hCells)).field.values=
          List.ofFn (Placement.endSupply N cell (host i) edgeID finProdFinEquiv.toEmbedding bank ends)++(proposed i).bits := by
    obtain ⟨key,executing,addr,supply⟩ := owned i
    have same : (chosen).val[i.val]'(i.isLt.trans_eq (chosen).length.symm)=proposed i := by cases returned; rfl
    exact same ▸ exists_returned_sparse_cell arena N cell edgeID head base old actual hg room pp lp place input ends banks
      alloc seed header run i (host i) fits hCells (same.symm ▸ key) executing (same.symm ▸ addr) (same.symm ▸ supply)
      bankStart stride wiring counts privateAfter bases read original apart len words ptr total kept (packet i) hn hw hw'
      window (same.symm ▸ paid i)
  let rows (j : Fin count) := (all (Fin.cast roster j)).choose
  refine ⟨rows,fun j => ⟨(all _).choose_spec.1,(all _).choose_spec.2.1⟩,?_⟩
  intro i c
  let j := Fin.cast roster.symm i
  have eq : Fin.cast roster j=i := Fin.ext rfl
  have here : c.val=RoutingISA.TypedTaskBuilder.globalCell R.toLayout (readings e.output) j.val :=
    (congrArg (fun t => (host t).val) eq.symm).trans (ownerOrder j)
  rw [here,e.globalCells_at (team:=team) (frame:=head) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports) rows j]
  exact (all i).choose_spec.2.2

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPaidReturnedSparseFields
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Paying honest sparse rows using their actual ordered source spans -/

namespace Diagonal.ExternalSew.Fragments

open VPVNP.BurstRAM Crossing Packing Packing.Directory Packing.CellAddresses Packing.Inherited
open RoutingISA RoutingISA.Evaluator RoutingISA.SparseExterior RoutingISA.CompactMachine
open Cube.Physical DiagonalTallyCellReports DiagonalTallyAllocation CellSparse
open scoped Classical
set_option maxHeartbeats 1400000

variable {D R r literalWidth link V g edges entries desc w : ℕ}
    (arena : SignedTaskArena.Layout) (N : Network D (FreeBlock R V) (fun _ => g))
    (cell : N.Site → Fin arena.fragments.cells) (edgeID : N.Edge ↪ Fin edges)
    (head base : ℕ) (old : Memory w) (actual : Fin arena.fragments.cells → Memory w)
    (hg : 0<g) (room : r*(2*literalWidth+R*link) ≤ V*g) (pp lp : ℕ → ℕ × ℕ)
    (place : LivePlacement N cell edgeID finProdFinEquiv.toEmbedding lp)
    (input : FreePort R r literalWidth → Bool) (ends : Bool → LiveBit N cell → Bool)
    {description : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pub : Arg → Word w} {m : Memory w} {mac : TeamOpcode.Macros w 8} {s : Bank w}
    (banks : CellBanks.Layout) (alloc : ReportAllocation arena.before arena.after banks l cs q)
    (seed : PreparedReportInput pub m cs q description)
    (header : CellPacket.WordsAt (readings m) l.headers (cs.flatMap ReportCell.headerWords))
    (run : Returns prepareCellReports pub mac s m)
local notation3 (prettyPrint := false) "mem" => readings run.val.2.2
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame head (readings run.val.2.2)
local notation3 (prettyPrint := false) "supplied" => fun n : ℕ => mem ((f).supplied+n)
local notation3 (prettyPrint := false) "bank" => fillFree hg room input (fun _ => false)
local notation3 (prettyPrint := false) "data" => endData N cell edgeID finProdFinEquiv.toEmbedding bank ends
local notation3 (prettyPrint := false) "dir" => freeDirectory R r literalWidth link V g entries desc
local notation3 (prettyPrint := false) "publication" =>
  readings (Directory.ISA.publish old head base (Packing.Directory.Layout.directory dir pp lp))
local notation3 (prettyPrint := false) "chosen" => (assignedReportReturnEquiv seed mac s).symm run

open RoutingISA.FragmentRows
set_option maxRecDepth 7200

include place alloc header in
/-- Before the full argument is available, the report's actual publication already proves
ordered spans. A proposed-row budget may use them to pay the genuine sparse row constructor. -/
theorem paid_returned_sparse_fields (fits : (f).Fits w mem) (hCells : arena.fragments.cells=(f).cells)
    (e : SparseEmission arena f run.val.2.2 fits hCells) {team offsets ctl live ports : ℕ}
    (src : ReportAssignments cs) (returned : (assignedReportReturnEquiv seed mac s).symm run=src)
    (host : Fin cs.length → Fin arena.fragments.cells)
    (bankStart : banks.bankStart=arena.cube.cellBank) (stride : banks.stride=arena.cube.cellStride)
    (wiring : CableRows N cell edgeID finProdFinEquiv.toEmbedding (f).host mem)
    (counts : ∀ v : Fin arena.fragments.cells, supplied v.val=suppliedSize N cell v)
    (privateAfter : ∀ j : Fin entries, supplied (pp j.val).1≤(pp j.val).2)
    (bases : ∀ v : Fin arena.fragments.cells, mem ((f).host.cells+2*v.val+1)=arena.cube.cellBank+v.val*arena.cube.cellStride)
    (read : SourceWords N cell edgeID finProdFinEquiv.toEmbedding hg room lp arena.cube.cellBank arena.cube.cellStride
      input ends (fun v => readings (actual v)))
    (original : readings old (head+8)=base) (apart : head+9<base)
    (len : ((dir).directory pp lp).length<2^w)
    (words : ∀ j : Fin ((dir).directory pp lp).length, ∀ x∈((dir).directory pp lp)[j.val].words, x<2^w)
    (ptr : mem (head+8)=publication (head+8)) (total : mem (head+9)=publication (head+9))
    (kept : ∀ addr, base≤addr → addr<base+7*((dir).directory pp lp).length → mem addr=publication addr)
    {n : ℕ} (packet : Fin cs.length → CellSparse.Directory) (pw : Fin cs.length → ℕ)
    (hn : 1≤n) (hw : 0<w) (hw' : w≤n) (window : arena.p.scratchStride=SignedTaskArena.scratchWindow n) :
    let R := arena.controlRows team head offsets ctl live ports
    let count := R.toLayout.before (readings e.output) arena.cube.cells
    let proposed := fun i : Fin cs.length => src.val.get (Fin.cast src.length.symm i)
    ∀ (roster : count=cs.length),
    (∀ i : Fin count, (host (Fin.cast roster i)).val=RoutingISA.TypedTaskBuilder.globalCell R.toLayout (readings e.output) i.val) →
    (∀ i, let c := host i; let r := proposed i
      c.val=r.number ∧ actual c=run.val.2.2 ∧ mem ((f).host.cells+2*c.val+1)=r.external ∧ supplied c.val=r.supplied) →
    ((∀ i, SparseExterior.Ordered (supplied (host i).val) 0
        (spans ((f).stream mem) data (host i).val)) →
      ∀ i, let c := host i; let rr := proposed i
      let field : SparseExterior.Field := ⟨rr.supplied,spans ((f).stream mem) data c.val,rr.bits⟩
      (CompactFrame.pack w (Packet.input (packet i) (pw i) field.bytes)).length≤TeamScales.width n (1/2)) →
    ∃ rows : (j : Fin count) → SparseCell arena f run.val.2.2 data j.val,
      (∀ j,(rows j).number=host (Fin.cast roster j) ∧ (rows j).tail=(proposed (Fin.cast roster j)).bits) ∧
      ∀ i : Fin cs.length, let c := host i
        ((e.globalCells (team:=team) (frame:=head) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports)
          rows c.val).field).values=
            List.ofFn (Placement.endSupply N cell c edgeID finProdFinEquiv.toEmbedding bank ends)++(proposed i).bits := by
  intro R count proposed roster order owned pay
  have sorted (i : Fin cs.length) := (published_report_spans (entries:=entries) (desc:=desc) N cell edgeID head base old
    run.val.2.2 actual hg room pp lp arena.cube.cellBank arena.cube.cellStride place input ends (host i)
    (proposed i).bits wiring counts privateAfter bases read original apart len words ptr total kept).1
  exact returned_sparse_fields (entries:=entries) (desc:=desc) arena N cell edgeID head base old actual hg room
    pp lp place input ends banks alloc seed header run fits hCells e src returned host bankStart stride wiring counts
    privateAfter bases read original apart len words ptr total kept packet pw hn hw hw' window roster order owned (pay sorted)

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSourceReportSparseLaunch
section
/-! # Compact sparse cells launched from the actual selected report inverse -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyCellReports

/-- The actual report return, decoded in the received source's row order. -/
theorem ReportArgumentCut.assignment {w n : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {mem : Memory w}
    {s : Bank w} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {ret : Returns prepareCellReports pub mac s mem} {rows : ReportAssignments cs}
    (cut : ReportArgumentCut ret rows q n) :
    (assignedReportReturnEquiv cut.seed mac s).symm ret=rows := by
  change reportAssignmentEquiv cs ((reportReturnEquiv cut.seed mac s).symm ret)=rows
  rw [←cut.chosen,Equiv.apply_symm_apply]

end RoutingISA.Evaluator.SignedPrep

namespace Diagonal.ExternalSew.Fragments

open VPVNP.BurstRAM Crossing Packing Packing.Directory Packing.CellAddresses Packing.Inherited
open RoutingISA RoutingISA.Evaluator RoutingISA.SparseExterior RoutingISA.CompactMachine
open Cube.Physical DiagonalTallyCellReports DiagonalTallyAllocation CellSparse
open scoped Classical
set_option maxHeartbeats 1400000

variable {D R r literalWidth link V g edges entries desc w : ℕ}
    (arena : SignedTaskArena.Layout) (N : Network D (FreeBlock R V) (fun _ => g))
    (cell : N.Site → Fin arena.fragments.cells) (edgeID : N.Edge ↪ Fin edges)
    (head base : ℕ) (old : Memory w) (actual : Fin arena.fragments.cells → Memory w)
    (hg : 0<g) (room : r*(2*literalWidth+R*link) ≤ V*g) (pp lp : ℕ → ℕ × ℕ)
    (place : LivePlacement N cell edgeID finProdFinEquiv.toEmbedding lp)
    (input : FreePort R r literalWidth → Bool) (ends : Bool → LiveBit N cell → Bool)
    {description : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pub : Arg → Word w} {m : Memory w} {mac : TeamOpcode.Macros w 8} {s : Bank w}
    (banks : CellBanks.Layout) (alloc : ReportAllocation arena.before arena.after banks l cs q)
    (header : CellPacket.WordsAt (readings m) l.headers (cs.flatMap ReportCell.headerWords))
    (run : Returns prepareCellReports pub mac s m)
local notation3 (prettyPrint := false) "mem" => readings run.val.2.2
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame head (readings run.val.2.2)
local notation3 (prettyPrint := false) "supplied" => fun n : ℕ => mem ((f).supplied+n)
local notation3 (prettyPrint := false) "bank" => fillFree hg room input (fun _ => false)
local notation3 (prettyPrint := false) "data" => endData N cell edgeID finProdFinEquiv.toEmbedding bank ends
local notation3 (prettyPrint := false) "dir" => freeDirectory R r literalWidth link V g entries desc
local notation3 (prettyPrint := false) "publication" =>
  readings (Directory.ISA.publish old head base (Packing.Directory.Layout.directory dir pp lp))
local notation3 (prettyPrint := false) "chosen" => (assignedReportReturnEquiv seed mac s).symm run

open RoutingISA.FragmentRows
set_option maxRecDepth 7200


open RoutingISA.Evaluator.SignedPrep

/-- At the original control return, the source-ordered report cut supplies
both the physical inputs and the proposal equality of the sparse launcher. -/
noncomputable abbrev returnedSparseFieldsOnCut
    (src : ReportAssignments cs) (cut : ReportArgumentCut run src q description)
    (fits : (f).Fits w mem) (hCells : arena.fragments.cells=(f).cells)
    (e : SparseEmission arena f run.val.2.2 fits hCells) (team offsets ctl live ports : ℕ) :=
  returned_sparse_fields (entries:=entries) (desc:=desc) arena N cell edgeID head base old actual hg room pp lp place input ends banks alloc cut.seed header run
    fits hCells e (team:=team) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports) src cut.assignment

end Diagonal.ExternalSew.Fragments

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


/-- On every jointly supported candidate, use the actual chronological control
and report return to provide an original source-ordered launcher cut; every
digit used by the subsequent compact field is this proposal's digit. -/
theorem PreparationFrame.sourceEquiv_sparse_proposal (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared ar owners decl // S.pins v.val}) (reports : S.actual q.val.val) (u : Fin (R+1)) :
    let full := (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩
    let raw := declaredWords ar owners decl q.val
    let a : Matching ar owners decl raw.val := ⟨q.val.val,q.val.property,rfl⟩
    let checked : Subtype (B raw).pins := ⟨a,(agree.pins raw a).mpr q.property⟩
    let data := (B raw).localRows checked u
    let v := (visitsEquiv id (pub full.1 u) (mac full.1 u) (reg full.1 u) (mem full.1 u)).symm (full.2 u)
    ∃ cut : ReportArgumentCut v.reports (reports u) data.cursor data.description,
      (assignedReportReturnEquiv cut.seed (mac full.1 u) v.controls.val.2.1).symm v.reports=reports u := by
  intro full raw a checked data v
  obtain ⟨cut⟩ := F.sourceEquiv_report_cut fixed S B agree q reports u
  exact ⟨cut,cut.assignment⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalProposedReportSeedWords
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Initial six-word rows and the chronological choices of a prepared report -/

namespace DiagonalTallyCellReports

open RoutingISA DiagonalTallyAllocation

private theorem headerWordCount {l : ReportLayout} (cs : List (ReportCell l)) :
    (cs.flatMap ReportCell.headerWords).length=6*cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,ih]
                    change 6+6*cs.length=6*(cs.length+1)
                    omega

private theorem readSourceRows {l : ReportLayout} {w desc : ℕ} (cs : List (ReportCell l))
    (q : ReportCursor) (p : ℕ) (mem : ℕ → ℕ) (inputs : cellInputs w desc cs q p mem)
    (clear : ∀ t∈cellWrites cs q, ∀ j<6*cs.length, p+j<t.address ∨ t.address+t.data.length≤p+j) :
    CellPacket.WordsAt mem p (cs.flatMap ReportCell.headerWords) := by
  induction cs generalizing q p mem with
  | nil => intro i; exact Fin.elim0 i
  | cons c cs ih =>
    have head := inputs.1.1.row
    have tail := ih (c.after q) (p+6) (c.image q mem) inputs.2 (fun t ht j hj => by
      have keep := clear t (List.mem_append_right _ ht) (6+j)
        (by simp only [List.length_cons]; omega)
      simpa only [Nat.add_assoc] using keep)
    intro i
    change mem (p+i.val)=(c.headerWords++cs.flatMap ReportCell.headerWords)[i.val]
    by_cases h : i.val<c.headerWords.length
    · simpa only [List.getElem_append_left h] using head ⟨i.val,h⟩
    · have len : c.headerWords.length=6 := rfl
      have bound : i.val-6<(cs.flatMap ReportCell.headerWords).length := by
        have hi := i.isLt
        simp only [List.flatMap_cons,List.length_append,len] at hi
        omega
      have previous := tail ⟨i.val-6,bound⟩
      have idx : p+6+(i.val-6)=p+i.val := by omega
      rw [idx] at previous
      have preserved : c.image q mem (p+i.val)=mem (p+i.val) := by
        rw [ReportCell.writes_image]
        apply writes_outside
        intro t ht
        exact clear t (List.mem_append_left _ ht) i.val
          ((headerWordCount (c::cs)) ▸ i.isLt)
      rw [preserved] at previous
      simpa only [List.getElem_append_right (Nat.le_of_not_gt h),len] using previous

private theorem sampledHeaders {l : ReportLayout} (a : ℕ → Bool) (cs : List (ReportCell l)) (p : ℕ) :
    (tapeCells a p cs).flatMap ReportCell.headerWords=cs.flatMap ReportCell.headerWords := by
  induction cs generalizing p with
  | nil => rfl
  | cons c cs ih => simp only [tapeCells,List.flatMap_cons,ReportCell.withTape_headerWords,ih]

open Evaluator.SignedPrep VPVNP.BurstRAM

/-- A fitted scanner reads the actual initial six-word header of every row. Its preceding rows can
write the receiving banks and the packed output, while the header address remains between them. -/
theorem _root_.OAI.Computability.BorderVNP.RoutingISA.Evaluator.SignedPrep.PreparedReportInput.physicalHeaders
    {w desc : ℕ} {pub : Arg → Word w} {mem : Memory w} {l : ReportLayout}
    {cs : List (ReportCell l)} {q : ReportCursor} (seed : PreparedReportInput pub mem cs q desc)
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    (alloc : ReportAllocation pre post banks l cs q) :
    CellPacket.WordsAt (readings mem) l.headers (cs.flatMap ReportCell.headerWords) := by
  let a : ℕ → Bool := fun _ => false
  let rows := tapeCells a 0 cs
  have h := alloc.tape a 0
  have low : pre.merged≤pre.six := by simp only [BeforeTasks.six,BeforeTasks.four]; omega
  have high : pre.six+6*pre.bound.cells≤post.packed := by
    have fit := alloc.preBefore
    simp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges] at fit
    simp only [AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]
    omega
  have size : rows.length≤pre.bound.cells := h.owned_le
  rw [←sampledHeaders a cs 0]
  apply readSourceRows rows q l.headers (readings mem) (seed.inputs a)
  intro t ht j hj
  rcases h.write_bank_interval t ht with left|right
  · exact Or.inr (by rw [alloc.headers]; omega)
  · have after := right.1
    exact Or.inl (by rw [alloc.headers]; omega)

end DiagonalTallyCellReports

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyCellReports

/-- The original report choices can be decoded with any fitted scanner on these same rows. -/
theorem ReportArgumentCut.assignmentWithSeed {w j n : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {reg : Bank w} {mem : Memory w} {ret : Returns prepareCellReports pub mac reg mem}
    {l : ReportLayout} {cs : List (ReportCell l)} {src : ReportAssignments cs} {q p : ReportCursor}
    (cut : ReportArgumentCut ret src q j) (seed : PreparedReportInput pub mem cs p n) :
    (assignedReportReturnEquiv seed mac reg).symm ret=src := by
  have observed := (reportReturnEquiv_recover seed mac reg ret).symm.trans
    (reportReturnEquiv_recover cut.seed mac reg ret)
  have same := List.ofFn_injective observed
  change reportAssignmentEquiv cs ((reportReturnEquiv seed mac reg).symm ret)=src
  rw [same]
  exact cut.assignment

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedReportSplice
section
/-! # The native builder's ordered sidecar on every sampled report path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open private bundleCursor_tape from OAI.Fused.W0055

private theorem taped_take_cursor {l : ReportLayout} (tape : ℕ → Bool) (cs : List (ReportCell l))
    (p i : ℕ) (q : ReportCursor) :
    ((tapeCells tape p cs).take i).foldl (fun a c => c.after a) q=(cs.take i).foldl (fun a c => c.after a) q := by
  induction cs generalizing p i q with
  | nil => rfl
  | cons c cs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have after : (c.withTape tape p).after q=c.after q := bundleCursor_tape ..
      simp only [tapeCells,List.take_succ_cons,List.foldl_cons,after,ih]

/-- Arbitrary report guesses keep the actual cumulative cursor at each
visited ordinal, even for an empty bundle list. -/
theorem ReportAssignments.take_cursor {l : ReportLayout} {cs : List (ReportCell l)}
    (rows : ReportAssignments cs) (i : ℕ) (q : ReportCursor) :
    (rows.val.take i).foldl (fun a c => c.after a) q=(cs.take i).foldl (fun a c => c.after a) q := by
  let tape := (reportAssignmentEquiv cs).symm rows
  have same : cellsOfTape cs tape=rows.val := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply rows)
  rw [←same]
  exact taped_take_cursor _ cs 0 i q

end DiagonalTallyCellReports

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM DiagonalTallyCellReports DiagonalTallyAllocation CellSparse Packet

variable {w description : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s : Bank w} {m : Memory w} {a : SignedTaskArena.Layout} {banks : CellBanks.Layout} {rl : ReportLayout}
    {cs : List (ReportCell rl)} {q : ReportCursor} (alloc : ReportAllocation a.before a.after banks rl cs q)
    (seed : PreparedReportInput pub m cs q description) (r : Returns prepareCellReports pub mac s m) (i : Fin cs.length)
    {f : FragmentRows.Layout} {fit : f.Fits w (readings r.val.2.2)} {cells : a.fragments.cells=f.cells}
    (e : FragmentRows.SparseEmission a f r.val.2.2 fit cells) (b : TypedTaskBuilder.Layout) (next : Memory w)
    (image : readings next=b.published (readings e.output))
    (low : b.frame+112≤a.fragments.limit) (control : f.control+37≤a.fragments.limit)
    (high : a.before.limit≤b.calls ∧ a.before.limit≤b.tasks)
local notation3 (prettyPrint := false) "chosen" => (assignedReportReturnEquiv seed mac s).symm r
local notation3 (prettyPrint := false) "row" => (chosen).val[i.val]'(i.isLt.trans_eq (chosen).length.symm)
local notation3 (prettyPrint := false) "cursor" => ((chosen).val.take i.val).foldl (fun a c => c.after a) q

include alloc image low control high in
/-- Decode the live builder memory at the supplement and counter pointers
of this very sampled row. Both cursor and record order refer to the
actual return before fragment emission and compact task production. -/
theorem returned_binding_rows_at_builder :
    readBindingRows (readings next) (rl.supplement+(row).number*rl.supplementStride) (rl.counters+2*(row).number) =
      bindingRows (row).bundles ((row).localStart cursor) := by
  have saved := supplement_at_builder alloc seed r i e b next image low control high
  have number := congrArg ReportCell.number ((chosen).row_eq i)
  change (row).number=cs[i.val].number at number
  rw [number,(chosen).take_cursor i.val q,assigned_bindingRows (chosen) i]
  exact saved.readBindingRows

include alloc image low control high in
/-- The native typed packet appends the exact binding sequence at this
physical ordinal. This identifies every successful merged source, including
before any report guard has been tested. -/
theorem returned_typed_binding_rows {Site : Type} (o : CellPacket.Supplement.Batch.Owned Site)
    {taskBase ctlBase : ℕ} (parsed : MergeFields o taskBase ctlBase i.val next)
    (counters : o.layout.counters=rl.counters+2*(row).number)
    (supplement : o.layout.supplement=rl.supplement+(row).number*rl.supplementStride) :
    o.extra=bindingRows (row).bundles ((row).localStart cursor) := by
  have saved := supplement_at_builder alloc seed r i e b next image low control high
  have number := congrArg ReportCell.number ((chosen).row_eq i)
  change (row).number=cs[i.val].number at number
  rw [number] at counters supplement
  rw [(chosen).take_cursor i.val q,assigned_bindingRows (chosen) i]
  exact saved.mergeRows parsed counters supplement

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorReturnedRowOperands
section
/-! # The finite scalar cell's actual word counts and seven-word launch operands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.FiniteFields

open Crossing Packing Packing.Inherited FrozenTape CellSparse Packet CellAddresses CellAddressPhysical
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork FinalReports FiniteEvaluator RoutingISA
open scoped Classical BigOperators

variable {a m n C k w d entries : ℕ} {σ O : Type} [Fintype σ]
    (F : Fields a m n C d k w σ) (boxes : Fin a → List (Source.Box O)) (entry : Fin entries → Fin a)
    (arena stride gap desc g digits : ℕ)
    {D : ℕ} {P A : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → A) (number : A ≃ Fin C) (state : N.Site → Site)
    (sid : N.Site ↪ Fin a) (edges : N.Edge ↪ Fin m) (ports : P ↪ Fin n)
local notation "placedCell" => number ∘ cell
local notation3 (prettyPrint := false) "widths" => fun v => (state v).size
local notation3 (prettyPrint := false) "rowSite" c => Merged.site N cell c sid edges ports state

/-- Reindexing the cell names changes none of the native merged work, incoming, or
total widths; both enumerations are compared to the same natural slot number. -/
theorem numbered_bank_words (c : A) :
    guessedSize N placedCell (number c)+siteSize N placedCell (number c) widths = (rowSite c).work ∧
    suppliedSize N placedCell (number c) = (rowSite c).incoming := by
  let code := number.toEmbedding.trans Fin.valEmbedding
  have numeric := Merged.CellKey.bankSizes N placedCell Fin.valEmbedding (number c) state
  have original := Merged.CellKey.bankSizes N cell code c state
  exact ⟨congrArg₂ (·+·) (numeric.1.symm.trans original.1) (numeric.2.1.symm.trans original.2.1),
    numeric.2.2.symm.trans original.2.2⟩

variable {x : σ → Bool} (physical : Represents N (number ∘ cell) (fun v => (state v).size) sid edges ports F x)
    (sizeFit : ∀ c, guessedSize N (number ∘ cell) c+siteSize N (number ∘ cell) c (fun v => (state v).size)+
      suppliedSize N (number ∘ cell) c < 2^w)
    {cap h t : ℕ} {R B U V : Type} (S : Schema R B) (L : Schema U V)
    (sh : ∀ r, (S.tags r).length ≤ cap) (lh : ∀ r, (L.tags r).length ≤ cap)
    (sx : Pins R B h → Bool) (ly : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
local notation3 (prettyPrint := false) "args" => operand F boxes entry arena stride gap desc g digits (x:=x)
local notation3 (prettyPrint := false) "dir" => History.directory S L boxes sh lh (priv g digits) (rep g digits)
  args sx ly cells off box

include physical sizeFit in
/-- The actual transposed finite-field report emitter writes precisely the named
cell's private work count and its bit-major scalar count positions. -/
theorem directory_named (c : A) (room : (rowSite c).size+digits*g ≤ 2^w) :
    (dir).privateWires (number c).castSucc=(rowSite c).work ∧
      (dir).reports (number c).castSucc=Reports.fields (rowSite c).size g digits := by
  obtain ⟨work,input⟩ := numbered_bank_words N cell number state sid edges ports c
  have size := congrArg₂ (·+·) work input
  change _ = (rowSite c).size at size
  have info := directory_real F boxes entry arena stride gap desc g digits N placedCell state sid edges ports
    physical sizeFit S L sh lh sx ly cells off box (number c) (size ▸ room)
  exact ⟨info.1.trans work,info.2.trans (congrArg (fun n => Reports.fields n g digits) size)⟩

end CellPacketGeometry.History.Native.FiniteFields

namespace FiniteEvaluator.Merged

open Crossing Packing Packing.Inherited CellSparse Packet CellPacketGeometry CellPacketGeometry.SiteWords
open RoutingISA RoutingISA.CellPacket RoutingISA.CellPacket.Supplement RoutingISA.TypedTaskBuilder
open scoped Classical

variable {D C s e p slots : ℕ} {P A Orig : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → A) (number : A ≃ Fin C)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin e) (portID : P ↪ Fin p) (state : N.Site → Site)
    (owners : Fin s → Fin C) (aligned : ∀ v, owners (siteID v)=number (cell v))
    (D₀ : SiteWords.Directory (Fin slots) Orig (C+1)) (places : ℕ → Placed Orig)
    (shape : TypedBatch.SourceShape (fun c : Fin (C+1) => places c.val) D₀)
    (fs : Orig → List Factor) (g digits : ℕ) (c : A)
local notation3 (prettyPrint := false) "row" => site N cell c siteID edgeID portID state

include shape aligned in
/-- After the physical task scan chooses this global cell number, the rebasing of
the descriptor, external, scratch and burst pointers preserves the exact sparse
directory and work count consumed by the finite validator. The single directory
readback is the canonical row supplied by the terminal geometry return. -/
theorem produced_row_operands (l : CellControlRows.Layout) (mem : ℕ → ℕ) (geom : ℕ → ℕ)
    (i : ℕ) (ordinal : globalCell l.toLayout mem i=(number c).val)
    (orig : (places (number c).val).factors=fs)
    (actual : (D₀.placed (number c).castSucc 0 (fun _ => 0) fs 0 0 0 0 0 []).directory =
      FinalCell.directory (fun j => (owners j).val) N (fun v => (number (cell v)).val)
        siteID edgeID portID state (number c).val (D₀.reports (number c).castSucc))
    (fields : D₀.privateWires (number c).castSucc=(row).work ∧
      D₀.reports (number c).castSucc=Reports.fields (row).size g digits) :
    let owned := Batch.produced l mem places geom (fun _ => []) i
    owned.placed.directory=Placement.packet N cell c siteID edgeID portID state (Reports.fields (row).size g digits) ∧
      owned.placed.privateWires=(row).work := by
  have h := shape.privateWires (number c).castSucc
  have same : (places (number c).val).directory =
      (D₀.placed (number c).castSucc 0 (fun _ => 0) fs 0 0 0 0 0 []).directory := by
    change CellSparse.Directory.mk ((places (number c).val).boxes.map (Source.factors (places (number c).val).factors))
      (places (number c).val).rows (places (number c).val).reports = _
    rw [orig,show (places (number c).val).boxes = _ from shape.boxes (number c).castSucc,
      show (places (number c).val).rows = _ from shape.records (number c).castSucc,
      show (places (number c).val).reports = _ from shape.reports (number c).castSucc]
    rfl
  have source := (same.trans actual).trans (CellKey.packet_directory N cell c siteID
    (number.toEmbedding.trans Fin.valEmbedding) (fun j => (owners j).val) (fun v => congrArg Fin.val (aligned v))
    edgeID portID state (D₀.reports (number c).castSucc)).symm
  rw [fields.2] at source
  change (places (globalCell l.toLayout mem i)).directory = _ ∧ (places (globalCell l.toLayout mem i)).privateWires = _
  rw [ordinal]
  exact ⟨source,h.trans fields.1⟩

end FiniteEvaluator.Merged

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOwnedReportExtentRows
section
/-! # The report extent bound on the native owner's actual cell directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open VPVNP.BurstRAM Packing RoutingISA TypedTaskBuilder
open CellControlRows

/-- Reading the completed cell-control publisher, every reported row has
the stated supply and every owned global cell has an actual report row. -/
theorem directoryCells_published_inputs (d : BundleDirectory.Layout) (rows : CellControlRows.Layout) (l : ReportLayout)
    (home : Fin d.bundles → Fin d.cells) (source : Fin d.bundles → ReportBundle)
    (m : ℕ → ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    {w : ℕ} (room : rows.Room w) :
    let cs := directoryCells d rows l home source m counts
    (∀ r∈cs, rows.published m (rows.offsets+2*rows.cables+r.number)=r.supplied) ∧
    ∀ c<rows.cells, rows.published m (rows.banks+2*c)=rows.team → ∃ r∈cs,r.number=c := by
  intro cs
  have kept (c : ℕ) (hc : c<rows.cells) (z : ℕ) (hz : rows.inputs c z) : rows.published m z=m z := by
    have protectedWord := room.inputApart c hc z hz
    have diff : z≠rows.frame+90 := fun eq => protectedWord (.inr (.inr eq))
    rw [CellControlRows.Layout.published,Function.update_of_ne diff, image_outside rows m le_rfl protectedWord]
  constructor
  · intro r hr
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
    let c := globalCell rows.toLayout m j.val
    have hc : c<rows.cells := (global_spec rows.toLayout m j.isLt).1
    exact kept c hc _ (.inr (.inr (.inl rfl)))
  · intro c hc own
    have orig : rows.toLayout.owner m c=rows.team := (kept c hc _ (.inl rfl)).symm.trans own
    let i : Fin (rows.before m rows.cells) := ⟨rows.before m c,rows.toLayout.before_strict m hc orig⟩
    refine ⟨directoryCell d rows l home source m counts (globalCell rows.toLayout m i),List.mem_ofFn.mpr ⟨i,rfl⟩,?_⟩
    exact global_at rows.toLayout m hc orig

end DiagonalTallyCellReports.ReportDirectory

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM Packing FiniteEvaluator BorderVNP.Cube DiagonalTallyAllocation DiagonalTallyCellReports
open ReportDirectory TeamContraction.JointHeader DiagonalResidueRAM Crossing Packing.Inherited Packing.CellAddresses CellSparse
open RoutingISA.Evaluator

variable (t : Layout) {w team frame offsets control live ports bundles b : ℕ}
variable (owner : Fin bundles → Fin t.cube.cells) (source : Fin bundles → ReportBundle)
variable (counts : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {mem : Memory w}

local notation "r" => reportLayout t.before t.after frame control t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation "d" => t.bundleLayout frame control bundles
local notation "rows" => t.controlRows team frame offsets control live ports
local notation "H" => t.openInputs team frame offsets control live ports bundles b owner (ReportBundle.header ∘ source)
local notation "host" => OpenSuffix.hostImage frame (readings mem)
local notation "cs" => directoryCells d rows r owner source (grouped d owner source host) counts

/-- Recover the complete owned roster and every supplied width from the
actual control return on which the next report traversal begins. -/
theorem Layout.signedReport_owned_inputs (ready : OpenSuffix.Ready H (pub 0).val (readings mem) w)
    (base : (pub 0).val=frame) (ret : Returns SignedPrep.controls pub mac s mem) :
    (∀ r₀∈cs, readings ret.val.2.2 (offsets+2*t.cube.cables+r₀.number)=r₀.supplied) ∧
    ∀ c<t.cube.cells, readings ret.val.2.2 (t.cube.hostDirectory+2*c)=team →
      ∃ r₀∈cs,r₀.number=c := by
  have image := (OpenSuffix.control_return_facts H ready ret).2.2.2
  change readings ret.val.2.2=(rows).published (grouped d owner source (OpenSuffix.hostImage (pub 0).val (readings mem))) at image
  rw [base] at image
  rw [image]
  exact directoryCells_published_inputs d rows r owner source _ counts ready.controls

section Returned

open GeometryAdvice Packing.RoutingOutputs FragmentRows
variable {fresh profile gates outputs bitWidth descriptorColumn : ℕ}
local notation3 (prettyPrint := false) "head₀" => readings pub 0
local notation3 (prettyPrint := false) "origin₀" => Allocation.dest fresh profile gates outputs bitWidth
local notation3 (prettyPrint := false) "tables₀" => bases origin₀ t.cube.cables t.cube.cells bundles
local notation3 (prettyPrint := false) "ctl₀" => controlsBase origin₀ t.cube.cables t.cube.cells bundles ports
local notation3 (prettyPrint := false) "layout₀" => reportLayout t.before t.after head₀ ctl₀ t.p.parameters
  t.p.siteWidth t.p.bodyCap t.cube.stop
local notation3 (prettyPrint := false) "bundle₀" => t.bundleLayout head₀ ctl₀ bundles
local notation3 (prettyPrint := false) "rows₀" => t.controlRows team head₀ (tables₀).ends ctl₀ (tables₀).livePairs ports
local notation3 (prettyPrint := false) "prog₀" => t.openInputs team head₀ (tables₀).ends ctl₀ (tables₀).livePairs ports
  bundles b owner (ReportBundle.header ∘ source)
local notation3 (prettyPrint := false) "cs₀" => directoryCells bundle₀ rows₀ layout₀ owner source
  (grouped bundle₀ owner source (OpenSuffix.hostImage head₀ (readings mem))) counts

/-- Source geometry of an arbitrary returned report run following this
actual control return. The real owned directory supplies both the complete
roster and its widths before any report digits are consumed. -/
theorem Layout.signedReport_task_geometry (ready : OpenSuffix.Ready prog₀ head₀ (readings mem) w)
    (opened : Returns SignedPrep.controls pub mac s mem) {banks : CellBanks.Layout} {q : ReportCursor} {description : ℕ}
    (alloc : ReportAllocation t.before t.after banks layout₀ cs₀ q)
    (seed : PreparedReportInput pub opened.val.2.2 cs₀ q description)
    (report : Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    (start : head₀+112 ≤ fresh) (cap : t.cube.cells ≤ t.p.report.cells)
    (total : t.cube.cables*3+(RoutingOutputs.count t.cube.cables t.cube.cells bundles ports+
      ((t.cube.cells+(bundles+t.cube.cells))+(37+(descriptorColumn+2*t.p.padded)))) ≤ outputs)
    (cube : t.cube.header.header=Allocation.stop fresh profile gates outputs bitWidth w)
    (sorted : t.p.sorted=ctl₀+37+descriptorColumn)
    (ranks : (GeometryDirectories.mk t.p.sorted t.p.padded t.p.stops t.p.bundlePayload t.p.bundleInverse).MarkerBounds
      t.cube.cells (readings opened.val.2.2))
    (bank : banks.bankStart=t.cube.cellBank) (stride : banks.stride=t.cube.cellStride) :
    t.SparsePlacement head₀ ctl₀ ∧ TaskSourceGeometry t head₀ (tables₀).ends ctl₀ (readings report.val.2.2) (some team) := by
  obtain ⟨supply,roster⟩ := t.signedReport_owned_inputs owner source counts ready rfl opened
  obtain ⟨tape,rfl⟩ := (reportReturnEquiv seed mac opened.val.2.1).surjective report
  exact reportReturn_task_geometry_owned alloc seed mac opened.val.2.1 tape start cap total cube sorted ranks rfl bank
    stride supply team roster

end Returned
end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalWriterProfileClock
section
/-! # The two front windows of a team's paid writer on its calibrated route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical TeamContraction ScheduleClock

/-- Use the paid writer at the paired placement/directory scan's own
registers and RAM, including the four native words in its clock. -/
theorem HeaderWriterReceipt.scheduleAt
    {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {R w : ℕ}
    {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
    {pins : Pins.Layout} {f : BroadcastFrame} {pub : Arg → Word w} {mac lib : TeamOpcode.Macros w 8}
    {s s' : Bank w} {m m' : Memory w} {frame : ℕ}
    (receipt : HeaderWriterReceipt ar D pp lp owner decl group pins f pub mac s m)
    (installed : mac=lib) (returned : (s,m)=(s',m')) (base : (pub 0).val=frame) :
    PublicSchedule ar D pp lp owner decl group pins pub lib s' m'
      (rawScheduleTicks ar frame f.dst decl.1.val R (D.directory pp lp).length (readings m')) True := by
  cases installed
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj returned
  subst frame
  exact receipt.done.publicSchedule receipt.cost

end RoutingISA.Evaluator.SignedPrep

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open RoutingISA.CompactMachine ProcessorSlots BorderVNP.Cube Physical Tally PackedHistoryCircuit LocalRow
open Cube.MeanChoice Cube.LabelIndex Crossing RoutingISA.Evaluator.ScheduleClock TeamScales Finset

/-- The two front windows after calibrating the header, route rows and writer
on a joint prefix. The remaining measurements are the startup geometry and its
own directory scan; their output state fixes the subsequent group schedule. -/
def ProcessorSlots.BootedPinStart.ProfileClock {R r t d link inner n w : ℕ} {Edge : Type}
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w}
    {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses} {pin : Fin d → Bool}
    {ext : Exterior R r link → Bool} {ar : CubeArena.Layout}
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (B : ∀ u, BootedPinStart SparseExterior.driver G pub reg args pin ext u)
    (a : PinStart.JointPrefix id (fun k => (B k).start)) (u : Fin (R+1))
    (header count geometry scanTicks : ℕ) (published : Bank w × Memory w) (budget : PhaseCharges) : Prop :=
  let mac := install SparseExterior.driver n (B u).start.routines
  let f := G.transferFrame u (args u).header (args u).dst
  let fields := G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase
  let v := PinStart.visits id (fun k => (B k).start) (a u)
  ∀ (runs : (Fin (B u).start.guessWidth → Bool) ≃ Returns (withStartup pinGeometry) (pub u) mac (reg u)
      (processorMemory fields w))
    (scan : Returns (.seq PrivatePlacement.program Packing.Directory.ISA.program) (pub u) mac
      (runs (a u).1).val.2.1 (runs (a u).1).val.2.2),
    (args u).header=header → w≤count → count≤r →
    (∀ g,(runs g).val.1.flatMap TeamRAM.Event.choices=List.ofFn g) →
    traceCost (runs (a u).1).val.1≤jointBudget count w+f.readTicks+2+
      (pinSetup.slots+17*(f.processors*f.literal)+1)+geometry →
    scan.val.2=published → traceCost scan.val.1 ≤ scanTicks →
    (B u).used+traceCost ((B u).pins (a u).1).val.1+traceCost v.profile.val.1+traceCost v.routing.val.1 ≤
      budget.core+budget.before


section Returned

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {ar : CubeArena.Layout}
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (B : ∀ u, BootedPinStart SparseExterior.driver G pub reg args pin ext u)
    (a : PinStart.JointPrefix id (fun i => (B i).start)) (u : Fin (R+1))
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {frame : ℕ} {wire : WireLayout (R+1) r link}
    {header : ℕ} {label : Fin ar.cells → Label (ar.n+1) ar.header.d} {recv : Fin (D.directory pp lp).length → Fin ar.cells}
    {decl : LengthDeclaration ar.n ar.header.d} {α ξ : ℝ}
local notation3 (prettyPrint := false) "entries" => D.directory pp lp
local notation3 (prettyPrint := false) "amount" => fun i : Fin (entries).length => (entries)[i.val].width
local notation3 (prettyPrint := false) "group" => fun j : Fin ar.header.d => TeamNative.owner R
  (declarationWeight ar.header.blocks ar.b ar.K ar.h decl label recv amount) j.val
local notation3 (prettyPrint := false) "owner" => fun c : ℕ => if h:c<ar.cells then (group) (label ⟨c,h⟩ decl.1) else 0
local notation3 (prettyPrint := false) "row" => RouteRecords.combinedRow entries owner ar.header.blocks ar.K ar.h decl group
local notation3 (prettyPrint := false) "table" => ar.table frame ((entries).length+ar.header.d.choose 2)
local notation3 (prettyPrint := false) "visit(" i ")" => PinStart.visits id (fun j => (B j).start) (a i)

/-- The admitted load and a real local writer pay the two initial phases on
any calibrated layout for the physical memory of the entire tuple. -/
theorem ProcessorSlots.BootedPinStart.profileClock_of_writer
    {guess : Fin (R+1) → ℕ → Bool}
    (ready : SharedRoutePrepared G pin ext wire D pp lp owner ar.cellBank ar.cellStride table row pub
      (fun i => (visit(i)).profile.val.2.2) (fun i => (args i).dst) (fun i => (args i).ibase)
      (fun i => (args i).hbase) (fun i => (args i).starbase) guess)
    (same : wire.header=header) (linkFit : link=TeamScales.link ξ (R+1) n)
    (admitted : declarationCapacity R (exterior ξ r n) ar.header.blocks ar.b ar.K ar.h decl label recv amount)
    (hosts : ∀ i,(recv i).val=(entries)[i.val].cell) (pr : D.processors=r) (lit : D.literal=G.program.length+t)
    (literalRoom : D.literal≤TeamScales.literal α n)
    (pos : 0<D.processors) (fieldsPos : 0<D.fields) (two : D.fields≤2) (block : 0<D.block)
    {pins : Pins.Layout} {lib : TeamOpcode.Macros w 8} {published : Bank w × Memory w}
    (W : SignedPrep.HeaderWriterReceipt ar D pp lp owner decl group pins (G.transferFrame u header (args u).dst)
      (pub u) lib published.1 published.2)
    (installed : lib=install SparseExterior.driver n (B u).start.routines)
    (budget : PhaseCharges) (count geometry : ℕ) (bound : CoreAt α ξ n)
    (coreRoom : 2048*(exterior ξ r n+(R+1+1)^3+(table).count+r+1)≤budget.core)
    (beforeRoom : geometry+beforeDirectory (R+1) D.sites D.entries+
      rawScheduleTicks ar frame (args u).dst decl.1.val R (entries).length (readings published.2)≤budget.before) :
    BootedPinStart.ProfileClock (ar:=ar) id B a u header count geometry (deliveryScanTicks D.entries (R+1) D.sites)
      published budget := by
  dsimp only [BootedPinStart.ProfileClock]
  intro runs scan hdr wc cr words runCost scanState scanCost
  have load (v : Fin (R+1)) :
      (∑ i ∈ range (table).count, endpointWidth ((row) i) v.val) ≤
        3*r*(TeamScales.literal α n)+exterior ξ r n/256 := by
    calc
      _ ≤ 3*D.processors*D.literal+exterior ξ r n/256 := admitted.row_endpoints D pp lp label recv hosts pos fieldsPos two block v
      _ ≤ 3*D.processors*(TeamScales.literal α n)+exterior ξ r n/256 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ literalRoom) _
      _ = _ := by rw [pr]
  have paid := W.scheduleAt installed scanState.symm (show (pub u 0).val=frame from ready.base u)
  exact BootedPinStart.early_on_joint_prefix id B a u bound ready runs words geometry count D.sites runCost
    scan scanCost _ _ paid (hdr.trans same.symm) ready.teams linkFit (lit.symm.trans_le literalRoom)
    wc cr load budget coreRoom (by rw [congrArg Prod.snd scanState]; exact beforeRoom)

end Returned

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedHostReportBody
section
/-! # Report-bound original verifier bytes after the selected host scatter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM RoutingISA.Evaluator FiniteEvaluator DiagonalTallyCellReports CellSparse.Packet.Source
open private ReportAllocation.unique_number from OAI.Fused.W0105

/-- A genuine report source on the emitted host image gives the original
verifier bytes at the same address in every returning signed report. Bounds
come from the complete native report's actual site intervals. -/
theorem Layout.host_to_report_body (a : Layout) {w description ctl : ℕ} {pub : Arg → Word w} {entry : Memory w}
    {reg : Bank w} {mac : TeamOpcode.Macros w 8} (H : OpenSuffix.Inputs)
    (ready : OpenSuffix.Ready H (pub 0).val (readings entry) w)
    (placed : OpenSuffix.Placement H a.cube a.before (pub 0).val (readings entry))
    (first : (pub 0).val+112≤a.cube.header.header) (opened : Returns OpenSuffix.code pub mac reg entry)
    {axis : Fin (a.cube.n+1)} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter (pub 0).val ctl axis) l cs q)
    (seed : PreparedReportInput pub opened.val.2.2 cs q description)
    (run : Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    (intervals : SiteIntervals cs description a.cube.cellStride)
    (i : Fin cs.length) (b : ReportBundle) (existsIn : b∈cs[i.val].bundles)
    (full : b.delivered l description (OpenSuffix.hostImage (pub 0).val (readings entry)))
    (room : b.SiteRoom l w description) :
    Delivered (description:=description) (readings run.val.2.2) b.header.siteSlot l.fieldWidth b.factors := by
  have hr := List.getElem_mem (l:=cs) i.isLt
  let c : Fin a.cube.cells := ⟨cs[i.val].number,alloc.bankNumber _ hr⟩
  let bank := a.cube.cellBank+c.val*a.cube.cellStride
  let start := b.header.siteSlot-bank
  obtain ⟨lower,upper⟩ := intervals _ hr b existsIn
  have base : cs[i.val].external=bank := (alloc.receiving _ hr).1
  rw [base] at lower upper
  have address : bank+start=b.header.siteSlot := by dsimp only [start]; omega
  have inBank : start+description≤a.cube.cellStride := by omega
  have original := (siteWithTally_read _ _ _ _ _ _ room.body room.descriptionRoom full).1
  have received : Delivered (description:=description) (readings opened.val.2.2) (bank+start) l.fieldWidth b.factors := by
    intro bit used
    let pos : Fin a.cube.cellStride := ⟨start+bit.val,by have := bit.isLt; omega⟩
    have kept := a.opened_host_word H ready placed first opened c pos
    change readings opened.val.2.2 (bank+(start+bit.val))=OpenSuffix.hostImage (pub 0).val (readings entry) (bank+(start+bit.val)) at kept
    rw [←Nat.add_assoc] at kept
    rw [kept,address]
    exact original bit used
  have tails (row : ReportCell l) (member : row∈cs) (same : row.number=c.val) : row.supplied+row.tailWidth≤ start := by
    have eqn : row=cs[i.val] := ReportAllocation.unique_number alloc member hr same
    rw [eqn]
    omega
  have kept := returned_opaque alloc seed run c start l.fieldWidth b.factors inBank tails received
  change Delivered (description:=description) (readings run.val.2.2) (bank+start) l.fieldWidth b.factors at kept
  rwa [address] at kept

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryTerminalFeeds
section
/-! # The terminal packet from the installed site program and genuine physical address fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.Terminal

open Crossing Shortening Shortening.PublicCapacity Packing Packing.Inherited FrozenTape
open CellSparse Packet CellAddressCircuit CellAddressPhysical CellAddresses VPVNP.VerifierNetwork ParseBatchSort
open PackedHistoryCircuit.Retained

variable {s : Shape} {n C d k w t : ℕ} {Z H R B E Orig : Type}
variable [Fintype Z] [Fintype H] [Fintype R] [Fintype B] [Fintype E]
variable (F : Fields s.sites s.edges n C d k w Z) (occupied : Fin s.edges → Z) (portUsed : Fin n → Bool)
variable (boxes : Fin s.sites → List (Source.Box Orig))
variable (old : Frame (Z ⊕ H) (Pins R B t)) (fields : Frame (Z ⊕ H) (E × Fin w)) (valid : Z)

/-- Use the chronological, already post-sewn program together with the
absolute final bindings and the physical cell, bit, and box prefix scans. -/
noncomputable def feeds : Feeds (Z ⊕ H) R B (FinalTies.Row s.edges n)
    (FinalTies.Row s.edges n × Fin 9 × Fin w) E s.sites t d k w where
  history := old
  binding := lift (FinalTies.terminalTape F occupied portUsed)
  table := lift ((TerminalTable.bank F boxes).select fun z => TerminalTable.pin z.1 z.2)
  field := fields
  valid := .inl valid

local notation3 "f₀" => feeds F occupied portUsed boxes old fields valid
variable (z : Z → Bool) (h : H → Bool) (cp : 0<C)
local notation3 "x₀" => Sum.elim z h

/-- The three per-site numerical table assumptions of the packet reducer are
actual physical cell, bit and stable box scans. -/
theorem table_values (room : ∀ c, (BankBoxOrdinal.table (fun j => (TerminalTable.cell F cp z j).val) boxes c).length < 2^w) :
    (∀ i, value (fun j => (f₀).table.eval x₀ (i,.inl j)) = (TerminalTable.cell F cp z i).val) ∧
    (∀ i b, value (fun j => (f₀).table.eval x₀ (i,.inr (b,j))) =
      (if b then TerminalTable.boxStart F boxes cp z else TerminalTable.bitStart F z) i) := by
  constructor
  · intro i
    simp only [feeds,lift_eval,Frame.select_eval]
    exact TerminalTable.bank_cell F boxes cp z i
  · intro i b
    cases b
    · simp only [feeds,lift_eval,Frame.select_eval,Bool.false_eq_true,ite_false]
      exact TerminalTable.bank_bits F boxes z i
    · simp only [feeds,lift_eval,Frame.select_eval,ite_true]
      exact TerminalTable.bank_boxes F boxes cp z room i

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (rows : Rows s N) (ports : P ↪ Fin n) (cell : N.Site → Fin C) (state : N.Site → Site)
variable (rep : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F z)
variable (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)

include rep sizeFit in
/-- The true, emitted absolute final incidence tape realizes the entire
site-local binding list of the same sorted network directory. -/
theorem bindings (incoming : ∀ v, (state v).incoming=Inherited.incoming N v) (one : 1<2^w)
    (live : ∀ i, z (occupied i)=true ↔ i∈Set.range rows.edge)
    (used : ∀ i, portUsed i=true ↔ i∈Set.range ports) (ordinal : ∀ i, (F.sites i).val=i.val) :
    (FinalTies.tieSchema s.edges n w).Section ((f₀).binding.eval x₀) (rows.site.trans Fin.valEmbedding)
      (FinalCell.binding N (fun v => (cell v).val) rows.site rows.edge ports state) := by
  have eqn : (f₀).binding.eval x₀ = (FinalTies.terminalTape F occupied portUsed).eval z :=
    funext fun j => lift_eval _ _ _ j
  rw [eqn]
  exact FinalTies.terminal_bindings F occupied portUsed N rows ports cell state z rep sizeFit incoming one live used ordinal

include rep sizeFit in
/-- On every actual host the computed two offsets are precisely those used by
the semantic final directory, including the relabeling of inherited box IDs. -/
theorem starts (fs : Orig → List Factor)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots rows.site (fun v => (state v).boxes) i)
    :
    (∀ v, TerminalTable.bitStart F z (rows.site v) =
      siteBase N (fun v => (cell v).val) (cell v).val rows.site (fun v => (state v).size) ⟨v,rfl⟩) ∧
    (∀ v, TerminalTable.boxStart F boxes cp z (rows.site v) =
      FinalCell.firstBox rows.site (fun j => (TerminalTable.cell F cp z j).val) state v) := by
  have same i : (boxes i).length = (FinalCell.slots rows.site (fun v => (state v).boxes) i).length :=
    (List.length_map ..).symm.trans (congrArg List.length (resolved i))
  exact ⟨TerminalTable.bitStart_live F N cell rows.site rows.edge ports state rep sizeFit,fun v => by
    simp only [TerminalTable.boxStart,FinalCell.firstBox,same]⟩

end CellPacketGeometry.History.Native.Terminal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometrySignedReports
section
/-! # The signed private packet's genuine count slots on the terminal network -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.SignedFields

open Crossing Packing Packing.Inherited FrozenTape CellSparse Packet CellAddresses CellAddressPhysical
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork FinalReports DiagonalTallyCellReports
open PackedHistoryCircuit.Retained
open private zero_value from OAI.Fused.B0349x0

variable {a m n C k w d entries cap t q : ℕ} {σ H R B U V : Type} [Fintype σ] [Fintype H]
variable (F : Fields a m n C d k w σ) (boxes : Fin a → List (Source.Box (Fin entries))) (entry : Fin entries → Fin a)
variable (arena stride gap desc g digits : ℕ)

/-- Expose the signed real and spare report fields and all genuine original
pointers on the same two-bus input as the final site programs. -/
noncomputable def liveFrame : Frame (σ ⊕ H) (Spare.Field C g digits (Fin entries) × Fin w) :=
  lift (frame F boxes entry arena stride gap desc g digits)

@[simp] theorem liveFrame_size :
    (liveFrame (H := H) F boxes entry arena stride gap desc g digits).size =
      (frame F boxes entry arena stride gap desc g digits).size := by simp [liveFrame]

variable (x : σ → Bool) (h : H → Bool)

theorem liveFrame_eval (p : Spare.Field C g digits (Fin entries)) (j : Fin w) :
    (liveFrame F boxes entry arena stride gap desc g digits).eval (Sum.elim x h) (p,j) =
      (frame F boxes entry arena stride gap desc g digits).eval x (p,j) := lift_eval ..

variable (S : Schema R B) (L : Schema U V) (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ u, (L.tags u).length≤cap)
variable (y : Pins R B t → Bool) (z : Pins U V q → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
local notation3 "A₀" => fun (p : Spare.Field C g digits (Fin entries)) =>
  value (fun j => (liveFrame F boxes entry arena stride gap desc g digits).eval (Sum.elim x h) (p,j))
local notation3 (prettyPrint := false) "G₀" => directory S L boxes sh lh Spare.priv Spare.reports A₀ y z cells off box

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin C)
variable (state : N.Site → Site) (sid : N.Site ↪ Fin a) (edges : N.Edge ↪ Fin m) (ports : P ↪ Fin n)
variable (physical : Represents N cell (fun v => (state v).size) sid edges ports F x)
variable (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c<2^w)

include physical sizeFit in
/-- Exact physical count bank of the directory that the signed field-plus-pointer
frame supplies to the site-ordered packet compiler. -/
theorem directory_real (c : Fin C) (room : guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+
    suppliedSize N cell c+g*digits≤2^w) :
    (G₀).privateWires c.castSucc = FinalCell.privateBits N (fun v => (cell v).val) state c.val ∧
      (G₀).reports c.castSucc = countFields (FinalCell.countBase N (fun v => (cell v).val) state c.val) g digits := by
  have args : (A₀) = fun p => value (fun j =>
      (Spare.fields (g := g) (digits := digits) (CellAddressViews.frame F) (pointers F boxes entry arena stride gap desc)).eval x (p,j)) := by
    funext p
    simp only [liveFrame_eval,frame_eval]
  rw [args]
  exact Spare.emitted_real S L boxes sh lh y z cells off box N cell state sid edges ports F x physical sizeFit _ c room

/-- The skipped cell adds exactly one shared false word and an empty report list. -/
theorem directory_spare : (G₀).privateWires (Fin.last C)=0 ∧ (G₀).reports (Fin.last C)=[] := by
  obtain ⟨hp,hr⟩ := Spare.directory_spare S L boxes sh lh y z cells off box (A₀)
  rw [hp]
  refine ⟨?_,hr⟩
  simp only [liveFrame_eval,frame,Frame.subst_eval,Spare.fields_eval,Sum.elim_inl,Option.elim_none]
  exact zero_value

end CellPacketGeometry.History.Native.SignedFields

end BorderVNP
end Computability
end OAI
end
