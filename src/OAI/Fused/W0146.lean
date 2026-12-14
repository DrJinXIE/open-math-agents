-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0135
import OAI.Fused.W0054
import OAI.Fused.W0137
import Mathlib.Data.List.NodupEquivFin
import OAI.Fused.W0094
import OAI.Fused.B0374x0
import OAI.Fused.W0105
import OAI.Fused.B0363x0
import OAI.Fused.B0376x0
import OAI.Fused.W0084
import OAI.Fused.W0055
import OAI.Fused.W0048
import OAI.Fused.W0076
import OAI.Fused.W0068
import OAI.Fused.W0067a

-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveReportMap
section
/-! # The native received report rows are independent of the original private choices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

/-- Transport assignments between two received directories that agree after
erasing the proposed digits. The actual list of report rows is kept literally. -/
def sameReportAssignments {l : ReportLayout} {cs ds : List (ReportCell l)}
    (same : eraseReportBits cs=eraseReportBits ds) : ReportAssignments cs ≃ ReportAssignments ds where
  toFun x := ⟨x.val,x.property.trans same⟩
  invFun x := ⟨x.val,x.property.trans same.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

end DiagonalTallyCellReports

namespace Cube.Physical.NativeAssignments.ReceivedRows

open VPVNP.BurstRAM Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs
open RoutingISA RoutingISA.Evaluator DiagonalTallyCellReports DiagonalResidueRAM

variable {D C ns ne np n d blocks b h K s T w : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} {layout : Fin T → ReportLayout} (R : ReceivedRows layout C)
    (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (bottom : Fin C → List Bundle) (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)
    (physical : ∀ u,List (ReportCell (layout u))) (same : ∀ u,eraseReportBits (physical u)=eraseReportBits (R.cells u))

local notation3 "ss" => R.assigned N cell siteID edgeID portID state owners slot ports owner bottom q raw

/-- The reports indexed by the physical preparation and the reports indexed
by the original core have exactly the same rows, even on a failed original
core and on every malformed report. -/
noncomputable def physicalReportEquiv :
    ((u : Fin T) → ReportAssignments (physical u)) ≃ NativeReports ss :=
  Equiv.piCongrRight fun u => sameReportAssignments ((same u).trans (congrArg eraseReportBits
    (R.assigned_report N cell siteID edgeID portID state owners slot ports owner bottom q raw u)).symm)

local notation3 "E" => R.physicalReportEquiv N cell siteID edgeID portID state owners slot ports owner bottom q raw physical same

/-- Both directions keep every proposed physical byte and its immutable cell
header at the same team and native ordinal. -/
theorem physicalReportEquiv_rows (r : (u : Fin T) → ReportAssignments (physical u)) (u : Fin T) :
    ((E r) u).val=(r u).val := rfl

theorem physicalReportEquiv_symm_rows (r : NativeReports ss) (u : Fin T) :
    (((E).symm r) u).val=(r u).val := rfl

/-- Read the chronological physical report choices and the resulting cell
images on an arbitrary original-core-indexed assignment through the actual
native report-return bijection. -/
theorem physicalReportEquiv_return (u : Fin T) {pub : Arg → Word w} {mem : Memory w} {cursor : ReportCursor} {description : ℕ}
    (seed : PreparedReportInput pub mem (physical u) cursor description)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (r : NativeReports ss) :
    let z := assignedReportReturnEquiv seed mac reg ((E).symm r u)
    TraceOK z.val.1 (reportBits (r u).val) z.val.1.length ∧
      readings z.val.2.2=Function.update (cellImages (r u).val cursor (readings mem))
        ((layout u).frame+35) (cellOperands (r u).val cursor).length :=
  assignedReportReturnEquiv_spec seed mac reg ((E).symm r u)

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSourceReceivedRows
section
/-! # Global cell order of the report rows fixed by a routed cube -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open Cube.Physical.NativeAssignments

variable {C T J : ℕ} (layout : Fin T → ReportLayout) (home : Fin J → Fin C)
    (payload : Fin J → ReportBundle) (team : Fin C → Fin T) (who : ℕ → ℕ)
    (assigned : ∀ c : Fin C,who c.val=(team c).val) (bank supply privateWidth : ℕ → ℕ)
    (digits : ∀ u : Fin T, ℕ → Fin (layout u).gadgets → Fin (layout u).countWidth → Bool)

private abbrev owned (u : Fin T) := (List.range C).filter fun c => decide (who c=u.val)

private def ownedMembership (u : Fin T) :
    {j : ℕ // j ∈ owned (C:=C) who u} ≃ {c : Fin C // team c=u} where
  toFun j := by
    have h := List.mem_filter.mp j.property
    let c : Fin C := ⟨j.val,List.mem_range.mp h.1⟩
    exact ⟨c,Fin.ext ((assigned c).symm.trans (of_decide_eq_true h.2))⟩
  invFun c := ⟨c.val.val,List.mem_filter.mpr ⟨List.mem_range.mpr c.val.isLt,
    decide_eq_true ((assigned c.val).trans (congrArg Fin.val c.property))⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

local notation3 (prettyPrint := false) "issued(" u ")" => sourceCells (layout u) home payload (Fin.val u) who bank supply privateWidth (digits u)

private noncomputable def sourceLocalOrder (u : Fin T) :
    Fin (issued(u)).length ≃ {c : Fin C // team c=u} :=
  (finCongr (List.length_map _)).trans ((List.Nodup.getEquiv (owned (C:=C) who u) (List.Nodup.filter _ List.nodup_range)).trans
    (ownedMembership team who assigned u))

/-- A fixed filtered report directory already indexes every cell exactly once,
in its selected owner's original ordinal order. The equivalence also covers
empty teams and cells containing zero bundles. -/
noncomputable def receivedSourceRows : ReceivedRows layout C where
  cells u := issued(u)
  order := (Equiv.sigmaCongrRight (sourceLocalOrder layout home payload team who assigned bank supply privateWidth digits)).trans
    (Equiv.sigmaFiberEquiv team)
  number u i := by
    change ((issued(u)).get i).number = (sourceLocalOrder layout home payload team who assigned bank supply privateWidth digits u i).val.val
    let f := sourceCell (layout u) home payload bank supply privateWidth (digits u)
    have bound : i.val < ((owned (C := C) who u).map f).length := i.isLt
    exact congrArg ReportCell.number (List.getElem_map f (l := owned (C := C) who u) (h := bound))

/-- The owner computed from the selected cube coordinates agrees with the
team indexing each of these globally numbered source rows. -/
theorem receivedSourceRows_owner (u : Fin T)
    (i : Fin ((receivedSourceRows layout home payload team who assigned bank supply privateWidth digits).cells u).length) :
    team ((receivedSourceRows layout home payload team who assigned bank supply privateWidth digits).order ⟨u,i⟩)=u :=
  (sourceLocalOrder layout home payload team who assigned bank supply privateWidth digits u i).property

end DiagonalTallyCellReports.ReportDirectory

namespace RoutingISA.Evaluator.SignedPrep

open Crossing CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments
open DiagonalTallyCellReports ReportDirectory

variable {D R bundles : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (ar : CubeArena.Layout) (N : Network D P bits) (cell : N.Site → Fin ar.cells)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (slot : LiveBit N cell ↪ Slot ar.n ar.header.d ar.header.blocks (ar.h*ar.b))
    (label : Fin ar.cells → Label (ar.n+1) ar.header.d)
    (charts : Fin (R+1) → ReportLayout) (home : Fin bundles → Fin ar.cells) (bodies : Fin bundles → ReportBundle)
    (supplied wires : ℕ → ℕ) (q : Routed (b := ar.b) (s := ar.s) owners)

/-- The seeded cube's report directory, before any private bank, per-cell
report or global subtotal is sampled. Its team rows are exactly those
decoded by the actual routed preparation equivalence. -/
noncomputable def routedReceivedRows : ReceivedRows charts ar.cells :=
  receivedSourceRows charts home bodies (fun c => owners q.1 (label c (chosen ar.b ar.s q.1)))
    (routedOwnerWord ar owners label q) (routedOwnerWord_at ar owners label q)
    (fun c => ar.cellBank+c*ar.cellStride) supplied wires (fun _ _ _ _ => false)

omit [Fintype P] in
theorem routedReceivedRows_cells (u : Fin (R+1)) :
    (routedReceivedRows ar owners label charts home bodies supplied wires q).cells u =
      (routedSourceReports ar N cell owners slot label charts home bodies supplied wires).cells q u := rfl

/-- Regroup the report returns over all actual teams on this routed selector
as the reports of these very same source cells. -/
def routedReportAssignments :
    (routedSourceReports ar N cell owners slot label charts home bodies supplied wires).actual q ≃
    ((u : Fin (R+1)) → ReportAssignments ((routedReceivedRows ar owners label charts home bodies supplied wires q).cells u)) :=
  Equiv.refl _

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRoutedReportProposals
section
/-! # The report proposal on a routed selection and all its receiving teams -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments
open DiagonalTallyCellReports ReportDirectory

/-- A routed source selection satisfying the endpoint tests, together with its
original report assignment on every team. -/
abbrev SourceReports.Proposals {R : ℕ} {ar : CubeArena.Layout}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    (source : SourceReports ar owners) :=
  (q : Subtype source.pins) × source.actual q.val

variable {D R bundles : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (ar : CubeArena.Layout) (N : Network D P bits) (cell : N.Site → Fin ar.cells)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (slot : LiveBit N cell ↪ Slot ar.n ar.header.d ar.header.blocks (ar.h*ar.b))
    (label : Fin ar.cells → Label (ar.n+1) ar.header.d)
    (charts : Fin (R+1) → ReportLayout) (home : Fin bundles → Fin ar.cells) (bodies : Fin bundles → ReportBundle)
    (supplied wires : ℕ → ℕ)

local notation3 (prettyPrint := false) "dataRows" =>
  routedSourceReports ar N cell owners slot label charts home bodies supplied wires
local notation3 (prettyPrint := false) "received(" z ")" =>
  routedReceivedRows ar owners label charts home bodies supplied wires z
local notation3 (prettyPrint := false) "pinned" =>
  {v : Routed (b:=ar.b) (s:=ar.s) owners // RoutedPins N cell owners slot v}
local notation3 (prettyPrint := false) "ownerRows" =>
  (v : pinned) × ((u : Fin (R+1)) → ReportAssignments ((received(v.val)).cells u))

/-- The original pinned selection and its issued reports are exactly the same
selection with the received assignments on each team's own cell list. -/
def routedReportProposals : (dataRows).Proposals ≃ ownerRows := Equiv.refl _

omit [Fintype P] in
/-- Restoring a receiver's proposal gives the original layout, cells and
assignment at the chosen team. -/
theorem routedReportProposals_key (z : ownerRows) (u : Fin (R+1)) :
    let before := (routedReportProposals ar N cell owners slot label charts home bodies supplied wires).symm z
    (⟨_,_,before.2 u⟩ : (l : ReportLayout) × (cs : List (ReportCell l)) × ReportAssignments cs) =
      ⟨charts u,(received(z.1.val)).cells u,z.2 u⟩ := rfl

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSparseReportOrdinals
section
/-! # The signed receiving-cell roster at the real fragment bucket output -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyAllocation DiagonalTallyCellReports FiniteEvaluator
open TeamContraction.ProcessorSlots FragmentRows TeamContraction BorderVNP.Cube TypedTaskBuilder
open private tape_map from OAI.Fused.B0374x0

/-- Changing the physical layout type or sampling new digits preserves the complete
ordered list of global cell numbers in the received directory. -/
theorem SameReportCells.numbers {l l' : ReportLayout} {cs : List (ReportCell l)} {ds : List (ReportCell l')}
    (h : SameReportCells cs ds) : cs.map ReportCell.number=ds.map ReportCell.number := by
  obtain ⟨rfl,same⟩ := h
  have ids (xs : List (ReportCell l)) : (eraseReportBits xs).map ReportCell.number=xs.map ReportCell.number :=
    tape_map (fun _ => false) _ (fun _ _ => rfl) xs 0
  exact (ids cs).symm.trans ((congrArg (List.map ReportCell.number) same).trans (ids ds))

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    (a : SignedTaskArena.Layout) {team offsets ctl live ports bundles b description : ℕ}
    {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    (V : SignedPrep.Visits id pub mac s m) (owner : Fin bundles → Fin a.cube.cells)
    (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {l : ReportLayout} {q : ReportCursor} {cs : List (ReportCell l)}
local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "H" => a.openInputs team head offsets ctl live ports bundles b owner header
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)
local notation3 (prettyPrint := false) "cols" => a.controlRows team head offsets ctl live ports

/-- The original schedule's owner number remains in the real cell-control row
through report sampling and the stable bucket. No typed task output is used. -/
theorem Visits.owners_at_emission (axis : Fin (a.cube.n+1))
    (room : a.OpenRoom head offsets ctl live ports bundles (2^b) w)
    (position : OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2))
    (ready : OpenSuffix.Ready H head (readings V.owned.val.2.2) w)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter head ctl axis) l cs q)
    {fit : (f).Fits w (readings V.reports.val.2.2)} {cells : a.fragments.cells=(f).cells}
    (e : SparseEmission a f V.reports.val.2.2 fit cells) (ptr : readings V.reports.val.2.2 (head+92)=ctl)
    (who : ℕ → ℕ) (source : ∀ c : Fin a.cube.cells,readings V.owned.val.2.2 (a.cube.hostDirectory+2*c.val)=who c.val) :
    ∀ c : Fin a.cube.cells, (cols).owner (readings e.output) c.val=who c.val := by
  intro c
  let x := a.cube.hostDirectory+2*c.val
  obtain ⟨hh,lab,gw,ow,pair,host,_,_⟩ := a.cube.writer_order
  have lt := c.isLt
  have bankEnd := a.open_table_order.2.1
  have floor := room.primary
  have above := room.controlEnd
  have inside : x<a.cube.cellBank := by dsimp only [x]; omega
  have order := a.sparse_order room.cells
  have cover : (f).control=ctl := ptr
  have cut := e.original x (by rw [cover]; dsimp only [x]; omega) (.inl (inside.trans_le (order.1.trans order.2.1)))
  have frame : l.frame=head := seed.framePointer.symm
  have reports := ScheduleClock.report_return_before_cells seed alloc V.reports (x:=x) inside (by dsimp only [x]; omega)
  have image : readings V.controls.val.2.2=(H).image head (readings V.owned.val.2.2) :=
    ((OpenSuffix.run (H) ready).sound V.controls.property).2
  have clear := a.open_image_low owner header position x inside (by dsimp only [x]; omega)
  exact cut.trans ((congrArg Fin.val reports).trans ((congrFun image x).trans (clear.trans (source c))))

/-- If the original source lists these real cells in increasing global order,
each returned sparse row is the original cell with exactly that local ordinal. -/
theorem emitted_roster_order {label : ReportLayout} {cs : List (ReportCell label)}
    (rows : CellControlRows.Layout) (mem who : ℕ → ℕ) (C u : ℕ)
    (size : rows.cells=C) (processor : rows.team=u)
    (owners : ∀ c : Fin C, rows.owner mem c.val=who c.val)
    (listed : cs.map ReportCell.number=(List.range C).filter (fun c => decide (who c=u))) :
    ∃ roster : rows.before mem C=cs.length,
      ∀ i : Fin (rows.before mem C), (cs.get (Fin.cast roster i)).number=globalCell rows.toLayout mem i.val := by
  let ids := List.ofFn fun i : Fin (rows.before mem C) => globalCell rows.toLayout mem i.val
  have ord : ids=cs.map ReportCell.number := by
    rw [listed]
    have physical := globalCell_prefix rows.toLayout mem rows.cells le_rfl
    rw [size] at physical
    refine physical.trans ?_
    apply List.filter_congr
    intro c hc
    rw [owners ⟨c,List.mem_range.mp hc⟩,processor]
  have roster : rows.before mem C=cs.length := by simpa only [ids,List.length_ofFn,List.length_map] using congrArg List.length ord
  refine ⟨roster,fun i => ?_⟩
  have same := List.getElem_of_eq ord (i:=i.val) (by simpa only [ids,List.length_ofFn] using i.isLt)
  simpa only [ids,List.getElem_ofFn,List.getElem_map,List.get_eq_getElem,Fin.val_cast,Fin.eta] using same.symm


open Cube.Physical Cube.Physical.NativeAssignments DiagonalTallyCellReports.ReportDirectory

/-- The global identifier in the routed received roster equals the task builder's
cell at that compact ordinal. The first cast reindexes the actual scanner's
physical cells and the second one those of the selected source history. -/
theorem routed_emitted_ordinals {R bundles : ℕ} (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (label : Fin ar.cells → Cube.Label (ar.n+1) ar.header.d) (charts : Fin (R+1) → ReportLayout)
    (home : Fin bundles → Fin ar.cells) (bodies : Fin bundles → ReportBundle) (supply wire : ℕ → ℕ)
    (q : Routed (b:=ar.b) (s:=ar.s) owners) (u : Fin (R+1)) (rows : CellControlRows.Layout) (mem : ℕ → ℕ)
    {l : ReportLayout} (cs : List (ReportCell l)) :
    let issued := routedReceivedRows ar owners label charts home bodies supply wire q
    SameReportCells cs (issued.cells u) → rows.cells=ar.cells → rows.team=u.val →
    (∀ c : Fin ar.cells, rows.owner mem c.val=(owners q.1 (label c (chosen ar.b ar.s q.1))).val) →
    ∃ physical : rows.before mem ar.cells=cs.length, ∃ source : cs.length=(issued.cells u).length,
      ∀ i : Fin (rows.before mem ar.cells), (issued.order ⟨u,Fin.cast source (Fin.cast physical i)⟩).val=
        globalCell rows.toLayout mem i.val := by
  intro issued same size processor stored
  let who := routedOwnerWord ar owners label q
  have named : (issued.cells u).map ReportCell.number=(List.range ar.cells).filter (fun c => decide (who c=u.val)) := by
    change (((List.range ar.cells).filter _).map _).map _=_
    simp only [List.map_map,Function.comp_def,sourceCell]
    exact List.map_id _
  have names : ∀ c : Fin ar.cells, rows.owner mem c.val=who c.val :=
    fun c => (stored c).trans (routedOwnerWord_at ar owners label q c).symm
  obtain ⟨roster,pos⟩ := emitted_roster_order rows mem who ar.cells u.val size processor names named
  have len : cs.length=(issued.cells u).length := by simpa only [List.length_map] using congrArg List.length same.numbers
  refine ⟨roster.trans len.symm,len,fun i => ?_⟩
  exact ((issued.number u (Fin.cast roster i)).symm.trans (pos i))

/-- On a genuine physical report and stable fragment return, the received
selector's ordered cells are the actual sparse tasks. Only the original
owner word from the public owned scan is needed to recover their order. -/
theorem Visits.routed_roster_on_emission {R J : ℕ} (u : Fin (R+1)) (axis : Fin (a.cube.n+1))
    (owners : (Packet a.cube.n a.cube.header.d a.cube.header.blocks → Selector a.cube.n a.cube.K a.cube.h) →
      Fin a.cube.header.d → Fin (R+1))
    (label : Fin a.cube.cells → Cube.Label (a.cube.n+1) a.cube.header.d)
    (charts : Fin (R+1) → ReportLayout) (home : Fin J → Fin a.cube.cells) (bodies : Fin J → ReportBundle)
    (supply wire : ℕ → ℕ) (route : Routed (b:=a.cube.b) (s:=a.cube.s) owners)
    (room : a.OpenRoom head offsets ctl live ports bundles (2^b) w)
    (position : OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2))
    (ready : OpenSuffix.Ready H head (readings V.owned.val.2.2) w)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter head ctl axis) l cs q)
    {fit : (f).Fits w (readings V.reports.val.2.2)} {cells : a.fragments.cells=(f).cells}
    (e : SparseEmission a f V.reports.val.2.2 fit cells) (ptr : readings V.reports.val.2.2 (head+92)=ctl)
    (source : ∀ c : Fin a.cube.cells, readings V.owned.val.2.2 (a.cube.hostDirectory+2*c.val)=
      (owners route.1 (label c (chosen a.cube.b a.cube.s route.1))).val)
    (teamIndex : team=u.val) :
    let issued := routedReceivedRows a.cube owners label charts home bodies supply wire route
    let count := (cols).before (readings e.output) a.cube.cells
    SameReportCells cs (issued.cells u) →
    ∃ physical : count=cs.length, ∃ source : cs.length=(issued.cells u).length,
      ∀ i : Fin count, (issued.order ⟨u,Fin.cast source (Fin.cast physical i)⟩).val=
        globalCell (cols).toLayout (readings e.output) i.val := by
  intro issued count same
  let who := routedOwnerWord a.cube owners label route
  have kept := V.owners_at_emission a owner header axis room position ready seed alloc e ptr who
    (fun c => (source c).trans (routedOwnerWord_at a.cube owners label route c).symm)
  exact routed_emitted_ordinals a.cube owners label charts home bodies supply wire route u (cols) (readings e.output)
    cs same rfl teamIndex (fun c => (kept c).trans (routedOwnerWord_at a.cube owners label route c))

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReportEmissionOwners
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Ownership after a fragment emission on a report-only suffix -/

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyAllocation DiagonalTallyCellReports FiniteEvaluator
open TeamContraction.ProcessorSlots FragmentRows TeamContraction BorderVNP.Cube TypedTaskBuilder

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    (a : SignedTaskArena.Layout) {team offsets ctl live ports bundles b description : ℕ}
    (V : ReportsThrough pub mac s m) (owner : Fin bundles → Fin a.cube.cells)
    (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {l : ReportLayout} {q : ReportCursor} {cs : List (ReportCell l)}
local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "H" => a.openInputs team head offsets ctl live ports bundles b owner header
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)
local notation3 (prettyPrint := false) "cols" => a.controlRows team head offsets ctl live ports

/-- The original schedule's owner number remains in the real cell-control row
through report sampling and the stable bucket. No typed task output is used. -/
theorem ReportsThrough.owners_at_emission (axis : Fin (a.cube.n+1))
    (room : a.OpenRoom head offsets ctl live ports bundles (2^b) w)
    (position : OpenSuffix.Placement H a.cube a.before head (readings m))
    (ready : OpenSuffix.Ready H head (readings m) w)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter head ctl axis) l cs q)
    {fit : (f).Fits w (readings V.reports.val.2.2)} {cells : a.fragments.cells=(f).cells}
    (e : SparseEmission a f V.reports.val.2.2 fit cells) (ptr : readings V.reports.val.2.2 (head+92)=ctl)
    (who : ℕ → ℕ) (source : ∀ c : Fin a.cube.cells,readings m (a.cube.hostDirectory+2*c.val)=who c.val) :
    ∀ c : Fin a.cube.cells, (cols).owner (readings e.output) c.val=who c.val := by
  intro c
  let x := a.cube.hostDirectory+2*c.val
  obtain ⟨hh,lab,gw,ow,pair,host,_,_⟩ := a.cube.writer_order
  have lt := c.isLt
  have bankEnd := a.open_table_order.2.1
  have floor := room.primary
  have above := room.controlEnd
  have inside : x<a.cube.cellBank := by dsimp only [x]; omega
  have order := a.sparse_order room.cells
  have cover : (f).control=ctl := ptr
  have cut := e.original x (by rw [cover]; dsimp only [x]; omega) (.inl (inside.trans_le (order.1.trans order.2.1)))
  have frame : l.frame=head := seed.framePointer.symm
  have reports := ScheduleClock.report_return_before_cells seed alloc V.reports (x:=x) inside (by dsimp only [x]; omega)
  have image : readings V.controls.val.2.2=(H).image head (readings m) :=
    ((OpenSuffix.run (H) ready).sound V.controls.property).2
  have clear := a.open_image_low owner header position x inside (by dsimp only [x]; omega)
  exact cut.trans ((congrArg Fin.val reports).trans ((congrFun image x).trans (clear.trans (source c))))

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReceivedOriginalVisits
section
/-! # Original cell numbers are independent of every guessed report bit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open DiagonalTallyCellReports

/-- Recover the physical original-cell occurrence from its semantic row number. -/
theorem SameReportCells.originalVisit {l k : ReportLayout} {cs : List (ReportCell l)} {ds : List (ReportCell k)}
    (same : SameReportCells cs ds) (number : ℕ) (found : ∃ d∈ds, d.number=number) :
    ∃ c∈cs, number=c.number := by
  have stored : number∈ds.map ReportCell.number := List.mem_map.mpr found
  rw [←same.numbers] at stored
  obtain ⟨c,hc,equal⟩ := List.mem_map.mp stored
  exact ⟨c,hc,equal.symm⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalMatchedOriginalBundles
section
/-! # Original deliveries retained by a matching report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Packing.BottomReports DiagonalTallyCellReports DiagonalTallyAllocation

/-- Transfer the delivered original words and their room from the actual
sampled report to matching owner rows, including rows restored from the
packet's cell labels. -/
theorem SameReportCells.originalBundles {C sites w description : ℕ}
    {observed chosen : ReportLayout} {cells : List (ReportCell observed)} {reports : List (ReportCell chosen)}
    {host : Fin sites → Fin C} {header : Fin sites → BundleHeader}
    {payload factors : Fin sites → List CellSparse.Factor} {bits : Fin sites → ℕ → Bool} {ram : ℕ → ℕ}
    (same : SameReportCells cells reports)
    (received : ∀ j, (∃ c∈cells, (host j).val=c.number) →
      (physicalBundle (header j) (payload j) (factors j) (bits j)).delivered observed description ram ∧
      (physicalBundle (header j) (payload j) (factors j) (bits j)).SiteRoom observed w description) :
    ∀ j, (∃ c∈reports, c.number=(host j).val) →
      (physicalBundle (header j) (payload j) (factors j) (fun _ => false)).delivered chosen description ram ∧
      (physicalBundle (header j) (payload j) (factors j) (fun _ => false)).SiteRoom chosen w description := by
  obtain ⟨layout,rows⟩ := same
  subst chosen
  intro j visited
  have actual := (show SameReportCells cells reports from ⟨rfl,rows⟩).originalVisit _ visited
  obtain ⟨word,room⟩ := received j actual
  exact ⟨word,room.body,room.descriptionRoom,room.values,room.marked,room.padding,room.translated⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalScheduledEmissionOwners
section
/-! # Owners on the actual sparse emitter after the public greedy schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyAllocation DiagonalTallyCellReports FiniteEvaluator
open TeamContraction.ProcessorSlots FragmentRows TeamContraction BorderVNP.Cube TypedTaskBuilder
open BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment RoutingISA.LocalRow

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    (a : SignedTaskArena.Layout) {team offsets ctl live ports bundles b description : ℕ}
    {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    (V : SignedPrep.Visits id pub mac s m) (owner : Fin bundles → Fin a.cube.cells)
    (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {l : ReportLayout} {q : ReportCursor} {cs : List (ReportCell l)}
local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "H" => a.openInputs team head offsets ctl live ports bundles b owner header
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)
local notation3 (prettyPrint := false) "cols" => a.controlRows team head offsets ctl live ports


variable {r : ℕ} {A : Type} [Fintype A]
    {decl : LengthDeclaration a.cube.n a.cube.header.d}
    {group : Fin a.cube.header.d → Fin (r+1)}
    (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d)
    (recv : A → Fin a.cube.cells) (incoming : A → ℕ)
local notation3 (prettyPrint := false) "choiceOwners" => greedyOwner r a.cube.b a.cube.s label recv incoming

/-- Pass directly from the actual public schedule and the observed returned
ownership to the original global rows of this particular sparse emitter.
The two scheduler memories enter only through their certified owner words. -/
theorem Visits.scheduledOwners_at_emission
    {family : TeamRows.Returns (Fin (r+1)) a.cube w} {rowBits : Symbols a.cube.header.d → List Bool}
    {assignment : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) choiceOwners}
    (observed : ObservedOwned a.cube decl group family choiceOwners rowBits assignment)
    {prof assigned : ℕ → ℕ}
    (schedule : GroupWeights.ScheduleResult (weightLayout a.cube head decl.1.val) (teamLayout a.cube r) prof assigned)
    (image : GroupWeights.PhysicalImage (weightLayout a.cube head decl.1.val) prof a.cube.header.blocks
      a.cube.b a.cube.K a.cube.h decl label recv incoming)
    (room : a.OpenRoom head offsets ctl live ports bundles (2^b) w)
    (position : OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2))
    (ready : OpenSuffix.Ready H head (readings V.owned.val.2.2) w)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter head ctl decl.1) l cs q)
    {fit : (f).Fits w (readings V.reports.val.2.2)} {cells : a.fragments.cells=(f).cells}
    (e : SparseEmission a f V.reports.val.2.2 fit cells) (ptr : readings V.reports.val.2.2 (head+92)=ctl)
    (source : ∀ c : Fin a.cube.cells, readings V.owned.val.2.2 (a.cube.hostDirectory+2*c.val)=(group (label c decl.1)).val) :
    ∀ c : Fin a.cube.cells, (cols).owner (readings e.output) c.val=ScheduleClock.scheduledCellOwner a.cube decl label assigned c := by
  let who (i : ℕ) := if h : i<a.cube.cells then (group (label ⟨i,h⟩ decl.1)).val else 0
  have real := V.owners_at_emission a owner header decl.1 room position ready seed alloc e ptr who
    (fun c => (source c).trans (by simp only [who,dite_eq_left c.isLt]))
  have legal : passesLengths a.cube.b a.cube.s assignment.1 decl := (passesLengths_iff ..).mpr observed.observed.1.symm
  intro c
  have selected := (greedyOwner_stored schedule assignment.1 legal label recv incoming image (label c decl.1)).trans
    (congrArg (fun h => (h (label c decl.1)).val) observed.allocation)
  have localOwner := real c
  simp only [who,dite_eq_left c.isLt] at localOwner
  exact localOwner.trans selected.symm

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRoutedCallRows
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Reading the routed source row through its actual global call ordinal -/

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM Crossing CellDispatch CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments
open DiagonalTallyCellReports ReportDirectory
open scoped Classical

variable {R J : ℕ} (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (label : Fin ar.cells → Label (ar.n+1) ar.header.d)
    (charts : Fin (R+1) → ReportLayout) (home : Fin J → Fin ar.cells) (bodies : Fin J → ReportBundle)
    (supplied wires : ℕ → ℕ) (q : Routed (b:=ar.b) (s:=ar.s) owners)
local notation3 (prettyPrint := false) "routed" => routedReceivedRows ar owners label charts home bodies supplied wires q
local notation3 (prettyPrint := false) "own" => fun c => owners q.1 (label c (chosen ar.b ar.s q.1))
local notation3 (prettyPrint := false) "bank" => fun c => ar.cellBank+c*ar.cellStride

/-- All fields of an original routed cell are fixed by its actual global
ordinal, including its empty initial report digits and exact per-cell sidecars. -/
theorem routedReceivedRow (u : Fin (R+1)) (i : Fin ((routed).cells u).length) :
    ((routed).cells u).get i =
      sourceCell (charts u) home bodies bank supplied wires (fun _ _ _ => false) ((routed).order ⟨u,i⟩).val := by
  let old := ((routed).cells u).get i
  let src := sourceCell (charts u) home bodies bank supplied wires (fun _ _ _ => false)
  have mem := List.get_mem ((routed).cells u) i
  change old ∈ ((List.range ar.cells).filter fun c => decide (routedOwnerWord ar owners label q c=u.val)).map src at mem
  obtain ⟨n,_,e⟩ := List.mem_map.mp mem
  have key : n=((routed).order ⟨u,i⟩).val :=
    (congrArg ReportCell.number e).trans ((routed).number u i)
  exact e.symm.trans (congrArg src key)

/-- An actual post-builder owner table for the selected cube gives an occupied
dispatch entry for every source row of the native preparing equivalence. -/
theorem routedDispatch {w n : ℕ} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {gen : Fragment IO}
    (S : Fin (R+1) → PositiveTeam id gen n w) (p : ∀ u,(S u).Prefix) (calls : ℕ)
    (table : ∀ u, OwnerTable (S u).pub ((S u).postMemory (p u)) ⟨u.val,calls,ar.cells⟩ (PositiveTeam.ownerWord own))
    (u : Fin (R+1)) (i : Fin ((routed).cells u).length) :
    let c := (routed).order ⟨u,i⟩
    let f := Frame.ofMemory (S u).pub ((S u).postMemory (p u))
    c.val<f.count ∧ readings ((S u).postMemory (p u)) (f.address c.val)=f.team := by
  intro c f
  have owns := receivedSourceRows_owner charts home bodies own (routedOwnerWord ar owners label q)
    (routedOwnerWord_at ar owners label q) bank supplied wires (fun _ _ _ _ => false) u i
  have word := (table u).atRow c.val c.isLt
  rw [PositiveTeam.ownerWord,dite_eq_left c.isLt] at word
  have same : f=⟨u.val,calls,ar.cells⟩ := (table u).frame
  rw [same]
  exact ⟨c.isLt,word.trans (congrArg Fin.val owns)⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRoutedProposalGeometry
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Original cell coordinates of every proposed signed report on the routed word packet -/

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM Crossing CellDispatch CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments
open DiagonalTallyCellReports ReportDirectory
open scoped Classical

variable {R J : ℕ} (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (label : Fin ar.cells → Label (ar.n+1) ar.header.d)
    (charts : Fin (R+1) → ReportLayout) (home : Fin J → Fin ar.cells) (bodies : Fin J → ReportBundle)
    (supplied wires : ℕ → ℕ) (q : Routed (b:=ar.b) (s:=ar.s) owners)
local notation3 (prettyPrint := false) "routed" => routedReceivedRows ar owners label charts home bodies supplied wires q
local notation3 (prettyPrint := false) "own" => fun c => owners q.1 (label c (chosen ar.b ar.s q.1))
local notation3 (prettyPrint := false) "bank" => fun c => ar.cellBank+c*ar.cellStride

/-- Choosing any report count or use-bit tape retains its original global
number, external address and width of the supplied part of that cell. -/
theorem routedProposedCoordinates (u : Fin (R+1)) (rows : ReportAssignments ((routed).cells u))
    (i : Fin ((routed).cells u).length) :
    let r := rows.val.get (Fin.cast rows.length.symm i)
    let c := (routed).order ⟨u,i⟩
    r.number=c.val ∧ r.external=ar.cellBank+c.val*ar.cellStride ∧ r.supplied=supplied c.val := by
  intro r c
  let fields (row : ReportCell (charts u)) := (row.number,row.external,row.supplied)
  have captured := congrArg fields (rows.row_eq i)
  have fixed := congrArg fields (routedReceivedRow ar owners label charts home bodies supplied wires q u i)
  have eq : fields r=(c.val,ar.cellBank+c.val*ar.cellStride,supplied c.val) := captured.trans fixed
  exact ⟨congrArg Prod.fst eq,congrArg (fun x => x.2.1) eq,congrArg (fun x => x.2.2) eq⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEmittedOwnerTable
section
/-! # The real call owner table after the emitted sparse and typed arguments -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyAllocation DiagonalTallyCellReports FiniteEvaluator
open TeamContraction.ProcessorSlots FragmentRows TeamContraction BorderVNP.Cube TypedTaskBuilder
open CellDispatch ScheduleClock

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    (a : SignedTaskArena.Layout) {team offsets ctl live ports bundles b description : ℕ}
    {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    (V : SignedPrep.Visits id pub mac s m) (owner : Fin bundles → Fin a.cube.cells)
    (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {l : ReportLayout} {q : ReportCursor} {cs : List (ReportCell l)}
local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "H" => a.openInputs team head offsets ctl live ports bundles b owner header
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)
local notation3 (prettyPrint := false) "cols" => a.controlRows team head offsets ctl live ports

/-- All global owners selected by the physical scanner survive the genuine fragment, supplemental,
compressed and typed task writers. The intermediate owner table and the produced roster use the
same chronological fragment return for the very same prefix. -/
theorem Visits.ownerTable_after_emission {teams : ℕ} (who : Fin a.cube.cells → Fin teams)
    (axis : Fin (a.cube.n+1))
    (room : a.OpenRoom head offsets ctl live ports bundles (2^b) w)
    (position : OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2))
    (ready : OpenSuffix.Ready H head (readings V.owned.val.2.2) w)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter head ctl axis) l cs q)
    {fit : (f).Fits w (readings V.reports.val.2.2)} {cells : a.fragments.cells=(f).cells}
    (e : SparseEmission a f V.reports.val.2.2 fit cells) (ptr : readings V.reports.val.2.2 (head+92)=ctl)
    (source : ∀ c : Fin a.cube.cells, readings V.owned.val.2.2 (a.cube.hostDirectory+2*c.val)=(who c).val)
    {Site : Type} (placed : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record) :
    let parts := (argumentVisitsEquiv pub mac V.reports.val.2.1 V.reports.val.2.2).symm V.arguments
    e.output=parts.1.val.2.2 → ∀ (packet : SparseCallInput pub parts.2.1.val.2.2),
      ProducedRoster a cols (readings e.output) placed geom extra packet →
      OwnerTable pub (visitsEquiv id pub mac s m V).val.2.2 ⟨team,a.before.limit,a.cube.cells⟩
        (PositiveTeam.ownerWord who) := by
  intro parts banked packet produced
  have observed := V.owners_at_emission a owner header axis room position ready seed alloc e ptr (PositiveTeam.ownerWord who)
    (fun c => (source c).trans (by simp only [PositiveTeam.ownerWord, dite_eq_left c.isLt]))
  rw [banked] at observed produced
  have roster := ownerTable_on_arguments V.arguments (cols) a ctl placed geom extra packet rfl
    produced.fields produced.room produced.span produced.frameLow.1 produced.frameLow.2
    produced.callsHigh.1 produced.callsHigh.2 produced.merge produced.count produced.layout
    produced.globals produced.widths produced.early rfl le_rfl
  rw [visitsEquiv_outState id pub mac V]
  exact ⟨roster.frame,fun i hi => (roster.atRow i hi).trans (observed ⟨i,hi⟩)⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end
