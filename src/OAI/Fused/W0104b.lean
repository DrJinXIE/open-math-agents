-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.BorderVNP.DiagonalOwnedControlReportSetup
import OAI.Fused.W0054
import OAI.Computability.BorderVNP.DiagonalSignedReportSetup
import OAI.Fused.W0090
import OAI.Fused.W0004
import OAI.Fused.W0045

-- SOURCE OAI.Computability.BorderVNP.DiagonalLocalReportSetup
section
/-! # Physical per-team report data on every chronological choice

The owned directory supplies the same cell descriptors on each control return.
The serializer reads the memory left by the report run for the chosen private
rows, so its fitting conditions can use the corresponding native return.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA

/-- Recover the input of the executable report traversal from the physical
allocation, forgetting only the logical native assignments attached to its cells. -/
theorem ReportSetup.preparedInput {l : ReportLayout} {w : ℕ} {pub : Arg → Word w} {m : Memory w}
    {q : ReportCursor} {description : ℕ} {ss : List (AssignedCell l)} (setup : ReportSetup pub m q description ss) :
    PreparedReportInput pub m (ss.map AssignedCell.report) q description :=
  ⟨setup.framePointer,setup.priorZero,by simpa only [List.length_map] using setup.seeded,setup.frameRoom,setup.controlRoom,
    by simpa only [List.length_map] using setup.headersRoom,setup.rawRoom,setup.arena⟩

end DiagonalTallyCellReports

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyCellReports

/-- Install the actual cell list from the owned directory. Every private row
choice runs on the genuine control return and supplies its own post-report
registers and memory to the sparse serializer. -/
noncomputable def LocalReportData.ofReportSetup {l : ReportLayout} {w : ℕ} {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w} (cs : List (ReportCell l))
    (cursor : ReportCursor) (description : ℕ)
    (ss : (d : Returns controls pub mac s m) → List (AssignedCell l))
    (actual : ∀ d, (ss d).map AssignedCell.report=cs)
    (setup : ∀ d, ReportSetup pub d.val.2.2 cursor description (ss d))
    (arguments : ∀ (d : Returns controls pub mac s m) (r : Returns prepareCellReports pub mac d.val.2.1 d.val.2.2),
      ArgumentInput pub mac r.val.2.1 r.val.2.2) : LocalReportData pub mac s m where
  layout := l
  cells := cs
  cursor := cursor
  description := description
  seed d := actual d ▸ (setup d).preparedInput
  argumentsFit d rows := arguments d (assignedReportReturnEquiv (actual d ▸ (setup d).preparedInput) mac d.val.2.1 rows)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedPhysicalReportData
section
/-! # Physical local report rows and the sparse continuation -/

namespace OAI
namespace Computability
namespace BorderVNP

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

/-- The returned controls supply a fitted report scan and the true allocation
before the private report digits or the sparse argument have been chosen. -/
theorem Layout.signedReportPreparation (axis : Fin (t.cube.n+1)) (description : ℕ)
    (ready : OpenSuffix.Ready H (pub 0).val (readings mem) w)
    (place : OpenSuffix.Placement H t.cube t.before frame (readings mem))
    (room : t.OpenRoom frame offsets control live ports bundles (2^b) w)
    (base : (pub 0).val=frame) (ctrlAt : readings mem (frame+92)=control)
    (inputs : readings mem (frame+44)=t.after.descriptors ∧ readings mem (frame+81)=t.cube.stop ∧
      readings mem (frame+95)=t.p.parameters)
    (ctl : ∀ i : Fin 37, readings mem (control+i.val)=t.controls i.val) (frameEnd : frame+112 ≤ control)
    (receive : ∀ c : Fin t.cube.cells, readings mem (offsets+2*t.cube.cables+c.val)+
      (t.p.report.gadgets*t.p.report.countWidth+weightedCopies ((BundleDirectory.sourceRows owner c.val).map source))
        ≤ t.cube.cellStride)
    (supp : ∀ c : Fin t.cube.cells, supplementWords ((BundleDirectory.sourceRows owner c.val).map source) ≤ t.p.report.supplementStride)
    (marks : ∀ j,(source j).positions.length ≤ t.p.report.marked)
    (expanded : (∑ j,(source j).useCount) ≤ t.p.report.uses)
    (delivered : ∀ j,(∃ c∈cs,(owner j).val=c.number) → (source j).delivered r description host ∧
      (source j).SiteRoom r w description)
    (intervals : SiteIntervals cs description t.cube.cellStride)
    (privateFit : ∀ c∈cs,c.privateWires+c.supplied+c.tailWidth<2^w)
    (widthFit : t.p.siteWidth ≤ w) (sourceFit : t.p.siteWidth+t.p.bodyCap<2^w)
    {u v k : ℕ} (endFit : t.endAddress w u v k<2^w)
    : ReportAllocation t.before t.after (t.cube.cellWriter frame control axis) r cs t.after.reportCursor ∧
      ∀ ret : Returns SignedPrep.controls pub mac s mem,
        PreparedReportInput pub ret.val.2.2 cs t.after.reportCursor description := by
  classical
  have alloc := t.signedDirectoryAllocation owner source place room axis counts receive supp marks expanded
  refine ⟨alloc,?_⟩
  intro ret
  obtain ⟨seed,controls⟩ := t.signedReportSeed owner source place room ctrlAt inputs ctl
  have controlBound := room.controlEnd.trans t.open_table_order.1
  have space : t.after.fresh<2^w ∧ t.dim<2^w := by
    unfold Layout.endAddress Layout.entry gateBase Layout.valuation Layout.tallyBits AfterTasks.localBase at endFit
    omega
  have image := (OpenSuffix.control_return_facts H ready ret).2.2.2
  change readings ret.val.2.2=(rows).published (grouped d owner source (OpenSuffix.hostImage (pub 0).val (readings mem))) at image
  rw [base] at image
  exact ReportDirectory.preparedInput_owned (banks:=t.cube.cellWriter frame control axis) (pre:=t.before) (post:=t.after)
    (l:=r) (q:=t.after.reportCursor) d rows owner source host counts (t.signedReportBindings room) base seed
    (room.controls_fit team) controls (by change control+28≤t.cube.cellBank; omega)
    (.inr (by change frame+96≤control; omega)) delivered widthFit space.2 sourceFit space.1
    alloc intervals privateFit image

/-- Construct the genuine per-team report directory immediately after its own
control scans. The original bundles and all received header widths determine
the cell list before any report digits or sparse calls have been sampled. -/
noncomputable def Layout.signedLocalReportData (axis : Fin (t.cube.n+1)) (description : ℕ)
    (ready : OpenSuffix.Ready H (pub 0).val (readings mem) w)
    (place : OpenSuffix.Placement H t.cube t.before frame (readings mem))
    (room : t.OpenRoom frame offsets control live ports bundles (2^b) w)
    (base : (pub 0).val=frame) (ctrlAt : readings mem (frame+92)=control)
    (inputs : readings mem (frame+44)=t.after.descriptors ∧ readings mem (frame+81)=t.cube.stop ∧
      readings mem (frame+95)=t.p.parameters)
    (ctl : ∀ i : Fin 37, readings mem (control+i.val)=t.controls i.val) (frameEnd : frame+112 ≤ control)
    (receive : ∀ c : Fin t.cube.cells, readings mem (offsets+2*t.cube.cables+c.val)+
      (t.p.report.gadgets*t.p.report.countWidth+weightedCopies ((BundleDirectory.sourceRows owner c.val).map source))
        ≤ t.cube.cellStride)
    (supp : ∀ c : Fin t.cube.cells, supplementWords ((BundleDirectory.sourceRows owner c.val).map source) ≤ t.p.report.supplementStride)
    (marks : ∀ j,(source j).positions.length ≤ t.p.report.marked)
    (expanded : (∑ j,(source j).useCount) ≤ t.p.report.uses)
    (delivered : ∀ j,(∃ c∈cs,(owner j).val=c.number) → (source j).delivered r description host ∧
      (source j).SiteRoom r w description)
    (intervals : SiteIntervals cs description t.cube.cellStride)
    (privateFit : ∀ c∈cs,c.privateWires+c.supplied+c.tailWidth<2^w)
    (widthFit : t.p.siteWidth ≤ w) (sourceFit : t.p.siteWidth+t.p.bodyCap<2^w)
    {u v k : ℕ} (endFit : t.endAddress w u v k<2^w)
    (arguments : ∀ (ret : Returns SignedPrep.controls pub mac s mem)
      (report : Returns prepareCellReports pub mac ret.val.2.1 ret.val.2.2),
      Nonempty (SignedPrep.ArgumentInput pub mac report.val.2.1 report.val.2.2)) :
    SignedPrep.LocalReportData pub mac s mem := by
  classical
  have prepared := (t.signedReportPreparation (mac:=mac) (s:=s) owner source counts axis description ready place room base ctrlAt inputs
    ctl frameEnd receive supp marks expanded delivered intervals privateFit widthFit sourceFit endFit).2
  exact ⟨r,cs,t.after.reportCursor,description,prepared,fun ret choices =>
    (arguments ret (assignedReportReturnEquiv (prepared ret) mac ret.val.2.1 choices)).some⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFinalCellRetainedRows
section
/-! # The complete cell guard on the retained sites in their native row order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open scoped Classical
open private combine append_groups from OAI.Fused.B0293x2

private theorem combine_some {α : Type*} (a b : Option (List α)) (out : List α) :
    combine a b = some out ↔ ∃ x y, a=some x ∧ b=some y ∧ x++y=out := by
  cases a <;> cases b <;> simp [combine]

/-- Every successful merged guard splits into the actual checked observations
of each site, in the order of the padded, stably sorted physical rows. -/
theorem Directory.flatMap_guarded_iff {V : Type*} (sites : List V) (distinct : sites.Nodup)
    (boxes : List (List Factor)) (rows : V → List Record) (bank : ℕ → Bool) (out : List (Bool × Option ℕ)) :
    (⟨boxes,sites.flatMap rows,[]⟩ : Directory).guardedObservations bank = some out ↔
      ∃ chunks : V → List (Bool × Option ℕ), (∀ v∈sites,
        (⟨boxes,rows v,[]⟩ : Directory).guardedObservations bank=some (chunks v)) ∧ sites.flatMap chunks=out := by
  induction sites generalizing out with
  | nil =>
    simp [Directory.guardedObservations,Directory.observations,Directory.occurrences]
  | cons v vs ih =>
    have fresh := List.nodup_cons.mp distinct
    rw [List.flatMap_cons,append_groups,combine_some]
    constructor
    · rintro ⟨x,y,head,tail,rfl⟩
      obtain ⟨chunks,each,rfl⟩ := (ih fresh.2 y).mp tail
      let all := Function.update chunks v x
      have outside (u : V) (hu : u∈vs) : all u=chunks u := Function.update_of_ne (show u≠v from fun eq => fresh.1 (eq ▸ hu)) ..
      refine ⟨all,?_,?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with eq | belongs
        · subst u; simpa only [all,Function.update_self] using head
        · rw [outside u belongs]; exact each u belongs
      · rw [List.flatMap_cons,show all v=x from Function.update_self ..]
        exact congrArg (x++·) (List.flatMap_congr outside)
    · rintro ⟨all,each,rfl⟩
      exact ⟨all v,vs.flatMap all,each _ List.mem_cons_self,
        (ih fresh.2 _).mpr ⟨all,fun u hu => each u (.tail _ hu),rfl⟩,rfl⟩

end CellSparse

namespace Packing.Inherited.FinalCell

open Crossing CellAddresses CellSparse BankBoxOrdinal
open scoped Classical
open private firstBox_span from OAI.Computability.BorderVNP.PackedFinalCellObservationTail
open private off from OAI.Fused.W0038

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits' : P → ℕ}
variable (N : Network D P bits') (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin M)
variable (portID : P ↪ Fin np) (state : Site.Programs N) (owner : Fin ns → ℕ)
private abbrev program := fun v : N.Site => (state v).program
private abbrev sizes := fun v : N.Site => (state v).program.size

/-- From the actual checked compact directory recover each live site's intrinsic
work and observation list. Conversely these birth witnesses with exactly their
forced work and incoming lanes reconstruct the whole checked list, including
sites with zero observations. -/
theorem guarded_birth_iff (c : ℕ) (reports : List (List ℕ)) (ho : ∀ v, owner (siteID v)=cell v)
    (birthLocal : ∀ v, (state v).birth.Local) (schema : ∀ v, (state v).program.Schema)
    (relative : ∀ v, (state v).program.RelativeBoxes) (g : Fin (guessedSize N cell c) → Bool)
    (a : Fin (siteSize N cell c (sizes N state)) → Bool) (x : Fin (suppliedSize N cell c) → Bool)
    (out : List (Bool × Option ℕ)) :
    let live := sites siteID owner c
    let mem := lookup (bank N cell c (sizes N state) g a x)
    (directory owner N cell siteID edgeID portID (program N state) c reports).guardedObservations mem = some out ↔
      ∃ chunks : N.Site → List (Bool × Option ℕ), live.flatMap chunks=out ∧
        ∀ v (hv : v∈live), let vv : {v : N.Site // cell v=c} := ⟨v,(ho v).symm.trans (site_owner siteID owner hv)⟩
          let L := state v
          let inputs := Placement.canonical N cell c edgeID portID vv g x ∘ Fin.cast L.size
          ∃ orig : Fin L.birth.work → Bool, L.birth.observe (bits orig (L.retention.readInput inputs)) = some (chunks v) ∧
            siteWords N cell c siteID (sizes N state) a vv = Fin.append (L.retention.complete inputs orig) inputs := by
  intro live mem
  let progs := program N state
  let merged := live.flatMap fun u => (progs u).boxes
  let first := firstBox siteID owner progs
  let rs := fun v => (progs v).placedRows (off N cell siteID progs v) (first v) ++ binding N cell siteID edgeID portID progs v
  change (⟨merged,live.flatMap rs,[]⟩ : Directory).guardedObservations mem=some out ↔ _
  rw [Directory.flatMap_guarded_iff live (sites_nodup siteID owner c)]
  have one (v : N.Site) (hv : v∈live) (chunk : List (Bool × Option ℕ)) :
      let vv : {v : N.Site // cell v=c} := ⟨v,(ho v).symm.trans (site_owner siteID owner hv)⟩
      let L := state v
      let inputs := Placement.canonical N cell c edgeID portID vv g x ∘ Fin.cast L.size
      (⟨merged,rs v,[]⟩ : Directory).guardedObservations mem = some chunk ↔
        ∃ orig : Fin L.birth.work → Bool, L.birth.observe (bits orig (L.retention.readInput inputs)) = some chunk ∧
          siteWords N cell c siteID (sizes N state) a vv = Fin.append (L.retention.complete inputs orig) inputs := by
    have same := (ho v).symm.trans (site_owner siteID owner hv)
    subst c
    exact Placement.checked_site_birth_iff N cell (cell v) siteID edgeID portID state g a x merged first ⟨v,rfl⟩
      (birthLocal v) (schema v) (firstBox_span N (cell v) siteID owner progs hv) (box_get siteID owner progs hv) (relative v) chunk
  constructor
  · rintro ⟨chunks,each,flat⟩
    exact ⟨chunks,flat,fun v hv => (one v hv _).mp (each v hv)⟩
  · rintro ⟨chunks,flat,each⟩
    exact ⟨chunks,fun v hv => (one v hv _).mpr (each v hv),flat⟩

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFinalCellTaggedGuard
section
/-! # Recovering the tagged observation fiber from the checked cell bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Lineage

variable {inc : ℕ} (L : Site.Lineage inc)

/-- The original private work occupies the initial portion of the physically
staged site word, before the inherited and final incidence intervals. -/
def originalWord (slab : Fin L.program.size → Bool) (j : Fin L.birth.work) : Bool :=
  slab ((j.castLE L.retention.work_le).castAdd L.program.incoming)

/-- A correctly retained site yields its actual birth work at this prefix. -/
theorem originalWord_complete (inputs : Fin L.program.incoming → Bool) (orig : Fin L.birth.work → Bool) :
    L.originalWord (Fin.append (L.retention.complete inputs orig) inputs) = orig := by
  funext j
  change Fin.append (L.retention.complete inputs orig) inputs ((j.castLE L.retention.work_le).castAdd _) = orig j
  rw [Fin.append_left]
  exact L.retention.complete_prefix inputs orig j

end Packing.Inherited.Site.Lineage

namespace Packing.Inherited.FinalCell

open Crossing CellAddresses CellSparse BankBoxOrdinal Diagonal.CellEntries
open scoped Classical

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits' : P → ℕ}
variable (N : Network D P bits') (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin M)
variable (portID : P ↪ Fin np) (state : Site.Programs N) (owner : Fin ns → ℕ)
variable (c : ℕ) (g : Fin (guessedSize N cell c) → Bool) (x : Fin (suppliedSize N cell c) → Bool)

private abbrev progs := fun v : N.Site => (state v).program
private abbrev widths := fun v : N.Site => (state v).program.size

/-- True final incidence vector of a site in this cell, in the local program's
input order. -/
noncomputable abbrev currentInput (v : {v : N.Site // cell v=c}) :=
  Placement.canonical N cell c edgeID portID v g x ∘ Fin.cast (state v.val).size

/-- Given the original private bits selected at this term, the real final guard
accepts exactly the canonical retained and incident lanes of all nonzero tagged
sites. The checked output is their genuine observation list in the native stable
order, including successful occurrences whose field value specializes to zero. -/
theorem guarded_tagged_iff {Param Gadget : Type*} (number : Gadget ↪ ℕ)
    (tag : N.Site → Entry Param Gadget) (compatible : (v : N.Site) → (Fin (state v).birth.work → Bool) → Prop)
    (read : (v : {v : N.Site // cell v=c}) → (state v.val).birth.TagRead
      ((state v.val).retention.readInput (currentInput N cell edgeID portID state c g x v))
      (compatible v.val) (tag v.val) number)
    (reports : List (List ℕ)) (ho : ∀ v, owner (siteID v)=cell v)
    (birthLocal : ∀ v, (state v).birth.Local) (schema : ∀ v, (state v).program.Schema)
    (relative : ∀ v, (state v).program.RelativeBoxes)
    (a : Fin (siteSize N cell c (widths N state)) → Bool)
    (selected : ∀ v : {v : N.Site // cell v=c}, compatible v.val ((state v.val).originalWord
      (siteWords N cell c siteID (widths N state) a v))) (out : List (Bool × Option ℕ)) :
    let live := sites siteID owner c
    let mem := lookup (bank N cell c (widths N state) g a x)
    let obs := fun v : N.Site => if hv : cell v=c then (read ⟨v,hv⟩).observations else []
    (directory owner N cell siteID edgeID portID (progs N state) c reports).guardedObservations mem = some out ↔
      live.flatMap obs = out ∧ ∀ v (hv : v∈live),
        let vv : {v : N.Site // cell v=c} := ⟨v,(ho v).symm.trans (site_owner siteID owner hv)⟩
        let input := currentInput N cell edgeID portID state c g x vv
        tag v ≠ 0 ∧ siteWords N cell c siteID (widths N state) a vv =
          Fin.append ((state v).retention.complete input (read vv).work) input := by
  intro live mem obs
  apply (guarded_birth_iff N cell siteID edgeID portID state owner c reports ho birthLocal schema relative g a x out).trans
  let word := siteWords N cell c siteID (widths N state) a
  let input := currentInput N cell edgeID portID state c g x
  have see (v : {v : N.Site // cell v=c}) (orig : Fin (state v.val).birth.work → Bool) (chunk : List (Bool × Option ℕ))
      (birth : (state v.val).birth.observe (bits orig ((state v.val).retention.readInput (input v)))=some chunk)
      (placed : word v = Fin.append ((state v.val).retention.complete (input v) orig) (input v)) :
      tag v.val≠0 ∧ orig=(read v).work ∧ chunk=(read v).observations := by
    have raw := selected v
    have recovered := (congrArg (state v.val).originalWord placed).trans ((state v.val).originalWord_complete (input v) orig)
    exact ((read v).read orig chunk (recovered ▸ raw)).mp birth
  constructor
  · rintro ⟨chunks,flat,checked⟩
    have each (v : N.Site) (hv : v∈live) :
        let vv : {v : N.Site // cell v=c} := ⟨v,(ho v).symm.trans (site_owner siteID owner hv)⟩
        (tag v ≠ 0 ∧ word vv = Fin.append ((state v).retention.complete (input vv) (read vv).work) (input vv)) ∧
          chunks v = obs v := by
      let vv : {v : N.Site // cell v=c} := ⟨v,(ho v).symm.trans (site_owner siteID owner hv)⟩
      obtain ⟨orig,birth,placed⟩ := checked v hv
      obtain ⟨passed,eq,seen⟩ := see vv orig (chunks v) birth placed
      refine ⟨⟨passed,eq ▸ placed⟩,?_⟩
      simpa only [obs,dite_eq_left (show cell v=c from vv.property)] using seen
    exact ⟨(List.flatMap_congr fun v hv => (each v hv).2.symm).trans flat,fun v hv => (each v hv).1⟩
  · rintro ⟨flat,all⟩
    refine ⟨obs,flat,?_⟩
    intro v hv
    let vv : {v : N.Site // cell v=c} := ⟨v,(ho v).symm.trans (site_owner siteID owner hv)⟩
    have hit := all v hv
    refine ⟨(read vv).work,?_,hit.2⟩
    exact ((read vv).read _ _ (read vv).chosen).mpr ⟨hit.1,rfl,dite_eq_left (show cell v=c from vv.property)⟩

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExtractedBirthPredicate
section
/-! # The predicate recovered from arbitrary raw physical private bits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs
open scoped Classical

variable {J : Type*} (slabs : J → Slab) (mult : J → ℕ)

/-- In each original tile, the guessed fine-wire digits of all copies
are precisely the digits assigned by the independent source witness. -/
def birthPredicate (z : BottomChoices slabs mult) (j : J) (w : ℕ → Bool) : Prop :=
  ∀ (i : Fin (mult j)) (k : Fin (slabs j).guessed), w (i.val*(slabs j).stride+k.val) = z j i k

variable {D ns : ℕ} {P Cell : Type} [Fintype P] [DecidableEq Cell] {widths : P → ℕ}
    (N : Network D P widths) (cell : N.Site → Cell) (siteID : N.Site ↪ Fin ns)
    (state : Site.Programs N) (host : J ↪ N.Site)
    (birthWidth : ∀ j, (state (host j)).birth.work = mult j*(slabs j).stride)
    {n d blocks b h K s : ℕ} {Team : Type*}
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (q : Routed (b:=b) (s:=s) owners)

local notation3 "size" => placedSize N state
local notation3 "whereAt" => (fun (_ : Routed (b:=b) (s:=s) owners) j => retainedLocation N state host slabs mult birthWidth j)

/-- Actual original-site tape read from the beginning of its own current
staging slab, before validating any of its retained rows. -/
noncomputable def rawBirth (raw : (c : Cell) → Fin (externalBase N cell c (placedSize N state)) → Bool)
    (v : N.Site) : Fin (state v).birth.work → Bool :=
  let bank := privateStaging N cell size (cell v) (raw (cell v))
  (state v).originalWord (siteWords N cell (cell v) siteID size bank ⟨v,rfl⟩)

omit [DecidableEq Cell] in
/-- Even on malformed, unvalidated work vectors, extracting the bottom
choices fixes exactly the native offset-zero original digits of every
retained site. Fresh sites have the vacuous carried predicate. -/
theorem extracted_compatible (raw : (c : Cell) → Fin (externalBase N cell c (placedSize N state)) → Bool) (v : N.Site) :
    let z := extractBottom N cell siteID size owners slabs mult whereAt q raw
    carryPred host (birthPredicate slabs mult z) v (extendWork (rawBirth N cell siteID state raw v)) := by
  intro z j hv
  subst v
  intro i k
  let site := host j
  let loc := retainedLocation N state host slabs mult birthWidth j
  let L := state site
  have fits : k.val < (slabs j).stride := by
    have sfit := (slabs j).fineFits
    have h := k.isLt
    simp only [Slab.stride,Slab.orig,bottomStride]
    omega
  let offset : Fin (slabs j).stride := ⟨k.val,fits⟩
  let ordinal := finProdFinEquiv (i,offset)
  have index : ordinal.val = i.val*(slabs j).stride+k.val := by
    dsimp [ordinal,finProdFinEquiv,offset]
    ac_rfl
  have lim : i.val*(slabs j).stride+k.val < (state site).birth.work :=
    index ▸ ((birthWidth j).symm ▸ ordinal.isLt)
  change (if h : i.val*(slabs j).stride+k.val < (state site).birth.work then
    rawBirth N cell siteID state raw site ⟨_,h⟩ else false) = (BottomLocation.read N cell siteID size loc raw i) offset
  rw [dite_eq_left lim]
  let actual := siteWords N cell (cell site) siteID size (privateStaging N cell size (cell site) (raw (cell site)))
    ⟨site,rfl⟩
  change actual _ = actual _
  apply congrArg actual
  apply Fin.ext
  change i.val*(slabs j).stride+k.val = 0+ordinal.val
  rw [Nat.zero_add]
  exact index.symm

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTaggedPrivateCells
section
/-! # The unique physical site staging for prescribed bottom and cube choices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs Diagonal.CellEntries
open scoped Classical

variable {D ns ne np : ℕ} {P Cell J Param Gadget : Type} [Fintype P] [DecidableEq Cell]
    {bits' : P → ℕ} (N : Network D P bits') (cell : N.Site → Cell)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (birthWidth : ∀ j, (state (host j)).birth.work = mult j*(slabs j).stride)
    {n d blocks b h K s : ℕ} {Team : Type}
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (supply : Routed (b:=b) (s:=s) owners → ∀ c, Fin (suppliedSize N cell c) → Bool)
    (number : Gadget ↪ ℕ) (tags : BottomChoices slabs mult → N.Tables (Entry Param Gadget))
    (model : ∀ z, TagModels N edgeID portID state (tags z) number (carryPred host (birthPredicate slabs mult z)))

local notation3 "size" => placedSize N state
local notation3 "whereAt" => (fun (_ : Routed (b:=b) (s:=s) owners) j => retainedLocation N state host slabs mult birthWidth j)

section Fixed

variable (z : BottomChoices slabs mult) (q : Routed (b:=b) (s:=s) owners) (c : Cell)
    (g : Fin (guessedSize N cell c) → Bool) (v : {v : N.Site // cell v=c})

/-- The physically addressed cable word in the true compact call's core. -/
noncomputable abbrev localWire := fun (e : Incident N v.val) (i : Fin (N.width e.val)) =>
  (wire N cell c edgeID portID v e i).elim g (supply q c)

/-- The physically addressed free input to this original local factor. -/
noncomputable abbrev localPort := fun (p : Attached N v.val) (i : Fin (bits' p.val)) =>
  supply q c (port N cell c edgeID portID v p i)

/-- The prescribed birth work and ordered scalar observations at this
actual incoming cable word and this independent original assignment. -/
noncomputable def tagReadAt :
    let L := state v.val
    let input := Placement.canonical N cell c edgeID portID v g (supply q c) ∘ Fin.cast L.size
    Site.TagRead L.birth (L.retention.readInput input)
      (fun a => carryPred host (birthPredicate slabs mult z) v.val (extendWork a))
      (tags z v.val (localWire N cell edgeID portID owners supply q c g v)
        (localPort N cell edgeID portID owners supply q c v)) number :=
  (model z v.val (localWire N cell edgeID portID owners supply q c g v)
    (localPort N cell edgeID portID owners supply q c v)).some

end Fixed

/-- All true site lanes, including the independent birth work, forced
retained suffixes and the complete physically addressed incidence vector. -/
noncomputable def taggedExpected (z : BottomChoices slabs mult) (q : Routed (b:=b) (s:=s) owners) :
    Expected N cell (placedSize N state) := fun c g v =>
  let L := state v.val
  let x := Placement.canonical N cell c edgeID portID v g (supply q c) ∘ Fin.cast L.size
  let h := tagReadAt N cell edgeID portID state host slabs mult owners supply number tags model z q c g v
  Fin.append (L.retention.complete x h.work) x

local notation3 "expected" => taggedExpected N cell edgeID portID state host slabs mult owners supply number tags model

omit [DecidableEq Cell] in
/-- Reading arbitrary staged words that agree with the complete local
tag models recovers the specified original private choices bit for bit.
Only the actual original digits are used in this inverse. -/
theorem taggedExpected_recovers (z : BottomChoices slabs mult) (q : Routed (b:=b) (s:=s) owners)
    (raw : Staged N cell siteID size (expected z q)) :
    extractBottom N cell siteID size owners slabs mult whereAt q raw.val = z := by
  funext j i k
  let v := host j
  let c := cell v
  let g := privateWires N cell size c (raw.val c)
  let u : {v : N.Site // cell v=c} := ⟨v,rfl⟩
  let read := tagReadAt N cell edgeID portID state host slabs mult owners supply number tags model z q c g u
  let input := Placement.canonical N cell c edgeID portID u g (supply q c) ∘ Fin.cast (state v).size
  have placed := congrFun (raw.property c) u
  have recovered : rawBirth N cell siteID state raw.val v = read.work :=
    (congrArg (state v).originalWord placed).trans ((state v).originalWord_complete input read.work)
  have actual := extracted_compatible slabs mult N cell siteID state host birthWidth owners q raw.val v j rfl i k
  have canonical := read.chosen j rfl i k
  exact actual.symm.trans ((congrArg (fun bits => extendWork bits (i.val*(slabs j).stride+k.val)) recovered).trans canonical)

/-- With the true tagged site observations, every staged routed assignment
is in bijection with independent bottom choices and one complete cube path. -/
noncomputable def taggedCellsEquiv :
    CheckedCells N cell siteID size owners expected (extractBottom N cell siteID size owners slabs mult whereAt) ≃
      (BottomChoices slabs mult × Physical.Path N cell n d blocks b h K s) :=
  checkedPathEquiv N cell edgeID siteID size owners expected (extractBottom N cell siteID size owners slabs mult whereAt)
    (fun q z raw => taggedExpected_recovers N cell siteID edgeID portID state host slabs mult birthWidth owners supply
      number tags model z q raw)

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end
