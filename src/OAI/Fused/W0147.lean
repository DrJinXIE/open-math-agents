-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0135
import OAI.Fused.W0054
import OAI.Fused.W0095
import OAI.Fused.B0376x0
import OAI.Computability.BorderVNP.DiagonalSignedReportEntry
import OAI.Fused.W0060
import OAI.Fused.B0374x0
import OAI.Fused.W0047
import OAI.Fused.W0097
import OAI.Fused.W0137
import OAI.Fused.W0094
import OAI.Fused.W0066
import OAI.Fused.W0081
import OAI.Fused.W0080

-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveCoreFrozenDirectory
section
/-! # Comparing the actual grouped report directories across proposed claims -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open RoutingISA TypedTaskBuilder Evaluator.SignedPrep Packing.BundleDirectory
open scoped Classical

/-- The geometry retained by each one-copy site. Only its expanded uses are
assigned after the report directory is built. -/
structure SameBundleSource (a b : ReportBundle) : Prop where
  header : a.header=b.header
  factors : a.factors=b.factors
  positions : a.positions=b.positions

/-- Readable immutable columns at each global cell, allowing distinct physical
memories and row control layouts. -/
structure SameCellColumns (a b : CellControlRows.Layout) (m n : ℕ → ℕ) : Prop where
  count : a.cells=b.cells
  owned : ∀ c<a.cells, a.owner m c=a.team ↔ b.owner n c=b.team
  bank : ∀ c<a.cells, m (a.banks+2*c+1)=n (b.banks+2*c+1)
  supplied : ∀ c<a.cells, m (a.offsets+2*a.cables+c)=n (b.offsets+2*b.cables+c)
  privateWires : ∀ c<a.cells, m (a.live+2*a.ports+c)=n (b.live+2*b.ports+c)

private def frozenBundle (b : ReportBundle) := b.withTape (fun _ => false) 0

private def frozenCell {l : ReportLayout} (c : ReportCell l) : ReportCell l :=
  {c with counts := fun _ _ => false, bundles := c.bundles.map frozenBundle}

private theorem freeze_bundles (bs : List ReportBundle) (p : ℕ) :
    tapeBundles (fun _ => false) p bs=bs.map frozenBundle := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih => simp only [tapeBundles,List.map_cons,ih]; rfl

private theorem freeze_cells {l : ReportLayout} (cs : List (ReportCell l)) (p : ℕ) :
    tapeCells (fun _ => false) p cs=cs.map frozenCell := by
  induction cs generalizing p with
  | nil => rfl
  | cons c cs ih => simp only [tapeCells,List.map_cons,ReportCell.withTape,freeze_bundles,ih]; rfl

private theorem frozen_source {a b : ReportBundle} (eq : SameBundleSource a b) : frozenBundle a=frozenBundle b := by
  obtain ⟨h,fs,ps,us⟩ := a
  obtain ⟨k,gs,qs,vs⟩ := b
  obtain ⟨rfl,rfl,rfl⟩ := eq
  rfl

private theorem frozen_groups {A B C E : ℕ} (h : Fin A → Fin C) (k : Fin B → Fin E)
    (f : Fin A → ReportBundle) (g : Fin B → ReportBundle) (size : A=B)
    (home : ∀ j, (h j).val=(k (Fin.cast size j)).val)
    (rows : ∀ j, SameBundleSource (f j) (g (Fin.cast size j))) :
    (groups h (fun j => (f j).header))=groups k (fun j => (g j).header) ∧
    ∀ c, ((sourceRows h c).map f).map frozenBundle=((sourceRows k c).map g).map frozenBundle := by
  subst B
  have indices (c : ℕ) : sourceRows h c=sourceRows k c := by simp only [sourceRows,home,Fin.cast_refl,id_eq]
  have head (j : Fin A) : (f j).header=(g j).header := (rows j).header
  have source (j : Fin A) : frozenBundle (f j)=frozenBundle (g j) := frozen_source (rows j)
  constructor
  · funext c
    simp only [groups,indices,head]
  · intro c
    simp only [indices,List.map_map,Function.comp_def,source]

private theorem SameCellColumns.before {a b : CellControlRows.Layout} {m n : ℕ → ℕ} (cols : SameCellColumns a b m n)
    (c : ℕ) (bound : c≤a.cells) : a.before m c=b.before n c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    simp only [TypedTaskBuilder.Layout.before,ih (by omega),cols.owned c (by omega)]

private theorem SameCellColumns.global {a b : CellControlRows.Layout} {m n : ℕ → ℕ} (cols : SameCellColumns a b m n)
    (i : ℕ) (valid : i<a.before m a.cells) : globalCell a.toLayout m i=globalCell b.toLayout n i := by
  let c := globalCell a.toLayout m i
  obtain ⟨inside,owned,ordinal⟩ := global_spec a.toLayout m valid
  have native := global_at b.toLayout n (c:=c) (inside.trans_eq cols.count) ((cols.owned c inside).mp owned)
  rw [← cols.before c inside.le,ordinal] at native
  exact native.symm

/-- The actual owner scan and stable bundle grouping on any two physical memories
give the same report inputs after clearing the sampled digits and uses. The first
bundle offset is derived from the stable grouping, independently of the guesses. -/
theorem directoryCells_same_reports {l k : ReportLayout} (d e : Packing.BundleDirectory.Layout)
    (a b : CellControlRows.Layout) (host : Fin d.bundles → Fin d.cells) (host' : Fin e.bundles → Fin e.cells)
    (f : Fin d.bundles → ReportBundle) (g : Fin e.bundles → ReportBundle) (m n : ℕ → ℕ)
    (x : ℕ → Fin l.gadgets → Fin l.countWidth → Bool) (y : ℕ → Fin k.gadgets → Fin k.countWidth → Bool)
    (layout : l=k) (cols : SameCellColumns a b m n) (size : d.bundles=e.bundles)
    (home : ∀ j,(host j).val=(host' (Fin.cast size j)).val)
    (source : ∀ j,SameBundleSource (f j) (g (Fin.cast size j))) :
    SameReportCells (directoryCells d a l host f m x) (directoryCells e b k host' g n y) := by
  subst k
  obtain ⟨groupsEq,bs⟩ := frozen_groups host host' f g size home source
  have length : a.before m a.cells=b.before n b.cells := (cols.before _ le_rfl).trans (congrArg (b.before n) cols.count)
  refine ⟨rfl,?_⟩
  change eraseReportBits _=eraseReportBits _
  simp only [eraseReportBits,freeze_cells,directoryCells,List.map_ofFn,Function.comp_def]
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using length
  · intro i hi hj
    have bound : i<a.before m a.cells := by simpa only [List.length_ofFn] using hi
    let c := globalCell a.toLayout m i
    have fit : c<a.cells := (global_spec a.toLayout m bound).1
    simp only [List.getElem_ofFn,← cols.global i bound]
    change frozenCell (directoryCell d a l host f m x c)=frozenCell (directoryCell e b l host' g n y c)
    simp only [directoryCell,frozenCell,cols.bank c fit,cols.supplied c fit,cols.privateWires c fit,groupsEq,bs]

end DiagonalTallyCellReports.ReportDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedBankReportInputs
section
/-! # Native report preparation on the returned bundle bank and digit function -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator.SignedPrep TypedTaskBuilder DiagonalTallyAllocation
open Packing.BundleDirectory Packing.BottomReports

variable (d : Packing.BundleDirectory.Layout) (rows : CellControlRows.Layout) (layout : ReportLayout)
    (host : Fin d.bundles → Fin d.cells) (initial : ℕ → ℕ)

local notation3 (prettyPrint := false) "cells(" bundle "," digit ")" =>
  directoryCells d rows layout host bundle (grouped d host bundle initial) digit

/-- Stable grouping and the six native row fields are independent of the
sampled use bits and gadget digits, even on the original grouping memory. -/
theorem returnedBank_same_reports (before after : Fin d.bundles → ReportBundle)
    (first next : ℕ → Fin layout.gadgets → Fin layout.countWidth → Bool)
    (saved : ∀ j, SameBundleSource (before j) (after j)) :
    SameReportCells (cells(before,first)) (cells(after,next)) := by
  have headers : (fun j => (before j).header)=(fun j => (after j).header) := funext fun j => (saved j).header
  have held : grouped d host before initial=grouped d host after initial := by
    unfold grouped
    rw [headers]
  have columns : SameCellColumns rows rows (grouped d host before initial) (grouped d host after initial) := by
    rw [held]
    exact ⟨rfl,fun _ _ => Iff.rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  exact directoryCells_same_reports d d rows rows host host before after _ _ first next rfl columns rfl
    (fun _ => rfl) saved

/-- The original seed and report allocation also prepare the actual returned
bundle bank and proposed gadget values in the very same control memory. -/
theorem prepared_on_returned_bank {w : ℕ} {pub : Arg → Word w} {mem : Memory w}
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout} {cursor : ReportCursor}
    {description : ℕ} (before after : Fin d.bundles → ReportBundle)
    (first next : ℕ → Fin layout.gadgets → Fin layout.countWidth → Bool)
    (saved : ∀ j, SameBundleSource (before j) (after j))
    (prepared : PreparedReportInput pub mem (cells(before,first)) cursor description ∧
      ReportAllocation pre post banks layout (cells(before,first)) cursor) :
    PreparedReportInput pub mem (cells(after,next)) cursor description ∧
      ReportAllocation pre post banks layout (cells(after,next)) cursor := by
  have same := returnedBank_same_reports d rows layout host initial before after first next saved
  exact ⟨same.source_seed prepared.1,same.source_allocation prepared.2⟩

/-- Restoring another source bank in a physical bottom bundle preserves its
actual original header, opaque body and marked source positions. -/
theorem physicalBundle_same_source (hdr : BundleHeader) (body original : List CellSparse.Factor) (a b : ℕ → Bool) :
    SameBundleSource (physicalBundle hdr body original a) (physicalBundle hdr body original b) :=
  ⟨rfl,rfl,rfl⟩

end DiagonalTallyCellReports.ReportDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveCoreSignedDirectory
section
/-! # Global original-cell ordinals at the actual signed arena's host and bundle boundaries -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open FiniteEvaluator DiagonalTallyAllocation DiagonalTallyCellReports ReportDirectory Cube.Physical.NativeAssignments

variable (t : Layout) {frame offsets control live ports bundles b T : ℕ}
    (host : Fin bundles → Fin t.cube.cells) (source : Fin T → Fin bundles → ReportBundle)
    (m : Fin T → ℕ → ℕ)

local notation3 "D" => t.bundleLayout frame control bundles
local notation3 "rows" u => t.controlRows (Fin.val u) frame offsets control live ports
local notation3 "before" u => OpenSuffix.hostImage frame (m u)
local notation3 "report" => reportLayout t.before t.after frame control t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop

variable (place : ∀ u : Fin T, OpenSuffix.Placement
    (t.openInputs u.val frame offsets control live ports bundles b host (fun j => (source u j).header))
    t.cube t.before frame (m u))

include place in
/-- The first word of the installed host-directory record survives the cable
scatter and stable bundle publication. It is the exact owner word read while
enumerating the compact report rows. -/
theorem Layout.receivedOwnerWord (u : Fin T) (c : Fin t.cube.cells) :
    (rows u).owner (grouped D host (source u) (before u)) c.val = m u (t.cube.hostDirectory+2*c.val) := by
  let address := t.cube.hostDirectory+2*c.val
  have limit : address<t.cube.cellBank := by
    have := t.open_table_order.2.1
    have := c.isLt
    dsimp [address]
    omega
  exact t.open_bundle_low (team:=u.val) (b:=b) host (fun j => (source u j).header) (place u) address limit

variable (team : Fin t.cube.cells → Fin T) (installed : ∀ u (c : Fin t.cube.cells),
    m u (t.cube.hostDirectory+2*c.val)=(team c).val)
    (digits : Fin T → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)

/-- The actual signed report layout on all teams, including empty owned rows,
with its global bijection derived from the original physical owner column. -/
noncomputable def Layout.receivedRows : ReceivedRows (fun _ : Fin T => report) t.cube.cells :=
  ReceivedRows.ofDirectories _ (fun _ => D) (fun u => rows u) (fun _ => host) source (fun u => before u)
    digits team (fun _ => rfl) (fun _ => rfl)
    (fun u c => (t.receivedOwnerWord host source m place u c).trans (installed u c))

local notation3 (prettyPrint := false) "actualRows" => t.receivedRows (b:=b) (frame:=frame) (offsets:=offsets) (control:=control) (ports:=ports) (live:=live) host source m place team installed digits

/-- The compact ordinal on this actual arena belongs to its executing team. -/
theorem Layout.receivedRows_owner (u : Fin T) (i : Fin ((actualRows).cells u).length) :
    team ((actualRows).order ⟨u,i⟩)=u :=
  ReceivedRows.ofDirectories_owner (fun _ : Fin T => report) (fun _ => D) (fun u => rows u) (fun _ => host)
    source (fun u => before u) digits team (fun _ => rfl) (fun _ => rfl)
    (fun u c => (t.receivedOwnerWord host source m place u c).trans (installed u c)) u i

/-- The actual stable producer chooses the original one-copy sources of this
global cell in their source order. -/
theorem Layout.receivedRows_bundles (u : Fin T) (i : Fin ((actualRows).cells u).length) :
    (((actualRows).cells u).get i).bundles =
      (Packing.BundleDirectory.sourceRows host ((actualRows).order ⟨u,i⟩).val).map (source u) :=
  ReceivedRows.ofDirectories_bundles (fun _ : Fin T => report) (fun _ => D) (fun u => rows u) (fun _ => host)
    source (fun u => before u) digits team (fun _ => rfl) (fun _ => rfl)
    (fun u c => (t.receivedOwnerWord host source m place u c).trans (installed u c)) u i

/-- The owner's value on the owned traversal's output comes from the actual
directory entry computed by the native schedule, at the same global cell. -/
theorem Layout.retainedOwner {R : ℕ} {axis : Fin (t.cube.n+1)} {input initial written returned : ℕ → ℕ}
    (entry : Evaluator.NativeEntry t.cube frame control axis R input initial written)
    (retention : CubeAllocation.HostRetention t.cube frame initial written returned) (c : Fin t.cube.cells) :
    returned (t.cube.hostDirectory+2*c.val)=(t.cube.receivingOwner frame axis R input c.val).val := by
  obtain ⟨_,_,directory⟩ := entry.image
  obtain ⟨_,labels,weights,owners,pair,host,_,_⟩ := t.cube.writer_order
  have bound := c.isLt
  have saved := retention.tables (t.cube.hostDirectory+2*c.val) (by omega) (by omega)
  exact saved.trans (by simpa only [Nat.mul_comm c.val 2] using (directory.hostRows c.val bound).1)

/-- Construct the global row bijection directly on the installed receiving
owner of the native header and its actual retained host-table words. -/
noncomputable def Layout.receivedEntryRows {R : ℕ} (axis : Fin (t.cube.n+1))
    (payload : Fin (R+1) → Fin bundles → ReportBundle)
    (returned initial written : Fin (R+1) → ℕ → ℕ) (input : ℕ → ℕ)
    (placed : ∀ u, OpenSuffix.Placement (t.openInputs u.val frame offsets control live ports bundles b host
      (fun j => (payload u j).header)) t.cube t.before frame (returned u))
    (entry : ∀ u, Evaluator.NativeEntry t.cube frame control axis R input (initial u) (written u))
    (retention : ∀ u, CubeAllocation.HostRetention t.cube frame (initial u) (written u) (returned u))
    (counts : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool) :
    ReceivedRows (fun _ : Fin (R+1) => report) t.cube.cells :=
  t.receivedRows host payload returned placed (fun c => t.cube.receivingOwner frame axis R input c.val)
    (fun u => t.retainedOwner (entry u) (retention u)) counts

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedFrozenReportRows
section
/-! # Signed report inputs for alternative claims on one physical geometry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open FiniteEvaluator DiagonalTallyCellReports ReportDirectory Evaluator Packing Packing.BottomReports RoutingOutputs
open Evaluator.SignedPrep DiagonalTallyAllocation
open scoped Classical

variable (t : Layout) {frame origin ports bundles R b w : ℕ} (team : Fin (R+1))
    (axis : Fin (t.cube.n+1)) (owner : Fin bundles → Fin t.cube.cells)
local notation "table" => bases origin t.cube.cables t.cube.cells bundles
local notation "control" => controlsBase origin t.cube.cables t.cube.cells bundles ports
local notation "rows" => t.controlRows team.val frame (Bases.ends table) control (Bases.livePairs table) ports
local notation "dir" => t.bundleLayout frame control bundles
local notation "report" => reportLayout t.before t.after frame control t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation "room" => t.OpenRoom frame (Bases.ends table) control (Bases.livePairs table) ports bundles (2^b) w
local notation3 (prettyPrint := false) "open₀" f => t.openInputs team.val frame (Bases.ends table) control (Bases.livePairs table) ports bundles b owner (fun j => (f j).header)
local notation "middle" => (fun (f : Fin bundles → ReportBundle) (m : ℕ → ℕ) => grouped dir owner f (OpenSuffix.hostImage frame m))

/-- The entry, owned return and stable grouping recover the team number and
both widths of each cell from the original geometry, while its bank pointer
is the explicit affine address of the physical receiving cell. -/
theorem Layout.signedReportColumns (f : Fin bundles → ReportBundle) (input initial written returned : ℕ → ℕ)
    (entry : NativeEntry t.cube frame control axis R input initial written)
    (keep : CubeAllocation.HostRetention t.cube frame initial written returned)
    (place : OpenSuffix.Placement (open₀ f) t.cube t.before frame returned) (space : room)
    (c : Fin t.cube.cells) :
    (rows).owner (middle f returned) c.val=(t.cube.receivingOwner frame axis R input c.val).val ∧
    (middle f returned) ((rows).banks+2*c.val+1)=t.cube.cellBank+c.val*t.cube.cellStride ∧
    (middle f returned) ((rows).offsets+2*(rows).cables+c.val)=initial ((table).ends+2*t.cube.cables+c.val) ∧
    (middle f returned) ((rows).live+2*(rows).ports+c.val)=initial ((table).livePairs+2*ports+c.val) := by
  obtain ⟨owned,bank,sup⟩ := t.open_report_sources owner (fun j => (f j).header) place space axis entry keep
    (space.routing_width_end rfl) c.val c.isLt
  refine ⟨owned,bank,sup,?_⟩
  let a := (table).livePairs+2*ports+c.val
  have stop : a<t.cube.header.header := by
    have h := space.controlEnd
    have hc := c.isLt
    dsimp only [a,controlsBase] at *
    omega
  exact (t.open_bundle_low (team:=team.val) (b:=b) owner (fun j => (f j).header) place a
    (stop.trans_le t.open_table_order.1)).trans
    (keep.geometry space.liveLow a (by dsimp only [a]; omega) stop)

variable (header : Fin bundles → Packing.BottomReports.BundleHeader)
    (body original : Fin bundles → List CellSparse.Factor)
local notation3 (prettyPrint := false) "payload" src => fun j => physicalBundle (header j) (body j) (original j) (src j)

/-- Each guess and shared subtotal claim may give the teams different
private banks. The common selected lengths, labels and original widths force
the same native row order, IDs, factors and use positions on every return. -/
theorem Layout.same_signed_report_rows (left right : Fin bundles → ℕ → Bool)
    (p₁ a₁ wr₁ out₁ p₂ a₂ wr₂ out₂ : ℕ → ℕ)
    (entry₁ : NativeEntry t.cube frame control axis R p₁ a₁ wr₁)
    (entry₂ : NativeEntry t.cube frame control axis R p₂ a₂ wr₂)
    (keep₁ : CubeAllocation.HostRetention t.cube frame a₁ wr₁ out₁)
    (keep₂ : CubeAllocation.HostRetention t.cube frame a₂ wr₂ out₂)
    (place₁ : OpenSuffix.Placement (open₀ (payload left)) t.cube t.before frame out₁)
    (place₂ : OpenSuffix.Placement (open₀ (payload right)) t.cube t.before frame out₂)
    (space : room) (positive : 0<t.cube.header.d)
    (lengths : Sym2 (Fin t.cube.header.d) → Fin (t.cube.n+1) → ℕ)
    (stored₁ : CubeLengths.StoredRows p₁ (t.cube.header.header+13+t.cube.header.entries) lengths)
    (stored₂ : CubeLengths.StoredRows p₂ (t.cube.header.header+13+t.cube.header.entries) lengths)
    (measures : ∀ c<t.cube.cells, p₁ (t.cube.publicBase+c)=p₂ (t.cube.publicBase+c) ∧
      p₁ (t.cube.demands+c)=p₂ (t.cube.demands+c))
    (widths : ∀ c : Fin t.cube.cells, a₁ ((table).ends+2*t.cube.cables+c.val)=a₂ ((table).ends+2*t.cube.cables+c.val) ∧
      a₁ ((table).livePairs+2*ports+c.val)=a₂ ((table).livePairs+2*ports+c.val))
    (x y : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool) :
    SameReportCells (directoryCells dir rows report owner (payload left) (middle (payload left) out₁) x)
      (directoryCells dir rows report owner (payload right) (middle (payload right) out₂) y) := by
  have owned := (common_owners t.cube frame axis R positive lengths stored₁ stored₂ measures).2.2
  have col₁ := t.signedReportColumns team axis owner (payload left) p₁ a₁ wr₁ out₁ entry₁ keep₁ place₁ space
  have col₂ := t.signedReportColumns team axis owner (payload right) p₂ a₂ wr₂ out₂ entry₂ keep₂ place₂ space
  refine directoryCells_same_reports (l := report) (k := report) dir dir rows rows owner owner (payload left) (payload right)
    (middle (payload left) out₁) (middle (payload right) out₂) x y rfl ?_ rfl (fun _ => rfl)
    (fun _ => ⟨rfl,rfl,rfl⟩)
  refine ⟨rfl,?_,?_,?_,?_⟩
  · intro c hc
    have lhs := (col₁ ⟨c,hc⟩).1
    have rhs := (col₂ ⟨c,hc⟩).1
    rw [lhs,rhs,owned c hc]
  · intro c hc
    exact (col₁ ⟨c,hc⟩).2.1.trans (col₂ ⟨c,hc⟩).2.1.symm
  · intro c hc
    exact (col₁ ⟨c,hc⟩).2.2.1.trans ((widths ⟨c,hc⟩).1.trans (col₂ ⟨c,hc⟩).2.2.1.symm)
  · intro c hc
    exact (col₁ ⟨c,hc⟩).2.2.2.trans ((widths ⟨c,hc⟩).2.trans (col₂ ⟨c,hc⟩).2.2.2.symm)


/-- The fixed source rows used by the exterior decoder contain the original
headers, factors and use positions even on paths with arbitrary proposed
report bits. The source list is defined directly on the mathematical cells. -/
theorem Layout.signedReport_sourceCells (src : Fin bundles → ℕ → Bool)
    (input initial written returned : ℕ → ℕ)
    (entry : NativeEntry t.cube frame control axis R input initial written)
    (keep : CubeAllocation.HostRetention t.cube frame initial written returned)
    (place : OpenSuffix.Placement (open₀ (payload src)) t.cube t.before frame returned)
    (space : room) (who supply privateWidth : ℕ → ℕ)
    (chosen : ∀ c : Fin t.cube.cells, (t.cube.receivingOwner frame axis R input c.val).val=who c.val)
    (widths : ∀ c : Fin t.cube.cells, initial ((table).ends+2*t.cube.cables+c.val)=supply c.val ∧
      initial ((table).livePairs+2*ports+c.val)=privateWidth c.val)
    (digits : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool) :
    SameReportCells (directoryCells dir rows report owner (payload src) (middle (payload src) returned) digits)
      (sourceCells report owner (payload (fun _ _ => false)) team.val who
        (fun c => t.cube.cellBank+c*t.cube.cellStride) supply privateWidth (fun _ _ _ => false)) := by
  let empty : Fin bundles → ℕ → Bool := fun _ _ => false
  let zero : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool := fun _ _ _ => false
  have col := t.signedReportColumns team axis owner (payload empty) input initial written returned entry keep place space
  have unfilled := directoryCells_sourceCells report dir rows owner (payload empty) (middle (payload empty) returned)
    rfl who (fun c => t.cube.cellBank+c*t.cube.cellStride) supply privateWidth zero (fun c hc =>
      let i : Fin t.cube.cells := ⟨c,hc⟩
      ⟨(col i).1.trans (chosen i),(col i).2.1,(col i).2.2.1.trans (widths i).1,(col i).2.2.2.trans (widths i).2⟩)
  have same := directoryCells_same_reports (l := report) (k := report) dir dir rows rows owner owner (payload src) (payload empty)
    (middle (payload src) returned) (middle (payload empty) returned) digits zero rfl
    ⟨rfl,fun _ _ => Iff.rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩ rfl (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl⟩)
  rw [unfilled] at same
  exact same

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOneTeamOpenedReports
section
/-! # A single local opened report and the original source state it represents -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM FiniteEvaluator Evaluator Evaluator.SignedPrep
open Packing Packing.BottomReports Packing.RoutingOutputs DiagonalTallyCellReports DiagonalTallyAllocation ReportDirectory
open scoped Classical

variable {R J : ℕ} (t : Layout) (u : Fin (R+1)) (frame origin ports : ℕ)
    (home : Fin J → Fin t.cube.cells) (header : Fin J → BundleHeader)
    (body factors : Fin J → List CellSparse.Factor) (who supply wire : ℕ → ℕ) (w : ℕ)
local notation "table" => bases origin t.cube.cables t.cube.cells J
local notation "ctl" => controlsBase origin t.cube.cables t.cube.cells J ports
local notation "rep" => reportLayout t.before t.after frame ctl t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation "directory" => t.bundleLayout frame ctl J
local notation "rows" => t.controlRows u.val frame (Bases.ends table) ctl (Bases.livePairs table) ports
local notation3 (prettyPrint := false) "packet" bits => fun j : Fin J => physicalBundle (header j) (body j) (factors j) (bits j)

/-- The single team's native state from writer entry through its directory
opening. The owner and width fields identify its actual published columns. -/
structure SingleOpenedReport where
  /-- Depth of the padded original bundle directory. -/
  bits : ℕ
  /-- Memory used to decode the receiving owner of each physical cell. -/
  input : ℕ → ℕ
  /-- Memory after publishing the geometry and the two per-cell width columns. -/
  published : ℕ → ℕ
  /-- Entry-writer memory whose retained tables are available to the owning team. -/
  written : ℕ → ℕ
  /-- Memory returned by this team’s owned traversal. -/
  owned : ℕ → ℕ
  /-- Coordinate of the cube declaration recovered by this team. -/
  axis : Fin (t.cube.n+1)
  /-- Bits read at each original bundle’s local input bank. -/
  bank : Fin J → ℕ → Bool
  /-- Count digits assigned to the native rows in global cell order. -/
  counts : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool
  entry : NativeEntry t.cube frame ctl axis R input published written
  keep : CubeAllocation.HostRetention t.cube frame published written owned
  placement : OpenSuffix.Placement
    (t.openInputs u.val frame (Bases.ends table) ctl (Bases.livePairs table) ports J bits home (ReportBundle.header ∘ (packet bank)))
    t.cube t.before frame owned
  room : t.OpenRoom frame (Bases.ends table) ctl (Bases.livePairs table) ports J (2^bits) w
  selected : ∀ c : Fin t.cube.cells, (t.cube.receivingOwner frame axis R input c.val).val=who c.val
  widths : ∀ c : Fin t.cube.cells, published ((table).ends+2*t.cube.cables+c.val)=supply c.val ∧
    published ((table).livePairs+2*ports+c.val)=wire c.val

variable {t u frame origin ports home header body factors who supply wire w}
    (o : SingleOpenedReport (R:=R) (J:=J) t u frame origin ports home header body factors who supply wire w)

/-- The installed local list comes from the actual post-open bank and stable
source ordering. Its digits and sampled bundle bank are those of this team. -/
noncomputable def SingleOpenedReport.cells : List (ReportCell rep) :=
  directoryCells directory rows rep home (packet o.bank)
    (grouped directory home (packet o.bank) (OpenSuffix.hostImage frame o.owned)) o.counts

/-- Clearing report choices yields the canonical source cells at the same
owner, bank and two physical packet widths. -/
theorem SingleOpenedReport.same_source :
    SameReportCells o.cells (sourceCells rep home (packet (fun _ _ => false)) u.val who
      (fun c => t.cube.cellBank+c*t.cube.cellStride) supply wire (fun _ _ _ => false)) :=
  t.signedReport_sourceCells u o.axis home header body factors o.bank o.input o.published o.written o.owned
    o.entry o.keep o.placement o.room who supply wire o.selected o.widths o.counts

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedProfileReportRows
section
/-! # The signed source report list on the actual published geometric network -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM VPVNP.VerifierNetwork Crossing Packing Packing.BottomReports Packing.CellAddresses
open Packing.RoutingOutputs Packing.CellAddressCircuit Packing.CellAddressPhysical GeometryFrameEncoding
open Packing.Inherited ParseBatchSort DiagonalResidueRAM DiagonalTallyCellReports DiagonalTallyAllocation ReportDirectory
open Evaluator Evaluator.SignedPrep FiniteEvaluator

variable {dim sites np cb lb bits w frame origin next gap o R b : ℕ}
    {P σ : Type*} [Fintype P] [Fintype σ] {sizes : P → ℕ} (N : Network dim P sizes)
    (t : Layout) (cell : N.Site → Fin t.cube.cells) (state : N.Site → Site)
    (siteID : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields sites t.cube.cables np t.cube.cells cb lb bits σ) {x : σ → Bool}
    (D : Directory.Layout) (old : Fin D.entries → N.Site) (live : Fin (D.teams*D.sites) → P)
    (pp lp : ℕ → ℕ × ℕ) {profile placed : Memory w}
    (team : Fin (R+1)) (axis : Fin (t.cube.n+1)) (host : Fin D.entries → Fin t.cube.cells)
    (header : Fin D.entries → BundleHeader) (body original : Fin D.entries → List CellSparse.Factor)
    (src : Fin D.entries → ℕ → Bool)
local notation "table" => bases origin t.cube.cables t.cube.cells D.entries
local notation "ctrl" => controlsBase origin t.cube.cables t.cube.cells D.entries (D.teams*D.sites)
local notation "pubMem" => readings (Directory.ISA.publish placed frame next (D.directory pp lp))
local notation "report" => reportLayout t.before t.after frame ctrl t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation "dir" => t.bundleLayout frame ctrl D.entries
local notation "rows" => t.controlRows team.val frame (Bases.ends table) ctrl (Bases.livePairs table) (D.teams*D.sites)
local notation3 (prettyPrint := false) "physical" f => fun j => physicalBundle (header j) (body j) (original j) (f j)
local notation "aux" => (fun v => Site.size (state v))
local notation "key" => (fun v => Fin.val (cell v))

/-- The output widths in every row of the canonical report domain are the
ones on the actual network addressed after private placement and demand
publication. Source sampling may change every use flag and count digit. -/
theorem Layout.signedProfile_reportSource (input written returned : ℕ → ℕ)
    (entry : NativeEntry t.cube frame ctrl axis R input pubMem written)
    (keep : CubeAllocation.HostRetention t.cube frame pubMem written returned)
    (place : OpenSuffix.Placement
      (t.openInputs team.val frame (Bases.ends table) ctrl (Bases.livePairs table) (D.teams*D.sites) D.entries b host header)
      t.cube t.before frame returned)
    (space : t.OpenRoom frame (Bases.ends table) ctrl (Bases.livePairs table) (D.teams*D.sites) D.entries (2^b) w)
    (who : ℕ → ℕ) (chosen : ∀ c : Fin t.cube.cells, (t.cube.receivingOwner frame axis R input c.val).val=who c.val)
    (image : Image F (siteID ∘ old) (portID ∘ live) x origin (readings profile))
    (net : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c,(F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^bits)
    (privatePlace : (privateLayout frame origin t.cube.cables t.cube.cells D.entries D.description gap).Image
      (readings profile) D.entries (readings placed))
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin)
    (rest : Frame σ (Outputs o bits)) (width : bits ≤ w)
    (words : ∀ i : Fin ((t.cube.cells+(D.entries+t.cube.cells))+o),
      profile (origin+t.cube.cables*3+RoutingOutputs.count t.cube.cables t.cube.cells D.entries (D.teams*D.sites)+i.val)=
        word w (value fun j => (withPrivateViews F (siteID ∘ old) rest).eval x (.inl (i,j))))
    (digits : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool) :
    SameReportCells (directoryCells dir rows report host (physical src)
      (grouped dir host (physical src) (OpenSuffix.hostImage frame returned)) digits)
      (sourceCells report host (physical (fun _ _ => false)) team.val who
        (fun c => t.cube.cellBank+c*t.cube.cellStride) (fun c => suppliedSize N key c)
        (fun c => guessedSize N key c+siteSize N key c aux) (fun _ _ _ => false)) := by
  apply t.signedReport_sourceCells team axis host header body original src input pubMem written returned
    entry keep place space who _ _ chosen _ digits
  intro c
  have col := image.published_reportWidths N cell aux siteID edgeID portID F D old live pp lp net codes fit
    privatePlace low reserve rest width words c
  obtain ⟨g,s,p⟩ := Merged.CellKey.bankSizes N cell Fin.valEmbedding c state
  exact ⟨col.1.trans p.symm,col.2.trans (congrArg₂ Nat.add g s).symm⟩

/-- The address of each original site's private bank survives the physical
publication, the owned path, the cable scatter and the stable directory
grouping. The source ordinal is the one used by the public emitter. -/
theorem Layout.signedProfile_reportSiteBase (written returned : ℕ → ℕ)
    (keep : CubeAllocation.HostRetention t.cube frame pubMem written returned)
    (place : OpenSuffix.Placement
      (t.openInputs team.val frame (Bases.ends table) ctrl (Bases.livePairs table) (D.teams*D.sites) D.entries b host header)
      t.cube t.before frame returned)
    (space : t.OpenRoom frame (Bases.ends table) ctrl (Bases.livePairs table) (D.teams*D.sites) D.entries (2^b) w)
    (net : Represents N cell aux siteID edgeID portID F x)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^bits)
    (privatePlace : (privateLayout frame origin t.cube.cables t.cube.cells D.entries D.description gap).Image
      (readings profile) D.entries (readings placed))
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin)
    (rest : Frame σ (Outputs o bits)) (width : bits ≤ w)
    (words : ∀ i : Fin ((t.cube.cells+(D.entries+t.cube.cells))+o),
      profile (origin+t.cube.cables*3+RoutingOutputs.count t.cube.cables t.cube.cells D.entries (D.teams*D.sites)+i.val)=
        word w (value fun j => (withPrivateViews F (siteID ∘ old) rest).eval x (.inl (i,j))))
    (j : Fin D.entries) :
    grouped dir host (physical src) (OpenSuffix.hostImage frame returned)
      ((table).livePairs+2*(D.teams*D.sites)+t.cube.cells+j.val) =
        siteBase N cell (cell (old j)) siteID aux ⟨old j,rfl⟩ := by
  let a := (table).livePairs+2*(D.teams*D.sites)+t.cube.cells+j.val
  have stop : a<t.cube.header.header := by
    have h := space.controlEnd
    have hj := j.isLt
    dsimp only [a,controlsBase] at *
    omega
  have fromGrid := published_original_siteBase N cell aux siteID edgeID portID F D old pp lp net fit
    privatePlace low reserve rest width words j
  exact (t.open_bundle_low (team:=team.val) (b:=b) host header place a (stop.trans_le t.open_table_order.1)).trans
    ((keep.geometry space.liveLow a (by dsimp only [a]; omega) stop).trans fromGrid)

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPinnedSignedReportSource
section
/-! # Physical selected-row source agreement on the actual pinned signed route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.GroupWeights Cube.LabelIndex Cube.Tally
open CubeHeaderInstall CubeArena TeamContraction TeamContraction.JointHeader LocalRow Transmission
open VPVNP.BurstRAM
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open scoped Classical

variable {D w R : ℕ} {P A : Type} [Fintype A] {bits : P → ℕ} (N : Network D P bits)
    (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells) (recv : A → Fin t.cube.cells) (size : A → ℕ)
    {D₀ : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {pub : Arg → Word w} {base : ℕ}
    {slotted : Memory w} (f : BroadcastFrame) (old : Fin 81 → Word w)
    (fresh gates outputs width off ell : ℕ) {origin : ℕ} (mac : TeamOpcode.Macros w 8) (reg : Bank w)
    (G : List Bool) (claims : List (List Bool)) (pad X : ℕ)
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
local notation3 (prettyPrint := false) "mem" => Packing.Directory.ISA.publish slotted (pub 0).val base (D₀.directory pp lp)
local notation3 (prettyPrint := false) "frame" => (pub 0).val
local notation3 (prettyPrint := false) "dir" => LabelIndex.layout frame (readings mem)
local notation "table" => bases origin t.cube.cables t.cube.cells D₀.entries
local notation "ctl" => controlsBase origin t.cube.cables t.cube.cells D₀.entries (D₀.teams*D₀.sites)
variable (room : PinnedRawInput (ar := t.cube) (D := D₀) (pp := pp) (lp := lp) (pub := pub) (slotted := slotted) (base := base)
    f old fresh gates outputs width off ell
      (controlsBase origin t.cube.cables t.cube.cells D₀.entries (D₀.teams*D₀.sites)) G claims pad raw R X)
local notation3 (prettyPrint := false) "number" => finCongr room.cells.symm
local notation3 (prettyPrint := false) "labels" =>
  meanPackedLabel N cell recv size ((List.finRange (dir).cells).map (number).symm) t.cube.n t.cube.header.d
    ((Nat.succ_pos 1).trans_le room.alphabet)
local notation3 (prettyPrint := false) "owns" => greedyOwner R t.cube.b t.cube.s labels recv size


variable {cb lb polyWord o ns np : ℕ} {σ : Type} [Fintype P] [Fintype σ] (state : N.Site → Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields ns t.cube.cables np t.cube.cells cb lb polyWord σ) {x : σ → Bool}
    (original : Fin D₀.entries → N.Site) (live : Fin (D₀.teams*D₀.sites) → P)
    (team : Fin (R+1)) (host : Fin D₀.entries → Fin t.cube.cells)
    (header : Fin D₀.entries → BundleHeader) (body factors : Fin D₀.entries → List CellSparse.Factor)
    (src : Fin D₀.entries → ℕ → Bool) {bankBits gap : ℕ} {profile : Memory w}
local notation "aux" => (fun v => Site.size (state v))
local notation "key" => (fun v => Fin.val (cell v))
local notation "report" => reportLayout t.before t.after frame ctl t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation "bd" => t.bundleLayout frame ctl D₀.entries
local notation "rows" => t.controlRows team.val frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites)
local notation3 (prettyPrint := false) "payload" b => fun j => physicalBundle (header j) (body j) (factors j) (b j)

set_option maxHeartbeats 1500000 in
/-- For the same routed selector and original signed profile, the report
scanner's directory is the source list ordered by the actual greedy owner,
with the true network widths at every occupied row. -/
theorem pinned_signed_report_source
    (edgeOrd : N.CrossingEdge cell ↪ Fin (dir).cableCount) (dataOrd : A ↪ Fin (dir).deliveryCount)
    (traffic : RowPlacement (networkRows N cell recv size) (fromTables dir (readings mem) room.labels.endpoints)
      number (edgeOrd.sumMap dataOrd))
    (z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg mem)
    (q : NativeAssignments.Routed (b := t.cube.b) (s := t.cube.s) owns)
    (spells : ∀ h : t.cube.header.cap=declarationCap t.cube.n t.cube.header.d t.cube.header.blocks t.cube.b t.cube.h t.cube.s,
      h ▸ raw = broadcast t.cube.b t.cube.s q.1)
    (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))
    (written returned : ℕ → ℕ)
    (entry : NativeEntry t.cube frame ctl (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1)) R
      (powerHeaderImage t.cube f.dst (readings z.val.2.2)) (readings mem) written)
    (keep : CubeAllocation.HostRetention t.cube frame (readings mem) written returned)
    (place : OpenSuffix.Placement
      (t.openInputs team.val frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites) D₀.entries bankBits host header)
      t.cube t.before frame returned)
    (space : t.OpenRoom frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites) D₀.entries (2^bankBits) w)
    (image : Image F (siteID ∘ original) (portID ∘ live) x origin (readings profile))
    (net : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c,(F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^polyWord)
    (privatePlace : (privateLayout frame origin t.cube.cables t.cube.cells D₀.entries D₀.description gap).Image
      (readings profile) D₀.entries (readings slotted))
    (low : frame+112 ≤ base) (reserve : base+7*D₀.candidates ≤ origin)
    (rest : Frame σ (Outputs o polyWord)) (wf : polyWord ≤ w)
    (words : ∀ i : Fin ((t.cube.cells+(D₀.entries+t.cube.cells))+o),
      profile (origin+t.cube.cables*3+Packing.RoutingOutputs.count t.cube.cables t.cube.cells D₀.entries (D₀.teams*D₀.sites)+i.val)=
        word w (ParseBatchSort.value fun j => (withPrivateViews F (siteID ∘ original) rest).eval x (.inl (i,j))))
    (digits : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool) :
    SameReportCells (directoryCells bd rows report host (payload src)
      (grouped bd host (payload src) (OpenSuffix.hostImage frame returned)) digits)
      ((routedSourceReports t.cube N cell owns slot labels (fun _ => report) host (payload (fun _ _ => false))
        (fun c => suppliedSize N key c) (fun c => guessedSize N key c+siteSize N key c aux)).cells q team) := by
  have chosen := pinned_routed_owner_word N t.cube cell recv size f old fresh gates outputs width off ell ctl mac reg G claims
    pad X raw room edgeOrd dataOrd traffic z q (spells _)
  exact t.signedProfile_reportSource N cell state siteID edgeID portID F D₀ original live pp lp team _ host header body
    factors src _ written returned entry keep place space _ chosen image net codes fit privatePlace low reserve rest wf words digits

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeOwnerBankObserved
section
/-! # Dispatch ownership on the actually observed all-team positive preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PositiveTeam

open VPVNP.BurstRAM CellDispatch CompactMachine CellMacro.Generator BorderVNP.Cube

variable {ar : CubeArena.Layout} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {gen : Fragment IO} {n w R : ℕ}

/-- All chronological stages of one true positive prefix, starting after its
own substituted pin guess. -/
noncomputable abbrev stages {dim box lanes choices supply : ℕ} {id : TableEntry dim box lanes choices supply → ℕ}
    (S : PositiveTeam id gen n w) (p : S.Prefix) :=
  (SignedPrep.visitsEquiv id S.pub (install gen n S.routines)
    (S.pins p.1).val.2.1 (S.pins p.1).val.2.2).symm p.2

/-- The actual public registers, RAM and owned histories for a simultaneous
tuple of returning positive preparations. -/
noncomputable abbrev ownedScans (S : Fin (R+1) → PositiveTeam id gen n w) (p : ∀ u, (S u).Prefix) :=
  SignedPrep.ownedHistory ar (fun u => (S u).pub) (fun u => install gen n (S u).routines)
    (fun u => ((S u).stages (p u)).constants.val.2.1) (fun u => ((S u).stages (p u)).constants.val.2.2)
    (fun u => ((S u).stages (p u)).owned)

end RoutingISA.Evaluator.PositiveTeam

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM CellDispatch CompactMachine CellMacro.Generator BorderVNP.Cube

variable {ar : CubeArena.Layout} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {gen : Fragment IO} {n w R : ℕ}

/-- All chronological stages of one true positive prefix, starting after its
own substituted pin guess. -/
noncomputable abbrev visited {dim box lanes choices supply : ℕ} {id : TableEntry dim box lanes choices supply → ℕ}
    (S : PinStart gen n w) (p : S.Prefix id) :=
  (SignedPrep.visitsEquiv id S.pub (install gen n S.routines)
    (S.pins p.1).val.2.1 (S.pins p.1).val.2.2).symm p.2

/-- The actual public registers, RAM and owned histories for a simultaneous
tuple of returning positive preparations. -/
noncomputable abbrev ownedVisits (S : Fin (R+1) → PinStart gen n w) (p : ∀ u, (S u).Prefix id) :=
  SignedPrep.ownedHistory ar (fun u => (S u).pub) (fun u => install gen n (S u).routines)
    (fun u => ((S u).visited (p u)).constants.val.2.1) (fun u => ((S u).visited (p u)).constants.val.2.2)
    (fun u => ((S u).visited (p u)).owned)

end RoutingISA.Evaluator.PinStart

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube Physical Scatter TeamRows Scatter.Assignment FiniteEvaluator
open CellDispatch CompactMachine CellMacro.Generator ScheduleClock PositiveTeam DiagonalTallyCellReports

section Bare

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {receive : ℕ → Fin (R+1)} {origin stride : ℕ}
    {hist : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext wire D pp lp receive origin stride hist pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    {a : SignedTaskArena.Layout} {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    {gen : Fragment IO} (S : Fin (R+1) → PinStart gen n w) (p : ∀ u, (S u).Prefix id)
    {decl : LengthDeclaration a.cube.n a.cube.header.d} {group : Fin a.cube.header.d → Fin (R+1)}
    {A : Type*} [Fintype A] (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d)
    (recv : A → Fin a.cube.cells) (width : A → ℕ)
    {template : DiagonalTallyPacketEmit.Frame} {count : ℕ}
    {offsets live ports bundles b description ctl u₀ v₀ k : ℕ}
    {l : ReportLayout} {cursor : ReportCursor} {cs : List (ReportCell l)}
    (bundleOwner : Fin bundles → Fin a.cube.cells) (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {Site : Type}

set_option quotPrecheck false
local notation "own" => greedyOwner R a.cube.b a.cube.s label recv width
local notation "F" => PinStart.ownedVisits (ar:=a.cube) S p

set_option maxHeartbeats 800000 in
/-- Read the common selector's physical owner directly on every earlier
owned-scan result, before the private report source is chosen. Independent
team RAM images can contain different data away from the schedule. -/
theorem SharedWriters.bare_received_owner (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) a.cube.header.blocks a.cube.K a.cube.h decl group)
    (handoff : OwnedHandoff f g src a.cube decl group template id count F)
    {q : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) own}
    (receipt : ObservedOwned a.cube decl group F own (f.receivedRows g group) q) (u : Fin (R+1))
    {bits : ℕ} {rr rt : Bank w} {initial last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory a.cube.n bits (hist u).pub (hist u).macros rr initial es rt last)
    (data : DataReady (hist u).pub W.dataInput)
    (records : (DataWriter.layout (readings (hist u).pub) (readings W.dataInput)).output=a.cube.records)
    (source : src u=readings W.sharedInput) (profile : ℕ → ℕ) :
    let V := (S u).visited (p u)
    let head := readings (S u).pub 0
    NativeEntry a.cube head ctl decl.1 R profile (readings initial) (readings W.dataInput) →
    GroupWeights.PhysicalImage (LocalRow.weightLayout a.cube head decl.1.val) profile
      a.cube.header.blocks a.cube.b a.cube.K a.cube.h decl label recv width →
    ∀ c : Fin a.cube.cells, readings V.owned.val.2.2 (a.cube.hostDirectory+2*c.val)=
      (own q.1 (label c (chosen a.cube.b a.cube.s q.1))).val := by
  intro V head entry physical c
  have pubEq : (S u).pub=(hist u).pub := handoff.pub u
  have frame : head=readings (hist u).pub 0 := congrFun (congrArg readings pubEq) 0
  have keep := writer.owned_host_retention symbols handoff receipt u W data records source profile (frame ▸ entry)
  have pass : passesLengths a.cube.b a.cube.s q.1 decl := (passesLengths_iff ..).mpr receipt.observed.1.symm
  obtain ⟨scheduled,sched,_⟩ := entry.image
  let banks := a.cube.cellWriter head ctl decl.1
  have picked := selected_cell_owner q.1 pass label recv width (cell_schedule_layout a.cube head ctl R decl.1)
    sched physical c
  have positive : 0<a.cube.header.d := Nat.zero_lt_of_lt (label c decl.1).isLt
  have stored := (banks.written_at scheduled (show c.val < banks.cells from c.isLt)).1
  exact (a.retainedOwner entry keep c).trans
    ((a.cube.receivingOwner_eq head ctl decl.1 R profile scheduled sched positive c.val c.isLt).symm.trans
      (stored.symm.trans picked))

set_option maxHeartbeats 1600000 in
/-- Every complete positive team tuple on its recovered selector and routed
cube assignment has the true global row count, order and owner word on the
actual post-memory of each team. The native report scanner can return any
count or use assignment on its received cells. -/
theorem SharedWriters.bare_owner_roster (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) a.cube.header.blocks a.cube.K a.cube.h decl group)
    (handoff : OwnedHandoff f g src a.cube decl group template id count F)
    {q : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) own}
    (receipt : ObservedOwned a.cube decl group F own (f.receivedRows g group) q) (u : Fin (R+1))
    {bits : ℕ} {rr rt : Bank w} {initial last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory a.cube.n bits (hist u).pub (hist u).macros rr initial es rt last)
    (data : DataReady (hist u).pub W.dataInput)
    (records : (DataWriter.layout (readings (hist u).pub) (readings W.dataInput)).output=a.cube.records)
    (source : src u=readings W.sharedInput) (profile : ℕ → ℕ) :
    let V := (S u).visited (p u)
    let head := readings (S u).pub 0
    let rows := a.controlRows u.val head offsets ctl live ports
    let H := a.openInputs u.val head offsets ctl live ports bundles b bundleOwner header
    let report := readings V.reports.val.2.2
    let fr := FragmentRows.Layout.fromFrame head report
    let parts := (argumentVisitsEquiv (S u).pub (install gen n (S u).routines)
      V.reports.val.2.1 V.reports.val.2.2).symm V.arguments
    NativeEntry a.cube head ctl decl.1 R profile (readings initial) (readings W.dataInput) →
    GroupWeights.PhysicalImage (LocalRow.weightLayout a.cube head decl.1.val) profile
      a.cube.header.blocks a.cube.b a.cube.K a.cube.h decl label recv width →
    a.OpenRoom head offsets ctl live ports bundles (2^b) w →
    OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2) →
    OpenSuffix.Ready H head (readings V.owned.val.2.2) w →
    PreparedReportInput (S u).pub V.controls.val.2.2 cs cursor description →
    ReportAllocation a.before a.after (a.cube.cellWriter head ctl decl.1) l cs cursor →
    a.SparsePlacement head ctl → fr.Fits w report → report (head+92)=ctl →
    (∀ j : Fin 37, report (ctl+j.val)=a.controls j.val) → fr.host.count=a.cube.cables →
    report (head+9)≤a.cube.maxRows → report (head+11)=a.cube.cells → a.endAddress w u₀ v₀ k<2^w →
    ∀ (placed : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
      (packet : SparseCallInput (S u).pub parts.2.1.val.2.2),
    ProducedRoster a rows (readings parts.1.val.2.2) placed geom extra packet →
    (∀ c : Fin a.cube.cells, readings V.owned.val.2.2 (a.cube.hostDirectory+2*c.val)=
      (own q.1 (label c (chosen a.cube.b a.cube.s q.1))).val) ∧
    OwnerTable (S u).pub (p u).2.val.2.2 ⟨u.val,a.before.limit,a.cube.cells⟩
      (ownerWord (fun c : Fin a.cube.cells => own q.1 (label c (chosen a.cube.b a.cube.s q.1)))) := by
  intro V head rows H report fr parts entry physical room position ready seed alloc place fit ptr words cables raw cells high
    placed geom extra packet produced
  have pubEq : (S u).pub=(hist u).pub := handoff.pub u
  have frame : head=readings (hist u).pub 0 := congrFun (congrArg readings pubEq) 0
  have keep := writer.owned_host_retention symbols handoff receipt u W data records source profile (frame ▸ entry)
  have pass : passesLengths a.cube.b a.cube.s q.1 decl := (passesLengths_iff ..).mpr receipt.observed.1.symm
  constructor
  · exact writer.bare_received_owner S p label recv width symbols handoff receipt u W data records source profile entry physical
  have roster := selected_ownerTable_on_visits label recv width q.1 bundleOwner header V pass physical entry keep
    room position ready seed alloc place fit ptr words cables raw cells high placed geom extra packet produced
  let E := SignedPrep.visitsEquiv id (S u).pub (install gen n (S u).routines)
    ((S u).pins (p u).1).val.2.1 ((S u).pins (p u).1).val.2.2
  change OwnerTable _ (E (E.symm (p u).2)).val.2.2 _ _ at roster
  rw [E.apply_symm_apply] at roster
  exact roster

end Bare

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {receive : ℕ → Fin (R+1)} {origin stride : ℕ}
    {hist : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext wire D pp lp receive origin stride hist pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    {a : SignedTaskArena.Layout} {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    {gen : Fragment IO} (S : Fin (R+1) → PositiveTeam id gen n w) (p : ∀ u, (S u).Prefix)
    {decl : LengthDeclaration a.cube.n a.cube.header.d} {group : Fin a.cube.header.d → Fin (R+1)}
    {A : Type*} [Fintype A] (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d)
    (recv : A → Fin a.cube.cells) (width : A → ℕ)
    {template : DiagonalTallyPacketEmit.Frame} {count : ℕ}
    {offsets live ports bundles b description ctl u₀ v₀ k : ℕ}
    {l : ReportLayout} {cursor : ReportCursor} {cs : List (ReportCell l)}
    (bundleOwner : Fin bundles → Fin a.cube.cells) (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {Site : Type}

set_option quotPrecheck false
local notation "own" => greedyOwner R a.cube.b a.cube.s label recv width
local notation "F" => ownedScans (ar:=a.cube) S p

set_option maxHeartbeats 1600000 in
/-- Every complete positive team tuple on its recovered selector and routed
cube assignment has the true global row count, order and owner word on the
actual post-memory of each team. The native report scanner can return any
count or use assignment on its received cells. -/
theorem SharedWriters.positive_owner_roster (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) a.cube.header.blocks a.cube.K a.cube.h decl group)
    (handoff : OwnedHandoff f g src a.cube decl group template id count F)
    {q : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) own}
    (receipt : ObservedOwned a.cube decl group F own (f.receivedRows g group) q) (u : Fin (R+1))
    {bits : ℕ} {rr rt : Bank w} {initial last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory a.cube.n bits (hist u).pub (hist u).macros rr initial es rt last)
    (data : DataReady (hist u).pub W.dataInput)
    (records : (DataWriter.layout (readings (hist u).pub) (readings W.dataInput)).output=a.cube.records)
    (source : src u=readings W.sharedInput) (profile : ℕ → ℕ) :
    let V := (S u).stages (p u)
    let head := readings (S u).pub 0
    let rows := a.controlRows u.val head offsets ctl live ports
    let H := a.openInputs u.val head offsets ctl live ports bundles b bundleOwner header
    let report := readings V.reports.val.2.2
    let fr := FragmentRows.Layout.fromFrame head report
    let parts := (argumentVisitsEquiv (S u).pub (install gen n (S u).routines)
      V.reports.val.2.1 V.reports.val.2.2).symm V.arguments
    NativeEntry a.cube head ctl decl.1 R profile (readings initial) (readings W.dataInput) →
    GroupWeights.PhysicalImage (LocalRow.weightLayout a.cube head decl.1.val) profile
      a.cube.header.blocks a.cube.b a.cube.K a.cube.h decl label recv width →
    a.OpenRoom head offsets ctl live ports bundles (2^b) w →
    OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2) →
    OpenSuffix.Ready H head (readings V.owned.val.2.2) w →
    PreparedReportInput (S u).pub V.controls.val.2.2 cs cursor description →
    ReportAllocation a.before a.after (a.cube.cellWriter head ctl decl.1) l cs cursor →
    a.SparsePlacement head ctl → fr.Fits w report → report (head+92)=ctl →
    (∀ j : Fin 37, report (ctl+j.val)=a.controls j.val) → fr.host.count=a.cube.cables →
    report (head+9)≤a.cube.maxRows → report (head+11)=a.cube.cells → a.endAddress w u₀ v₀ k<2^w →
    ∀ (placed : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
      (packet : SparseCallInput (S u).pub parts.2.1.val.2.2),
    ProducedRoster a rows (readings parts.1.val.2.2) placed geom extra packet →
    OwnerTable (S u).pub ((S u).postMemory (p u)) ⟨u.val,a.before.limit,a.cube.cells⟩
      (ownerWord (fun c : Fin a.cube.cells => own q.1 (label c (chosen a.cube.b a.cube.s q.1)))) := by
  intro V head rows H report fr parts entry physical room position ready seed alloc place fit ptr words cables raw cells high
    placed geom extra packet produced
  exact (SharedWriters.bare_owner_roster (fun u => (S u).start) p label recv width bundleOwner header writer
    symbols handoff receipt u W data records source profile entry physical room position ready seed alloc place fit ptr
    words cables raw cells high placed geom extra packet produced).2

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalPrefixRegistration
section
/-! # Applying an issued prefix on the positive run that owns its first-stage state -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM RoutingISA

/-- The issued local continuation has been built on a particular physical
ownership return. It may now be read on the original processor that reaches
that same public register bank, event sequence and memory. -/
structure RegisteredOriginalPrefix {w : ℕ}
    (active issued : (Arg → Word w) × List (TeamRAM.Event w) × Bank w × Memory w) (result : Prop) : Prop where
  /-- Read the prepared result on the named original prefix once the decoder
      has identified its complete return with the issued one. -/
  atSource : active=issued → result

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBareOwnedHandoff
section
/-! # Carrying the observed transmission into the original native owned scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep RoutingISA.Transmission
open RoutingISA.CompactMachine CellMacro.Generator BorderVNP.Cube BorderVNP.Cube.Physical Routing
open scoped Classical

variable {R n w : ℕ} (ar : CubeArena.Layout)
    {gen : Fragment IO} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    (U : Fin (R+1) → PinStart gen n w) (a : ∀ u, (U u).Prefix id)
    (H : Fin (R+1) → TeamHistory w)
local notation3 (prettyPrint := false) "V(" u ")" => (U u).visited (a u)
local notation3 (prettyPrint := false) "F" => PinStart.ownedVisits (ar:=ar) U a

variable (pub : ∀ u, (U u).pub=(H u).pub)
    (macEq : ∀ u, RoutingISA.CompactMachine.install gen n (U u).routines=(H u).macros)
    (routed : ∀ u, (H u).history.val.2=((U u).visited (a u)).routing.val.2)

private theorem runAt {p p' : Arg → Word w} {q q' : TeamOpcode.Macros w 8} {bs bs' : Bank w} {m m' : Memory w}
    {code : Code} {events : List (TeamRAM.Event w)} {last : Bank w} {saved : Memory w}
    (hp : p=p') (hq : q=q') (hs : (bs,m)=(bs',m')) (run : Runs p q code bs m events last saved) :
    Runs p' q' code bs' m' events last saved := by
  obtain rfl := hp
  obtain rfl := hq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hs
  exact run

include pub macEq routed in
/-- The installer recorded in a complete native preparation is a true run
from the public transition's exact returned registers and memory. -/
theorem installed_on_bare (u : Fin (R+1)) :
    ∃ es, Runs (H u).pub (H u).macros (CubeConstants.install id) (H u).history.val.2.1 (H u).history.val.2.2
      es ((F).initialRegs u) ((F).input u) := by
  refine ⟨(V(u)).constants.val.1,?_⟩
  exact runAt (pub u) (macEq u) (routed u).symm (V(u)).constants.property

/-- Relabeling the inputs of a joint owned scan along equal functions
preserves every chronological event and both of its output arrays. -/
private theorem ownedHistory_transport
    {p p' : Fin (R+1) → Arg → Word w} {m m' : Fin (R+1) → TeamOpcode.Macros w 8}
    {b b' : Fin (R+1) → Bank w} {h h' : Fin (R+1) → Memory w}
    (pubEq : p=p') (macEq : m=m') (regsEq : b=b') (memEq : h=h') (z : OwnedRuns ar p m b h) :
    ∃ z' : OwnedRuns ar p' m' b' h', ownedHistory ar p' m' b' h' z'=ownedHistory ar p m b h z := by
  subst p'; subst m'; subst b'; subst h'
  exact ⟨z,rfl⟩

include pub macEq routed in
/-- The canonical constant table installer used by the physical owned
equivalence reaches exactly the state of the original chronological
preparation. The resulting joint owned run carries every native event. -/
theorem bare_owned_after_install
    (canonical : ∀ u, Returns (CubeConstants.install id) (H u).pub (H u).macros (H u).history.val.2.1 (H u).history.val.2.2) :
    let p := fun u => (H u).pub
    let m := fun u => (H u).macros
    let b := fun u => (canonical u).val.2.1
    let h := fun u => (canonical u).val.2.2
    ∃ z : OwnedRuns ar p m b h, ownedHistory ar p m b h z=F := by
  intro p m b h
  have states (u : Fin (R+1)) : (V(u)).constants.val.2=(canonical u).val.2 := by
    obtain ⟨es,run⟩ := installed_on_bare ar U a H pub macEq routed u
    let actual : Returns (CubeConstants.install id) (H u).pub (H u).macros (H u).history.val.2.1 (H u).history.val.2.2 :=
      ⟨(es,(F).initialRegs u,(F).input u),run⟩
    have empty : (canonical u).val.1.flatMap TeamRAM.Event.choices=[] := List.flatMap_eq_nil_iff.mpr fun v hv =>
      ((canonical u).property.unsigned_events (CubeConstants.install_unsigned id).1 v hv).1
    have native := (CubeConstants.install id).nativeOnly_of_unsigned (CubeConstants.install_unsigned id).1
    have same := return_eq_of_empty (H u).pub (H u).macros native (canonical u) actual empty
    exact congrArg (fun z => z.val.2) same.symm
  exact ownedHistory_transport ar (funext pub) (funext macEq) (funext fun u => congrArg Prod.fst (states u))
    (funext fun u => congrArg Prod.snd (states u)) fun u => (V(u)).owned

variable {r t d link inner : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {receive : ℕ → Fin (R+1)} {origin stride : ℕ}
    {pins : Fin (R+1) → Pins.Layout} {f : ReturnedDelivery G pin ext wire D pp lp receive origin stride H pins}
    {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {decl : LengthDeclaration ar.n ar.header.d}
    {group : Fin ar.header.d → Fin (R+1)} {template : DiagonalTallyPacketEmit.Frame} {count : ℕ}

include pub routed in
/-- Reuse the actual fitted scanner words, pointer layout and complete
constant table from the received wire image. The handoff into the original
tuple uses its own recorded constant-installer run. -/
theorem OwnedHandoff.onBareVisits {prior : TeamRows.Returns (Fin (R+1)) ar w}
    (old : OwnedHandoff f g src ar decl group template id count prior)
    (sameMacro : ∀ u, RoutingISA.CompactMachine.install gen n (U u).routines = (H u).macros) :
    OwnedHandoff f g src ar decl group template id count (PinStart.ownedVisits (ar:=ar) U a) := by
  refine ⟨pub,?_,old.banks,old.spacing,old.room,old.table,old.frame,old.source,old.fits,old.fields,?_⟩
  · exact sameMacro
  · exact installed_on_bare ar U a H pub sameMacro routed

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBootedOriginalOwnedBanks
section
/-! # Depositing the deployed boot fields on a joint prefix's actual owned banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator ProcessorSlots

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)} (sa : SignedTaskArena.Layout)
    {decl : LengthDeclaration sa.cube.n sa.cube.header.d} {group : Fin sa.cube.header.d → Fin (R+1)}
    {owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks → Selector sa.cube.n sa.cube.K sa.cube.h) →
      Fin sa.cube.header.d → Fin (R+1)} {template : Frame} {rows : ℕ}

open CellMacro.Generator RoutingISA.CompactMachine RoutingISA.Evaluator RoutingISA.Pins JointHeader SignedTaskArena
open PackedHistoryCircuit

variable {pub : Fin (R+1) → Arg → Word w}
  {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
  (B : (u : Fin (R+1)) → BootedPinStart SparseExterior.driver G pub reg args pin ext u)
  (active : (u : Fin (R+1)) → (B u).start.Prefix sa.id) (u : Fin (R+1))
local notation3 (prettyPrint := false) "history" => PinStart.ownedVisits (ar:=sa.cube) (fun t => (B t).start) active
local notation3 (prettyPrint := false) "V" => PinStart.visits sa.id (fun t => (B t).start) (active u)
local notation3 (prettyPrint := false) "afterPin" => ((B u).pins (active u).1).val.2
set_option maxRecDepth 7500
set_option maxHeartbeats 2200000

/-- The complete boot, arbitrary local pin, public geometry and absolute
seven-word directory describe this very team's reached owned stage.
The two conclusions use the identical joint prefix consumed by the
physical post-call certificate, before any private report is checked. -/
theorem SharedWriters.banks_on_original_owned
    (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) sa.cube.header.blocks sa.cube.K sa.cube.h decl group)
    (handoff : OwnedHandoff f g src sa.cube decl group template sa.id rows history)
    {q : NativeAssignments.Routed (b:=sa.cube.b) (s:=sa.cube.s) owners}
    (observed : ObservedOwned sa.cube decl group history owners (f.receivedRows g group) q)
    (A : StartupArena) {entries indices res side blocks hdrCap digits : ℕ}
    (p : PositiveFields res side blocks hdrCap sa.cube.teams sa.dim digits)
    (copies : entries*w≤A.copied) (index : indices≤A.count)
    (posI : (args u).ibase=A.ibase) (posH : (args u).hbase=A.hbase) (frame : (pub u 0).val=A.frame)
    (size : A.header=PositiveFields.width res side blocks hdrCap sa.cube.teams sa.dim digits)
    (seed : HeaderSeed sa p (pub u) (rawAddress A res side blocks hdrCap) u.val (B u).memory)
    {o fresh dest clock : ℕ} {out : Fin o → ℕ} {trace : List (TeamRAM.Event w)} {endReg : Bank w} {geo : Memory w}
    (geometry : GeometryReturn (pub u) (install SparseExterior.driver n (B u).start.routines) afterPin.1 afterPin.2
      fresh dest clock out trace endReg geo)
    (geometryAbove : A.next ≤ fresh) (outputAbove : A.next ≤ dest)
    {edges cells desc gap : ℕ} (directory : List Packing.Directory.Row) (placed : Memory w)
    (placement : (Packing.RoutingOutputs.privateLayout A.frame dest edges cells D.entries desc gap).Image
      (readings geo) D.entries (readings placed))
    {s z : Bank w} {after : Memory w} {es}
    (W : WriterHistory sa.cube.n (Tally.selectorWidth sa.cube.n sa.cube.K sa.cube.h) (pub u)
      (install SparseExterior.driver n (B u).start.routines) s (Packing.Directory.ISA.publish placed A.frame A.next directory) es z after)
    (accepted : ReturnedWriters sa.cube D pp lp owner decl group (pins u) W)
    (atSource : src u=readings W.sharedInput) (secondary : A.next≤ sa.cube.header.header) :
    ReaderKept A entries indices (B u).memory afterPin.2 (V).owned.val.2.2 ∧
      HeaderSeed sa p (pub u) (rawAddress A res side blocks hdrCap) u.val (V).owned.val.2.2 := by
  have unchanged (j : ℕ) (early : j<A.next) : geo j=preparedMemory
      (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase) (extendGuess (active u).1) (B u).memory
      (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase).count j := by
    rw [geometry.preserved j (early.trans_le geometryAbove),((B u).outputs (active u).1).2.2.2.2]
    rfl
  exact writer.boot_to_owned sa args reg u (B u) A p (active u).1 copies index posI posH frame size seed
    geo (B u).memory (B u).out (B u).trace (B u).boot unchanged directory placed placement outputAbove
    W accepted secondary atSource symbols handoff observed

/-- Source and output of the original returning writer at a chosen team's
local prefix. The names of the physical directory and all addressed private
and public writes stay visible when this proposition is specialized to a
deployed tape. -/
abbrev BootedPinStart.ReturnedWriterReadback (A : StartupArena)
    {res side blocks hdrCap digits : ℕ} (fields : PositiveFields res side blocks hdrCap sa.cube.teams sa.dim digits)
    (D₀ : Packing.Directory.Layout) (fresh dest edges cells outputs entryWords indices : ℕ) : Prop :=
  ∀ {wire : WireLayout (R+1) r link} {pp₀ lp₀ : ℕ → ℕ × ℕ} {holder : ℕ → Fin (R+1)}
    {callBase spacing : ℕ} {hist : Fin (R+1) → TeamHistory w} {locations : Fin (R+1) → Pins.Layout}
    {del : ReturnedDelivery G pin ext wire D₀ pp₀ lp₀ holder callBase spacing hist locations}
    {shared : SharedRows.Layout} {prior : Fin (R+1) → ℕ → ℕ} {lead : Fin (R+1)}
    {lengths : LengthDeclaration sa.cube.n sa.cube.header.d} {groups : Fin sa.cube.header.d → Fin (R+1)}
    {who : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks → Selector sa.cube.n sa.cube.K sa.cube.h) →
      Fin sa.cube.header.d → Fin (R+1)}
    {proto : Frame} {nRows : ℕ} {original : NativeAssignments.Routed (b:=sa.cube.b) (s:=sa.cube.s) who},
    SharedWriters del shared prior →
    SymbolFrame shared (prior lead) sa.cube.header.blocks sa.cube.K sa.cube.h lengths groups →
    OwnedHandoff del shared prior sa.cube lengths groups proto sa.id nRows history →
    ObservedOwned sa.cube lengths groups history who (del.receivedRows shared groups) original →
    ∀ {clock : ℕ} {values : Fin outputs → ℕ} {trace : List (TeamRAM.Event w)} {endReg : Bank w} {geo : Memory w},
    GeometryReturn (pub u) (install SparseExterior.driver n (B u).start.routines) afterPin.1 afterPin.2
      fresh dest clock values trace endReg geo →
    ∀ {gap : ℕ} {placed : Memory w},
    (Packing.RoutingOutputs.privateLayout A.frame dest edges cells D₀.entries D₀.description gap).Image
      (readings geo) D₀.entries (readings placed) →
    ∀ {s z : Bank w} {after : Memory w} {es : List (TeamRAM.Event w)}
      (W₁ : WriterHistory sa.cube.n (Tally.selectorWidth sa.cube.n sa.cube.K sa.cube.h) (pub u)
        (install SparseExterior.driver n (B u).start.routines) s
        (Packing.Directory.ISA.publish placed A.frame A.next (D₀.directory pp₀ lp₀)) es z after),
    ReturnedWriters sa.cube D₀ pp₀ lp₀ holder lengths groups (locations u) W₁ →
    prior u=readings W₁.sharedInput →
    ReaderKept A entryWords indices (B u).memory afterPin.2 (V).owned.val.2.2 ∧
      HeaderSeed sa fields (pub u) (rawAddress A res side blocks hdrCap) u.val (V).owned.val.2.2

end TeamContraction

end BorderVNP
end Computability
end OAI
end
