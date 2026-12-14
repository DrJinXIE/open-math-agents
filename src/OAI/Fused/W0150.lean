-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0135
import OAI.Computability.BorderVNP.PackedFinalAssignedRetained
import OAI.Fused.W0102
import OAI.Fused.B0338
import OAI.Computability.BorderVNP.DiagonalSignedReportEntry
import OAI.Fused.W0095
import OAI.Fused.W0076
import OAI.Computability.BorderVNP.PackedFinalCellSupplement
import OAI.Fused.B0267
import OAI.Fused.W0101
import OAI.Fused.B0384a
import OAI.Fused.W0105
import OAI.Fused.W0134
import OAI.Fused.W0132
import OAI.Fused.W0067a
import OAI.Fused.W0112
import OAI.Fused.W0113
import OAI.Fused.W0120
import OAI.Fused.W0036
import OAI.Fused.B0339
import OAI.Fused.B0370x1

-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveGuardedReports
section
/-! # Passing native reports of every genuinely guarded original routed core -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Filter Crossing Packing Packing.CellAddresses Packing.BottomReports Packing.Inherited
open Site.Programs CellSparse DiagonalTallyCellReports TeamScales
open scoped Classical

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

/-- Source and size hypotheses for the actual retained, owner-numbered
directories and the genuine bottom bundles in each frozen received row. -/
structure ReceivedBounds {T C D ns : ℕ} {P J : Type} [Fintype P] [Fintype J] {bits : P → ℕ}
    {layout : Fin T → ReportLayout} (R : ReceivedRows layout C) (N : Network D P bits)
    (cell : N.Site → Fin C) (siteID : N.Site ↪ Fin ns) (owner : Fin ns → ℕ) (state : Site.Programs N)
    (host : J ↪ N.Site) (bundle : J → Bundle) (origins : Fin C → List J)
    (M E Z high table rows digitBound : ℕ) : Prop where
  ownerID : ∀ v,owner (siteID v)=(cell v).val
  incoming : ∀ v,(state v).program.incoming=Packing.Inherited.incoming N v
  schema : ∀ v,(state v).program.Schema
  locality : ∀ v,(state v).program.Local
  relative : ∀ v,(state v).program.RelativeBoxes
  unsigned : ∀ v,(state v).program.SignFree
  publicLoad : ∀ c : Fin C,Shortening.localRecords N false (fun v => (state v).program.staticNodes)
    (fun v => (state v).program.expandedLoad) (fun v => (cell v).val=c.val) ≤ M
  expandedLoad : ∀ c : Fin C,Shortening.localRecords N true (fun v => (state v).program.staticNodes)
    (fun v => (state v).program.expandedLoad) (fun v => (cell v).val=c.val) ≤ M
  gadgetCount : ∀ u,(layout u).gadgets ≤ M+1
  countWidth : ∀ u,(layout u).countWidth ≤ M+1
  widthBound : ∀ u,(layout u).countWidth ≤ digitBound
  digitFit : ∀ u,M < 2^(layout u).countWidth
  space : ∀ u,3*M+(layout u).gadgets*(layout u).countWidth ≤ E
  scalars : ∀ v,(state v).program.ScalarBound Z
  rowSize : ∀ v,(state v).program.RowBound rows
  tableSize : ∀ v,(state v).program.TableBound table
  split : ∀ v,(state v).program.SplitFields (4*(M+E+1)^3) high
  ids : ∀ u i v, v ∈ FinalCell.sites siteID owner (R.order ⟨u,i⟩).val →
    ∀ fs∈(state v).program.boxes,∀ f∈fs,f.IDRange (layout u).gadgets
  retained : RetainedBirths N (fun v => (cell v).val) (fun v => (state v).program) siteID host bundle
  unique : ∀ c,(origins c).Nodup
  belongs : ∀ c j,j ∈ origins c → (cell (host j)).val=c.val
  copies : ∀ c j,j ∈ origins c → 0<(bundle j).header.copies ∧ 0<(bundle j).header.stride
  uses : ∀ u i,(((R.cells u).get i).bundles.map ReportBundle.useCount).sum =
    (((origins (R.order ⟨u,i⟩)).map bundle).map Bundle.useBits).sum

/-- After the true native core guards pass, every real cell in its owner's
native report batch is passing. The private time bound applies to all
proposed report spellings and the radius and word-width schedule is uniform
over the core, the padding, and the choice of route. -/
theorem eventually_guarded_reports (table rows B j coeff k : ℕ) (enough : 9≤rows) :
    ∃ ω : ℝ,0<ω ∧ ∀ᶠ order : ℕ in atTop, ∀ r M E w Z high : ℕ,
      1≤r → (r:ℝ)≤2^((order:ℝ)^ω) → M≤TeamScales.width order (1/5) → E≤TeamScales.width order (1/4) →
      0<w → w≤order → high.size+1≤B*(logWidth r order+1)^j → 3*M+Z≤4*(M+E+1)^3 →
      ∀ {T C D ns ne np n d blocks b h K s : ℕ} {P J Team : Type} [Fintype P] [Fintype J]
        {bits : P → ℕ} {layout : Fin T → ReportLayout} (R : ReceivedRows layout C)
        (N : Network D P bits) (cell : N.Site → Fin C) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
        (portID : P ↪ Fin np) (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
        (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits) (owner : Fin ns → ℕ)
        (host : J ↪ N.Site) (bundle : J → Bundle) (origins : Fin C → List J),
      ReceivedBounds R N cell siteID owner state host bundle origins M E Z high table rows (coeff*(logWidth r order+1)^k) →
      ∀ (q : Routed (b:=b) (s:=s) owners) (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool),
      GuardedCores N cell siteID edgeID portID state owners slot ports owner (R.countReports N cell state) q raw →
      ∀ u A, A ∈ R.assigned N cell siteID edgeID portID state owners slot ports owner (fun c => (origins c).map bundle)
        q raw u → A.Passing w order := by
  obtain ⟨ω,pos,event⟩ := FinalCell.eventually_retained_passing table rows B j coeff k enough
  refine ⟨ω,pos,?_⟩
  filter_upwards [event] with order valid
  intro r M E w Z high hr hω hM hE hw hwn bound size T C D ns ne np n d blocks b h K s P J Team instP instJ
    bits layout R N cell siteID edgeID portID state owners slot ports owner host bundle origins good q raw guard u A inList
  let bottom := fun c => (origins c).map bundle
  let key := fun v => (cell v).val
  let progs := fun v => (state v).program
  let row := R.assignedAt N cell siteID edgeID portID state owners slot ports owner bottom q raw
  change A ∈ List.ofFn (row u) at inList
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp inList
  let c := R.order ⟨u,i⟩
  let widths := FinalReports.bank_sizes N cell progs c
  let g := privateWires N cell (placedSize N state) c (raw c) ∘ Fin.cast widths.1
  let a := privateStaging N cell (placedSize N state) c (raw c) ∘ Fin.cast widths.2.1
  let x := pathSupply N cell edgeID portID owners slot ports q c ∘ Fin.cast widths.2.2
  have sg := sortedDirectory_signFree N key siteID edgeID portID owner progs c.val
    (countFields (FinalCell.countBase N key progs c.val) (layout u).gadgets (layout u).countWidth) good.unsigned
  have observed := R.assignedAt_observed N cell siteID edgeID portID state owners slot ports owner bottom q raw u i (guard.2 c)
  have pre : CellAddresses.bank N key c.val (fun v => (progs v).size) g a x = (row u i).pre := by
    change List.ofFn g ++ (List.ofFn a ++ List.ofFn x)=List.ofFn (Fin.append g a)++List.ofFn x
    rw [List.ofFn_fin_append,List.append_assoc]
  exact valid r M E w Z high hr hω hM hE hw hwn bound size N key siteID edgeID portID owner progs c.val
    ((R.cells u).get i) host bundle (origins c) good.ownerID good.incoming good.schema good.locality good.relative
    (good.publicLoad c) (good.expandedLoad c) (good.gadgetCount u) (good.countWidth u) (good.widthBound u)
    (good.digitFit u) (good.space u) (fun v _ => good.scalars v) (fun v _ => good.rowSize v) good.tableSize good.split
    (good.ids u i) good.retained (good.unique c) (good.belongs c) (good.copies c) (good.uses u i)
    g a x (row u i).observations sg (pre.symm ▸ observed)

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReceivedReportExtent
section
/-! # The true sparse-call size on an arbitrary report spelling -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing Packing.CellAddresses Packing.BottomReports Packing.Inherited
open Site.Programs CellSparse DiagonalTallyCellReports RoutingISA

variable {T C D ns : ℕ} {P J : Type} [Fintype P] [Fintype J] {bits : P → ℕ} {layout : Fin T → ReportLayout}
    (R : ReceivedRows layout C) (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (owner : Fin ns → ℕ) (state : Site.Programs N)
    (host : J ↪ N.Site) (bundle : J → Bundle) (origins : Fin C → List J)
    {M E Z high table rows digitBound : ℕ}
    (bound : ReceivedBounds R N cell siteID owner state host bundle origins M E Z high table rows digitBound)
    (u : Fin T) (i : Fin (R.cells u).length)

include bound in
/-- Counts and expanded uses in the tail are allocated on the received cell before
their bits are guessed. Replacing the whole report tape, even by values which
subsequently fail the validator, preserves the full sparse call's resource bounds. -/
theorem ReceivedBounds.fieldInputs (field : SparseExterior.Field)
    (width : field.width=suppliedSize N (fun v => (cell v).val) (R.order ⟨u,i⟩).val)
    (len : field.tail.length=((R.cells u).get i).tailWidth) :
    let bs := (origins (R.order ⟨u,i⟩)).map bundle
    (bs.map (fun x => count x.factors)).sum+bs.length ≤ 2*(M+1) ∧
      field.width+field.tail.length ≤ E ∧
      field.tail.length=(layout u).gadgets*(layout u).countWidth+(bs.map Bundle.useBits).sum ∧
      ∀ x ∈ bs, count x.factors ≤ x.header.cap ∧ x.header.copies ≤ 4*(M+E+1)^3 ∧
        x.header.boxBase+x.header.orig+x.header.cap ≤ 4*(M+E+1)^3 := by
  intro bs
  let c := R.order ⟨u,i⟩
  have resource := retained_call_bounds N (fun v => (cell v).val) (fun v => (state v).program) siteID host bundle
    bound.retained c.val M E (layout u).gadgets (layout u).countWidth (origins c) (bound.unique c)
    (bound.belongs c) (bound.copies c) bound.incoming (bound.publicLoad c) (bound.expandedLoad c) (bound.space u)
  have size : field.tail.length=(layout u).gadgets*(layout u).countWidth+(bs.map Bundle.useBits).sum := by
    rw [len,ReportCell.tailWidth,bound.uses u i]
  refine ⟨resource.1,?_,size,resource.2.2⟩
  simpa only [width,size,←Nat.add_assoc] using resource.2.1

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalScheduledGuardedReports
section
/-! # Original unsigned cell reports on the selected true native schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing Packing.CellAddresses Packing.BottomReports Packing.Inherited
open Site.Programs CellSparse DiagonalTallyCellReports TeamScales RoutingISA RoutingISA.TypedBatch
open scoped Classical

set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

/-- Every guarded original route has passing private reports at exactly its
receiving sites. The ordinary cell allowance comes from the same physical
schedule as the sparse input driver, and covers every possible report tail. -/
theorem scheduled_guarded_reports {order r M E w Z high table rows B j coeff k : ℕ}
    (scheduled : Diagonal.PrivateCellBudgetAt 3076 table (B+10) (j+1) rows coeff k order r)
    (hn : 1 ≤ order) (hr : 1≤r) (enough : 9≤rows)
    (hM : M≤TeamScales.width order (1/5)) (hE : E≤TeamScales.width order (1/4))
    (hw : 0<w) (hwn : w≤order) (hhigh : high.size+1≤B*(logWidth r order+1)^j)
    (hz : 3*M+Z≤4*(M+E+1)^3) :
    ∀ {T C D ns ne np n d blocks b h K s : ℕ} {P J Team : Type} [Fintype P] [Fintype J]
        {bits : P → ℕ} {layout : Fin T → ReportLayout} (R : ReceivedRows layout C)
        (N : Network D P bits) (cell : N.Site → Fin C) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
        (portID : P ↪ Fin np) (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
        (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits) (owner : Fin ns → ℕ)
        (host : J ↪ N.Site) (bundle : J → Bundle) (origins : Fin C → List J),
      ReceivedBounds R N cell siteID owner state host bundle origins M E Z high table rows (coeff*(logWidth r order+1)^k) →
      ∀ (q : Routed (b:=b) (s:=s) owners) (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool),
      GuardedCores N cell siteID edgeID portID state owners slot ports owner (R.countReports N cell state) q raw →
      ∀ u A, A ∈ R.assigned N cell siteID edgeID portID state owners slot ports owner (fun c => (origins c).map bundle)
        q raw u → A.Passing w order := by
  intro T C D ns ne np n d blocks b h K s P J Team instP instJ bits layout R N cell siteID edgeID portID state owners slot ports owner host bundle origins good q raw guard u A inList
  let bottom := fun c => (origins c).map bundle
  let key := fun v => (cell v).val
  let progs := fun v => (state v).program
  let row := R.assignedAt N cell siteID edgeID portID state owners slot ports owner bottom q raw
  change A ∈ List.ofFn (row u) at inList
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp inList
  let c := R.order ⟨u,i⟩
  let widths := FinalReports.bank_sizes N cell progs c
  let g := privateWires N cell (placedSize N state) c (raw c) ∘ Fin.cast widths.1
  let a := privateStaging N cell (placedSize N state) c (raw c) ∘ Fin.cast widths.2.1
  let x := pathSupply N cell edgeID portID owners slot ports q c ∘ Fin.cast widths.2.2
  have sg := sortedDirectory_signFree N key siteID edgeID portID owner progs c.val
    (countFields (FinalCell.countBase N key progs c.val) (layout u).gadgets (layout u).countWidth) good.unsigned
  have observed := R.assignedAt_observed N cell siteID edgeID portID state owners slot ports owner bottom q raw u i (guard.2 c)
  have pre : CellAddresses.bank N key c.val (fun v => (progs v).size) g a x = (row u i).pre := by
    change List.ofFn g ++ (List.ofFn a ++ List.ofFn x)=List.ofFn (Fin.append g a)++List.ofFn x
    rw [List.ofFn_fin_append,List.append_assoc]
  let bs := (origins c).map bundle
  let report := (R.cells u).get i
  let start := FinalCell.countBase N key progs c.val+(layout u).gadgets*(layout u).countWidth
  let reps := countFields (FinalCell.countBase N key progs c.val) (layout u).gadgets (layout u).countWidth
  let reg := CellAddresses.bank N key c.val (fun v => (progs v).size) g a x
  have seen := pre.symm ▸ observed
  have targets := FinalCell.retained_use_cores N key siteID edgeID portID owner good.ownerID progs c.val reps reg
    (origins c) host bundle (fun j => (good.retained j).2.choose) (good.belongs c)
    (fun j _ => (good.retained j).2.choose_spec.1) (fun j _ => (good.retained j).2.choose_spec.2)
    (fun j _ => (good.retained j).1) (by simp [reg,CellAddresses.bank]) seen
  obtain ⟨sum,tail,boxes⟩ := retained_call_bounds N key progs siteID host bundle good.retained c.val M E
    (layout u).gadgets (layout u).countWidth (origins c) (good.unique c) (good.belongs c) (good.copies c)
    good.incoming (good.publicLoad c) (good.expandedLoad c) (good.space u)
  have sizes := FinalCell.supplement_resources N progs key good.incoming (good.expandedLoad c) bs sum tail boxes
  apply FinalCell.assigned_passing N key c.val siteID edgeID portID owner progs report g a x bs (row u i).observations
    w order M hw good.ownerID good.incoming good.schema good.locality good.relative sg seen (good.ids u i)
    (good.expandedLoad c) (good.digitFit u) targets (good.uses u i)
  intro proposed
  let ext := List.ofFn x ++ List.ofFn proposed
  have length : ext.length ≤ E := by
    rw [show ext.length = suppliedSize N key c.val+report.tailWidth by simp [ext,key]]
    simpa only [ReportCell.tailWidth,report,good.uses u i,Nat.add_assoc] using tail
  let task := FinalCell.withWiring (FinalCell.cellInput N key siteID edgeID portID owner progs c.val (layout u).gadgets
    (layout u).countWidth ext) (supplements start bs)
  have cert := FinalCell.wiring_clock_format hn hr enough hM hE hhigh hz N key siteID edgeID portID owner progs
    c.val (layout u).gadgets (layout u).countWidth ext good.ownerID good.incoming good.schema
    (good.publicLoad c) (good.expandedLoad c) (good.gadgetCount u) (good.countWidth u) (good.widthBound u)
    (fun v _ => good.scalars v) (fun v _ => good.rowSize v) good.tableSize good.split (supplements start bs)
    sizes.1 sizes.2.1 sizes.2.2
  exact (scheduled M E w _ hM hE hw hwn task length cert.static cert.compact cert.records cert.reports
    cert.mass cert.raw cert.rawDigits cert.format cert.tables cert.digits cert.widths).2.1

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedReceivedSupplyRoom
section
/-! # True source-supplied and report widths at every final physical cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs CellSparse
open RoutingISA DiagonalTallyCellReports

variable {T C D ns : ℕ} {P J : Type} [Fintype P] [Fintype J] {bits : P → ℕ} {layout : Fin T → ReportLayout}
    (R : ReceivedRows layout C) (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (owner : Fin ns → ℕ) (state : Site.Programs N)
    (host : J ↪ N.Site) (bundle : J → Bundle) (origins : Fin C → List J)
    {M E Z high table rows digitBound : ℕ}
    (bound : ReceivedBounds R N cell siteID owner state host bundle origins M E Z high table rows digitBound)

include bound in
/-- The native call compiler's received bounds control the actual supplied wires and full
expanded report on every cell, including cells outside this team's output and empty cells.
The sparse input used to measure the two lengths may have arbitrary report bits. -/
theorem ReceivedBounds.report_supply_room {j : ℕ} (homes : Fin j → Fin C) (source : Fin j → ReportBundle)
    (g w : ℕ) (parameters : ∀ t,(layout t).gadgets=g ∧ (layout t).countWidth=w)
    (grouped : ∀ u i,((R.cells u).get i).bundles=(BundleDirectory.sourceRows homes (R.order ⟨u,i⟩).val).map source)
    (c : Fin C) :
    suppliedSize N (fun v => (cell v).val) c.val+
      (g*w+weightedCopies ((BundleDirectory.sourceRows homes c.val).map source))≤E := by
  let z := R.order.symm c
  let v := R.order z
  have toCell : v=c := R.order.apply_symm_apply c
  let row := (R.cells z.1).get z.2
  let field : SparseExterior.Field := ⟨suppliedSize N (fun s => (cell s).val) v.val,[],List.replicate row.tailWidth false⟩
  have limit := (ReceivedBounds.fieldInputs R N cell siteID owner state host bundle origins bound (u:=z.1) (i:=z.2)
    field rfl List.length_replicate).2.1
  change suppliedSize N _ v.val+(List.replicate row.tailWidth false).length≤E at limit
  rw [List.length_replicate] at limit
  have b : row.bundles=(BundleDirectory.sourceRows homes v.val).map source := grouped z.1 z.2
  change suppliedSize N _ v.val+((layout z.1).gadgets*(layout z.1).countWidth+(row.bundles.map ReportBundle.useCount).sum)≤E at limit
  simpa only [b,toCell,(parameters z.1).1,(parameters z.1).2,weightedCopies] using limit

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReceivedPrivateGap
section
/-! # The immutable source report fits its native private gap and word -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing Packing.CellAddresses Packing.BottomReports Packing.Inherited
open Site.Programs CellSparse DiagonalTallyCellReports RoutingISA

variable {T C D ns : ℕ} {P J : Type} [Fintype P] [Fintype J] {bits : P → ℕ} {layout : Fin T → ReportLayout}
    (R : ReceivedRows layout C) (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (owner : Fin ns → ℕ) (state : Site.Programs N)
    (host : J ↪ N.Site) (bundle : J → Bundle) (origins : Fin C → List J)
    {M E Z high table rows digitBound : ℕ}
    (bound : ReceivedBounds R N cell siteID owner state host bundle origins M E Z high table rows digitBound)
    (u : Fin T) (i : Fin (R.cells u).length)


open TeamScales
open private small_width from OAI.Fused.B0321x0

include bound in
/-- The actual tail in an immutable received source row fits the native n² gap
without running a sparse call. The private, supplied and selected report
parts fit the machine word together on that same ordinal. -/
theorem ReceivedBounds.reportGap_word {n r w : ℕ} (hn : 1≤n) (hr : 1≤r)
    (mass : M≤TeamScales.width n (1/5)) (exterior : E≤TeamScales.width n (1/4)) (word : 60*logWidth r n≤w)
    (supply : ((R.cells u).get i).supplied=suppliedSize N (fun v => (cell v).val) (R.order ⟨u,i⟩).val)
    (wires : ((R.cells u).get i).privateWires=FinalCell.privateBits N (fun v => (cell v).val)
      (fun v => (state v).program) (R.order ⟨u,i⟩).val) :
    let row := (R.cells u).get i
    row.tailWidth≤n^2 ∧ row.privateWires+row.supplied+row.tailWidth<2^w := by
  intro row
  let c := R.order ⟨u,i⟩
  let field : SparseExterior.Field := ⟨row.supplied,[],List.replicate row.tailWidth false⟩
  have tail : field.tail.length=row.tailWidth := List.length_replicate
  have cap : field.width+field.tail.length≤E :=
    (bound.fieldInputs R N cell siteID owner state host bundle origins u i field supply tail).2.1
  have packed := SignedTaskArena.report_tail_in_gap field hn cap exterior
  have hw := merged_bank_capacity N (fun v => (state v).program)
    (fun v => (cell v).val) c.val bound.incoming
  have htotal := hw.trans (Nat.mul_le_mul_left 3 (bound.expandedLoad c))
  have hM := mass.trans (small_width hn (1/5) (by norm_num))
  have hE := exterior.trans (small_width hn (1/4) (by norm_num))
  have hnWord : n<2^(logWidth r n) := Nat.size_le.mp (CellMacro.Generator.size_le_logWidth n r hr)
  have pos : 0<logWidth r n := by by_contra! h; rw [Nat.eq_zero_of_le_zero h] at hnWord; omega
  have four : 4*n<2^w := by
    have fourPower : 4*2^logWidth r n=2^(logWidth r n+2) := by rw [pow_add]; ring
    exact (Nat.mul_lt_mul_of_pos_left hnWord (by decide : 0<4)).trans_le
      (fourPower ▸ Nat.pow_le_pow_right (by decide) (show logWidth r n+2≤w by omega))
  change row.supplied+field.tail.length≤E at cap
  have wp : row.privateWires≤3*M := wires ▸ (Nat.le_add_right _ _).trans htotal
  rw [tail] at cap packed
  omega

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReceivedSparseCall
section
/-! # The pre-call resource certificate on every received report proposal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing Packing.CellAddresses Packing.BottomReports Packing.Inherited
open Site.Programs CellSparse DiagonalTallyCellReports RoutingISA CompactMachine TeamScales

variable {T C D ns ne np : ℕ} {P J Origin : Type} [Fintype P] [Fintype J] {bits : P → ℕ} {layout : Fin T → ReportLayout}
    (R : ReceivedRows layout C) (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (owner : Fin ns → ℕ) (state : Site.Programs N)
    (host : J ↪ N.Site) (bundle : J → Bundle) (origins : Fin C → List J)
    {M E Z high table H coeff k B j n r w : ℕ}
    (b : ReceivedBounds R N cell siteID owner state host bundle origins M E Z high table H
      (coeff*(logWidth r n+1)^k))
    (paid : SparseExterior.PrivateCallsAt 3076 table (B+10) (j+1) H coeff k n r)
    (u : Fin T) (i : Fin (R.cells u).length)
local notation3 (prettyPrint := false) "c" => R.order ⟨u,i⟩
local notation3 (prettyPrint := false) "input" => FinalCell.cellInput N (fun v => (cell v).val) siteID edgeID portID
  owner (fun v => (state v).program) (c).val (layout u).gadgets (layout u).countWidth
local notation3 (prettyPrint := false) "cursor" => FinalCell.countBase N (fun v => (cell v).val) (fun v => (state v).program)
  (c).val + (layout u).gadgets*(layout u).countWidth

include b paid in
/-- The received cell and its actual tape length suffice for both the native
producer's burst bound and the residual private-call clock, before the individual
count digits or marked uses are validated. -/
theorem ReceivedBounds.scheduledArgument
    (hn : 1≤n) (hr : 1≤r) (hH : 9≤H) (hm : M≤TeamScales.width n (1/5)) (he : E≤TeamScales.width n (1/4))
    (hw : 0<w) (hwn : w≤n) (digits : high.size+1≤B*(logWidth r n+1)^j) (size : 3*M+Z≤4*(M+E+1)^3)
    (field : SparseExterior.Field) (sorted : SparseExterior.Ordered field.width 0 field.spans)
    (pos : ∀ s ∈ field.spans, 0<s.bits.length)
    (supplied : field.width=suppliedSize N (fun v => (cell v).val) (c).val)
    (length : field.tail.length=((R.cells u).get i).tailWidth)
    (placed : CellPacket.Placed Origin) (extra : List Record)
    (seen : SparseExterior.logicalCell placed extra field =
      FinalCell.withWiring (input field.values) (supplements cursor ((origins c).map bundle))) :
    let logical := SparseExterior.logicalCell placed extra field
    (CompactFrame.pack w (Packet.input logical.directory logical.privateWires field.bytes)).length≤TeamScales.width n (1/2) ∧
      logical.directory.ProfileWidths ∧ SparseExterior.clock w logical.directory logical.privateWires field≤n^25 := by
  obtain ⟨total,room,tail,boxes⟩ := b.fieldInputs R N cell siteID owner state host bundle origins u i field supplied length
  exact FinalCell.scheduled_placed_call (Diagonal.sparseCellBudget_of_privateCalls paid) hn hr hH hm he hw hwn
    digits size N (fun v => (cell v).val) siteID edgeID portID owner (fun v => (state v).program) (c).val
    (layout u).gadgets (layout u).countWidth field b.ownerID b.incoming b.schema (b.publicLoad c) (b.expandedLoad c)
    (b.gadgetCount u) (b.countWidth u) (b.widthBound u) sorted pos (fun v _ => b.scalars v) (fun v _ => b.rowSize v)
    b.tableSize b.split ((origins c).map bundle) total supplied tail room boxes placed extra seen

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedEmittedPrivateBudget
section
/-! # Exact signed call budgets on the true stable fragment rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments
set_option maxRecDepth 9000
set_option maxHeartbeats 1200000

open Crossing Packing Packing.CellAddresses Packing.BottomReports Packing.Inherited
open Site.Programs CellSparse DiagonalTallyCellReports RoutingISA CompactMachine TeamScales

variable {a : SignedTaskArena.Layout} {T D ns ne np : ℕ} {P J Origin : Type} [Fintype P] [Fintype J] {bits : P → ℕ} {layout : Fin T → ReportLayout}
    (R : ReceivedRows layout a.cube.cells) (N : Network D P bits) (cell : N.Site → Fin a.cube.cells)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (owner : Fin ns → ℕ) (state : Site.Programs N)
    (host : J ↪ N.Site) (bundle : J → Bundle) (origins : Fin a.cube.cells → List J)
    {M E Z high table H coeff k B j n r w : ℕ}
    (b : ReceivedBounds R N cell siteID owner state host bundle origins M E Z high table H
      (coeff*(logWidth r n+1)^k))
    (paid : SparseExterior.PrivateCallsAt 3076 table (B+10) (j+1) H coeff k n r)
    (u : Fin T)
open VPVNP.BurstRAM TypedTaskBuilder FragmentRows Diagonal.ExternalSew.Fragments

variable {f : FragmentRows.Layout} {mem : Memory w} {fit : f.Fits w (readings mem)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f mem fit cells) {team frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
local notation3 (prettyPrint := false) "arena" => a.controlRows team frame offsets ctl live ports
local notation3 (prettyPrint := false) "raw" => readings e.output
local notation3 (prettyPrint := false) "num" => (arena).before raw (arena).cells
local notation3 (prettyPrint := false) "idx" => globalCell (arena).toLayout raw
variable (rows : (i : Fin ((a.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
  SparseCell a f mem data i.val)
local notation3 (prettyPrint := false) "source" => SparseEmission.globalCells (team:=team) (frame:=frame) (offsets:=offsets)
  (ctl:=ctl) (live:=live) (ports:=ports) e rows
local notation3 (prettyPrint := false) "wire" => fun v => (cell v).val
local notation3 (prettyPrint := false) "programs" => fun v => (state v).program
local notation3 (prettyPrint := false) "base(" c ")" => FinalCell.countBase N wire programs (c).val
local notation3 (prettyPrint := false) "inputs(" c ")" => FinalCell.cellInput N wire siteID edgeID portID owner programs
  (c).val (layout u).gadgets (layout u).countWidth

include b paid in
/-- Apply the selected private-call schedule to the physical source width,
actual stable nonempty spans, and this proposal's report bytes. The unique
owned-array ordinal gives every globally addressed call its exact cutoff. -/
theorem ReceivedBounds.scheduled_emitted_calls
    (hn : 1≤n) (hr : 1≤r) (hH : 9≤H) (hm : M≤TeamScales.width n (1/5)) (he : E≤TeamScales.width n (1/4))
    (hw : 0<w) (hwn : w≤n) (digits : high.size+1≤B*(logWidth r n+1)^j) (size : 3*M+Z≤4*(M+E+1)^3)
    (count : num=(R.cells u).length) (order : ∀ i, (rows i).number.val=idx i.val)
    (cellsAt : ∀ i : Fin num, (rows i).number=R.order ⟨u,Fin.cast count i⟩)
    (widths : ∀ i : Fin num, readings mem (f.supplied+(rows i).number.val)=suppliedSize N wire (rows i).number.val)
    (tails : ∀ i : Fin num, (rows i).tail.length=((R.cells u).get (Fin.cast count i)).tailWidth)
    (p : ℕ → CellPacket.Placed Origin) (extra : ℕ → List Record)
    (seen : ∀ i : Fin (R.cells u).length, let c := R.order ⟨u,i⟩; let field := (source c.val).field
      SparseExterior.logicalCell (p c.val) (extra c.val) field =
        FinalCell.withWiring (inputs(c) field.values)
          (supplements (base(c)+(layout u).gadgets*(layout u).countWidth) ((origins c).map bundle))) :
    ∀ c < (arena).cells, (arena).owner raw c=(arena).team →
      let field := (source c).field
      let logical := SparseExterior.logicalCell (p c) (extra c) field
      (CompactFrame.pack w (Packet.input logical.directory logical.privateWires field.bytes)).length≤TeamScales.width n (1/2) ∧
        logical.directory.ProfileWidths ∧ SparseExterior.clock w logical.directory logical.privateWires field≤n^25 := by
  intro c hc owned field logical
  let target : Fin a.cube.cells := ⟨c,hc⟩
  obtain ⟨i,number,width,trail,sorted,positive⟩ := e.measuredField rows order target owned
  let j₀ := Fin.cast count i
  have received : R.order ⟨u,j₀⟩=target := (cellsAt i).symm.trans number
  have receivedIndex : (R.order ⟨u,j₀⟩).val=c := congrArg Fin.val received
  have extent : field.width=suppliedSize N wire (R.order ⟨u,j₀⟩).val := by
    rw [received]
    exact width.trans (number ▸ widths i)
  have tail : field.tail.length=((R.cells u).get j₀).tailWidth :=
    (congrArg List.length trail).trans (tails i)
  have actual := seen j₀
  have typed : SparseExterior.logicalCell (p c) (extra c) field =
      FinalCell.withWiring (inputs(R.order ⟨u,j₀⟩) field.values)
        (supplements (base(R.order ⟨u,j₀⟩)+(layout u).gadgets*(layout u).countWidth) ((origins (R.order ⟨u,j₀⟩)).map bundle)) := by
    simpa only [receivedIndex] using actual
  exact b.scheduledArgument R N cell siteID edgeID portID owner state host bundle origins paid u j₀
    hn hr hH hm he hw hwn digits size field sorted positive extent tail (p c) (extra c) typed

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedProposedPrivateBudget
section
/-! # Funding the scanner before constructing any sparse argument row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

set_option maxRecDepth 7000
set_option maxHeartbeats 1000000

open Crossing Packing Packing.CellAddresses Packing.BottomReports Packing.Inherited
open Site.Programs CellSparse DiagonalTallyCellReports RoutingISA CompactMachine TeamScales

variable {T C D ns ne np : ℕ} {P J Origin : Type} [Fintype P] [Fintype J] {bits : P → ℕ} {layout : Fin T → ReportLayout}
    (R : ReceivedRows layout C) (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (owner : Fin ns → ℕ) (state : Site.Programs N)
    (host : J ↪ N.Site) (bundle : J → Bundle) (origins : Fin C → List J)
    {M E Z high table H coeff k B j n r w : ℕ}
    (b : ReceivedBounds R N cell siteID owner state host bundle origins M E Z high table H
      (coeff*(logWidth r n+1)^k))
    (paid : SparseExterior.PrivateCallsAt 3076 table (B+10) (j+1) H coeff k n r)
    (u : Fin T) (i : Fin (R.cells u).length)
local notation3 (prettyPrint := false) "c" => R.order ⟨u,i⟩
local notation3 (prettyPrint := false) "input" => FinalCell.cellInput N (fun v => (cell v).val) siteID edgeID portID
  owner (fun v => (state v).program) (c).val (layout u).gadgets (layout u).countWidth
local notation3 (prettyPrint := false) "cursor" => FinalCell.countBase N (fun v => (cell v).val) (fun v => (state v).program)
  (c).val + (layout u).gadgets*(layout u).countWidth

open VPVNP.BurstRAM FragmentRows Diagonal.ExternalSew.Fragments

include b paid in
/-- A proposed report already has a sparse private-call budget on the
unfiltered native fragment stream. In particular its first inequality funds
the initial compact-row constructor before a sparse exterior run exists. -/
theorem ReceivedBounds.scheduled_report_proposal
    (hn : 1≤n) (hr : 1≤r) (hH : 9≤H) (hm : M≤TeamScales.width n (1/5)) (he : E≤TeamScales.width n (1/4))
    (hw : 0<w) (hwn : w≤n) (digits : high.size+1≤B*(logWidth r n+1)^j) (size : 3*M+Z≤4*(M+E+1)^3)
    (assigned : ReportAssignments (R.cells u)) (f : FragmentRows.Layout) (ram : ℕ → ℕ)
    (data : ℕ → ℕ → Bool) (placed : CellPacket.Placed Origin) (extra : List Record)
    (supplied : ((R.cells u).get i).supplied=suppliedSize N (fun v => (cell v).val) (c).val)
    (scan : ram (f.supplied+(c).val)=((R.cells u).get i).supplied)
    (ordered : SparseExterior.Ordered (ram (f.supplied+(c).val)) 0 (spans (f.stream ram) data (c).val)) :
    let proposal := assigned.val.get (Fin.cast assigned.length.symm i)
    let field : SparseExterior.Field := ⟨proposal.supplied,spans (f.stream ram) data (c).val,proposal.bits⟩
    let logical := SparseExterior.logicalCell placed extra field
    logical=FinalCell.withWiring (input field.values) (supplements cursor ((origins c).map bundle)) →
      (CompactFrame.pack w (Packet.input logical.directory logical.privateWires field.bytes)).length≤TeamScales.width n (1/2) ∧
        logical.directory.ProfileWidths ∧ SparseExterior.clock w logical.directory logical.privateWires field≤n^25 := by
  intro proposal field logical seen
  have shape := assigned.row_eq i
  have sz := congrArg ReportCell.supplied shape
  have sizeEq : proposal.supplied=((R.cells u).get i).supplied := by
    change (assigned.val[i.val]'(i.isLt.trans_eq assigned.length.symm)).supplied=((R.cells u)[i.val]).supplied
    exact sz
  have tail : proposal.bits.length=((R.cells u).get i).tailWidth := by
    rw [ReportCell.bits_length]
    have old := congrArg ReportCell.tailWidth shape
    change (assigned.val[i.val]'(i.isLt.trans_eq assigned.length.symm)).tailWidth=((R.cells u)[i.val]).tailWidth
    simpa only [ReportCell.withTape_tailWidth] using old
  apply b.scheduledArgument R N cell siteID edgeID portID owner state host bundle origins paid u i hn hr hH hm he hw hwn digits size
    field _ _ (sizeEq.trans supplied) tail placed extra seen
  · change SparseExterior.Ordered proposal.supplied 0 (spans (f.stream ram) data (c).val)
    rwa [sizeEq,←scan]
  · exact fun span member => stream_positive _ _ _ _ _ _ span member

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenSignedOperandRoom
section
/-! # Room for the relocated operands and paid literals in the selected signed packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FinalReports.Spare

/-- The absent spare reports and every live count vector have their native
length words at the chosen report precision, even for zero precision. -/
theorem packet_lengths {C g digits w : ℕ} {E : Type} (gfits : g < 2^w) (dfits : digits < 2^w) :
    (∀ c, (reports (C:=C) (g:=g) (digits:=digits) (E:=E) c).length < 2^w) ∧
    ∀ c r, r ∈ reports (C:=C) (g:=g) (digits:=digits) (E:=E) c → r.length < 2^w := by
  constructor
  · intro c
    refine Fin.lastCases ?_ (fun i => ?_) c
    · simp [reports]
    · simpa [reports,countPins] using gfits
  · intro c
    refine Fin.lastCases ?_ (fun i => ?_) c
    · simp [reports]
    · rintro r hr
      simp only [reports,Fin.lastCases_castSucc,List.mem_map] at hr
      obtain ⟨xs,member,rfl⟩ := hr
      obtain ⟨_,rfl⟩ := List.mem_ofFn.mp member
      simpa only [List.length_map,List.length_ofFn] using dfits

end Packing.FinalReports.Spare

namespace Diagonal

open Filter Cover Crossing Epoch TeamScales Packing Inherited DeckGrid InheritedBank Shortening.PublicCapacity
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

private theorem relocated_room {n r sites mass birth coefficient : ℕ} (hn : 15 ≤ n) (hr : 1 ≤ r)
    (hs : sites ≤ r*n) (hm : mass ≤ n) (hb : birth ≤ n) (hc : coefficient ≤ n) :
    max (15*mass) sites + max (max birth (coefficient*(mass+1))) (max 1 (15*mass))+1 < 2^(60*logWidth r n) := by
  let h := 2^(logWidth r n)
  have two : 2*n*r ≤ h := by
    dsimp only [h]
    rw [public_logWidth]
    exact Nat.le_pow_clog (by decide) _
  have rn : r*n ≤ h := (show r*n≤2*n*r by nlinarith only).trans two
  have nh : n ≤ h := (Nat.le_mul_of_pos_left n hr).trans rn
  have hh : 2 ≤ h := by omega
  have H1 : 15*mass ≤ h*h := Nat.mul_le_mul (hn.trans nh) (hm.trans nh)
  have H2 : coefficient*(mass+1) ≤ h*h+h := (Nat.mul_le_mul (hc.trans nh) (Nat.add_le_add_right (hm.trans nh) 1)).trans_eq (Nat.mul_succ _ _)
  have H3 : h ≤ h*h := Nat.le_mul_of_pos_left h (by omega)
  have H4 : max (15*mass) sites ≤ h*h := max_le H1 (hs.trans (rn.trans H3))
  have H5 : max (max birth (coefficient*(mass+1))) (max 1 (15*mass)) ≤ h*h+h :=
    max_le (max_le ((hb.trans nh).trans (Nat.le_add_left _ _)) H2)
      (max_le (by omega) (H1.trans (Nat.le_add_right _ _)))
  have square : 2*h ≤ h*h := Nat.mul_le_mul_right h hh
  have cube : 2*(h*h) ≤ h*h*h := by calc
    _ ≤ h*(h*h) := Nat.mul_le_mul_right _ hh
    _ = _ := by ring
  have fourth : 2*(h*h*h) ≤ h^4 := by calc
    _ ≤ h*(h*h*h) := Nat.mul_le_mul_right _ hh
    _ = _ := by ring
  calc
    _ < h^4 := by omega
    _ = 2^(logWidth r n*4) := (pow_mul ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- The complete rebased address plus scalar extent fits before a particular
history, word, or team is selected. The same estimate works for every larger
serialization word used by the hardware. -/
theorem JointSchedule.eventually_frozen_operand_room (b : JointSchedule s E deg Q A B j)
    (header : ℕ) (number : e.Entry → ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let T := epochs s.τ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let copies := width n s.α
      let mass := S.publicProgramFactor^T*initialMass (D:=D) n r d copies header
      let grid := Fintype.card (Cube D)
      let birth := max 2 (max copies (seedBoxCapacity n r grid d (Fintype.card (Direction grid))))
      let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
      ∀ w ≥ 60*logWidth r n,
        max (15*mass) (boundary S (d+1) T).sites + max (max birth (coeff*(mass+1))) (max 1 (15*mass))+1 < 2^w ∧
          BoxRoster.paidWordLimit e < 2^w ∧ 3 < 2^w ∧ ∀ t, number t < 2^w := by
  let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
  let table := Finset.univ.sup number
  filter_upwards [b.eventually_programSeedStorage header,eventually_boundaries S s,
    eventually_ge_atTop (15+coeff+BoxRoster.paidWordLimit e+table)] with n stored rectangles hn
  intro r T d copies mass grid birth cc w hw
  have hr : 1 ≤ r := stretch_one ..
  have h15 : 15 ≤ n := by omega
  have h1 : 1 ≤ n := by omega
  have hd : d+1 = CoverScale.initialDepth (Cube D) r n := by
    have hi : 1≤CoverScale.initialDepth (Cube D) r n := Nat.succ_pos _
    dsimp only [d]; omega
  have hs : (boundary S (d+1) T).sites ≤ r*n := by
    rw [hd]
    exact (show _ ≤ (boundary S (CoverScale.initialDepth (Cube D) r n) T).volume
      (CoverScale.sites (Cube D) (CoverScale.initialDepth (Cube D) r n)) by unfold Shortening.PublicCapacity.Shape.volume; omega).trans
      ((rectangles r hr).1 T le_rfl)
  have small : TeamScales.width n (1/5) ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1 : 1≤(n:ℝ)) (by norm_num : (1/5:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have loaded : 7*mass ≤ TeamScales.width n (1/5) := stored.2.1
  have hm : mass ≤ n := (by omega : mass ≤ TeamScales.width n (1/5)).trans small
  have initial : birth ≤ initialMass (D:=D) n r d copies header := by
    apply le_trans _ (SeedPlan.seedScalar_le_mass (D:=D))
    exact max_le_max le_rfl (max_le_max le_rfl (le_max_left ..))
  have pos : 0 < S.publicProgramFactor := by
    unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor Epoch.Round.epochRecordFactor
    positivity
  have low : birth ≤ n := (initial.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos pos))).trans hm
  have coefficient : coeff ≤ n := by omega
  have raw := relocated_room h15 hr hs hm low coefficient
  have extend := Nat.pow_le_pow_right (by decide : 0<2) hw
  have one : n < 2^w := (Nat.size_le.mp (CellMacro.Generator.size_le_logWidth n r hr)).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨raw.trans_le extend,(by omega),by omega,?_⟩
  intro t
  have bound : number t ≤ table := Finset.le_sup (s:=Finset.univ) (Finset.mem_univ t)
  omega

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedCountWordRoom
section
/-! # The address of the last signed count in a compact cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Cover Crossing Epoch TeamScales Packing Inherited DeckGrid
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

private theorem four_mul_le_two_pow {k : ℕ} (hk : 4 ≤ k) : 4*k ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    omega

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- The complete cell stack followed by one full hardware word per fixed
gadget fits in the native count-marker address, for all larger word choices
on the same calibrated processor and all sufficiently large lengths. -/
theorem JointSchedule.eventually_signed_count_room (b : JointSchedule s E deg Q A B j) (header gadgets : ℕ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let L := S.publicProgramFactor^(epochs s.τ n)*initialMass (D:=D) n r d (width n s.α) header
      ∀ w ≥ 60*logWidth r n, 15*L + gadgets*w ≤ 2^w := by
  filter_upwards [b.eventually_programSeedStorage header,eventually_ge_atTop (gadgets+1)] with n storage hn
  intro r d L w hw
  have npos : 1≤n := by omega
  have small : TeamScales.width n (1/5:ℝ) ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast npos : 1≤(n:ℝ))
      (by norm_num : (1/5:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have measured : 7*L ≤ TeamScales.width n (1/5:ℝ) := storage.2.1
  have cap : L≤n := by omega
  let h := logWidth r n
  have hr : 1 ≤ r := stretch_one ..
  have hpos : 1 ≤ h := (GeometryAdviceRate.indexWidths hr npos).1
  have dom : n ≤ 2^h := (Nat.size_le.mp (CellMacro.Generator.size_le_logWidth n r hr)).le
  change 60*h ≤ w at hw
  have units := four_mul_le_two_pow (k:=w-h) (by omega)
  calc
    15*L+gadgets*w ≤ 15*2^h+2^h*w :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (cap.trans dom)) (Nat.mul_le_mul_right _ ((by omega : gadgets ≤ n).trans dom))
    _ = 2^h*(15+w) := by ring
    _ ≤ 2^h*2^(w-h) := Nat.mul_le_mul_left _ ((by omega : 15+w ≤ 4*(w-h)).trans units)
    _ = 2^w := by rw [←pow_add,show h+(w-h)=w by omega]

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedPublishedSections
section
/-! # Sizes and absolute source intervals for the emitted history packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open Packing.Inherited.FrozenTape CellSparse.Packet CellPacketGeometry.SiteWords
open scoped BigOperators Classical

/-- The source charge includes the padded roster (with its unused marker),
the complete lengths of both row banks, and both words of every typed
report length. The actual segmented count scan consequently fits its native
word for every receiver and for the spare. -/
theorem terminal_source_counts {R B U V E Orig : Type} [Fintype E] {a C w : ℕ}
    (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
    (rep : Fin (C+1) → List (List E))
    (room : sourceVolume S L boxes rep < 2^w) :
    (roster a S L).length < 2^w ∧ S.rows.length+L.rows.length < 2^w ∧
      (∑ i, (boxes i).length) < 2^w ∧
      (∀ c, (rep c).length < 2^w) ∧ (∀ c v, v ∈ rep c → v.length < 2^w) := by
  have rowLength (rs : List (List E)) : rs.length ≤ (rs.map (fun r => 1+r.length)).sum := by
    induction rs with
    | nil => rfl
    | cons s ss ih => simp only [List.map_cons,List.length_cons,List.sum_cons]; omega
  have vectorLength (rs : List (List E)) (r : List E) (mem : r ∈ rs) : r.length ≤ (rs.map (fun v => 1+v.length)).sum := by
    induction rs with
    | nil => cases mem
    | cons s ss ih =>
      rcases List.mem_cons.mp mem with rfl | h
      · simp only [List.map_cons,List.sum_cons]; omega
      · exact (ih h).trans (Nat.le_add_left _ _)
  have forCell (c : Fin (C+1)) : (1+((rep c).map (fun r => 1+r.length)).sum) ≤
      ∑ j, (1+((rep j).map (fun r => 1+r.length)).sum) :=
    Finset.single_le_sum (f:=fun j => 1+((rep j).map (fun r => 1+r.length)).sum)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
  unfold sourceVolume at room
  simp only [roster,List.length_append,List.length_map,List.length_finRange,List.length_cons,List.length_nil]
  exact ⟨by omega,by omega,by omega,fun c => by have := forCell c; have := rowLength (rep c); omega,
    fun c v hv => by have := forCell c; have := vectorLength (rep c) v hv; omega⟩

end CellPacketGeometry.History

namespace CellPacketGeometry.History.Native

open CellSparse Packet Packet.Source RoutingISA RoutingISA.Evaluator RoutingISA.CellPacket GeometryFrameEncoding
open scoped Classical

/-- On the actual public permutation the source words of the real cell have
the advertised contiguous RAM interval. Every location the compactor reads
is above both changed frame/control words and below the descriptor sort. -/
theorem Published.ordinary_region {S Orig E : Type} {C p d ctl H frame : ℕ}
    {G : SiteWords.Directory S Orig (C+1)} {ptr : Orig → E} {arg : E → ℕ} {mem : ℕ → ℕ}
    (out : Published G p d (ctl+37) H ptr arg mem) (order : frame+112 ≤ ctl) (c : Fin C) :
    let words := (plan (G.privateWires c.castSucc) (G.cellBoxes c.castSucc) (G.cellRecords c.castSucc)
      (G.reports c.castSucc)).flatMap Part.publicBuffer
    ∃ hf : C+1+G.words.length+(C+1) ≤ 2^p,
      let reg := sectionRange mem (ctl+37) (Markers.start hf c.castSucc) (Markers.stop hf c.castSucc)
      reg.2=words.length ∧ WordsAt mem reg.1 words ∧ reg.1+words.length ≤ descriptorBank (ctl+37) p ∧
        ∀ addr ≥ reg.1, addr ≠ frame+90 ∧ addr ≠ ctl+29 := by
  intro words
  obtain ⟨hf,hs,π,buf⟩ := out
  refine ⟨hf,?_⟩
  intro reg
  have raw := buf.publicWords c.castSucc
  exact ⟨raw.1,raw.2,ScheduleClock.publicSection_end buf c.castSucc,fun addr bound => by
    change ctl+37+_+1 ≤ addr at bound
    omega⟩

end CellPacketGeometry.History.Native

namespace PackedHistoryCircuit.Retained

open CellPacketGeometry Packing.RoutingOutputs GeometryAdvice

/-- Word representability of the actual two packet sorts from the charged
native allocation. The extent used here includes the routing rows, private
views, and every real scalar control before the packet. -/
theorem packet_allocation_room (fresh reserve gates edges cells original live controls p d field w : ℕ) :
    let outputs := edges*3+(count edges cells original live+((cells+(original+cells))+(controls+Total p d)))
    let dest := Allocation.dest fresh reserve gates outputs field
    let start := packetBase dest edges cells original live controls
    Allocation.stop fresh reserve gates outputs field w < 2^w →
      start+2^p < 2^w ∧ 2^d ≤ 2^w ∧ start+Total p d < 2^w := by
  intro outputs dest start stop
  have limit : dest+outputs < 2^w := by
    change dest+outputs+_+_ < _ at stop
    omega
  have span : start + Total p d = dest+outputs := by
    dsimp only [start,outputs,packetBase,controlsBase,bases,count]
    omega
  change start+2^p < _ ∧ 2^d ≤ _ ∧ start+((2^p+2^p)+(2^d+2^d)) < _
  change start+((2^p+2^p)+(2^d+2^d))=dest+outputs at span
  have publicPositive : 0 < (2:ℕ)^p := by positivity
  have descriptorPositive : 0 < (2:ℕ)^d := by positivity
  omega

end PackedHistoryCircuit.Retained

end BorderVNP
end Computability
end OAI
end
