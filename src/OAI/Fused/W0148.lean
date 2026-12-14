-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0135
import OAI.Fused.W0084
import OAI.Fused.W0080
import OAI.Fused.W0048
import OAI.Fused.W0008
import OAI.Fused.W0076
import OAI.Fused.W0130
import OAI.Fused.W0105
import OAI.Fused.W0071
import OAI.Fused.W0054
import OAI.Fused.W0110
import OAI.Fused.W0097
import OAI.Fused.W0137
import OAI.Fused.W0081
import OAI.Fused.W0082
import OAI.Computability.BorderVNP.PackedRoutingTeamAgreement
import OAI.Fused.W0127b
import OAI.Fused.W0115

-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveOwnedReportInputs
section
/-! # Original private banks at the actual positive program's owned sparse calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open VPVNP.BurstRAM Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs
open RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine RoutingISA.CellDispatch DiagonalTallyCellReports
open scoped Classical

variable {D C ns ne np n d blocks b h K s T : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} {layout : Fin T → ReportLayout} (R : ReceivedRows layout C)
    (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (bottom : Fin C → List Bundle) (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)

local notation3 "size" => placedSize N state
local notation3 "key" => (fun v => (cell v).val)
local notation3 "progs" => (fun v => (state v).program)
local notation3 "atRow" => R.assignedAt N cell siteID edgeID portID state owners slot ports owner bottom q raw
local notation3 "allRows" => R.assigned N cell siteID edgeID portID state owners slot ports owner bottom q raw
local notation3 (prettyPrint := false) "num" => (fun (u : Fin T) (i : Fin (R.cells u).length) => R.order ⟨u,i⟩)
local notation3 "supply" c => pathSupply N cell edgeID portID owners slot ports q c

private theorem castBits {m n : ℕ} (h : m=n) (a : Fin n → Bool) :
    List.ofFn (a ∘ Fin.cast h) = List.ofFn a := by
  subst n
  rfl

/-- The assignment attached to this original report cell consists of exactly
its original raw choices, including the staged bits after the cable lanes. -/
theorem assignedAt_privateBits (u : Fin T) (i : Fin (R.cells u).length) :
    List.ofFn ((atRow u i).assignment) = List.ofFn (raw (num u i)) := by
  let c := num u i
  let widths := Packing.FinalReports.bank_sizes N cell progs c
  let g := privateWires N cell size c (raw c)
  let st := privateStaging N cell size c (raw c)
  change List.ofFn (Fin.append (g ∘ Fin.cast widths.1) (st ∘ Fin.cast widths.2.1))=List.ofFn (raw c)
  rw [List.ofFn_fin_append,castBits,castBits,← List.ofFn_fin_append]
  exact congrArg List.ofFn Fin.append_castAdd_natAdd

/-- The boundary attached to the report row is the full supplied bit vector
of this very cell in the original routed assignment. -/
theorem assignedAt_boundary (u : Fin T) (i : Fin (R.cells u).length) :
    (atRow u i).boundary=List.ofFn (supply (num u i)) :=
  castBits (Packing.FinalReports.bank_sizes N cell progs (num u i)).2.2 _

/-- Recover the raw private bank width from the actual source assignment,
including cells having an empty private bank. -/
theorem assignedAt_width (u : Fin T) (i : Fin (R.cells u).length) :
    (atRow u i).privateWires=externalBase N cell (num u i) size := by
  have words := R.assignedAt_privateBits N cell siteID edgeID portID state owners slot ports owner bottom q raw u i
  simpa only [List.length_ofFn] using congrArg List.length words

variable (reports : NativeReports (R.assigned N cell siteID edgeID portID state owners slot ports owner bottom q raw))

local notation3 (prettyPrint := false) "observed" => (fun (u : Fin T) (i : Fin (R.cells u).length) =>
  (reports u).val.get (Fin.cast (((assignedRows_length (reports u)).trans (List.length_ofFn (f := atRow u))).symm) i))

variable {dim box lanes selectors symbols w order : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ}
    (S : Fin T → PositiveTeam id SparseExterior.driver order w) (p : ∀ u,(S u).Prefix)
    (team : Fin C → Fin T) (base : Fin T → ℕ)
    (table : ∀ u,OwnerTable (S u).pub ((S u).postMemory (p u)) ⟨u.val,base u,C⟩ (PositiveTeam.ownerWord team))
    (owned : ∀ u (i : Fin (R.cells u).length), team (R.order ⟨u,i⟩)=u)
local notation3 "J" => PositiveTeam.joinOwnedRows S p team base table

/-- The report checker's physical arguments before its private bit guesses.
The first equality comes from the native sparse translator at the final
typed return. The second equality identifies its original sorted packet,
the spliced binding rows and the decoded routed supply with the actual
frozen cell. These data can vary with every report and preparation. -/
structure NativeCallInputs where
  /-- Global sparse calls in the receiving team's real compact serializer. -/
  typed : Fin T → ℕ → CellInput
  /-- Actual generated cells at the particular final states of the preparations. -/
  published : ∀ u,((S u).generated (p u)).cell=typed u
  /-- The typed call from the restored original packet and its source-weight bindings. -/
  restored : ∀ u (i : Fin (R.cells u).length),
    typed u (num u i).val=⟨(atRow u i).augmented,(atRow u i).privateWires,
      (atRow u i).boundary++(observed u i).bits⟩

variable (X : NativeCallInputs R N cell siteID edgeID portID state owners slot ports owner bottom q raw reports S p)

include owned X in
/-- Locate the original row using the global owner word in the true final
dispatch table, then read its exact cell input on its receiving team. -/
theorem joined_cell_at (u : Fin T) (i : Fin (R.cells u).length) :
    (J).cells (num u i)=⟨(atRow u i).augmented,(atRow u i).privateWires,
      (atRow u i).boundary++(observed u i).bits⟩ := by
  rw [PositiveTeam.joined_owned_input,owned u i,X.published]
  exact X.restored u i

include owned X in
/-- Each actual positive private input has exactly as many digits as the
original source at that global cell number. -/
theorem joined_width (c : Fin C) : ((J).cells c).privateWires=externalBase N cell c size := by
  obtain ⟨⟨u,i⟩,rfl⟩ := R.order.surjective c
  exact (congrArg CellInput.privateWires (R.joined_cell_at N cell siteID edgeID portID state owners slot ports owner
    bottom q raw reports S p team base table owned X u i)).trans
      (R.assignedAt_width N cell siteID edgeID portID state owners slot ports owner bottom q raw u i)

local notation3 (prettyPrint := false) "widths" => R.joined_width N cell siteID edgeID portID state owners slot ports owner bottom q raw reports
  S p team base table owned X

include owned X in
/-- A bijection on all bit choices of the installed private generators and
all original raw cable/staging assignments, without checking the guards. -/
noncomputable def privateBankEquiv :
    (J).Private ≃ ((c : Fin C) → Fin (externalBase N cell c size) → Bool) :=
  (J).bankEquiv (Equiv.refl _) (fun c => externalBase N cell c size) widths

local notation3 (prettyPrint := false) "E" => R.privateBankEquiv N cell siteID edgeID portID state owners slot ports owner bottom q raw reports
  S p team base table owned X

/-- A physical inverse image contains every digit of the input raw assignment,
in its original order. -/
theorem privateBankEquiv_bits (a : (c : Fin C) → Fin (externalBase N cell c size) → Bool) (c : Fin C) :
    List.ofFn ((E).symm a c)=List.ofFn (a c) := by
  have seen (j : Fin ((J).cells c).privateWires) :=
    (J).bankEquiv_read (Equiv.refl _) (fun c => externalBase N cell c size) widths ((E).symm a) c j
  have same : (E).symm a c = a c ∘ Fin.cast (widths c) := by
    funext j
    have hj := seen j
    change (E) ((E).symm a) c (Fin.cast (widths c) j)=(E).symm a c j at hj
    rw [Equiv.apply_symm_apply] at hj
    exact hj.symm
  rw [same,castBits]

/-- The original candidate private bits and arbitrary physical report rows
give the joined input image on the genuine positive preparation endpoints.
The row numbering is precisely the compact directory's global enumeration. -/
noncomputable def reportImageOfNativeInputs : (J).ReportImage ((E).symm raw) allRows reports := by
  let number := (Equiv.sigmaCongrRight (fun u => finCongr (List.length_ofFn (f := atRow u)))).trans R.order
  have entry (u : Fin T) (i : Fin (allRows u).length) : (allRows u).get i=atRow u (Fin.cast List.length_ofFn i) :=
    List.get_ofFn _ _
  refine ⟨number,?_,?_,?_⟩
  · intro u i
    rw [entry]
    exact congrArg CellInput.directory (R.joined_cell_at N cell siteID edgeID portID state owners slot ports owner bottom q raw
      reports S p team base table owned X u (Fin.cast List.length_ofFn i))
  · intro u i
    rw [entry]
    exact (R.privateBankEquiv_bits N cell siteID edgeID portID state owners slot ports owner bottom q raw reports S p team
      base table owned X raw (number ⟨u,i⟩)).trans (R.assignedAt_privateBits N cell siteID edgeID portID state owners slot
        ports owner bottom q raw u (Fin.cast List.length_ofFn i)).symm
  · intro u i
    rw [entry]
    exact congrArg CellInput.external (R.joined_cell_at N cell siteID edgeID portID state owners slot ports owner bottom q raw
      reports S p team base table owned X u (Fin.cast List.length_ofFn i))

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveOwnedReportSource
section
/-! # The sparse typed source of a received original bank and its actual report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open VPVNP.BurstRAM Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs
open RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine RoutingISA.SparseExterior DiagonalTallyCellReports
open scoped Classical

variable {D C ns ne np n d blocks b h K s T : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} {layout : Fin T → ReportLayout} (R : ReceivedRows layout C)
    (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (bottom : Fin C → List Bundle) (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)
    (reports : NativeReports (R.assigned N cell siteID edgeID portID state owners slot ports owner bottom q raw))

local notation3 "key" => (fun v => (cell v).val)
local notation3 "progs" => (fun v => (state v).program)
local notation3 "atRow" => R.assignedAt N cell siteID edgeID portID state owners slot ports owner bottom q raw
local notation3 "allRows" => R.assigned N cell siteID edgeID portID state owners slot ports owner bottom q raw
local notation3 (prettyPrint := false) "num" => (fun (u : Fin T) (i : Fin (R.cells u).length) => R.order ⟨u,i⟩)
local notation3 (prettyPrint := false) "supply" => pathSupply N cell edgeID portID owners slot ports q
local notation3 (prettyPrint := false) "reportAt" => (fun (u : Fin T) (i : Fin (R.cells u).length) =>
  (reports u).val.get (Fin.cast (((assignedRows_length (reports u)).trans (List.length_ofFn (f := atRow u))).symm) i))

variable {dim box lanes selectors symbols w order : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ}
    (S : Fin T → PositiveTeam id SparseExterior.driver order w) (p : ∀ u,(S u).Prefix)
variable {Orig : Fin T → Type} (placed : ∀ u, ℕ → CellPacket.Placed (Orig u))
    (extra : Fin T → ℕ → List CellSparse.Record) (field : Fin T → ℕ → SparseExterior.Field)
    (cursor : ∀ u, Fin (R.cells u).length → ReportCursor)
local notation3 (prettyPrint := false) "binding" => (fun (u : Fin T) (i : Fin (R.cells u).length) =>
  bindingRows (reportAt u i).bundles ((reportAt u i).localStart (cursor u i)))

/-- Construct the row image from the global sparse typed arguments of the
actual positive preparations. The terminal geometry proof reads the sorted
private packet. The sparse restoration reads its routed supply and its own
guessed tail. The physical supplement writer is evaluated here on every
arbitrary report using the original sites in their delivered order. -/
noncomputable def NativeCallInputs.ofOwnedTerminal
    (published : ∀ u (i : Fin (R.cells u).length), let c := (num u i).val
      ((S u).generated (p u)).cell c = logicalCell (placed u c) (extra u c) (field u c))
    (spliced : ∀ u i, extra u (num u i).val=binding u i)
    (decoded : ∀ u i, (field u (num u i).val).values=List.ofFn (supply (num u i))++(reportAt u i).bits)
    (terminal : ∀ u i, let c := num u i
      (field u c.val).values=List.ofFn (supply c)++(reportAt u i).bits →
        logicalCell (placed u c.val) (binding u i) (field u c.val)=
          FinalCell.withWiring (FinalCell.cellInput N key siteID edgeID portID owner progs c.val (layout u).gadgets
            (layout u).countWidth (List.ofFn (supply c)++(reportAt u i).bits)) (binding u i))
    {Source : Type*} (origins : Fin C → List Source) (bundle : Source → Bundle)
    (body : Source → List CellSparse.Factor) (bank : Source → ℕ → Bool)
    (inventory : ∀ c, bottom c=(origins c).map bundle)
    (stored : ∀ u (i : Fin (R.cells u).length), ((R.cells u).get i).bundles =
      (origins (num u i)).map (fun j => physicalBundle (bundle j).header (body j) (bundle j).factors (bank j)))
    (stride : ∀ c j, j∈origins c → (bundle j).header.stride=bottomStride (bundle j).header.orig (bundle j).header.cap)
    (sizes : ∀ u (i : Fin (R.cells u).length), ((R.cells u).get i).privateWires+((R.cells u).get i).supplied =
      FinalCell.countBase N key progs (num u i).val) :
    NativeCallInputs R N cell siteID edgeID portID state owners slot ports owner bottom q raw reports S p := by
  refine ⟨fun u => ((S u).generated (p u)).cell,fun _ => rfl,?_⟩
  intro u i
  rw [published u i]
  let c := num u i
  let s := atRow u i
  have original := R.assigned_report N cell siteID edgeID portID state owners slot ports owner bottom q raw u
  let r : ReportAssignments (R.cells u) := ⟨(reports u).val, by
    rw [← original]
    exact (reports u).property⟩
  have binding_eq := assigned_physical_supplements r i (cursor u i) (origins c) bundle body bank (stored u i) (stride c)
  change binding u i = supplements (((R.cells u).get i).privateWires+((R.cells u).get i).supplied+
    (layout u).gadgets*(layout u).countWidth) ((origins c).map bundle) at binding_eq
  rw [sizes u i,← inventory] at binding_eq
  have external := R.assignedAt_boundary N cell siteID edgeID portID state owners slot ports owner bottom q raw u i
  have init : s.initial=(FinalCell.cellInput N key siteID edgeID portID owner progs c.val (layout u).gadgets
      (layout u).countWidth (List.ofFn (supply c)++(reportAt u i).bits)).directory := by
    rw [R.assignedAt_directory]
    simp only [ReceivedRows.countReports,c,Equiv.symm_apply_apply,FinalCell.cellInput]
  have start : s.privateWires+s.boundary.length=FinalCell.countBase N key progs c.val := by
    change FinalCell.privateBits N key progs c.val+(List.ofFn _).length=_
    rw [List.length_ofFn]
    rfl
  have bundles : s.bundles=bottom c := rfl
  have finish := terminal u i (decoded u i)
  rw [spliced u i,finish]
  change CellInput.mk (appendRows _ (binding u i)) _ (List.ofFn (supply c)++(reportAt u i).bits) =
    CellInput.mk (appendRows s.initial (supplements (s.privateWires+s.boundary.length+
      (layout u).gadgets*(layout u).countWidth) s.bundles)) _ (s.boundary++(reportAt u i).bits)
  rw [init,start,binding_eq,bundles,external]
  rfl

/-- Specialize the occupied-row constructor when the serializer presents the
whole array of original argument functions. -/
noncomputable abbrev NativeCallInputs.ofTerminal
    (published : ∀ u, ((S u).generated (p u)).cell =
      fun c => logicalCell (placed u c) (extra u c) (field u c)) :=
  NativeCallInputs.ofOwnedTerminal R N cell siteID edgeID portID state owners slot ports owner bottom q raw reports
    S p placed extra field cursor (fun u i => congrFun (published u) (num u i).val)

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOwnedReportSourceWords
section
/-! # Source-word authentication on all of the true owner report returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open VPVNP.BurstRAM Crossing Packing Packing.Directory Packing.CellAddresses
open RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep FiniteEvaluator
open Diagonal.ExternalSew Diagonal.ExternalSew.Fragments DiagonalTallyCellReports DiagonalTallyAllocation
open scoped Classical

variable {D R r t link tiles g ne np C teams dim box lanes copies symbols w : ℕ}
    {l : Fin teams → ReportLayout} (roster : ReceivedRows l C)
    (N : Network D (FreeBlock R tiles) (fun _ => g)) (cell : N.Site → Fin C)
    (edgeID : N.Edge ↪ Fin ne) (portID : FreeBlock R tiles ↪ Fin np)
    (hg : 0<g) (space : r*(2*t+R*link)≤tiles*g) (lp : ℕ → ℕ × ℕ)
    (origin stride : ℕ) (input : FreePort R r t → Bool) (ends : Bool → LiveBit N cell → Bool)
    {pub : Fin teams → Arg → Word w} {mac : Fin teams → TeamOpcode.Macros w 8}
    {s : Fin teams → Bank w} {m : Fin teams → Memory w}
    (scans : ∀ u, ReportsThrough (pub u) (mac u) (s u) (m u))
    {id : TableEntry dim box lanes copies symbols → ℕ}
    (visits : ∀ u, Visits id (pub u) (mac u) (s u) (m u))
    (a : CubeArena.Layout) (H : Fin teams → OpenSuffix.Inputs)
    {pre : Fin teams → BeforeTasks} {post : Fin teams → AfterTasks} {banks : Fin teams → CellBanks.Layout}
    {q : Fin teams → ReportCursor} {description : Fin teams → ℕ}
local notation3 (prettyPrint := false) "src" c => (roster.order.symm c).1

/-- The endpoint and literal bits on the host-scatter image may be read
from the physical report return in the owning team. Ownership and the
reader’s compact ordinal use the same global bijection, including when
a team has no receiving cells. -/
theorem sourceWords_through_reports (placement : LivePlacement N cell edgeID portID lp)
    (ready : ∀ u, OpenSuffix.Ready (H u) (pub u 0).val (readings (m u)) w)
    (placed : ∀ u, OpenSuffix.Placement (H u) a (pre u) (pub u 0).val (readings (m u)))
    (alloc : ∀ u, ReportAllocation (pre u) (post u) (banks u) (l u) (roster.cells u) (q u))
    (seed : ∀ u, PreparedReportInput (pub u) (scans u).controls.val.2.2 (roster.cells u) (q u) (description u))
    (origins : ∀ u, (banks u).bankStart=origin) (strides : ∀ u, (banks u).stride=stride)
    (widths : ∀ u (i : Fin (roster.cells u).length), ((roster.cells u).get i).supplied=suppliedSize N cell (roster.order ⟨u,i⟩))
    (source : SourceWords N cell edgeID portID hg space lp origin stride input ends
      (fun c => OpenSuffix.hostImage (pub (src c) 0).val (readings (m (src c))))) :
    SourceWords N cell edgeID portID hg space lp origin stride input ends
      (fun c => readings (scans (src c)).reports.val.2.2) := by
  apply SourceWords.protected N cell edgeID portID hg space lp origin stride input ends source placement
  intro c j hj
  obtain ⟨⟨u,i⟩,rfl⟩ := roster.order.surjective c
  simp only [Equiv.symm_apply_apply]
  have number := roster.number u i
  have base := ((alloc u).receiving ((roster.cells u).get i) (List.get_mem _ _)).1
  rw [CellBanks.Layout.bank,origins,strides,number] at base
  have small : j < (roster.cells u)[i.val].supplied := hj.trans_eq (widths u i).symm
  have keep := (scans u).report_host_word a (H u) (ready u) (placed u) (alloc u) (seed u) i ⟨j,small⟩
  change (roster.cells u)[i.val].external=origin+(roster.order ⟨u,i⟩).val*stride at base
  rw [base] at keep
  let c := roster.order ⟨u,i⟩
  let who := (roster.order.symm c).1
  let after (v : Fin teams) := (scans v).reports.val.2.2
  have home : who=u := congrArg Sigma.fst (roster.order.symm_apply_apply ⟨u,i⟩)
  change readings (after who) (origin+c.val*stride+j) =
    OpenSuffix.hostImage (pub u 0).val (readings (m u)) (origin+c.val*stride+j)
  rw [congrArg after home]
  exact keep


/-- The endpoint and literal bits on the host-scatter image may be read
from the physical report return in the owning team. Ownership and the
reader’s compact ordinal use the same global bijection, including when
a team has no receiving cells. -/
theorem sourceWords_after_reports (placement : LivePlacement N cell edgeID portID lp)
    (ready : ∀ u, OpenSuffix.Ready (H u) (pub u 0).val (readings (visits u).owned.val.2.2) w)
    (placed : ∀ u, OpenSuffix.Placement (H u) a (pre u) (pub u 0).val (readings (visits u).owned.val.2.2))
    (alloc : ∀ u, ReportAllocation (pre u) (post u) (banks u) (l u) (roster.cells u) (q u))
    (seed : ∀ u, PreparedReportInput (pub u) (visits u).controls.val.2.2 (roster.cells u) (q u) (description u))
    (origins : ∀ u, (banks u).bankStart=origin) (strides : ∀ u, (banks u).stride=stride)
    (widths : ∀ u (i : Fin (roster.cells u).length), ((roster.cells u).get i).supplied=suppliedSize N cell (roster.order ⟨u,i⟩))
    (source : SourceWords N cell edgeID portID hg space lp origin stride input ends
      (fun c => OpenSuffix.hostImage (pub (src c) 0).val (readings (visits (src c)).owned.val.2.2))) :
    SourceWords N cell edgeID portID hg space lp origin stride input ends
      (fun c => readings (visits (src c)).reports.val.2.2) := by
  exact roster.sourceWords_through_reports N cell edgeID portID hg space lp origin stride input ends
    (fun u => (visits u).throughReports) a H placement ready placed alloc seed origins strides widths source

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOneReportSourceWords
section
/-! # Source words for one returned report and the other teams' host copies -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open VPVNP.BurstRAM Crossing Packing Packing.Directory Packing.CellAddresses
open RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep FiniteEvaluator
open Diagonal.ExternalSew Diagonal.ExternalSew.Fragments DiagonalTallyCellReports DiagonalTallyAllocation
open scoped Classical

variable {D R r t link tiles g ne np C teams w : ℕ}
    {l : Fin teams → ReportLayout} (roster : ReceivedRows l C)
    (N : Network D (FreeBlock R tiles) (fun _ => g)) (cell : N.Site → Fin C)
    (edgeID : N.Edge ↪ Fin ne) (portID : FreeBlock R tiles ↪ Fin np)
    (hg : 0<g) (space : r*(2*t+R*link)≤tiles*g) (lp : ℕ → ℕ × ℕ)
    (origin stride : ℕ) (input : FreePort R r t → Bool) (ends : Bool → LiveBit N cell → Bool)
    {pub : Fin teams → Arg → Word w} {mac : Fin teams → TeamOpcode.Macros w 8}
    {s : Fin teams → Bank w} {m : Fin teams → Memory w}
    (a : CubeArena.Layout) (H : Fin teams → OpenSuffix.Inputs)
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {q : ReportCursor} {description : ℕ}
local notation3 (prettyPrint := false) "src" c => (roster.order.symm c).1

/-- Other teams' native host copies already supply the endpoints and literals
needed to fit this team's reported rows. They need no local report choices. -/
theorem sourceWords_one_report (u : Fin teams) (cut : ReportsThrough (pub u) (mac u) (s u) (m u))
    (placement : LivePlacement N cell edgeID portID lp)
    (ready : ∀ v, OpenSuffix.Ready (H v) (pub v 0).val (readings (m v)) w)
    (placed : OpenSuffix.Placement (H u) a pre (pub u 0).val (readings (m u)))
    (alloc : ReportAllocation pre post banks (l u) (roster.cells u) q)
    (seed : PreparedReportInput (pub u) cut.controls.val.2.2 (roster.cells u) q description)
    (base : banks.bankStart=origin) (step : banks.stride=stride)
    (widths : ∀ i : Fin (roster.cells u).length,
      ((roster.cells u).get i).supplied=suppliedSize N cell (roster.order ⟨u,i⟩))
    (source : SourceWords N cell edgeID portID hg space lp origin stride input ends
      (fun c => OpenSuffix.hostImage (pub (src c) 0).val (readings (m (src c))))) :
    ∃ memories : Fin teams → Memory w, memories u=cut.reports.val.2.2 ∧
      (∀ v, v≠u → readings (memories v)=OpenSuffix.hostImage (pub v 0).val (readings (m v))) ∧
      SourceWords N cell edgeID portID hg space lp origin stride input ends
        (fun c => readings (memories (src c))) := by
  classical
  have copies (v : Fin teams) : ∃ out : Memory w, readings out=OpenSuffix.hostImage (pub v 0).val (readings (m v)) := by
    obtain ⟨_,_,out,_,_,_,_,eq⟩ := HostScatter.run_fromFrame (pub v) (mac v) (s v) (m v)
      (ready v).host (ready v).frameRoom (ready v).headerRoom
    exact ⟨out,eq⟩
  let mem (v : Fin teams) := if v=u then cut.reports.val.2.2 else (copies v).choose
  have same : mem u=cut.reports.val.2.2 := by simp [mem]
  have other (v : Fin teams) (h : v≠u) :
      readings (mem v)=OpenSuffix.hostImage (pub v 0).val (readings (m v)) := by
    simpa [mem,h] using (copies v).choose_spec
  refine ⟨mem,same,other,?_⟩
  apply SourceWords.protected N cell edgeID portID hg space lp origin stride input ends source placement
  intro c j small
  obtain ⟨⟨v,i⟩,rfl⟩ := roster.order.surjective c
  simp only [Equiv.symm_apply_apply]
  by_cases h : v=u
  · subst v
    rw [same]
    have b := (alloc.receiving ((roster.cells u).get i) (List.get_mem _ _)).1
    rw [CellBanks.Layout.bank,base,step,roster.number] at b
    have within := small.trans_eq (widths i).symm
    have kept := cut.report_host_word a (H u) (ready u) placed alloc seed i ⟨j,within⟩
    change (roster.cells u)[i.val].external=origin+(roster.order ⟨u,i⟩).val*stride at b
    rwa [b] at kept
  · exact congrFun (other v h) _

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPhysicalReportSourceWords
section
/-! # The actual recovered routed assignment in all signed report memories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open VPVNP BurstRAM Crossing TeamContraction RoutingISA RoutingISA.Transmission RoutingISA.Pins Routing
open Packing Packing.CellAddresses BorderVNP.Cube Cube.Physical Cube.Scatter Cube.NativeIntervals
open Cube.HostAddress Cube.HostScatter Cube.TeamRows Cube.Tally Scatter.Assignment
open Diagonal.Layout DiagonalTallyPacketEmit FiniteEvaluator RoutingISA.Evaluator CellMacro.Generator
open DiagonalTallyCellReports DiagonalTallyAllocation NativeAssignments
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

/-- The public owned-group processor on one simultaneous tuple of native
prefix returns, before invoking a single private checker. -/
abbrev visitedOwnedScans {ar : CubeArena.Layout} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {R w : ℕ}
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    {s : Fin (R+1) → Bank w} {m : Fin (R+1) → Memory w}
    (v : ∀ u, SignedPrep.Visits id (pub u) (mac u) (s u) (m u)) :=
  SignedPrep.ownedHistory ar pub mac (fun u => (v u).constants.val.2.1) (fun u => (v u).constants.val.2.2)
    (fun u => (v u).owned)

variable {R r t pins link inner n W V g entries desc D C m nP M : ℕ}
    {Edge : Type} {G : Wiring R r t pins link inner n Edge}
    {inputPin : Fin pins → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory W} {ib hb sb : Fin (R+1) → ℕ}
    {layout : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    {group : Fin ar.header.d → Fin (R+1)}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

variable {teamPub : Fin (R+1) → Arg → Word W} {teamMac : Fin (R+1) → TeamOpcode.Macros W 8}
    {teamReg : Fin (R+1) → Bank W} {teamMem : Fin (R+1) → Memory W}
    (visits : ∀ u, SignedPrep.Visits id (teamPub u) (teamMac u) (teamReg u) (teamMem u))
local notation3 (prettyPrint := false) "owned" => visitedOwnedScans (ar:=ar) visits

local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "dir" => freeDirectory R r (G.program.length+t) link V g entries desc

variable {f : ReturnedDelivery G inputPin ext wire
    (freeDirectory R r (G.program.length+t) link V g entries desc) pp lp owner origin stride H
    (fun u => G.pinLayout u (ib u) (hb u) (sb u))}
    (writer : SharedWriters f layout src) (symbols : SymbolFrame layout (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f layout src ar decl group template id count (visitedOwnedScans (ar:=ar) visits))
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group (visitedOwnedScans (ar:=ar) visits) owners (f.receivedRows layout group) q)
    (N : Network D (FreeBlock R V) (fun _ => g)) (cell : N.Site → Fin C)
    (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin nP)
    {il : NativeIntervals.Layout} (ord : N.CrossingEdge cell ≃ Fin M) {row : Fin M ↪o Fin il.count}
    (label : Fin C → Label (ar.n+1) ar.header.d)
    {before scan : Fin (R+1) → ℕ → ℕ} {hz : ar.header.d^(ar.n+1) = il.alphabet}

set_option quotPrecheck false in
local notation "axis" => chosen ar.b ar.s q.1
local notation3 (prettyPrint := false) "host" => hostLayout (visitedOwnedScans (ar:=ar) visits).pub (visitedOwnedScans (ar:=ar) visits).output

variable (tab : HostTables (blocks := ar.header.blocks) (b := ar.b) (h := ar.h) (K := ar.K) (s := ar.s)
    N cell edgeID portID il ord row label (chosen ar.b ar.s q.1) group Fin.valEmbedding (visitedOwnedScans (ar:=ar) visits).pub (visitedOwnedScans (ar:=ar) visits).output origin stride before scan hz)
    (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
      (crossWidth N cell ∘ ord.symm) u ≤ ar.header.blocks*(ar.h*ar.b))

variable {reports : Fin (R+1) → ReportLayout} (roster : ReceivedRows reports C)
    (sections : Fin (R+1) → OpenSuffix.Inputs)
    {post : Fin (R+1) → AfterTasks} {beforeTasks : Fin (R+1) → BeforeTasks}
    {banks : Fin (R+1) → CellBanks.Layout} {cursor : Fin (R+1) → ReportCursor} {description : Fin (R+1) → ℕ}
local notation3 (prettyPrint := false) "slot" => packedSlotEmbedding N cell ord label ar.header.blocks (ar.h*ar.b) cap
local notation3 (prettyPrint := false) "whereTeam" c => (roster.order.symm c).1

include writer symbols handoff receipt tab in
/-- The receiving teams read exactly the recovered physical routed bits and
substituted raw inputs, after their actual arbitrarily guessed reports have
already been stored. This applies also to rejected cell data. -/
theorem visited_report_words_at_inputs (hg : 0<g) (room : r*(2*(G.program.length+t)+R*link)≤V*g)
    (place : LivePlacement N cell edgeID portID lp) (input : Fin pins → Bool)
    (subst : ∀ u, SubstitutionAt (PL u) (extendGuess input) (H u).initial)
    (assigned : ∀ z : FreePort R r (G.program.length+t),
      let c := cell (N.attach (freeLane hg room z).1)
      owner c.val=group (label c axis))
    (pointers : ∀ u, (host u).packets=ar.header.packetBase ∧ (host u).singles=ar.singleBank)
    (baseAddr : origin=ar.cellBank) (strideAddr : stride=ar.cellStride) (cells : C≤ar.cells)
    (belongs : ∀ u (i : Fin (roster.cells u).length),group (label (roster.order ⟨u,i⟩) axis)=u)
    (ready : ∀ u, OpenSuffix.Ready (sections u) (teamPub u 0).val (readings (visits u).owned.val.2.2) W)
    (placed : ∀ u, OpenSuffix.Placement (sections u) ar (beforeTasks u) (teamPub u 0).val
      (readings (visits u).owned.val.2.2))
    (alloc : ∀ u, ReportAllocation (beforeTasks u) (post u) (banks u) (reports u) (roster.cells u) (cursor u))
    (seed : ∀ u, PreparedReportInput (teamPub u) (visits u).controls.val.2.2 (roster.cells u) (cursor u) (description u))
    (origins : ∀ u, (banks u).bankStart=origin) (strides : ∀ u, (banks u).stride=stride)
    (widths : ∀ u (i : Fin (roster.cells u).length), ((roster.cells u).get i).supplied=suppliedSize N cell (roster.order ⟨u,i⟩)) :
    SourceWords N cell edgeID portID hg room lp origin stride (freeBits G input)
      (routedEnds N cell owners slot q) (fun c => readings (visits (whereTeam c)).reports.val.2.2) := by
  have original := native_source_words_at_inputs writer symbols handoff receipt N cell edgeID portID ord label tab cap hg
    room place input subst assigned pointers baseAddr strideAddr cells
  have eqn : hostWords label axis group (owned).pub (owned).output =
      (fun c => OpenSuffix.hostImage (teamPub (whereTeam c) 0).val (readings (visits (whereTeam c)).owned.val.2.2)) := by
    funext c
    obtain ⟨⟨u,i⟩,rfl⟩ := roster.order.surjective c
    let c := roster.order ⟨u,i⟩
    have who : (roster.order.symm c).1=u := congrArg Sigma.fst (roster.order.symm_apply_apply ⟨u,i⟩)
    have receiver : group (label c axis)=u := belongs u i
    change OpenSuffix.hostImage ((owned).pub (group (label c axis)) 0).val (readings ((owned).output (group (label c axis)))) =
      OpenSuffix.hostImage (teamPub (roster.order.symm c).1 0).val (readings (visits (roster.order.symm c).1).owned.val.2.2)
    rw [who,receiver]
    rfl
  rw [eqn] at original
  exact roster.sourceWords_after_reports N cell edgeID portID hg room lp origin stride (freeBits G input)
    (routedEnds N cell owners slot q) (a := ar) (H := sections) (visits := fun u => visits u)
    place ready placed alloc seed origins strides widths original

include writer symbols handoff receipt tab in
/-- The global receiving schedule specializes the two independent facts about
the sender's actual input lanes and the receiver's own compact cell enumeration. -/
theorem visited_report_source_words (hg : 0<g) (room : r*(2*(G.program.length+t)+R*link)≤V*g)
    (place : LivePlacement N cell edgeID portID lp) (input : Fin pins → Bool)
    (subst : ∀ u, SubstitutionAt (PL u) (extendGuess input) (H u).initial)
    (assigned : ∀ c : Fin C, owner c.val=group (label c axis))
    (pointers : ∀ u, (host u).packets=ar.header.packetBase ∧ (host u).singles=ar.singleBank)
    (baseAddr : origin=ar.cellBank) (strideAddr : stride=ar.cellStride) (cells : C≤ar.cells)
    (belongs : ∀ u (i : Fin (roster.cells u).length), owner (roster.order ⟨u,i⟩).val=u)
    (ready : ∀ u, OpenSuffix.Ready (sections u) (teamPub u 0).val (readings (visits u).owned.val.2.2) W)
    (placed : ∀ u, OpenSuffix.Placement (sections u) ar (beforeTasks u) (teamPub u 0).val
      (readings (visits u).owned.val.2.2))
    (alloc : ∀ u, ReportAllocation (beforeTasks u) (post u) (banks u) (reports u) (roster.cells u) (cursor u))
    (seed : ∀ u, PreparedReportInput (teamPub u) (visits u).controls.val.2.2 (roster.cells u) (cursor u) (description u))
    (origins : ∀ u, (banks u).bankStart=origin) (strides : ∀ u, (banks u).stride=stride)
    (widths : ∀ u (i : Fin (roster.cells u).length), ((roster.cells u).get i).supplied=suppliedSize N cell (roster.order ⟨u,i⟩)) :
    SourceWords N cell edgeID portID hg room lp origin stride (freeBits G input)
      (routedEnds N cell owners slot q) (fun c => readings (visits (whereTeam c)).reports.val.2.2) := by
  exact visited_report_words_at_inputs visits writer symbols handoff receipt N cell edgeID portID ord label tab cap
    roster sections hg room place input subst (fun z => assigned (cell (N.attach (freeLane hg room z).1))) pointers
    baseAddr strideAddr cells (fun u i => (assigned (roster.order ⟨u,i⟩)).symm.trans (belongs u i)) ready placed alloc seed
    origins strides widths

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalMatchingSourceThroughReports
section
/-! # The actual signed source words before the argument writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing PackedHistoryCircuit
open BorderVNP.Cube Cube.Physical Cube.Scatter Cube.TeamRows Scatter.Assignment DiagonalTallyPacketEmit
open FiniteEvaluator Evaluator SignedPrep Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit
open Packing.Directory CellAddressPhysical Cube.MeanChoice Cube.LabelIndex Cube.NativeIntervals Cube.HostScatter
open TeamContraction.JointHeader CubeHeaderInstall LocalRow Physical.NativeAssignments
open Diagonal.ExternalSew Diagonal.ExternalSew.Fragments Cube.HostAddress DiagonalTallyCellReports DiagonalTallyAllocation
open CellMacro.Generator CompactMachine
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500

variable {R r t pins₀ link inner n w V wordSize entries desc D sz np d k b : ℕ}
    {Edge : Type} {G : Wiring R r t pins₀ link inner n Edge}
    {pin : Fin pins₀ → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {H : Fin (R+1) → TeamHistory w} {ib hb sb : Fin (R+1) → ℕ}
    {owner : ℕ → Fin (R+1)} (task : SignedTaskArena.Layout)
    {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    {σ : Type} [Fintype σ]
local notation3 (prettyPrint := false) "dir" => freeDirectory R r (G.program.length+t) link V wordSize entries desc
local notation3 (prettyPrint := false) "pinRows" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
variable    (N : Network D (FreeBlock R V) (fun _ => wordSize)) (cell : N.Site → Fin task.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin sz) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : FreeBlock R V ↪ Fin np)
    (F : Fields sz task.cube.cables np task.cube.cells d k b σ) (x : Fin (R+1) → σ → Bool)
    (original : Fin entries ↪ N.Site)
    (bounds : (freeDirectory R r (G.program.length+t) link V wordSize entries desc).DestinationBounds)
    (base geo gap : ℕ) (profile mid : Fin (R+1) → Memory w)
    {decl : LengthDeclaration task.cube.n task.cube.header.d} {group : Fin task.cube.header.d → Fin (R+1)}
    {template : Frame} {id : TableEntry task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s → ℕ} {count : ℕ}
    (alphabet : 0<task.cube.header.d)
    (owned : TeamRows.Returns (Fin (R+1)) task.cube w)
    (scan : ∀ u, ReportsThrough (owned.pub u) (owned.macros u) (owned.finalRegs u) (owned.output u))
local notation3 (prettyPrint := false) "live" => (Function.Embedding.refl (FreeBlock R V))
local notation3 (prettyPrint := false) "privateRows" => NativeDemands.privatePair N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "liveRows" => NativeDemands.livePair N cell edgeID portID dir original live gap
variable {f : ReturnedDelivery G pin ext L (freeDirectory R r (G.program.length+t) link V wordSize entries desc)
  (NativeDemands.privatePair N cell edgeID portID (freeDirectory R r (G.program.length+t) link V wordSize entries desc)
    original (Function.Embedding.refl (FreeBlock R V)) gap)
  (NativeDemands.livePair N cell edgeID portID (freeDirectory R r (G.program.length+t) link V wordSize entries desc)
    original (Function.Embedding.refl (FreeBlock R V)) gap)
  owner task.cube.cellBank task.cube.cellStride H (fun u => G.pinLayout u (ib u) (hb u) (sb u))}
local notation3 (prettyPrint := false) "head(" u ")" => ((H u).pub 0).val
local notation3 (prettyPrint := false) "pr(" u ")" => privateLayout (head(u)) geo task.cube.cables task.cube.cells (dir).entries (dir).description gap
local notation3 (prettyPrint := false) "tabs" => bases geo task.cube.cables task.cube.cells (dir).entries
local notation3 (prettyPrint := false) "p₀(" u ")" => ISA.placement (readings (mid u)) (pr(u)).raw
local notation3 (prettyPrint := false) "l₀(" u ")" => ISA.placement (readings (mid u)) (tabs).livePairs
local notation3 (prettyPrint := false) "published(" u ")" => ISA.publish (mid u) (head(u)) base ((dir).directory (p₀(u)) (l₀(u)))
local notation3 (prettyPrint := false) "canonical(" u ")" => ISA.publish (mid u) (head(u)) base ((dir).directory privateRows liveRows)
local notation3 (prettyPrint := false) "dataRows" => NativeDemands.rows N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "recv" => NativeDemands.receiver N cell edgeID portID dir original live gap bounds
local notation3 (prettyPrint := false) "amount" => fun i : Fin (dataRows).length => dataRows[i.val].width
local notation3 (prettyPrint := false) "labels" => meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d alphabet
local notation3 (prettyPrint := false) "ownerMap" => greedyOwner (blocks:=task.cube.header.blocks) (K:=task.cube.K) (h:=task.cube.h) R task.cube.b task.cube.s labels recv amount

local notation3 (prettyPrint := false) "edgeOrder" => NativeDemands.cableOrder N cell edgeID

private theorem mean_host_capacity {depth cables C : ℕ} {Port Data : Type} [Fintype Data] {bit : Port → ℕ}
    (a : CubeArena.Layout) (model : Network depth Port bit) (tile : model.Site → Fin C)
    (ord : model.CrossingEdge tile ≃ Fin cables) (toCell : Data → Fin C) (size : Data → ℕ)
    (positive : 0<a.header.d) {volume : ℝ} {mass : ℕ}
    (budget : PackedLabelBudget model tile toCell size volume mass (a.header.d^(a.n+1)))
    (lane : 0<a.h*a.b) (blocks : a.header.blocks=blocksFor volume (a.h*a.b) (a.header.d^(a.n+1))) :
    let label := meanPackedLabel model tile toCell size (List.finRange C) a.n a.header.d positive
    ∀ u,load (cablePair ord (crossSrc model tile) (crossDst model tile) label)
      (crossWidth model tile ∘ ord.symm) u ≤ a.header.blocks*(a.h*a.b) := by
  intro label u
  rw [blocks]
  exact load_le_blocks ord (crossSrc model tile) (crossDst model tile) (crossWidth model tile) label
    (fun e => e.2) ((Nat.cast_nonneg _).trans budget.dataVolume) lane (pow_pos positive _)
    (meanPackedLoads model tile toCell size (List.finRange C) (List.nodup_finRange _)
      (by ext; simp) a.n a.header.d positive budget).1 u

include G owned task N cell aux siteID edgeID portID F x original bounds base geo gap profile mid alphabet in
/-- The native writer recovers both endpoint and literal source words in the physical
host-scatter image at the original compact owner of each cell. -/
theorem SharedWriters.matching_source_at_hosts
    (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) task.cube.header.blocks task.cube.K task.cube.h decl group)
    (handoff : OwnedHandoff f g src task.cube decl group template id count owned)
    (matchQ : Matching task.cube ownerMap decl (f.receivedRows g group))
    (observed : ObservedOwned task.cube decl group owned ownerMap (f.receivedRows g group) matchQ.val)
    (net : ∀ u, Represents N cell aux siteID edgeID portID F (x u)) (ids : ∀ c,(F.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k≤b) (wordFit : b≤w) (positive : 0<task.cube.cells)
    (img : ∀ u, Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) (x u) geo (readings (profile u)))
    (place : ∀ u,(pr(u)).Image (readings (profile u)) (dir).entries (readings (mid u)))
    (fit : ∀ u,(pr(u)).Fits w (readings (profile u)))
    (hdr : ∀ u,Header (head(u)) geo task.cube.cables task.cube.cells (dir).entries (readings (profile u)))
    (reserve : base+7*(dir).candidates≤geo) (endGeo : geo+5*task.cube.cables≤task.cube.header.header)
    (geoFit : geo<2^w) (teams : (dir).teams≤2^w) (procs : (dir).processors≤2^w) (fields : (dir).fields≤2^w)
    (literal : (dir).literal<2^w) (cells : task.cube.cells≤2^w) (stride : task.cube.cellStride≤2^w)
    (capacity : ∀ c,suppliedSize N cell c+gap+(∑ j,if cell (original j)=c then (dir).description else 0)≤task.cube.cellStride)
    {I : Type} [Fintype I] {sc : I → Fin task.cube.cells} {sid : I ↪ ℕ} {sw : I → ℕ}
    (B : Fin (R+1) → BroadcastFrame) (processor : ∀ u,Pins.ProcessorFields ((pinRows) u))
    {guess : Fin (R+1) → ℕ → Bool} (source : ∀ u,ProfileRouteInputs (processor u) (B u) (H u).pub (guess u) (canonical(u)))
    (team : ∀ u,(B u).team=u.val)
    (write : ∀ u,SlottedWriter task.cube dir privateRows liveRows ((pinRows) u) (H u).pub (mid u) base sc sid sw)
    {old : Fin (R+1) → Fin 81 → Word w} {fresh gates outputs width off ell controls X : ℕ}
    {Gbits : Fin (R+1) → List Bool} {claims : Fin (R+1) → List (List Bool)} {pad : Fin (R+1) → ℕ}
    {raw : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    (room : ∀ u,PinnedRawInput (ar:=task.cube) (D:=dir) (pp:=privateRows) (lp:=liveRows) (pub:=(H u).pub)
      (slotted:=mid u) (base:=base) (B u) (old u) fresh gates outputs width off ell controls
      (Gbits u) (claims u) (pad u) raw R X)
    (decoded : (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) raw.1),
      fun row j => readCode (task.cube.header.cap+1) (raw.2 row j))=decl)
    (history : ∀ u, ∃ (regs lastReg : Bank w) (events : List (TeamRAM.Event w)) (last : Memory w)
      (W : WriterHistory task.cube.n (Cube.Tally.selectorWidth task.cube.n task.cube.K task.cube.h)
        (H u).pub (H u).macros regs (canonical(u)) events lastReg last),
      DemandInput task.cube dir privateRows liveRows owner (H u).pub W.dataInput ∧
      src u=readings W.sharedInput)
    {volume : ℝ} {mass : ℕ}
    (budget : PackedLabelBudget N cell recv amount volume mass (task.cube.header.d^(task.cube.n+1)))
    (lane : 0<task.cube.h*task.cube.b)
    (blocks : task.cube.header.blocks=blocksFor volume (task.cube.h*task.cube.b) (task.cube.header.d^(task.cube.n+1)))
    (hg : 0<wordSize) (roomFree : r*(2*(G.program.length+t)+R*link)≤V*wordSize)
    (input : Fin pins₀ → Bool) (subst : ∀ u,Pins.SubstitutionAt ((pinRows) u) (Pins.extendGuess input) (H u).initial)
    {reports : Fin (R+1) → ReportLayout} (roster : ReceivedRows reports task.cube.cells)
    (sections : Fin (R+1) → OpenSuffix.Inputs)
    {beforeTasks : Fin (R+1) → BeforeTasks}
    (served : (∀ u (i : Fin (roster.cells u).length),
      readings (owned.output u) (task.cube.hostDirectory+2*(roster.order ⟨u,i⟩).val)=u.val) ∨
      ∀ u (i : Fin (roster.cells u).length), ownerMap matchQ.val.1
        (labels (roster.order ⟨u,i⟩) (chosen task.cube.b task.cube.s matchQ.val.1))=u)
    (opened : ∀ u, OpenSuffix.Placement (sections u) task.cube (beforeTasks u) (owned.pub u 0).val
      (readings (owned.output u))) :
    let slot := packedSlotEmbedding N cell edgeOrder labels task.cube.header.blocks (task.cube.h*task.cube.b)
      (mean_host_capacity task.cube N cell edgeOrder recv amount alphabet budget lane blocks)
    SourceWords N cell edgeID portID hg roomFree liveRows task.cube.cellBank task.cube.cellStride (freeBits G input)
      (routedEnds N cell ownerMap slot matchQ.val)
      (fun c => OpenSuffix.hostImage (owned.pub (roster.order.symm c).1 0).val
        (readings (owned.output (roster.order.symm c).1))) := by
  intro slot
  choose regs lastReg events last W demand shared using history
  have keys (u : Fin (R+1)) (j : (dir).DestinationKey) :
      (dir).keyPlacement privateRows liveRows j=(dir).keyPlacement (p₀(u)) (l₀(u)) j :=
    NativeDemands.returned_key_placements N cell edgeID portID dir original live gap (fun _ => rfl)
      aux siteID F (x u) (net u) ids fieldRoom (head(u)) geo (readings (profile u)) (readings (mid u))
      (img u) (place u) (fit u) j
  have rowsEq (u : Fin (R+1)) : (dir).directory privateRows liveRows=(dir).directory (p₀(u)) (l₀(u)) :=
    (dir).directory_congr_keys _ _ _ _ bounds (keys u)
  have images (u : Fin (R+1)) : canonical(u)=published(u) := congrArg (ISA.publish (mid u) (head(u)) base) (rowsEq u)
  have tables := writer.matching_host_tables task dir N cell aux siteID edgeID portID F x original live bounds
    base geo gap profile mid alphabet symbols handoff matchQ observed net ids fieldRoom hk wordFit positive
    (fun _ => rfl) img place fit hdr reserve endGeo geoFit teams procs fields literal cells stride capacity
    B processor (fun u => images u ▸ source u) team (fun u => (write u).withKeyPlacements (keys u))
    (fun u => (room u).commonPlacement (rowsEq u)) decoded (fun u => by
      rw [←images u]
      exact ⟨regs u,lastReg u,events u,last u,W u,(demand u).ready,(demand u).records,shared u⟩)
  obtain ⟨pointers,intervalMem,earlier,row,tab⟩ := tables
  have stored : LivePlacement N cell edgeID portID (l₀(0)) := live_placement_of_image N cell edgeID portID aux siteID F
    (net 0) ids fieldRoom original (head(0)) geo (dir).description gap (readings (profile 0)) (readings (mid 0))
    (img 0) (place 0)
  have placement : LivePlacement N cell edgeID portID liveRows := fun a => (keys 0 (.inr a)).trans (stored a)
  have pointer (u : Fin (R+1)) : (hostLayout (owned).pub (owned).output u).cells=task.cube.hostDirectory :=
    (opened u).pointer
  have freeOwner (z : FreePort R r (G.program.length+t)) :
      let c := cell (N.attach (freeLane hg roomFree z).1)
      owner c.val=group (labels c (chosen task.cube.b task.cube.s matchQ.val.1)) := by
    intro c
    have rawOwner := free_owner_on_writer N cell edgeID portID hg roomFree privateRows liveRows (demand 0) placement z
    have same := writer.data_owner_after_owned symbols handoff observed 0 (W 0) (demand 0).ready (demand 0).records
      (shared 0) (pointer 0) c
    exact Fin.ext (rawOwner.symm.trans (same.trans (tab.cellOwner 0 c)))
  have rosterOwner (u : Fin (R+1)) (i : Fin (roster.cells u).length) :
      group (labels (roster.order ⟨u,i⟩) (chosen task.cube.b task.cube.s matchQ.val.1))=u := by
    rcases served with raw | logical
    · have word := tab.cellOwner u (roster.order ⟨u,i⟩)
      rw [pointer u] at word
      exact Fin.ext (word.symm.trans (raw u i))
    · exact (congrFun observed.allocation (labels (roster.order ⟨u,i⟩) (chosen task.cube.b task.cube.s matchQ.val.1))).symm.trans (logical u i)
  have before := native_source_words_at_inputs writer symbols handoff observed N cell edgeID portID edgeOrder labels tab
    (mean_host_capacity task.cube N cell edgeOrder recv amount alphabet budget lane blocks) hg roomFree placement input subst
    freeOwner pointers rfl rfl le_rfl
  have index (c : Fin task.cube.cells) :
      group (labels c (chosen task.cube.b task.cube.s matchQ.val.1))=(roster.order.symm c).1 := by
    obtain ⟨⟨u,i⟩,rfl⟩ := roster.order.surjective c
    exact (rosterOwner u i).trans (congrArg Sigma.fst (roster.order.symm_apply_apply ⟨u,i⟩)).symm
  have memories : hostWords labels (chosen task.cube.b task.cube.s matchQ.val.1) group owned.pub owned.output =
      (fun c => OpenSuffix.hostImage (owned.pub (roster.order.symm c).1 0).val
        (readings (owned.output (roster.order.symm c).1))) := by
    funext c
    change OpenSuffix.hostImage _ (readings (owned.output (group _)))=_
    rw [index c]
  rw [memories] at before
  exact before

include G owned scan task N cell aux siteID edgeID portID F x original bounds base geo gap profile mid alphabet in
/-- The actual owned output and its control and report successors suffice to read both
routed endpoints and the original free inputs, before any sparse argument is fitted. -/
theorem SharedWriters.matching_source_through_reports
    (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) task.cube.header.blocks task.cube.K task.cube.h decl group)
    (handoff : OwnedHandoff f g src task.cube decl group template id count owned)
    (matchQ : Matching task.cube ownerMap decl (f.receivedRows g group))
    (observed : ObservedOwned task.cube decl group owned ownerMap (f.receivedRows g group) matchQ.val)
    (net : ∀ u, Represents N cell aux siteID edgeID portID F (x u)) (ids : ∀ c,(F.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k≤b) (wordFit : b≤w) (positive : 0<task.cube.cells)
    (img : ∀ u, Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) (x u) geo (readings (profile u)))
    (place : ∀ u,(pr(u)).Image (readings (profile u)) (dir).entries (readings (mid u)))
    (fit : ∀ u,(pr(u)).Fits w (readings (profile u)))
    (hdr : ∀ u,Header (head(u)) geo task.cube.cables task.cube.cells (dir).entries (readings (profile u)))
    (reserve : base+7*(dir).candidates≤geo) (endGeo : geo+5*task.cube.cables≤task.cube.header.header)
    (geoFit : geo<2^w) (teams : (dir).teams≤2^w) (procs : (dir).processors≤2^w) (fields : (dir).fields≤2^w)
    (literal : (dir).literal<2^w) (cells : task.cube.cells≤2^w) (stride : task.cube.cellStride≤2^w)
    (capacity : ∀ c,suppliedSize N cell c+gap+(∑ j,if cell (original j)=c then (dir).description else 0)≤task.cube.cellStride)
    {I : Type} [Fintype I] {sc : I → Fin task.cube.cells} {sid : I ↪ ℕ} {sw : I → ℕ}
    (B : Fin (R+1) → BroadcastFrame) (processor : ∀ u,Pins.ProcessorFields ((pinRows) u))
    {guess : Fin (R+1) → ℕ → Bool} (source : ∀ u,ProfileRouteInputs (processor u) (B u) (H u).pub (guess u) (canonical(u)))
    (team : ∀ u,(B u).team=u.val)
    (write : ∀ u,SlottedWriter task.cube dir privateRows liveRows ((pinRows) u) (H u).pub (mid u) base sc sid sw)
    {old : Fin (R+1) → Fin 81 → Word w} {fresh gates outputs width off ell controls X : ℕ}
    {Gbits : Fin (R+1) → List Bool} {claims : Fin (R+1) → List (List Bool)} {pad : Fin (R+1) → ℕ}
    {raw : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    (room : ∀ u,PinnedRawInput (ar:=task.cube) (D:=dir) (pp:=privateRows) (lp:=liveRows) (pub:=(H u).pub)
      (slotted:=mid u) (base:=base) (B u) (old u) fresh gates outputs width off ell controls
      (Gbits u) (claims u) (pad u) raw R X)
    (decoded : (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) raw.1),
      fun row j => readCode (task.cube.header.cap+1) (raw.2 row j))=decl)
    (history : ∀ u, ∃ (regs lastReg : Bank w) (events : List (TeamRAM.Event w)) (last : Memory w)
      (W : WriterHistory task.cube.n (Cube.Tally.selectorWidth task.cube.n task.cube.K task.cube.h)
        (H u).pub (H u).macros regs (canonical(u)) events lastReg last),
      DemandInput task.cube dir privateRows liveRows owner (H u).pub W.dataInput ∧
      src u=readings W.sharedInput)
    {volume : ℝ} {mass : ℕ}
    (budget : PackedLabelBudget N cell recv amount volume mass (task.cube.header.d^(task.cube.n+1)))
    (lane : 0<task.cube.h*task.cube.b)
    (blocks : task.cube.header.blocks=blocksFor volume (task.cube.h*task.cube.b) (task.cube.header.d^(task.cube.n+1)))
    (hg : 0<wordSize) (roomFree : r*(2*(G.program.length+t)+R*link)≤V*wordSize)
    (input : Fin pins₀ → Bool) (subst : ∀ u,Pins.SubstitutionAt ((pinRows) u) (Pins.extendGuess input) (H u).initial)
    {reports : Fin (R+1) → ReportLayout} (roster : ReceivedRows reports task.cube.cells)
    (sections : Fin (R+1) → OpenSuffix.Inputs)
    {post : Fin (R+1) → AfterTasks} {beforeTasks : Fin (R+1) → BeforeTasks}
    {banks : Fin (R+1) → CellBanks.Layout} {cursor : Fin (R+1) → ReportCursor} {description : Fin (R+1) → ℕ}
    (served : (∀ u (i : Fin (roster.cells u).length),
      readings (owned.output u) (task.cube.hostDirectory+2*(roster.order ⟨u,i⟩).val)=u.val) ∨
      ∀ u (i : Fin (roster.cells u).length), ownerMap matchQ.val.1
        (labels (roster.order ⟨u,i⟩) (chosen task.cube.b task.cube.s matchQ.val.1))=u)
    (ready : ∀ u, OpenSuffix.Ready (sections u) (owned.pub u 0).val (readings (owned.output u)) w)
    (opened : ∀ u, OpenSuffix.Placement (sections u) task.cube (beforeTasks u) (owned.pub u 0).val
      (readings (owned.output u)))
    (alloc : ∀ u,ReportAllocation (beforeTasks u) (post u) (banks u) (reports u) (roster.cells u) (cursor u))
    (seed : ∀ u,PreparedReportInput (owned.pub u) (scan u).controls.val.2.2 (roster.cells u) (cursor u) (description u))
    (origins : ∀ u,(banks u).bankStart=task.cube.cellBank) (strides : ∀ u,(banks u).stride=task.cube.cellStride)
    (widths : ∀ u (i : Fin (roster.cells u).length),((roster.cells u).get i).supplied=suppliedSize N cell (roster.order ⟨u,i⟩)) :
    let slot := packedSlotEmbedding N cell edgeOrder labels task.cube.header.blocks (task.cube.h*task.cube.b)
      (mean_host_capacity task.cube N cell edgeOrder recv amount alphabet budget lane blocks)
    SourceWords N cell edgeID portID hg roomFree liveRows task.cube.cellBank task.cube.cellStride (freeBits G input)
      (routedEnds N cell ownerMap slot matchQ.val)
      (fun c => readings (scan (roster.order.symm c).1).reports.val.2.2) := by
  intro slot
  have before := writer.matching_source_at_hosts task N cell aux siteID edgeID portID F x original bounds base geo gap
    profile mid alphabet owned symbols handoff matchQ observed net ids fieldRoom hk wordFit positive img place fit
    hdr reserve endGeo geoFit teams procs fields literal cells stride capacity B processor source team write room decoded
    history budget lane blocks hg roomFree input subst roster sections served opened
  have placement : LivePlacement N cell edgeID portID liveRows :=
    Diagonal.ExternalSew.live_pair_slots N cell edgeID portID original gap
  exact roster.sourceWords_through_reports N cell edgeID portID hg roomFree liveRows task.cube.cellBank task.cube.cellStride
    (freeBits G input) (routedEnds N cell ownerMap slot matchQ.val) scan task.cube sections placement ready opened alloc seed
    origins strides widths before

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReportSourcePlacement
section
/-! # Reading the same source and report from equal occupied placement rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses BorderVNP.Cube Cube.Physical
open scoped Classical

variable {D R r w link V g C m n entries desc : ℕ}
    {N : Network D (FreeBlock R V) (fun _ => g)} {cell : N.Site → Fin C}
    {edgeID : N.Edge ↪ Fin m} {portID : FreeBlock R V ↪ Fin n} {hg : 0<g}
    {room : r*(2*w+R*link)≤V*g} {origin stride : ℕ} {input : FreePort R r w → Bool}
    {ends : Bool → LiveBit N cell → Bool} {mem : Fin C → ℕ → ℕ}
    {pp lp pp' lp' : ℕ → ℕ × ℕ}
local notation3 (prettyPrint := false) "D₀" => freeDirectory R r w link V g entries desc

/-- Each actual literal uses one finite live destination. Agreement at the
directory's occupied keys therefore transports the entire physical source. -/
theorem SourceWords.withKeyPlacements
    (words : SourceWords N cell edgeID portID hg room lp origin stride input ends mem)
    (keys : ∀ k,(D₀).keyPlacement pp lp k=(D₀).keyPlacement pp' lp' k) :
    SourceWords N cell edgeID portID hg room lp' origin stride input ends mem := by
  refine ⟨words.crossing,?_⟩
  intro z a c
  have key : lp (a.1.1.val*V+a.1.2.val)=lp' (a.1.1.val*V+a.1.2.val) :=
    keys (.inr a.1)
  have address : laneAddress lp' a=laneAddress lp a := by
    unfold laneAddress
    rw [key]
  rw [address]
  exact words.free z

/-- Read on the same native owner even when one index was reconstructed by
inverting the compact roster and the other by the original public selector. -/
theorem SourceWords.reindexOwners {T : Type*} (read : T → ℕ → ℕ) {left right : Fin C → T}
    (words : SourceWords N cell edgeID portID hg room lp origin stride input ends (fun c => read (left c)))
    (same : ∀ c,left c=right c) :
    SourceWords N cell edgeID portID hg room lp origin stride input ends (fun c => read (right c)) := by
  rw [←funext same]
  exact words

end Diagonal.ExternalSew.Fragments

namespace RoutingISA.SignedTaskArena

open Packing VPVNP.BurstRAM

/-- Equality on the native directory's finite keys suffices to keep the
publication and every downstream retained report word at the same memory. -/
theorem ReportWords.withKeyPlacements {w head base : ℕ} {a : Layout} {D : Directory.Layout}
    {m : Memory w} {pp lp pp' lp' : ℕ → ℕ × ℕ} {written result : ℕ → ℕ} {signed : Bool}
    (ret : ReportWords a head (readings (Directory.ISA.publish m head base (D.directory pp lp))) written result signed)
    (bounds : D.DestinationBounds) (keys : ∀ k,D.keyPlacement pp lp k=D.keyPlacement pp' lp' k) :
    ReportWords a head (readings (Directory.ISA.publish m head base (D.directory pp' lp'))) written result signed := by
  rwa [←D.directory_congr_keys pp lp pp' lp' bounds keys]

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFundedReportWordPlacement
section
/-! # Transport the original report along the same placements as the funded writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open Packing VPVNP.BurstRAM

/-- Equal private and live placement functions name the same published directory
at the same RAM, frame, owned output, and signed report. -/
theorem ReportWords.withEqualPlacements {w frame first base : ℕ} {a : Layout} {D : Directory.Layout}
    {m : Memory w} {pp lp pp' lp' : ℕ → ℕ × ℕ} {written out : ℕ → ℕ} {signed : Bool}
    (ret : ReportWords a frame (readings (Directory.ISA.publish m first base (D.directory pp lp))) written out signed)
    (placements : pp=pp' ∧ lp=lp') :
    ReportWords a frame (readings (Directory.ISA.publish m first base (D.directory pp' lp'))) written out signed := by
  obtain ⟨rfl,rfl⟩ := placements
  exact ret

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateCanonicalHostSource
section
/-! # The canonical host directory on a candidate's original returned pin -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank LocalRow BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

open CellMacro.Generator RoutingISA.CompactMachine PackedHistoryCircuit

variable {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits)
    (cell : N.Site → Fin task.cube.cells) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (origin gap : ℕ)
    (f : BroadcastFrame) (hdr : List Bool) (fields : Pins.ProcessorFields (a.operands u slot packet).layout)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (v : Fin g → Bool)
    (postPin : Bank w) (pinMem : Memory w)

variable {R X baseFrame : ℕ} {pp lp : ℕ → ℕ × ℕ} {word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration task.cube.n task.cube.header.d}
    {group : Fin task.cube.header.d → Fin (R+1)} {guesses : ℕ → Bool}
    {I A : Type} [Fintype I] {host : I → Fin task.cube.cells} {ids : I ↪ ℕ} {size : I → ℕ}
    {recv : A → Fin task.cube.cells} {amount : A → ℕ}
    (site : SignedPrep.CandidateSite (X:=X) task.cube dir pp lp word owner decl group baseFrame a.next
      (a.operands u slot packet).layout fields f guesses pub mac postPin pinMem host ids size N cell recv amount)

local notation3 (prettyPrint := false) "pr" => privateLayout a.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
local notation3 (prettyPrint := false) "tabs" => bases origin task.cube.cables task.cube.cells dir.entries

variable {task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields pub mac v postPin pinMem}

local notation3 (prettyPrint := false) "canonP" => NativeDemands.privatePair N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "canonL" => NativeDemands.livePair N cell edgeID portID dir original live gap

/-- The two placement tables on this site's real middle RAM agree at all
occupied keys with the original semantic operands. The publisher and its
writer therefore realize the semantic directory on that same return, and
its report words transfer with their original addresses and sign. -/
theorem PublishedPin.candidateCanonicalEntry
    (pin : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields
      pub mac v postPin pinMem site.geometryRegs site.geometry site.used site.profileCost)
    {ns cb lb wb : ℕ} {σ : Type} [Fintype σ] (aux : N.Site → ℕ) (ids : N.Site ↪ Fin ns)
    (geom : Fields ns task.cube.cables p task.cube.cells cb lb wb σ) (x : σ → Bool)
    (rep : Packing.CellAddressPhysical.Represents N cell aux ids edgeID portID geom x) (cells : ∀ c,(geom.cells c).val=c.val)
    (width : ∀ j,bits (live j)=dir.block)
    (small : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^wb)
    (image : Image geom (ids ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings site.geometry))
    (bounds : dir.DestinationBounds) :
    let raw := Directory.ISA.placement (readings site.middle) (pr).raw
    let resident := Directory.ISA.placement (readings site.middle) (tabs).livePairs
    (∀ j,dir.keyPlacement raw resident j=dir.keyPlacement canonP canonL j) ∧
      site.published.val.2.2=Directory.ISA.publish site.middle a.frame a.next (dir.directory canonP canonL) ∧
      Nonempty (SlottedWriter task.cube dir canonP canonL (a.operands u slot packet).layout pub site.middle a.next
        (Sum.elim (Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells))
          (cell ∘ original)) (numbered (reserveID (C:=task.cube.cells) (suppliedID N cell edgeID portID)))
        (Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)) (fun _ => dir.description))) ∧
      ∀ (head : ℕ) (written result : ℕ → ℕ) (signed : Bool),
        SignedTaskArena.ReportWords task head (readings (Directory.ISA.publish site.middle head a.next
          (dir.directory raw resident))) written result signed →
          SignedTaskArena.ReportWords task head (readings (Directory.ISA.publish site.middle head a.next
            (dir.directory canonP canonL))) written result signed := by
  intro raw resident
  have physical := pin.canonicalSlottedReturn task dir N cell edgeID portID original live a u slot packet
    origin gap f hdr fields pub mac v postPin pinMem site.geometryRegs site.geometry site.used site.profileCost
    site.epoch site.published aux ids geom x rep cells width small image bounds
  obtain ⟨keys,actual,writer⟩ := physical
  have occupied : ∀ j,dir.keyPlacement raw resident j=dir.keyPlacement canonP canonL j := by
    simpa only [site.epochMemory] using keys
  refine ⟨occupied,?_,?_,fun _ _ _ _ words => words.withKeyPlacements bounds occupied⟩
  · simpa only [site.epochMemory] using actual
  · simpa only [site.epochMemory] using writer

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateLiteralHostSource
section
/-! # Canonical host rows at the literal directory of an issued site -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank LocalRow BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

open CellMacro.Generator RoutingISA.CompactMachine PackedHistoryCircuit

variable {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits)
    (cell : N.Site → Fin task.cube.cells) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (origin gap : ℕ)
    (f : BroadcastFrame) (hdr : List Bool) (fields : Pins.ProcessorFields (a.operands u slot packet).layout)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (v : Fin g → Bool)
    (postPin : Bank w) (pinMem : Memory w)

variable {R X baseFrame literal : ℕ} {pp lp : ℕ → ℕ × ℕ} {word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration task.cube.n task.cube.header.d}
    {group : Fin task.cube.header.d → Fin (R+1)} {guesses : ℕ → Bool}
    {I A : Type} [Fintype I] {host : I → Fin task.cube.cells} {ids : I ↪ ℕ} {size : I → ℕ}
    {recv : A → Fin task.cube.cells} {amount : A → ℕ}
    (site : SignedPrep.CandidateSite (X:=X) task.cube { dir with literal := literal } pp lp word owner decl group baseFrame a.next
      (a.operands u slot packet).layout fields f guesses pub mac postPin pinMem host ids size N cell recv amount)

local notation3 (prettyPrint := false) "pr" => privateLayout a.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
local notation3 (prettyPrint := false) "tabs" => bases origin task.cube.cables task.cube.cells dir.entries

variable {task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields pub mac v postPin pinMem}

local notation3 (prettyPrint := false) "canonP" => NativeDemands.privatePair N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "canonL" => NativeDemands.livePair N cell edgeID portID dir original live gap

/-- A site issued with an equal literal extent has the same observable rows,
published RAM and W writer on its original middle memory. The word-bound and
semantic row names refer to the canonical directory. -/
theorem PublishedPin.candidateCanonicalEntryAtLiteral
    (same : literal=dir.literal)
    (pin : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields
      pub mac v postPin pinMem site.geometryRegs site.geometry site.used site.profileCost)
    {ns cb lb wb : ℕ} {σ : Type} [Fintype σ] (aux : N.Site → ℕ) (ids : N.Site ↪ Fin ns)
    (geom : Fields ns task.cube.cables p task.cube.cells cb lb wb σ) (x : σ → Bool)
    (rep : Packing.CellAddressPhysical.Represents N cell aux ids edgeID portID geom x) (cells : ∀ c,(geom.cells c).val=c.val)
    (width : ∀ j,bits (live j)=dir.block)
    (small : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^wb)
    (image : Image geom (ids ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings site.geometry))
    (bounds : dir.DestinationBounds) :
    let raw := Directory.ISA.placement (readings site.middle) (pr).raw
    let resident := Directory.ISA.placement (readings site.middle) (tabs).livePairs
    (∀ j,dir.keyPlacement raw resident j=dir.keyPlacement canonP canonL j) ∧
      site.published.val.2.2=Directory.ISA.publish site.middle a.frame a.next (dir.directory canonP canonL) ∧
      Nonempty (SlottedWriter task.cube dir canonP canonL (a.operands u slot packet).layout pub site.middle a.next
        (Sum.elim (Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells))
          (cell ∘ original)) (numbered (reserveID (C:=task.cube.cells) (suppliedID N cell edgeID portID)))
        (Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)) (fun _ => dir.description))) ∧
      ∀ (head : ℕ) (written result : ℕ → ℕ) (signed : Bool),
        SignedTaskArena.ReportWords task head (readings (Directory.ISA.publish site.middle head a.next
          (dir.directory raw resident))) written result signed →
          SignedTaskArena.ReportWords task head (readings (Directory.ISA.publish site.middle head a.next
            (dir.directory canonP canonL))) written result signed := by
  subst literal
  exact PublishedPin.candidateCanonicalEntry (task:=task) (original:=original) (live:=live) (portID:=portID)
    site pin aux ids geom x rep cells width small image bounds

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPhysicalReturnCanonicalEntry
section
/-! # The canonical report words on the actual epoch and directory returns -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank LocalRow BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

open CellMacro.Generator RoutingISA.CompactMachine PackedHistoryCircuit

variable {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits)
    (cell : N.Site → Fin task.cube.cells) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (origin gap : ℕ)
    (f : BroadcastFrame) (hdr : List Bool) (fields : Pins.ProcessorFields (a.operands u slot packet).layout)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (v : Fin g → Bool)
    (postPin : Bank w) (pinMem : Memory w)

variable {preRegs : Bank w} {prePlace middle : Memory w} {used cost : ℕ}

local notation3 (prettyPrint := false) "pr" => privateLayout a.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
local notation3 (prettyPrint := false) "tabs" => bases origin task.cube.cables task.cube.cells dir.entries

variable {task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields pub mac v postPin pinMem}

local notation3 (prettyPrint := false) "canonP" => NativeDemands.privatePair N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "canonL" => NativeDemands.livePair N cell edgeID portID dir original live gap

/-- The pin's own processor fields suffice to decode the actual middle memory. The epoch
and publication are the machine returns from that same pin and supply the complete
occupied keys, signed report readback and canonical native writer. -/
theorem PublishedPin.programCanonicalEntry
    (pin : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields
      pub mac v postPin pinMem preRegs prePlace used cost)
    (epoch : Returns epochPlacement pub mac postPin pinMem)
    (published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2)
    (epochMemory : epoch.val.2.2=middle)
    {ns cb lb wb : ℕ} {σ : Type} [Fintype σ] (aux : N.Site → ℕ) (ids : N.Site ↪ Fin ns)
    (geom : Fields ns task.cube.cables p task.cube.cells cb lb wb σ) (x : σ → Bool)
    (rep : Packing.CellAddressPhysical.Represents N cell aux ids edgeID portID geom x) (cells : ∀ c,(geom.cells c).val=c.val)
    (width : ∀ j,bits (live j)=dir.block)
    (small : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^wb)
    (image : Image geom (ids ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings prePlace))
    (bounds : dir.DestinationBounds) :
    let raw := Directory.ISA.placement (readings middle) (pr).raw
    let resident := Directory.ISA.placement (readings middle) (tabs).livePairs
    (∀ j,dir.keyPlacement raw resident j=dir.keyPlacement canonP canonL j) ∧
      published.val.2.2=Directory.ISA.publish middle a.frame a.next (dir.directory canonP canonL) ∧
      Nonempty (SlottedWriter task.cube dir canonP canonL (a.operands u slot packet).layout pub middle a.next
        (Sum.elim (Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells))
          (cell ∘ original)) (numbered (reserveID (C:=task.cube.cells) (suppliedID N cell edgeID portID)))
        (Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)) (fun _ => dir.description))) ∧
      ∀ (head : ℕ) (written result : ℕ → ℕ) (signed : Bool),
        SignedTaskArena.ReportWords task head (readings (Directory.ISA.publish middle head a.next
          (dir.directory raw resident))) written result signed →
          SignedTaskArena.ReportWords task head (readings (Directory.ISA.publish middle head a.next
            (dir.directory canonP canonL))) written result signed := by
  intro raw resident
  have physical := pin.canonicalSlottedReturn task dir N cell edgeID portID original live a u slot packet
    origin gap f hdr fields pub mac v postPin pinMem preRegs prePlace used cost
    epoch published aux ids geom x rep cells width small image bounds
  obtain ⟨keys,actual,writer⟩ := physical
  have occupied : ∀ j,dir.keyPlacement raw resident j=dir.keyPlacement canonP canonL j := by
    simpa only [epochMemory] using keys
  refine ⟨occupied,?_,?_,fun _ _ _ _ words => words.withKeyPlacements bounds occupied⟩
  · simpa only [epochMemory] using actual
  · simpa only [epochMemory] using writer

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end
