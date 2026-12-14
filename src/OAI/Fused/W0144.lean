-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.BorderVNP.DiagonalSignedReferenceFrame
import OAI.Fused.W0031
import OAI.Fused.W0110
import OAI.Fused.W0127b
import OAI.Fused.W0082
import OAI.Fused.W0115
import OAI.Fused.W0093
import OAI.Fused.W0130
import OAI.Fused.W0085
import OAI.Fused.W0125
import OAI.Fused.B0287x1
import OAI.Fused.W0107
import OAI.Fused.W0032
import OAI.Fused.W0116
import OAI.Fused.W0117

-- SOURCE OAI.Computability.BorderVNP.DiagonalReferenceDeclaredGroup
section
/-! # The native reference group's owner on every matching declared selector -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Scatter Scatter.Assignment SignedPrep TeamRows JointHeader
open private declaredTeam_eq from OAI.Fused.W0031

variable {R r t pins link inner n w : ℕ} {Edge : Type} {G : Wiring R r t pins link inner n Edge}
    {wire : WireLayout (R+1) r link} (ar : CubeArena.Layout) {decl : LengthDeclaration ar.n ar.header.d}
    {header : List Bool} {pin : Fin pins → Bool} {pub : HeaderExterior wire header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior wire header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior wire header → Fin (R+1) → Bank w}
    {mem : HeaderExterior wire header → Fin (R+1) → Memory w}
    (F : PreparationFrame G wire ar decl header pin pub mac reg mem)
    {A : Type*} [Fintype A] (label : Fin ar.cells → Label (ar.n+1) ar.header.d)
    (recv : A → Fin ar.cells) (width : A → ℕ)

local notation "who" => greedyOwner R ar.b ar.s label recv width

/-- The declaration stored in the reference frame suffices to identify the
group on every routed selector in its fibre: the field may vary across
declarations, while the selector may vary within one declaration. -/
theorem PreparationFrame.groupMap (scheduled : F.group=declaredTeam ar decl label recv width R)
    (q : Declared ar who decl) : F.group=who q.val.1 := by
  have shape : Routed.trueDeclaration ar.b ar.s q.val.1=decl := q.property
  have owner := declaredTeam_eq (R:=R) ar (Routed.trueDeclaration ar.b ar.s q.val.1) label recv width
    (Routed.physicalShared who q.val)
  exact scheduled.trans ((congrArg (fun d => declaredTeam ar d label recv width R) shape).symm.trans owner)

/-- Read the actual group numbers in the installed reference RAM and use
the native scheduler's image of the advertised rows. This identifies the
owner on the exact selected routed tuple before using a post-call receipt. -/
theorem PreparationFrame.groupMap_of_stored {head : ℕ} {before after : ℕ → ℕ}
    (result : GroupWeights.ScheduleResult (LocalRow.weightLayout ar head decl.1.val)
      (LocalRow.teamLayout ar R) before after)
    (image : GroupWeights.PhysicalImage (LocalRow.weightLayout ar head decl.1.val) before ar.header.blocks ar.b
      ar.K ar.h decl label recv width)
    (stored : ∀ g : Fin ar.header.d, after (ar.ownerBase+g.val)=(F.group g).val)
    (q : Declared ar who decl) : F.group=who q.val.1 := by
  apply F.groupMap ar label recv width _ q
  exact declared_owner_of_native_schedule result decl label recv width image F.group stored

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalProjectedOwnedReplay
section
/-! # Recovering the canonical writer on a returned ownership scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Tally SharedRows PackedHistoryCircuit
open BorderVNP.Cube.Scatter TeamRows Scatter.Assignment

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (wire : WireLayout (R+1) r link) (ar : CubeArena.Layout) (D : Packing.Directory.Layout)
    (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (decl : LengthDeclaration ar.n ar.header.d)
    (group : Fin ar.header.d → Fin (R+1)) (frame : ℕ) (header : List Bool) (len : header.length=wire.header)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)
local notation "X" => HeaderExterior wire header
local notation "entries" => List.length (D.directory pp lp)
local notation "rows" => ar.sharedRows frame (Fin.val (Prod.fst decl)) entries
local notation "tab" => ar.table frame (entries+ar.header.d.choose 2)
local notation "row" => RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h decl group
local notation "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "BF" u => G.transferFrame u wire.header (dst u)

variable (pub : HeaderExterior wire header → Fin (R+1) → Arg → Word w) (mac : HeaderExterior wire header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior wire header → Fin (R+1) → Bank w) (mem : HeaderExterior wire header → Fin (R+1) → Memory w)
    (epoch : ∀ x u, Returns epochPlacement (pub x u) (mac x u) (reg x u) (mem x u))
    (published : ∀ x u, Returns Packing.Directory.ISA.program (pub x u) (mac x u)
      (epoch x u).val.2.1 (epoch x u).val.2.2)
    (endReg : HeaderExterior wire header → Fin (R+1) → Bank w) (out : HeaderExterior wire header → Fin (R+1) → Memory w)
    (events : HeaderExterior wire header → Fin (R+1) → List (TeamRAM.Event w))
    (W : ∀ x u, WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) (pub x u) (mac x u)
      (published x u).val.2.1 (published x u).val.2.2 (events x u) (endReg x u) (out x u))

variable {G wire ar D pp lp owner decl group frame header pin guess dst ib hb sb pub mac reg mem
  epoch published endReg out events W}

set_option maxHeartbeats 1200000 in
/-- Express a replay and its ownership scan at the fields of its selected native
writer. The team histories, last memory, assignment, and observed shared bits
are exactly the ones on which the caller reached the scan. -/
theorem PreparationFrame.WriterProjection.owned_replay
    {F : PreparationFrame G wire ar decl header pin pub mac reg mem}
    (picked : PreparationFrame.WriterProjection G wire ar D pp lp owner decl group frame header
      pin guess dst ib hb sb pub mac reg mem epoch published endReg out events W F)
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    {template : DiagonalTallyPacketEmit.Frame} {eid : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}
    (x : HeaderExterior wire header) (H : Fin (R+1) → TeamHistory w)
    (f : ReturnedDelivery G pin x.val wire F.dataDir F.privatePlacement F.livePlacement F.cellOwner
      F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u)))
    (tableAt : f.table=F.tab) (rowAt : f.row=F.row) (writer : SharedWriters f F.rows (F.source x))
    (sub : ∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
      (F.guess u) (H u).initial)
    {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners}
    {endRows : TeamRows.Returns (Fin (R+1)) ar w}
    (active : OwnedHandoff f F.rows (F.source x) ar decl F.group template eid count endRows)
    (seen : ObservedOwned ar decl F.group endRows owners (f.receivedRows F.rows F.group) q) :
    ∃ actual : ReturnedDelivery G pin x.val wire D pp lp owner ar.cellBank ar.cellStride H (fun u => PL u),
      actual.table=tab ∧ actual.row=row ∧ SharedWriters actual rows (fun u => readings (W x u).sharedInput) ∧
      actual.receivedRows rows group=f.receivedRows F.rows F.group ∧
      OwnedHandoff actual rows (fun u => readings (W x u).sharedInput) ar decl group template eid count endRows ∧
      ObservedOwned ar decl group endRows owners (actual.receivedRows rows group) q ∧ HEq actual f ∧
      (∀ u, Pins.SubstitutionAt (PL u) (guess u) (H u).initial) ∧
      SymbolFrame rows (readings (W x 0).sharedInput) ar.header.blocks ar.K ar.h decl group := by
  let raw := f.receivedRows F.rows F.group
  let cert (directory : Packing.Directory.Layout) (left right : ℕ → ℕ × ℕ) (cellOwner : ℕ → Fin (R+1))
      (origin stride : ℕ) (input column reference : Fin (R+1) → ℕ) (digits : Fin (R+1) → ℕ → Bool)
      (g : SharedRows.Layout) (source : Fin (R+1) → ℕ → ℕ) (allocate : Fin ar.header.d → Fin (R+1)) : Prop :=
    ∃ actual : ReturnedDelivery G pin x.val wire directory left right cellOwner origin stride H
        (fun u => G.pinLayout u (input u) (column u) (reference u)),
      actual.table=tab ∧ actual.row=row ∧ SharedWriters actual g source ∧ actual.receivedRows g allocate=raw ∧
      OwnedHandoff actual g source ar decl allocate template eid count endRows ∧
      ObservedOwned ar decl allocate endRows owners (actual.receivedRows g allocate) q ∧ HEq actual f ∧
      (∀ u, Pins.SubstitutionAt (G.pinLayout u (input u) (column u) (reference u)) (digits u) (H u).initial) ∧
      SymbolFrame g (source 0) ar.header.blocks ar.K ar.h decl allocate
  have symbols := F.frame x
  rw [picked.anchor] at symbols
  have original : cert F.dataDir F.privatePlacement F.livePlacement F.cellOwner F.origin F.stride
      F.inputBase F.columnBase F.referenceBase F.guess F.rows (F.source x) F.group :=
    ⟨f,tableAt.trans picked.table,rowAt.trans picked.slot,writer,rfl,active,seen,HEq.rfl,sub,symbols⟩
  have sourceEq : F.source x=(fun u => readings (W x u).sharedInput) := funext (picked.image x)
  rw [picked.directory,picked.privatePairs,picked.livePairs,picked.owned,picked.origin,picked.stride,
    picked.input,picked.column,picked.reference,picked.guesses,picked.shared,sourceEq,picked.groupNumber] at original
  exact original

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalOwnerReplayTerm
section
/-! # Reading the original writer on an observed returned history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open Lean Meta Elab Term

private def replayParameters (proof : Expr) (head : Name) : TermElabM (NameMap Expr) := do
  let some application ← whnfUntil (← inferType proof) head |
    throwError "expected {head} on the opened history"
  let info ← getConstInfo head
  forallTelescope info.type fun parameters _ => do
    let mut fields : NameMap Expr := {}
    for parameter in parameters, value in application.getAppArgs do
      fields := fields.insert (← parameter.fvarId!.getUserName) value
    return fields

private def replayParameter (fields : NameMap Expr) (name : Name) : TermElabM Expr := do
  let some value := fields.find? name | throwError "missing reached owner parameter {name}"
  return value

/-- Apply the shared writer replay with the gate identifiers and row count from the actual
handoff, and the owner and routed assignment from its original observation. -/
elab "reachedSharedOwner% " selected:term:max exterior:term:max history:term:max delivery:term:max
    tableEq:term:max rowEq:term:max writer:term:max substitution:term:max handoff:term:max seen:term:max : term => do
  let projection ← elabTerm selected none
  let some frame ← whnfUntil (← inferType projection) ``PreparationFrame.WriterProjection |
    throwError "expected the original writer projection"
  let hand ← elabTerm handoff none
  let observation ← elabTerm seen none
  let issued ← replayParameters hand ``OwnedHandoff
  let observed ← replayParameters observation ``ObservedOwned
  let replay := Lean.mkConst ``PreparationFrame.WriterProjection.owned_replay frame.getAppFn.constLevels!
  let original := mkAppN replay (frame.getAppArgs.push projection)
  let inputs := #[← replayParameter observed `owners, ← replayParameter issued `template,
    ← replayParameter issued `id, ← replayParameter issued `count, ← elabTerm exterior none,
    ← elabTerm history none, ← elabTerm delivery none, ← elabTerm tableEq none, ← elabTerm rowEq none,
    ← elabTerm writer none, ← elabTerm substitution none, ← replayParameter observed `q,
    ← replayParameter issued `F, hand, observation]
  return mkAppN original inputs

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalProjectedReportObservation
section
/-! # Report observations on the canonical writer of an actual replay -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Tally SharedRows PackedHistoryCircuit
open BorderVNP.Cube.Scatter TeamRows Scatter.Assignment SignedPrep

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (wire : WireLayout (R+1) r link) (ar : CubeArena.Layout) (D : Packing.Directory.Layout)
    (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (decl : LengthDeclaration ar.n ar.header.d)
    (group : Fin ar.header.d → Fin (R+1)) (frame : ℕ) (header : List Bool) (len : header.length=wire.header)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)
local notation "X" => HeaderExterior wire header
local notation "entries" => List.length (D.directory pp lp)
local notation "rows" => ar.sharedRows frame (Fin.val (Prod.fst decl)) entries
local notation "tab" => ar.table frame (entries+ar.header.d.choose 2)
local notation "row" => RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h decl group
local notation "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "BF" u => G.transferFrame u wire.header (dst u)

variable (pub : HeaderExterior wire header → Fin (R+1) → Arg → Word w) (mac : HeaderExterior wire header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior wire header → Fin (R+1) → Bank w) (mem : HeaderExterior wire header → Fin (R+1) → Memory w)
    (epoch : ∀ x u, Returns epochPlacement (pub x u) (mac x u) (reg x u) (mem x u))
    (published : ∀ x u, Returns Packing.Directory.ISA.program (pub x u) (mac x u)
      (epoch x u).val.2.1 (epoch x u).val.2.2)
    (endReg : HeaderExterior wire header → Fin (R+1) → Bank w) (out : HeaderExterior wire header → Fin (R+1) → Memory w)
    (events : HeaderExterior wire header → Fin (R+1) → List (TeamRAM.Event w))
    (W : ∀ x u, WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) (pub x u) (mac x u)
      (published x u).val.2.1 (published x u).val.2.2 (events x u) (endReg x u) (out x u))

variable {G wire ar D pp lp owner decl group frame header pin guess dst ib hb sb pub mac reg mem
  epoch published endReg out events W}

variable (F : PreparationFrame G wire ar decl header pin pub mac reg mem)
    (fixed : Block (R+1))
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (template : DiagonalTallyPacketEmit.Frame) (eid : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (count : ℕ)
    (test : HeaderExterior wire header → NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners → TeamRows.Returns (Fin (R+1)) ar w → Prop)

/-- An observation on the actual matching route and the original joint return from the owner scan. -/
abbrev PreparationFrame.ObservedReportReplay : Prop :=
  ∀ operands : SharedWords ar decl, let z := F.replay fixed operands
    ∀ (H : Fin (R+1) → TeamHistory w)
      (delivery : ReturnedDelivery G pin z.1.val wire F.dataDir F.privatePlacement F.livePlacement F.cellOwner
        F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
      delivery.table=F.tab → delivery.row=F.row → SharedWriters delivery F.rows (F.source z.1) →
      (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) →
      (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
        (F.guess u) (H u).initial) → delivery.receivedRows F.rows F.group=operands.val →
      ∀ (q : Matching ar owners decl (delivery.receivedRows F.rows F.group))
        (endRows : TeamRows.Returns (Fin (R+1)) ar w),
        OwnedHandoff delivery F.rows (F.source z.1) ar decl F.group template eid count endRows →
        ObservedOwned ar decl F.group endRows owners (delivery.receivedRows F.rows F.group) q.val →
        test z.1 q.val endRows

variable {F}
local notation3 (prettyPrint := false) "writerProjection" => PreparationFrame.WriterProjection G wire ar D pp lp owner decl group frame header
  pin guess dst ib hb sb pub mac reg mem epoch published endReg out events W F
local notation3 (prettyPrint := false) "payload(" x ")" => (fun u => readings (W x u).sharedInput)

/-- The same report observation, with the directory, registers, writer input, and symbol
frame of the physically selected writer available to its handler. -/
abbrev PreparationFrame.WriterProjection.CanonicalReportReplay (_picked : writerProjection) : Prop :=
  ∀ operands : SharedWords ar decl, let z := F.replay fixed operands
    ∀ (H : Fin (R+1) → TeamHistory w)
      (delivery : ReturnedDelivery G pin z.1.val wire D pp lp owner ar.cellBank ar.cellStride H
        (fun u => G.pinLayout u (ib u) (hb u) (sb u))),
      delivery.table=tab → delivery.row=row → SharedWriters delivery rows (payload(z.1)) →
      (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) →
      (∀ u, Pins.SubstitutionAt (G.pinLayout u (ib u) (hb u) (sb u)) (guess u) (H u).initial) →
      delivery.receivedRows rows group=operands.val →
      ∀ (q : Matching ar owners decl (delivery.receivedRows rows group))
        (endRows : TeamRows.Returns (Fin (R+1)) ar w),
        OwnedHandoff delivery rows (payload(z.1)) ar decl group template eid count endRows →
        ObservedOwned ar decl group endRows owners (delivery.receivedRows rows group) q.val →
        SymbolFrame rows ((payload(z.1)) 0) ar.header.blocks ar.K ar.h decl group →
        test z.1 q.val endRows

set_option maxHeartbeats 1800000 in
/-- Use the selected writer on precisely the original replay, matching assignment
and owner return. This single transport applies to opening, delivery and launch as
well as to the assembled report family. -/
theorem PreparationFrame.WriterProjection.observeReportReplay (picked : writerProjection)
    (checked : picked.CanonicalReportReplay fixed owners template eid count test) :
    F.ObservedReportReplay fixed owners template eid count test := by
  intro operands z H delivery tableAt rowAt writer returned substituted selected q endRows active seen
  obtain ⟨actual,tableEq,rowEq,writes,readEq,handoff,observed,_sameDelivery,pinned,symbols⟩ :=
    picked.owned_replay z.1 H delivery tableAt rowAt writer substituted active seen
  let matching : Matching ar owners decl (actual.receivedRows rows group) :=
    ⟨q.val,q.property.1,q.property.2.trans readEq.symm⟩
  exact checked operands H actual tableEq rowEq writes returned pinned (readEq.trans selected) matching
    endRows handoff observed symbols

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateIntervalRows
section
/-! # The physical interval pass of a returned signed candidate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP BurstRAM TeamContraction ProcessorSlots PackedHistoryCircuit Packing RoutingOutputs Crossing
open CellAddresses CellAddressCircuit CellAddressPhysical Packing.Directory BorderVNP.Cube
open Cube.Physical Cube.MeanChoice Cube.LabelIndex
open Cube.NativeIntervals Cube.HostScatter TeamContraction.JointHeader LocalRow CubeHeaderInstall
open scoped Classical

variable {D s n d k b w : ℕ} {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (a : CubeArena.Layout) (dir : Directory.Layout) (N : Network D P bits) (cell : N.Site → Fin a.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin a.cables) (portID : P ↪ Fin n)
    (F : Fields s a.cables n a.cells d k b σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (wordFit : b ≤ w) (positive : 0<a.cells)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ j,bits (live j)=dir.block) (bounds : dir.DestinationBounds)
    (pub : Arg → Word w) (base origin gap : ℕ)
    {pp lp : ℕ → ℕ × ℕ} {R X frame : ℕ} (word : Broadcast a.n a.header.d a.header.cap)
    {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration a.n a.header.d} {group : Fin a.header.d → Fin (R+1)}
    {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame} {guess : ℕ → Bool}
    {mac : TeamOpcode.Macros w 8} {reg : Bank w} {mem : Memory w} {I : Type} [Fintype I]
    {host : I → Fin a.cells} {key : I ↪ ℕ} {amount : I → ℕ} {A : Type} {dest : A → Fin a.cells} {size : A → ℕ}
    (site : SignedPrep.CandidateSite (X:=X) a dir pp lp word owner decl group frame base pins fields f guess pub mac reg mem
      host key amount N cell dest size)

local notation3 (prettyPrint := false) "before" => site.geometry
local notation3 (prettyPrint := false) "mid" => site.middle

local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "pr" => privateLayout head origin a.cables a.cells dir.entries dir.description gap
local notation3 (prettyPrint := false) "tables" => bases origin a.cables a.cells dir.entries
local notation3 (prettyPrint := false) "rawPlace" => ISA.placement (readings mid) (pr).raw
local notation3 (prettyPrint := false) "livePlace" => ISA.placement (readings mid) (tables).livePairs
local notation3 (prettyPrint := false) "rows" => dir.directory rawPlace livePlace
local notation3 (prettyPrint := false) "published" => readings (ISA.publish mid head base rows)
local notation3 (prettyPrint := false) "geometry" => LabelIndex.layout head published
local notation3 (prettyPrint := false) "list" => NativeDemands.rows N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "recv" => NativeDemands.receiver N cell edgeID portID dir original live gap bounds

local notation3 (prettyPrint := false) "il" => signedChooserLayout a head origin
local notation3 (prettyPrint := false) "sizes" => (fun i : Fin (list).length => list[i.val].width)

include net ids wireFit hk wordFit positive liveWidth in
/-- Read back the very interval pass in the selected header receipt. The
public reference rows and the native private-pair array may have different
unused entries, so only their populated directory lists are transported. -/
theorem candidate_interval_rows
    (common : dir.directory pp lp=NativeDemands.rows N cell edgeID portID dir original live gap)
    {J : Type} [Fintype J] {owner' : J → Fin a.cells} {key' : J ↪ ℕ} {width' : J → ℕ}
    (writer : SlottedWriter a dir rawPlace livePlace pins pub mid base owner' key' width')
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings before))
    (placed : (pr).Image (readings before) dir.entries (readings mid)) (fit : (pr).Fits w (readings before))
    (hdr : Header head origin a.cables a.cells dir.entries (readings before))
    (scratch : base+7*dir.candidates ≤ origin) (originFit : origin<2^w)
    (teams : dir.teams≤2^w) (procs : dir.processors≤2^w) (fieldsFit : dir.fields≤2^w) (lit : dir.literal<2^w)
    (cells : a.cells≤2^w) (stride : a.cellStride≤2^w) (below : origin+3*a.cables≤a.header.header) :
    let lab := meanPackedLabel N cell recv sizes (List.finRange a.cells) a.n a.header.d (Nat.zero_lt_of_lt site.input.alphabet)
    ∃ m : Memory w, (il).Image (readings m) (il).count (readings site.receipt.labeling.val.2.2) ∧
      (il).Fits w (readings m) ∧ (il).Fields (readings m) ∧ CableColumns a head il (readings m) ∧
      (∀ z<a.publicBase, readings site.receipt.labeling.val.2.2 z=readings site.published.val.2.2 z) ∧
      ∃ ord : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin a.cables,
        (∀ e, ord (NativeDemands.cableOrder N cell edgeID e)=edgeID e.val) ∧
        PhysicalRows N cell il (readings m) (NativeDemands.cableOrder N cell edgeID) ord Fin.valEmbedding lab
          (productCode a.n a.header.d a.alphabet rfl) := by
  intro lab
  have eqn := common.trans (NativeDemands.rows_eq_native N cell edgeID portID dir original live gap aux siteID F x
    head origin (readings before) (readings mid) net ids wireFit bounds liveWidth img placed fit)
  have pubEq := site.actual.trans (congrArg (ISA.publish mid head base) eqn)
  have room := site.input.commonPlacement eqn
  have scan := Eq.mp (congrArg (fun m : Memory w => Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare)
    site.published.val.2.1 m site.receipt.labeling.val.1 site.receipt.labeling.val.2.1 site.receipt.labeling.val.2.2)
    pubEq) site.receipt.labeling.property
  obtain ⟨m,im,fits,fields₀,space,lower,order,aligned,physical⟩ := signed_published_interval_rows a dir N cell aux siteID
    edgeID portID F x net ids wireFit hk wordFit positive original live liveWidth bounds pub base origin gap before mid
    writer img placed fit hdr scratch originFit teams procs fieldsFit lit cells stride room below scan
  exact ⟨m,im,fits,fields₀,space,fun z hz => (lower z hz).trans (congrArg (fun m => readings m z) pubEq).symm,
    order,aligned,physical⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRestoredPublicationFields
section
/-! # The published packet on its registered processor fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta PackedHistoryCircuit RoutingISA.Evaluator.SignedPrep

universe u

private theorem onEqualFields {α : Sort u} (published : α → Prop) {source target : α}
    (same : HEq source target) (receipt : published source) : published target :=
  eq_of_heq same ▸ receipt

private def fieldsIndex (application : Expr) : MetaM Nat := do
  let mut signature := (← getConstInfo application.getAppFn.constName!).type
  for i in [:application.getAppNumArgs] do
    let .forallE key _ body _ := signature | throwError "the native return has too few arguments"
    if key == `fields then return i
    signature := body
  throwError "expected the processor fields of the native return"

private def chosenSpecification (proof : Expr) : MetaM Expr := do
  let some ex ← whnfUntil (← inferType proof) ``Exists | throwError "expected a witnessed native return"
  let args := ex.getAppArgs
  return mkApp3 (mkConst ``Exists.choose_spec ex.getAppFn.constLevels!) args[0]! args[1]! proof

/-- Transport the actual publication to the fields of the site chosen for it.
The physical `PublishedSiteAt` witness first chooses the processor fields and
then the return. The return records their equality with the fields of the
wiring. Every other argument, including the RAM and the clock, comes from the
original publication. -/
def restorePublicationFields (receipt site : Expr) : MetaM Expr := do
  let some pin ← whnfUntil (← inferType receipt) ``PublishedPin
    | throwError "expected a published pin"
  let some registered ← whnfUntil (← inferType site) ``CandidateSite
    | throwError "expected the site of the original return"
  let index ← fieldsIndex pin
  let source := pin.getAppArgs[index]!
  let target := registered.getAppArgs[← fieldsIndex registered]!
  let some chosen ← whnfUntil source ``Exists.choose
    | throwError "expected the processor fields chosen by the physical publication"
  let publication := mkAppN (mkConst ``Exists.choose_spec chosen.getAppFn.constLevels!) chosen.getAppArgs
  let measured ← chosenSpecification publication
  let same := mkProj ``And 0 measured
  let some equality ← whnfUntil (← inferType same) ``HEq
    | throwError "expected the field equality recorded on the physical return"
  let ends := equality.getAppArgs
  let domain ← inferType source
  unless ← isDefEq domain (← inferType target) do
    throwError "the registered and allocated pin layouts have different field types"
  unless (← isDefEq ends[1]! source) && (← isDefEq ends[3]! target) do
    throwError "the field equality is for a different registered site"
  let predicate ← withLocalDeclD `fields domain fun replacement =>
    mkLambdaFVars #[replacement] (mkAppN pin.getAppFn (pin.getAppArgs.set! index replacement))
  return mkAppN (mkConst ``onEqualFields [← getLevel domain])
    #[domain,predicate,source,target,same,receipt]

/-- The native publication, indexed by the processor fields carried by its
actual registered site. -/
elab (name := restoredPublicationAtSite) "restoredPublicationFields%" receipt:term:max site:term:max : term => do
  restorePublicationFields (← Elab.Term.elabTerm receipt none) (← Elab.Term.elabTerm site none)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSignedBundleGateCost
section
/-! # Total gate charge when the two resident bundle banks follow the signed packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open Crossing Packing Packing.BottomReports RoutingISA VPVNP.VerifierNetwork CellAddressCircuit

variable {Γ σ : Type} [Fintype Γ] [Fintype σ] {s m n d k w J o H E A ctl R : ℕ}
    (Fst : Frame Γ (Fin o × Fin w)) (src : Frame Γ σ)
    (banks : CellBanks.Layout) (F : Fields s m n banks.cells d k w σ)
    (old : Fin J → Fin s) (desc gap : ℕ) (shapes : Fin J → BundleSort.Shape)
    (ready : σ)

local notation "b" => BundleSort.markedDepth banks.cells J
local notation3 (prettyPrint := false) "head₀" => BundleSort.headerBanks banks F b old desc gap shapes (Frame.initial (fun _ : Unit => ready))

/-- Joint emitted gates and bits, including the second physical evaluation
of the staged field bus used by the header banks. No previous-output lookup
is charged to the clock a second time. -/
theorem appendBundle_charge (hpos : 1 ≤ H) (sizeW : w = H^(E+2))
    (rows : 1+count s m n banks.cells+J+n ≤ R)
    (widths : d ≤ w ∧ k ≤ w ∧ Nat.clog 2 R ≤ w)
    (prefixCost : Fst.size+o*w ≤ (8*(11920000+16008100*A+ctl))*R*H^(4*(E+2)))
    (sourceCost : src.size ≤ 433004*R*(w+1)^3) :
    (appendWords Fst ((head₀).subst src)).size+(o+(2^b+2^b))*w ≤
      (8*(11920000+1500000+16008100*A+ctl))*R*H^(4*(E+2)) := by
  let u := E+2
  have bank := BundleSort.headerBanks_bits banks F old desc gap shapes (Frame.initial (fun _ : Unit => ready)) rows
    ⟨widths.1,widths.2.1,le_rfl,widths.2.2⟩
  simp only [Frame.initial_size,Nat.zero_add] at bank
  change (head₀).size+(2^b+2^b)*w ≤ 1000032*R*(w+1)^3 at bank
  have wcub : (w+1)^3 ≤ 8*H^(4*u) := by
    have room : w+1 ≤ 2*H^u := by
      change w+1 ≤ 2*H^(E+2)
      rw [sizeW]
      have positive : 1 ≤ H^(E+2) := Nat.pow_pos hpos
      omega
    apply (Nat.pow_le_pow_left room 3).trans
    rw [mul_pow,←pow_mul]
    exact Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right hpos (by omega))
  have tail : src.size+(head₀).size+(2^b+2^b)*w ≤ 1500000*R*(w+1)^3 := by
    have slack : 433004*R*(w+1)^3+1000032*R*(w+1)^3 ≤ 1500000*R*(w+1)^3 := by
      rw [←Nat.add_mul,←Nat.add_mul]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    omega
  have tailCost := tail.trans (Nat.mul_le_mul_left (1500000*R) wcub)
  have sum := Nat.add_le_add prefixCost tailCost
  rw [appendWords_size,Frame.subst_size,Nat.add_mul]
  calc
    _ = (Fst.size+o*w)+(src.size+(head₀).size+(2^b+2^b)*w) := by omega
    _ ≤ _ := sum.trans_eq (by dsimp only [u]; ring)

end PackedHistoryCircuit.Retained

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorProducedCellMemory
section
/-! # The finite task's descriptor marker span and private prepass memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open Packing.Inherited FrozenTape CellSparse Packet CellPacketGeometry.LiveWords

/-- The fixed chunk-label count is exactly the live physical reference count
after the row anchors regroup the site words. -/
theorem directory_chunk_count {R B U V O E Q : Type} {a C cap d t : ℕ}
    (S : FrozenTape.Schema R B) (L : FrozenTape.Schema U V) (boxes : Fin a → List (Source.Box O))
    (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
    (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
    (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
    (pointer : O → Q) :
    (template S L boxes sh lh priv rep).chunkLabels.length=
      ((directory S L boxes sh lh priv rep args x y cells off box).referenceRows pointer).length := by
  let T := template S L boxes sh lh priv rep
  let owner := cellOf S L x y cells
  let fields := fun i => scalarArgs (cap:=cap) S L x y off box ((roster a S L).get i)
  let D := T.directory owner args fields
  simpa only [directory,T,owner,fields,D,List.length_map] using congrArg List.length
    ((T.chunkLabels_eval owner args fields pointer).trans (D.regroup_owners (anchor S L x y) pointer).symm)

end CellPacketGeometry.History

namespace CellPacketGeometry.History.Native

open CellSparse CellSparse.Packet CellSparse.Packet.Source SiteWords
open RoutingISA RoutingISA.CellPacket RoutingISA.CellPacket.Supplement RoutingISA.TypedTaskBuilder

variable {O : Type}

/-- The immutable prefix and its last four reserved triples have the full actual
descriptor span, even for the spare cell or an original site with an empty body. -/
theorem CellMemory.descriptor_span {p : Placed O} {geom exclusive : ℕ} {mem : ℕ → ℕ}
    (h : CellMemory p geom exclusive mem) : exclusive=p.descriptorBase+3*(p.parts.length+3) := by
  rw [h.endAddress,CellPacket.descriptors_length,Supplement.prefixChunks,Source.chunks_length]
  simp only [Supplement.prefixParts,Placed.parts,Source.plan,List.length_cons,List.length_append,List.length_map,
    List.length_nil]
  omega

/-- Changing the receiving, scratch, and burst pointers of the typed native row
preserves its entire immutable prepass image at the actual start descriptor. -/
theorem CellMemory.atTask {c geom exclusive : ℕ} {mem : ℕ → ℕ} (l : CellControlRows.Layout)
    (src : ℕ → ℕ) (p : ℕ → Placed O) (h : CellMemory (p c) geom exclusive mem)
    (base : l.sorted+src (l.sorted+l.padded+c)+1=(p c).descriptorBase) :
    CellMemory (l.atCell src p c) geom exclusive mem := by
  refine ⟨?_,h.prefixWords,h.geometry,h.count,?_,?_⟩
  · change WordsAt mem (l.sorted+src (l.sorted+l.padded+c)+1) _
    rw [base]
    exact h.prefixDescriptors
  · change WordsAt mem ((l.sorted+src (l.sorted+l.padded+c)+1)+_) _
    rw [base]
    exact h.tail
  · change exclusive=(l.sorted+src (l.sorted+l.padded+c)+1)+_+12
    rw [base]
    exact h.endAddress

variable {a C pb db dest hdr : ℕ} {E : Type}
    (G : SiteWords.Directory (Fin a) O (C+1)) (ptr : O → E)
    (fit : C+1+G.words.length+(C+1) ≤ 2^pb)
    (space : C+1+(Schema.coords (G.referenceRows ptr).length).length+(C+1) ≤ 2^db)
    (mem : ℕ → ℕ) (slot : O → ℕ) (fs : O → List Factor)
    (ext scratch burst : Fin (C+1) → ℕ) (external : Fin (C+1) → List Bool)
local notation3 (prettyPrint := false) "places" => atRanges (dest:=dest) (H:=hdr) G ptr fit space mem slot fs
  ext scratch burst external
local notation3 (prettyPrint := false) "p" => Terminal.placeAt places
local notation3 (prettyPrint := false) "geometry" => fun c => (p c).publicBase+((Supplement.prefixParts (p c)).flatMap Part.publicBuffer).length
local notation "desc" => descriptorBank dest pb

/-- The public slice for every real or spare slot ends no later than its
descriptor bank. Its payload is a sublist of the first padded rectangle and
the inverse marker rank is a genuine index of that same rectangle. -/
theorem atRanges_public_end
    (rank : ∀ j : Fin (2^pb), mem (dest+(2^pb+j.val))<2^pb) (c : Fin (C+1)) :
    (places c).publicBase+((places c).parts.flatMap Part.publicBuffer).length≤descriptorBank dest pb := by
  have words := congrArg List.length (publicArray G fit c)
  simp only [List.length_map] at words
  have bound : ((places c).parts.flatMap Part.publicBuffer).length≤2^pb := by
    rw [←show ((CellSparse.Packet.Source.plan (G.privateWires c) (G.cellBoxes c) (G.cellRecords c)
      (G.reports c)).flatMap Part.publicBuffer).length=((places c).parts.flatMap Part.publicBuffer).length from rfl,
      ←words]
    exact (List.length_filter_le ..).trans_eq (List.length_finRange)
  have left := rank (Markers.start fit c)
  change dest+mem (dest+(2^pb+(Markers.start fit c).val))+1+_ ≤ dest+(2^pb+2^pb)
  omega

variable (l : CellControlRows.Layout) (src : ℕ → ℕ) (sorted : l.sorted = descriptorBank dest pb)
    (padded : l.padded=2^db) (stops : l.stops=C+1+(Schema.coords (G.referenceRows ptr).length).length)
    (markers : ∀ j : Fin (2^db),
      src (descriptorBank dest pb+(2^db+j.val))=mem (descriptorBank dest pb+(2^db+j.val)))

include sorted padded markers stops in
/-- The native task scans the same descriptor markers as the returned geometry,
including the spare marker. At each reached row it sees all prefix descriptors,
public words, record/report words and reserved triples at the producer's own
rebased addresses. Only the two marker banks need to survive the typed writes. -/
theorem atRanges_produced_memory
    (memory : ∀ c, CellMemory (places c) ((places c).publicBase+((Supplement.prefixParts (places c)).flatMap Part.publicBuffer).length)
      (desc+mem (desc+(2^db+(Markers.stop space c).val))) mem) :
    (∀ c : Fin (C+1), src (l.sorted+l.padded+(l.stops+c.val))-src (l.sorted+l.padded+c.val)-1 =
      3*((places c).parts.length+3)) ∧
    ∀ (i : ℕ) (c : Fin (C+1)), globalCell l.toLayout src i = c.val →
      let owned := Batch.produced l src p geometry (fun _ => []) i
      CellMemory owned.placed owned.geometry (l.sorted+src (l.sorted+l.padded+(l.stops+c.val))) mem := by
  have lo (c : Fin (C+1)) : src (l.sorted+l.padded+c.val)=mem (desc+(2^db+(Markers.start space c).val)) := by
    simpa only [sorted,padded,Nat.add_assoc,Markers.start] using markers (Markers.start space c)
  have hi (c : Fin (C+1)) : src (l.sorted+l.padded+(l.stops+c.val))=mem (desc+(2^db+(Markers.stop space c).val)) := by
    simpa only [sorted,padded,stops,Nat.add_assoc,Markers.stop] using markers (Markers.stop space c)
  have base (c : Fin (C+1)) : l.sorted+src (l.sorted+l.padded+c.val)+1=(places c).descriptorBase := by
    rw [lo,sorted]
    rfl
  constructor
  · intro c
    have h := (memory c).descriptor_span
    rw [←base,←hi,←sorted] at h
    omega
  · intro i c heq owned
    have cast : p c.val=places c := congrArg places (Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ c.isLt)))
    change CellMemory (l.atCell src p (globalCell l.toLayout src i)) (geometry (globalCell l.toLayout src i)) _ _
    rw [heq]
    apply CellMemory.atTask
    · rw [hi,sorted]
      dsimp only
      rw [cast]
      exact memory c
    · rw [cast]
      exact base c

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedParticipantMerge
section
/-! # All native supplemental parser fields at a compact signed cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM FragmentRows SignedTaskArena CellPacket CellPacket.Supplement CellPacket.Supplement.Batch
open DiagonalTallyAllocation DiagonalTallyCellReports TypedTaskBuilder CellSparse CellSparse.Packet CellSparse.Packet.Source
open CellPacketGeometry.History.Native

variable {w description team frame offsets ctl live ports : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout}
    {banks : CellBanks.Layout} {rl : ReportLayout} {reports : List (ReportCell rl)} {q : ReportCursor}
    {pub : Arg → Word w} {m : Memory w} {s : Bank w} {mac : TeamOpcode.Macros w 8}
    {source : ℕ → ℕ}
local notation "R" => a.controlRows team frame offsets ctl live ports

/-- The public counter address vectors contribute exactly the word count installed
in the native supplemental task control row. -/
theorem count_packet_words (base gadgets digits : ℕ) :
    (fieldList vector (countFields base gadgets digits)).length=1+gadgets*(1+digits) := by
  simp [fieldList,vector,countFields,List.length_flatMap,List.map_ofFn,List.sum_ofFn,Nat.add_comm]

/-- Instantiate the complete private parser receipt on the physical source and
destination of the signed typed-task builder. All seven and four header words,
supplemental counters, emitted binding records and original body exposures
refer to the same compact ordinal of the actual report return. -/
theorem signed_participant_merge {Site : Type} (alloc : ReportAllocation a.before a.after banks rl reports q)
    (seed : PreparedReportInput pub m reports q description) (r : Returns prepareCellReports pub mac s m)
    {fit : f.Fits w (readings r.val.2.2)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f r.val.2.2 fit cells)
    (patch : SparsePatch (w:=w) Site (R) (readings e.output))
    (controls : (R).Room w) (image : readings m=(R).published source)
    (physical : banks.bankStart=a.cube.cellBank) (frameEq : rl.frame=frame)
    (place : a.SparsePlacement frame ctl) (gp : SparseGeometry a f offsets ctl)
    (fitBefore : a.before.limit<2^w)
    (j : Fin reports.length) (owned : j.val<(R).before (readings e.output) (R).cells) (last : ℕ) :
    let raw := readings e.output
    let c := globalCell (R).toLayout raw j.val
    let p := patch.placed c
    let o := produced (R) raw patch.placed patch.geometry patch.extra j.val
    reports[j].number=c →
    raw ((R).offsets+2*(R).cables+c)+raw ((R).tails+c)=p.external.length →
    (R).sorted+raw ((R).sorted+(R).padded+c)+1=p.descriptorBase →
    CellMemory p (patch.geometry c) last (readings r.val.2.2) →
    ctl+37≤p.descriptorBase ∧ last≤a.cube.header.header →
    ctl+37≤p.publicBase ∧ p.publicBase+((prefixParts p).flatMap Part.publicBuffer).length≤a.cube.header.header →
    ctl+37≤patch.geometry c ∧ patch.geometry c+(fieldList record p.rows++fieldList vector p.reports).length≤a.cube.header.header →
    (∀ u, Part.original u∈prefixParts p →
      Delivered (description:=description) (readings r.val.2.2) (p.slot u) p.headerWidth (p.factors u)) →
    (∀ u, Part.original u∈prefixParts p → a.cube.cellBank≤p.slot u ∧ p.slot u+description≤a.fragments.start) →
    (∀ u, p.headerWidth+(boxBody (p.factors u)).length≤description) →
    (∀ u, (boxBody (p.factors u)).length<2^p.headerWidth) →
    patch.extra c=bindingRows reports[j].bundles (reports[j].localStart ((reports.take j.val).foldl (fun z row => row.after z) q)) →
    (∃ base, p.reports=countFields base a.before.bound.gadgets a.before.bound.countWidth) →
    MergeFields o (R).tasks (R).four j.val patch.built := by
  intro raw c p o num extent marker packet desc words geometry delivery slots bodies widths bindings reportSize
  have member := (global_spec (R).toLayout raw owned).1
  have zlt : c < a.cube.cells := member
  have beforeCount : a.cube.cells≤a.before.bound.cells := place.cells
  obtain ⟨countBase,countSet⟩ := reportSize
  have order := a.sparse_order place.cells
  have placeFrame := place.beforeControl
  have placeHeader := gp.controller
  have placeBank := place.beforeBank
  have startBound : a.fragments.start≤a.fragments.limit := by rw [a.fragments.footprint]; omega
  have bankRoom := a.open_table_order.1
  have parts := signed_producer_merge_rows alloc seed r e patch controls image physical frameEq place gp owned extent
  have original : CellMemory o.placed o.geometry last (readings r.val.2.2) :=
    packet.atTask (R) raw patch.placed marker
  obtain ⟨s₁,s₂,s₃,s₄,s₅,s₆,s₇,s₈⟩ := a.before.ordered
  have step : a.before.start=a.fragments.limit := rfl
  have post : a.before.tailWidths=a.fragments.limit := rfl
  have promised : c+1≤a.before.bound.cells := by omega
  have byCell := Nat.mul_le_mul_right a.before.bound.supplementStride promised
  rw [Nat.succ_mul] at byCell
  have cap := alloc.supplements reports[j] (List.getElem_mem j.isLt)
  have count : ((patch.extra c).flatMap record).length≤a.before.bound.supplementStride := by
    rw [bindings,binding_words]
    exact cap
  apply signedBuilder_mergeFields (R).toLayout patch.built alloc seed r j e patch.image
    (by change frame+112≤a.fragments.limit; omega)
    (by rw [gp.control]; omega)
    (by exact ⟨le_rfl,Nat.le_add_right ..⟩) o original parts.1 parts.2.1 parts.2.2 (ctl+37) a.cube.header.header
  · change _ ∧ (frame+90<_ ∨ _) ∧ _
    rw [gp.control]
    exact ⟨by omega,Or.inl (by omega),Or.inl (by omega)⟩
  · change ctl+37≤(R).sorted+raw ((R).sorted+(R).padded+c)+1 ∧ _
    rw [marker]
    exact desc
  · exact words
  · exact geometry
  · exact delivery
  · intro u yes
    obtain ⟨lo,hi⟩ := slots u yes
    change p.slot u+description≤a.fragments.start ∧ (frame+90<p.slot u ∨ _) ∧ _
    rw [gp.control]
    refine ⟨hi,Or.inl (by omega),Or.inl ?_⟩
    change ctl+29<p.slot u
    omega
  · exact bodies
  · exact widths
  · exact bindings
  · change a.before.supplement+a.before.bound.supplementStride*c=rl.supplement+reports[j].number*rl.supplementStride
    rw [alloc.supplement,alloc.stride,num,Nat.mul_comm]
  · change a.before.counters+2*c=rl.counters+2*reports[j].number
    rw [alloc.counters,num]
  · change 1+a.before.bound.gadgets*(1+a.before.bound.countWidth)=(fieldList vector p.reports).length
    rw [countSet,count_packet_words]
  · change a.before.counters+2*c+1<2^w
    omega
  · change last≤a.before.merged+c
    omega
  · change a.cube.header.header≤a.before.supplement+a.before.bound.supplementStride*c
    omega
  · change a.before.supplement+a.before.bound.supplementStride*c+((patch.extra c).flatMap record).length<2^w
    rw [Nat.mul_comm a.before.bound.supplementStride c]
    omega

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedNativePacketSeeds
section
/-! # Initializing signed parser placements from actual report and sort memories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open DiagonalTallyAllocation RoutingISA CellSparse

/-- Bind the weighted supplemental records to the unique compact row carrying
this global cell number. A cell that the report program did not visit has no
such records. -/
noncomputable def seedExtras {l : ReportLayout} (rows : List (ReportCell l)) (q : ReportCursor) (c : ℕ) : List Record :=
  if h : ∃ i : Fin rows.length, rows[i].number=c then
    let j := Classical.choose h
    bindingRows rows[j].bundles (rows[j].localStart ((rows.take j.val).foldl (fun z row => row.after z) q))
  else []

/-- The same unique row used by the original native report gives its actual
supplemental section after arbitrary signed count and use guesses. -/
theorem ReportAllocation.seedExtras_owned {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {l : ReportLayout} {rows : List (ReportCell l)} {q : ReportCursor} (alloc : ReportAllocation pre post banks l rows q)
    (i : Fin rows.length) :
    seedExtras rows q rows[i].number =
      bindingRows rows[i].bundles (rows[i].localStart ((rows.take i.val).foldl (fun z row => row.after z) q)) := by
  classical
  have witness : ∃ j : Fin rows.length, rows[j].number=rows[i].number := ⟨i,rfl⟩
  rw [seedExtras,dite_eq_left witness]
  obtain ⟨embed,num⟩ := alloc.owned
  have pick : Classical.choose witness=i := by
    apply embed.injective
    apply Fin.ext
    rw [←num,←num]
    exact Classical.choose_spec witness
  exact congrArg (fun j : Fin rows.length => bindingRows rows[j].bundles
    (rows[j].localStart ((rows.take j.val).foldl (fun z row => row.after z) q))) pick

end DiagonalTallyCellReports

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM FragmentRows SignedTaskArena CellPacket CellPacket.Supplement
open CellSparse CellSparse.Packet CellSparse.Packet.Source CellPacketGeometry.History.Native
open DiagonalTallyAllocation DiagonalTallyCellReports TypedTaskBuilder

variable {w C desc team frame offsets ctl live ports : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout}
    {banks : CellBanks.Layout} {rl : ReportLayout} {reports : List (ReportCell rl)} {q : ReportCursor}
    {pub : Arg → Word w} {m : Memory w} {s : Bank w} {mac : TeamOpcode.Macros w 8}

/-- The original seven-word task declared the dense extent before its later
sparse patch. Its witness uses the actual fixed receiving-bank words, including
this execution's particular streamed report suffix. -/
def denseReportBits (l : TypedTaskBuilder.Layout) (src : ℕ → ℕ) (c : ℕ) : List Bool :=
  List.ofFn fun b : Fin (src (l.offsets+2*l.cables+c)+src (l.tails+c)) => src (src (l.banks+2*c+1)+b.val) == 1

@[simp] theorem denseReportBits_length (l : TypedTaskBuilder.Layout) (src : ℕ → ℕ) (c : ℕ) :
    (denseReportBits l src c).length=src (l.offsets+2*l.cables+c)+src (l.tails+c) := by simp [denseReportBits]

/-- Every scalar in the entire emitted public packet region, including both
inverse rank loads, remains at the same address after the report and the
actual two stable fragment passes. -/
theorem signed_geometry_on_fragment (alloc : ReportAllocation a.before a.after banks rl reports q)
    (seed : PreparedReportInput pub m reports q desc) (r : Returns prepareCellReports pub mac s m)
    {fit : f.Fits w (readings r.val.2.2)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f r.val.2.2 fit cells)
    (place : a.SparsePlacement frame ctl) (gp : SparseGeometry a f offsets ctl)
    (pre : ℕ → ℕ) (fromControls : ∀ z, ctl+37≤z → z<a.cube.header.header → readings m z=pre z)
    (physical : banks.bankStart=a.cube.cellBank) (frameEq : rl.frame=frame)
    (z : ℕ) (lo : ctl+37≤z) (hi : z<a.cube.header.header) :
    readings e.output z=pre z := by
  let equiv := reportReturnEquiv seed mac s
  let tape := equiv.symm r
  have returned := (reportReturnEquiv_spec seed mac s tape).2.2
  rw [show reportReturnEquiv seed mac s tape=r from equiv.apply_symm_apply r,prepareWrites_image] at returned
  have bank := a.open_table_order.1
  have top := a.sparse_order place.cells
  have base := place.beforeControl
  have safe := e.original z (by rw [gp.control]; omega) (.inl (by omega))
  rw [safe,returned]
  exact ((alloc.tape _ _).prepare_geometry_word _ _ (by rw [physical]; omega) (by rw [frameEq]; omega)).trans (fromControls z lo hi)

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalVisitedReportArguments
section
/-! # The emitted supplemental fields at an actual owned report visit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA TypedTaskBuilder CellSparse
open private bundleCursor_tape from OAI.Fused.W0055

variable {l : ReportLayout} (rows : CellControlRows.Layout) (raw : ℕ → ℕ) (atCell : ℕ → ReportCell l)
    (q : ReportCursor)

local notation3 (prettyPrint := false) "cs" => visitedReportRows rows raw atCell

/-- The local supplemental cursor reflects all preceding owned report writes. -/
noncomputable def visitedLocalCursor (c : ℕ) : LocalReportCursor :=
  (atCell c).localStart (previousReportCursor cs q (rows.before raw c))

/-- The actual original-bundle read follows the count writer at this local row. -/
noncomputable def visitedBundleMemory {w : ℕ} (buf : Memory w) (c : ℕ) : ℕ → ℕ :=
  let i := rows.before raw c
  ((atCell c).countFrame (previousReportCursor cs q i)).image .count (previousReportMemory cs q (readings buf) i)

/-- Genuine numbered rows of the owner scan cannot repeat, and the readback
of their global number recovers the exact prefix index. -/
theorem visitedReportRows_rank (numbers : ∀ c, (atCell c).number=c) (j : Fin (cs).length) :
    rows.before raw ((cs).get j).number=j.val := by
  have range : j.val<rows.before raw rows.cells := by
    simpa only [visitedReportRows,List.length_ofFn] using j.isLt
  let i : Fin (rows.before raw rows.cells) := ⟨j.val,range⟩
  have keep : (cs).get j=atCell (globalCell rows.toLayout raw i.val) := by
    change (List.ofFn _).get j=_
    exact List.get_ofFn _ j
  rw [keep,numbers]
  exact (global_spec rows.toLayout raw range).2.2

/-- The canonical supplemental array emitted by the signed task patch contains
the records of this same local selected report and its true preceding cursor. -/
theorem visited_seedExtras (numbers : ∀ c, (atCell c).number=c)
    (c : ℕ) (bound : c<rows.cells) (owned : rows.owner raw c=rows.team) :
    seedExtras cs q c = bindingRows (atCell c).bundles (visitedLocalCursor rows raw atCell q c) := by
  classical
  obtain ⟨i,rank,selected⟩ := visitedReportRows_owned rows raw atCell c bound owned
  have hit : ∃ j : Fin (cs).length, (cs)[j].number=c :=
    ⟨i, (congrArg ReportCell.number selected).trans (numbers c)⟩
  let j := Classical.choose hit
  have name : ((cs).get j).number=c := Classical.choose_spec hit
  have before := visitedReportRows_rank rows raw atCell numbers j
  rw [name] at before
  have same : j=i := Fin.ext (before.symm.trans rank.symm)
  rw [seedExtras,dite_eq_left hit]
  change bindingRows ((cs).get j).bundles (((cs).get j).localStart (previousReportCursor cs q j.val))=_
  rw [same,selected,rank]
  rfl

/-- Overwriting count and use bits keeps every preceding native cursor. The
offset of each row may be taken from the actual local chronological stream. -/
theorem previousReportCursor_sampled (tape : ℕ → Bool) (position : ℕ → ℕ) (i : ℕ) :
    previousReportCursor (visitedReportRows rows raw (fun c => (atCell c).withTape tape (position c))) q i =
      previousReportCursor cs q i := by
  have fold (ids : List ℕ) (initial : ReportCursor) :
      (ids.map (fun c => (atCell c).withTape tape (position c))).foldl (fun a r => r.after a) initial =
        (ids.map atCell).foldl (fun a r => r.after a) initial := by
    induction ids generalizing initial with
    | nil => rfl
    | cons c ids ih =>
      have after : ((atCell c).withTape tape (position c)).after initial=(atCell c).after initial := bundleCursor_tape ..
      simp only [List.map_cons,List.foldl_cons,after,ih]
  simp only [previousReportCursor,visitedReportRows_scan,←List.map_take]
  exact fold _ _

/-- The selected task patch can use the author's original unfilled report rows.
Each proposed native assignment gives the same exact typed record stream and
local supplemental addresses on its owned cells. -/
theorem visited_seedExtras_sampled (numbers : ∀ c, (atCell c).number=c)
    (tape : ℕ → Bool) (position : ℕ → ℕ) (c : ℕ) (bound : c<rows.cells) (owned : rows.owner raw c=rows.team) :
    let sampled := fun k => (atCell k).withTape tape (position k)
    seedExtras cs q c = bindingRows (sampled c).bundles (visitedLocalCursor rows raw sampled q c) := by
  intro sampled
  rw [visited_seedExtras rows raw atCell q numbers c bound owned]
  unfold visitedLocalCursor
  rw [previousReportCursor_sampled rows raw atCell q tape position]
  exact (bindingRows_tapeBundles ..).symm

/-- Replacing only the report digits transfers the real native scanner input to
the original ownership order of this compact call. -/
theorem PreparedReportInput.visitedSource {w description : ℕ} {pub : Arg → Word w} {buf : Memory w}
    (source : ℕ → ReportCell l)
    (seed : PreparedReportInput pub buf
      (((List.range rows.cells).filter (fun c => decide (rows.owner raw c=rows.team))).map source) q description)
    (tape : ℕ → Bool) (position : ℕ → ℕ) :
    PreparedReportInput pub buf
      (visitedReportRows rows raw (fun c => (source c).withTape tape (position c))) q description := by
  apply seed.of_same
  rw [visitedReportRows_scan]
  exact (eraseReportBits_localTapes _ source (fun _ => tape) position).symm

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end
