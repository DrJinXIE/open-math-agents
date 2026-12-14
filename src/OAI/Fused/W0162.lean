-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0106
import OAI.Fused.W0090
import OAI.Fused.W0147
import OAI.Fused.W0117
import OAI.Fused.W0137
import OAI.Fused.W0141
import OAI.Fused.W0142
import OAI.Fused.W0092
import OAI.Fused.B0382x1
import OAI.Fused.W0118
import OAI.Fused.B0309x1
import OAI.Fused.W0096
import OAI.Fused.W0016
import OAI.Fused.W0127b
import OAI.Fused.W0054
import OAI.Fused.W0138

-- SOURCE OAI.Computability.BorderVNP.DiagonalPinnedOwnerReceipt
section
/-! # Actual owned returns at the pinned original source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w reserve dim tally : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (live : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
    (hw : 0<w) (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (ar : CubeArena.Layout)
local notation "cap" => declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s
variable (width : L.header=PositiveFields.width reserve ar.n ar.header.d
      (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s) (R+1) dim tally)
    {gen : Fragment IO}
    (U : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w)
    (ib hb sb : Fin (R+1) → ℕ)
    (pinWidth : ∀ x u, (U x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (S : SourceReports ar owners) (rawPin : Fin d → Bool)
    (profile : Fin reserve → Bool) (claim : Fin ((R+1)*dim*tally) → Bool)

local notation "Fields" => PositiveFields reserve ar.n ar.header.d cap (R+1) dim tally
local notation3 (prettyPrint := false) "p(" c ")" => (⟨profile,c,claim⟩ : Fields)
local notation3 (prettyPrint := false) "head" => fun c : RawBroadcast ar => (p(c)).bits
local notation "headers" => positiveExteriorFieldsEquiv G args live L fixed hw size base fit width
variable (wire : RawBroadcast ar → WireLayout (R+1) r link) (extent : ∀ c, (wire c).header=L.header)
local notation3 (prettyPrint := false) "extentEquiv(" c ")" =>
  HeaderExterior.changeLayout L (wire c) (extent c) (p(c)).bits
local notation3 (prettyPrint := false) "team(" c "," ext "," u ")" => U ((headers).symm ⟨p(c),(extentEquiv(c)).symm ext⟩) u
local notation3 (prettyPrint := false) "afterPin(" c "," ext "," u ")" => (team(c,ext,u)).pins
  ((Equiv.arrowCongr (finCongr (pinWidth ((headers).symm ⟨p(c),(extentEquiv(c)).symm ext⟩) u).symm) (Equiv.refl Bool))
    ((G.jointGuess ib hb sb).symm rawPin u))
local notation3 (prettyPrint := false) "pubAt" => fun (c : RawBroadcast ar) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => (team(c,ext,u)).pub
local notation3 (prettyPrint := false) "macAt" => fun (c : RawBroadcast ar) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => CompactMachine.install gen n (team(c,ext,u)).routines
local notation3 (prettyPrint := false) "regAt" => fun (c : RawBroadcast ar) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => (afterPin(c,ext,u)).val.2.1
local notation3 (prettyPrint := false) "memAt" => fun (c : RawBroadcast ar) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => (afterPin(c,ext,u)).val.2.2
local notation3 (prettyPrint := false) "runs(" c ")" => ((ext : HeaderExterior L (p(c)).bits) ×
  pinnedPreps G args live U ib hb sb pinWidth id ((headers).symm ⟨p(c),ext⟩) rawPin)

/-- The complete prefix assembled from its actual exterior, restored raw pin, and native return. -/
noncomputable def pinnedOwnedHistory (full : Σ c : RawBroadcast ar,runs(c)) :=
  let ext := (headers).symm ⟨p(full.1),full.2.1⟩
  let starts := U ext
  let prefixes := fun u => (⟨(Equiv.arrowCongr (finCongr (pinWidth ext u).symm) (Equiv.refl Bool))
    ((G.jointGuess ib hb sb).symm rawPin u),full.2.2 u⟩ : (starts u).Prefix id)
  PinStart.ownedVisits (ar:=ar) starts prefixes

private theorem restoredAfterLayoutChange {teams rank legs : ℕ}
    (l m : WireLayout (teams+1) rank legs) (length : m.header=l.header) (h : List Bool)
    (F : HeaderExterior l h → Type) (y : HeaderExterior m h)
    (v : F ((HeaderExterior.changeLayout l m length h).symm y)) :
    let e := HeaderExterior.changeLayout l m length h
    (Equiv.sigmaCongr (β₁:=F) (β₂:=fun x => F (e.symm x)) e (fun x => Equiv.refl (F x))).symm ⟨y,v⟩ =
      ⟨e.symm y,v⟩ := by rfl

private theorem ownedAfterRetitle
    (full : Σ k : RawBroadcast ar,BroadcastPreparations ar id wire head pubAt macAt regAt memAt k) :
    let retitle (k : RawBroadcast ar) : runs(k) ≃ BroadcastPreparations ar id wire head pubAt macAt regAt memAt k :=
      Equiv.sigmaCongr (extentEquiv(k)) (fun _ => Equiv.refl _)
    pinnedOwnedHistory G args live L fixed hw size base fit ar width U ib hb sb pinWidth id rawPin profile claim
        ((Equiv.sigmaCongrRight retitle).symm full) =
      broadcastOwnedHistory ar id wire head pubAt macAt regAt memAt full := by
  intro retitle
  obtain ⟨k,ext,ret⟩ := full
  let steps := fun x : HeaderExterior L (p(k)).bits =>
    pinnedPreps G args live U ib hb sb pinWidth id ((headers).symm ⟨p(k),x⟩) rawPin
  have read := restoredAfterLayoutChange L (wire k) (extent k) (p(k)).bits steps ext ret
  change pinnedOwnedHistory G args live L fixed hw size base fit ar width U ib hb sb pinWidth id rawPin profile claim
    ⟨k,(retitle k).symm ⟨ext,ret⟩⟩ = _
  rw [show (retitle k).symm ⟨ext,ret⟩ = ⟨(extentEquiv(k)).symm ext,ret⟩ from read]
  rfl

set_option maxHeartbeats 1600000 in
/-- The same original native ownership history, with its real direction-specific
macro environment, is reached when the pinned prepared source is restored.
Its public registers, before/after state and all choices agree literally. -/
theorem routedPinnedPreparations_owned_history
    (allowed : RawBroadcast ar → Prop)
    (checked : ∀ c, runs(c) → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners,
      allowed (routeBroadcast ar owners q).val)
    (frames : ∀ c : CheckedBroadcast ar, allowed c.val → PreparationFrame G (wire c.val) ar (decodedBroadcast ar c.val)
      (p(c.val)).bits live (pubAt c.val) (macAt c.val) (regAt c.val) (memAt c.val))
    (builders : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).Builders fixed id owners)
    (source : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).SourceAgreement fixed S (builders c a))
    (q : {v : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners // S.pins v}) (reports : S.actual q.val) :
    let E := routedPinnedPreparations G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners
      S rawPin profile claim wire extent allowed checked honest frames builders source
    let c := routeBroadcast ar owners q.val
    let f := frames c (honest q.val)
    let raw := declaredWords ar owners (decodedBroadcast ar c.val) ⟨q.val,(decoded_routeBroadcast ar owners q.val).symm⟩
    let z := f.replay fixed raw
    let B := builders c (honest q.val) raw
    let owned := B.owned.symm ⟨q.val,(decoded_routeBroadcast ar owners q.val).symm,rfl⟩
    pinnedOwnedHistory G args live L fixed hw size base fit ar width U ib hb sb pinWidth id rawPin profile claim
        (E.symm ⟨q,reports⟩) =
      RoutingISA.Evaluator.SignedPrep.ownedHistory ar (pubAt c.val z.1) (macAt c.val z.1) (fun u => (B.constants u).val.2.1)
        (fun u => (B.constants u).val.2.2) owned := by
  intro E c f raw z B owned
  let retitle (k : RawBroadcast ar) : runs(k) ≃ BroadcastPreparations ar id wire head pubAt macAt regAt memAt k :=
    Equiv.sigmaCongr (extentEquiv(k)) (fun _ => Equiv.refl _)
  let accepted := fun k z => checked k ((retitle k).symm z)
  have seen := allBroadcastPreparedEquiv_ownedHistory G ar owners id S wire fixed head live pubAt macAt regAt memAt
    allowed accepted honest frames builders source q reports
  let route := allBroadcastPreparedEquiv G ar owners id S wire fixed head live pubAt macAt regAt memAt
    allowed accepted honest frames builders source
  have first := ownedAfterRetitle G args live L fixed hw size base fit ar width U ib hb sb pinWidth id rawPin
    profile claim wire extent (route.symm ⟨q,reports⟩)
  have composed : E = (Equiv.sigmaCongrRight retitle).trans route := by
    dsimp only [E, routedPinnedPreparations, retitle, route, accepted]
  have restored := congrArg (fun equiv : _ ≃ _ => equiv.symm ⟨q,reports⟩) composed
  have front := congrArg (pinnedOwnedHistory G args live L fixed hw size base fit ar width U ib hb sb pinWidth id
    rawPin profile claim) (restored.trans (Equiv.symm_trans_apply (Equiv.sigmaCongrRight retitle) route ⟨q,reports⟩))
  refine front.trans (first.trans ?_)
  with_reducible exact seen

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPinnedRouteObservation
section
/-! # A genuine physical selector and writer at each restored pinned prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment DiagonalTallyPacketEmit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    (F : PreparationFrame G L ar decl header pin pub mac reg mem)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (template : Frame) (count : ℕ)

/-- The delivery and observed owner held by one actual restored family of native scanner visits. -/
def PreparationFrame.OwnedRouteOn (raw : SharedWords ar decl) (q : Matching ar owners decl raw.val)
    (endRows : TeamRows.Returns (Fin (R+1)) ar w) : Prop :=
  let z := F.replay fixed raw
  ∃ (H : Fin (R+1) → TeamHistory w)
    (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner
      F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
    f.table=F.tab ∧ f.row=F.row ∧ SharedWriters f F.rows (F.source z.1) ∧
    (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) ∧
    (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
      (F.guess u) (H u).initial) ∧ f.receivedRows F.rows F.group=raw.val ∧
    OwnedHandoff f F.rows (F.source z.1) ar decl F.group template id count endRows ∧
      ObservedOwned ar decl F.group endRows owners (f.receivedRows F.rows F.group) q.val

theorem PreparationFrame.ObservedBuilders.onFamily {B : F.Builders fixed id owners}
    (data : F.ObservedBuilders fixed id owners template count B)
    (raw : SharedWords ar decl) (q : Matching ar owners decl raw.val)
    {family : TeamRows.Returns (Fin (R+1)) ar w} (same : family=(B raw).ownedAt q) :
    F.OwnedRouteOn fixed id owners template count raw q family := by
  subst family
  obtain ⟨H,f,table,row,writer,banks,pins,values,accepted⟩ := data raw
  obtain ⟨handoff,selected⟩ := accepted q
  refine ⟨H,f,table,row,writer,banks,pins,values,handoff,?_⟩
  rw [values]
  exact selected

end TeamContraction

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w reserve dim tally : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (live : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
    (hw : 0<w) (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (ar : CubeArena.Layout)
local notation "cap" => declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s
variable (width : L.header=PositiveFields.width reserve ar.n ar.header.d
      (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s) (R+1) dim tally)
    {gen : Fragment IO}
    (U : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w)
    (ib hb sb : Fin (R+1) → ℕ)
    (pinWidth : ∀ x u, (U x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (S : SourceReports ar owners) (rawPin : Fin d → Bool)
    (profile : Fin reserve → Bool) (claim : Fin ((R+1)*dim*tally) → Bool)

local notation "Fields" => PositiveFields reserve ar.n ar.header.d cap (R+1) dim tally
local notation3 (prettyPrint := false) "p(" c ")" => (⟨profile,c,claim⟩ : Fields)
local notation3 (prettyPrint := false) "head" => fun c : RawBroadcast ar => (p(c)).bits
local notation "headers" => positiveExteriorFieldsEquiv G args live L fixed hw size base fit width
variable (wire : RawBroadcast ar → WireLayout (R+1) r link) (extent : ∀ c, (wire c).header=L.header)
local notation3 (prettyPrint := false) "extentEquiv(" c ")" =>
  HeaderExterior.changeLayout L (wire c) (extent c) (p(c)).bits
local notation3 (prettyPrint := false) "team(" c "," ext "," u ")" => U ((headers).symm ⟨p(c),(extentEquiv(c)).symm ext⟩) u
local notation3 (prettyPrint := false) "afterPin(" c "," ext "," u ")" => (team(c,ext,u)).pins
  ((Equiv.arrowCongr (finCongr (pinWidth ((headers).symm ⟨p(c),(extentEquiv(c)).symm ext⟩) u).symm) (Equiv.refl Bool))
    ((G.jointGuess ib hb sb).symm rawPin u))
local notation3 (prettyPrint := false) "pubAt" => fun (c : RawBroadcast ar) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => (team(c,ext,u)).pub
local notation3 (prettyPrint := false) "macAt" => fun (c : RawBroadcast ar) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => CompactMachine.install gen n (team(c,ext,u)).routines
local notation3 (prettyPrint := false) "regAt" => fun (c : RawBroadcast ar) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => (afterPin(c,ext,u)).val.2.1
local notation3 (prettyPrint := false) "memAt" => fun (c : RawBroadcast ar) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => (afterPin(c,ext,u)).val.2.2
local notation3 (prettyPrint := false) "runs(" c ")" => ((ext : HeaderExterior L (p(c)).bits) ×
  pinnedPreps G args live U ib hb sb pinWidth id ((headers).symm ⟨p(c),ext⟩) rawPin)

/-- The actual restored pin tuple has its own received-writer handoff, owner selection, and the
entire physical input from which the emitted owner table is read. -/
theorem routedPinnedPreparations_observed
    (allowed : RawBroadcast ar → Prop)
    (checked : ∀ c, runs(c) → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners,
      allowed (routeBroadcast ar owners q).val)
    (frames : ∀ c : CheckedBroadcast ar, allowed c.val → PreparationFrame G (wire c.val) ar (decodedBroadcast ar c.val)
      (p(c.val)).bits live (pubAt c.val) (macAt c.val) (regAt c.val) (memAt c.val))
    (builders : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).Builders fixed id owners)
    (source : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).SourceAgreement fixed S (builders c a))
    (template : DiagonalTallyPacketEmit.Frame) (count : ℕ)
    (observed : ∀ (c : CheckedBroadcast ar) (a : allowed c.val),
      (frames c a).ObservedBuilders fixed id owners template count (builders c a))
    (q : {v : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners // S.pins v}) (reports : S.actual q.val) :
    let E := routedPinnedPreparations G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners
      S rawPin profile claim wire extent allowed checked honest frames builders source
    let c := routeBroadcast ar owners q.val
    let f := frames c (honest q.val)
    let raw := declaredWords ar owners (decodedBroadcast ar c.val) ⟨q.val,(decoded_routeBroadcast ar owners q.val).symm⟩
    let selected : Matching ar owners (decodedBroadcast ar c.val) raw.val :=
      ⟨q.val,(decoded_routeBroadcast ar owners q.val).symm,rfl⟩
    f.OwnedRouteOn fixed id owners template count raw selected
      (pinnedOwnedHistory G args live L fixed hw size base fit ar width U ib hb sb pinWidth id rawPin profile claim
        (E.symm ⟨q,reports⟩)) := by
  intro E c f raw selected
  apply PreparationFrame.ObservedBuilders.onFamily fixed f id owners template count (observed c (honest q.val))
  have read := routedPinnedPreparations_owned_history G args live L fixed hw size base fit ar width U ib hb sb pinWidth
    id owners S rawPin profile claim wire extent allowed checked honest frames builders source q reports
  unfold SignedPrep.DeliveredBuilder.ownedAt
  with_reducible exact read

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalWriterOwnerCast
section
/-! # The original writer's matching selector under equal team assignments -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment DiagonalTallyPacketEmit

variable {R r teams d link inner n w : ℕ} {Edge : Type} {G : Wiring R r teams d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {F : PreparationFrame G L ar decl header pin pub mac reg mem}
    {fixed : Block (R+1)} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {registered resident : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) →
      Fin ar.header.d → Fin (R+1)} {template : Frame} {count : ℕ}
    {raw : SharedWords ar decl} {scan after : TeamRows.Returns (Fin (R+1)) ar w}

/-- The same routed choice at the same shared row, typed using the equal native team assignment. -/
def originalMatchAtOwner (q : Matching ar registered decl raw.val) (same : registered=resident) :
    Matching ar resident decl raw.val := same ▸ q

/-- Carry the table, row map, complete writer history and original owner scan to
the resident assignment. The selector and the full dependent routed payload are preserved. -/
theorem PreparationFrame.originalWriterAtOwner {q : Matching ar registered decl raw.val}
    (physical : F.OwnedRouteOn fixed id registered template count raw q scan ∧ after=scan)
    (names : registered=resident) :
    (F.OwnedRouteOn fixed id resident template count raw (originalMatchAtOwner (raw:=raw) q names) scan ∧ after=scan) ∧
      (originalMatchAtOwner (raw:=raw) q names).val.1=q.val.1 ∧ HEq (originalMatchAtOwner (raw:=raw) q names).val q.val := by
  subst resident
  exact ⟨physical,rfl,HEq.rfl⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalHostSourceReplay
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Reuse a replay observation on the actual jointly issued owner traversal -/

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment DiagonalTallyPacketEmit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    (F : PreparationFrame G L ar decl header pin pub mac reg mem)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (template : Frame) (count : ℕ)

variable {F fixed id owners template count}

/-- Identify the full replay witness at the attained joint owner return. -/
theorem PreparationFrame.OwnedRouteOn.atVisitedRows
    {operands : SharedWords ar decl} {q : Matching ar owners decl operands.val}
    {scan actual : TeamRows.Returns (Fin (R+1)) ar w}
    (seen : F.OwnedRouteOn fixed id owners template count operands q scan) (same : actual=scan) :
    F.OwnedRouteOn fixed id owners template count operands q actual := same ▸ seen

/-- The original visit carries the same writer, substitutions, raw shared word and owner
handoff as the replay. A property established from these observations transfers to the attained table. -/
theorem PreparationFrame.OwnedRouteOn.applyAtVisit
    {operands : SharedWords ar decl} {q : Matching ar owners decl operands.val}
    {scan actual : TeamRows.Returns (Fin (R+1)) ar w}
    (seen : F.OwnedRouteOn fixed id owners template count operands q scan) (atVisit : actual=scan)
    {P : Routed (b:=ar.b) (s:=ar.s) owners → TeamRows.Returns (Fin (R+1)) ar w → Prop}
    (fromWriter :
      let z := F.replay fixed operands
      ∀ (H : Fin (R+1) → TeamHistory w)
        (delivery : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner
          F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
        delivery.table=F.tab → delivery.row=F.row → SharedWriters delivery F.rows (F.source z.1) →
        (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) →
        (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
          (F.guess u) (H u).initial) → delivery.receivedRows F.rows F.group=operands.val →
        ∀ (match' : Matching ar owners decl (delivery.receivedRows F.rows F.group))
          (returned : TeamRows.Returns (Fin (R+1)) ar w),
          OwnedHandoff delivery F.rows (F.source z.1) ar decl F.group template id count returned →
          ObservedOwned ar decl F.group returned owners (delivery.receivedRows F.rows F.group) match'.val →
          P match'.val returned) : P q.val actual := by
  subst actual
  obtain ⟨H,delivery,ht,hr,writer,history,pins,stored,handoff,observed⟩ := seen
  exact fromWriter H delivery ht hr writer history pins stored
    ⟨q.val,q.property.1,q.property.2.trans stored.symm⟩ scan handoff observed

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalWriterResidentWords
section
/-! # The original writer and its complete cell-owner array -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment DiagonalTallyPacketEmit

variable {R r teams d link inner n w : ℕ} {Edge : Type} {G : Wiring R r teams d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {F : PreparationFrame G L ar decl header pin pub mac reg mem}
    {fixed : Block (R+1)} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {registered resident : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) →
      Fin ar.header.d → Fin (R+1)} {template : Frame} {count : ℕ}
    {raw : SharedWords ar decl} {scan after : TeamRows.Returns (Fin (R+1)) ar w}


/-- Retain the observed original transmission at the resident owner and identify
all its owner words, for the same routed payload and physical scan. -/
theorem PreparationFrame.originalWriterAndWords {q : Matching ar registered decl raw.val}
    {packetLabel residentLabel : Fin ar.cells → Label (ar.n+1) ar.header.d}
    (physical : F.OwnedRouteOn fixed id registered template count raw q scan ∧ after=scan)
    (names : registered=resident) (labels : packetLabel=residentLabel) :
    let real := originalMatchAtOwner (raw:=raw) q names
    (F.OwnedRouteOn fixed id resident template count raw real scan ∧ after=scan) ∧
      (real.val.1=q.val.1 ∧ HEq real.val q.val) ∧
      routedOwnerWord ar registered packetLabel q.val=routedOwnerWord ar resident residentLabel real.val := by
  let data := PreparationFrame.originalWriterAtOwner physical names
  exact ⟨data.1, data.2, SignedPrep.routedOwnerWord_of_original (packet:=q.val)
    (resident:=(originalMatchAtOwner (raw:=raw) q names).val) names labels data.2.1.symm⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalDeployedOwnedBanks
section
/-! # The protected words at any reached owned scanner of the deployed site -/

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

open Physical Scatter Scatter.Assignment TeamRows Diagonal.Layout DiagonalTallyPacketEmit

set_option maxHeartbeats 3400000
set_option maxRecDepth 8500

/-- On the reached owned scanner of an arbitrary joint preparation, recover
the original deployed reader and subtotal from this team's actual routed
writer and boot. Neither the independent local reports nor the value of
the completed contraction enter the input. -/
theorem ChosenReader.deployed_banks_on_original_owned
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
    ∀ (pin : Fin indexWidth → Bool) (x : {z // PositiveExterior G args pin rw z})
      (B : (i : Fin (R+1)) → BootedPinStart SparseExterior.driver G T.publicWords T.registers args pin x.val i)
      (active : (i : Fin (R+1)) → (B i).start.Prefix task.id) (u : Fin (R+1))
      (p : PositiveFields task.cube.header.profile task.cube.n task.cube.header.d task.cube.header.cap
        task.cube.teams task.dim rw), p.bits=observed L x.val fixed →
      BootedPinStart.ReturnedWriterReadback task B active u A₀ p dir fresh origin task.cube.cables task.cube.cells o
        (6+3*reader.gates+query) indexWidth := by
  intro T G off args frame loc ready pin x B active u p header
  have start := reader.deployed_boot_reader physical P S fit W pos sites edges ports copies bundles headerFactor L t task
    exteriorBudget fixed regions copiesFit ceiling hw teams teamFit secondary endFits ready pin x u (B u)
  have seed := (start.2.2.2 p header).1
  have size : (A₀).header=PositiveFields.width task.cube.header.profile task.cube.n task.cube.header.d
      task.cube.header.cap task.cube.teams task.dim rw :=
    (observed_length L x.val fixed).symm.trans ((congrArg List.length header).symm.trans p.bits_length)
  have positive : 0<L.header := by rw [show L.header=(A₀).header from rfl,size]; unfold PositiveFields.width; omega
  have bounds := reader.chosen_packet_pin_bounds physical P T fit (fun i => (places i).valuation)
    (fun i => (places i).entry) (fun i => (places i).totals) (fun i => extra i) L u positive copiesFit ceiling
  let op := reader.siteOperandsWith physical P ordinary (fun i => ReaderPlacement.inArena A₀
    (places i).valuation (places i).entry (places i).totals (extra i)) fit L.header u
  have fitsAll := reader.arena_fitsWith physical P ordinary fit (fun i => (places i).valuation)
    (fun i => (places i).entry) (fun i => (places i).totals) (fun i => extra i) L u positive copiesFit ceiling
  have atFrame : (T.publicWords u 0).val=(A₀).frame := op.frameBase_word ((ordinary).publicWords u) fitsAll.1
  have ge : (A₀).next≤origin := by unfold Allocation.dest Allocation.temp; omega
  intro wire pp lp owner callBase stride history pins f g src anchor decl group owners template rows route
    histories symbols handoff receipt clock out trace endReg geo geometry slotGap placed allocated
    initialReg finalReg after es W₁ written source
  exact histories.banks_on_original_owned task B active u symbols handoff receipt A₀ p bounds.2.2.2.2.2.2
    bounds.2.2.2.2.2.1 rfl rfl atFrame size seed geometry (Nat.le_add_right ..) ge ((dir).directory pp lp)
    placed allocated W₁ written source secondary

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointWriterHost
section
/-! # Delivery and retained host words of the chosen writer on a joint prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open RoutingISA.CompactMachine ProcessorSlots BorderVNP.Cube Physical Tally Scatter Scatter.Assignment FiniteEvaluator

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {wire : WireLayout (R+1) r link} {header : List Bool} {ar : CubeArena.Layout}
    {decl : LengthDeclaration ar.n ar.header.d} {pin : Fin d → Bool}
    {pub : HeaderExterior wire header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior wire header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior wire header → Fin (R+1) → Bank w}
    {mem : HeaderExterior wire header → Fin (R+1) → Memory w}
    (F : PreparationFrame G wire ar decl header pin pub mac reg mem)
    (x : HeaderExterior wire header) {hardware : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    (B : ∀ u, BootedPinStart SparseExterior.driver G (pub x) hardware args pin x.val u)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (a : PinStart.JointPrefix id (fun u => (B u).start))

local notation3 (prettyPrint := false) "V(" u ")" => PinStart.visits id (fun i => (B i).start) (a u)
local notation3 (prettyPrint := false) "pins" => fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u)
local notation3 (prettyPrint := false) "lib" => fun u => install SparseExterior.driver n (B u).start.routines

set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

/-- The physical relay and shared writers of a joint return are recovered on its own
routed registers, memory, and shared word, for any of the later owned reports. -/
theorem PreparationFrame.jointDelivery
    (installed : ∀ u, mac x u=(lib) u)
    (start : ∀ u, (reg x u,mem x u)=((B u).pins (a u).1).val.2) :
    ∃ (H : Fin (R+1) → TeamHistory w)
      (f : ReturnedDelivery G pin x.val wire F.dataDir F.privatePlacement F.livePlacement F.cellOwner
        F.origin F.stride H pins),
      f.table=F.tab ∧ f.row=F.row ∧ f.before=(fun u => readings (V(u)).profile.val.2.2) ∧
      SharedWriters f F.rows (F.source x) ∧
      (∀ u, (H u).pub=pub x u ∧ (H u).macros=(lib) u ∧ (H u).history.val.2=(V(u)).routing.val.2) ∧
      (∀ u, Pins.SubstitutionAt ((pins) u) (F.guess u) (H u).initial) ∧
      f.receivedRows F.rows F.group =
        readRouteRows F.row F.rows F.group (fun u => (V(u)).routing.val.2.2) := by
  have profiles := F.jointProfile x B id a installed start
  have ram := funext fun u => congrArg (fun z => z.2.2) (profiles u)
  have ready := F.initialized x
  rw [ram] at ready
  have emitted (u : Fin (R+1)) := F.emitted x u
  simp only [profiles] at emitted
  obtain ⟨H,f,table,rows,before,writer,actual,subst,read⟩ := ready.ownedDelivery lib (fun u => (V(u)).profile.val.2.1)
    (fun u => (V(u)).routing) emitted (F.fitted x) F.records F.count F.room
  exact ⟨H,f,table,rows,before,writer,actual,subst,read F.group⟩

variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)}
    {group : Fin ar.header.d → Fin (R+1)} {frame : ℕ} {guess : Fin (R+1) → ℕ → Bool}
    {dst ib hb sb : Fin (R+1) → ℕ}
    {epoch : ∀ y u, Returns epochPlacement (pub y u) (mac y u) (reg y u) (mem y u)}
    {published : ∀ y u, Returns Packing.Directory.ISA.program (pub y u) (mac y u)
      (epoch y u).val.2.1 (epoch y u).val.2.2}
    {bootFrame : HeaderExterior wire header → Fin (R+1) → BroadcastFrame}
    (received : ∀ y u, SignedPrep.HeaderWriterReceipt ar D pp lp owner decl group (G.pinLayout u (ib u) (hb u) (sb u))
      (bootFrame y u) (pub y u) (mac y u) (published y u).val.2.1 (published y u).val.2.2)
    (chosen : PreparationFrame.WriterProjection G wire ar D pp lp owner decl group frame header pin guess dst ib hb sb
      pub mac reg mem epoch published (fun y u => (received y u).endReg) (fun y u => (received y u).out)
      (fun y u => (received y u).events) (fun y u => (received y u).history) F)

variable {H : Fin (R+1) → TeamHistory w}
    {f : ReturnedDelivery G pin x.val wire F.dataDir F.privatePlacement F.livePlacement F.cellOwner F.origin F.stride H
      (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))}
    (writer : SharedWriters f F.rows (F.source x))
    {template : DiagonalTallyPacketEmit.Frame} {count : ℕ}
    (handoff : OwnedHandoff f F.rows (F.source x) ar decl F.group template id count
      (PinStart.ownedVisits (ar:=ar) (fun i => (B i).start) a))
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners}
    (observed : ObservedOwned ar decl F.group (PinStart.ownedVisits (ar:=ar) (fun i => (B i).start) a) owners
      (f.receivedRows F.rows F.group) q) (u : Fin (R+1))

include chosen writer handoff observed in
/-- The actual owned return retains the original publication below the header and
the data writer's output tables up to the routing records. The signed writer receipt
and the selected frame identify both input memories. -/
theorem PreparationFrame.WriterProjection.jointHostRetention :
    CubeAllocation.HostRetention ar (readings (pub x u) 0) (readings (published x u).val.2.2)
      (readings (received x u).history.dataInput) (readings (V(u)).owned.val.2.2) := by
  let W := (received x u).history
  have done := (received x u).done
  have primary : readings (pub x u) 0+112 ≤ ar.header.header := by
    have pubEq : pub x u=(H u).pub := handoff.pub u
    rw [pubEq]
    exact (handoff.room u).primary
  have rowFrame : F.rows.frame=readings (pub x u) 0 :=
    (handoff.frame u).trans (congrFun (congrArg readings (handoff.pub u)) 0).symm
  have keep (j : ℕ) (hj : j<ar.records) (extent : j<ar.header.header+13 ∨ ar.publicBase≤j)
      (not13 : j≠readings (pub x u) 0+13) (not46 : j≠readings (pub x u) 0+46) :
      readings (V(u)).owned.val.2.2 j=readings W.dataInput j := by
    have kept := writer.owned_output_static (F.frame x) handoff observed u j hj extent (rowFrame ▸ not13) not46
    have same : W.sharedInput j=W.dataInput j := by
      rw [W.dataImage done.emission.demand.ready,DataWriter.publish,Function.update_of_ne (show j≠(pub x u 0).val+13 from not13),
        Packing.Directory.ISA.putWords_outside _ _ _ _ (.inl (done.emission.demand.records ▸ hj))]
    exact kept.trans ((congrFun (chosen.image x u) j).trans (congrArg Fin.val same))
  obtain ⟨_,_,_,_,_,_,_,_⟩ := ar.writer_order
  refine ⟨primary,fun j hj n₁₃ n₄₆ => (keep j (by omega) (.inl (by omega)) n₁₃ n₄₆).trans
    (congrArg Fin.val (done.low j hj)),?_⟩
  intro j lo hi
  exact keep j hi (.inr lo) (by omega) (by omega)

open SignedTaskArena DiagonalTallyAllocation DiagonalTallyCellReports

include chosen writer handoff observed in
/-- On this prefix's own report memory, the native publisher, selected writer,
and signed reporter preserve the host pointers and compacted demand count. -/
theorem PreparationFrame.WriterProjection.jointReportWords
    (task : SignedTaskArena.Layout) (cube : task.cube=ar)
    {placed : Memory w} {base offsets ctl live ports bundles bits description : ℕ}
    (publishedAt : (published x u).val.2.2=Packing.Directory.ISA.publish placed
      (pub x u 0).val base (D.directory pp lp))
    (fits : (D.directory pp lp).length < 2^w)
    (host : Fin bundles → Fin task.cube.cells) (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {l : ReportLayout} {cs : List (ReportCell l)} {cur : ReportCursor} {banks : CellBanks.Layout}
    (seed : PreparedReportInput (pub x u) (V(u)).controls.val.2.2 cs cur description)
    (ready : OpenSuffix.Ready (task.openInputs u.val (pub x u 0).val offsets ctl live ports bundles bits host header)
      (pub x u 0).val (readings (V(u)).owned.val.2.2) w)
    (position : OpenSuffix.Placement (task.openInputs u.val (pub x u 0).val offsets ctl live ports bundles bits host header)
      task.cube task.before (pub x u 0).val (readings (V(u)).owned.val.2.2))
    (alloc : ReportAllocation task.before task.after banks l cs cur) (start : banks.bankStart=task.cube.cellBank) :
    let ram := readings (V(u)).reports.val.2.2
    ReportWords task (pub x u 0).val
      (readings (Packing.Directory.ISA.publish placed (pub x u 0).val base (D.directory pp lp)))
      (readings (received x u).history.dataInput) ram true ∧
      (FragmentRows.Layout.fromFrame (pub x u 0).val ram).count=(D.directory pp lp).length := by
  intro ram
  have keep := PreparationFrame.WriterProjection.jointHostRetention F x B id a received chosen writer handoff observed u
  rw (occs := .pos [1]) [←cube] at keep
  rw (occs := .pos [1]) [publishedAt] at keep
  have words := task.signed_report_words host header (V(u)).controls (V(u)).reports seed keep ready position alloc start
  exact ⟨words,words.compacted_count fits⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointReceivedArguments
section
/-! # Reading the argument scanner directly from the returned joint route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock RoutingISA.Transmission
open RoutingISA.CompactMachine CellMacro.Generator BorderVNP.Cube BorderVNP.Cube.Physical Routing
open scoped Classical

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {receive : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext wire D pp lp receive origin stride H pins}
    {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    {group : Fin ar.header.d → Fin (R+1)} {template : DiagonalTallyPacketEmit.Frame} {count : ℕ}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    (U : Fin (R+1) → PinStart SparseExterior.driver n w) (a : PinStart.JointPrefix id U)
    (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count (PinStart.ownedVisits (ar:=ar) U a))

include writer symbols handoff

set_option maxHeartbeats 1200000 in
/-- The scanner's words and its complete pair payloads come from the real
common and local route rows, after the actual constant installation on this
tuple. The full bits of each received tape are available before the owned or
report scans impose further checks. -/
theorem SharedWriters.received_on_joint_prefix (u : Fin (R+1)) :
    let V := PinStart.visits id U (a u)
    let frame := readings (U u).pub 0
    let owner := fun x => (group x).val
    ar.ReplayRoom w frame ∧ ar.ScannerWords frame u.val decl.1.val owner
      (readings (U u).pub) (readings V.constants.val.2.2) decl.2 ∧
      LocalReceived ar frame u.val decl owner V.constants.val.2.2 := by
  intro V frame owner
  obtain ⟨_,run⟩ := handoff.install u
  obtain ⟨words,views⟩ := writer.replayInputs_after_install ar decl group symbols u template id count
    handoff.banks handoff.spacing (handoff.room u) (handoff.table u) (handoff.frame u) (handoff.source u)
    (handoff.fits u) (handoff.fields u) run
  have pub : (U u).pub=(H u).pub := handoff.pub u
  have room : ar.ReplayRoom w frame := by rw [show frame=readings (H u).pub 0 from congrFun (congrArg readings pub) 0]; exact handoff.room u
  rw [←pub] at words views
  refine ⟨room,words,?_⟩
  intro p high localOwner
  exact ⟨f.receivedRows g group p,(writer.declaredRows symbols p).2.2.1,views p high localOwner⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointOwnedCableClock
section
/-! # The occupied cable and padding rows on a jointly supported preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator Evaluator CellMacro.Generator Crossing NativeIntervals HostAddress

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {receive : ℕ → Fin (R+1)} {origin stride : ℕ}
    {hist : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext wire D pp lp receive origin stride hist pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    {a : SignedTaskArena.Layout} {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    (U : Fin (R+1) → PinStart SparseExterior.driver n w) (p : PinStart.JointPrefix id U)
    {decl : LengthDeclaration a.cube.n a.cube.header.d} {group : Fin a.cube.header.d → Fin (R+1)}
    {A : Type*} [Fintype A] (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d)
    (recv : A → Fin a.cube.cells) (width : A → ℕ)
    {template : DiagonalTallyPacketEmit.Frame} {count ctl : ℕ}

set_option quotPrecheck false
local notation "owners" => greedyOwner R a.cube.b a.cube.s label recv width
local notation "F" => PinStart.ownedVisits (ar:=a.cube) U p
local notation3 (prettyPrint := false) "V(" u ")" => PinStart.visits id U (p u)

set_option maxHeartbeats 1600000 in
/-- The occupied cable scans at the actual owned return see precisely the
owner chosen by the native assignment and the interval loads of the original
network. Team number, directory pointer and cable count come from the
protected primary header. -/
theorem SharedWriters.cables_on_joint_prefix (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) a.cube.header.blocks a.cube.K a.cube.h decl group)
    (handoff : OwnedHandoff f g src a.cube decl group template id count F)
    {q : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) owners}
    (receipt : ObservedOwned a.cube decl group F owners (f.receivedRows g group) q) (u : Fin (R+1))
    {bits : ℕ} {rr rt : Bank w} {initial last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory a.cube.n bits (hist u).pub (hist u).macros rr initial es rt last)
    (data : DataReady (hist u).pub W.dataInput)
    (records : (DataWriter.layout (readings (hist u).pub) (readings W.dataInput)).output=a.cube.records)
    (source : src u=readings W.sharedInput) (profile : ℕ → ℕ) :
    let head := readings (U u).pub 0
    let mem := readings (V(u)).owned.val.2.2
    let host := HostScatter.Layout.fromFrame head mem
    NativeEntry a.cube head ctl decl.1 R profile (readings initial) (readings W.dataInput) →
    GroupWeights.PhysicalImage (LocalRow.weightLayout a.cube head decl.1.val) profile
      a.cube.header.blocks a.cube.b a.cube.K a.cube.h decl label recv width →
    readings initial head=u.val → readings initial (head+7)=a.cube.cables → readings initial (head+72)=a.cube.hostDirectory →
    ∀ {dim m : ℕ} {P : Type} {bs : P → ℕ} (N : Network dim P bs) (cell : N.Site → Fin a.cube.cells)
        (il : NativeIntervals.Layout) (before interval : ℕ → ℕ) (ord : N.CrossingEdge cell ≃ Fin m)
        (row : Fin m ↪o Fin il.count) (code : Label (a.cube.n+1) a.cube.header.d ↪ Fin il.alphabet),
      PhysicalRows N cell il before ord row Fin.valEmbedding label code →
      HostScatter.ResidentRows host il before interval mem a.cube.n a.cube.header.d a.cube.header.blocks a.cube.b a.cube.h a.cube.K a.cube.s →
      (∀ pair, load (cablePair ord (crossSrc N cell) (crossDst N cell) label) (crossWidth N cell ∘ ord.symm) pair ≤ a.cube.header.blocks*(a.cube.h*a.cube.b)) →
      ∃ _ : host.ScheduledCables mem (a.cube.header.blocks*(a.cube.h*a.cube.b)) decl.1 (fun z => (group z).val),
        host.team=u.val ∧ host.count=a.cube.cables := by
  intro head mem host entry image team countWord cellPointer dim m P bs N cell il before interval ord row code rows resident cap
  have pubEq : (U u).pub=(hist u).pub := handoff.pub u
  have frame : head=readings (hist u).pub 0 := congrFun (congrArg readings pubEq) 0
  have keep := writer.owned_host_retention symbols handoff receipt u W data records source profile (frame ▸ entry)
  have saved (i : ℕ) (hi : i ∈ ([0,1,7,15,65,66,67,72,87,92] : List ℕ)) :
      mem (head+i)=readings initial (head+i) := by
    exact keep.open_frame _ hi
  have hosted : host.cells=a.cube.hostDirectory := (saved 72 (by decide)).trans cellPointer
  have stored := writer.bare_received_owner U p label recv width symbols handoff receipt u W data records source profile entry image
  have axis : chosen a.cube.b a.cube.s q.1=decl.1 := congrArg Prod.fst receipt.observed.1
  have cellOwner (c : Fin a.cube.cells) : mem (host.cells+2*c.val)=(group (label c decl.1)).val := by
    rw [hosted]
    exact (stored c).trans (by rw [axis,receipt.allocation])
  exact ⟨resident.scheduledCables rows (handoff.room u).alphabet decl.1 (fun z => (group z).val) cellOwner cap,
    (saved 0 (by decide)).trans team,(saved 7 (by decide)).trans countWord⟩

/-- One interval publication supplies both padding and cable rows: the
occupied widths used by the guard and the receiving endpoint words used by
the argument loop come from the same real writer and owned return. -/
theorem SharedWriters.owned_argument_rows (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) a.cube.header.blocks a.cube.K a.cube.h decl group)
    (handoff : OwnedHandoff f g src a.cube decl group template id count F)
    {q : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) owners}
    (receipt : ObservedOwned a.cube decl group F owners (f.receivedRows g group) q) (u : Fin (R+1))
    {bits broadcast : ℕ} {rr rt : Bank w} {initial last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory a.cube.n bits (hist u).pub (hist u).macros rr initial es rt last)
    (ready : DataReady (hist u).pub W.dataInput)
    (records : (DataWriter.layout (readings (hist u).pub) (readings W.dataInput)).output=a.cube.records)
    (source : src u=readings W.sharedInput)
    {dim m : ℕ} {P : Type} {bs : P → ℕ} (N : Network dim P bs) (cell : N.Site → Fin a.cube.cells)
    (il : NativeIntervals.Layout) (previous dir : ℕ → ℕ) {ord : N.CrossingEdge cell ≃ Fin m}
    {row : Fin m ↪o Fin il.count} (hz : a.cube.header.d^(a.cube.n+1)=il.alphabet)
    (rows : PhysicalRows N cell il previous ord row Fin.valEmbedding label (productCode a.cube.n a.cube.header.d il.alphabet hz))
    (interval : il.Image previous il.count dir) (fit : il.Fits w previous) (fields : il.Fields previous)
    (atFrame : il.frame=readings (hist u).pub 0) (space : HostScatter.CableColumns a.cube il.frame il previous)
    (widths : il.widths=a.cube.widthBase) (low : ∀ z<a.cube.publicBase, dir z=readings initial z)
    (fixed : CubeAllocation.HostPointers a.cube il.frame (readings initial))
    (team : readings initial il.frame=u.val) (cells : readings initial (il.frame+7)=a.cube.cables)
    (cap : ∀ pair, load (cablePair ord (crossSrc N cell) (crossDst N cell) label) (crossWidth N cell ∘ ord.symm) pair ≤ a.cube.header.blocks*(a.cube.h*a.cube.b))
    (entry : NativeEntry a.cube il.frame ctl decl.1 R (LocalRow.powerHeaderImage a.cube broadcast dir) (readings initial) (readings W.dataInput))
    (image : GroupWeights.PhysicalImage (LocalRow.weightLayout a.cube il.frame decl.1.val) (LocalRow.powerHeaderImage a.cube broadcast dir)
      a.cube.header.blocks a.cube.b a.cube.K a.cube.h decl label recv width) :
    let head := readings (U u).pub 0
    let mem := readings (V(u)).owned.val.2.2
    let host := HostScatter.Layout.fromFrame head mem
    Padding.Returned a.cube decl.1 group u head w mem (fun k => dir (il.widths+k)) ∧
      ∃ _ : host.ScheduledCables mem (a.cube.header.blocks*(a.cube.h*a.cube.b)) decl.1 (fun z => (group z).val),
        host.team=u.val ∧ host.count=a.cube.cables := by
  intro head mem host
  have base : head=il.frame := (congrFun (congrArg readings (handoff.pub u)) 0).trans atFrame.symm
  have pad := writer.returned_padding N cell il previous dir rows interval cap symbols handoff receipt u W ready records
    source fit fields atFrame space widths low entry fixed
  have resident := writer.owned_host_columns symbols handoff receipt u W ready records source il previous dir interval
    fit fields atFrame space widths low entry (fixed 91 (by decide) _ rfl) (fixed 93 (by decide) _ rfl) (fixed 94 (by decide) _ rfl)
  have ptr := fixed 72 (by decide) a.cube.hostDirectory rfl
  rw [←base] at entry image team cells ptr
  refine ⟨pad,?_⟩
  exact writer.cables_on_joint_prefix U p label recv width symbols handoff receipt u W ready records source _
    entry image team cells ptr
    N cell il previous dir ord row _ rows resident cap

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointArgumentAssembly
section
/-! # The complete argument charge on one actual supported team and pin -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM RoutingISA RoutingISA.Transmission RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows BorderVNP.Cube.TeamRowSources
open Scatter.Assignment FiniteEvaluator FiniteEvaluator.OpenSuffix Evaluator CellMacro.Generator CellDispatch DiagonalTallyCellReports
open scoped Classical

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {receive : ℕ → Fin (R+1)} {origin stride : ℕ}
    {hist : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext wire D pp lp receive origin stride hist pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    {a : SignedTaskArena.Layout} {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    (U : Fin (R+1) → PinStart SparseExterior.driver n w) (p : PinStart.JointPrefix id U)
    {decl : LengthDeclaration a.cube.n a.cube.header.d} {group : Fin a.cube.header.d → Fin (R+1)}
    {Site E I A P : Type} [Fintype A] [Fintype P]
    {label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d} {recv : A → Fin a.cube.cells} {incoming : A → ℕ}
    {template : DiagonalTallyPacketEmit.Frame} {count : ℕ}
    {X width publicDepth chunkDepth originalTeams parameters exponent description fixedTicks : ℕ}
    {profile assigned : ℕ → ℕ}
    {offsets ctl live ports bundles b : ℕ} {bundleOwner : Fin bundles → Fin a.cube.cells}
    {bundleHeader : Fin bundles → Packing.BottomReports.BundleHeader}

set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
local notation3 (prettyPrint := false) "owners" => greedyOwner R a.cube.b a.cube.s label recv incoming
local notation3 (prettyPrint := false) "family" => PinStart.ownedVisits (ar:=a.cube) U p

variable (u : Fin (R+1))
local notation3 (prettyPrint := false) "pub" => (U u).pub
local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "V" => PinStart.visits id U (p u)
local notation3 (prettyPrint := false) "mac" => CompactMachine.install SparseExterior.driver n (U u).routines
local notation3 (prettyPrint := false) "ownedMem" => (V).owned.val.2.2
local notation3 (prettyPrint := false) "argMem" => (V).reports.val.2.2
local notation3 (prettyPrint := false) "parts" => (argumentVisitsEquiv pub mac (V).reports.val.2.1 argMem).symm (V).arguments
local notation3 (prettyPrint := false) "host" => HostScatter.Layout.fromFrame head (readings ownedMem)
local notation3 (prettyPrint := false) "ws" => LocalRow.weightLayout a.cube head decl.1.val
local notation3 (prettyPrint := false) "ts" => LocalRow.teamLayout a.cube R
local notation3 (prettyPrint := false) "H" => a.openInputs u.val head offsets ctl live ports bundles b bundleOwner bundleHeader

/-- A returning argument phase reads the original route's literal pair words,
the owned interval rows, and the same sparse tasks and report directory as
its local continuation. The cost uses the two true source packet depths and
the complete original-power rectangle. -/
theorem SharedWriters.arguments_on_joint_prefix (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) a.cube.header.blocks a.cube.K a.cube.h decl group)
    (handoff : OwnedHandoff f g src a.cube decl group template id count family)
    {q : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) owners}
    (observed : ObservedOwned a.cube decl group family owners (f.receivedRows g group) q)
    (schedule : GroupWeights.ScheduleResult ws ts profile assigned)
    (image : GroupWeights.PhysicalImage ws profile a.cube.header.blocks a.cube.b a.cube.K a.cube.h decl label recv incoming)
    (pass : (TeamBudget.Layout.mk (R+1) X a.cube.teamTotals).Passes assigned)
    (copies : 1≤a.cube.K) (hw : 0<w) (descPositive : 1≤description)
    (fixedCost : (CubeConstants.install id).slots ≤ fixedTicks)
    (used : ℕ → ℕ) (padding : Padding.Returned a.cube decl.1 group u head w (readings ownedMem) used)
    (occupied : ∃ _ : (host).ScheduledCables (readings ownedMem) (a.cube.header.blocks*(a.cube.h*a.cube.b))
        decl.1 (fun z => (group z).val), (host).team=u.val ∧ (host).count=a.cube.cables)
    (ready : Ready H head (readings ownedMem) w) (fr : FragmentDirectoryInput pub argMem)
    (desc : LabelIndex.Layout) (after : ℕ → ℕ) (z axes : ℕ)
    (cableCount : desc.cableCount=a.cube.cables) (frCables : fr.layout.host.count=a.cube.cables)
    (frRows : fr.layout.count≤desc.deliveryCount) (frCells : fr.layout.cells≤desc.cells)
    (native : PinStart.SparseSource id U (p u)) {places : ℕ → CellPacket.Placed Site} {geom : ℕ → ℕ} {extra : ℕ → List CellSparse.Record}
    (production : ProducedRoster a (H).control (readings (parts).1.val.2.2) places geom extra native.source)
    (S : SparseReportSources Site E I P a.cube decl label recv incoming assigned u.val description publicDepth chunkDepth
      originalTeams parameters exponent native.source fr.layout (readings argMem) (H).control (readings (parts).1.val.2.2))
    (cursor : ReportCursor) (seed : PreparedReportInput pub (V).controls.val.2.2 S.reportRows cursor description) :
    let input := PinStart.afterRoute id U (p u)
    traceCost input.val.1+privateDirectoryTicks pub input.val.2.2 ≤
      fixedTicks+
      argumentDirectory a.cube.cells bundles+32*descriptorTicks desc after z axes ws ts+
      (82*desc.cableCount+cubeCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s width*(a.cube.alphabet^2+X+1))+
      cellWork w (2^publicDepth+2^chunkDepth) (originalTeams*(parameters*exponent)) X := by
  intro input
  obtain ⟨room,words,received⟩ := writer.received_on_joint_prefix U p symbols handoff u
  have legal : passesLengths a.cube.b a.cube.s q.1 decl := (passesLengths_iff ..).mpr observed.observed.1.symm
  have numbering : (fun z : Fin a.cube.header.d => assigned (a.cube.ownerBase+z.val))=fun z => (group z).val := by
    funext z
    exact (greedyOwner_stored schedule q.1 legal label recv incoming image z).trans (congrArg (fun h => (h z).val) observed.allocation)
  have tail := padding.tail
  have numeric : Padding.TailHeader decl.1 (fun z => (group z).val) (Function.Embedding.refl ℕ) u.val
      (Padding.Layout.fromFrame head (readings ownedMem)) (readings ownedMem) used a.cube.header.blocks a.cube.b a.cube.h a.cube.K a.cube.s :=
    ⟨tail.alphabet,tail.banks,tail.site,tail.owners,tail.widths,tail.triples⟩
  obtain ⟨cables,team,physicalCount⟩ := occupied
  rw [←numbering] at words received numeric cables
  have positive : 0<a.cube.h*a.cube.b := Nat.pos_of_mul_pos_left room.payload
  have cost := PinStart.arguments_source_clock (width:=width) id U u (p u) native a copies room schedule image positive room.alphabet pass hw descPositive
    desc after z axes words received used numeric team cables (physicalCount.trans cableCount.symm).le H ready le_rfl
    fr (frCables.trans cableCount.symm).le frRows frCells production S cursor seed
  rw [show (H).bundles.bundles=bundles from rfl] at cost
  exact cost.trans (by gcongr)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateReturnedRouteOwner
section
/-! # The native owner read by one returning candidate on its matching route -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally TeamContraction JointHeader
open PackedHistoryCircuit Packing Packing.Directory LocalRow Transmission Crossing Scatter.Assignment

variable {w R budget : ℕ} (task : SignedTaskArena.Layout) {D : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    (raw : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
local notation3 (prettyPrint := false) "decl" => Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) raw.1))
  (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (raw.2 p j))
variable {frame receiving : ℕ} {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {mem : Memory w}
    {I : Type*} [Fintype I] {host : I → Fin task.cube.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {dim : ℕ} {P : Type*} {bits : P → ℕ} {N : Network dim P bits} {cell : N.Site → Fin task.cube.cells}
    {A : Type*} [Fintype A] (recv : A → Fin task.cube.cells) (amount : A → ℕ)
    (label : Fin task.cube.cells → Label (task.cube.n+1) task.cube.header.d)
local notation3 (prettyPrint := false) "group" => fun j : Fin task.cube.header.d =>
  TeamNative.owner R (declarationWeight task.cube.header.blocks task.cube.b task.cube.K task.cube.h decl label recv amount) j.val
local notation3 (prettyPrint := false) "representative" => fun c : ℕ =>
  if hc : c<task.cube.cells then group (label ⟨c,hc⟩ (decl).1) else 0
local notation3 (prettyPrint := false) "owners" =>
  greedyOwner (blocks:=task.cube.header.blocks) (K:=task.cube.K) (h:=task.cube.h) R task.cube.b task.cube.s label recv amount

local notation3 (prettyPrint := false) "siteType" => CandidateSite (R:=R) (X:=budget) task.cube D pp lp raw
  representative decl group frame receiving pins fields f guess pub mac reg mem host key sizes N cell recv amount
local notation3 (prettyPrint := false) "prior(" localSite ")" => readings (localSite).published.val.2.2
local notation3 (prettyPrint := false) "entry(" localSite ")" => readings (localSite).receipt.history.dataInput
local notation3 (prettyPrint := false) "input(" localSite ")" => powerHeaderImage task.cube f.dst (readings (localSite).receipt.labeling.val.2.2)

/-- The returned native schedule stores the receiver determined by the actual
advertised declaration. A matching route gives that same greedy receiver on
every original cell, including one with an empty local report bank. -/
theorem CandidateSite.returned_route_owners (site : siteType) (q : NativeAssignments.Routed (b:=task.cube.b) (s:=task.cube.s) owners)
    (matched : (Routed.encode owners q).declaration=decl) :
    ∀ c : Fin task.cube.cells, (task.cube.receivingOwner frame (decl).1 R input(site) c.val).val =
      routedOwnerWord task.cube owners label q c.val := by
  intro c
  have choice : Routed.trueDeclaration task.cube.b task.cube.s q.1=decl := matched
  have actual := congrArg Fin.val (site.receipt.owners c)
  change (task.cube.receivingOwner (pub 0).val (decl).1 R input(site) c.val).val =
    (if hc : c.val<task.cube.cells then group (label ⟨c.val,hc⟩ (decl).1) else 0).val at actual
  simp only [dite_eq_left c.isLt,Fin.eta] at actual
  have number := congrArg (fun d' : LengthDeclaration task.cube.n task.cube.header.d =>
    (TeamNative.owner R (declarationWeight task.cube.header.blocks task.cube.b task.cube.K task.cube.h
      d' label recv amount) (label c d'.1).val).val) choice
  change (owners q.1 (label c (chosen task.cube.b task.cube.s q.1))).val =
    (group (label c (decl).1)).val at number
  have atFrame := congrArg (fun j : ℕ => (task.cube.receivingOwner j (decl).1 R input(site) c.val).val) site.origin.symm
  exact atFrame.trans (actual.trans (number.symm.trans (routedOwnerWord_at task.cube owners label q c).symm))

/-- Both the chosen original-cell owners and the pre-writer geometry come
from the very same individual returned label run. Only the advertised
length declaration is compared with the recovered selector choices. -/
theorem CandidateSite.returned_route_entry (site : siteType) (q : NativeAssignments.Routed (b:=task.cube.b) (s:=task.cube.s) owners)
    (matched : (Routed.encode owners q).declaration=decl)
    (old : Fin 81 → Word w) (origin edges cells pinned subtotal : ℕ)
    (signed : site.old=routingExtension (task.extension pinned f.team subtotal old) D origin edges cells) :
    NativeEntry task.cube frame site.control (decl).1 R input(site) prior(site) entry(site) ∧
    ∀ c : Fin task.cube.cells, (task.cube.receivingOwner frame (decl).1 R input(site) c.val).val =
      routedOwnerWord task.cube owners label q c.val := by
  have boot := site.input
  rw [signed] at boot
  have native := site.receipt.native_entry task site.placement f old origin edges cells pinned subtotal site.fresh
    site.gates site.outputs site.width site.off site.ell site.control site.profile site.claims site.pad raw site.actual boot
  rw [site.origin] at native
  exact ⟨native,site.returned_route_owners task raw recv amount label q matched⟩

open FiniteEvaluator Packing.BottomReports Packing.RoutingOutputs DiagonalTallyCellReports

/-- Make the original team's single opened report on its own successful
owned return. Both publications and the chosen receiver refer to the
candidate obtained on this branch of the physical scheduler. -/
noncomputable def CandidateSite.openedReportOnRoute (site : siteType)
    (q : NativeAssignments.Routed (b:=task.cube.b) (s:=task.cube.s) owners)
    (matched : (Routed.encode owners q).declaration=decl)
    (old : Fin 81 → Word w) (origin ports pinned subtotal : ℕ)
    (signed : site.old=routingExtension (task.extension pinned f.team subtotal old) D origin task.cube.cables task.cube.cells)
    (u : Fin (R+1)) {J bitCount : ℕ} (home : Fin J → Fin task.cube.cells)
    (header : Fin J → BundleHeader) (body factors : Fin J → List CellSparse.Factor)
    (supply wire : ℕ → ℕ) (bank : Fin J → ℕ → Bool)
    (counts : ℕ → Fin task.p.report.gadgets → Fin task.p.report.countWidth → Bool)
    {regs : Bank w} {before : Memory w}
    (owned : Returns (TeamRows.ownedGroups task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s) pub mac regs before) :
    let table := bases origin task.cube.cables task.cube.cells J
    let ctl := controlsBase origin task.cube.cables task.cube.cells J ports
    let openInputs := task.openInputs u.val frame table.ends ctl table.livePairs ports J bitCount home header
    site.control=ctl →
    FrozenControlEntry task openInputs frame (pub 0).val ctl table.ends w (fun c => supply c.val)
      entry(site) (readings owned.val.2.2) →
    task.OpenRoom frame table.ends ctl table.livePairs ports J (2^bitCount) w →
    (∀ c : Fin task.cube.cells,
      prior(site) (table.ends+2*task.cube.cables+c.val)=supply c.val ∧
        prior(site) (table.livePairs+2*ports+c.val)=wire c.val) →
    SignedTaskArena.SingleOpenedReport task u frame origin ports home header body factors
      (routedOwnerWord task.cube owners label q) supply wire w := by
  intro table ctl openInputs controlBase control room widths
  have recovered := site.returned_route_entry task raw recv amount label q matched old origin
    task.cube.cables task.cube.cells pinned subtotal signed
  have native : NativeEntry task.cube frame ctl (decl).1 R input(site) prior(site) entry(site) :=
    controlBase ▸ recovered.1
  exact ⟨bitCount,input(site),prior(site),entry(site),readings owned.val.2.2,(decl).1,bank,counts,native,
    ⟨control.retained.primary,fun i hi s₁ s₂ => (control.retained.lower i hi s₁ s₂).trans (native.low i hi),
      control.retained.tables⟩,control.placement,room,recovered.2,widths⟩

end RoutingISA.Evaluator.SignedPrep

namespace RoutingISA.SignedTaskArena

open Packing Packing.BottomReports DiagonalTallyCellReports

variable {t : Layout} {R J frame origin ports w : ℕ} {u : Fin (R+1)}
    {home : Fin J → Fin t.cube.cells} {header : Fin J → BundleHeader}
    {body factors : Fin J → List CellSparse.Factor} {who supply wire : ℕ → ℕ}

/-- The native report reads only original finite cell numbers. It can be
stated with the selected source's owner function whenever those words
agree on that finite interval. -/
def SingleOpenedReport.reowner
    (o : SingleOpenedReport t u frame origin ports home header body factors who supply wire w) (next : ℕ → ℕ)
    (agree : ∀ c : Fin t.cube.cells, who c.val=next c.val) :
    SingleOpenedReport t u frame origin ports home header body factors next supply wire w :=
  { o with selected := fun c => (o.selected c).trans (agree c) }

/-- Reindexing the source owner preserves the visited rows, including
the sampled header counts and each bundle's original physical slots. -/
theorem SingleOpenedReport.reowner_cells
    (o : SingleOpenedReport t u frame origin ports home header body factors who supply wire w) (next : ℕ → ℕ)
    (agree : ∀ c : Fin t.cube.cells, who c.val=next c.val) : (o.reowner next agree).cells=o.cells := rfl

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end
