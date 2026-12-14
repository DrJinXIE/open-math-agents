-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0139
import OAI.Fused.W0094
import OAI.Fused.W0147
import OAI.Fused.W0148
import OAI.Fused.W0106
import OAI.Fused.W0062
import OAI.Fused.W0045
import OAI.Fused.W0146
import OAI.Fused.W0103
import OAI.Fused.W0149
import OAI.Fused.W0131
import OAI.Fused.W0093
import OAI.Fused.W0115

-- SOURCE OAI.Computability.BorderVNP.DiagonalBootLookupOwnership
section
/-! # The canonical delivery and ownership handoff at a replayed lookup -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace TeamContraction

open private runAt from OAI.Fused.W0147
open PackedHistoryCircuit
open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Scatter Scatter.Assignment SignedPrep TeamRows Tally
open DiagonalTallyPacketEmit CellMacro.Generator JointHeader ProcessorSlots SignedTaskArena FiniteEvaluator
set_option maxHeartbeats 1500000
set_option maxRecDepth 7500

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} (sa : SignedTaskArena.Layout) {decl : LengthDeclaration sa.cube.n sa.cube.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w}
    {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks →
      Selector sa.cube.n sa.cube.K sa.cube.h) → Fin sa.cube.header.d → Fin (R+1)}
    (S : SourceReports sa.cube owners) (F : PreparationFrame G L sa.cube decl header pin pub mac reg mem)
    (B : F.Builders fixed sa.id owners) (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared sa.cube owners decl // S.pins v.val}) (reports : S.actual q.val.val)

local notation3 (prettyPrint := false) "full" => (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩
local notation3 (prettyPrint := false) "raw" => declaredWords sa.cube owners decl q.val
local notation3 (prettyPrint := false) "z" => F.replay fixed raw
local notation3 (prettyPrint := false) "physical" => (B raw).owned.symm ⟨q.val.val,q.val.property,rfl⟩
local notation3 (prettyPrint := false) "family" => ownedHistory sa.cube (pub z.1) (mac z.1)
  (fun u => ((B raw).constants u).val.2.1) (fun u => ((B raw).constants u).val.2.2) physical
local notation3 (prettyPrint := false) "visited" => fun u =>
  (visitsEquiv sa.id (pub full.1 u) (mac full.1 u) (reg full.1 u) (mem full.1 u)).symm (full.2 u)

local notation3 (prettyPrint := false) "data" => bankData q.val.val.2 sa.cube.header.packetBase sa.cube.singleBank
local notation3 (prettyPrint := false) "numbering" => Fin.valEmbedding ∘ owners q.val.val.1

variable (publication : F.LookupPublication sa) (template : Frame)
local notation3 (prettyPrint := false) "entries" =>
  (publication.directory.directory publication.privatePlacement publication.livePlacement).length
local notation3 (prettyPrint := false) "slots" => entries+sa.cube.header.d.choose 2
local notation3 (prettyPrint := false) "pack" =>
  CubeConstants.inArena template sa.cube.stop sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s
local notation3 (prettyPrint := false) "ids" =>
  CubeConstants.idBase sa.cube.stop sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s

/-- The route inverse determines the actual transmitting array, its final
shared data and the installed dictionary at this owned scan. The native
installer in the returned builder proves the handoff on its exact register
and memory states. -/
theorem PreparationFrame.LookupPublication.replayedOwnershipFull
    (common : ∀ u, readings (pub z.1 u) 0=publication.frame)
    (space : sa.after.packed ≤ 2^w) (values : CubeConstants.valueBound sa.id<2^w)
    (room : sa.cube.ReplayRoom w publication.frame)
    (scanner : ∀ u : Fin (R+1), sa.cube.ScannerWords (readings (pub z.1 u) 0) u.val decl.1.val
      (fun j => (F.group j).val) (readings (pub z.1 u)) (F.source z.1 u) decl.2)
    (fields : ∀ u, CubeConstants.Fields pack (readings (pub z.1 u) 0) ids (F.source z.1 u)) :
    ∃ (H : Fin (R+1) → TeamHistory w)
      (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner F.origin F.stride
        H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
      f.table=F.tab ∧ f.row=F.row ∧ SharedWriters f F.rows (F.source z.1) ∧
      (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) ∧
      (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
        (F.guess u) (H u).initial) ∧ f.receivedRows F.rows F.group=(raw).val ∧
      OwnedHandoff f F.rows (F.source z.1) sa.cube decl F.group template sa.id slots family := by
  obtain ⟨H,f,tab,row,writer,actual,pins,rows⟩ := F.replayDelivery fixed raw
  refine ⟨H,f,tab,row,writer,actual,pins,rows,?_⟩
  have commonAt (u : Fin (R+1)) : readings (H u).pub 0=publication.frame := by
    rw [(actual u).1,common u]
  have tableAt (u : Fin (R+1)) : f.table=sa.cube.table (readings (H u).pub 0) slots := by
    rw [commonAt]
    exact tab.trans publication.projection.table
  have roomAt (u : Fin (R+1)) : sa.cube.ReplayRoom w (readings (H u).pub 0) := commonAt u ▸ room
  have fr (u : Fin (R+1)) : F.rows.frame=readings (H u).pub 0 := by
    rw [commonAt,publication.projection.shared]
    rfl
  have fieldsAt (u : Fin (R+1)) : CubeConstants.Fields pack (readings (H u).pub 0) ids (F.source z.1 u) :=
    (actual u).1 ▸ fields u
  have bounds (u : Fin (R+1)) := sa.signed_dictionary_addresses (roomAt u).primary space
  have loaded := writer.signedInstallOnRoute sa.cube template sa.id slots tableAt fieldsAt
    (fun u => (roomAt u).primary) (fun u => (bounds u).1) fr (bounds 0).2 values
  refine ⟨fun u => (actual u).1.symm,fun u => (actual u).2.1.symm,?_,?_,roomAt,tableAt,fr,?_,
    fun u => (loaded u).1,fun u => (loaded u).2.1,?_⟩
  · rw [publication.projection.shared]
    rfl
  · rw [publication.projection.shared]
    rfl
  · intro u
    rw [(actual u).1]
    exact scanner u
  · intro u
    refine ⟨((B raw).constants u).val.1,?_⟩
    exact runAt (actual u).1.symm (actual u).2.1.symm (actual u).2.2.symm ((B raw).constants u).property

/-- The returned writer and its installed constant deck on the recovered
ownership, with the same replayer and route. -/
theorem PreparationFrame.LookupPublication.replayedOwnership
    (common : ∀ u, readings (pub z.1 u) 0=publication.frame)
    (space : sa.after.packed ≤ 2^w) (values : CubeConstants.valueBound sa.id<2^w)
    (room : sa.cube.ReplayRoom w publication.frame)
    (scanner : ∀ u : Fin (R+1), sa.cube.ScannerWords (readings (pub z.1 u) 0) u.val decl.1.val
      (fun j => (F.group j).val) (readings (pub z.1 u)) (F.source z.1 u) decl.2)
    (fields : ∀ u, CubeConstants.Fields pack (readings (pub z.1 u) 0) ids (F.source z.1 u)) :
    ∃ (H : Fin (R+1) → TeamHistory w)
      (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner F.origin F.stride
        H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
      SharedWriters f F.rows (F.source z.1) ∧ f.receivedRows F.rows F.group=(raw).val ∧
      OwnedHandoff f F.rows (F.source z.1) sa.cube decl F.group template sa.id slots family := by
  obtain ⟨H,f,_,_,writer,_,_,rows,handoff⟩ :=
    publication.replayedOwnershipFull sa fixed S F B q template common space values room scanner fields
  exact ⟨H,f,writer,rows,handoff⟩

/-- A returned transmission carrying the proposed shared route and passing
its physically installed dictionary to the specified family of owned scans. -/
def PreparationFrame.ReturnedOwnershipAt (origin : HeaderExterior L header)
    (exterior : Exterior R r link → Bool) (template₀ : Frame) (count : ℕ)
    (v : NativeAssignments.Routed (b:=sa.cube.b) (s:=sa.cube.s) owners)
    (run : TeamRows.Returns (Fin (R+1)) sa.cube w) : Prop :=
  ∃ (H : Fin (R+1) → TeamHistory w)
    (f : ReturnedDelivery G pin exterior L F.dataDir F.privatePlacement F.livePlacement F.cellOwner F.origin F.stride
      H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
    SharedWriters f F.rows (F.source origin) ∧ f.receivedRows F.rows F.group=(Routed.encode owners v).shared ∧
    OwnedHandoff f F.rows (F.source origin) sa.cube decl F.group template₀ sa.id count run ∧
    ObservedOwned sa.cube decl F.group run owners (f.receivedRows F.rows F.group) v

/-- The delivery and the ownership readback arise on the same replay and
the same installer. Its full public rows and owned route are both retained. -/
theorem PreparationFrame.LookupPublication.replayedOwnershipAt
    (common : ∀ u, readings (pub z.1 u) 0=publication.frame)
    (space : sa.after.packed ≤ 2^w) (values : CubeConstants.valueBound sa.id<2^w)
    (room : sa.cube.ReplayRoom w publication.frame)
    (words : ∀ u : Fin (R+1), SharedCubeWords sa decl F.group u.val (readings (pub z.1 u)) (F.source z.1 u) entries)
    (groups : F.group=owners q.val.val.1) : F.ReturnedOwnershipAt sa z.1 z.1.val template slots q.val.val family := by
  obtain ⟨H,f,writes,rows,pass⟩ := publication.replayedOwnership sa fixed S F B q template
    common space values room (fun u => (words u).scanner) (fun u => (words u).fields template)
  exact ⟨H,f,writes,rows,pass,F.replay_observed_owned sa fixed S B q template slots f writes rows pass groups⟩

/-- Complete the frozen startup's lookup input using the decoded source
delivery and the table fields of its native schedule. The resulting lookup
reuses the given local boot and the installed arena. -/
noncomputable def PreparationFrame.LookupStartup.withOwnership {u : Fin (R+1)}
    (boot : F.LookupStartup sa fixed S q u)
    (common : ∀ v, readings (pub z.1 v) 0=boot.publication.frame)
    (values : CubeConstants.valueBound sa.id<2^w) (room : sa.cube.ReplayRoom w boot.publication.frame)
    (scanner : ∀ v : Fin (R+1), sa.cube.ScannerWords (readings (pub z.1 v) 0) v.val decl.1.val
      (fun j => (F.group j).val) (readings (pub z.1 v)) (F.source z.1 v) decl.2)
    (fields : ∀ v, CubeConstants.Fields pack (readings (pub z.1 v) 0) ids (F.source z.1 v))
    (groups : F.group=owners q.val.val.1) : F.BootLookupAt sa fixed S B q u := by
  let e := boot.publication.replayedOwnership sa fixed S F B q template common boot.room values room scanner fields
  exact ⟨boot,template,_,e.choose,e.choose_spec.choose,e.choose_spec.choose_spec.1,
    e.choose_spec.choose_spec.2.1,e.choose_spec.choose_spec.2.2,groups⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedSourceExterior
section
/-! # The exact exterior and publication frame indexed by a returned owner -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Scatter Scatter.Assignment SignedPrep TeamRows Tally
open DiagonalTallyPacketEmit CellMacro.Generator JointHeader ProcessorSlots SignedTaskArena FiniteEvaluator

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} (sa : SignedTaskArena.Layout) {decl : LengthDeclaration sa.cube.n sa.cube.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w}
    {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks →
      Selector sa.cube.n sa.cube.K sa.cube.h) → Fin sa.cube.header.d → Fin (R+1)}
    (F : PreparationFrame G L sa.cube decl header pin pub mac reg mem)

variable {sa F}
/-- The writer's source exterior is indexed by the returned ownership
itself, before any independent report or cube consistency test. -/
def PreparationFrame.ReturnedOwnershipAt.sourceExterior {origin : HeaderExterior L header}
    {x : Exterior R r link → Bool} {template : DiagonalTallyPacketEmit.Frame} {count : ℕ}
    {v : NativeAssignments.Routed (b:=sa.cube.b) (s:=sa.cube.s) owners}
    {before : TeamRows.Returns (Fin (R+1)) sa.cube w} (_receipt : F.ReturnedOwnershipAt sa origin x template count v before) :
    HeaderExterior L header := origin

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRecoveredFrameCandidate
section
/-! # Retrieving the same arrived candidate along a selected source inverse -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction
open Diagonal.ExternalSew.Fragments

open private runAt from OAI.Fused.W0147
open PackedHistoryCircuit
open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Scatter Scatter.Assignment SignedPrep TeamRows Tally
open DiagonalTallyPacketEmit CellMacro.Generator JointHeader ProcessorSlots SignedTaskArena FiniteEvaluator
set_option maxHeartbeats 1500000
set_option maxRecDepth 7500

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} (sa : SignedTaskArena.Layout) {decl : LengthDeclaration sa.cube.n sa.cube.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w}
    {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks →
      Selector sa.cube.n sa.cube.K sa.cube.h) → Fin sa.cube.header.d → Fin (R+1)}
    (S : SourceReports sa.cube owners) (F : PreparationFrame G L sa.cube decl header pin pub mac reg mem)
    (B : F.Builders fixed sa.id owners) (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared sa.cube owners decl // S.pins v.val}) (reports : S.actual q.val.val)

local notation3 (prettyPrint := false) "full" => (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩
local notation3 (prettyPrint := false) "raw" => declaredWords sa.cube owners decl q.val
local notation3 (prettyPrint := false) "z" => F.replay fixed raw
local notation3 (prettyPrint := false) "physical" => (B raw).owned.symm ⟨q.val.val,q.val.property,rfl⟩
local notation3 (prettyPrint := false) "family" => ownedHistory sa.cube (pub z.1) (mac z.1)
  (fun u => ((B raw).constants u).val.2.1) (fun u => ((B raw).constants u).val.2.2) physical
local notation3 (prettyPrint := false) "visited" => fun u =>
  (visitsEquiv sa.id (pub full.1 u) (mac full.1 u) (reg full.1 u) (mem full.1 u)).symm (full.2 u)

local notation3 (prettyPrint := false) "data" => bankData q.val.val.2 sa.cube.header.packetBase sa.cube.singleBank
local notation3 (prettyPrint := false) "numbering" => Fin.valEmbedding ∘ owners q.val.val.1

variable (publication : F.LookupPublication sa) (template : Frame)
local notation3 (prettyPrint := false) "entries" =>
  (publication.directory.directory publication.privatePlacement publication.livePlacement).length
local notation3 (prettyPrint := false) "slots" => entries+sa.cube.header.d.choose 2
local notation3 (prettyPrint := false) "pack" =>
  CubeConstants.inArena template sa.cube.stop sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s
local notation3 (prettyPrint := false) "ids" =>
  CubeConstants.idBase sa.cube.stop sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s

/-- Any physical candidate certificate built from the original returned
site, its true writer and its actual owned scanner can be read on the
selected source inverse. The replayed writer here carries all the label,
pin and end-state evidence required by the candidate builder. -/
theorem PreparationFrame.sourceEquiv_recovered_candidate
    (certificate : HeaderExterior L header → NativeAssignments.Routed (b:=sa.cube.b) (s:=sa.cube.s) owners →
      TeamRows.Returns (Fin (R+1)) sa.cube w → Prop)
    (reached : ∀ operands : SharedWords sa.cube decl, let source := F.replay fixed operands
      ∀ (H : Fin (R+1) → TeamHistory w)
        (f : ReturnedDelivery G pin source.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner
          F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
        f.table=F.tab → f.row=F.row → SharedWriters f F.rows (F.source source.1) →
        (∀ u, (H u).pub=pub source.1 u ∧ (H u).macros=mac source.1 u ∧ (H u).history.val.2=(source.2 u).val.2) →
        (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
          (F.guess u) (H u).initial) → f.receivedRows F.rows F.group=operands.val →
        ∀ (route : Matching sa.cube owners decl (f.receivedRows F.rows F.group))
          (endRows : TeamRows.Returns (Fin (R+1)) sa.cube w),
          OwnedHandoff f F.rows (F.source source.1) sa.cube decl F.group template sa.id slots endRows →
          ObservedOwned sa.cube decl F.group endRows owners (f.receivedRows F.rows F.group) route.val →
          certificate source.1 route.val endRows)
    (common : ∀ u, readings (pub z.1 u) 0=publication.frame)
    (space : sa.after.packed ≤ 2^w) (values : CubeConstants.valueBound sa.id<2^w)
    (room : sa.cube.ReplayRoom w publication.frame)
    (scanner : ∀ u : Fin (R+1), sa.cube.ScannerWords (readings (pub z.1 u) 0) u.val decl.1.val
      (fun j => (F.group j).val) (readings (pub z.1 u)) (F.source z.1 u) decl.2)
    (fields : ∀ u, CubeConstants.Fields pack (readings (pub z.1 u) 0) ids (F.source z.1 u))
    (scheduled : F.group=owners q.val.val.1) :
    certificate full.1 q.val.val (visitedOwnedScans (ar:=sa.cube) (visited)) := by
  obtain ⟨H,f,ft,fr,writer,actual,pins,rows,handoff⟩ :=
    publication.replayedOwnershipFull sa fixed S F B q template common space values room scanner fields
  have seen := F.replay_observed_owned sa fixed S B q template slots f writer rows handoff scheduled
  let matching : Matching sa.cube owners decl (f.receivedRows F.rows F.group) :=
    ⟨q.val.val,q.val.property,rows.symm⟩
  have result := reached raw H f ft fr writer actual pins rows matching family handoff seen
  have exterior : full.1=z.1 := Subtype.ext rfl
  have history := F.sourceEquiv_owned_history fixed S B agree q reports
  exact (congrArg₂ (fun site runs => certificate site q.val.val runs) exterior history).mpr result

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPinnedLookupMemory
section
/-! # The selected gadget lookup in the inverse of the pinned route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports
open FiniteEvaluator SignedTaskArena Scatter.Assignment

variable {R r t d link inner n w reserve dim tally : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (live : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
    (hw : 0<w) (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (sa : SignedTaskArena.Layout)
local notation "cap" => declarationCap sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.s
variable (width : L.header=PositiveFields.width reserve sa.cube.n sa.cube.header.d
      (declarationCap sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.s) (R+1) dim tally)
    {gen : Fragment IO}
    (U : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w)
    (ib hb sb : Fin (R+1) → ℕ)
    (pinWidth : ∀ x u, (U x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)
    (owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks → Selector sa.cube.n sa.cube.K sa.cube.h) → Fin sa.cube.header.d → Fin (R+1))
    (S : SourceReports sa.cube owners) (rawPin : Fin d → Bool)
    (profile : Fin reserve → Bool) (claim : Fin ((R+1)*dim*tally) → Bool)

local notation "Fields" => PositiveFields reserve sa.cube.n sa.cube.header.d cap (R+1) dim tally
local notation3 (prettyPrint := false) "p(" c ")" => (⟨profile,c,claim⟩ : Fields)
local notation3 (prettyPrint := false) "head" => fun c : RawBroadcast sa.cube => (p(c)).bits
local notation "headers" => positiveExteriorFieldsEquiv G args live L fixed hw size base fit width
variable (wire : RawBroadcast sa.cube → WireLayout (R+1) r link) (extent : ∀ c, (wire c).header=L.header)
local notation3 (prettyPrint := false) "extentEquiv(" c ")" =>
  HeaderExterior.changeLayout L (wire c) (extent c) (p(c)).bits
local notation3 (prettyPrint := false) "team(" c "," ext "," u ")" => U ((headers).symm ⟨p(c),(extentEquiv(c)).symm ext⟩) u
local notation3 (prettyPrint := false) "afterPin(" c "," ext "," u ")" => (team(c,ext,u)).pins
  ((Equiv.arrowCongr (finCongr (pinWidth ((headers).symm ⟨p(c),(extentEquiv(c)).symm ext⟩) u).symm) (Equiv.refl Bool))
    ((G.jointGuess ib hb sb).symm rawPin u))
local notation3 (prettyPrint := false) "pubAt" => fun (c : RawBroadcast sa.cube) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => (team(c,ext,u)).pub
local notation3 (prettyPrint := false) "macAt" => fun (c : RawBroadcast sa.cube) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => CompactMachine.install gen n (team(c,ext,u)).routines
local notation3 (prettyPrint := false) "regAt" => fun (c : RawBroadcast sa.cube) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => (afterPin(c,ext,u)).val.2.1
local notation3 (prettyPrint := false) "memAt" => fun (c : RawBroadcast sa.cube) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => (afterPin(c,ext,u)).val.2.2
local notation3 (prettyPrint := false) "runs(" c ")" => ((ext : HeaderExterior L (p(c)).bits) ×
  pinnedPreps G args live U ib hb sb pinWidth sa.id ((headers).symm ⟨p(c),ext⟩) rawPin)

/-- The public words and chronological ownership return at a specified
team of the joint positive pinned preparation. -/
noncomputable def pinnedOwnedStateAt (full : Σ c : RawBroadcast sa.cube, runs(c)) (u : Fin (R+1)) :=
  let ext := (headers).symm ⟨p(full.1),full.2.1⟩
  let start := U ext u
  let pr : start.Prefix sa.id := ⟨(Equiv.arrowCongr (finCongr (pinWidth ext u).symm) (Equiv.refl Bool))
    ((G.jointGuess ib hb sb).symm rawPin u),full.2.2 u⟩
  (start.pub,(start.visited pr).owned.val)

local notation3 (prettyPrint := false) "snap" => pinnedOwnedStateAt G args live L fixed hw size base fit sa width U ib hb sb
  pinWidth rawPin profile claim

local notation3 (prettyPrint := false) "sourceBroadcast(" x ")" => routeBroadcast sa.cube owners x

set_option maxHeartbeats 850000
set_option maxRecDepth 7800

/-- Recover all public argument words and the complete ownership return
from the checked source in the actual pinned machine. This simultaneously
identifies the selected register bank and its physical RAM. -/
theorem routedPinnedPreparations_ownedState
    (allowed : RawBroadcast sa.cube → Prop)
    (checked : ∀ c, runs(c) → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b := sa.cube.b) (s := sa.cube.s) owners,
      allowed (routeBroadcast sa.cube owners q).val)
    (frames : ∀ c : CheckedBroadcast sa.cube, allowed c.val → PreparationFrame G (wire c.val) sa.cube (decodedBroadcast sa.cube c.val)
      (p(c.val)).bits live (pubAt c.val) (macAt c.val) (regAt c.val) (memAt c.val))
    (builders : ∀ (c : CheckedBroadcast sa.cube) (a : allowed c.val), (frames c a).Builders fixed sa.id owners)
    (source : ∀ (c : CheckedBroadcast sa.cube) (a : allowed c.val), (frames c a).SourceAgreement fixed S (builders c a))
    (q : {v : NativeAssignments.Routed (b:=sa.cube.b) (s:=sa.cube.s) owners // S.pins v}) (reports : S.actual q.val) (u : Fin (R+1)) :
    let route := routedPinnedPreparations G args live L fixed hw size base fit sa.cube width U ib hb sb pinWidth sa.id owners
      S rawPin profile claim wire extent allowed checked honest frames builders source
    let full := route.symm ⟨q,reports⟩
    let c := routeBroadcast sa.cube owners q.val
    let original := (PreparationFrame.sourceEquiv (G:=G) (L:=wire (sourceBroadcast(q.val)).val) (ar:=sa.cube)
      (decl:=decodedBroadcast sa.cube (sourceBroadcast(q.val)).val) (header:=head (sourceBroadcast(q.val)).val) (pin:=live)
      (pub:=pubAt (sourceBroadcast(q.val)).val) (mac:=macAt (sourceBroadcast(q.val)).val) (reg:=regAt (sourceBroadcast(q.val)).val) (mem:=memAt (sourceBroadcast(q.val)).val)
      (id:=sa.id) (owners:=owners) fixed S (frames (sourceBroadcast(q.val)) (honest q.val)) (builders (sourceBroadcast(q.val)) (honest q.val))
      (source (sourceBroadcast(q.val)) (honest q.val))).symm
      ⟨⟨⟨q.val,(decoded_routeBroadcast sa.cube owners q.val).symm⟩,q.property⟩,reports⟩
    let v := (visitsEquiv sa.id (pubAt c.val original.1 u) (macAt c.val original.1 u)
      (regAt c.val original.1 u) (memAt c.val original.1 u)).symm (original.2 u)
    snap full u = (pubAt c.val original.1 u,v.owned.val) := by
  let retitle (k : RawBroadcast sa.cube) :
      runs(k) ≃ BroadcastPreparations sa.cube sa.id wire head pubAt macAt regAt memAt k :=
    Equiv.sigmaCongr (extentEquiv(k)) (fun _ => Equiv.refl _)
  let accepted := fun k z => checked k ((retitle k).symm z)
  let read (v : (k : RawBroadcast sa.cube) × BroadcastPreparations sa.cube sa.id wire head pubAt macAt regAt memAt k) :=
    let visits := (visitsEquiv sa.id (pubAt v.1 v.2.1 u) (macAt v.1 v.2.1 u) (regAt v.1 v.2.1 u)
      (memAt v.1 v.2.1 u)).symm (v.2.2 u)
    (pubAt v.1 v.2.1 u,visits.owned.val)
  have move (full : (k : RawBroadcast sa.cube) × BroadcastPreparations sa.cube sa.id wire head pubAt macAt regAt memAt k) :
      snap ((Equiv.sigmaCongrRight retitle).symm full) u = read full := by
    obtain ⟨k,ext,ret⟩ := full
    rfl
  let relay := allBroadcastPreparedEquiv G sa.cube owners sa.id S wire fixed head live pubAt macAt regAt memAt
    allowed accepted honest frames builders source
  intro route full c original v
  have restore : full = (Equiv.sigmaCongrRight retitle).symm (relay.symm ⟨q,reports⟩) := by
    dsimp only [full,route,routedPinnedPreparations,relay,accepted,retitle]
    simp only [Equiv.symm_trans_apply]
  rw [restore]
  refine (move (relay.symm ⟨q,reports⟩)).trans ?_
  change read (relay.symm ⟨q,reports⟩)=read ⟨c.val,original⟩
  apply congrArg
  dsimp only [relay,accepted,retitle,c,original]
  exact allBroadcastPreparedEquiv_restored G sa.cube owners sa.id S wire fixed head live pubAt macAt
    regAt memAt allowed (fun k z => checked k ((retitle k).symm z)) honest frames builders source q reports

/-- The word-by-word lookup certified at the source ownership return applies
at the actual positive pinned prefix, with that route's payload and owner
numbers and its very public words. -/
theorem routedPinnedPreparations_ownedLookup
    (allowed : RawBroadcast sa.cube → Prop)
    (checked : ∀ c, runs(c) → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b := sa.cube.b) (s := sa.cube.s) owners,
      allowed (routeBroadcast sa.cube owners q).val)
    (frames : ∀ c : CheckedBroadcast sa.cube, allowed c.val → PreparationFrame G (wire c.val) sa.cube (decodedBroadcast sa.cube c.val)
      (p(c.val)).bits live (pubAt c.val) (macAt c.val) (regAt c.val) (memAt c.val))
    (builders : ∀ (c : CheckedBroadcast sa.cube) (a : allowed c.val), (frames c a).Builders fixed sa.id owners)
    (source : ∀ (c : CheckedBroadcast sa.cube) (a : allowed c.val), (frames c a).SourceAgreement fixed S (builders c a))
    (q : {v : NativeAssignments.Routed (b:=sa.cube.b) (s:=sa.cube.s) owners // S.pins v}) (reports : S.actual q.val) (u : Fin (R+1)) (demand : ℕ) :
    let route := routedPinnedPreparations G args live L fixed hw size base fit sa.cube width U ib hb sb pinWidth sa.id owners
      S rawPin profile claim wire extent allowed checked honest frames builders source
    let full := route.symm ⟨q,reports⟩
    let ext := (headers).symm ⟨p(full.1),full.2.1⟩
    let start := U ext u
    let pr : start.Prefix sa.id := ⟨(Equiv.arrowCongr (finCongr (pinWidth ext u).symm) (Equiv.refl Bool))
      ((G.jointGuess ib hb sb).symm rawPin u),full.2.2 u⟩
    let c := routeBroadcast sa.cube owners q.val
    let original := (PreparationFrame.sourceEquiv (G:=G) (L:=wire (sourceBroadcast(q.val)).val) (ar:=sa.cube)
      (decl:=decodedBroadcast sa.cube (sourceBroadcast(q.val)).val) (header:=head (sourceBroadcast(q.val)).val) (pin:=live)
      (pub:=pubAt (sourceBroadcast(q.val)).val) (mac:=macAt (sourceBroadcast(q.val)).val) (reg:=regAt (sourceBroadcast(q.val)).val) (mem:=memAt (sourceBroadcast(q.val)).val)
      (id:=sa.id) (owners:=owners) fixed S (frames (sourceBroadcast(q.val)) (honest q.val)) (builders (sourceBroadcast(q.val)) (honest q.val))
      (source (sourceBroadcast(q.val)) (honest q.val))).symm
      ⟨⟨⟨q.val,(decoded_routeBroadcast sa.cube owners q.val).symm⟩,q.property⟩,reports⟩
    let v := (visitsEquiv sa.id (pubAt c.val original.1 u) (macAt c.val original.1 u)
      (regAt c.val original.1 u) (memAt c.val original.1 u)).symm (original.2 u)
    let numbers := Fin.valEmbedding ∘ owners q.val.1
    let banks := bankData q.val.2 sa.cube.header.packetBase sa.cube.singleBank
    CubePacket.WordPrepared (gadgetLookup sa (pubAt c.val original.1 u) numbers u.val demand banks) sa.id
      (pubAt c.val original.1 u) v.owned.val.2.2 →
      CubePacket.WordPrepared (gadgetLookup sa start.pub numbers u.val demand banks) sa.id
        start.pub (start.visited pr).owned.val.2.2 := by
  let test (s : (Arg → Word w) × (List (TeamRAM.Event w) × Bank w × Memory w)) :=
    CubePacket.WordPrepared (gadgetLookup sa s.1 (Fin.valEmbedding ∘ owners q.val.1) u.val demand
      (bankData q.val.2 sa.cube.header.packetBase sa.cube.singleBank)) sa.id s.1 s.2.2.2
  exact (congrArg test (routedPinnedPreparations_ownedState G args live L fixed hw size base fit sa width U ib hb sb
    pinWidth owners S rawPin profile claim wire extent allowed checked honest frames builders source q reports u)).mpr

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPreparedBankTransport
section
/-! # Choosing all issued cell bank widths before any private core is guessed -/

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
    (old new : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)

local notation3 (prettyPrint := false) "ss(" a ")" => R.assigned N cell siteID edgeID portID state owners slot ports owner bottom q a

/-- The proposal stays at the same actual owner and row when the private
core bits change. The received directory fixes its shape before dispatch. -/
def reportsAtCore (rr : NativeReports (ss(old))) : NativeReports (ss(new)) := fun u =>
  ⟨(rr u).val,(rr u).property.trans (congrArg eraseReportBits
    ((R.assigned_report N cell siteID edgeID portID state owners slot ports owner bottom q old u).trans
      (R.assigned_report N cell siteID edgeID portID state owners slot ports owner bottom q new u).symm))⟩

/-- Reindex the actual report returns by the original private inputs before
or after restoring the native report order. Both operations leave the
report byte stream of every issuing team exactly as received. -/
theorem reportsAtCore_physical (physical : ∀ u,List (ReportCell (layout u)))
    (same : ∀ u, eraseReportBits (physical u)=eraseReportBits (R.cells u))
    (r : (u : Fin T) → ReportAssignments (physical u)) :
    R.reportsAtCore N cell siteID edgeID portID state owners slot ports owner bottom q old new
      (R.physicalReportEquiv N cell siteID edgeID portID state owners slot ports owner bottom q old physical same r) =
      R.physicalReportEquiv N cell siteID edgeID portID state owners slot ports owner bottom q new physical same r := by
  funext u
  exact Subtype.ext rfl

variable (rr : NativeReports (R.assigned N cell siteID edgeID portID state owners slot ports owner bottom q old))
    {dim box lanes selectors symbols w order : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ}
    (S : Fin T → PositiveTeam id SparseExterior.driver order w) (p : ∀ u,(S u).Prefix)
    (team : Fin C → Fin T) (base : Fin T → ℕ)
    (table : ∀ u,OwnerTable (S u).pub ((S u).postMemory (p u)) ⟨u.val,base u,C⟩ (PositiveTeam.ownerWord team))
    (owned : ∀ u (i : Fin (R.cells u).length), team (R.order ⟨u,i⟩)=u)
    (X : NativeCallInputs R N cell siteID edgeID portID state owners slot ports owner bottom q old rr S p)

local notation3 (prettyPrint := false) "rr₁" =>
  R.reportsAtCore N cell siteID edgeID portID state owners slot ports owner bottom q old new rr

/-- The same receiving RAM and typed calls work at every choice of the core.
Only the separately issued private input vector will supply those digits. -/
def NativeCallInputs.atCore :
    NativeCallInputs R N cell siteID edgeID portID state owners slot ports owner bottom q new rr₁ S p where
  typed := X.typed
  published := X.published
  restored u i := X.restored u i

local notation3 (prettyPrint := false) "banks₀" =>
  R.privateBankEquiv N cell siteID edgeID portID state owners slot ports owner bottom q old rr S p team base table owned X

/-- The private-bank permutation and every finite coordinate cast can be
fixed at one preliminary vector, then used on the actual guessed vector,
with all report digits and the native state read from that same prefix. -/
noncomputable def reportImageAtCore :
    (PositiveTeam.joinOwnedRows S p team base table).ReportImage ((banks₀).symm new) (ss(new)) rr₁ :=
  R.reportImageOfNativeInputs N cell siteID edgeID portID state owners slot ports owner bottom q new rr₁ S p team base table
    owned (NativeCallInputs.atCore R N cell siteID edgeID portID state owners slot ports owner bottom q old new rr S p X)


include owned in
/-- Build the observed report image at an arbitrary candidate from the true
native calls at the all-zero private vector. The report proposal on both
sides is the physical pre-call proposal, and the public width proof can be
chosen before this private vector. -/
noncomputable def physicalReportImage (physical : ∀ u,List (ReportCell (layout u)))
    (same : ∀ u,eraseReportBits (physical u)=eraseReportBits (R.cells u))
    (r : (u : Fin T) → ReportAssignments (physical u))
    (hw : ∀ c : Fin C,(((S (team c)).generated (p (team c))).cell c.val).privateWires=externalBase N cell c (placedSize N state))
    (receipts : NativeCallInputs R N cell siteID edgeID portID state owners slot ports owner bottom q (fun _ _ => false)
      (R.physicalReportEquiv N cell siteID edgeID portID state owners slot ports owner bottom q (fun _ _ => false) physical same r) S p) :
    let dispatch := PositiveTeam.joinOwnedRows S p team base table
    dispatch.ReportImage ((dispatch.bankEquiv (Equiv.refl _)
      (fun c => externalBase N cell c (placedSize N state)) hw).symm new) (ss(new))
      (R.physicalReportEquiv N cell siteID edgeID portID state owners slot ports owner bottom q new physical same r) := by
  intro dispatch
  have observed := R.reportImageAtCore N cell siteID edgeID portID state owners slot ports owner bottom q (fun _ _ => false) new
    (R.physicalReportEquiv N cell siteID edgeID portID state owners slot ports owner bottom q (fun _ _ => false) physical same r)
    S p team base table owned receipts
  rw [reportsAtCore_physical] at observed
  exact observed

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRoutedCoreReadback
section
/-! # Original routed source rows inside a complete native preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.CoreDirectory

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited
open RoutingISA RoutingISA.Evaluator RoutingISA.CellDispatch DiagonalTallyCellReports CellMacro.Generator
open scoped Classical

variable {D cn cd cb ch cK sym R : ℕ} {P X Raw Hist : Type} [Fintype P] {bits : P → ℕ}
    {N : Hist → Network D P bits} {blocks : Hist → ℕ} (B : ∀ q, CoreDirectory (N q) cn cd (blocks q) cb ch cK R)
    (pin : Raw → Ports bits) (reported : ∀ q,Fin (B q).siteRows → ℕ)
    (bundles : ∀ q, Fin (B q).cells → List Bundle)
    (shape : Raw → (q : Hist) → (B q).Route sym → Fin (R+1) → ReportLayout)
    (received : ∀ i q v, ReceivedRows (shape i q v) (B q).cells)

/-- The report proposals of the jointly decoded source, indexed by actual
owner ordinals before its independent private bank bits are supplied. -/
abbrev Proposals (i : Raw) (q : Hist) (v : (B q).Route sym) :=
  (u : Fin (R+1)) → ReportAssignments ((received i q v).cells u)

local notation3 (prettyPrint := false) "src(" i "," q "," v "," z ")" =>
  (received i q v).assigned (N q) (B q).cell (B q).siteID (B q).edgeID (B q).portID (B q).programs (B q).owners
    (B q).slot (pin i) (reported q) (bundles q) (Subtype.val v) z
local notation3 (prettyPrint := false) "order(" i "," q "," v "," z ")" =>
  (received i q v).physicalReportEquiv (N q) (B q).cell (B q).siteID (B q).edgeID (B q).portID (B q).programs (B q).owners
    (B q).slot (pin i) (reported q) (bundles q) (Subtype.val v) z (received i q v).cells (fun _ => rfl)

variable {dims digits k w : ℕ} {id : TableEntry cn cb ch cK sym → ℕ}
    (S : X → Fin (R+1) → PositiveTeam id SparseExterior.driver k w)
    (prep : JointBeforeCells S ≃ PreparedFields Raw Hist (Fin ((R+1)*dims*digits) → Bool)
      (fun q => (B q).Route sym) (Proposals B shape received))
    (team : (q : Hist) → (B q).Route sym → Fin (B q).cells → Fin (R+1))
    (owned : ∀ i q v u (j : Fin ((received i q v).cells u).length), team q v ((received i q v).order ⟨u,j⟩)=u)

local notation3 (prettyPrint := false) "Fields" => PreparedFields Raw Hist (Fin ((R+1)*dims*digits) → Bool)
  (fun q => (B q).Route sym) (Proposals B shape received)

variable (base : PreparedFields Raw Hist (Fin ((R+1)*dims*digits) → Bool)
    (fun q => (B q).Route sym) (Proposals B shape received) → Fin (R+1) → ℕ)
    (table : ∀ (f : PreparedFields Raw Hist (Fin ((R+1)*dims*digits) → Bool)
      (fun q => (B q).Route sym) (Proposals B shape received)) u,
      let p := prep.symm f
      OwnerTable (S p.1 u).pub ((S p.1 u).postMemory (p.2 u))
        ⟨u.val,base f u,(B f.2.1).cells⟩ (PositiveTeam.ownerWord (team f.2.1 f.2.2.1)))

/-- All the private generators reached on a given public/report proposal have
issued the true typed data of the source. They can be checked at the single
all-zero private vector because the private guesses occur after issuance. -/
abbrev Issued (f : Fields) :=
  let p := prep.symm f
  let i := f.1
  let q := f.2.1
  let v := f.2.2.1
  ReceivedRows.NativeCallInputs (received i q v) (N q) (B q).cell (B q).siteID (B q).edgeID (B q).portID
    (B q).programs (B q).owners (B q).slot (pin i) (reported q) (bundles q) v.val (fun _ _ => false)
    (order(i,q,v,(fun _ _ => false)) f.2.2.2.2) (S p.1) p.2

variable (issued : ∀ f, Issued B pin reported bundles shape received S prep f)

local notation3 (prettyPrint := false) "sizes" => fun q c => externalBase (N q) (B q).cell c (placedSize (N q) (B q).programs)
local notation3 (prettyPrint := false) "count" => fun q => (B q).cells

include issued owned table in
/-- The physical calls determine the q-dependent widths before the source
private choices. This also identifies the width of every empty owned row. -/
theorem issuedWidths (f : Fields) (c : Fin (B f.2.1).cells) :
    let p := prep.symm f
    let u := team f.2.1 f.2.2.1 c
    (((S p.1 u).generated (p.2 u)).cell c.val).privateWires=sizes f.2.1 c := by
  let i := f.1
  let q := f.2.1
  let v := f.2.2.1
  let p := prep.symm f
  exact (received i q v).joined_width (N q) (B q).cell (B q).siteID (B q).edgeID (B q).portID (B q).programs (B q).owners
    (B q).slot (pin i) (reported q) (bundles q) v.val (fun _ _ => false) (order(i,q,v,(fun _ _ => false)) f.2.2.2.2)
    (S p.1) p.2 (team q v) (base f) (table f) (owned i q v) (issued f) c

local notation3 (prettyPrint := false) "widths" => issuedWidths B pin reported bundles shape received S prep team owned base table issued
local notation3 (prettyPrint := false) "joined" => PreparedOwned.join S prep count team base table
local notation3 (prettyPrint := false) "banks" => PreparedOwned.bank S prep count team base table sizes widths

/-- These are the original site directories, raw core choices and boundary
bits read by every cell of a positive preparation. The report order and bank
map are fixed by the native public prefix itself, uniformly over both reports
and claims, before the source guards are evaluated. -/
noncomputable def preparedRoutedRows (i : Raw) (q : Hist) (v : (B q).Route sym × (B q).Bank) :
    PreparedCellRows (Bank := fun h => (B h).Bank) S joined prep banks i q v := by
  let rr := received i q v.1
  let map := order(i,q,v.1,v.2)
  refine PreparedOwned.cellRows S prep count team base table sizes widths i q v (shape i q v.1)
    (src(i,q,v.1,v.2)) map ?_
  intro r claim f
  let p := prep.symm f
  let proposal := map.symm r
  have image := rr.physicalReportImage (N q) (B q).cell (B q).siteID (B q).edgeID (B q).portID (B q).programs (B q).owners
    (B q).slot (pin i) (reported q) (bundles q) v.1.val v.2 (S p.1) p.2 (team q v.1) (base f) (table f) (owned i q v.1)
    rr.cells (fun _ => rfl) proposal (widths f) (issued f)
  change (PreparedOwned.observed S prep count team base table f).ReportImage
    (((PreparedOwned.observed S prep count team base table f).bankEquiv (Equiv.refl _) (sizes q) (widths f)).symm v.2)
    (src(i,q,v.1,v.2)) (map proposal) at image
  simpa only [proposal,Equiv.apply_symm_apply] using image

/-- The actual candidate retains the source layout and all ordered issued
cells of this routed assignment, with the same dependent report types. -/
theorem preparedRoutedRows_source (i : Raw) (q : Hist) (v : (B q).Route sym × (B q).Bank) :
    let a := (preparedRoutedRows B pin reported bundles shape received S prep team owned base table issued i q v).candidate
    a.layout=shape i q v.1 ∧ HEq a.assigned (src(i,q,v.1,v.2)) := ⟨rfl,HEq.rfl⟩

/-- A surviving physical product forces the fixed source guard on the exact
routed assignment and original private bank recovered by the prefix decoder. -/
theorem preparedRoutedSound (i : Raw) (q : Hist) (v : (B q).Route sym × (B q).Bank)
    (ownerAt : ∀ x, reported q ((B q).siteID x)=((B q).cell x).val)
    (legal : ∀ x, ((B q).programs x).birth.Local ∧ ((B q).programs x).program.Schema ∧
      ((B q).programs x).program.RelativeBoxes ∧ ((B q).programs x).program.SignFree) :
    let A := (preparedRoutedRows B pin reported bundles shape received S prep team owned base table issued i q v).candidate
    ∀ rr claim, (A.joined rr claim (A.candidate rr claim).1).privateWeight (A.candidate rr claim).2 ≠ 0 →
      (B q).Guard (pin i) v := by
  intro A rr claim positive
  exact (B q).receivedSound (pin i) (reported q) (bundles q) ownerAt legal v A (received i q v.1)
    rfl rr claim positive

end Cube.Physical.NativeAssignments.CoreDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedPinExecution
section
/-! # The signed column from the booted machine, issued cells and protected finish -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ChosenReader

open Branch Crossing ResidueBox ResiduePins ResidueIndex TeamContraction ProcessorSlots JointHeader
open RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine RoutingISA.CellDispatch CellMacro.Generator
open VPVNP.BurstRAM BorderVNP.Cube Physical NativeAssignments Packing.BottomReports Packing.CellAddresses DiagonalTallyCellReports
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 4000

variable {F : Type} [Field F] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity F D m}
    {aux : ι → F} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField G aux q k s ord} {chart : AdvisedBranch C} [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult w pin exp : ℕ} (reader : ChosenReader chart (R+1) r mult w w pin)
    {t link inner : ℕ} {Edge : Type} {cn cd cb ch cK cs width reserve cap : ℕ}
    (id : TableEntry cn cb ch cK cs → ℕ)
    (wire : Wiring R r t ((pairedTableParameters (k+1) s+2)*pin) link inner (k+1) Edge)
    (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w) (args : Fin (R+1) → UnitAddresses)
    (limit burst : ℕ) (privateSize : TeamScales.width (k+1) (1/2) ≤ burst)

local notation "I" => Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool
local notation "dim" => pairedTableParameters (k+1) s + Fintype.card (G.Entry ⊕ ι)

variable {P Hist : Type} [Fintype P] [Fintype Hist] {bits : P → ℕ}
    {N : Hist → Network D P bits} {blocks : Hist → ℕ}
    (B : ∀ h,CoreDirectory (N h) cn cd (blocks h) cb ch cK R)
    (port : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → Ports bits)
    (observed : ∀ h, Fin (B h).siteRows → ℕ) (original : ∀ h, Fin (B h).cells → List Bundle)
    (shape : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → (h : Hist) → (B h).Route cs → Fin (R+1) → ReportLayout)
    (rows : ∀ i h v, ReceivedRows (shape i h v) (B h).cells)
    (owner : ∀ h, (B h).Route cs → Fin (B h).cells → Fin (R+1))
    (owned : ∀ i h v u (a : Fin ((rows i h v).cells u).length), owner h v ((rows i h v).order ⟨u,a⟩)=u)
    (siteOwner : ∀ h x, observed h ((B h).siteID x)=((B h).cell x).val)
    (legal : ∀ h x, ((B h).programs x).birth.Local ∧ ((B h).programs x).program.Schema ∧
      ((B h).programs x).program.RelativeBoxes ∧ ((B h).programs x).program.SignFree)
    {Term : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → Hist → Type} [∀ i h, Fintype (Term i h)]
    (decode : ∀ i h, {v : (B h).Route cs × (B h).Bank // (B h).Guard (port i) v} ≃ Term i h)
    (assigned : ∀ i, (Σ h,Term i h) → Tally (Fin (R+1)) (Fin (pairedTableParameters (k+1) s)) (G.Entry ⊕ ι) exp)
    (fields : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → (h : Hist) → (B h).Route cs × (B h).Bank →
      PositiveFields reserve cn cd cap (R+1) (pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)) width)
    (j : Index (Fin (Module.finrank (ZMod C.p) chart.E)) (Fin (pairedTableParameters (k+1) s)) (chart.pinRadius (R+1) r))

local notation3 (prettyPrint := false) "live" => (boxPinCodec (pairedTableParameters (k+1) s) reader.rankFits reader.boxFits).encode j
local notation3 (prettyPrint := false) "reported" => CoreDirectory.Proposals B shape rows
local notation3 (prettyPrint := false) "fType" => PreparedFields I Hist (Fin ((R+1)*dim*width) → Bool) (fun h => (B h).Route cs) reported
local notation3 (prettyPrint := false) "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock (k+1))

/-- Every value on the left is an execution of the original fixed program on
this live pin and exterior wiring. The inputs on the right of the construction
are the actual reached pre-call directories and protected canonical finishes.
The packet decoder need only invert the guarded source at a single public
history. Complete exterior bijectivity, all private signs and the live reader
image are supplied by the physical execution in this construction. -/
noncomputable def executionOfIssuedCells
    (boot : (x : {z // PositiveExterior wire args live w z}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver wire pub reg args live x.val u)
    (used : ∀ x u,(boot x u).used≤limit) :
    let active := PinStart.preCallSupport (fun z u => (boot z u).start) id
    ∀ next : (x : {ext // PositiveExterior wire args live w ext ∧ active ext}) → (u : Fin (R+1)) →
      let a := boot ⟨x.val,x.property.1⟩ u
      PositiveContinuation id SparseExterior.driver (k+1) (pub u) mac a.start.bank a.memory a.pins a.used limit,
    let S := BootedPinStart.supportedTeam id boot limit burst privateSize next
    ∀ (prep : JointBeforeCells S ≃ fType) (base : fType → Fin (R+1) → ℕ)
      (table : ∀ (f : fType) u, let p := prep.symm f
        OwnerTable (S p.1 u).pub ((S p.1 u).postMemory (p.2 u)) ⟨u.val,base f u,(B f.2.1).cells⟩
          (PositiveTeam.ownerWord (owner f.2.1 f.2.2.1)))
      (issued : ∀ f, CoreDirectory.Issued B port observed original shape rows S prep f),
    let actual := CoreDirectory.preparedRoutedRows B port observed original shape rows S prep owner owned base table issued
    (∀ i h v (ok : (B h).Guard (port i) v), let A := (actual i h v).candidate
      ∃ H : A.Completion (fields i h v), Nonempty (reader.CompletedPacket wire A H i live) ∧
        ∀ c, ∑ u,H.rows u c=∑ u,DiagonalTallyRAM.tallyRow ((assigned i ⟨h,decode i h ⟨v,ok⟩⟩).numberScalars
          (Fintype.equivFin (G.Entry ⊕ ι))) u c) →
    reader.WiredPinExecution id SparseExterior.driver wire args mac pub reg limit burst (fun i => Σ h,Term i h) assigned j := by
  intro active next S prep base table issued actual returned
  let sizes := fun h c => externalBase (N h) (B h).cell c (placedSize (N h) (B h).programs)
  let count := fun h => (B h).cells
  let room := CoreDirectory.issuedWidths B port observed original shape rows S prep owner owned base table issued
  let joined := PreparedOwned.join S prep count owner base table
  let banks := PreparedOwned.bank S prep count owner base table sizes room
  let guarded := fun i h => (B h).Guard (symbols:=cs) (port i)
  have sound := fun i h v => CoreDirectory.preparedRoutedSound B port observed original shape rows S prep
    owner owned base table issued i h v (siteOwner h) (legal h)
  choose H evidence using returned
  apply reader.executionOfBoots id SparseExterior.driver wire pub reg args limit burst privateSize _ assigned j boot next used joined
  exact NativeColumnFiber.ofCompletedPackets reader S joined prep banks actual fields guarded sound H decode assigned wire j
    (fun i h v ok => (evidence i h v ok).1.some) (fun i h v ok => (evidence i h v ok).2)

end Diagonal.ChosenReader

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRoutedCoreReportReadback
section
/-! # Reading the original prepared inverse of a native subtotal proposal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.CoreDirectory

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited
open RoutingISA RoutingISA.Evaluator RoutingISA.CellDispatch DiagonalTallyCellReports CellMacro.Generator
open scoped Classical

variable {D cn cd cb ch cK sym R : ℕ} {P X Raw Hist : Type} [Fintype P] {bits : P → ℕ}
    {N : Hist → Network D P bits} {blocks : Hist → ℕ} (B : ∀ q, CoreDirectory (N q) cn cd (blocks q) cb ch cK R)
    (pin : Raw → Ports bits) (reported : ∀ q,Fin (B q).siteRows → ℕ)
    (bundles : ∀ q, Fin (B q).cells → List Bundle)
    (shape : Raw → (q : Hist) → (B q).Route sym → Fin (R+1) → ReportLayout)
    (received : ∀ i q v, ReceivedRows (shape i q v) (B q).cells)

local notation3 (prettyPrint := false) "src(" i "," q "," v "," z ")" =>
  (received i q v).assigned (N q) (B q).cell (B q).siteID (B q).edgeID (B q).portID (B q).programs (B q).owners
    (B q).slot (pin i) (reported q) (bundles q) (Subtype.val v) z
local notation3 (prettyPrint := false) "order(" i "," q "," v "," z ")" =>
  (received i q v).physicalReportEquiv (N q) (B q).cell (B q).siteID (B q).edgeID (B q).portID (B q).programs (B q).owners
    (B q).slot (pin i) (reported q) (bundles q) (Subtype.val v) z (received i q v).cells (fun _ => rfl)

variable {dims digits k w : ℕ} {id : TableEntry cn cb ch cK sym → ℕ}
    (S : X → Fin (R+1) → PositiveTeam id SparseExterior.driver k w)
    (prep : JointBeforeCells S ≃ PreparedFields Raw Hist (Fin ((R+1)*dims*digits) → Bool)
      (fun q => (B q).Route sym) (Proposals B shape received))
    (team : (q : Hist) → (B q).Route sym → Fin (B q).cells → Fin (R+1))
    (owned : ∀ i q v u (j : Fin ((received i q v).cells u).length), team q v ((received i q v).order ⟨u,j⟩)=u)

local notation3 (prettyPrint := false) "Fields" => PreparedFields Raw Hist (Fin ((R+1)*dims*digits) → Bool)
  (fun q => (B q).Route sym) (Proposals B shape received)

variable (base : PreparedFields Raw Hist (Fin ((R+1)*dims*digits) → Bool)
    (fun q => (B q).Route sym) (Proposals B shape received) → Fin (R+1) → ℕ)
    (table : ∀ (f : PreparedFields Raw Hist (Fin ((R+1)*dims*digits) → Bool)
      (fun q => (B q).Route sym) (Proposals B shape received)) u,
      let p := prep.symm f
      OwnerTable (S p.1 u).pub ((S p.1 u).postMemory (p.2 u))
        ⟨u.val,base f u,(B f.2.1).cells⟩ (PositiveTeam.ownerWord (team f.2.1 f.2.2.1)))

variable (issued : ∀ f, Issued B pin reported bundles shape received S prep f)


variable (i : Raw) (q : Hist) (v : (B q).Route sym × (B q).Bank)
local notation3 (prettyPrint := false) "A" =>
  preparedRoutedRows B pin reported bundles shape received S prep team owned base table issued i q v
local notation3 (prettyPrint := false) "back" r =>
  (order(i,q,v.1,v.2)).symm r
local notation3 (prettyPrint := false) "field(" r "," c ")" => prep.symm ⟨i,q,v.1,c,back r⟩

/-- The inverse report rows used by the native candidate are the ones
decoded by the original received-directory equivalence. -/
theorem preparedRoutedRows_proposal (r : NativeReports (A).candidate.assigned) :
    (A).order.symm r = back r := rfl

/-- Rewriting the layout proof supplied by the issued-row theorem preserves
the exact inverse physical proposal on which the original preparation ran. -/
theorem preparedRoutedRows_castProposal (layout : (A).candidate.layout=shape i q v.1)
    (rows : HEq (A).candidate.assigned (src(i,q,v.1,v.2))) (r : NativeReports (A).candidate.assigned) :
    (order(i,q,v.1,v.2)).symm (reportsOfSameRows layout rows r)=(A).order.symm r := by
  exact congrArg (order(i,q,v.1,v.2)).symm (reportsOfSameRows_self layout rows r)

/-- Transport a source certificate to the actual candidate. The first
proposal specifies the native execution through the original prepared inverse.
The second supplies the retained tape. At the genuine source they coincide. -/
theorem preparedRoutedRows_runs (layout : (A).candidate.layout=shape i q v.1)
    (rows : HEq (A).candidate.assigned (src(i,q,v.1,v.2)))
    (work : Proposals B shape received i q v.1 → Proposals B shape received i q v.1 →
      (Fin ((R+1)*dims*digits) → Bool) → Fin (R+1) → Prop)
    (source : ∀ r c t,work r r c t) (r : NativeReports (A).candidate.assigned)
    (c : Fin ((R+1)*dims*digits) → Bool) (t : Fin (R+1)) :
    work ((A).order.symm r) ((order(i,q,v.1,v.2)).symm (reportsOfSameRows layout rows r)) c t :=
  Eq.mpr (congrArg (fun tape => work ((A).order.symm r) tape c t)
    (preparedRoutedRows_castProposal B pin reported bundles shape received S prep team owned base table
      issued i q v layout rows r)) (source ((A).order.symm r) c t)

/-- A returned physical run on each source prefix applies to the very
team and argument return selected by the candidate. Its tape is rewritten
by the same physical report inverse that determined that prefix. -/
theorem preparedRoutedRows_originalRuns (layout : (A).candidate.layout=shape i q v.1)
    (rows : HEq (A).candidate.assigned (src(i,q,v.1,v.2)))
    (work : Fin (R+1) → (u : PositiveTeam id SparseExterior.driver k w) →
      u.Prefix → Proposals B shape received i q v.1 → (Fin ((R+1)*dims*digits) → Bool) → Prop)
    (source : ∀ (r : Proposals B shape received i q v.1) (c : Fin ((R+1)*dims*digits) → Bool) t,
      let path := prep.symm ⟨i,q,v.1,c,r⟩
      work t (S path.1 t) (path.2 t) r c)
    (r : NativeReports (A).candidate.assigned) (c : Fin ((R+1)*dims*digits) → Bool) (t : Fin (R+1)) :
    work t ((A).candidate.team r c t) (((A).candidate.candidate r c).1 t)
      ((order(i,q,v.1,v.2)).symm (reportsOfSameRows layout rows r)) c :=
  preparedRoutedRows_runs B pin reported bundles shape received S prep team owned base table issued i q v layout rows
    (fun exec tape cc u => let path := prep.symm ⟨i,q,v.1,cc,exec⟩; work u (S path.1 u) (path.2 u) tape cc)
    source r c t

/-- A candidate reads its public operands at the original exterior and its
per-team private argument return at the same prepared inverse. -/
theorem preparedRoutedRows_prefix (r : NativeReports (A).candidate.assigned)
    (c : Fin ((R+1)*dims*digits) → Bool) :
    (A).candidate.team r c = S (field(r,c)).1 ∧
      HEq ((A).candidate.candidate r c).1 (field(r,c)).2 := ⟨rfl,HEq.rfl⟩

/-- The fixed public control frame is read from the same returned prefix for
every proposed report and every subtotal. -/
theorem preparedRoutedRows_frame (frame : ℕ) (original : ∀ x u,((S x u).pub 0).val=frame)
    (r : NativeReports (A).candidate.assigned) (c : Fin ((R+1)*dims*digits) → Bool) (u : Fin (R+1)) :
    frame=(((A).candidate.team r c u).pub 0).val := (original (field(r,c)).1 u).symm

end Cube.Physical.NativeAssignments.CoreDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalOwnedLow
section
/-! # The original readback on the frozen publication's actual boot residence -/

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

/-- The residence of the public profile already fixes every previous low word.
This permits the genuine geometry publisher's output to feed the owned
readback directly, without constructing its gate trace a second time. -/
theorem SharedWriters.banks_on_original_low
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
    {dest : ℕ} {geo : Memory w} (low : ∀ j<A.next, geo j=afterPin.2 j) (outputAbove : A.next ≤ dest)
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
    rw [low j early,((B u).outputs (active u).1).2.2.2.2]
    rfl
  exact writer.boot_to_owned sa args reg u (B u) A p (active u).1 copies index posI posH frame size seed
    geo (B u).memory (B u).out (B u).trace (B u).boot unchanged directory placed placement outputAbove
    W accepted secondary atSource symbols handoff observed

/-- Align an independently obtained boot residence with the actual chosen
pin's installed memory. Both boots run deterministically from the same
original processor input; the two layouts name the same prepared arrays. -/
theorem BootedPinStart.protected_low_after_residence
    (A : StartupArena) (index : Fin A.teams) (slot : ℕ) (reference : ReferencePacket w d)
    (copy : BroadcastFrame) (advice : AdviceLayout)
    (fields : Pins.ProcessorFields (A.operands index slot reference).layout) (header : List Bool)
    (sameLayout : (A.operands index slot reference).layout=
      G.pinLayout u (args u).ibase (args u).hbase (args u).starbase)
    {geo : Memory w} (p : Fin (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase).guessWidth → Bool)
    (resident : BootResidence (F:=fields) A index slot reference copy advice (pub u)
      (install SparseExterior.driver n (B u).start.routines)
      header (processorMemory (G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase) w)
      (reg u) p geo) :
    ∀ j<A.next, geo j=((B u).pins p).val.2.2 j := by
  obtain ⟨es,z,saved,run,_,words⟩ := resident
  have actual := (B u).boot
  rw [siteLibrary_installed SparseExterior.driver n] at actual
  have same := (run.unique_of_deterministic (by decide) actual).2.2
  intro j early
  rw [words j early,same,sameLayout,((B u).outputs p).2.2.2.2]

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPublishedOriginalCut
section
/-! # Reading the original frozen publication and boot from the reached source cut -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator ProcessorSlots

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    (sa : SignedTaskArena.Layout)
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


variable {exteriorHeader : List Bool}
    {publicAt : HeaderExterior L exteriorHeader → Fin (R+1) → Arg → Word w}
    {macAt : HeaderExterior L exteriorHeader → Fin (R+1) → TeamOpcode.Macros w 8}
    {regsAt : HeaderExterior L exteriorHeader → Fin (R+1) → Bank w}
    {memAt : HeaderExterior L exteriorHeader → Fin (R+1) → Memory w}
    (F : PreparationFrame G L sa.cube decl exteriorHeader pin publicAt macAt regsAt memAt)


open Crossing BorderVNP.Packing BorderVNP.Packing.RoutingOutputs RoutingISA.LocalRow

local notation3 (prettyPrint := false) "machine" => install SparseExterior.driver n (B u).start.routines

/-- Recover the source reader and subtotal from the original geometry
residence and directory return. The same return also contains all signed
boot-pointer fields consumed by the selected writer. -/
theorem PreparationFrame.ReturnedOwnershipAt.publishedBanks
    {v : NativeAssignments.Routed (b:=sa.cube.b) (s:=sa.cube.s) owners}
    (origin : HeaderExterior L exteriorHeader)
    (atOwned : F.ReturnedOwnershipAt sa origin ext template rows v history)
    (A : StartupArena) {entries indices res side blocks hdrCap digits : ℕ}
    (p : PositiveFields res side blocks hdrCap sa.cube.teams sa.dim digits)
    (copies : entries*w≤A.copied) (index : indices≤A.count)
    (posI : (args u).ibase=A.ibase) (posH : (args u).hbase=A.hbase) (frame : (pub u 0).val=A.frame)
    (size : A.header=PositiveFields.width res side blocks hdrCap sa.cube.teams sa.dim digits)
    (seed : HeaderSeed sa p (pub u) (rawAddress A res side blocks hdrCap) u.val (B u).memory)
    (index₀ : Fin A.teams) (slot : ℕ) (reference : ReferencePacket w d) (copy : BroadcastFrame)
    (advice : AdviceLayout) (fields : Pins.ProcessorFields (A.operands index₀ slot reference).layout)
    (header : List Bool)
    (sameLayout : (A.operands index₀ slot reference).layout =
      G.pinLayout u (args u).ibase (args u).hbase (args u).starbase)
    {geo : Memory w}
    (resident : BootResidence (F:=fields) A index₀ slot reference copy advice (pub u)
      (install SparseExterior.driver n (B u).start.routines)
      header (processorMemory (G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase) w)
      (reg u) (active u).1 geo)
    (dest gap : ℕ) (above : A.next ≤ dest) (secondary : A.next ≤ sa.cube.header.header)
    {D ports : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin sa.cube.cells) (edgeID : N.Edge ↪ Fin sa.cube.cables)
    (portID : P ↪ Fin ports) (original : Fin F.dataDir.entries → N.Site)
    (live : (Fin F.dataDir.teams × Fin F.dataDir.sites) ↪ P) (preRegs : Bank w) (usedPin profCost : ℕ)
    (sources : PublishedPin sa F.dataDir N cell edgeID portID original live A index₀ slot reference dest gap copy header
      fields (pub u) machine (active u).1 afterPin.1 afterPin.2 preRegs geo usedPin profCost)
    (epoch : Returns epochPlacement (pub u) machine afterPin.1 afterPin.2)
    (published : Returns Directory.ISA.program (pub u) machine epoch.val.2.1 epoch.val.2.2)
    {s z : Bank w} {after : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory sa.cube.n (Tally.selectorWidth sa.cube.n sa.cube.K sa.cube.h) (pub u) machine s
      published.val.2.2 es z after)
    (written : ReturnedWriters sa.cube F.dataDir F.privatePlacement F.livePlacement F.cellOwner decl F.group
      (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u)) W)
    (source : F.source origin u=readings W.sharedInput) :
    (ReaderKept A entries indices (B u).memory afterPin.2 (V).owned.val.2.2 ∧
      HeaderSeed sa p (pub u) (rawAddress A res side blocks hdrCap) u.val (V).owned.val.2.2) ∧
      BootPins (pub u) copy reference.extension header published.val.2.2 := by
  have image := PublishedPin.actual_readback sa F.dataDir N cell edgeID portID original live A index₀ slot reference
    dest gap copy header fields (pub u) machine (active u).1 afterPin.1 afterPin.2 preRegs geo usedPin profCost
    sources epoch published
  have low := BootedPinStart.protected_low_after_residence B u A index₀ slot reference copy advice fields
    header sameLayout (active u).1 resident
  obtain ⟨_,_,writer,_,handoff,observed⟩ := atOwned
  let mid := epoch.val.2.2
  let layout := privateLayout A.frame dest sa.cube.cables sa.cube.cells F.dataDir.entries F.dataDir.description gap
  let tables := bases dest sa.cube.cables sa.cube.cells F.dataDir.entries
  let issued := F.dataDir.directory (Directory.ISA.placement (readings mid) layout.raw)
    (Directory.ISA.placement (readings mid) tables.livePairs)
  have native {initial : Memory w} (produced : initial=Directory.ISA.publish mid A.frame A.next issued)
      (writ : WriterHistory sa.cube.n (Tally.selectorWidth sa.cube.n sa.cube.K sa.cube.h) (pub u)
        machine s initial es z after)
      (ok : ReturnedWriters sa.cube F.dataDir F.privatePlacement F.livePlacement F.cellOwner decl F.group
        (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u)) writ)
      (start : F.source origin u=readings writ.sharedInput) :
      ReaderKept A entries indices (B u).memory afterPin.2 (V).owned.val.2.2 ∧
        HeaderSeed sa p (pub u) (rawAddress A res side blocks hdrCap) u.val (V).owned.val.2.2 := by
    subst initial
    exact writer.banks_on_original_low sa B active u (F.frame origin) handoff observed A p copies index
      posI posH frame size seed low above issued mid image.2.1 writ ok start secondary
  exact ⟨native image.1 W written source,image.2.2.2⟩

/-- Original signed setup for interpreting each independently observed
published pin at the indicated destination. -/
abbrev BootedPinStart.PublishedSourceReadback (A : StartupArena)
    {res side blocks cap digits : ℕ} (p : PositiveFields res side blocks cap sa.cube.teams sa.dim digits)
    (dest entries indices : ℕ) : Prop :=
  ∀ {wire : WireLayout (R+1) r link} {hdr : List Bool} {len : LengthDeclaration sa.cube.n sa.cube.header.d}
    {p₀ : HeaderExterior wire hdr → Fin (R+1) → Arg → Word w}
    {op₀ : HeaderExterior wire hdr → Fin (R+1) → TeamOpcode.Macros w 8}
    {r₀ : HeaderExterior wire hdr → Fin (R+1) → Bank w}
    {m₀ : HeaderExterior wire hdr → Fin (R+1) → Memory w}
    {who : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks → Selector sa.cube.n sa.cube.K sa.cube.h) →
      Fin sa.cube.header.d → Fin (R+1)}
    (frame : PreparationFrame G wire sa.cube len hdr pin p₀ op₀ r₀ m₀) (origin : HeaderExterior wire hdr)
    {proto : Frame} {amount : ℕ} {v : NativeAssignments.Routed (b:=sa.cube.b) (s:=sa.cube.s) who},
    frame.ReturnedOwnershipAt sa origin ext proto amount v history →
  ∀ (index₀ : Fin A.teams) (slot : ℕ) (reference : ReferencePacket w d) (copy : BroadcastFrame)
    (advice : AdviceLayout) (fields : Pins.ProcessorFields (A.operands index₀ slot reference).layout)
    (header : List Bool)
    (_sameLayout : (A.operands index₀ slot reference).layout =
      G.pinLayout u (args u).ibase (args u).hbase (args u).starbase)
    {geo : Memory w}
    (_resident : BootResidence (F:=fields) A index₀ slot reference copy advice (pub u)
      (install SparseExterior.driver n (B u).start.routines)
      header (processorMemory (G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase) w)
      (reg u) (active u).1 geo)
    (gap : ℕ)
    {D ports : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin sa.cube.cells) (edgeID : N.Edge ↪ Fin sa.cube.cables)
    (portID : P ↪ Fin ports) (original : Fin frame.dataDir.entries → N.Site)
    (live : (Fin frame.dataDir.teams × Fin frame.dataDir.sites) ↪ P) (preRegs : Bank w) (usedPin profCost : ℕ)
    (_sources : PublishedPin sa frame.dataDir N cell edgeID portID original live A index₀ slot reference dest gap copy header
      fields (pub u) machine (active u).1 afterPin.1 afterPin.2 preRegs geo usedPin profCost)
    (epoch : Returns epochPlacement (pub u) machine afterPin.1 afterPin.2)
    (published : Returns Directory.ISA.program (pub u) machine epoch.val.2.1 epoch.val.2.2)
    {s z : Bank w} {after : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory sa.cube.n (Tally.selectorWidth sa.cube.n sa.cube.K sa.cube.h) (pub u) machine s
      published.val.2.2 es z after)
    (_written : ReturnedWriters sa.cube frame.dataDir frame.privatePlacement frame.livePlacement frame.cellOwner len frame.group
      (G.pinLayout u (frame.inputBase u) (frame.columnBase u) (frame.referenceBase u)) W)
    (_source : frame.source origin u=readings W.sharedInput),
    (ReaderKept A entries indices (B u).memory afterPin.2 (V).owned.val.2.2 ∧
      HeaderSeed sa p (pub u) (rawAddress A res side blocks cap) u.val (V).owned.val.2.2) ∧
      BootPins (pub u) copy reference.extension header published.val.2.2

/-- The genuine stored header and boot bounds give a readback on every
actual published route. Its full geometry is represented by the boot residence
carried along that execution. -/
theorem BootedPinStart.publishedReadbackFromBoot (A : StartupArena) {res side blocks hdrCap digits : ℕ}
    (p : PositiveFields res side blocks hdrCap sa.cube.teams sa.dim digits) (dest entries indices : ℕ)
    (copies : entries*w≤A.copied) (index : indices≤A.count)
    (posI : (args u).ibase=A.ibase) (posH : (args u).hbase=A.hbase) (frame : (pub u 0).val=A.frame)
    (size : A.header=PositiveFields.width res side blocks hdrCap sa.cube.teams sa.dim digits)
    (seed : HeaderSeed sa p (pub u) (rawAddress A res side blocks hdrCap) u.val (B u).memory)
    (above : A.next ≤ dest) (secondary : A.next ≤ sa.cube.header.header) :
    BootedPinStart.PublishedSourceReadback sa B active u A p dest entries indices := by
  intro wire hdr len p₀ op₀ r₀ m₀ who F origin proto amount v atOwned index₀ slot reference copy advice
    fields header sameLayout geo resident gap D ports P inst bits N cell edge port original live preRegs usedPin
    profCost sources epoch published s z after es W written source
  exact PreparationFrame.ReturnedOwnershipAt.publishedBanks sa B active u F origin atOwned A p copies index posI
    posH frame size seed index₀ slot reference copy advice fields header sameLayout resident dest gap above secondary
    N cell edge port original live preRegs usedPin profCost sources epoch published W written source

end TeamContraction

end BorderVNP
end Computability
end OAI
end
