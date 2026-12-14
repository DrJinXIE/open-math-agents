-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0146
import OAI.Fused.W0080
import OAI.Fused.W0142
import OAI.Fused.W0144
import OAI.Fused.W0150
import OAI.Fused.W0120
import OAI.Fused.W0126
import OAI.Fused.W0069
import OAI.Fused.W0081
import OAI.Fused.W0039
import OAI.Fused.W0145
import OAI.Fused.W0050

-- SOURCE OAI.Computability.BorderVNP.DiagonalEmittedPrefixOwner
section
/-! # The complete sparse owner table on the original native prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open CellDispatch FiniteEvaluator DiagonalTallyCellReports SignedPrep TeamContraction
open VPVNP.BurstRAM BorderVNP.Cube ScheduleClock SignedTaskArena FragmentRows CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

variable {T n w : ℕ} (a : SignedTaskArena.Layout)
    (id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ)
    (U : Fin (T+1) → PinStart SparseExterior.driver n w) {u : Fin (T+1)} (p : (U u).Prefix id)
    {qin qgu qg team offsets ctl live ports bundles bound : ℕ} {Site : Type}
    (home : Fin bundles → Fin a.cube.cells) (headers : Fin bundles → Packing.BottomReports.BundleHeader)
    {l : ReportLayout} {cursor : ReportCursor} {cs : List (ReportCell l)}
local notation3 (prettyPrint := false) "pub" => (U u).pub
local notation3 (prettyPrint := false) "mac" => CompactMachine.install SparseExterior.driver n (U u).routines
local notation3 (prettyPrint := false) "V" => visits id U p
local notation3 (prettyPrint := false) "s" => (V).reports.val.2.1
local notation3 (prettyPrint := false) "m" => (V).reports.val.2.2
local notation3 (prettyPrint := false) "mem" => readings m
local notation3 (prettyPrint := false) "head" => readings pub 0
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame head mem
local notation3 (prettyPrint := false) "R" => a.controlRows team head offsets ctl live ports
local notation3 (prettyPrint := false) "parts" => (argumentVisitsEquiv pub mac s m).symm (V).arguments

/-- Keep the real sparse task source fixed while transporting all its owners through the native
argument return of this very prefix. -/
theorem ownerTable_at_prefix {who : Fin a.cube.cells → Fin (T+1)} (axis : Fin (a.cube.n+1))
    (room : a.OpenRoom head offsets ctl live ports bundles (2^bound) w)
    (position : OpenSuffix.Placement (a.openInputs team head offsets ctl live ports bundles bound home headers)
      a.cube a.before head (readings (V).owned.val.2.2))
    (ready : OpenSuffix.Ready (a.openInputs team head offsets ctl live ports bundles bound home headers) head
      (readings (V).owned.val.2.2) w)
    {description : ℕ} (seed : PreparedReportInput pub (V).controls.val.2.2 cs cursor description)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter head ctl axis) l cs cursor)
    {fit : (f).Fits w mem} {cells : a.fragments.cells=(f).cells}
    (e : SparseEmission a f m fit cells) (ptr : mem (head+92)=ctl) (banked : e.output=(parts).1.val.2.2)
    (placed : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (native : SparseSource id U p) (produced : ProducedRoster a (R) (readings e.output) placed geom extra native.source)
    (source : ∀ c : Fin a.cube.cells, readings (V).owned.val.2.2 (a.cube.hostDirectory+2*c.val)=(who c).val) :
    OwnerTable pub p.2.val.2.2 ⟨team,a.before.limit,a.cube.cells⟩ (PositiveTeam.ownerWord who) := by
  have table := (V).ownerTable_after_emission a home headers who axis room position ready seed alloc e ptr source
    placed geom extra banked native.source produced
  simpa only [visits,Equiv.apply_symm_apply] using table

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedPrefixReceipt
section
/-! # Acquire the selected sparse input and its owner table from the same patch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open CellDispatch FiniteEvaluator DiagonalTallyCellReports SignedPrep TeamContraction
open VPVNP.BurstRAM BorderVNP.Cube ScheduleClock SignedTaskArena FragmentRows CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

variable {T n w : ℕ} (a : SignedTaskArena.Layout)
    (id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ)
    (U : Fin (T+1) → PinStart SparseExterior.driver n w) {u : Fin (T+1)} (p : (U u).Prefix id)
    {qin qgu qg team offsets ctl live ports bundles bound : ℕ} {Site : Type}
    (home : Fin bundles → Fin a.cube.cells) (headers : Fin bundles → Packing.BottomReports.BundleHeader)
    {l : ReportLayout} {cursor : ReportCursor} {cs : List (ReportCell l)}
local notation3 (prettyPrint := false) "pub" => (U u).pub
local notation3 (prettyPrint := false) "mac" => CompactMachine.install SparseExterior.driver n (U u).routines
local notation3 (prettyPrint := false) "V" => visits id U p
local notation3 (prettyPrint := false) "s" => (V).reports.val.2.1
local notation3 (prettyPrint := false) "m" => (V).reports.val.2.2
local notation3 (prettyPrint := false) "mem" => readings m
local notation3 (prettyPrint := false) "head" => readings pub 0
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame head mem
local notation3 (prettyPrint := false) "R" => a.controlRows team head offsets ctl live ports
local notation3 (prettyPrint := false) "parts" => (argumentVisitsEquiv pub mac s m).symm (V).arguments


open CellMacro.Generator CompactMachine

/-- Acquire one native sparse input with its true owner column and the returned
logical values. The packet and its retained placement have exactly the same
compiler witness in the result as on the original native prefix. -/
theorem issuedPrefixReceipt {who : Fin a.cube.cells → Fin (T+1)} (axis : Fin (a.cube.n+1))
    (room : a.OpenRoom head offsets ctl live ports bundles (2^bound) w)
    (position : OpenSuffix.Placement (a.openInputs team head offsets ctl live ports bundles bound home headers)
      a.cube a.before head (readings (V).owned.val.2.2))
    (ready : OpenSuffix.Ready (a.openInputs team head offsets ctl live ports bundles bound home headers) head
      (readings (V).owned.val.2.2) w)
    {description : ℕ} (seed : PreparedReportInput pub (V).controls.val.2.2 cs cursor description)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter head ctl axis) l cs cursor)
    {fit : (f).Fits w mem} {cells : a.fragments.cells=(f).cells}
    (e : SparseEmission a f m fit cells) (ptr : mem (head+92)=ctl) (banked : e.output=(parts).1.val.2.2)

    {data : ℕ → ℕ → Bool}
    (rows : (i : Fin ((R).toLayout.before (readings e.output) a.cube.cells)) → SparseCell a f m data i.val)
    (source : ∀ c : Fin a.cube.cells, readings (V).owned.val.2.2 (a.cube.hostDirectory+2*c.val)=(who c).val)
    {I : Type} (index : I → ℕ) (want : I → CellInput)
    (saved : (patch : SparsePatch (w:=w) Site (R) (readings e.output)) →
      SparseEmission.NativeInputAt id U p e patch rows description → Prop)
    (packet : ∃ patch, ∃ launch : SparseEmission.NativeInputAt id U p e patch rows description,
      saved patch launch ∧ ∀ i, launch.native.logicalAt (index i)=want i) :
    ∃ native : SparseSource id U p,
      OwnerTable pub p.2.val.2.2 ⟨team,a.before.limit,a.cube.cells⟩ (PositiveTeam.ownerWord who) ∧
      (∀ i, native.logicalAt (index i)=want i) ∧
      Nonempty {evidence : (patch : SparsePatch (w:=w) Site (R) (readings e.output)) ×
        SparseEmission.NativeInputAt id U p e patch rows description //
        evidence.2.native=native ∧ saved evidence.1 evidence.2} := by
  obtain ⟨patch,launch,geometry,exactCell⟩ := packet
  refine ⟨launch.native,?_,exactCell,⟨⟨⟨patch,launch⟩,rfl,geometry⟩⟩⟩
  exact ownerTable_at_prefix a id U p home headers axis room position ready seed alloc e ptr banked
    patch.placed patch.geometry patch.extra launch.native launch.roster source

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOwnedReportOutput
section
/-! # Native sparse source and its held placement on one returned report prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open CellDispatch SignedPrep TeamContraction VPVNP.BurstRAM BorderVNP.Cube ScheduleClock SignedTaskArena
open FragmentRows CellSparse CellSparse.Packet CellSparse.Packet.Source SparseExterior TypedTaskBuilder
open CompactMachine CellMacro.Generator

variable {T n w : ℕ} (a : SignedTaskArena.Layout)
    (id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ)
    (U : Fin (T+1) → PinStart SparseExterior.driver n w) {u : Fin (T+1)} (p : (U u).Prefix id)
    {team offsets ctl live ports description : ℕ} {Site I : Type}

local notation3 (prettyPrint := false) "ram" => (visits id U p).reports.val.2.2
local notation3 (prettyPrint := false) "head" => readings (U u).pub 0
local notation3 (prettyPrint := false) "fragment" => FragmentRows.Layout.fromFrame head (readings ram)
local notation3 (prettyPrint := false) "scan" => a.controlRows team head offsets ctl live ports

/-- One native call source retains both the original owner directory and
the exact emitted sparse packet used to read every requested logical value. -/
abbrev OwnedPrefixOutput (who : Fin a.cube.cells → Fin (T+1))
    {fit : (fragment).Fits w (readings ram)} {cells : a.fragments.cells=(fragment).cells}
    (e : SparseEmission a fragment ram fit cells) {data : ℕ → ℕ → Bool}
    (rows : (i : Fin ((scan).toLayout.before (readings e.output) a.cube.cells)) →
      SparseCell a fragment ram data i.val)
    (index : I → ℕ) (want : I → CellInput)
    (saved : (patch : SparsePatch (w:=w) Site (scan) (readings e.output)) →
      SparseEmission.NativeInputAt id U p e patch rows description → Prop) : Prop :=
  ∃ native : SparseSource id U p,
    OwnerTable (U u).pub p.2.val.2.2 ⟨team,a.before.limit,a.cube.cells⟩ (PositiveTeam.ownerWord who) ∧
    (∀ i, native.logicalAt (index i)=want i) ∧
    Nonempty {witness : (patch : SparsePatch (w:=w) Site (scan) (readings e.output)) ×
      SparseEmission.NativeInputAt id U p e patch rows description //
      witness.2.native=native ∧ saved witness.1 witness.2}

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedPreparedPlacements
section
/-! # The signed placement table before the actual typed-task builder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock
open CellSparse CellSparse.Packet CellSparse.Packet.Source SiteWords CellPacket CellPacket.Supplement
open FragmentRows SignedTaskArena DiagonalTallyCellReports DiagonalTallyAllocation

variable {w n p d H description frame ctl offsets : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout}
    {O E : Type} (G : SiteWords.Directory (Fin n) O (a.cube.cells+1)) (ptr : O → E)
    (base : ℕ → ℕ) (slot : O → ℕ) (fs : O → List Factor) (l : CellControlRows.Layout) (raw : ℕ → ℕ)
set_option quotPrecheck false
local notation "top" => descriptorBank (ctl+37) p
local notation "pubRoom" => a.cube.cells+1+G.words.length+(a.cube.cells+1)≤2^p
local notation "descRoom" => a.cube.cells+1+(Schema.coords (G.referenceRows ptr).length).length+(a.cube.cells+1)≤2^d

/-- Use the runtime receiving-bank words and exactly the same scratch and burst
pointers as the native task builder. Every geometric source address comes from
the literal start marker returned by the public emitter. -/
noncomputable def signedPlaces (hf : pubRoom) (hs : descRoom) : Fin (a.cube.cells+1) → Placed O :=
  atRanges (dest:=ctl+37) (H:=H) G ptr hf hs base slot fs
    (fun c => raw (l.banks+2*c.val+1)) (fun c => l.scratch+l.scratchStride*c.val)
    (fun c => l.bursts+l.burstStride*c.val) (fun c => denseReportBits l.toLayout raw c.val)

variable {pub : Arg → Word w} {m : Memory w} {s : RoutingISA.Bank w} {mac : TeamOpcode.Macros w 8}
    {banks : CellBanks.Layout} {rl : ReportLayout} {reports : List (ReportCell rl)} {q : ReportCursor}

/-- A single returning public packet fixes the task metadata for every real
cell and its spare. The rank, original dense extent, descriptor address,
public count words, and literal post-report RAM are all for the same cell. -/
theorem Published.signed_prepared_placements {args : E → ℕ} (out : Published G p d (ctl+37) H ptr args base)
    (addresses : ∀ i, args (ptr i)=slot i) (alloc : ReportAllocation a.before a.after banks rl reports q)
    (seed : PreparedReportInput pub m reports q description) (r : Returns prepareCellReports pub mac s m)
    {fit : f.Fits w (readings r.val.2.2)} {cells : a.fragments.cells=f.cells} (e : SparseEmission a f r.val.2.2 fit cells)
    (place : a.SparsePlacement frame ctl) (gp : SparseGeometry a f offsets ctl)
    (fromControls : ∀ z, ctl+37≤z → z<a.cube.header.header → readings m z=base z)
    (physical : banks.bankStart=a.cube.cellBank) (frameEq : rl.frame=frame)
    (sorted : l.sorted=top) (padded : l.padded=2^d)
    (stops : l.stops=a.cube.cells+1+(Schema.coords (G.referenceRows ptr).length).length)
    (tableRoom : top+2*(2^d)≤a.cube.header.header)
    (ranks : ∀ i : Fin (2^d), base (top+(2^d+i.val))<2^d) :
    ∃ hf : pubRoom, ∃ hs : descRoom,
    let src := readings e.output
    let places := signedPlaces (ctl:=ctl) (H:=H) G ptr base slot fs l src hf hs
    TypedBatch.SourceShape places G ∧
    ∀ c : Fin a.cube.cells, let row := places c.castSucc
      let geom := row.publicBase+((prefixParts row).flatMap Part.publicBuffer).length
      let stop := top+base (top+(2^d+(Markers.stop hs c.castSucc).val))
      src (l.sorted+l.padded+(l.stops+c.val))-src (l.sorted+l.padded+c.val)-1=3*(row.parts.length+3) ∧
        src (l.offsets+2*l.cables+c.val)+src (l.tails+c.val)=row.external.length ∧
        l.sorted+src (l.sorted+l.padded+c.val)+1=row.descriptorBase ∧
        CellMemory row geom stop (readings r.val.2.2) ∧
        (ctl+37≤row.descriptorBase ∧ stop≤a.cube.header.header) ∧
        (ctl+37≤row.publicBase ∧ geom≤a.cube.header.header) ∧
        (ctl+37≤geom ∧ geom+(fieldList record row.rows++fieldList vector row.reports).length≤a.cube.header.header) := by
  let src := readings e.output
  let ext := fun c : Fin (a.cube.cells+1) => src (l.banks+2*c.val+1)
  let scratch := fun c : Fin (a.cube.cells+1) => l.scratch+l.scratchStride*c.val
  let burst := fun c : Fin (a.cube.cells+1) => l.bursts+l.burstStride*c.val
  let bytes := fun c : Fin (a.cube.cells+1) => denseReportBits l.toLayout src c.val
  obtain ⟨hf,hs,shape,original⟩ := out.places G ptr base slot fs ext scratch burst bytes addresses
  refine ⟨hf,hs,shape,?_⟩
  intro c row geom stop
  have loBank : ctl+37≤top := Nat.le_add_right ..
  have rankKept (i : Fin (2^d)) : src (top+(2^d+i.val))=base (top+(2^d+i.val)) :=
    signed_geometry_on_fragment alloc seed r e place gp base fromControls physical frameEq _ (by omega) (by have := i.isLt; omega)
  have spans := (atRanges_produced_memory (dest:=ctl+37) (hdr:=H) G ptr hf hs base slot fs ext scratch burst bytes
    l src sorted padded stops rankKept original).1 c.castSucc
  have marker : l.sorted+src (l.sorted+l.padded+c.val)+1=row.descriptorBase := by
    have load := rankKept (Markers.start hs c.castSucc)
    change l.sorted+src (l.sorted+l.padded+c.val)+1=top+base (top+(2^d+c.val))+1
    rw [sorted,padded,Nat.add_assoc top (2^d) c.val]
    exact congrArg (fun v => top+v+1) load
  have lower₁ : ctl+37≤row.descriptorBase := by
    change ctl+37≤top+base (top+(2^d+c.val))+1
    omega
  have upper₁ : stop≤a.cube.header.header := by
    have hi := ranks (Markers.stop hs c.castSucc)
    dsimp only [stop]
    omega
  have lower₂ : ctl+37≤row.publicBase := by
    change ctl+37≤(ctl+37)+base ((ctl+37)+(2^p+c.val))+1
    omega
  obtain ⟨_,_,_,ending,_⟩ := out.ordinary_region place.beforeControl c
  have total : row.publicBase+(row.parts.flatMap Part.publicBuffer).length≤top := ending
  have countWord : geom+(fieldList record row.rows++fieldList vector row.reports).length≤top := by
    change row.publicBase+((prefixParts row).flatMap Part.publicBuffer).length+_ ≤ _
    have parts : row.parts = prefixParts row ++ [.publicWords (fieldList record row.rows++fieldList vector row.reports)] := by
      simp [Placed.parts,plan,prefixParts]
    simpa only [parts,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,Part.publicBuffer,
      List.length_append,Nat.add_assoc] using total
  have lower₃ : ctl+37≤geom := lower₂.trans (Nat.le_add_right ..)
  have upper₃ : geom+(fieldList record row.rows++fieldList vector row.reports).length≤a.cube.header.header := by omega
  have wordHi : geom≤a.cube.header.header := by omega
  have startImage := (original c.castSucc).at_checkpoint (lo:=ctl+37) (hi:=a.cube.header.header)
    ⟨lower₁,upper₁⟩ ⟨lower₂,wordHi⟩ ⟨lower₃,upper₃⟩ fromControls
  have safe : rl.frame+35<ctl+37 := by rw [frameEq]; have := place.beforeControl; omega
  have keep := startImage.report_return alloc seed r (lo:=ctl+37) (hi:=a.cube.header.header)
    ⟨safe,physical ▸ a.open_table_order.1⟩ ⟨lower₁,upper₁⟩ ⟨lower₂,wordHi⟩ ⟨lower₃,upper₃⟩
  exact ⟨spans,(denseReportBits_length l.toLayout _ _).symm,marker,keep,⟨lower₁,upper₁⟩,⟨lower₂,wordHi⟩,lower₃,upper₃⟩

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedPhysicalMergeTable
section
/-! # The physical row fields on the published signed task table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock
open CellSparse CellSparse.Packet CellSparse.Packet.Source SiteWords CellPacket CellPacket.Supplement
open CellPacket.Supplement.Batch TypedTaskBuilder FragmentRows SignedTaskArena DiagonalTallyCellReports DiagonalTallyAllocation

variable {w n p d H description frame ctl offsets : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout}
    {O E : Type} (G : SiteWords.Directory (Fin n) O (a.cube.cells+1)) (ptr : O → E)
    (base : ℕ → ℕ) (slot : O → ℕ) (fs : O → List Factor)
set_option quotPrecheck false
local notation "top" => descriptorBank (ctl+37) p
local notation "pubRoom" => a.cube.cells+1+G.words.length+(a.cube.cells+1)≤2^p
local notation "descRoom" => a.cube.cells+1+(Schema.coords (G.referenceRows ptr).length).length+(a.cube.cells+1)≤2^d

variable {team live ports : ℕ} {source : ℕ → ℕ}
local notation "R" => a.controlRows team frame offsets ctl live ports

variable {pub : Arg → Word w} {m : Memory w} {s : RoutingISA.Bank w} {mac : TeamOpcode.Macros w 8}
    {banks : CellBanks.Layout} {rl : ReportLayout} {reports : List (ReportCell rl)} {q : ReportCursor}

open private prefix_original from OAI.Fused.W0120

/-- On the single published geometry, choose every before-patch placement
and actual supplemental row. Any native task return for this table obtains
the actual row fields, original private bytes, report counters, and installed
metadata required by the sparse call launcher. -/
theorem Published.signed_merge_table {args : E → ℕ} (out : Published G p d (ctl+37) H ptr args base)
    (addresses : ∀ i, args (ptr i)=slot i) (alloc : ReportAllocation a.before a.after banks rl reports q)
    (seed : PreparedReportInput pub m reports q description) (r : Returns prepareCellReports pub mac s m)
    {fit : f.Fits w (readings r.val.2.2)} {cells : a.fragments.cells=f.cells} (e : SparseEmission a f r.val.2.2 fit cells)
    (place : a.SparsePlacement frame ctl) (gp : SparseGeometry a f offsets ctl)
    (fromControls : ∀ z, ctl+37≤z → z<a.cube.header.header → readings m z=base z)
    (physical : banks.bankStart=a.cube.cellBank) (frameEq : rl.frame=frame)
    (sorted : (R).sorted=top) (padded : (R).padded=2^d)
    (stops : (R).stops=a.cube.cells+1+(Schema.coords (G.referenceRows ptr).length).length)
    (tableRoom : top+2*(2^d)≤a.cube.header.header)
    (ranks : ∀ i : Fin (2^d), base (top+(2^d+i.val))<2^d)
    (controls : (R).Room w) (image : readings m=(R).published source) (fitBefore : a.before.limit<2^w)
    (order : (R).before (readings e.output) (R).cells=reports.length)
    (ordinal : ∀ j : Fin reports.length, reports[j].number=globalCell (R).toLayout (readings e.output) j.val)
    (numeric : ∀ u, a.cube.cellBank≤ slot u ∧ slot u+description≤a.cube.stop)
    (body : ∀ u, H+(boxBody (fs u)).length≤description) (widths : ∀ u, (boxBody (fs u)).length<2^H)
    (reportsAt : ∀ c : Fin a.cube.cells, ∃ b, G.reports c.castSucc=countFields b a.before.bound.gadgets a.before.bound.countWidth)
    (bodiesAt : ∀ c : Fin a.cube.cells, (R).owner (readings e.output) c.val=(R).team →
      ∀ u, Sum.inr u∈G.cellBoxes c.castSucc →
      Delivered (description:=description) (readings r.val.2.2) (slot u) H (fs u)) :
    ∃ hf : pubRoom, ∃ hs : descRoom,
    let raw := readings e.output
    let pl := signedPlaces (ctl:=ctl) (H:=H) G ptr base slot fs (R) raw hf hs
    let p := Terminal.placeAt pl
    let geometry := fun c => (p c).publicBase+((prefixParts (p c)).flatMap Part.publicBuffer).length
    let extra := seedExtras reports q
    TypedBatch.SourceShape pl G ∧
    (∀ c < (R).cells, raw ((R).sorted+(R).padded+((R).stops+c))-raw ((R).sorted+(R).padded+c)-1=3*((p c).parts.length+3)) ∧
    (∀ c < (R).cells, (p c).publicBase+((p c).parts.flatMap Part.publicBuffer).length≤(R).sorted) ∧
    (∀ c < (R).cells, ∀ u, Sum.inr u∈(p c).boxes → (R).sorted+(R).padded≤(p c).slot u ∧
      (p c).slot u+description≤a.fragments.external ∧ (p c).headerWidth+(boxBody ((p c).factors u)).length≤description) ∧
    (∀ c < (R).cells, ((extra c).flatMap record).length≤(R).stride) ∧
    ∀ patch : SparsePatch (w:=w) O (R) raw, patch.placed=p → patch.geometry=geometry → patch.extra=extra →
      ∀ i < (R).before raw (R).cells,
        MergeFields (produced (R) raw patch.placed patch.geometry patch.extra i) (R).tasks (R).four i patch.built := by
  obtain ⟨hf,hs,shape,all⟩ := out.signed_prepared_placements G ptr base slot fs (R) addresses alloc seed r e place gp
    fromControls physical frameEq sorted padded stops tableRoom ranks
  refine ⟨hf,hs,?_⟩
  intro raw pl p geometry extra
  have same (c : Fin a.cube.cells) : p c.val=pl c.castSucc :=
    congrArg pl (Fin.ext (Nat.min_eq_left c.isLt.le))
  have bound := a.sparse_order place.cells
  have fragmentEnd : a.fragments.start≤a.fragments.external := by
    unfold FragmentArena.Layout.external FragmentArena.Layout.cursors
      FragmentArena.Layout.triples FragmentArena.Layout.pairs FragmentArena.Layout.quads
    omega
  refine ⟨shape,?_,?_,?_,?_,?_⟩
  · intro c hc
    let pos : Fin a.cube.cells := ⟨c,hc⟩
    rw [show p c=pl pos.castSucc from same pos]
    exact (all pos).1
  · intro c hc
    let pos : Fin a.cube.cells := ⟨c,hc⟩
    obtain ⟨_,_,_,hi,_⟩ := out.ordinary_region place.beforeControl pos
    rw [show p c=pl pos.castSucc from same pos,sorted]
    exact hi
  · intro c hc u _
    let pos : Fin a.cube.cells := ⟨c,hc⟩
    rw [show p c=pl pos.castSucc from same pos]
    change _≤ slot u ∧ slot u+description≤a.fragments.external ∧ H+(boxBody (fs u)).length≤description
    exact ⟨place.sortedBank.trans (numeric u).1,(numeric u).2.trans (bound.2.1.trans fragmentEnd),body u⟩
  · intro c _
    change ((seedExtras reports q c).flatMap record).length≤a.before.bound.supplementStride
    by_cases h : ∃ j : Fin reports.length, reports[j].number=c
    · obtain ⟨j,atCell⟩ := h
      rw [←atCell,alloc.seedExtras_owned,binding_words]
      exact alloc.supplements reports[j] (List.getElem_mem j.isLt)
    · rw [seedExtras,dite_eq_right h]
      simp
  · intro patch placed geom extras i hi
    let j : Fin reports.length := ⟨i,hi.trans_eq order⟩
    let c := globalCell (R).toLayout raw i
    let pos : Fin a.cube.cells := ⟨c,(global_spec (R).toLayout raw hi).1⟩
    have eqj : reports[j].number=c := ordinal j
    obtain ⟨_,extent,marker,cell,descriptorBounds,wordBounds,geometryBounds⟩ := all pos
    have chosen : patch.placed c=pl pos.castSucc := (congrFun placed c).trans (same pos)
    have rowG : patch.geometry c=(pl pos.castSucc).publicBase+((prefixParts (pl pos.castSucc)).flatMap Part.publicBuffer).length := by
      rw [geom]
      change (p c).publicBase+((prefixParts (p c)).flatMap Part.publicBuffer).length=_
      rw [same pos]
    have launch := signed_participant_merge alloc seed r e patch controls image physical frameEq place gp fitBefore j hi
      (top+base (top+(2^d+(Markers.stop hs pos.castSucc).val))) eqj
    change _ = (patch.placed c).external.length → _ at launch
    apply launch
    · rw [chosen]; exact extent
    · rw [chosen]; exact marker
    · change CellMemory (patch.placed c) (patch.geometry c) _ _
      rw [chosen,rowG]; exact cell
    · rw [chosen]; exact descriptorBounds
    · rw [chosen]; exact wordBounds
    · change ctl+37≤patch.geometry c ∧ patch.geometry c+(fieldList record (patch.placed c).rows++fieldList vector (patch.placed c).reports).length≤_
      rw [chosen,rowG]; exact geometryBounds
    · intro u present
      change Part.original u∈prefixParts (patch.placed c) at present
      rw [chosen] at present
      obtain ⟨box,inBox,pick⟩ := List.mem_filterMap.mp ((prefix_original _ _).mp present)
      have rightBox : Sum.inr u∈(pl pos.castSucc).boxes := by
        cases box with
        | inl v => contradiction
        | inr v => exact (Option.some.inj pick) ▸ inBox
      change Delivered (description:=description) _ ((patch.placed c).slot u) (patch.placed c).headerWidth ((patch.placed c).factors u)
      rw [chosen]
      exact bodiesAt pos (global_spec (R).toLayout raw hi).2.1 u rightBox
    · intro u _
      change a.cube.cellBank≤(patch.placed c).slot u ∧ (patch.placed c).slot u+description≤_
      rw [chosen]
      exact ⟨(numeric u).1,(numeric u).2.trans bound.2.1⟩
    · intro u
      change (patch.placed c).headerWidth+(boxBody ((patch.placed c).factors u)).length≤description
      rw [chosen]
      exact body u
    · intro u
      change (boxBody ((patch.placed c).factors u)).length<2^(patch.placed c).headerWidth
      rw [chosen]
      exact widths u
    · change patch.extra c=_
      rw [extras,←eqj]
      exact alloc.seedExtras_owned j
    · change ∃ b, (patch.placed c).reports=_
      rw [chosen]
      exact reportsAt pos

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedPhysicalReachedCells
section
/-! # Actual reached signed cells from the selected geometric row table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock
open CellSparse CellSparse.Packet CellSparse.Packet.Source SiteWords CellPacket CellPacket.Supplement
open CellPacket.Supplement.Batch TypedTaskBuilder FragmentRows SignedTaskArena DiagonalTallyCellReports DiagonalTallyAllocation

variable {w n p d H description frame ctl offsets : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout}
    {O E : Type} (G : SiteWords.Directory (Fin n) O (a.cube.cells+1)) (ptr : O → E)
    (base : ℕ → ℕ) (slot : O → ℕ) (fs : O → List Factor)
set_option quotPrecheck false
local notation "top" => descriptorBank (ctl+37) p
local notation "pubRoom" => a.cube.cells+1+G.words.length+(a.cube.cells+1)≤2^p
local notation "descRoom" => a.cube.cells+1+(Schema.coords (G.referenceRows ptr).length).length+(a.cube.cells+1)≤2^d

variable {team live ports : ℕ} {source : ℕ → ℕ}
local notation "R" => a.controlRows team frame offsets ctl live ports

variable {pub : Arg → Word w} {m : Memory w} {s : RoutingISA.Bank w} {mac : TeamOpcode.Macros w 8}
    {banks : CellBanks.Layout} {rl : ReportLayout} {reports : List (ReportCell rl)} {q : ReportCursor}

open BorderVNP.RoutingISA.SparseExterior

set_option maxHeartbeats 1400000 in
/-- Construct the sparse patch on the precise task image supplied by the native
builder. The verified placement, original bodies, actual record stream and the
scheduled private quota then describe the same compact row in both directions
of the signed report correspondence. -/
theorem Published.signed_reached_cells {args : E → ℕ} (out : Published G p d (ctl+37) H ptr args base)
    (addresses : ∀ i, args (ptr i)=slot i) (alloc : ReportAllocation a.before a.after banks rl reports q)
    (seed : PreparedReportInput pub m reports q description) (r : Returns prepareCellReports pub mac s m)
    {fit : f.Fits w (readings r.val.2.2)} {cells : a.fragments.cells=f.cells} (e : SparseEmission a f r.val.2.2 fit cells)
    (place : a.SparsePlacement frame ctl) (gp : SparseGeometry a f offsets ctl)
    (fromControls : ∀ z, ctl+37≤z → z<a.cube.header.header → readings m z=base z)
    (physical : banks.bankStart=a.cube.cellBank) (frameEq : rl.frame=frame)
    (sorted : (R).sorted=top) (padded : (R).padded=2^d)
    (stops : (R).stops=a.cube.cells+1+(Schema.coords (G.referenceRows ptr).length).length)
    (tableRoom : top+2*(2^d)≤a.cube.header.header)
    (ranks : ∀ i : Fin (2^d), base (top+(2^d+i.val))<2^d)
    (controls : (R).Room w) (image : readings m=(R).published source) (fitBefore : a.before.limit<2^w)
    (order : (R).before (readings e.output) (R).cells=reports.length)
    (ordinal : ∀ j : Fin reports.length, reports[j].number=globalCell (R).toLayout (readings e.output) j.val)
    (numeric : ∀ u, a.cube.cellBank≤ slot u ∧ slot u+description≤a.cube.stop)
    (body : ∀ u, H+(boxBody (fs u)).length≤description) (widths : ∀ u, (boxBody (fs u)).length<2^H)
    (reportsAt : ∀ c : Fin a.cube.cells, ∃ b, G.reports c.castSucc=countFields b a.before.bound.gadgets a.before.bound.countWidth)
    (bodiesAt : ∀ c : Fin a.cube.cells, (R).owner (readings e.output) c.val=(R).team →
      ∀ u, Sum.inr u∈G.cellBoxes c.castSucc →
      Delivered (description:=description) (readings r.val.2.2) (slot u) H (fs u))
    {length : ℕ} (hn : 1≤length) (hw : 0<w) (hW : w≤length)
    (scratch : SignedTaskArena.scratchWindow length≤a.p.scratchStride)
    (burst : SignedTaskArena.burstWindow length≤a.p.burstStride)
    (rank : ∀ c c' : Fin a.cube.cells, c<c' →
      readings e.output ((R).sorted+(R).padded+((R).stops+c.val)) < readings e.output ((R).sorted+(R).padded+c'.val)) :
    ∃ hf : pubRoom, ∃ hs : descRoom,
    let raw := readings e.output
    let pl := signedPlaces (ctl:=ctl) (H:=H) G ptr base slot fs (R) raw hf hs
    let p := Terminal.placeAt pl
    let geometry := fun c => (p c).publicBase+((prefixParts (p c)).flatMap Part.publicBuffer).length
    let extra := seedExtras reports q
    TypedBatch.SourceShape pl G ∧
    ∀ (next : Memory w), readings next=(R).toLayout.published raw → (R).toLayout.Room raw w →
      ∃ patch : SparsePatch (w:=w) O (R) raw, patch.built=next ∧ patch.placed=p ∧
        patch.geometry=geometry ∧ patch.extra=extra ∧
      ∀ (data : ℕ → ℕ → Bool) (rows : (i : Fin ((R).before raw (R).cells)) → SparseCell a f r.val.2.2 data i.val),
      (∀ i, (rows i).number.val=globalCell (R).toLayout raw i.val) →
      let field := fun c => (SparseEmission.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl)
        (live:=live) (ports:=ports) e rows c).field
      (∀ c < (R).cells, (R).owner raw c=(R).team →
        let logical := SparseExterior.logicalCell (p c) (extra c) (field c)
        (CompactFrame.pack w (Packet.input logical.directory logical.privateWires (field c).bytes)).length≤TeamScales.width length (1/2) ∧
        logical.directory.ProfileWidths ∧ SparseExterior.clock w logical.directory logical.privateWires (field c)≤length^25) →
      ReachedReportCells (n:=length) e patch rows description := by
  obtain ⟨hf,hs,shape,span,pubEnd,orig,supp,merged⟩ := out.signed_merge_table G ptr base slot fs addresses alloc seed r e
    place gp fromControls physical frameEq sorted padded stops tableRoom ranks controls image fitBefore order ordinal
    numeric body widths reportsAt bodiesAt
  refine ⟨hf,hs,?_⟩
  intro raw pl p geometry extra
  refine ⟨shape,?_⟩
  intro next built taskRoom
  let patch : SparsePatch (w:=w) O (R) raw := ⟨next,p,geometry,extra,taskRoom,built,span⟩
  refine ⟨patch,rfl,rfl,rfl,rfl,?_⟩
  intro data rows rowOrder field paid
  let os := SparseEmission.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl)
    (live:=live) (ports:=ports) e rows
  have budget := produced_call_windows a (R) raw patch.placed patch.geometry patch.extra os hn hw hW scratch burst
    (fun c hc owned => (paid c hc owned).1)
  exact ⟨rowOrder,rank,pubEnd,fun _ _ => rfl,orig,supp,merged patch rfl rfl rfl,budget,paid⟩

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedSourceGeometry
section
/-! # The actual history geometry fields of the issued signed argument -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open VPVNP.BurstRAM RoutingISA CellPacket SignedTaskArena CellSparse Packet Source
open Packing.Inherited FrozenTape SiteWords LiveWords DiagonalTallyCellReports

variable {aSlots cap d t wp wd hdr ctrl : ℕ} {R B U V E Z : Type}
    {a : SignedTaskArena.Layout} (dir : Packing.Directory.Layout)
    (S : FrozenTape.Schema R B) (L : FrozenTape.Schema U V) (entry : Fin dir.entries ↪ Fin aSlots)
    (known : Fin aSlots → List (List Factor)) (sh : ∀ i, (S.tags i).length≤cap) (lh : ∀ i, (L.tags i).length≤cap)
    (priv : Fin (a.cube.cells+1) → E) (rep : Fin (a.cube.cells+1) → List (List E)) (arg : E → ℕ)
    (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin aSlots → Fin a.cube.cells)
    (off box : Fin aSlots → ℕ) (ptr : Fin dir.entries → Z) (base : ℕ → ℕ) (slot : Fin dir.entries → ℕ)
    (body : Fin dir.entries → List Factor) (rows : CellControlRows.Layout) (raw : ℕ → ℕ)
set_option quotPrecheck false
local notation3 (prettyPrint := false) "G" => directory S L (originalBoxes entry known) sh lh priv rep arg x y cells off box
local notation3 (prettyPrint := false) "template₀" => template S L (originalBoxes entry known) sh lh priv rep
local notation3 (prettyPrint := false) "site" => cellOf S L x y cells
local notation3 (prettyPrint := false) "fields" => fun i => scalarArgs (cap:=cap) S L x y off box ((roster aSlots S L).get i)
local notation3 (prettyPrint := false) "pubRoom" => (a.cube.cells+1)+(G).words.length+(a.cube.cells+1)≤2^wp
local notation3 (prettyPrint := false) "descRoom" => (a.cube.cells+1)+(Schema.coords ((G).referenceRows ptr).length).length+(a.cube.cells+1)≤2^wd

set_option maxHeartbeats 950000 in
/-- The frozen history's physically placed outputs supply all public template
and hidden ordinal fields of the pre-call. The spare cell participates in the
sort, while the finite gadget count and each private box pointer are read on
the genuine submitted real cell. -/
theorem issuedSourceGeometry (hf : pubRoom) (hs : descRoom) (physical : ℕ → Placed (Fin dir.entries))
    (moved : physical=Terminal.placeAt (signedPlaces (a:=a) (ctl:=ctrl) (H:=hdr) G ptr base slot body rows raw hf hs))
    (pp : ℕ → ℕ × ℕ) (sent : ∀ j, (pp j.val).1=(cells (entry j)).val)
    (chart : ReportLayout) (count : ∀ c : Fin a.cube.cells, ∃ b, (G).reports c.castSucc=countFields b chart.gadgets chart.countWidth)
    (fits : ∀ j, hdr+(boxBody (body j)).length≤dir.description) :
    Nonempty (dir.OriginalBoxRows pp (fun c : Fin a.cube.cells => physical c.val)) ∧
    TypedBatch.SourceFootprint (fun c : Fin (a.cube.cells+1) => physical c.val) ((template₀).directory site arg fields) ∧
    (a.cube.cells+1)+(template₀).atoms.length+(a.cube.cells+1)≤2^wp ∧
    (a.cube.cells+1)+(Schema.coords (template₀).chunkLabels.length).length+(a.cube.cells+1)≤2^wd ∧
    (∀ c : Fin a.cube.cells, (physical c.val).reports.length=chart.gadgets) ∧
    (∀ c : Fin a.cube.cells, ∀ v ∈ (physical c.val).reports, v.length=chart.countWidth) ∧
    (∀ c : ℕ, ∀ j, (physical c).headerWidth+(boxBody ((physical c).factors j)).length≤dir.description) := by
  let pl := signedPlaces (a:=a) (ctl:=ctrl) (H:=hdr) G ptr base slot body rows raw hf hs
  have atSlot (c : Fin (a.cube.cells+1)) : physical c.val=pl c := by
    rw [moved]
    exact congrArg pl (Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ c.isLt)))
  have shape : TypedBatch.SourceShape (fun c : Fin (a.cube.cells+1) => physical c.val) G := by
    rw [show (fun c : Fin (a.cube.cells+1) => physical c.val)=pl from funext atSlot]
    exact ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  let ungrouped := (template₀).directory site arg fields
  have same : (G).words.length=ungrouped.words.length :=
    ungrouped.regroup_wordCapacity (anchor S L x y) rfl (anchored S L x y cells)
  have volume : TypedBatch.SourceFootprint (fun c : Fin (a.cube.cells+1) => physical c.val) ungrouped :=
    ⟨shape.footprint.publicWords.trans same,fun c => congrArg List.length (shape.boxes c)⟩
  have pub : (G).words.length=(template₀).atoms.length := same.trans ((template₀).wordCapacity site arg fields)
  have chunks := directory_chunk_count S L (originalBoxes entry known) sh lh priv rep arg x y cells off box ptr
  have reports (c : Fin a.cube.cells) : (physical c.val).reports=(G).reports c.castSucc := shape.reports c.castSucc
  refine ⟨⟨originalPlacedRows dir pp S L entry known sh lh priv rep arg x y cells off box _
    (fun c => shape.boxes c.castSucc) sent⟩,volume,?_,?_,?_,?_,?_⟩
  · rwa [←pub]
  · rwa [chunks]
  · intro c
    obtain ⟨b,hb⟩ := count c
    rw [reports c,hb,countFields_length]
  · intro c v hv
    obtain ⟨b,hb⟩ := count c
    rw [reports c,hb] at hv
    change v ∈ List.ofFn _ at hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact List.length_ofFn
  · intro c j
    rw [moved]
    exact fits j

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeDispatchReceivingOwners
section
/-! # Original receiving owners on the actual native sparse emitter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyAllocation DiagonalTallyCellReports FiniteEvaluator
open TeamContraction.ProcessorSlots FragmentRows TeamContraction BorderVNP.Cube TypedTaskBuilder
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

/-- The first column of the original directory passes through grouping,
report sampling and emission before the sparse tasks are dispatched. -/
theorem Visits.receivingOwners_at_native_emission (axis : Fin (a.cube.n+1))
    (room : a.OpenRoom head offsets ctl live ports bundles (2^b) w)
    (position : OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2))
    (ready : OpenSuffix.Ready H head (readings V.owned.val.2.2) w)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter head ctl axis) l cs q)
    {fit : (f).Fits w (readings V.reports.val.2.2)} {cells : a.fragments.cells=(f).cells}
    (e : SparseEmission a f V.reports.val.2.2 fit cells) (ptr : readings V.reports.val.2.2 (head+92)=ctl)
    {R : ℕ} {profile initial written : ℕ → ℕ}
    (entry : NativeEntry a.cube head ctl axis R profile initial written)
    (keep : CubeAllocation.HostRetention a.cube head initial written (readings V.owned.val.2.2)) :
    ∀ c : Fin a.cube.cells, (cols).owner (readings e.output) c.val =
      (a.cube.receivingOwner head axis R profile c.val).val := by
  apply V.owners_at_emission a owner header axis room position ready seed alloc e ptr
    (fun j => (a.cube.receivingOwner head axis R profile j).val)
  intro c
  obtain ⟨scheduled,_,image⟩ := entry.image
  have atWord := (image.hostRows c.val c.isLt).1
  have sized := c.isLt
  obtain ⟨_,labels,weights,owners,pair,host,_,_⟩ := a.cube.writer_order
  exact (keep.tables _ (by omega) (by omega)).trans (by simpa only [Nat.mul_comm 2 c.val] using atWord)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenAttachedOperandBounds
section
/-! # Address and record bounds on the attached hosts of the signed terminal emitter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.PhysicalEpochs Diagonal Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar EnrichedOuter TeamScales
open Inherited InheritedBank CellAddresses ExternalSew.FieldExport ExternalSew.GridHosts
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies header Q : ℕ} (plan : SeedPlan S n r d T copies header Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {key : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation3 (prettyPrint := false) "leaf" => plan.frozenLeaf G order position W tag sites edges ports table x
local notation3 (prettyPrint := false) "geometry" => (plan.execute G order position σ).choose.eval x
local notation3 (prettyPrint := false) "seed" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geometry

local notation3 (prettyPrint := false) "M" => plan.compiled.machine
local notation "K₀" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local notation "B₀" => initialMass (D:=D) n r d copies header
local notation "key₀" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation "scale₀" => S.publicProgramFactor^T * B₀
local notation "coeff" => (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
local notation "cap₀" => 15*scale₀
local notation "scalar₀" => max (max (max 2 (max copies K₀)) (coeff*(scale₀+1))) (max 1 cap₀)
local notation "B" => boundaryShape S (d+1) T

variable (seeds : ∀ h, ∀ i : Fin S.rounds,
    ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ) {C : ℕ}
    {R t₁ pins₁ ell inner₁ : ℕ} {Wire : Type}
    (G₁ : Wiring R r t₁ pins₁ ell inner₁ n Wire)
    (count : (fan S)^T*copies=R+1)
    (hp : (fieldSewParams G₁ (Fintype.card (Cube D)) d).Valid)
    (code : (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin C)
    (hm : 0 < m)


local notation3 (prettyPrint := false) "oldPort" => Flat.portRows T (privatePorts S key₀ T)
local notation3 (prettyPrint := false) "rows" => plan.compiled.privateSiteRows key₀ seeds
local notation3 (prettyPrint := false) "old" q => (M).terminalPrivatePrograms rows number leaf seed q
local notation "p₁" => fieldSewParams G₁ axes d
local notation "g₁" => GridHosts.inputBlockWidth r n axes d
local notation3 (prettyPrint := false) "limit" => max cap₀ (B).sites+scalar₀+1

include hm in
/-- Room and validity for the private scalar fields on the address frame's
actual attachment rule. They are expressed on precisely the network, current
cell map, merged edges, grouped ports and local programs used by the frozen
terminal emitter. The output number of a real cell is needed only on
occupied row addresses. -/
theorem frozen_attached_packet_bounds {word gadgets : ℕ}
    (room : limit < 2^word) (counts : cap₀+gadgets*word ≤ 2^word)
    (installed : (leaf).val.pack.layout = (wiredGrid G₁ axes d order position).groupedRepeat
      (fun _ : Fin tiles => GridHosts.inputBlockWidth r n axes d) order copies)
    (q : (packHistory leaf (M).epoch T).Index) (dir : Directory.Layout) (sitePos : 0<(B).sites) :
    let state := ((packHistory leaf (M).epoch T).term q).val
    let before := (flattenPack T state.pack).layout
    let attached := attachedHosts G₁ Fintype.card_pos count before
    let lane := groupedLane G₁ tiles Fintype.card_pos ((fan S)^T) copies count
    let merged := mergedEdges p₁ hp state.rows.edge
    let ports := (finProdFinEquiv : FreeBlock R tiles ≃ Fin ((R+1)*tiles)).toEmbedding
    let net := finalLayout p₁ attached
    let progs := SewnField.sewnPrograms before lane attached.bundle (fun _ : FreeBlock R tiles => g₁)
      (freeLane hp.block (gridRoom G₁ Fintype.card_pos)) attached.groupOwner (attached.groupAligned hp.block (gridRoom G₁ Fintype.card_pos))
      state.rows.edge oldPort merged ports (old q)
    let cell := fun v => code (reduceMove (EnrichedOuter.depth S (d+1) T) (state.route.origin v))
    let stack := fun c => guessedSize net cell c+siteSize net cell c (fun v => (progs v).program.size)+suppliedSize net cell c
    (∀ c, stack c < 2^word) ∧ (∀ c, stack c+gadgets*word ≤ 2^word) ∧
      (∀ c, stack c ≤ cap₀) ∧
      ∀ (owner : Fin (B).sites → ℕ), (∀ v, owner (state.rows.site v)=(cell v).val) →
        ∀ (c : Fin C) reports, ∀ rec ∈ (FinalCell.directory owner net (fun v => (cell v).val) state.rows.site
          merged ports (fun v => (progs v).program) c.val reports).records, CellSparse.Packet.RecordFields rec limit := by
  intro state before attached lane merged ports
  have same : attached = enrichedBlockHosts G₁ axes d order position count M leaf installed q :=
    enrichedBlockHosts_attached G₁ axes d order position count M leaf installed q
  rw [same]
  intro net progs cell stack
  have all := plan.frozen_signed_packet_fields G order position W tag sites edges _ table x seeds number oldPort
    G₁ count hp code hm installed q dir sitePos
  have cap : cap₀ < 2^word := (le_max_left cap₀ (B).sites).trans_lt
    ((Nat.le_add_right _ scalar₀).trans_lt ((Nat.le_add_right _ 1).trans_lt room))
  exact ⟨fun c => (all.1 c).trans_lt cap,fun c => (Nat.add_le_add_right (all.1 c) _).trans counts,all.1,all.2⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end
