-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0118
import OAI.Fused.W0141
import OAI.Fused.W0162
import OAI.Fused.W0081
import OAI.Fused.W0158
import OAI.Fused.W0136
import OAI.Fused.W0157
import OAI.Fused.W0110
import OAI.Fused.W0161
import OAI.Fused.W0151
import OAI.Fused.W0073
import OAI.Fused.W0154
import OAI.Fused.W0144
import OAI.Fused.W0044

-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateFragmentRoom
section
/-! # The fragment directory of one returning candidate -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option quotPrecheck false
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock Routing
open BorderVNP.Cube Physical Tally TeamContraction JointHeader PackedHistoryCircuit
open FiniteEvaluator CellMacro.Generator DiagonalTallyAllocation DiagonalTallyCellReports
open Packing Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs GeometryAdvice
open DiagonalTallyPacketEmit

variable {R w budget s np bits lenBits cellBits dim : ℕ} {P σ : Type*} [Fintype P] [Fintype σ]
    {widths : P → ℕ} (task : SignedTaskArena.Layout) {D : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {raw : Broadcast task.cube.n task.cube.header.d task.cube.header.cap} {owner : ℕ → Fin (R+1)}
    {decl : LengthDeclaration task.cube.n task.cube.header.d} {group : Fin task.cube.header.d → Fin (R+1)}
    {frame receiving : ℕ} {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {pub ep : Arg → Word w} {mac em : TeamOpcode.Macros w 8} {reg bank : Bank w} {mem before : Memory w}
    {I : Type*} [Fintype I] {host : I → Fin task.cube.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {N : Network dim P widths} {cell : N.Site → Fin task.cube.cells} {A : Type*} {recv : A → Fin task.cube.cells} {amount : A → ℕ}
    (site : CandidateSite (R:=R) (X:=budget) task.cube D pp lp raw owner decl group frame receiving pins fields f guess pub mac reg mem
      host key sizes N cell recv amount)
    {prof gates words width tail gap bankBits : ℕ} {original : Fin D.entries → N.Site} {live : Fin (D.teams*D.sites) → P}
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin np)
    (F : Fields s task.cube.cables np task.cube.cells cellBits lenBits bits σ) {x : σ → Bool}
local notation3 (prettyPrint := false) "first" => receiving+7*D.candidates
local notation3 (prettyPrint := false) "origin" => Allocation.dest first prof gates words width
local notation3 (prettyPrint := false) "tables" => bases origin task.cube.cables task.cube.cells D.entries
local notation3 (prettyPrint := false) "ctl" => controlsBase origin task.cube.cables task.cube.cells D.entries (D.teams*D.sites)
local notation3 (prettyPrint := false) "prior" => readings site.published.val.2.2
local notation3 (prettyPrint := false) "written" => readings site.receipt.history.dataInput

/-- The arbitrary report returned on this candidate's owned memory yields its
complete issued directory, all 37 controls and the sparse receiving geometry. The only
run after the owned return used here is the control opener and report reader. -/
theorem CandidateSite.issuedFragmentRoom (u : Fin (R+1))
    (opened : Returns Evaluator.SignedPrep.controls ep em bank before)
    (reported : Returns prepareCellReports ep em opened.val.2.1 opened.val.2.2)
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {banks : CellBanks.Layout}
    {description : ℕ} (hdr : Fin D.entries → BottomReports.BundleHeader)
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fieldFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^bits)
    (allocation : ∀ c, suppliedSize N cell c+gap ≤ task.cube.cellStride)
    (image : Image F (siteID ∘ original) (portID ∘ live) x origin (readings site.geometry))
    (place : (privateLayout frame origin task.cube.cables task.cube.cells D.entries D.description gap).Image
      (readings site.geometry) D.entries (readings site.middle))
    (geomHeader : Header frame origin task.cube.cables task.cube.cells D.entries (readings site.geometry))
    {readerIn readerGuess readerGates : ℕ} (high : task.endAddress w readerIn readerGuess readerGates < 2^w)
    (reserve : task.cube.header.header=Allocation.stop first prof gates words width w)
    (complete : task.cube.cables*3+(RoutingOutputs.count task.cube.cables task.cube.cells D.entries (D.teams*D.sites)+
      ((task.cube.cells+(D.entries+task.cube.cells))+(37+tail))) ≤ words)
    {input : ℕ → ℕ} {home : Fin D.entries → Fin task.cube.cells} (native : NativeEntry task.cube frame ctl decl.1 R input prior written)
    (control : FrozenControlEntry task (task.openInputs u.val frame (tables).ends ctl (tables).livePairs
      (D.teams*D.sites) D.entries bankBits home hdr) frame (ep 0).val ctl (tables).ends w
      (fun c => suppliedSize N cell c) written (readings before))
    (seed : PreparedReportInput ep opened.val.2.2 cs q description)
    (alloc : ReportAllocation task.before task.after banks l cs q) (bankAt : banks.bankStart=task.cube.cellBank) :
    IssuedReportFrame task ep reported.val.2.2 (tables).ends ctl (D.directory pp lp).length := by
  have head : readings ep 0=frame := control.frame
  have low : frame+112≤receiving := site.origin ▸ site.placement.rawStart
  have rawAt : readings site.middle (frame+8)=receiving := site.origin ▸ site.placement.pointers.1
  have actual : readings (Directory.ISA.publish site.middle frame receiving (D.directory pp lp))=prior := by
    rw [site.actual,site.origin]
  have header := published_routing_header pp lp place geomHeader low (by unfold Allocation.dest Allocation.temp; omega)
  have ends := site.rows.choose_spec.choose
  rw [site.origin] at ends
  have keep : CubeAllocation.HostRetention task.cube frame prior written (readings before) :=
    ⟨control.retained.primary,fun j hj h₀ h₁ => (control.retained.lower j hj h₀ h₁).trans (native.low j hj),control.retained.tables⟩
  have one (j : ℕ) (small : j<112) (ne₁ : j≠13) (ne₂ : j≠46) : prior (frame+j)=readings before (frame+j) :=
    (keep.lower _ (by have := keep.primary; omega) (by omega) (by omega)).symm
  have room : ctl+37 ≤ task.cube.header.header := by
    rw [reserve]
    unfold RoutingOutputs.count at complete
    dsimp only [controlsBase,bases,Allocation.stop,Allocation.packed,Allocation.dense]
    omega
  have controlsAt (i : Fin 37) : written (ctl+i.val)=task.controls i.val :=
    (control.retained.lower _ (by have := i.isLt; omega) (by have := control.frameEnd; omega)
      (by have := control.frameEnd; omega)).symm.trans (control.controls i)
  have rest := task.signed_fragment_room ep u opened reported N cell aux siteID edgeID portID F D pp lp
    receiving prof gates words width tail (geom:=site.geometry) (placed:=site.middle) («written»:=written)
    (input:=input) (gap:=gap) (original:=original) (live:=live) (bankBits:=bankBits) (l:=l) (cs:=cs) (q:=q)
    («banks»:=banks) (description:=description) home hdr rep codes fieldFit
    (fun c => (Nat.le_add_right _ _).trans (allocation c)) image (head.symm ▸ place)
    high reserve complete (head.symm ▸ low) (head.symm ▸ rawAt) site.input.records controlsAt decl.1
  dsimp only at rest
  rw [head] at rest
  have ready := control.ready
  change OpenSuffix.Ready _ (readings ep 0) _ _ at ready
  rw [head] at ready
  rw [actual] at header rest
  have clean := rest header
    ((one 92 (by decide) (by decide) (by decide)).trans control.controlWord)
    ((one 72 (by decide) (by decide) (by decide)).trans control.placement.pointer)
    ends native keep ready control.placement seed alloc bankAt
  change ∃ fr : FragmentDirectoryInput ep reported.val.2.2, _
  simpa only [show (ep 0).val=frame from head] using clean

/-- The arbitrary report returned on this candidate's owned memory yields its
actual compact delivery count, sparse offsets and cell directory. The only
run after the owned return used here is the control opener and report reader. -/
theorem CandidateSite.fragmentRoom (u : Fin (R+1))
    (opened : Returns Evaluator.SignedPrep.controls ep em bank before)
    (reported : Returns prepareCellReports ep em opened.val.2.1 opened.val.2.2)
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {banks : CellBanks.Layout}
    {description : ℕ} (hdr : Fin D.entries → BottomReports.BundleHeader)
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fieldFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^bits)
    (allocation : ∀ c, suppliedSize N cell c+gap ≤ task.cube.cellStride)
    (image : Image F (siteID ∘ original) (portID ∘ live) x origin (readings site.geometry))
    (place : (privateLayout frame origin task.cube.cables task.cube.cells D.entries D.description gap).Image
      (readings site.geometry) D.entries (readings site.middle))
    (geomHeader : Header frame origin task.cube.cables task.cube.cells D.entries (readings site.geometry))
    {readerIn readerGuess readerGates : ℕ} (high : task.endAddress w readerIn readerGuess readerGates < 2^w)
    (reserve : task.cube.header.header=Allocation.stop first prof gates words width w)
    (complete : task.cube.cables*3+(RoutingOutputs.count task.cube.cables task.cube.cells D.entries (D.teams*D.sites)+
      ((task.cube.cells+(D.entries+task.cube.cells))+(37+tail))) ≤ words)
    {input : ℕ → ℕ} {home : Fin D.entries → Fin task.cube.cells} (native : NativeEntry task.cube frame ctl decl.1 R input prior written)
    (control : FrozenControlEntry task (task.openInputs u.val frame (tables).ends ctl (tables).livePairs
      (D.teams*D.sites) D.entries bankBits home hdr) frame (ep 0).val ctl (tables).ends w
      (fun c => suppliedSize N cell c) written (readings before))
    (seed : PreparedReportInput ep opened.val.2.2 cs q description)
    (alloc : ReportAllocation task.before task.after banks l cs q) (bankAt : banks.bankStart=task.cube.cellBank) :
    ∃ fr : FragmentDirectoryInput ep reported.val.2.2, fr.layout.count=(D.directory pp lp).length ∧
      task.fragments.cells=fr.layout.cells ∧ fr.layout.host.count=task.cube.cables ∧
      FragmentRows.SparseGeometry task fr.layout (tables).ends ctl := by
  obtain ⟨fr,_,count,_,cells,cables,_,_,geo⟩ := site.issuedFragmentRoom task aux siteID edgeID portID F u opened
    reported hdr rep codes fieldFit allocation image place geomHeader high reserve complete native control seed alloc bankAt
  exact ⟨fr,count,cells,cables,geo⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPublishedCandidateFragment
section
/-! # The staged frozen source of a candidate fragment directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Physical MeanChoice GroupWeights LabelIndex Tally
open TeamContraction JointHeader LocalRow Transmission VPVNP.BurstRAM PackedHistoryCircuit
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open CellMacro.Generator
open scoped Classical

set_option maxRecDepth 6100
set_option maxHeartbeats 1200000

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout} {fields : (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {f : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {owner : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
    (site : ∀ u, CandidateSite (X:=X) t.cube d pp lp raw owner
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receiving (pins u) (fields u) (f u) (guess u) (pub u) (mac u) (reg u) (mem u)
      resides keyID sizes N cell recv size)
    (origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "base(" u ")" => (pub u 0).val
local notation3 (prettyPrint := false) "tables(" u ")" => bases (origin u) t.cube.cables t.cube.cells d.entries
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local notation3 (prettyPrint := false) "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d ((Nat.succ_pos 1).trans_le (site 0).input.alphabet)
local notation3 (prettyPrint := false) "owns" => greedyOwner R t.cube.b t.cube.s label recv size
variable {cb lb polyWord outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields ns t.cube.cables np t.cube.cells cb lb polyWord σ) {x : Fin (R+1) → σ → Bool}
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) (bank : Fin (R+1) → Fin d.entries → ℕ → Bool)
    {b gap : ℕ} (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))
local notation3 (prettyPrint := false) "report(" u ")" => reportLayout t.before t.after (base(u)) (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop

variable {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}

variable {N t cell recv size raw site origin state siteID edgeID portID F original live host hdr body factors bank slot}

/-- On one candidate, its staged publication and capacity give the physical
fragment directory produced by every returned control and report. The actual
issued gate table fixes all four geometric inputs. -/
theorem CandidateReportPublication.issuedFrameOnReturn
    (K : CandidateReportPublication N t cell recv size raw site origin siteID portID F original live
      (outputs:=outputs) (x:=x) (b:=b) (gap:=gap))
    (C : CandidateReportCapacity N t cell recv size raw site origin state siteID edgeID portID F
      host hdr body factors bank slot (x:=x) (gap:=gap))
    {q : NativeAssignments.Routed (blocks:=t.cube.header.blocks) (K:=t.cube.K) (h:=t.cube.h)
      (b:=t.cube.b) (s:=t.cube.s) owns}
    (opening : CandidateReportOpening N t cell recv size raw site origin state host hdr body factors slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) (b:=b) q)
    (u : Fin (R+1))
    (first : (site u).fresh=receiving+7*d.candidates)
    (located : origin u=GeometryAdvice.Allocation.dest (site u).fresh (site u).profile.length
      (site u).gates (site u).outputs (site u).width)
    (sized : TerminalCells.signedGridOutputCount t.cube.cables t.cube.cells d.entries (d.teams*d.sites) 37 0 ≤ (site u).outputs)
    (geomHeader : Header (base(u)) (origin u) t.cube.cables t.cube.cells d.entries (readings (site u).geometry))
    (advance : Returns controls (ep u) (em u) (er u) (out u))
    (report : Returns prepareCellReports (ep u) (em u) advance.val.2.1 advance.val.2.2)
    {L : ReportLayout} {cells : List (ReportCell L)} {cursor : ReportCursor} {banks : CellBanks.Layout} {description : ℕ}
    (seed : PreparedReportInput (ep u) advance.val.2.2 cells cursor description)
    (alloc : ReportAllocation t.before t.after banks L cells cursor) (baseBank : banks.bankStart=t.cube.cellBank) :
    ScheduleClock.IssuedReportFrame t (ep u) report.val.2.2 (tables(u)).ends (ctl(u)) (d.directory pp lp).length := by
  have input := (site u).input
  rw [K.literal u] at input
  have entry := (site u).receipt.native_entry t (site u).placement (f u) (K.old u) (origin u) t.cube.cables t.cube.cells
    K.pin K.subtotal (site u).fresh (site u).gates (site u).outputs (site u).width (site u).off (site u).ell
    (site u).control (site u).profile (site u).claims (site u).pad raw (site u).actual input
  have saved := opening.2 u
  have placed := K.place u
  have image := K.image u
  rw [(site u).origin] at geomHeader placed saved entry
  rw [K.address u] at entry
  rw [first] at located
  have reserve : t.cube.header.header=GeometryAdvice.Allocation.stop (receiving+7*d.candidates)
      (site u).profile.length (site u).gates (site u).outputs (site u).width w := by
    rw [←first]
    exact congrArg (fun h => h.header) (site u).input.geometry
  rw [located] at image placed saved entry geomHeader ⊢
  exact (site u).issuedFragmentRoom t (fun v => Site.size (state v)) siteID edgeID portID F u advance report
    (tail:=0) hdr (C.net u) C.codes C.widths C.allocation image placed geomHeader C.endFit reserve sized
    entry saved seed alloc baseBank

/-- The compacted roster and the physical cell and cable dimensions of the
candidate's returned sparse frame. -/
theorem CandidateReportPublication.fragmentOnReturn
    (K : CandidateReportPublication N t cell recv size raw site origin siteID portID F original live
      (outputs:=outputs) (x:=x) (b:=b) (gap:=gap))
    (C : CandidateReportCapacity N t cell recv size raw site origin state siteID edgeID portID F
      host hdr body factors bank slot (x:=x) (gap:=gap))
    {q : NativeAssignments.Routed (blocks:=t.cube.header.blocks) (K:=t.cube.K) (h:=t.cube.h)
      (b:=t.cube.b) (s:=t.cube.s) owns}
    (opening : CandidateReportOpening N t cell recv size raw site origin state host hdr body factors slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) (b:=b) q)
    (u : Fin (R+1))
    (first : (site u).fresh=receiving+7*d.candidates)
    (located : origin u=GeometryAdvice.Allocation.dest (site u).fresh (site u).profile.length
      (site u).gates (site u).outputs (site u).width)
    (sized : TerminalCells.signedGridOutputCount t.cube.cables t.cube.cells d.entries (d.teams*d.sites) 37 0 ≤ (site u).outputs)
    (geomHeader : Header (base(u)) (origin u) t.cube.cables t.cube.cells d.entries (readings (site u).geometry))
    (advance : Returns controls (ep u) (em u) (er u) (out u))
    (report : Returns prepareCellReports (ep u) (em u) advance.val.2.1 advance.val.2.2)
    {L : ReportLayout} {cells : List (ReportCell L)} {cursor : ReportCursor} {banks : CellBanks.Layout} {description : ℕ}
    (seed : PreparedReportInput (ep u) advance.val.2.2 cells cursor description)
    (alloc : ReportAllocation t.before t.after banks L cells cursor) (baseBank : banks.bankStart=t.cube.cellBank) :
    ∃ fr : ScheduleClock.FragmentDirectoryInput (ep u) report.val.2.2, fr.layout.count=(d.directory pp lp).length ∧
      t.fragments.cells=fr.layout.cells ∧ fr.layout.host.count=t.cube.cables ∧
      FragmentRows.SparseGeometry t fr.layout (tables(u)).ends (ctl(u)) := by
  obtain ⟨fr,_,count,_,cells,cables,_,_,geo⟩ :=
    K.issuedFrameOnReturn C opening u first located sized geomHeader advance report seed alloc baseBank
  exact ⟨fr,count,cells,cables,geo⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidatePublishedOwners
section
/-! # The owner words on a single opened candidate publication -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Physical MeanChoice GroupWeights LabelIndex Tally
open TeamContraction JointHeader LocalRow Transmission VPVNP.BurstRAM PackedHistoryCircuit
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open CellMacro.Generator
open scoped Classical

set_option maxRecDepth 6100
set_option maxHeartbeats 1200000

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout} {fields : (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {f : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {owner : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
    (site : ∀ u, CandidateSite (X:=X) t.cube d pp lp raw owner
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receiving (pins u) (fields u) (f u) (guess u) (pub u) (mac u) (reg u) (mem u)
      resides keyID sizes N cell recv size)
    (origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "base(" u ")" => (pub u 0).val
local notation3 (prettyPrint := false) "tables(" u ")" => bases (origin u) t.cube.cables t.cube.cells d.entries
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local notation3 (prettyPrint := false) "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d ((Nat.succ_pos 1).trans_le (site 0).input.alphabet)
local notation3 (prettyPrint := false) "owns" => greedyOwner R t.cube.b t.cube.s label recv size
variable {cb lb polyWord outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields ns t.cube.cables np t.cube.cells cb lb polyWord σ) {x : Fin (R+1) → σ → Bool}
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) (bank : Fin (R+1) → Fin d.entries → ℕ → Bool)
    {b gap : ℕ} (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))
local notation3 (prettyPrint := false) "report(" u ")" => reportLayout t.before t.after (base(u)) (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop

variable {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}

variable {N t cell recv size raw site origin state siteID edgeID portID F original live host hdr body factors bank slot}

/-- The actual native owner of the chosen route is the owner retained by a returned report
and its subsequent stable sparse emission. -/
theorem CandidateReportPublication.proposedOwnersOnReturn
    (K : CandidateReportPublication N t cell recv size raw site origin siteID portID F original live
      (outputs:=outputs) (x:=x) (b:=b) (gap:=gap))
    {q : NativeAssignments.Routed (blocks:=t.cube.header.blocks) (K:=t.cube.K) (h:=t.cube.h)
      (b:=t.cube.b) (s:=t.cube.s) owns}
    (opening : CandidateReportOpening N t cell recv size raw site origin state host hdr body factors slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) (b:=b) q)
    (ownerAt : ∀ c : Fin t.cube.cells, routedOwnerWord t.cube owns label q c.val=(owner c.val).val)
    (u : Fin (R+1)) (advance : Returns controls (ep u) (em u) (er u) (out u))
    (report : Returns prepareCellReports (ep u) (em u) advance.val.2.1 advance.val.2.2)
    {L : ReportLayout} {cs : List (ReportCell L)} {cursor : ReportCursor} {banks : CellBanks.Layout}
    {description : ℕ} (seed : PreparedReportInput (ep u) advance.val.2.2 cs cursor description)
    (alloc : ReportAllocation t.before t.after banks L cs cursor) (bankAt : banks.bankStart=t.cube.cellBank)
    {fit : (FragmentRows.Layout.fromFrame (ep u 0).val (readings report.val.2.2)).Fits w (readings report.val.2.2)}
    {cc : t.fragments.cells=(FragmentRows.Layout.fromFrame (ep u 0).val (readings report.val.2.2)).cells}
    (emission : FragmentRows.SparseEmission t (FragmentRows.Layout.fromFrame (ep u 0).val
      (readings report.val.2.2)) report.val.2.2 fit cc) :
    ∀ c : Fin t.cube.cells,
      (t.controlRows u.val (ep u 0).val (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites)).owner
        (readings emission.output) c.val=(owns q.1 (label c (chosen t.cube.b t.cube.s q.1))).val := by
  have input := (site u).input
  rw [K.literal u] at input
  have native := (site u).receipt.native_entry t (site u).placement (f u) (K.old u) (origin u) t.cube.cables t.cube.cells
    K.pin K.subtotal (site u).fresh (site u).gates (site u).outputs (site u).width (site u).off (site u).ell
    (site u).control (site u).profile (site u).claims (site u).pad raw (site u).actual input
  have selected := fun c => (congrArg Fin.val ((site u).receipt.owners c)).trans (ownerAt c).symm
  have actual := (ReportsThrough.mk advance report).frozenNativeOwners t host hdr native
    (routedOwnerWord t.cube owns label q) selected (opening.2 u) (K.space u) seed alloc bankAt emission
  exact fun c => (actual.2 c).trans (routedOwnerWord_at t.cube owns label q c)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateNamedEmissionOwners
section
/-! # Receiving owners at the group labels of the original packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Physical MeanChoice GroupWeights LabelIndex Tally
open TeamContraction JointHeader LocalRow Transmission VPVNP.BurstRAM PackedHistoryCircuit
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open CellMacro.Generator
open scoped Classical

set_option maxRecDepth 6100
set_option maxHeartbeats 1200000

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout} {fields : (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {f : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {owner : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
    (site : ∀ u, CandidateSite (X:=X) t.cube d pp lp raw owner
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receiving (pins u) (fields u) (f u) (guess u) (pub u) (mac u) (reg u) (mem u)
      resides keyID sizes N cell recv size)
    (origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "base(" u ")" => (pub u 0).val
local notation3 (prettyPrint := false) "tables(" u ")" => bases (origin u) t.cube.cables t.cube.cells d.entries
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local notation3 (prettyPrint := false) "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d ((Nat.succ_pos 1).trans_le (site 0).input.alphabet)
local notation3 (prettyPrint := false) "owns" => greedyOwner R t.cube.b t.cube.s label recv size
variable {cb lb polyWord outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields ns t.cube.cables np t.cube.cells cb lb polyWord σ) {x : Fin (R+1) → σ → Bool}
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) (bank : Fin (R+1) → Fin d.entries → ℕ → Bool)
    {b gap : ℕ} (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))
local notation3 (prettyPrint := false) "report(" u ")" => reportLayout t.before t.after (base(u)) (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop

variable {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}

variable {N t cell recv size raw site origin state siteID edgeID portID F original live host hdr body factors bank slot}

/-- Read an original packet's group label at the native chosen coordinate. The
greedy owner table is the one used by this report's physical return. -/
theorem CandidateReportPublication.proposedOwnersAtLabels
    (K : CandidateReportPublication N t cell recv size raw site origin siteID portID F original live
      (outputs:=outputs) (x:=x) (b:=b) (gap:=gap))
    {q : NativeAssignments.Routed (blocks:=t.cube.header.blocks) (K:=t.cube.K) (h:=t.cube.h)
      (b:=t.cube.b) (s:=t.cube.s) owns}
    (opening : CandidateReportOpening N t cell recv size raw site origin state host hdr body factors slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) (b:=b) q)
    (ownerAt : ∀ c : Fin t.cube.cells, routedOwnerWord t.cube owns label q c.val=(owner c.val).val)
    {named : Fin t.cube.cells → Label (t.cube.n+1) t.cube.header.d}
    (names : named=label)
    (u : Fin (R+1)) (advance : Returns controls (ep u) (em u) (er u) (out u))
    (report : Returns prepareCellReports (ep u) (em u) advance.val.2.1 advance.val.2.2)
    {L : ReportLayout} {cs : List (ReportCell L)} {cursor : ReportCursor} {banks : CellBanks.Layout}
    {description : ℕ} (seed : PreparedReportInput (ep u) advance.val.2.2 cs cursor description)
    (alloc : ReportAllocation t.before t.after banks L cs cursor) (bankAt : banks.bankStart=t.cube.cellBank)
    {fit : (FragmentRows.Layout.fromFrame (ep u 0).val (readings report.val.2.2)).Fits w (readings report.val.2.2)}
    {cc : t.fragments.cells=(FragmentRows.Layout.fromFrame (ep u 0).val (readings report.val.2.2)).cells}
    (emission : FragmentRows.SparseEmission t (FragmentRows.Layout.fromFrame (ep u 0).val
      (readings report.val.2.2)) report.val.2.2 fit cc) :
    ∀ c : Fin t.cube.cells,
      (t.controlRows u.val (ep u 0).val (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites)).owner
        (readings emission.output) c.val=(owns q.1 (named c (chosen t.cube.b t.cube.s q.1))).val := by
  subst named
  exact K.proposedOwnersOnReturn opening ownerAt u advance report seed alloc bankAt emission

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPublishedCandidateReportGeometry
section
/-! # Original wire and cell records at a candidate's returned report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Physical MeanChoice GroupWeights LabelIndex Tally
open TeamContraction JointHeader LocalRow Transmission VPVNP.BurstRAM PackedHistoryCircuit
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open CellMacro.Generator Diagonal.ExternalSew.Fragments
open scoped Classical

set_option maxRecDepth 6100
set_option maxHeartbeats 1200000

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout} {fields : (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {f : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {owner : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
    (site : ∀ u, CandidateSite (X:=X) t.cube d pp lp raw owner
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receiving (pins u) (fields u) (f u) (guess u) (pub u) (mac u) (reg u) (mem u)
      resides keyID sizes N cell recv size)
    (origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "base(" u ")" => (pub u 0).val
local notation3 (prettyPrint := false) "tables(" u ")" => bases (origin u) t.cube.cables t.cube.cells d.entries
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local notation3 (prettyPrint := false) "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d ((Nat.succ_pos 1).trans_le (site 0).input.alphabet)
local notation3 (prettyPrint := false) "owns" => greedyOwner R t.cube.b t.cube.s label recv size
variable {cb lb polyWord outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields ns t.cube.cables np t.cube.cells cb lb polyWord σ) {x : Fin (R+1) → σ → Bool}
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) (bank : Fin (R+1) → Fin d.entries → ℕ → Bool)
    {b gap : ℕ} (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))
local notation3 (prettyPrint := false) "report(" u ")" => reportLayout t.before t.after (base(u)) (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop

variable {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}

variable {N t cell recv size raw site origin state siteID edgeID portID F original live host hdr body factors bank slot}

/-- The physical signed report preserves the original cable rows and every
cell's supply count and receiving-bank pointer, including on a rejected proposal. -/
theorem CandidateReportPublication.reportGeometry
    (K : CandidateReportPublication N t cell recv size raw site origin siteID portID F original live
      (outputs:=outputs) (x:=x) (b:=b) (gap:=gap))
    (C : CandidateReportCapacity N t cell recv size raw site origin state siteID edgeID portID F
      host hdr body factors bank slot (x:=x) (gap:=gap))
    {q : NativeAssignments.Routed (blocks:=t.cube.header.blocks) (K:=t.cube.K) (h:=t.cube.h)
      (b:=t.cube.b) (s:=t.cube.s) owns}
    (opening : CandidateReportOpening N t cell recv size raw site origin state host hdr body factors slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) (b:=b) q)
    (u : Fin (R+1))
    (located : origin u=GeometryAdvice.Allocation.dest (site u).fresh (site u).profile.length
      (site u).gates (site u).outputs (site u).width)
    (sized : TerminalCells.signedGridOutputCount t.cube.cables t.cube.cells d.entries (d.teams*d.sites) 37 0 ≤ (site u).outputs)
    (geomHeader : Header (base(u)) (origin u) t.cube.cables t.cube.cells d.entries (readings (site u).geometry))
    (advance : Returns controls (ep u) (em u) (er u) (out u))
    (report : Returns prepareCellReports (ep u) (em u) advance.val.2.1 advance.val.2.2)
    {L : ReportLayout} {cells : List (ReportCell L)} {cursor : ReportCursor} {banks : CellBanks.Layout} {description : ℕ}
    (seed : PreparedReportInput (ep u) advance.val.2.2 cells cursor description)
    (alloc : ReportAllocation t.before t.after banks L cells cursor) (baseBank : banks.bankStart=t.cube.cellBank) :
    let ram := readings report.val.2.2
    let fields := FragmentRows.Layout.fromFrame (ep u 0).val ram
    SignedTaskArena.ReportWords t (ep u 0).val (readings (site u).published.val.2.2)
      (readings (site u).receipt.history.dataInput) ram true ∧
      CableRows N cell edgeID portID fields.host ram ∧
      (∀ c : Fin t.cube.cells, ram (fields.supplied+c.val)=suppliedSize N cell c) ∧
      ∀ c : Fin t.cube.cells, ram (fields.host.cells+2*c.val+1)=t.cube.cellBank+c.val*t.cube.cellStride := by
  let v := site u
  have pinned := v.input
  rw [K.literal u] at pinned
  have native := v.receipt.native_entry t v.placement (f u) (K.old u) (origin u) t.cube.cables t.cube.cells
    K.pin K.subtotal v.fresh v.gates v.outputs v.width v.off v.ell v.control v.profile v.claims v.pad raw v.actual pinned
  have ctl := opening.2 u
  let init := readings v.published.val.2.2
  let written := readings v.receipt.history.dataInput
  have keep : CubeAllocation.HostRetention t.cube (base(u)) init written (readings (out u)) :=
    ⟨ctl.retained.primary,fun j hj h₀ h₁ => (ctl.retained.lower j hj h₀ h₁).trans (native.low j hj),ctl.retained.tables⟩
  have actual : readings (Packing.Directory.ISA.publish v.middle (base(u)) receiving (d.directory pp lp))=init := by
    dsimp only [init]
    rw [v.actual]
  have retained := t.signed_report_words (team:=u.val) (offsets:=(tables(u)).ends) (ctl:=ctl(u))
    (live:=(tables(u)).livePairs) (ports:=d.teams*d.sites) (b:=b) host hdr advance report seed
    (ctl.frame.symm ▸ keep) (by simpa only [ctl.frame] using ctl.ready)
    (by simpa only [ctl.frame] using ctl.placement) alloc baseBank
  have keepOriginal : SignedTaskArena.ReportWords t (base(u))
      (readings (Packing.Directory.ISA.publish v.middle (base(u)) receiving (d.directory pp lp))) written
      (readings report.val.2.2) true := by
    rw [actual,←ctl.frame]
    exact retained
  have visible := published_routing_header pp lp (K.place u) geomHeader (K.low u) (K.reserve u)
  have hostPtr := (keep.open_frame 72 (by decide)).symm.trans ctl.placement.pointer
  have stop : origin u+5*t.cube.cables+t.cube.cells≤t.cube.header.header := by
    have cap := congrArg (fun h => h.header) v.input.geometry
    change t.cube.header.header=GeometryAdvice.Allocation.stop v.fresh v.profile.length v.gates v.outputs v.width w at cap
    rw [cap,located]
    dsimp only [v,GeometryAdvice.Allocation.stop,GeometryAdvice.Allocation.packed,GeometryAdvice.Allocation.dense]
    dsimp only [TerminalCells.signedGridOutputCount,Packing.RoutingOutputs.count] at sized
    omega
  obtain ⟨scheduled,_,assignment⟩ := native.image
  have received := keepOriginal.returnedGeometry t N cell (fun v => Site.size (state v)) siteID edgeID portID F d pp lp
    (C.net u) C.codes C.widths (K.image u) (K.place u) (K.low u) (K.reserve u) stop visible
    (by rw [actual]; exact hostPtr) assignment
  refine ⟨retained,?_⟩
  rw [ctl.frame]
  exact received

/-- The same returned memory supplies both the fragment opened by the
native processor and the surviving wire, supply, and bank tables. -/
theorem CandidateReportPublication.reportFrameGeometry
    (K : CandidateReportPublication N t cell recv size raw site origin siteID portID F original live
      (outputs:=outputs) (x:=x) (b:=b) (gap:=gap))
    (C : CandidateReportCapacity N t cell recv size raw site origin state siteID edgeID portID F
      host hdr body factors bank slot (x:=x) (gap:=gap))
    {q : NativeAssignments.Routed (blocks:=t.cube.header.blocks) (K:=t.cube.K) (h:=t.cube.h)
      (b:=t.cube.b) (s:=t.cube.s) owns}
    (opening : CandidateReportOpening N t cell recv size raw site origin state host hdr body factors slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) (b:=b) q)
    (u : Fin (R+1))
    (first : (site u).fresh=receiving+7*d.candidates)
    (located : origin u=GeometryAdvice.Allocation.dest (site u).fresh (site u).profile.length
      (site u).gates (site u).outputs (site u).width)
    (sized : TerminalCells.signedGridOutputCount t.cube.cables t.cube.cells d.entries (d.teams*d.sites) 37 0 ≤ (site u).outputs)
    (geomHeader : Header (base(u)) (origin u) t.cube.cables t.cube.cells d.entries (readings (site u).geometry))
    (advance : Returns controls (ep u) (em u) (er u) (out u))
    (report : Returns prepareCellReports (ep u) (em u) advance.val.2.1 advance.val.2.2)
    {L : ReportLayout} {cells : List (ReportCell L)} {cursor : ReportCursor} {banks : CellBanks.Layout} {description : ℕ}
    (seed : PreparedReportInput (ep u) advance.val.2.2 cells cursor description)
    (alloc : ReportAllocation t.before t.after banks L cells cursor) (baseBank : banks.bankStart=t.cube.cellBank) :
    let ram := readings report.val.2.2
    let fields := FragmentRows.Layout.fromFrame (ep u 0).val ram
    ScheduleClock.IssuedReportFrame t (ep u) report.val.2.2 (tables(u)).ends (ctl(u)) (d.directory pp lp).length ∧
    SignedTaskArena.ReportWords t (ep u 0).val (readings (site u).published.val.2.2)
      (readings (site u).receipt.history.dataInput) ram true ∧
      CableRows N cell edgeID portID fields.host ram ∧
      (∀ c : Fin t.cube.cells, ram (fields.supplied+c.val)=suppliedSize N cell c) ∧
      ∀ c : Fin t.cube.cells, ram (fields.host.cells+2*c.val+1)=t.cube.cellBank+c.val*t.cube.cellStride :=
  ⟨K.issuedFrameOnReturn C opening u first located sized geomHeader advance report seed alloc baseBank,
    K.reportGeometry C opening u located sized geomHeader advance report seed alloc baseBank⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedOwnerSourceWords
section
/-! # The source owner measured at the selected group of a returned cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Physical MeanChoice GroupWeights LabelIndex Tally
open TeamContraction JointHeader LocalRow Transmission VPVNP.BurstRAM PackedHistoryCircuit
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open CellMacro.Generator
open scoped Classical

set_option maxRecDepth 6100
set_option maxHeartbeats 1200000

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout} {fields : (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {f : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {owner : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
    (site : ∀ u, CandidateSite (X:=X) t.cube d pp lp raw owner
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receiving (pins u) (fields u) (f u) (guess u) (pub u) (mac u) (reg u) (mem u)
      resides keyID sizes N cell recv size)
    (origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "base(" u ")" => (pub u 0).val
local notation3 (prettyPrint := false) "tables(" u ")" => bases (origin u) t.cube.cables t.cube.cells d.entries
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local notation3 (prettyPrint := false) "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d ((Nat.succ_pos 1).trans_le (site 0).input.alphabet)
local notation3 (prettyPrint := false) "owns" => greedyOwner R t.cube.b t.cube.s label recv size
variable {cb lb polyWord outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields ns t.cube.cables np t.cube.cells cb lb polyWord σ) {x : Fin (R+1) → σ → Bool}
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) (bank : Fin (R+1) → Fin d.entries → ℕ → Bool)
    {b gap : ℕ} (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))
local notation3 (prettyPrint := false) "report(" u ")" => reportLayout t.before t.after (base(u)) (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop

variable {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}

variable {N t cell recv size raw site origin state siteID edgeID portID F original live host hdr body factors bank slot}

/-- The observed owner word of each native sparse-emission row is the numerical owner
of its selected group in the original published source. -/
theorem CandidateReportPublication.proposedOwnersAtSource
    (K : CandidateReportPublication N t cell recv size raw site origin siteID portID F original live
      (outputs:=outputs) (x:=x) (b:=b) (gap:=gap))
    {q : NativeAssignments.Routed (blocks:=t.cube.header.blocks) (K:=t.cube.K) (h:=t.cube.h)
      (b:=t.cube.b) (s:=t.cube.s) owns}
    (opening : CandidateReportOpening N t cell recv size raw site origin state host hdr body factors slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) (b:=b) q)
    (ownerAt : ∀ c : Fin t.cube.cells, routedOwnerWord t.cube owns label q c.val=(owner c.val).val)
    {named : Fin t.cube.cells → Label (t.cube.n+1) t.cube.header.d}
    (names : named=label)
    {sourceOwner : (Packet t.cube.n t.cube.header.d t.cube.header.blocks →
        Selector t.cube.n t.cube.K t.cube.h) → Fin t.cube.header.d → Fin (R+1)}
    (allocated : greedyOwner (blocks:=t.cube.header.blocks) (K:=t.cube.K) (h:=t.cube.h)
      R t.cube.b t.cube.s label recv size=sourceOwner)
    (u : Fin (R+1)) (advance : Returns controls (ep u) (em u) (er u) (out u))
    (report : Returns prepareCellReports (ep u) (em u) advance.val.2.1 advance.val.2.2)
    {L : ReportLayout} {cs : List (ReportCell L)} {cursor : ReportCursor} {banks : CellBanks.Layout}
    {description : ℕ} (seed : PreparedReportInput (ep u) advance.val.2.2 cs cursor description)
    (alloc : ReportAllocation t.before t.after banks L cs cursor) (bankAt : banks.bankStart=t.cube.cellBank)
    {fit : (FragmentRows.Layout.fromFrame (ep u 0).val (readings report.val.2.2)).Fits w (readings report.val.2.2)}
    {cc : t.fragments.cells=(FragmentRows.Layout.fromFrame (ep u 0).val (readings report.val.2.2)).cells}
    (emission : FragmentRows.SparseEmission t (FragmentRows.Layout.fromFrame (ep u 0).val
      (readings report.val.2.2)) report.val.2.2 fit cc) :
    ∀ c : Fin t.cube.cells,
      (t.controlRows u.val (ep u 0).val (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites)).owner
        (readings emission.output) c.val=(sourceOwner q.1 (named c (chosen t.cube.b t.cube.s q.1))).val := by
  subst sourceOwner
  exact K.proposedOwnersAtLabels opening ownerAt names u advance report seed alloc bankAt emission

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalReportFrameTerm
section
/-! # Reading the original report frame from its publication, capacity and opening -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Lean Meta Elab Term

/-- Fill the physical machine indices from the three native records themselves, stopping
at the team binder of the frame theorem. -/
private def originalFrameApplication (published capacity opened : Expr) : MetaM Expr := do
  let head ← mkConstWithFreshMVarLevels ``CandidateReportPublication.reportFrameGeometry
  forallTelescope (← inferType head) fun args _ => do
    let mut values : Std.HashMap FVarId Expr := {}
    for (name, actual) in [(`K, published), (`C, capacity), (`opening, opened)] do
      let some operand ← args.findM? fun v => return (← v.fvarId!.getDecl).userName == name |
        throwError "missing native operand {name}"
      let formalType ← inferType operand
      let some c := formalType.getAppFn.constName? | throwError "expected a native record"
      let some actualType ← whnfUntil (← inferType actual) c | throwError "operand {name} is not a {c}"
      unless ← isDefEq formalType.getAppFn actualType.getAppFn do throwError "native record universe mismatch"
      values := values.insert operand.fvarId! actual
      for formal in formalType.getAppArgs, native in actualType.getAppArgs do
        if formal.isFVar then values := values.insert formal.fvarId! native
    let mut terms := #[]
    for x in args do
      let name := (← x.fvarId!.getDecl).userName
      if name == `u then return mkAppN head terms
      let some value := values[x.fvarId!]? | throwError "native records did not specify {name}"
      terms := terms.push value
    throwError "missing original team binder"

/-- The native publication, capacity and opening keep every site and team argument of the report theorem. -/
elab (name := originalRoomFrame) "originalRoomFrame% " p:term:max c:term:max o:term:max : term => do
  originalFrameApplication (← elabTerm p none) (← elabTerm c none) (← elabTerm o none)

/-- Extract the witness to an existentially supplied native report record, with its
return coordinates taken directly from the installed frame. -/
syntax "originalReportEvidence% " term:max " at " "[" term,* "]" : term
elab_rules : term
  | `(originalReportEvidence% $family at [$[$coords],*]) => do
    let result := mkAppN (← elabTerm family none) (← coords.mapM fun coord => elabTerm coord none)
    let some info ← whnfUntil (← inferType result) ``Nonempty |
      throwError "expected a returned native report witness"
    let .const _ levels := info.getAppFn | throwError "expected Nonempty"
    return mkApp2 (mkConst ``Classical.choice levels) info.getAppArgs.back! result

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateOwnedScalars
section
/-! # Native frame scalars at a returned candidate's owned output -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Physical MeanChoice GroupWeights LabelIndex Tally
open TeamContraction JointHeader LocalRow Transmission VPVNP.BurstRAM PackedHistoryCircuit
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open scoped Classical

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout} {fields : (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {f : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {owner : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
    (site : ∀ u, CandidateSite (X:=X) t.cube d pp lp raw owner
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receiving (pins u) (fields u) (f u) (guess u) (pub u) (mac u) (reg u) (mem u)
      resides keyID sizes N cell recv size)
    (origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "base(" u ")" => (pub u 0).val
local notation3 (prettyPrint := false) "tables(" u ")" => bases (origin u) t.cube.cables t.cube.cells d.entries
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local notation3 (prettyPrint := false) "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d ((Nat.succ_pos 1).trans_le (site 0).input.alphabet)
local notation3 (prettyPrint := false) "owns" => greedyOwner R t.cube.b t.cube.s label recv size
variable {cb lb polyWord outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields ns t.cube.cables np t.cube.cells cb lb polyWord σ) {x : Fin (R+1) → σ → Bool}
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) (bank : Fin (R+1) → Fin d.entries → ℕ → Bool)
    {b gap : ℕ} (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))
local notation3 (prettyPrint := false) "bodyAt(" u ")" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (bank u j)
local notation3 (prettyPrint := false) "frozen" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false)
local notation3 (prettyPrint := false) "key" => fun v : N.Site => (cell v).val
local notation3 (prettyPrint := false) "aux" => fun v : N.Site => Site.size (state v)
local notation3 (prettyPrint := false) "report(" u ")" => reportLayout t.before t.after (base(u)) (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation3 (prettyPrint := false) "source" => routedSourceReports t.cube N cell owns slot label (fun u => report(u))
  host frozen (fun c => suppliedSize N key c) (fun c => guessedSize N key c+siteSize N key c aux)
local notation3 (prettyPrint := false) "prog(" u ")" => t.openInputs (u).val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs
  (d.teams*d.sites) d.entries b host hdr
local notation3 (prettyPrint := false) "rows(" u ")" => t.controlRows (u).val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites)

variable {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}
    (counts : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)
local notation3 (prettyPrint := false) "ret(" u ")" => OpenSuffix.hostImage (base(u)) (readings (out u))
local notation3 (prettyPrint := false) "cs(" u ")" => directoryCells (t.bundleLayout (base(u)) (ctl(u)) d.entries)
  (rows(u)) (report(u)) host (bodyAt(u)) (grouped (t.bundleLayout (base(u)) (ctl(u)) d.entries) host (bodyAt(u)) (ret(u))) (counts u)
local notation3 (prettyPrint := false) "roster(" u "," c ")" => (Packing.BundleDirectory.sourceRows host (c).val).map (bodyAt(u))

set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

/-- The owned output's three fragment lengths come from the candidate's
published directory and the actual retained writer. This holds before a
report tape or any private cell report has been accepted. -/
theorem ReturnedCandidateReports.ownedFrameCounts {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (actual : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F
      original live host hdr body factors bank (b:=b) (gap:=gap) slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) counts (outputs:=outputs) (x:=x) q) (u : Fin (R+1)) (cap : d.candidates ≤ t.cube.maxRows) :
    let m := readings (out u)
    m (base(u)+7)=t.cube.cables ∧ m (base(u)+9)≤t.cube.maxRows ∧ m (base(u)+11)=t.cube.cells := by
  intro m
  have loaded := (site u).input
  rw [actual.literal u] at loaded
  have native := (site u).receipt.native_entry t (site u).placement (f u) (actual.old u) (origin u)
    t.cube.cables t.cube.cells actual.pin actual.subtotal (site u).fresh (site u).gates (site u).outputs
    (site u).width (site u).off (site u).ell (site u).control (site u).profile (site u).claims
    (site u).pad raw (site u).actual loaded
  have kept := (actual.opened.2 u).retained
  have low := kept.primary
  have read (i : ℕ) (hi : i<112) (a : i≠13) (b : i≠46) :
      m (base(u)+i) = readings (site u).published.val.2.2 (base(u)+i) :=
    (kept.lower _ (by omega) (by omega) (by omega)).trans (native.low _ (by omega))
  have dims := (site u).dimensions
  have relocate (i : ℕ) := congrArg (fun base => readings (site u).published.val.2.2 (base+i)) (site u).origin
  exact ⟨(read 7 (by decide) (by decide) (by decide)).trans ((relocate 7).trans dims.2.1),
    (read 9 (by decide) (by decide) (by decide)).le.trans
      ((relocate 9).le.trans (dims.2.2.1.le.trans ((d.directory_length_le pp lp).trans cap))),
    (read 11 (by decide) (by decide) (by decide)).trans ((relocate 11).trans dims.1)⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateAtReturnedSource
section
/-! # The actual returned report certificate of the chosen source prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction
open Diagonal.ExternalSew.Fragments

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open _root_.OAI.Computability.BorderVNP.Cube Physical Tally MeanChoice GroupWeights LocalRow SignedPrep DiagonalTallyPacketEmit
open Crossing Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open Packing.BottomReports DiagonalTallyCellReports DiagonalTallyAllocation ReportDirectory

variable {D w R X r teams pinsCount link inner n : ℕ} {Edge : Type} {G : Wiring R r teams pinsCount link inner n Edge}
    {L : WireLayout (R+1) r link} {header : List Bool} {pin : Fin pinsCount → Bool} (fixed : Block (R+1))
    (t : SignedTaskArena.Layout) {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin t.cube.cells) (recv : A → Fin t.cube.cells) (size : A → ℕ)
    {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout}
    {fields : HeaderExterior L header → (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {bf : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {representative : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap) (positive : 0<t.cube.header.d)
    (site : ∀ z u, CandidateSite (X:=X) t.cube d pp lp raw representative
      (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1),fun p j => readCode (t.cube.header.cap+1) (raw.2 p j))
      group initialBase receiving (pins u) (fields z u) (bf u) (guess u) (pub z u) (mac z u) (reg z u) (mem z u)
      resides key sizes N cell recv size)
    (F : PreparationFrame G L t.cube
      (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1),fun p j => readCode (t.cube.header.cap+1) (raw.2 p j))
      header pin pub mac reg mem)
    (template : Frame) (origin : Fin (R+1) → ℕ)
    {cb lb widthO outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Packing.Inherited.Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (geom : Fields ns t.cube.cables np t.cube.cells cb lb widthO σ)
    (input : HeaderExterior L header → Fin (R+1) → σ → Bool)
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) {b gap : ℕ}
    (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))

local notation3 (prettyPrint := false) "decl" => Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
  (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j))
local notation3 (prettyPrint := false) "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d positive
local notation3 (prettyPrint := false) "owns" => greedyOwner R t.cube.b t.cube.s label recv size
local notation3 (prettyPrint := false) "frozen" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false)
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local notation3 (prettyPrint := false) "report(" x "," u ")" => reportLayout t.before t.after x (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation3 (prettyPrint := false) "source" => routedSourceReports t.cube N cell owns slot label
  (fun u => report(initialBase,u)) host frozen (fun c => suppliedSize N (fun v => (cell v).val) c)
  (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((state v).size)))

variable (builders : F.Builders fixed t.id (greedyOwner R t.cube.b t.cube.s (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive) recv size)) (agree : F.SourceAgreement fixed (routedSourceReports t.cube N cell (greedyOwner R t.cube.b t.cube.s (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive) recv size) slot (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive)
    (fun u : Fin (R+1) => reportLayout t.before t.after initialBase (controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop) host (fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false))
    (fun c => suppliedSize N (fun v => (cell v).val) c) (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((state v).size)))) builders)
  (q : {v : Declared t.cube (greedyOwner R t.cube.b t.cube.s (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive) recv size) (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1)) (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j))) // (routedSourceReports t.cube N cell (greedyOwner R t.cube.b t.cube.s (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive) recv size) slot (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive)
    (fun u : Fin (R+1) => reportLayout t.before t.after initialBase (controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop) host (fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false))
    (fun c => suppliedSize N (fun v => (cell v).val) c) (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((state v).size)))).pins v.val}) (reports : (routedSourceReports t.cube N cell (greedyOwner R t.cube.b t.cube.s (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive) recv size) slot (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive)
    (fun u : Fin (R+1) => reportLayout t.before t.after initialBase (controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop) host (fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false))
    (fun c => suppliedSize N (fun v => (cell v).val) c) (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((state v).size)))).actual q.val.val)
  (publication : F.LookupPublication t)
local notation3 (prettyPrint := false) "slots" =>
  (publication.directory.directory publication.privatePlacement publication.livePlacement).length+t.cube.header.d.choose 2
local notation3 (prettyPrint := false) "operands" => declaredWords t.cube owns decl q.val
local notation3 (prettyPrint := false) "replayZ" => F.replay fixed operands
local notation3 (prettyPrint := false) "full" => (F.sourceEquiv fixed source builders agree).symm ⟨q,reports⟩
local notation3 (prettyPrint := false) "vis" => fun u => (visitsEquiv t.id (pub full.1 u) (mac full.1 u)
  (reg full.1 u) (mem full.1 u)).symm (full.2 u)
local notation3 (prettyPrint := false) "scan" => visitedOwnedScans (ar:=t.cube) vis

set_option maxHeartbeats 2200000
set_option maxRecDepth 8500
set_option autoImplicit false

/-- The candidate selected by the admitted frame on the replay's actual
owned row run is available on the exact control state of this source inverse.
It carries the actual writer, typed source roster and per-team sparse program
used by the same machine before any report check. -/
theorem PreparationFrame.sourceEquiv_returnedCandidate
    (reached : F.CandidateReportsOnReplay (b:=b) (gap:=gap) (outputs:=outputs) fixed t N cell recv size raw positive site template
      (publication.directory.directory publication.privatePlacement publication.livePlacement).length origin
      state siteID edgeID portID geom input original live host hdr body factors slot)
    (common : ∀ u,readings (pub replayZ.1 u) 0=publication.frame)
    (room : t.after.packed ≤ 2^w) (values : CubeConstants.valueBound t.id<2^w)
    (space : t.cube.ReplayRoom w publication.frame)
    (scanner : ∀ u : Fin (R+1),t.cube.ScannerWords (readings (pub replayZ.1 u) 0) u.val (decl).1.val
      (fun j => (F.group j).val) (readings (pub replayZ.1 u)) (F.source replayZ.1 u) (decl).2)
    (constant : ∀ u,CubeConstants.Fields
      (CubeConstants.inArena template t.cube.stop t.cube.n t.cube.b t.cube.h t.cube.K t.cube.s)
      (readings (pub replayZ.1 u) 0) (CubeConstants.idBase t.cube.stop t.cube.n t.cube.b t.cube.h t.cube.K t.cube.s)
      (F.source replayZ.1 u))
    (scheduled : F.group=owns q.val.val.1) :
    ∃ bank : Fin (R+1) → Fin d.entries → ℕ → Bool,
      ∃ digits : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool,
        Nonempty (ReturnedCandidateReports N t cell recv size raw (site full.1) origin state siteID edgeID portID geom
          original live host hdr body factors bank (b:=b) (gap:=gap) slot (ep:=(scan).pub) (em:=(scan).macros)
          (er:=(scan).finalRegs) (out:=(scan).output) digits (outputs:=outputs) (x:=input full.1) q.val.val) := by
  let record (anchor : HeaderExterior L header) (route : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns)
      (run : TeamRows.Returns (Fin (R+1)) t.cube w) :=
    ∃ bank : Fin (R+1) → Fin d.entries → ℕ → Bool,
      ∃ digits : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool,
        Nonempty (ReturnedCandidateReports N t cell recv size raw (site anchor) origin state siteID edgeID portID geom
          original live host hdr body factors bank (b:=b) (gap:=gap) slot (ep:=run.pub) (em:=run.macros)
          (er:=run.finalRegs) (out:=run.output) digits (outputs:=outputs) (x:=input anchor) route)
  exact F.sourceEquiv_recovered_candidate t fixed source builders agree q reports publication template record
    reached common room values space scanner constant scheduled

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateOwnedReadback
section
/-! # The owned lookup and copied subtotal from the candidate's actual signed publisher -/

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

open PackedHistoryCircuit LocalRow Crossing

include template in
/-- The recovered shared transmission installs the lookup deck and preserves the
subtotal of the chosen candidate on its very same owned return. All private
report guesses use the one public candidate writer and the original signed
packet. -/
theorem PreparationFrame.sourceEquiv_candidateOwnedReadback
    {X : ℕ} {D₀ : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {word : Broadcast sa.cube.n sa.cube.header.d sa.cube.header.cap} {representative : ℕ → Fin (R+1)}
    {group₀ : Fin sa.cube.header.d → Fin (R+1)} {base₀ receiving : ℕ} {pins₀ : Pins.Layout}
    {fields₀ : Pins.ProcessorFields pins₀} {copy : BroadcastFrame} {guess : ℕ → Bool}
    {I : Type*} [Fintype I] {host : I → Fin sa.cube.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {depth : ℕ} {P A : Type*} {bits : P → ℕ} {N : Crossing.Network depth P bits} {cell : N.Site → Fin sa.cube.cells}
    {recv : A → Fin sa.cube.cells} {amount : A → ℕ} (u : Fin (R+1))
    (candidate : CandidateSite (X:=X) sa.cube D₀ pp lp word representative decl group₀ base₀ receiving
      pins₀ fields₀ copy guess (pub z.1 u) (mac z.1 u) (reg z.1 u) (mem z.1 u) host key sizes N cell recv amount)
    (sourceRAM : F.source z.1 u=readings candidate.receipt.history.sharedInput)
    (A₀ : StartupArena) {res side blocks cap hdrWidth : ℕ}
    (packet : PositiveFields res side blocks cap sa.cube.teams sa.dim hdrWidth) (previous : Fin 81 → Word w)
    (origin : ℕ)
    (signed : candidate.old=routingExtension (sa.extension (rawAddress A₀ res side blocks cap) u.val hdrWidth previous)
      D₀ origin sa.cube.cables sa.cube.cells)
    (bitsRead : padded (spelling (candidate.profile++DeclarationBits.spelling word) candidate.claims)
      candidate.pad=packet.bits)
    (head : (pub z.1 u 0).val=A₀.frame) (dest : copy.dst=A₀.broadcastBase)
    (size : A₀.header=PositiveFields.width res side blocks cap sa.cube.teams sa.dim hdrWidth)
    (secondary : A₀.next ≤ sa.cube.header.header) {query guesses gates : ℕ}
    (endFit : sa.endAddress w query guesses gates<2^w) (teamCount : sa.cube.teams=R+1)
    (teamsFit : sa.cube.teams<2^w) (widthFit : hdrWidth≤w) (wordPos : 0<w)
    (common : ∀ v,readings (pub z.1 v) 0=publication.frame)
    (room : sa.after.packed ≤ 2^w) (values : CubeConstants.valueBound sa.id<2^w)
    (replayRoom : sa.cube.ReplayRoom w publication.frame)
    (words : ∀ v : Fin (R+1), SharedCubeWords sa decl F.group v.val (readings (pub z.1 v)) (F.source z.1 v) entries)
    (scheduled : F.group=owners q.val.val.1) (demand : ℕ)
    (capacity : (CubeVisits.teamList (data).axis sa.cube.header.blocks numbering u.val).length ≤ sa.p.report.vertices)
    (digitsFit : Tally.argumentWidth sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s ≤ sa.p.report.cubeWidth) :
    (pub full.1 u 0).val=A₀.frame ∧
      CubePacket.WordPrepared (gadgetLookup sa (pub full.1 u) numbering u.val demand data)
        sa.id (pub full.1 u) (visited u).owned.val.2.2 ∧
      HeaderSeed sa packet (pub full.1 u) (rawAddress A₀ res side blocks cap) u.val (visited u).owned.val.2.2 := by
  obtain ⟨H,f,writer,rows,handoff⟩ := publication.replayedOwnership sa fixed S F B q template common room values
    replayRoom (fun v => (words v).scanner) (fun v => (words v).fields template)
  have receipt := F.replay_observed_owned sa fixed S B q template slots f writer rows handoff scheduled
  have seed := candidate.sharedHeaderSeed sa A₀ packet previous origin u.val signed bitsRead head dest size secondary
    endFit teamsFit (by rw [teamCount]; exact u.isLt) widthFit wordPos
  have copied := writer.returned_header_seed sa A₀ packet (F.frame z.1) handoff receipt u
    candidate.receipt.history.sharedInput head size secondary seed (fun j _ => congrFun sourceRAM j)
  have deck := writer.returned_gadget_lookup sa (F.frame z.1) handoff receipt u demand ((words u).lookup _)
    room capacity digitsFit
  let ok (fam : TeamRows.Returns (Fin (R+1)) sa.cube w) :=
    (fam.pub u 0).val=A₀.frame ∧ CubePacket.WordPrepared (gadgetLookup sa (fam.pub u) numbering u.val demand data)
      sa.id (fam.pub u) (fam.output u) ∧ HeaderSeed sa packet (fam.pub u)
      (rawAddress A₀ res side blocks cap) u.val (fam.output u)
  exact (congrArg ok (F.sourceEquiv_owned_history fixed S B agree q reports)).mpr ⟨head,deck,copied⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedSiteOwnedReadback
section
/-! # Native lookup and header at the calendar's attained signed sites -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Evaluator RoutingISA.Transmission RoutingISA.Evaluator.SignedPrep
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment JointHeader PackedHistoryCircuit LocalRow Crossing
open DiagonalTallyPacketEmit FiniteEvaluator
open scoped BigOperators

variable {R r t d link inner n w volume : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (skeleton : WireLayout (R+1) r link) (header : List Bool) (task : SignedTaskArena.Layout)
    (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)
    (frame receivingBase : ℕ) (owner : ℕ → Fin (R+1)) (word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
    (pub : HeaderExterior skeleton header → Fin (R+1) → Arg → Word w)
    (mac : HeaderExterior skeleton header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior skeleton header → Fin (R+1) → Bank w) (mem : HeaderExterior skeleton header → Fin (R+1) → Memory w)
    {I : Type*} [Fintype I] (host : I → Fin task.cube.cells) (key : I ↪ ℕ) (sizes : I → ℕ)
    {dim : ℕ} {P A : Type*} {bits : P → ℕ} [Fintype A] (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells)
    (label : Fin task.cube.cells → Label (task.cube.n+1) task.cube.header.d) (recv : A → Fin task.cube.cells) (amount : A → ℕ)

set_option quotPrecheck false
local notation "ar" => task.cube
local notation3 (prettyPrint := false) "decl" => Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) word.1))
  (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "grp" => declaredTeam ar decl label recv amount R
local notation3 (prettyPrint := false) "own" => greedyOwner R task.cube.b task.cube.s label recv amount
local notation "count" => (D.directory pp lp).length
local notation "total" => count+task.cube.header.d.choose 2
local notation "X" => HeaderExterior skeleton header
local notation3 (prettyPrint := false) "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation3 (prettyPrint := false) "BF" u => G.transferFrame u skeleton.header (dst u)

variable (wire : WireLayout (R+1) r link) (same : wire.header=skeleton.header)
local notation3 (prettyPrint := false) "back" => (HeaderExterior.changeLayout skeleton wire same header).symm


set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

local notation3 (prettyPrint := false) "atSite(" x "," u ")" => CandidateSite («X»:=volume) ar D pp lp word owner decl grp frame receivingBase
    (PL u) (G.processorFields u pin (Subtype.val x) (ib u) (hb u) (sb u)) (BF u) (guess u) (pub x u) (mac x u)
    (reg x u) (mem x u) host key sizes N cell recv amount

open RoutingISA.SignedTaskArena Physical.NativeLedger RoutingISA.Evaluator.SignedPrep
open DiagonalTallyCellReports

variable {res : ℕ} (arena : ProcessorSlots.StartupArena)
    (packet : PositiveFields res task.cube.n task.cube.header.d task.cube.header.cap task.cube.teams task.dim w)
    (previous : Fin 81 → VPVNP.BurstRAM.Word w) (origin fresh gates outputs field off ell ctl : ℕ)
    (fixed : Routing.Block (R+1))
    (source : SourceReports task.cube (greedyOwner R task.cube.b task.cube.s label recv amount))
    (F : PreparationFrame G wire task.cube (Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) word.1)) (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (word.2 p j))) header pin (pub ∘ (HeaderExterior.changeLayout skeleton wire same header).symm) (mac ∘ (HeaderExterior.changeLayout skeleton wire same header).symm) (reg ∘ (HeaderExterior.changeLayout skeleton wire same header).symm) (mem ∘ (HeaderExterior.changeLayout skeleton wire same header).symm))
    (B : F.Builders fixed task.id (greedyOwner R task.cube.b task.cube.s label recv amount)) (agree : F.SourceAgreement fixed source B)
    (q : {v : Declared task.cube (greedyOwner R task.cube.b task.cube.s label recv amount) (Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) word.1)) (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (word.2 p j))) // source.pins v.val}) (reports : source.actual q.val.val)

local notation3 (prettyPrint := false) "rawBase" => rawAddress arena res task.cube.n task.cube.header.d task.cube.header.cap
local notation3 (prettyPrint := false) "old(" u ")" => routingExtension (task.extension rawBase (Fin.val u) w previous)
  D origin task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "payload" => declaredWords ar own decl q.val
local notation3 (prettyPrint := false) "replayed" => F.replay fixed payload
local notation3 (prettyPrint := false) "full" => (F.sourceEquiv fixed source B agree).symm ⟨q,reports⟩
local notation3 (prettyPrint := false) "visited" u => (visitsEquiv task.id ((pub ∘ back) full.1 u)
  ((mac ∘ back) full.1 u) ((reg ∘ back) full.1 u) ((mem ∘ back) full.1 u)).symm (full.2 u)
local notation3 (prettyPrint := false) "banks" => bankData q.val.val.2 task.cube.header.packetBase task.cube.singleBank
local notation3 (prettyPrint := false) "numbers" => Fin.valEmbedding ∘ own q.val.val.1

/-- On the actually attained signed site, decode the raw copied header and the native
lookup without introducing a separate execution of the geometry interpreter. The
extra observations on the returned trace can include its 37 signed control fields. -/
theorem PreparationFrame.SelectedLookupSites.signedOwnedReadback
    {Trace : HeaderExterior skeleton header → Fin (R+1) → Type}
    (state : ∀ x u, Trace x u → RoutingISA.Bank w × VPVNP.BurstRAM.Memory w)
    (charge : ∀ x u, Trace x u → ℕ × ℕ)
    (tail : ∀ (x : HeaderExterior skeleton header) (u : Fin (R+1)), atSite(x,u) → Trace x u → Prop)
    (chosen : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase
      owner word pub mac reg mem host key sizes N cell label recv amount wire same (fun x u site =>
        ∃ trace : Trace x u,
          site.OnReturn old(u) fresh gates outputs field off ell ctl (List.ofFn packet.profile)
              (DiagonalTallyRAM.broadcast w packet.rawCounts) 0 (state x u trace).1 (state x u trace).2
              (charge x u trace).1 (charge x u trace).2 ∧ tail x u site trace))
    (cube : word=packet.cube) (valid : declarationInRange word) (axes : task.cube.header.a=task.cube.n+1)
    (base : frame=arena.frame) (size : arena.header=PositiveFields.width res task.cube.n task.cube.header.d
      task.cube.header.cap task.cube.teams task.dim w)
    (secondary : arena.next ≤ task.cube.header.header) {query guesses reader : ℕ}
    (endFit : task.endAddress w query guesses reader<2^w) (space : task.after.packed≤2^w)
    (teamCount : task.cube.teams=R+1) (teamsFit : task.cube.teams<2^w) (wordPos : 0<w)
    (values : CubeConstants.valueBound task.id<2^w) (room : task.cube.ReplayRoom w frame)
    (u : Fin (R+1)) (destination : dst u=arena.broadcastBase)
    (demand : ℕ)
    (capacity : (CubeVisits.teamList (banks).axis task.cube.header.blocks numbers u.val).length≤task.p.report.vertices)
    (digits : Tally.argumentWidth task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s≤task.p.report.cubeWidth) :
    (((pub ∘ back) full.1 u) 0).val=arena.frame ∧
      CubePacket.WordPrepared (gadgetLookup task ((pub ∘ back) full.1 u) numbers u.val demand banks)
        task.id ((pub ∘ back) full.1 u) (visited u).owned.val.2.2 ∧
      HeaderSeed task packet ((pub ∘ back) full.1 u) rawBase u.val (visited u).owned.val.2.2 := by
  let x := back (replayed).1
  let candidate := chosen.site x u
  obtain ⟨r,attained,_⟩ := chosen.attained x u
  have headerRead : padded (spelling (candidate.profile++DeclarationBits.spelling word) candidate.claims)
      candidate.pad=packet.bits := by
    rw [show candidate.profile=List.ofFn packet.profile from attained.copiedProfile,
      show candidate.claims=DiagonalTallyRAM.broadcast w packet.rawCounts from attained.copiedClaims,
      show candidate.pad=0 from attained.padding,cube]
    exact packet.bits_eq_emitted.symm
  have fields := chosen.sharedCubeWords (fun y j => by
    obtain ⟨r,assigned,_⟩ := chosen.attained y j
    exact ⟨previous,origin,task.cube.cables,task.cube.cells,rawBase,w,assigned.oldWords⟩) valid axes space
  have groups := F.groupMap ar label recv amount chosen.projection.groupNumber q.val
  exact F.sourceEquiv_candidateOwnedReadback task fixed source B agree q reports chosen.publication (task.lookupFrame 0)
    u candidate (chosen.projection.image (replayed).1 u) arena packet previous origin attained.oldWords headerRead
    (candidate.origin.trans base) destination size secondary endFit teamCount teamsFit le_rfl wordPos
    (chosen.commonFrame (replayed).1) space values room (fields (replayed).1) groups demand capacity digits

end TeamContraction

end BorderVNP
end Computability
end OAI
end
