-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0161
import OAI.Fused.W0093
import OAI.Fused.W0162
import OAI.Fused.W0159
import OAI.Fused.W0138
import OAI.Fused.W0158
import OAI.Fused.W0080
import OAI.Fused.W0084
import OAI.Fused.W0090

-- SOURCE OAI.Computability.BorderVNP.DiagonalRoutedBareOwnerHistory
section
/-! # The reconstructed exterior and owner scan on the literal issued native prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open Cube.Physical RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve dim tally : ℕ} {ar : CubeArena.Layout}
    {Edge Hist : Type} (gen : Fragment IO) (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve ar.n ar.header.d (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s) (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve ar.n ar.header.d (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s) (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : RawBroadcast ar,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
variable {gen id G pub reg pin L headerWidth code args fixed hw size base fit B}
local notation3 (prettyPrint := false) "FieldsAt" => PreparedFields (Fin d → Bool) Hist
  (Fin ((R+1)*dim*tally) → Bool) Route Report

/-- The pinned preparation and issued bare tuple carry the identical exterior and full
joint native owner history. This also applies to empty teams. -/
theorem routedBareTuple_owner_observation (f : FieldsAt) :
    let z := routedBareTuple routed f
    let source := (routed f.1 f.2.1 f.2.2.2.1).symm ⟨f.2.2.1,f.2.2.2.2⟩
    z.1.val=source.2.1.val ∧
      PinStart.ownedVisits (ar:=ar) (fun u => (B z.1 u).start) z.2 =
        pinnedOwnedHistory G args pin L fixed hw size base fit ar headerWidth U ib hb sb guess id f.1
          (code f.2.1) f.2.2.2.1 source := by
  constructor <;> rfl

end TeamContraction.ProcessorSlots.BootedPinStart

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
theorem PreparationFrame.ReturnedOwnershipAt.onOriginal {origin : HeaderExterior L header}
    {x y : Exterior R r link → Bool} {template : DiagonalTallyPacketEmit.Frame} {count : ℕ}
    {v : NativeAssignments.Routed (b:=sa.cube.b) (s:=sa.cube.s) owners}
    {before after : TeamRows.Returns (Fin (R+1)) sa.cube w}
    (real : F.ReturnedOwnershipAt sa origin x template count v before) (same : y=x ∧ after=before) :
    F.ReturnedOwnershipAt sa origin y template count v after := by
  obtain ⟨rfl,rfl⟩ := same
  exact real

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBareTupleReportCut
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # The assigned report on the literal bare decoder return -/

namespace TeamContraction.ProcessorSlots.BootedPinStart

open Cube.Physical RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve dim tally : ℕ} {ar : CubeArena.Layout}
    {Edge Hist : Type} (gen : Fragment IO) (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve ar.n ar.header.d (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s) (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve ar.n ar.header.d (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s) (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : RawBroadcast ar,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
variable {gen id G pub reg pin L headerWidth code args fixed hw size base fit B}
local notation3 (prettyPrint := false) "FieldsAt" => PreparedFields (Fin d → Bool) Hist
  (Fin ((R+1)*dim*tally) → Bool) Route Report

open DiagonalTallyCellReports

/-- A cut on this pinned routed inverse belongs to precisely the native prefix reconstructed by
the bare decoder, including its original pin guesses and visited report bank. -/
theorem routedBareTuple_reportCut (f : FieldsAt) (u : Fin (R+1)) {l : ReportLayout}
    {cs : List (ReportCell l)} (rows : ReportAssignments cs)
    (cut : pinnedReportCutAt G args pin L fixed hw size base fit ar headerWidth U ib hb sb guess id
      f.1 (code f.2.1) f.2.2.2.1 ((routed f.1 f.2.1 f.2.2.2.1).symm ⟨f.2.2.1,f.2.2.2.2⟩) u rows) :
    let z := routedBareTuple routed f
    ∃ cur desc, Nonempty (ReportArgumentCut (((B z.1 u).start).visited (z.2 u)).reports rows cur desc) :=
  cut

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBareAssignmentReturns
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Reconstructing chronological report assignments from all pointwise cuts -/

namespace TeamContraction.ProcessorSlots.BootedPinStart

open Cube.Physical RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve dim tally : ℕ} {ar : CubeArena.Layout}
    {Edge Hist : Type} (gen : Fragment IO) (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve ar.n ar.header.d (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s) (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve ar.n ar.header.d (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s) (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : RawBroadcast ar,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
variable {gen id G pub reg pin L headerWidth code args fixed hw size base fit B}
local notation3 (prettyPrint := false) "FieldsAt" => PreparedFields (Fin d → Bool) Hist
  (Fin ((R+1)*dim*tally) → Bool) Route Report

open DiagonalTallyCellReports

/-- The report cuts on the individual native prefixes of all original field tuples. -/
abbrev BareAssignmentReturns
    (key : ∀ (i : Fin d → Bool) (q : Hist), (Σ v : Route q, Report i q v) → Fin (R+1) → ReportInputKey)
    :=
  PLift (∀ (f : FieldsAt) (u : Fin (R+1)), let z := routedBareTuple routed f
    ∃ cur desc, Nonempty (ReportArgumentCut (((B z.1 u).start).visited (z.2 u)).reports
      ((key f.1 f.2.1 ⟨f.2.2.1, f.2.2.2.2⟩ u).2.2) cur desc))

/-- Assemble the chronological returns when every original source point supplies its own prior report. -/
noncomputable def bareReturnPackageOfPointCuts
    (key : ∀ (i : Fin d → Bool) (q : Hist), (Σ v : Route q, Report i q v) → Fin (R+1) → ReportInputKey)
    (cuts : ∀ (i : Fin d → Bool) (q : Hist) (c : Fin ((R+1)*dim*tally) → Bool)
        (v : Route q) (rs : Report i q v) (u : Fin (R+1)),
      pinnedReportCutAt G args pin L fixed hw size base fit ar headerWidth U ib hb sb guess id i (code q) c
        ((routed i q c).symm ⟨v,rs⟩) u ((key i q ⟨v,rs⟩ u).2.2)) : BareAssignmentReturns routed key :=
  PLift.up <| fun (f : FieldsAt) (u : Fin (R+1)) =>
    let k := key f.1 f.2.1 ⟨f.2.2.1,f.2.2.2.2⟩ u
    routedBareTuple_reportCut (ar:=ar) (B:=B) (code:=code) (Route:=Route) (Report:=Report) routed f u k.2.2
      (cuts f.1 f.2.1 f.2.2.2.1 f.2.2.1 f.2.2.2.2 u)

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedIssuedGeometry
section
/-! # The source-specific marked geometry at an actual returned candidate -/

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


open SignedTaskArena FragmentRows GeometryAdvice
local notation3 (prettyPrint := false) "directories" => SignedTaskArena.GeometryDirectories.mk
  t.p.sorted t.p.padded t.p.stops t.p.bundlePayload t.p.bundleInverse
set_option maxRecDepth 6500
set_option maxHeartbeats 2600000

/-- Every actual control and report return on the recovered source reads the
emitted owner's original frame, public packet, descriptor ranks and host banks.
The supplied rows are those from the reached source's native storage. -/
theorem ReturnedCandidateReports.issuedGeometry {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (actual : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F
      original live host hdr body factors bank (b:=b) (gap:=gap) slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) counts (outputs:=outputs) (x:=x) q)
    (u : Fin (R+1))
    (advance : Returns SignedPrep.controls (ep u) (em u) (er u) (out u))
    (reportRun : Returns prepareCellReports (ep u) (em u) advance.val.2.1 advance.val.2.2)
    {banks : CellBanks.Layout} {cur : ReportCursor} {desc : ℕ}
    (alloc : ReportAllocation t.before t.after banks (report(u)) (cs(u)) cur)
    (seed : PreparedReportInput (ep u) advance.val.2.2 (cs(u)) cur desc)
    (startBank : banks.bankStart=t.cube.cellBank) (stride : banks.stride=t.cube.cellStride)
    {fresh fieldHeader gates words bitWidth column : ℕ}
    (dest : origin u=Allocation.dest fresh fieldHeader gates words bitWidth)
    (start : base(u)+112≤fresh) (cap : t.cube.cells≤t.p.report.cells)
    (whole : t.cube.cables*3+(Packing.RoutingOutputs.count t.cube.cables t.cube.cells d.entries (d.teams*d.sites)+
      ((t.cube.cells+(d.entries+t.cube.cells))+(37+(column+2*t.p.padded)))) ≤ words)
    (top : t.cube.header.header=Allocation.stop fresh fieldHeader gates words bitWidth w)
    (sorted : t.p.sorted=ctl(u)+37+column)
    (markers : (directories).MarkerBounds t.cube.cells (readings (site u).geometry))
    (boot : readings (site u).geometry (base(u)+30)=w ∧ readings (site u).geometry (base(u)+14)=t.before.limit ∧
      readings (site u).geometry (base(u)+89)=(t.tasks 0 0 0 0).tasks) :
    let sourceWords := grouped (t.bundleLayout (base(u)) (ctl(u)) d.entries) host (bodyAt(u)) (ret(u))
    IssuedGeometry t u.val (ep u 0).val (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites) w
      (readings (site u).geometry) sourceWords (readings advance.val.2.2) (readings reportRun.val.2.2) := by
  exact (site u).issued_report_geometry N t cell recv size raw u host (bodyAt(u)) (counts u)
    (actual.opened.2 u) (actual.place u) (actual.low u) (actual.reserve u) advance alloc seed reportRun
    dest start cap whole top sorted markers startBank stride (actual.space u) boot

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedGeometryOnPrefix
section
/-! # The returned candidate's control frame on the original joint prefix -/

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
variable {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}
    (counts : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)

open CompactMachine CellMacro.Generator TeamContraction.JointHeader TeamContraction.ProcessorSlots
open SignedTaskArena Physical.NativeAssignments GeometryAdvice Evaluator.ScheduleClock

set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

variable {n : ℕ} (U : Fin (R+1) → PinStart SparseExterior.driver n w) (active : PinStart.JointPrefix t.id U)
    (u : Fin (R+1))

local notation3 (prettyPrint := false) "V" => PinStart.visits t.id U (active u)
local notation3 (prettyPrint := false) "mp" => (V).reports.val.2.2
local notation3 (prettyPrint := false) "core" => (U u).pub
local notation3 (prettyPrint := false) "code" => install SparseExterior.driver n (U u).routines
local notation3 (prettyPrint := false) "sc" => FragmentRows.Layout.fromFrame (core 0).val (readings mp)
local notation3 (prettyPrint := false) "steps" => (argumentVisitsEquiv core code (V).reports.val.2.1 mp).symm (V).arguments
local notation3 (prettyPrint := false) "up" => receiving+7*d.candidates
local notation3 (prettyPrint := false) "dst" => Allocation.dest up (site u).profile.length (site u).gates (site u).outputs (site u).width
local notation3 (prettyPrint := false) "dataRows" => (d.directory pp lp).length


local notation3 (prettyPrint := false) "bodyAt(" u ")" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (bank u j)
local notation3 (prettyPrint := false) "report(" u ")" => reportLayout t.before t.after (base(u)) (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation3 (prettyPrint := false) "nativeControl" => (V).controls.val.2.2
local notation3 (prettyPrint := false) "input" => OpenSuffix.hostImage (base(u)) (readings (V).owned.val.2.2)
local notation3 (prettyPrint := false) "sourceWords" => grouped (t.bundleLayout (base(u)) (ctl(u)) d.entries)
  host (bodyAt(u)) input
local notation3 (prettyPrint := false) "scan" => t.controlRows u.val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites)
local notation3 (prettyPrint := false) "rows₀" => directoryCells (t.bundleLayout (base(u)) (ctl(u)) d.entries) scan
  (report(u)) host (bodyAt(u)) sourceWords (counts u)
local notation3 (prettyPrint := false) "directories" => SignedTaskArena.GeometryDirectories.mk
  t.p.sorted t.p.padded t.p.stops t.p.bundlePayload t.p.bundleInverse

/-- The returned source supplies the typed geometry on this arbitrary physical
prefix, including its original report memory and unchanged private packet
body. Only the public frame address and original owned memory are identified. -/
theorem ReturnedCandidateReports.issuedGeometryOnPrefix
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (actual : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F
      original live host hdr body factors bank (b:=b) (gap:=gap) slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) counts (outputs:=outputs) (x:=x) q)
    (pubAt : (ep u 0).val=(core 0).val) (owned : out u=(V).owned.val.2.2)

    {banks : CellBanks.Layout} {cur : ReportCursor} {desc : ℕ}
    (alloc : ReportAllocation t.before t.after banks (report(u)) rows₀ cur)
    (seed : PreparedReportInput core nativeControl rows₀ cur desc)
    (startBank : banks.bankStart=t.cube.cellBank) (stride : banks.stride=t.cube.cellStride)
    {fresh fieldHeader gates words bitWidth column : ℕ}
    (dest : origin u=Allocation.dest fresh fieldHeader gates words bitWidth)
    (start : base(u)+112≤fresh) (cap : t.cube.cells≤t.p.report.cells)
    (whole : t.cube.cables*3+(Packing.RoutingOutputs.count t.cube.cables t.cube.cells d.entries (d.teams*d.sites)+
      ((t.cube.cells+(d.entries+t.cube.cells))+(37+(column+2*t.p.padded)))) ≤ words)
    (top : t.cube.header.header=Allocation.stop fresh fieldHeader gates words bitWidth w)
    (sorted : t.p.sorted=ctl(u)+37+column)
    (markers : (directories).MarkerBounds t.cube.cells (readings (site u).geometry))
    (boot : readings (site u).geometry (base(u)+30)=w ∧ readings (site u).geometry (base(u)+14)=t.before.limit ∧
      readings (site u).geometry (base(u)+89)=(t.tasks 0 0 0 0).tasks) :
    IssuedGeometry t u.val (core 0).val (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites) w
      (readings (site u).geometry) sourceWords (readings nativeControl) (readings mp) := by
  have stage := actual.opened.2 u
  rw [pubAt,owned] at stage
  exact (site u).issued_report_geometry N t cell recv size raw u host (bodyAt(u)) (counts u)
    stage (actual.place u) (actual.low u) (actual.reserve u) (V).controls alloc seed (V).reports
    dest start cap whole top sorted markers startBank stride (actual.space u) boot

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateReportTaskImage
section
/-! # The marked source packet consumed by the issued report -/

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

open GeometryAdvice

/-- Scalar operands and marker bounds of the selected source packet, all
read on its original profile RAM. -/
structure ReportTaskImage (task : SignedTaskArena.Layout) (entries activePorts base origin word : ℕ)
    (mem : ℕ → ℕ) : Prop where
  /-- Extents of the complete published packet, including the inverse ranks. -/
  extents : ∃ fresh cap gates outputs field column,
    origin=Allocation.dest fresh cap gates outputs field ∧ base+112≤fresh ∧
    task.cube.cells≤task.p.report.cells ∧
    task.cube.cables*3+(Packing.RoutingOutputs.count task.cube.cables task.cube.cells entries activePorts+
      ((task.cube.cells+(entries+task.cube.cells))+(37+(column+2*task.p.padded))))≤outputs ∧
    task.cube.header.header=Allocation.stop fresh cap gates outputs field word ∧
    task.p.sorted=controlsBase origin task.cube.cables task.cube.cells entries activePorts+37+column
  /-- Stored ranks in the selected descriptor section. -/
  markers : (SignedTaskArena.GeometryDirectories.mk task.p.sorted task.p.padded task.p.stops
    task.p.bundlePayload task.p.bundleInverse).MarkerBounds task.cube.cells mem
  /-- Early physical task words retained on this same memory. -/
  words : mem (base+30)=word ∧ mem (base+14)=task.before.limit ∧ mem (base+89)=(task.tasks 0 0 0 0).tasks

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
variable {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}
    (counts : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)

open CompactMachine CellMacro.Generator TeamContraction.JointHeader TeamContraction.ProcessorSlots
open SignedTaskArena Physical.NativeAssignments GeometryAdvice Evaluator.ScheduleClock

set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

section OriginalReport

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

local notation3 (prettyPrint := false) "ret(" u ")" => OpenSuffix.hostImage (base(u)) (readings (out u))
local notation3 (prettyPrint := false) "cs(" u ")" => directoryCells (t.bundleLayout (base(u)) (ctl(u)) d.entries)
  (rows(u)) (report(u)) host (bodyAt(u)) (grouped (t.bundleLayout (base(u)) (ctl(u)) d.entries) host (bodyAt(u)) (ret(u))) (counts u)

/-- The original local control and report visit already provide the physical
geometry used by its private argument, before an argument return exists. -/
theorem issuedGeometryOnReport
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (publication : CandidateReportPublication N t cell recv size raw site origin siteID portID F original live
      (outputs:=outputs) (x:=x) (b:=b) (gap:=gap))
    (opening : CandidateReportOpening N t cell recv size raw site origin state host hdr body factors slot q
      (b:=b) (ep:=ep) (em:=em) (er:=er) (out:=out))
    (u : Fin (R+1))
    (advance : Returns SignedPrep.controls (ep u) (em u) (er u) (out u))
    (reportRun : Returns prepareCellReports (ep u) (em u) advance.val.2.1 advance.val.2.2)
    {banks : CellBanks.Layout} {cur : ReportCursor} {desc : ℕ}
    (alloc : ReportAllocation t.before t.after banks (report(u)) (cs(u)) cur)
    (seed : PreparedReportInput (ep u) advance.val.2.2 (cs(u)) cur desc)
    (startBank : banks.bankStart=t.cube.cellBank) (stride : banks.stride=t.cube.cellStride)
    (packet : ReportTaskImage t d.entries (d.teams*d.sites) (base(u)) (origin u) w (readings (site u).geometry)) :
    let sourceWords := grouped (t.bundleLayout (base(u)) (ctl(u)) d.entries) host (bodyAt(u)) (ret(u))
    IssuedGeometry t u.val (ep u 0).val (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites) w
      (readings (site u).geometry) sourceWords (readings advance.val.2.2) (readings reportRun.val.2.2) := by
  obtain ⟨fresh,cap,gates,words,field,column,dest,low,fits,total,stop,sorted⟩ := packet.extents
  exact (site u).issued_report_geometry N t cell recv size raw u host (bodyAt(u)) (counts u)
    (opening.2 u) (publication.place u) (publication.low u) (publication.reserve u) advance alloc seed reportRun
    dest low fits total stop sorted packet.markers startBank stride (publication.space u) packet.words

end OriginalReport

variable {n : ℕ} (U : Fin (R+1) → PinStart SparseExterior.driver n w) (active : PinStart.JointPrefix t.id U)
    (u : Fin (R+1))

local notation3 (prettyPrint := false) "V" => PinStart.visits t.id U (active u)
local notation3 (prettyPrint := false) "mp" => (V).reports.val.2.2
local notation3 (prettyPrint := false) "core" => (U u).pub
local notation3 (prettyPrint := false) "code" => install SparseExterior.driver n (U u).routines
local notation3 (prettyPrint := false) "sc" => FragmentRows.Layout.fromFrame (core 0).val (readings mp)
local notation3 (prettyPrint := false) "steps" => (argumentVisitsEquiv core code (V).reports.val.2.1 mp).symm (V).arguments
local notation3 (prettyPrint := false) "up" => receiving+7*d.candidates
local notation3 (prettyPrint := false) "dst" => Allocation.dest up (site u).profile.length (site u).gates (site u).outputs (site u).width
local notation3 (prettyPrint := false) "dataRows" => (d.directory pp lp).length


local notation3 (prettyPrint := false) "bodyAt(" u ")" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (bank u j)
local notation3 (prettyPrint := false) "report(" u ")" => reportLayout t.before t.after (base(u)) (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation3 (prettyPrint := false) "nativeControl" => (V).controls.val.2.2
local notation3 (prettyPrint := false) "input" => OpenSuffix.hostImage (base(u)) (readings (V).owned.val.2.2)
local notation3 (prettyPrint := false) "sourceWords" => grouped (t.bundleLayout (base(u)) (ctl(u)) d.entries)
  host (bodyAt(u)) input
local notation3 (prettyPrint := false) "scan" => t.controlRows u.val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites)
local notation3 (prettyPrint := false) "rows₀" => directoryCells (t.bundleLayout (base(u)) (ctl(u)) d.entries) scan
  (report(u)) host (bodyAt(u)) sourceWords (counts u)
local notation3 (prettyPrint := false) "directories" => SignedTaskArena.GeometryDirectories.mk
  t.p.sorted t.p.padded t.p.stops t.p.bundlePayload t.p.bundleInverse

/-- Before any sparse argument has been constructed, the earlier report
publication and reached opening already give its complete native geometry
on the original team's two consecutive control and report returns. -/
theorem issuedGeometryOnPublishedPrefix
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (publication : CandidateReportPublication N t cell recv size raw site origin siteID portID F original live
      (outputs:=outputs) (x:=x) (b:=b) (gap:=gap))
    (opening : CandidateReportOpening N t cell recv size raw site origin state host hdr body factors slot q
      (b:=b) (ep:=fun z => (U z).pub) (em:=fun z => install SparseExterior.driver n (U z).routines)
      (er:=fun z => (PinStart.visits t.id U (active z)).owned.val.2.1)
      (out:=fun z => (PinStart.visits t.id U (active z)).owned.val.2.2))
    {banks : CellBanks.Layout} {cur : ReportCursor} {desc : ℕ}
    (alloc : ReportAllocation t.before t.after banks (report(u)) rows₀ cur)
    (seed : PreparedReportInput core nativeControl rows₀ cur desc)
    (startBank : banks.bankStart=t.cube.cellBank) (stride : banks.stride=t.cube.cellStride)
    (packet : ReportTaskImage t d.entries (d.teams*d.sites) (base(u)) (origin u) w (readings (site u).geometry)) :
    IssuedGeometry t u.val (core 0).val (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites) w
      (readings (site u).geometry) sourceWords (readings nativeControl) (readings mp) := by
  exact issuedGeometryOnReport N t cell recv size raw site origin state siteID portID F original live
    host hdr body factors bank slot counts publication opening u (V).controls (V).reports alloc seed startBank stride packet

/-- On the original report and owned return, one geometry packet supplies
every descriptor bound and startup word used by the sparse argument. -/
theorem ReturnedCandidateReports.issuedGeometryFromPacket
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (actual : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F
      original live host hdr body factors bank (b:=b) (gap:=gap) slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) counts (outputs:=outputs) (x:=x) q)
    (pubAt : (ep u 0).val=(core 0).val) (owned : out u=(V).owned.val.2.2)

    {banks : CellBanks.Layout} {cur : ReportCursor} {desc : ℕ}
    (alloc : ReportAllocation t.before t.after banks (report(u)) rows₀ cur)
    (seed : PreparedReportInput core nativeControl rows₀ cur desc)
    (startBank : banks.bankStart=t.cube.cellBank) (stride : banks.stride=t.cube.cellStride)
    (packet : ReportTaskImage t d.entries (d.teams*d.sites) (base(u)) (origin u) w (readings (site u).geometry)) :
    IssuedGeometry t u.val (core 0).val (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites) w
      (readings (site u).geometry) sourceWords (readings nativeControl) (readings mp) := by
  obtain ⟨fresh,cap,gates,words,field,column,dest,low,fits,total,stop,sorted⟩ := packet.extents
  exact actual.issuedGeometryOnPrefix N t cell recv size raw site origin state siteID edgeID portID F original live
    host hdr body factors bank slot counts U active u pubAt owned alloc seed startBank stride
    dest low fits total stop sorted packet.markers packet.words

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReportTaskAtSite
section
/-! # Transferring the returned source geometry to the original selected site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Packing VPVNP.BurstRAM

/-- Task, source directory, frame and original RAM determine the full packet
read at the physical site of a retained lookup. -/
theorem ReportTaskImage.atSite {w : ℕ} {task selected : SignedTaskArena.Layout}
    {directory installed : Directory.Layout} {frame base origin : ℕ} {site physical : Memory w}
    (same : task=selected) (dirs : directory=installed) (pointer : frame=base)
    (retained : site=physical)
    (packet : ReportTaskImage selected installed.entries (installed.teams*installed.sites)
      base origin w (readings physical)) :
    ReportTaskImage task directory.entries (directory.teams*directory.sites)
      frame origin w (readings site) := by
  cases same
  cases dirs
  cases pointer
  cases retained
  exact packet

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalIssuedGeometryTerm
section
/-! # The issued geometry of a returned signed report

The operands of `issuedGeometryOnReport` occur in the publication, opening,
allocation and returned machine records. Recover them from those records
when applying the theorem to the installed calendar. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Lean Meta Elab Term in
/-- Match the machine indices of the ordinary theorem against the original
eight records in its native argument. -/
private def geometryFromReturn (publication opening team advance run alloc seed image : Expr) : MetaM Expr := do
  let head ← mkConstWithFreshMVarLevels ``issuedGeometryOnReport
  forallTelescope (← inferType head) fun xs _ => do
    let mut assigned : Std.HashMap FVarId Expr := {}
    for (name, supplied) in [(`publication,publication),(`opening,opening),(`u,team),
      (`advance,advance),(`reportRun,run),(`alloc,alloc),(`seed,seed),(`packet,image)] do
      let some input ← xs.findM? fun x => return (← x.fvarId!.getDecl).userName == name |
        throwError "missing ordinary geometry operand {name}"
      assigned := assigned.insert input.fvarId! supplied
      let template ← inferType input
      let some predicate := template.getAppFn.constName? | continue
      let some native ← whnfUntil (← inferType supplied) predicate |
        throwError "the original {name} is not a {predicate}"
      unless ← isDefEq template.getAppFn native.getAppFn do throwError "native geometry universe mismatch"
      for formal in template.getAppArgs, concrete in native.getAppArgs do
        if formal.isFVar then assigned := assigned.insert formal.fvarId! concrete
    let mut done := #[]
    for x in xs do
      let field := (← x.fvarId!.getDecl).userName
      if let some arg := assigned[x.fvarId!]? then
        done := done.push arg
      else
        let ty := (← inferType x).replaceFVars (xs.extract 0 done.size) done
        if field == `bank || field == `counts then
          let zero ← forallTelescopeReducing ty fun ys target => do
            unless target.isConstOf ``Bool do throwError "unexpected native empty bank codomain"
            mkLambdaFVars ys (Lean.mkConst ``Bool.false)
          done := done.push zero
        else if field == `startBank || field == `stride then
          let some eq ← whnfUntil ty ``Eq | throwError "expected the selected allocation equality"
          done := done.push (← mkEqRefl eq.getAppArgs[1]!)
        else
          throwError "native publication, opening and images did not recover {field}"
    return mkAppN head done

open Lean Meta Elab Term in
/-- Apply the geometry theorem to the actual publication, opening, team, control
return, report return, allocation, seed and task image at a signed report.
Its initial bank and sample functions are both constantly false. -/
elab (name := originalIssuedGeometry) "originalIssuedGeometry% " xs:ident,* : term => do
  let fields ← xs.getElems.mapM (fun x => return (← getLocalDeclFromUserName x.getId).toExpr)
  let #[publication,opening,team,advance,run,alloc,seed,image] := fields |
    throwError "expected two report records, the returned team, its physical runs, allocation, seed and task image"
  geometryFromReturn publication opening team advance run alloc seed image

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalAdmittedFrameOwnedState
section
/-! # Reading the native ownership return on the source of an admitted frame -/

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
variable (allowed : RawBroadcast sa.cube → Prop) (template : DiagonalTallyPacketEmit.Frame) (entries : ℕ)
    (F : AdmittedPinnedFrames G args live L fixed hw size base fit sa.cube width U ib hb sb pinWidth sa.id
      owners S rawPin profile claim allowed template entries)

local notation3 (prettyPrint := false) "wire" => F.wire
local notation3 (prettyPrint := false) "extent" => F.extent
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
local notation3 (prettyPrint := false) "sourceBroadcast(" x ")" => routeBroadcast sa.cube owners x
set_option maxHeartbeats 700000
set_option maxRecDepth 9000

/-- The actual source ownership return reconstructed for this proposed
route and report. It records the public registers and the full native trace,
register bank, and memory on the admitted broadcast. -/
noncomputable def AdmittedPinnedFrames.sourceOwnedState
    (honest : ∀ q : Routed (b:=sa.cube.b) (s:=sa.cube.s) owners, allowed (routeBroadcast sa.cube owners q).val)
    (q : {v : Routed (b:=sa.cube.b) (s:=sa.cube.s) owners // S.pins v}) (reports : S.actual q.val) (u : Fin (R+1)) :
    (Arg → Word w) × List (TeamRAM.Event w) × Bank w × Memory w :=
    let c := routeBroadcast sa.cube owners q.val
    let original := (PreparationFrame.sourceEquiv (G:=G) (L:=wire (sourceBroadcast(q.val)).val) (ar:=sa.cube)
      (decl:=decodedBroadcast sa.cube (sourceBroadcast(q.val)).val) (header:=head (sourceBroadcast(q.val)).val) (pin:=live)
      (pub:=pubAt (sourceBroadcast(q.val)).val) (mac:=macAt (sourceBroadcast(q.val)).val) (reg:=regAt (sourceBroadcast(q.val)).val) (mem:=memAt (sourceBroadcast(q.val)).val)
      (id:=sa.id) (owners:=owners) fixed S (F.frame (sourceBroadcast(q.val)) (honest q.val)) (F.builder (sourceBroadcast(q.val)) (honest q.val))
      (F.source (sourceBroadcast(q.val)) (honest q.val))).symm
      ⟨⟨⟨q.val,(decoded_routeBroadcast sa.cube owners q.val).symm⟩,q.property⟩,reports⟩
    let v := (visitsEquiv sa.id (pubAt c.val original.1 u) (macAt c.val original.1 u)
      (regAt c.val original.1 u) (memAt c.val original.1 u)).symm (original.2 u)
    (pubAt c.val original.1 u,v.owned.val)

/-- Restoring the admitted frame's report preparation gives the exact
ownership return observed on its source-equivalence inverse. -/
theorem AdmittedPinnedFrames.pinned_ownedSourceState
    (checked : ∀ c, ParsedPreCall G args live L fixed hw size base fit width U ib hb sb pinWidth sa.id rawPin
      ⟨profile,c,claim⟩ → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : Routed (b:=sa.cube.b) (s:=sa.cube.s) owners, allowed (routeBroadcast sa.cube owners q).val)
    (q : {v : Routed (b:=sa.cube.b) (s:=sa.cube.s) owners // S.pins v}) (reports : S.actual q.val) (u : Fin (R+1)) :
    let E := F.preparations G args live L fixed hw size base fit sa.cube width U ib hb sb pinWidth sa.id owners S
      rawPin profile claim allowed template entries checked honest
    pinnedOwnedStateAt G args live L fixed hw size base fit sa width U ib hb sb pinWidth rawPin profile claim
      (E.symm ⟨q,reports⟩) u = F.sourceOwnedState G args live L fixed hw size base fit sa width U ib hb sb pinWidth
      owners S rawPin profile claim allowed template entries honest q reports u := by
  have seen := routedPinnedPreparations_ownedState G args live L fixed hw size base fit sa width U ib hb sb pinWidth
    owners S rawPin profile claim F.wire F.extent allowed checked honest F.frame F.builder F.source q reports u
  dsimp only [AdmittedPinnedFrames.preparations, AdmittedPinnedFrames.sourceOwnedState]
  dsimp only at seen
  with_reducible exact seen

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalAdmittedSourceIssuance
section
/-! # Ownership and the retained site evidence at a single admitted route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports
open SignedTaskArena

variable {R r t d link inner n w reserve dim tally : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (live : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
    (hw : 0<w) (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (sa : SignedTaskArena.Layout)
variable (width : L.header=PositiveFields.width reserve sa.cube.n sa.cube.header.d
      (declarationCap sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.s) (R+1) dim tally)
    {gen : Fragment IO}
    (U : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w)
    (ib hb sb : Fin (R+1) → ℕ)
    (pinWidth : ∀ x u, (U x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)
    (owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks → Selector sa.cube.n sa.cube.K sa.cube.h) → Fin sa.cube.header.d → Fin (R+1))
    (S : SourceReports sa.cube owners) (rawPin : Fin d → Bool)
    (profile : Fin reserve → Bool) (claim : Fin ((R+1)*dim*tally) → Bool)

variable (allowed : RawBroadcast sa.cube → Prop) (template : DiagonalTallyPacketEmit.Frame) (entries : ℕ)
    (F : AdmittedPinnedFrames G args live L fixed hw size base fit sa.cube width U ib hb sb pinWidth sa.id
      owners S rawPin profile claim allowed template entries)

set_option maxHeartbeats 700000
set_option maxRecDepth 9000

/-- The admitted source is the source of its chosen frame, with the same
builder and report assignment. This identifies the source state used by
a selected site's native prefix issuer. -/
theorem AdmittedPinnedFrames.sourceOwnedState_at
    (honest : ∀ q : Routed (b:=sa.cube.b) (s:=sa.cube.s) owners, allowed (routeBroadcast sa.cube owners q).val)
    (q : {v : Routed (b:=sa.cube.b) (s:=sa.cube.s) owners // S.pins v}) (reports : S.actual q.val) (u : Fin (R+1)) :
    let c := routeBroadcast sa.cube owners q.val
    let lifted : {v : Declared sa.cube owners (decodedBroadcast sa.cube c.val) // S.pins v.val} :=
      ⟨⟨q.val,(decoded_routeBroadcast sa.cube owners q.val).symm⟩,q.property⟩
    F.sourceOwnedState G args live L fixed hw size base fit sa width U ib hb sb pinWidth owners S rawPin profile claim
        allowed template entries honest q reports u =
      (F.frame c (honest q.val)).sourceOwnedAt fixed S (F.builder c (honest q.val)) (F.source c (honest q.val))
        lifted reports u := by
  dsimp only [AdmittedPinnedFrames.sourceOwnedState,PreparationFrame.sourceOwnedAt]

local notation3 (prettyPrint := false) "PF(" c "," l "," e ")" =>
  pinnedBroadcastFrame G args live L fixed hw size base fit sa.cube width U ib hb sb pinWidth rawPin profile claim c l e

/-- The lookup sites and replay evidence retained when the admitted frames
were selected belong to the exact frame whose ownership return the decoder
recovers. Both may be eliminated together at the canonical broadcast. -/
theorem AdmittedPinnedFrames.selectOwnedSource
    (K : ∀ (c : CheckedBroadcast sa.cube) (_ : allowed c.val) (l : WireLayout (R+1) r link)
      (e : l.header=L.header) (frame : PF(c.val,l,e)), frame.Builders fixed sa.id owners → Prop)
    (held : ∀ c a, K c a (F.wire c.val) (F.extent c.val) (F.frame c a) (F.builder c a))
    (honest : ∀ q : Routed (b:=sa.cube.b) (s:=sa.cube.s) owners, allowed (routeBroadcast sa.cube owners q).val)
    (q : {v : Routed (b:=sa.cube.b) (s:=sa.cube.s) owners // S.pins v}) (reports : S.actual q.val) (u : Fin (R+1)) :
    let c := routeBroadcast sa.cube owners q.val
    let a := honest q.val
    let lifted : {v : Declared sa.cube owners (decodedBroadcast sa.cube c.val) // S.pins v.val} :=
      ⟨⟨q.val,(decoded_routeBroadcast sa.cube owners q.val).symm⟩,q.property⟩
    K c a (F.wire c.val) (F.extent c.val) (F.frame c a) (F.builder c a) ∧
      F.sourceOwnedState G args live L fixed hw size base fit sa width U ib hb sb pinWidth owners S rawPin profile claim
        allowed template entries honest q reports u =
      (F.frame c a).sourceOwnedAt fixed S (F.builder c a) (F.source c a) lifted reports u := by
  exact ⟨held _ _,F.sourceOwnedState_at G args live L fixed hw size base fit sa width U ib hb sb pinWidth owners S
    rawPin profile claim allowed template entries honest q reports u⟩

variable {G args live L fixed hw size base fit width U ib hb sb pinWidth owners S rawPin profile claim allowed template entries}

/-- Project the physical source directly from a concrete admitted frame
family. The task layout fixes its ID table while the selected family supplies
the pin dictionary, site layout, source reports, and actual builder. -/
theorem AdmittedPinnedFrames.sourceOwnerView
    (honest : ∀ q : Routed (b:=sa.cube.b) (s:=sa.cube.s) owners, allowed (routeBroadcast sa.cube owners q).val)
    (q : {v : Routed (b:=sa.cube.b) (s:=sa.cube.s) owners // S.pins v}) (reports : S.actual q.val) (u : Fin (R+1)) :
    let c := routeBroadcast sa.cube owners q.val
    let lifted : {v : Declared sa.cube owners (decodedBroadcast sa.cube c.val) // S.pins v.val} :=
      ⟨⟨q.val,(decoded_routeBroadcast sa.cube owners q.val).symm⟩,q.property⟩
    F.sourceOwnedState G args live L fixed hw size base fit sa width U ib hb sb pinWidth owners S rawPin profile claim
        allowed template entries honest q reports u =
      (F.frame c (honest q.val)).sourceOwnedAt fixed S (F.builder c (honest q.val)) (F.source c (honest q.val))
        lifted reports u :=
  F.sourceOwnedState_at G args live L fixed hw size base fit sa width U ib hb sb pinWidth
    owners S rawPin profile claim allowed template entries honest q reports u

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalAdmittedCanonicalSource
section
/-! # The registered native ownership return on a uniform source family -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports
open SignedTaskArena

variable {R r t d link inner n w reserve dim tally : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (live : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
    (hw : 0<w) (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (sa : SignedTaskArena.Layout)
variable (width : L.header=PositiveFields.width reserve sa.cube.n sa.cube.header.d
      (declarationCap sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.s) (R+1) dim tally)
    {gen : Fragment IO}
    (U : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w)
    (ib hb sb : Fin (R+1) → ℕ)
    (pinWidth : ∀ x u, (U x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)
    (owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks → Selector sa.cube.n sa.cube.K sa.cube.h) → Fin sa.cube.header.d → Fin (R+1))
    {Shape : Type} (sources : Shape → SourceReports sa.cube owners) {physical uniform : Shape} (rawPin : Fin d → Bool)
    (profile : Fin reserve → Bool) (claim : Fin ((R+1)*dim*tally) → Bool)

variable (allowed : RawBroadcast sa.cube → Prop) (template : DiagonalTallyPacketEmit.Frame) (entries : ℕ)
    (F : AdmittedPinnedFrames G args live L fixed hw size base fit sa.cube width U ib hb sb pinWidth sa.id
      owners (sources physical) rawPin profile claim allowed template entries)

variable {G args live L fixed hw size base fit width U ib hb sb pinWidth owners rawPin profile claim allowed template entries}

/-- Equality of the two ownership observations on the same proposed
report tape, spelling the second one on the installed common frame. -/
def AdmittedPinnedFrames.OwnedStateOnUniform (alignment : physical=uniform)
    (honest : ∀ q : Routed (b:=sa.cube.b) (s:=sa.cube.s) owners, allowed (routeBroadcast sa.cube owners q).val)
    (q : {v : Routed (b:=sa.cube.b) (s:=sa.cube.s) owners // (sources physical).pins v})
    (reports : (sources physical).actual q.val) (u : Fin (R+1)) : Prop :=
    let c := routeBroadcast sa.cube owners q.val
    let ok := honest q.val
    let issued := F.frame c ok
    let b := F.builder c ok
    let agreement := (congrArg (fun f => issued.SourceAgreement fixed (sources f) b) alignment).mp (F.source c ok)
    let lifted : {v : Declared sa.cube owners (decodedBroadcast sa.cube c.val) // (sources uniform).pins v.val} :=
      ⟨⟨q.val,(decoded_routeBroadcast sa.cube owners q.val).symm⟩,
        (congrArg (fun f => (sources f).pins q.val) alignment).mp q.property⟩
    let tape := cast (congrArg (fun f => (sources f).actual q.val) alignment) reports
    F.sourceOwnedState G args live L fixed hw size base fit sa width U ib hb sb pinWidth owners (sources physical)
        rawPin profile claim allowed template entries honest q reports u =
      issued.sourceOwnedAt fixed (sources uniform) b agreement lifted tape u

set_option maxHeartbeats 1000000 in
/-- The checked builder and the common report directory recover the original
owned event list, public arguments, final registers and memory. -/
theorem AdmittedPinnedFrames.uniformSourceOwnerView (alignment : physical=uniform)
    (honest : ∀ q : Routed (b:=sa.cube.b) (s:=sa.cube.s) owners, allowed (routeBroadcast sa.cube owners q).val)
    (q : {v : Routed (b:=sa.cube.b) (s:=sa.cube.s) owners // (sources physical).pins v})
    (reports : (sources physical).actual q.val) (u : Fin (R+1)) : F.OwnedStateOnUniform sa sources alignment honest q reports u := by
  cases alignment
  exact F.sourceOwnerView sa honest q reports u

/-- The native ownership observations of one issued report tuple. -/
structure UniformOwnedReadback (w : ℕ) where
  /-- Original processor's public arguments, event trace, registers and RAM. -/
  original : (Arg → Word w) × List (TeamRAM.Event w) × Bank w × Memory w
  /-- The same observation supplied by the checked common-frame builder. -/
  source : (Arg → Word w) × List (TeamRAM.Event w) × Bank w × Memory w
  /-- Restoring the issued tuple preserves all four components. -/
  restored : original=source

/-- Return the two named physical observations and their checked agreement
without exposing the type parameters of the entire calendar in the result type. -/
noncomputable def AdmittedPinnedFrames.uniformOwnedReadback (alignment : physical=uniform)
    (honest : ∀ q : Routed (b:=sa.cube.b) (s:=sa.cube.s) owners, allowed (routeBroadcast sa.cube owners q).val)
    (q : {v : Routed (b:=sa.cube.b) (s:=sa.cube.s) owners // (sources physical).pins v})
    (reports : (sources physical).actual q.val) (u : Fin (R+1)) : UniformOwnedReadback w :=
    let c := routeBroadcast sa.cube owners q.val
    let ok := honest q.val
    let issued := F.frame c ok
    let b := F.builder c ok
    let agreement := (congrArg (fun f => issued.SourceAgreement fixed (sources f) b) alignment).mp (F.source c ok)
    let lifted : {v : Declared sa.cube owners (decodedBroadcast sa.cube c.val) // (sources uniform).pins v.val} :=
      ⟨⟨q.val,(decoded_routeBroadcast sa.cube owners q.val).symm⟩,
        (congrArg (fun f => (sources f).pins q.val) alignment).mp q.property⟩
    let tape := cast (congrArg (fun f => (sources f).actual q.val) alignment) reports
    ⟨F.sourceOwnedState G args live L fixed hw size base fit sa width U ib hb sb pinWidth owners (sources physical)
        rawPin profile claim allowed template entries honest q reports u,
      issued.sourceOwnedAt fixed (sources uniform) b agreement lifted tape u,
      F.uniformSourceOwnerView sa sources alignment honest q reports u⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end
