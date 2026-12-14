-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0095
import OAI.Fused.W0144
import OAI.Fused.W0119
import OAI.Fused.W0143
import OAI.Fused.W0138
import OAI.Fused.W0127b
import OAI.Fused.W0110
import OAI.Fused.W0081
import OAI.Fused.W0039
import OAI.Fused.W0012
import OAI.Fused.B0374x1
import OAI.Fused.W0136

-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalIssuedExtras
section
/-! # The issued supplemental array is unchanged by the native report assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open DiagonalTallyCellReports DiagonalTallyAllocation
open scoped Classical

/-- A physical source and its selected report assignment have the same
supplemental bindings at every global address, including unowned cells.
Each owned key uses the unique compact index given by the true allocation. -/
theorem SameReportCells.seedExtras_eq {l k : ReportLayout} {cs : List (ReportCell l)} {ds : List (ReportCell k)}
    (same : SameReportCells cs ds) {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout} {q : ReportCursor}
    (allocated : ReportAllocation pre post banks l cs q) :
    seedExtras cs q=seedExtras ds q := by
  classical
  have saved := same.source_allocation allocated
  obtain ⟨layout,clear⟩ := same
  subst k
  let proposed : ReportAssignments cs := ⟨ds,clear.symm⟩
  let ix (i : Fin cs.length) : Fin ds.length := Fin.cast proposed.length.symm i
  have num (i : Fin cs.length) : ds[ix i].number=cs[i].number := by
    have raw := congrArg ReportCell.number (proposed.row_eq i)
    exact raw
  funext c
  by_cases h : ∃ i : Fin cs.length, cs[i].number=c
  · obtain ⟨i,hi⟩ := h
    rw [←hi,allocated.seedExtras_owned i,←num i,saved.seedExtras_owned (ix i)]
    change _ = bindingRows ds[ix i].bundles (ds[ix i].localStart ((proposed.val.take i.val).foldl (fun cur r => r.after cur) q))
    rw [proposed.take_cursor i.val q]
    exact (assigned_bindingRows proposed i _).symm
  · have missing : ¬∃ j : Fin ds.length, ds[j].number=c := by
      rintro ⟨j,hit⟩
      let i := Fin.cast proposed.length j
      exact h ⟨i,(num i).symm.trans hit⟩
    simp only [seedExtras,dite_eq_right h,dite_eq_right missing]

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalMatchedHostScanTerm
section
/-! # Reading the registered route on the rows actually returned by the writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open BorderVNP.Cube Cube.Physical Cube.Physical.NativeAssignments

/-- The shared row equality restores the first matching predicate on the actual output.
The owner equality then reindexes the same assignment and its physical observation together. -/
theorem registeredHostScanAtReturnedRows {R w : ℕ} {ar : CubeArena.Layout}
    {registered resident : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) →
      Fin ar.header.d → Fin (R+1)}
    {decl : LengthDeclaration ar.n ar.header.d} {actual original : Symbols ar.header.d → List Bool}
    {group : Fin ar.header.d → Fin (R+1)} {owned : TeamRows.Returns (Fin (R+1)) ar w}
    (names : registered=resident) (received : Matching ar resident decl original)
    (rows : actual=original) (seen : ObservedOwned ar decl group owned resident actual received.val)
    {claim : Routed (b:=ar.b) (s:=ar.s) registered → Prop}
    (read : ∀ mat : Matching ar registered decl actual, ObservedOwned ar decl group owned registered actual mat.val →
      claim mat.val) : claim (received.val.atRegisteredOwner names) :=
  let matched : Matching ar resident decl actual := ⟨received.val, received.property.1, received.property.2.trans rows.symm⟩
  registeredHostScan (claim:=claim) names matched seen read

open Lean Meta Elab Term
open private replayParameters replayParameter from OAI.Fused.W0144

/-- Specialize the route transport to the owner, arena, original row and returned row carried
by the native observation. The remaining argument is the reader on the registered assignment. -/
elab "actualRegisteredHostScan% " owner:term:max received:term:max equal:term:max report:term:max : term => do
  let names ← elabTerm owner none
  let old ← elabTerm received none
  let rows ← elabTerm equal none
  let seen ← elabTerm report none
  let some owners ← whnfUntil (← inferType names) ``Eq | throwError "expected the original owner equality"
  let some same ← whnfUntil (← inferType rows) ``Eq | throwError "expected the returned row equality"
  let fields ← replayParameters seen ``ObservedOwned
  let parameters := #[← replayParameter fields `R, ← replayParameter fields `w, ← replayParameter fields `ar,
    owners.getAppArgs[1]!, owners.getAppArgs[2]!, ← replayParameter fields `decl,
    same.getAppArgs[1]!, same.getAppArgs[2]!, ← replayParameter fields `group, ← replayParameter fields `F,
    names, old, rows, seen]
  return mkAppN (Lean.mkConst ``registeredHostScanAtReturnedRows) parameters

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSparsePlacementEvidence
section
/-! # Native source placement retained together with the issued cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM CellPacket CellPacketGeometry.History.Native CellDispatch CompactMachine CellSparse

variable {Key Slot : Type} {C n : ℕ}

/-- The marker-indexed geometric directory which generated a sparse source.
The retained physical field includes the restored exterior and all signed
report bits on the same cell. -/
abbrev SavedSparsePlacement (directory : CellPacketGeometry.SiteWords.Directory Key Slot (C+1))
    (logical : ℕ → CellInput) : Type :=
  PLift (∃ (places : Fin (C+1) → Placed Slot) (extras : ℕ → List Record) (fields : ℕ → SparseExterior.Field),
    TypedBatch.SourceShape places directory ∧
    logical=fun i => SparseExterior.logicalCell (Terminal.placeAt places i) (extras i) (fields i))

/-- Preserve the recorded destination ordinals and exact source received from
the sparse call generator in one copy of the geometric report data. -/
def savedSparsePlacement (directory : CellPacketGeometry.SiteWords.Directory Key Slot (C+1))
    (places : Fin (C+1) → Placed Slot) (shape : TypedBatch.SourceShape places directory)
    (patch : ℕ → Placed Slot) (placed : patch=Terminal.placeAt places) (extras : ℕ → List Record)
    (fields : ℕ → SparseExterior.Field) (logical : ℕ → CellInput)
    (generated : logical=fun i => SparseExterior.logicalCell (patch i) (extras i) (fields i)) :
    SavedSparsePlacement directory logical :=
  ⟨⟨places,extras,fields,shape,placed ▸ generated⟩⟩

namespace PinStart

open BorderVNP.Cube
variable {T dim box lanes candidates symbols w : ℕ} {X Y : Type}
    {KeyAt SlotAt : Y → Type} {cellsAt : Y → ℕ}

/-- The physical marker and sparse field record for one original team. -/
def savedPlacementAt (directory : (f : Y) → CellPacketGeometry.SiteWords.Directory
    (KeyAt f) (SlotAt f) (cellsAt f+1))
    (id : TableEntry dim box lanes candidates symbols → ℕ) (U : X → Fin (T+1) → PinStart SparseExterior.driver n w)
    (f : Y) (z : Σ x, JointPrefix id (U x)) (u : Fin (T+1)) (native : SparseSource id (U z.1) (z.2 u)) : Type :=
  SavedSparsePlacement (directory f) native.logicalAt

/-- The saved placement for each team depends on the selected original
history and on the exact sparse source from that native return. -/
def savedPlacements (directory : (f : Y) → CellPacketGeometry.SiteWords.Directory
    (KeyAt f) (SlotAt f) (cellsAt f+1))
    (id : TableEntry dim box lanes candidates symbols → ℕ) (U : X → Fin (T+1) → PinStart SparseExterior.driver n w)
    (f : Y) (z : Σ x, JointPrefix id (U x)) (native : (u : Fin (T+1)) → SparseSource id (U z.1) (z.2 u)) : Type :=
  (u : Fin (T+1)) → savedPlacementAt directory id U f z u (native u)

end PinStart

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateControlTests
section
/-! # The control return equation on the actual signed candidate writers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube Physical Scatter TeamRows DiagonalTallyPacketEmit FiniteEvaluator Evaluator
open BorderVNP.Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open NativeIntervals HostAddress VPVNP.MotifBase Diagonal.ExternalSew
open BottomReports BundleSort Diagonal.ExternalSew.FieldExport

open MeanChoice LabelIndex RoutingOutputs.NativeDemands LocalRow CubeHeaderInstall
open PackedHistoryCircuit Evaluator.SignedPrep Cube.HostScatter
open scoped Classical

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    (task : SignedTaskArena.Layout)
    {group : Fin task.cube.header.d → Fin (R+1)}
    {F : TeamRows.Returns (Fin (R+1)) task.cube w}
    {owners : (Packet task.cube.n task.cube.header.d task.cube.header.blocks → Selector task.cube.n task.cube.K task.cube.h) →
      Fin task.cube.header.d → Fin (R+1)}
    {template : Frame} {id : TableEntry task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s → ℕ} {count : ℕ}


variable {dim sites ports cellBits lenBits geometryBits geoOrigin next gap bankBits broadcast frame X : ℕ}
    {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ} (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin ports)
    (fields : Fields sites task.cube.cables ports task.cube.cells cellBits lenBits geometryBits σ)
    (x : Fin (R+1) → σ → Bool) (original : Fin D.entries ↪ N.Site) (live : (Fin D.teams × Fin D.sites) ↪ P)
    (bounds : D.DestinationBounds) (shape : Fin D.entries → BottomReports.BundleSort.Shape)
    (valid : VPVNP.VerifierNetwork.Frame σ Unit) (raw : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
    (hd : 0<task.cube.header.d)
local notation3 (prettyPrint := false) "ar" => task.cube
local notation3 (prettyPrint := false) "decl" => Prod.mk (Fin.ofNat ((ar).n+1) (readCode ((ar).n+1) raw.1))
  (fun (p : Sym2 (Fin (ar).header.d)) (j : Fin ((ar).n+1)) => readCode ((ar).header.cap+1) (raw.2 p j))
local notation3 (prettyPrint := false) "ls" => NativeDemands.rows N cell edgeID portID D original live gap
local notation3 (prettyPrint := false) "receiver" => NativeDemands.receiver N cell edgeID portID D original live gap bounds
local notation3 (prettyPrint := false) "widths" => fun i : Fin (ls).length => (ls)[i.val].width
local notation3 (prettyPrint := false) "labels" => meanPackedLabel N cell receiver widths (List.finRange (ar).cells) (ar).n (ar).header.d hd
local notation3 (prettyPrint := false) "ord" => NativeDemands.cableOrder N cell edgeID
local notation3 (prettyPrint := false) "tables" => bases geoOrigin (ar).cables (ar).cells D.entries
local notation3 (prettyPrint := false) "ctrl" => controlsBase geoOrigin (ar).cables (ar).cells D.entries (D.teams*D.sites)
local notation3 (prettyPrint := false) "pr" => privateLayout frame geoOrigin (ar).cables (ar).cells D.entries D.description gap
local notation3 (prettyPrint := false) "il" => signedChooserLayout (ar) frame geoOrigin
local notation3 (prettyPrint := false) "banks" => (ar).cellWriter frame ctrl (decl).1
local notation3 (prettyPrint := false) "headers" => geometryHeaders fields (siteID ∘ original) D.description (bankConfig banks gap valid) shape
local notation3 (prettyPrint := false) "oldPtrs" => siteID ∘ original
local notation3 (prettyPrint := false) "livePtrs" => portID ∘ live ∘ finProdFinEquiv.symm

variable {I : Type} [Fintype I] {host : I → Fin task.cube.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {F₀ : (u : Fin (R+1)) → Pins.ProcessorFields (pins u)} (bf : Fin (R+1) → BroadcastFrame)
    {guess : Fin (R+1) → ℕ → Bool} {reg : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}
    (site : ∀ u, CandidateSite (X:=X) task.cube D pp lp raw owner
       (Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) raw.1))
         (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (raw.2 p j))) group frame next (pins u) (F₀ u) (bf u) (guess u)
      (H u).pub (H u).macros (reg u) (mem u) host key sizes N cell (NativeDemands.receiver N cell edgeID portID D original live gap bounds)
        (fun i : Fin (NativeDemands.rows N cell edgeID portID D original live gap).length =>
            (NativeDemands.rows N cell edgeID portID D original live gap)[i.val].width))
local notation3 (prettyPrint := false) "W(" u ")" => (site u).receipt.history
local notation3 (prettyPrint := false) "before(" u ")" => (site u).geometry
local notation3 (prettyPrint := false) "mid(" u ")" => (site u).middle
local notation3 (prettyPrint := false) "published(" u ")" => (site u).published.val.2.2
local notation3 (prettyPrint := false) "dir(" u ")" => readings (site u).receipt.labeling.val.2.2
local notation3 (prettyPrint := false) "rawP(" u ")" => Directory.ISA.placement (readings (mid(u))) (pr).raw
local notation3 (prettyPrint := false) "liveP(" u ")" => Directory.ISA.placement (readings (mid(u))) (tables).livePairs
local notation3 (prettyPrint := false) "hdr(" u ")" => fun i : Fin D.entries =>
  geometryHeader (Retains.id N) siteID fields (x:=x u) pr (readings (W(u)).dataInput) (ar).hostDirectory original i
    (shape i).copies (shape i).fine (shape i).incoming (shape i).cap

local notation3 (prettyPrint := false) "reported" => fun j : Fin D.entries => (shape j).header
  ((ar).cellBank+(cell (original j)).val*(ar).cellStride+
    (NativeDemands.destination N cell edgeID portID D original live gap (.inl j)).2)
  (siteBase N cell (cell (original j)) siteID aux ⟨original j,rfl⟩)

set_option maxRecDepth 8000
set_option maxHeartbeats 3500000

/-- The joint owned return on the true per-team candidate site has exactly
the padding test of the frozen packet. Its actual pre-interval memory is
recovered from the executed chooser rather than chosen as an extra column. -/
theorem SharedWriters.candidate_control_tests (writer : SharedWriters f g src)
    (q : NativeAssignments.Routed (b:=(ar).b) (s:=(ar).s) owners)
    (symbols : SymbolFrame g (src anchor) (ar).header.blocks (ar).K (ar).h decl group)
    (handoff : OwnedHandoff f g src (ar) decl group template id count F)
    (receipt : ObservedOwned (ar) decl group F owners (f.receivedRows g group) q)
    (common : D.directory pp lp=ls) (shared : ∀ u,src u=readings (W(u)).sharedInput)
    (old : Fin (R+1) → Fin 81 → Word w) (pinned subtotal : ℕ)
    (literal : ∀ u,(site u).old = routingExtension (task.extension pinned (bf u).team subtotal (old u))
      D geoOrigin (ar).cables (ar).cells)
    (address : ∀ u,(site u).control=ctrl) (copyAt : ∀ u,(bf u).dst=broadcast)
    (net : ∀ u, Represents N cell aux siteID edgeID portID fields (x u)) (codes : ∀ c,(fields.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^geometryBits)
    (hk : lenBits≤geometryBits) (wordFit : geometryBits≤w) (positive : 0<(ar).cells)
    (liveWidth : ∀ j, bits (live j)=D.block)
    (img : ∀ u, Image fields oldPtrs livePtrs (x u) geoOrigin (readings (before(u))))
    (placement : ∀ u,(pr).Image (readings (before(u))) D.entries (readings (mid(u))))
    (privateRoom : ∀ u,(pr).Fits w (readings (before(u))))
    (head : ∀ u, Header frame geoOrigin (ar).cables (ar).cells D.entries (readings (before(u))))
    (nativeW : ∀ u, Nonempty (SlottedWriter (ar) D (rawP(u)) (liveP(u)) (pins u) (H u).pub (mid(u)) next host key sizes))
    (scratch : next+7*D.candidates≤geoOrigin) (originFit : geoOrigin<2^w)
    (teams : D.teams≤2^w) (procs : D.processors≤2^w) (fieldFit : D.fields≤2^w) (lit : D.literal<2^w)
    (cells : (ar).cells≤2^w) (strideFit : (ar).cellStride≤2^w)
    (room : task.OpenRoom frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries (2^bankBits) w)
    (payload : ctrl ≤ task.p.bundlePayload) (rank : task.p.bundleInverse=task.p.bundlePayload+2^bankBits)
    (ctrlFit : ∀ i : Fin 37,task.controls i.val < 2^geometryBits)
    (boot : ∀ u, task.OpenFields u.val frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries
      (readings (before(u))))
    (keysFit : (ar).cells < 2^lenBits) (descFit : D.description < 2^geometryBits)
    (scanFit : 2^Nat.clog 2 D.entries*D.description < 2^geometryBits)
    (copies : ∀ i,(shape i).copies < 2^geometryBits)
    (strides : ∀ i,bottomStride ((shape i).fine+(shape i).incoming) (shape i).cap < 2^geometryBits)
    (capacity : ∀ c,suppliedSize N cell c+gap+Directory.DataSlabs.size (cell ∘ original) (fun _ => D.description) c ≤ (ar).cellStride)
    (controls : ∀ u (i : Fin 37),readings (before(u)) (ctrl+i.val)=task.controls i.val)
    (sorted : ∀ u (j : Fin (2^bankBits+2^bankBits)),readings (before(u)) (task.p.bundlePayload+j.val)=
      ParseBatchSort.value (fun v => (CellPacketGeometry.geometry (source (ar).cells bankBits headers)).eval (x u) (.inl (j,v))))
    (packing : ∀ v,load (cablePair ord (crossSrc N cell) (crossDst N cell) labels)
      (crossWidth N cell ∘ (ord).symm) v ≤ (ar).header.blocks*((ar).h*(ar).b)) :
    let prog := fun u : Fin (R+1) => task.openInputs u.val frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites)
      D.entries bankBits (cell ∘ original) reported
    OpenSuffix.ControlFamily prog F.pub F.macros F.finalRegs F.output
      (NativeAssignments.RoutedPins N cell owners (packedSlotEmbedding N cell ord labels (ar).header.blocks ((ar).h*(ar).b) packing) q) ∧
    ∀ u,FrozenControlReadback task (prog u) u.val frame (F.pub u 0).val ctrl (tables).ends (tables).livePairs
      (D.teams*D.sites) D.entries (D.directory pp lp).length w (fun c => suppliedSize N cell c)
      (readings (W(u)).dataInput) (readings (F.output u)) := by
  let mid := fun u => (site u).middle
  let before := fun u => (site u).geometry
  have below : geoOrigin+3*(ar).cables≤(ar).header.header := by
    have bound := room.controlEnd
    dsimp only [controlsBase,bases] at bound
    omega
  have scan (u : Fin (R+1)) :
      ∃ m : Memory w, (il).Image (readings m) (il).count (dir(u)) ∧ (il).Fits w (readings m) ∧
      (il).Fields (readings m) ∧ CableColumns (ar) frame il (readings m) ∧
      (∀ z<(ar).publicBase, dir(u) z=readings (published(u)) z) ∧
      ∃ row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin (ar).cables,
        (∀ e,row (ord e)=edgeID e.val) ∧ PhysicalRows N cell il (readings m) ord row Fin.valEmbedding labels
          (productCode (ar).n (ar).header.d (ar).alphabet rfl) := by
    have frameAt := (site u).origin
    have start := candidate_interval_rows (ar) D N cell aux siteID edgeID portID fields (x u) (net u) codes fieldRoom
      hk wordFit positive original live liveWidth bounds (H u).pub next geoOrigin gap raw (site u) common
      (by simpa only [frameAt] using (nativeW u).some) (img u) (by simpa only [frameAt] using placement u)
      (by simpa only [frameAt] using privateRoom u) (by simpa only [frameAt] using head u) scratch originFit teams procs fieldFit lit cells strideFit below
    obtain ⟨m,im,fit,fields₀,space,lower,row,aligned,physical⟩ := start
    let exactRows (h : ℕ) := PhysicalRows N cell (signedChooserLayout (ar) h geoOrigin) (readings m) ord row
      Fin.valEmbedding labels (productCode (ar).n (ar).header.d (ar).alphabet rfl)
    exact ⟨m,by simpa only [frameAt] using im,by simpa only [frameAt] using fit,by simpa only [frameAt] using fields₀,
      by simpa only [frameAt] using space,lower,row,aligned,Eq.mp (congrArg exactRows frameAt) physical⟩
  choose prev im fits phys space low row aligned rows using scan
  have entered (u : Fin (R+1)) : published(u)=Directory.ISA.publish (mid u) frame next (D.directory pp lp) := by
    simpa only [(site u).origin] using (site u).actual
  have native (u : Fin (R+1)) : NativeEntry (ar) frame ctrl (decl).1 R
      (powerHeaderImage (ar) broadcast (dir(u))) (readings (Directory.ISA.publish (mid u) frame next (D.directory pp lp)))
      (readings (W(u)).dataInput) := by
    have input := (site u).input
    rw [literal u] at input
    have out := (site u).receipt.native_entry task (site u).placement (bf u) (old u) geoOrigin (ar).cables (ar).cells
      pinned subtotal (site u).fresh (site u).gates (site u).outputs (site u).width (site u).off (site u).ell
      (site u).control (site u).profile (site u).claims (site u).pad raw (site u).actual input
    simpa only [(site u).origin,address u,copyAt u,entered u] using out
  have pointers (u : Fin (R+1)) := (site u).input.signed_host_pointers
  have first : frame+112≤next := by simpa only [(site anchor).origin] using (site anchor).placement.rawStart
  have normal (u : Fin (R+1)) : hdr(u)=reported := by
    funext j
    have actualNative := native u
    have retained := actualNative.original_directory D pp lp (mid u) first scratch (by have := room.controlEnd; omega)
    exact NativeDemands.placed_bundle_header N cell aux siteID edgeID portID D original live gap fields (x u) (net u)
      codes fieldRoom frame geoOrigin (ar).hostDirectory (ar).cellBank (ar).cellStride w (readings (before u))
      (readings (mid u)) (readings (W(u)).dataInput) shape liveWidth (img u) (placement u) (privateRoom u) retained.1
      retained.2 j
  have observed := writer.frozen_control_tests_at task N cell aux siteID edgeID portID fields original (live ∘ finProdFinEquiv.symm)
    shape valid il (fun u => readings (prev u)) (fun u => dir(u)) rows im packing before mid x (fun u => published(u))
    (fun u => W(u)) symbols handoff receipt entered (fun u => (site u).receipt.done.emission.demand.ready)
    (fun u => (site u).receipt.done.emission.demand.records) shared fits phys (fun u => (site u).origin.symm) space rfl
    (fun u k hk => by simpa only [signedChooserLayout,entered u] using low u k hk) native
    (fun u => by simpa only [signedChooserLayout,(site u).origin] using pointers u) net codes fieldRoom
    (fun u => published_routing_header pp lp
      (placement u) (head u) first scratch) img room first scratch payload rank ctrlFit boot placement hd keysFit descFit
    scanFit copies strides capacity controls sorted

  let sourceProg := fun u : Fin (R+1) => task.openInputs u.val frame (tables).ends ctrl (tables).livePairs
    (D.teams*D.sites) D.entries bankBits (cell ∘ original) (hdr(u))
  let actualProg := fun u : Fin (R+1) => task.openInputs u.val frame (tables).ends ctrl (tables).livePairs
    (D.teams*D.sites) D.entries bankBits (cell ∘ original) reported
  have same : sourceProg=actualProg := funext fun u => congrArg (task.openInputs u.val frame (tables).ends ctrl
    (tables).livePairs (D.teams*D.sites) D.entries bankBits (cell ∘ original)) (normal u)
  let result := fun (prog : Fin (R+1) → OpenSuffix.Inputs) =>
    OpenSuffix.ControlFamily prog F.pub F.macros F.finalRegs F.output
        (NativeAssignments.RoutedPins N cell owners (packedSlotEmbedding N cell ord labels (ar).header.blocks ((ar).h*(ar).b) packing) q) ∧
      ∀ u,FrozenControlReadback task (prog u) u.val frame (F.pub u 0).val ctrl (tables).ends (tables).livePairs
        (D.teams*D.sites) D.entries (D.directory pp lp).length w (fun c => suppliedSize N cell c)
        (readings (W(u)).dataInput) (readings (F.output u))
  exact Eq.mp (congrArg result same) observed

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateControlCableCast
section
/-! # The signed control test with the original demand and claim indices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube Physical Scatter TeamRows DiagonalTallyPacketEmit FiniteEvaluator Evaluator
open BorderVNP.Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open NativeIntervals HostAddress VPVNP.MotifBase Diagonal.ExternalSew
open BottomReports BundleSort Diagonal.ExternalSew.FieldExport

open MeanChoice LabelIndex RoutingOutputs.NativeDemands LocalRow CubeHeaderInstall
open PackedHistoryCircuit Evaluator.SignedPrep Cube.HostScatter
open scoped Classical

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    (task : SignedTaskArena.Layout)
    {group : Fin task.cube.header.d → Fin (R+1)}
    {F : TeamRows.Returns (Fin (R+1)) task.cube w}
    {owners : (Packet task.cube.n task.cube.header.d task.cube.header.blocks → Selector task.cube.n task.cube.K task.cube.h) →
      Fin task.cube.header.d → Fin (R+1)}
    {template : Frame} {id : TableEntry task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s → ℕ} {count : ℕ}

variable {dim sites ne ports cellBits lenBits geometryBits geoOrigin next gap bankBits broadcast frame X : ℕ}
    {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ} (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin ne) (he : ne = task.cube.cables) (portID : P ↪ Fin ports)
    (fields : Fields sites ne ports task.cube.cells cellBits lenBits geometryBits σ)
    (x : Fin (R+1) → σ → Bool) (original : Fin D.entries ↪ N.Site) (live : (Fin D.teams × Fin D.sites) ↪ P)
    (bounds : D.DestinationBounds) (shape : Fin D.entries → BottomReports.BundleSort.Shape)
    (valid : VPVNP.VerifierNetwork.Frame σ Unit) (raw : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
    (hd : 0<task.cube.header.d)
local notation3 (prettyPrint := false) "fieldAt" => fields.castRect rfl he
local notation3 (prettyPrint := false) "edgeAt" => edgeID.trans (finCongr he).toEmbedding
local notation3 (prettyPrint := false) "ar" => task.cube
local notation3 (prettyPrint := false) "decl" => Prod.mk (Fin.ofNat ((ar).n+1) (readCode ((ar).n+1) raw.1))
  (fun (p : Sym2 (Fin (ar).header.d)) (j : Fin ((ar).n+1)) => readCode ((ar).header.cap+1) (raw.2 p j))
local notation3 (prettyPrint := false) "ls" => NativeDemands.rows N cell edgeID portID D original live gap
local notation3 (prettyPrint := false) "receiver" => NativeDemands.receiver N cell edgeID portID D original live gap bounds
local notation3 (prettyPrint := false) "widths" => fun i : Fin (ls).length => (ls)[i.val].width
local notation3 (prettyPrint := false) "labels" => meanPackedLabel N cell receiver widths (List.finRange (ar).cells) (ar).n (ar).header.d hd
local notation3 (prettyPrint := false) "ord" => NativeDemands.cableOrder N cell edgeID
local notation3 (prettyPrint := false) "tables" => bases geoOrigin (ar).cables (ar).cells D.entries
local notation3 (prettyPrint := false) "ctrl" => controlsBase geoOrigin (ar).cables (ar).cells D.entries (D.teams*D.sites)
local notation3 (prettyPrint := false) "pr" => privateLayout frame geoOrigin (ar).cables (ar).cells D.entries D.description gap
local notation3 (prettyPrint := false) "banks" => (ar).cellWriter frame ctrl (decl).1
local notation3 (prettyPrint := false) "headers" => geometryHeaders fieldAt (siteID ∘ original) D.description (bankConfig banks gap valid) shape
local notation3 (prettyPrint := false) "oldPtrs" => siteID ∘ original
local notation3 (prettyPrint := false) "livePtrs" => portID ∘ live ∘ finProdFinEquiv.symm

variable {I : Type} [Fintype I] {host : I → Fin task.cube.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {F₀ : (u : Fin (R+1)) → Pins.ProcessorFields (pins u)} (bf : Fin (R+1) → BroadcastFrame)
    {guess : Fin (R+1) → ℕ → Bool} {reg : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}
    (site : ∀ u, CandidateSite (X:=X) task.cube D pp lp raw owner
       (Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) raw.1))
         (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (raw.2 p j))) group frame next (pins u) (F₀ u) (bf u) (guess u)
      (H u).pub (H u).macros (reg u) (mem u) host key sizes N cell (NativeDemands.receiver N cell edgeID portID D original live gap bounds)
        (fun i : Fin (NativeDemands.rows N cell edgeID portID D original live gap).length =>
            (NativeDemands.rows N cell edgeID portID D original live gap)[i.val].width))
local notation3 (prettyPrint := false) "W(" u ")" => (site u).receipt.history
local notation3 (prettyPrint := false) "before(" u ")" => (site u).geometry
local notation3 (prettyPrint := false) "mid(" u ")" => (site u).middle
local notation3 (prettyPrint := false) "rawP(" u ")" => Directory.ISA.placement (readings (mid(u))) (pr).raw
local notation3 (prettyPrint := false) "liveP(" u ")" => Directory.ISA.placement (readings (mid(u))) (tables).livePairs
local notation3 (prettyPrint := false) "reported" => fun j : Fin D.entries => (shape j).header
  ((ar).cellBank+(cell (original j)).val*(ar).cellStride+
    (NativeDemands.destination N cell edgeID portID D original live gap (.inl j)).2)
  (siteBase N cell (cell (original j)) siteID aux ⟨original j,rfl⟩)

set_option maxRecDepth 8000
set_option maxHeartbeats 3500000

/-- Run the hardware opener on the allocated cable rectangle. The site, matching
claim, received row widths and packed slot are indexed by the original network's
native demand list. Its geometry frame is transported to the hardware rectangle. -/
theorem SharedWriters.candidate_control_tests_castCables (writer : SharedWriters f g src)
    (q : NativeAssignments.Routed (b:=(ar).b) (s:=(ar).s) owners)
    (symbols : SymbolFrame g (src anchor) (ar).header.blocks (ar).K (ar).h decl group)
    (handoff : OwnedHandoff f g src (ar) decl group template id count F)
    (receipt : ObservedOwned (ar) decl group F owners (f.receivedRows g group) q)
    (common : D.directory pp lp=ls) (shared : ∀ u,src u=readings (W(u)).sharedInput)
    (old : Fin (R+1) → Fin 81 → Word w) (pinned subtotal : ℕ)
    (literal : ∀ u,(site u).old = routingExtension (task.extension pinned (bf u).team subtotal (old u))
      D geoOrigin (ar).cables (ar).cells)
    (address : ∀ u,(site u).control=ctrl) (copyAt : ∀ u,(bf u).dst=broadcast)
    (net : ∀ u, Represents N cell aux siteID edgeAt portID fieldAt (x u)) (codes : ∀ c,((fieldAt).cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^geometryBits)
    (hk : lenBits≤geometryBits) (wordFit : geometryBits≤w) (positive : 0<(ar).cells)
    (liveWidth : ∀ j, bits (live j)=D.block)
    (img : ∀ u, Image fieldAt oldPtrs livePtrs (x u) geoOrigin (readings (before(u))))
    (placement : ∀ u,(pr).Image (readings (before(u))) D.entries (readings (mid(u))))
    (privateRoom : ∀ u,(pr).Fits w (readings (before(u))))
    (head : ∀ u, Header frame geoOrigin (ar).cables (ar).cells D.entries (readings (before(u))))
    (nativeW : ∀ u, Nonempty (SlottedWriter (ar) D (rawP(u)) (liveP(u)) (pins u) (H u).pub (mid(u)) next host key sizes))
    (scratch : next+7*D.candidates≤geoOrigin) (originFit : geoOrigin<2^w)
    (teams : D.teams≤2^w) (procs : D.processors≤2^w) (fieldFit : D.fields≤2^w) (lit : D.literal<2^w)
    (cells : (ar).cells≤2^w) (strideFit : (ar).cellStride≤2^w)
    (room : task.OpenRoom frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries (2^bankBits) w)
    (payload : ctrl ≤ task.p.bundlePayload) (rank : task.p.bundleInverse=task.p.bundlePayload+2^bankBits)
    (ctrlFit : ∀ i : Fin 37,task.controls i.val < 2^geometryBits)
    (boot : ∀ u, task.OpenFields u.val frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries
      (readings (before(u))))
    (keysFit : (ar).cells < 2^lenBits) (descFit : D.description < 2^geometryBits)
    (scanFit : 2^Nat.clog 2 D.entries*D.description < 2^geometryBits)
    (copies : ∀ i,(shape i).copies < 2^geometryBits)
    (strides : ∀ i,bottomStride ((shape i).fine+(shape i).incoming) (shape i).cap < 2^geometryBits)
    (capacity : ∀ c,suppliedSize N cell c+gap+Directory.DataSlabs.size (cell ∘ original) (fun _ => D.description) c ≤ (ar).cellStride)
    (controls : ∀ u (i : Fin 37),readings (before(u)) (ctrl+i.val)=task.controls i.val)
    (sorted : ∀ u (j : Fin (2^bankBits+2^bankBits)),readings (before(u)) (task.p.bundlePayload+j.val)=
      ParseBatchSort.value (fun v => (CellPacketGeometry.geometry (source (ar).cells bankBits headers)).eval (x u) (.inl (j,v))))
    (packing : ∀ v,load (cablePair ord (crossSrc N cell) (crossDst N cell) labels)
      (crossWidth N cell ∘ (ord).symm) v ≤ (ar).header.blocks*((ar).h*(ar).b)) :
    let prog := fun u : Fin (R+1) => task.openInputs u.val frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites)
      D.entries bankBits (cell ∘ original) reported
    OpenSuffix.ControlFamily prog F.pub F.macros F.finalRegs F.output
      (NativeAssignments.RoutedPins N cell owners (packedSlotEmbedding N cell ord labels (ar).header.blocks ((ar).h*(ar).b) packing) q) ∧
    ∀ u,FrozenControlReadback task (prog u) u.val frame (F.pub u 0).val ctrl (tables).ends (tables).livePairs
      (D.teams*D.sites) D.entries (D.directory pp lp).length w (fun c => suppliedSize N cell c)
      (readings (W(u)).dataInput) (readings (F.output u)) := by
  subst ne
  exact writer.candidate_control_tests task N cell aux siteID edgeID portID fields x original live bounds shape valid
    raw hd bf site q symbols handoff receipt common shared old pinned subtotal literal address copyAt net codes
    fieldRoom hk wordFit positive liveWidth img placement privateRoom head nativeW scratch originFit teams procs
    fieldFit lit cells strideFit room payload rank ctrlFit boot keysFit descFit scanFit copies strides capacity
    controls sorted packing

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNativeGuard
section
/-! # Guard and geometry of the native tape node on arbitrary histograms

The work-width and record writers retain the geometric circuit's outputs
for every child array and every guessed histogram. On admissible child
geometry the retained guard therefore recognizes the named run's codec.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.StaticRows PackedHistoryCircuit VPVNP.VerifierNetwork
open private shape from OAI.Fused.W0053
open scoped Classical

private theorem jointAt_project {D m k V V' E n np w : ℕ} [NeZero D] {K : Type} [Field K]
    {A B Old : Type} [Fintype A] [Fintype B] [Fintype Old]
    (e : Crossing.PaidIdentity K D m) (seed : A ↪ Fin n) (p : Ports np)
    (eq : V' = siteCapacity e (k*V) n) (fit : V' ≤ 2^w)
    (geom : Frame ((Fin k × Old) ⊕ (A × Fin e.count × Fin w)) (SavedPins B V' E w ⊕ Unit))
    (y : Fin k → WithWidths Old V w → Bool) (g : A × Fin e.count × Fin w → Bool)
    (z : SavedPins B V' E w ⊕ Unit) :
    (jointAt e seed p eq fit geom).eval (Sum.elim (fun t => y t.1 t.2) g) (Sum.map Sum.inl id z) =
      geom.eval (Sum.elim (fun t => y t.1 (.inl t.2)) g) z := by
  subst V'
  let x := Sum.elim (fun t : Fin k × WithWidths Old V w => y t.1 t.2) g
  have hx : (Frame.initial id).eval x = x := funext (Frame.initial_eval id x)
  have projected : (shape (k := k) (V := V) (n := n) (E := E) (w := w) (A := A) (B := B) (Old := Old) e geom).eval x =
      geom.eval (Sum.elim (fun t => y t.1 (.inl t.2)) g) := by
    funext z
    rw [shape, Frame.subst_eval]
    congr 1
    funext t
    cases t <;> exact Frame.initial_eval _ x _
  change (jointNode e seed (p.parallel k V).host (p.parallel k V).width fit geom).eval x _ = _
  rcases z with z | u
  · simp only [Sum.map_inl, jointNode, Retained.joint_geometry, hx, projected]
  · cases u
    simp only [Sum.map_inr, id_eq, jointNode, Retained.joint_flag, hx, projected]

end Packing.Inherited.WorkWords

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.PublicDenseReceipt
open Shortening.StaticRows Epoch Epoch.Round Packing Packing.Inherited Packing.Inherited.FrozenTape
open Packing.Inherited.WorkWords NamedKernel Physical VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {D m b k last high w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (S : Format) (header : WorkWords.Ports np) (leaf : P ↪ Fin np)

local notation3 (prettyPrint := false) "A" i => Shortening.PublicDenseReceipt.Seed (path.pattern i).bins
  (path.asPath.depth last high (Fin.val i+1))
local notation3 (prettyPrint := false) "geo" j => path.StatePins last high V E w j
local notation3 (prettyPrint := false) "ww" j => WithWidths (geo j) (V j) w
local notation3 (prettyPrint := false) "child" => S.Output (geo i.val) (V i.val) w w

variable (rect : ∀ j : Fin b,V (j.val+1)=siteCapacity e (k*V j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
    (edgeRect : ∀ j : Fin b,E (j.val+1)=edgeCapacity e (k*E j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
    (fits : ∀ j : Fin b,V (j.val+1) ≤ 2^w) (hm : 0 < m)
variable (y : Fin k → S.Output (path.StatePins last high V E w i.val) (V i.val) w w → Bool)
    (g : Words (ProgramSchemas.Seeds path last high i) e.count w → Bool)

local notation3 (prettyPrint := false) "result" => node r i S header leaf rect edgeRect fits hm
local notation3 (prettyPrint := false) "full" => Sum.elim (fun t : Fin k × child => y t.1 t.2) g
local notation3 (prettyPrint := false) "prior" => fun t : Fin k × geo i.val => y t.1 (.inl (.inl t.2))

private theorem widthStep_project (z : (geo (i.val+1)) ⊕ Unit) :
    (widthStep r i S header rect fits).eval full (Sum.map Sum.inl id z) = (nodes i).eval (Sum.elim prior g) z := by
  let select := Sum.map (fun t : Fin k × ww i.val => ((t.1,Sum.inl t.2) : Fin k × child)) (id : Words (A i) e.count w → _)
  let old := fun (j : Fin k) (t : ww i.val) => y j (.inl t)
  have assigned : (Frame.initial select).eval full = Sum.elim (fun t => old t.1 t.2) g := by
    funext t
    cases t <;> exact Frame.initial_eval select full _
  unfold widthStep
  rw [Frame.subst_eval, assigned]
  exact WorkWords.jointAt_project e (r.widthSeed i).toEmbedding (header.nested k V i.val) (rect i) (fits i)
    (nodes i) old g z

/-- The native node tests every guess with the named geometric circuit's own guard. -/
theorem node_guard : (result).eval full (.inr ()) = (nodes i).eval (Sum.elim prior g) (.inr ()) := by
  unfold node nodeWith
  rw [Shared.install_guard]
  exact widthStep_project r i S header rect fits y g (.inr ())

/-- Every geometry output of the native node agrees with the named geometric circuit
on the projected children and the same guessed histogram. -/
theorem node_geometry (z : geo (i.val+1)) :
    (result).eval full (.inl (.inl (.inl z))) = (nodes i).eval (Sum.elim prior g) (.inl z) := by
  unfold node nodeWith
  rw [Shared.install_widths]
  exact widthStep_project r i S header rect fits y g (.inl z)

local notation3 (prettyPrint := false) "pins" => Pin (Cube D) (fun t => (path.pattern t).bins.Bin)
  (path.asPath.depth last high) e.count (fun _ => w) i.val
local notation3 (prettyPrint := false) "pin" => pinEquiv (I := Cube D) (B := fun t => (path.pattern t).bins.Bin)
  (depth := path.asPath.depth last high) (e := e) (fun _ => w) i

/-- On represented child geometry, the native guard accepts exactly the named
program's canonical histogram words in the scheduler's coordinates. -/
theorem node_guard_iff (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (guess : pins → Bool) (rep : ∀ j : Fin k, (fun z : geo i.val => y j (.inl (.inl z))) = (c j).val.words) :
    (result).eval (Sum.elim (fun t : Fin k × child => y t.1 t.2) (guess ∘ pin)) (.inr ()) = true ↔
      ∃ q, guess = (r.program.codec r.fits).word i.val i.isLt c q := by
  rw [node_guard r i S header leaf rect edgeRect fits hm y]
  have h := congrFun (scheduled_eval (nodes i) pin id prior guess) (.inr ())
  have valid := r.correct.valid i.val i.isLt c (fun j z => y j (.inl (.inl z))) guess rep
  change (scheduled (nodes i) pin id).eval (Sum.elim prior guess) (.inr ()) = true ↔ _ at valid
  exact (congrArg (· = true) h.symm).to_iff.trans valid

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI
end
