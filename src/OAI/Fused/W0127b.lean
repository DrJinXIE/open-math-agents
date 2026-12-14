-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.BorderVNP.DiagonalSignedCalibratedWriters
import OAI.Fused.W0096
import OAI.Fused.W0061
import OAI.Computability.BorderVNP.DiagonalSignedRawWriterInput
import OAI.Fused.W0092
import OAI.Fused.W0093
import OAI.Fused.B0382x1
import OAI.Computability.BorderVNP.DiagonalSignedReferenceFrame
import OAI.Fused.W0110

-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedReferenceCalibration
section
/-! # The calibrated reference route on the common geometric cell owners -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open BorderVNP.Cube BorderVNP.Cube.Physical Tally LocalRow CubeHeaderInstall JointHeader PackedHistoryCircuit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {header : ℕ}
variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {frame : ℕ}
variable {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
variable {startReg endReg : Fin (R+1) → Bank w} {initial final : Fin (R+1) → Memory w}
variable {log : Fin (R+1) → List (TeamRAM.Event w)} {dst ib hb sb : Fin (R+1) → ℕ}
variable {guess : Fin (R+1) → ℕ → Bool}

local notation "entries" => List.length (D.directory pp lp)
local notation "tab" => ar.table frame (List.length (D.directory pp lp)+ar.header.d.choose 2)
local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "PF" => fun u => G.processorFields u pin ext (ib u) (hb u) (sb u)
local notation "BF" => fun u => G.transferFrame u header (dst u)

set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

/-- At a genuine reference return, use the geometric owner function on all valid physical cells.
The calibration follows the populated directory, so its capacity and word bounds extend to
this common representation, including headers with zero-width live rows. -/
theorem signed_reference_writer_layout {α ξ : ℝ} {scale : ℕ} (fit : Diagonal.RouteTableInputs ar D α ξ scale w frame link)
    (H : ∀ u, WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) (pub u) (mac u) (startReg u) (initial u)
      (log u) (endReg u) (final u))
    (base : ∀ u,(pub u 0).val=frame)
    (pointers : ∀ u,TablePointers tab (readings (initial u)))
    (sources : ∀ u,ProfileRouteInputs ((PF) u) ((BF) u) (pub u) (guess u) (initial u))
    (inputRoom : ∀ u,((PF) u).header.length≤frame)
    (subRoom : ∀ u,frame+13 < ib u ∧ ib u+((PL) u).count ≤ ar.header.header)
    (frameFit : ∀ u, ((BF) u).Fits w (pub u 0).val)
    {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (id : I ↪ ℕ) (widths : I → ℕ)
    (slotted : Memory w) (dest : ℕ) (P : SlottedWriter ar D pp lp ((PL) 0) (pub 0) slotted dest cell id widths)
    (published : initial 0 = Packing.Directory.ISA.publish slotted (pub 0 0).val dest (D.directory pp lp))
    (processors : D.processors=r) (literal : D.literal=G.program.length+t) (sourceTeams : D.teams=R+1)
    (literalRoom : D.literal ≤ TeamScales.literal α scale) (headerRoom : (header:ℝ) ≤ r*(scale:ℝ)^(24/25:ℝ))
    (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ) (profile : List Bool)
    (claims : List (List Bool)) (pad : ℕ) (word : Broadcast ar.n ar.header.d ar.header.cap)
    (room : SignedPrep.PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub 0) (slotted:=slotted)
      (base:=dest) ((BF) 0) old fresh gates outputs bitWidth off ell controls profile claims pad word R (TeamScales.exterior ξ r scale))
    (representative : ℕ → Fin (R+1)) (groups : Fin ar.header.d → Fin (R+1))
    (valid : declarationInRange word) (selected : Memory w) {es reg}
    (label : Runs (pub 0) (mac 0) (.seq LabelIndex.directoryProgram NativeIntervals.prepare) (startReg 0) (initial 0) es reg selected) :
    let axis := Fin.ofNat (ar.n+1) (readCode (ar.n+1) word.1)
    let decl : LengthDeclaration ar.n ar.header.d := ⟨axis,fun p j => readCode (ar.header.cap+1) (word.2 p j)⟩
    let input := powerHeaderImage ar ((BF) 0).dst (readings selected)
    let wl := weightLayout ar frame axis.val
    let group := fun j : Fin ar.header.d => TeamNative.owner R (wl.weight input) j.val
    let owner := ar.receivingOwner frame axis R input
        let row := RouteRecords.combinedRow (D.directory pp lp) representative ar.header.blocks ar.K ar.h decl groups
    (∀ c : Fin ar.cells, owner c.val=representative c.val) → group=groups →
    (∀ u, ReturnedWriters ar D pp lp representative decl groups ((PL) u) (H u)) →
    ∃ L : WireLayout (R+1) r link, L.header=header ∧
      SharedRoutePrepared G pin ext L D pp lp representative ar.cellBank ar.cellStride tab row pub final dst ib hb sb guess := by
  intro axis decl input wl group owner row owners groupEq done
  have physical (u : Fin (R+1)) : ReturnedWriters ar D pp lp owner decl group ((PL) u) (H u) :=
    (done u).congr_tables rfl P.placement P.destinations (fun c hc => (owners ⟨c,hc⟩).symm) groupEq.symm
  obtain ⟨L,head,_,prepared,_⟩ := signed_calibrated_writer_layout fit H base pointers sources inputRoom subRoom frameFit cell id
    widths slotted dest P published processors literal sourceTeams literalRoom headerRoom old fresh gates outputs bitWidth
    off ell controls profile claims pad word room valid selected label physical
  let physicalRow := RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h decl group
  have eqn : physicalRow = row := RouteRecords.combinedRow_congr _ _ _ _ rfl
    (fun i => owners ⟨_,BankPlacement.populated_cell_lt P.placement P.destinations i⟩) groupEq
  dsimp only [physicalRow,row] at eqn
  refine ⟨L,head,?_⟩
  apply (SharedRoutePrepared.of_complete_schedules (wire:=L) H done room.teamArena.symm fit.teams
    (by rw [←eqn]; exact prepared.widths)
    (fit.tables pp lp).1 fit.ceiling (by rw [←eqn]; exact prepared.rowFit)
    (by rw [←eqn]; exact prepared.capacity) fit.frameBefore base pointers ?_ inputRoom subRoom
    ?_ cell id widths P.placement P.destinations P.slabs processors literal).1
  · simpa only [head] using sources
  · simpa only [head] using frameFit

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedPublishedWriter
section
/-! # The public pin, actual raw declaration guards and the paid signed writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.LabelIndex
open RoutingISA RoutingISA.Evaluator RoutingISA.LocalRow CubeHeaderInstall TeamContraction JointHeader ProcessorSlots VPVNP.BurstRAM
open Cube.MeanChoice Cube.Tally Directory.PrivateBank
open scoped Classical

set_option maxRecDepth 5500
set_option maxHeartbeats 2400000

/-- The measured label-directory memory realizes the specified common network rows and destinations. -/
def PublishedRowPlacement {w n c : ℕ} {P A : Type*} {bits : P → ℕ} (N : Network n P bits)
    (cell : N.Site → Fin c) (recv : A → Fin c) (size : A → ℕ) (frame : ℕ) (m : Memory w) : Prop :=
  let L := LabelIndex.layout frame (readings m)
  ∃ (cnt : L.cells=c) (ends : Endpoints L (readings m)) (cables : N.CrossingEdge cell ↪ Fin L.cableCount)
    (orders : A ≃ Fin L.deliveryCount), RowPlacement (networkRows N cell recv size) (fromTables L (readings m) ends)
       (finCongr cnt.symm) (cables.sumMap orders.toEmbedding)

/-- Only the rows stored in the compact native directory determine the
receiver and its size. This also covers live slots with a zero count. -/
private theorem align_directory_receivers {n c : ℕ} {P : Type*} {bits : P → ℕ} (N : Network n P bits)
    (cell : N.Site → Fin c) (native logical : List Directory.Row) (lab : LabelIndex.Layout)
    {mem : ℕ → ℕ} (ep : LabelIndex.Endpoints lab mem) (cells : lab.cells=c)
    (edges : N.CrossingEdge cell ↪ Fin lab.cableCount) (out : Fin native.length ≃ Fin lab.deliveryCount)
    (r : Fin native.length → Fin c) (s : Fin logical.length → Fin c)
    (rs : ∀ i,(r i).val=native[i.val].cell) (ss : ∀ i,(s i).val=logical[i.val].cell) (eqn : native=logical)
    (placed : RowPlacement (networkRows N cell r (fun i => native[i.val].width)) (fromTables lab mem ep)
      (finCongr cells.symm) (edges.sumMap out.toEmbedding)) :
    ∃ f : Fin logical.length ≃ Fin lab.deliveryCount, RowPlacement (networkRows N cell s (fun i => logical[i.val].width))
      (fromTables lab mem ep) (finCongr cells.symm) (edges.sumMap f.toEmbedding) := by
  subst logical
  have same : r=s := funext (fun i => Fin.ext ((rs i).trans (ss i).symm))
  exact ⟨out,same ▸ placed⟩

variable {w dim s p depth k b d : ℕ} (task : SignedTaskArena.Layout) (dir : Directory.Layout)
  (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (other : Arg → Word w)
  (old : Fin 81 → Word w) (raw team subtotal fresh gates outputs width off ell origin gap : ℕ)
  (profile : List Bool) (claims : List (List Bool)) (pad : ℕ)
  (word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
  (R X : ℕ) (start : Memory w)
  {P : Type} [Fintype P] {bits : P → ℕ} (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells)
  (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
  {σ : Type*} [Fintype σ] (F : Fields s task.cube.cables p task.cube.cells depth k b σ) {x : σ → Bool}
  (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
  {ad : AdviceLayout} {f : BroadcastFrame}

local notation "ar" => SignedTaskArena.Layout.cube task
local notation "B" => a.operands u slot packet
local notation3 (prettyPrint := false) "pub" => (B).bank (core (withDemandBase (task.routeBank a.frame other) a.next)
  origin (ar).cables (ar).cells)
local notation3 (prettyPrint := false) "control" => controlsBase origin (ar).cables (ar).cells dir.entries (dir.teams*dir.sites)
local notation3 (prettyPrint := false) "loc" => privateLayout a.frame origin (ar).cables (ar).cells dir.entries dir.description gap
local notation3 (prettyPrint := false) "tabs" => bases origin (ar).cables (ar).cells dir.entries
local notation3 (prettyPrint := false) "prev" => routingExtension (task.extension raw team subtotal old) dir origin (ar).cables (ar).cells
local notation3 (prettyPrint := false) "ext" => signedProfileExtension task old dir origin (ar).cables (ar).cells raw team subtotal
  fresh profile.length gates outputs width off ell
local notation3 (prettyPrint := false) "copy" => padded (spelling (profile++DeclarationBits.spelling word) claims) pad

local notation3 (prettyPrint := false) "supply" => Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells)
local notation3 (prettyPrint := false) "sWidth" => Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)
local notation3 (prettyPrint := false) "sId" => reserveID (C := task.cube.cells) (suppliedID N cell edgeID portID)
local notation3 (prettyPrint := false) "host" => Sum.elim supply (cell ∘ original)
local notation3 (prettyPrint := false) "key" => numbered sId
local notation3 (prettyPrint := false) "sizes" => Sum.elim sWidth (fun _ : Fin dir.entries => dir.description)

variable (rep liveRep : ℕ → ℕ × ℕ)
    (ref : Directory.BankPlacement dir rep liveRep _ (Sum.elim (Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells)) (cell ∘ original))
      (numbered (reserveID (C:=task.cube.cells) (suppliedID N cell edgeID portID)))
      (Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)) (fun _ => dir.description)))
local notation3 (prettyPrint := false) "rr" => dir.directory rep liveRep
variable (recv : Fin (dir.directory rep liveRep).length → Fin task.cube.cells)
local notation3 (prettyPrint := false) "dataBits" => fun i : Fin (rr).length => (rr)[i.val].width
local notation3 (prettyPrint := false) "axis" => Fin.ofNat ((ar).n+1) (readCode ((ar).n+1) word.1)
local notation3 (prettyPrint := false) "decl" => Prod.mk axis (fun (p : Sym2 (Fin (ar).header.d)) (j : Fin ((ar).n+1)) =>
  readCode ((ar).header.cap+1) (word.2 p j))


/-- From the authenticated pin and directory return, run the selected raw declaration on the actual post-publication RAM. -/
theorem signed_published_row_input
    (net : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k≤b) (hb : b≤w) (positive : 0<(ar).cells)
    (liveWidth : ∀ q, bits (live q)=dir.block) (bounds : dir.DestinationBounds) (fields : 0<dir.fields)
    (tail : dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2))
    {g : ℕ} (v : Fin g → Bool) (mac : TeamOpcode.Macros w 8) (postPin : Bank w) (pinMem : Memory w) (preRegs : Bank w)
    (used profCost : ℕ) {field : Pins.ProcessorFields (B).layout}
    {initial : Memory w} {bank : Bank w} (kept : BootResidence (F:=field) a u slot packet f ad pub mac copy initial bank v start)
    (pubRun : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f copy field pub mac
      v postPin pinMem preRegs start used profCost)
    (installed : packet.extension=ext) (dst : f.dst=a.broadcastBase) (len : (copy).length=a.header) (operands : (B).Fits w)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings start))
    (gapControl : ∀ i : Fin 28, readings start (control+i.val)=task.controls i.val)
    (span : a.next+7*dir.candidates≤origin) (controlLo : control+28≤(ar).header.header)
    (dimension : dir.teams=(B).layout.teams ∧ dir.processors=(B).layout.processors ∧
      dir.literal=(B).layout.literal ∧ dir.link=(B).layout.link)
    (room : Directory.ISA.wordBound (Directory.ISA.placementBound dir (tabs).privatePairs (tabs).livePairs (ar).cellStride)<2^w)
    (sh : (ar).header=geometryInputs fresh profile.length gates outputs width w (ar).header.d (ar).n (ar).header.blocks (ar).b (ar).h (ar).s)
    (two : 2≤(ar).header.d) (replay : (ar).ReplayRoom w a.frame)
    (count : f.teams=R+1) (teams : (ar).teams=R+1) (budget : (prev 0).val=X)
    (million : 1000000<2^w) (scaled : 1000000*X*(R+1)<2^w)
    (proc : 0<dir.processors)
    (rawSpace : 1000000*((ar).stop+3*dir.teams*(dir.processors*dir.literal))+2*(ar).stop<2^w)
    {α ξ : ℝ} {n link : ℕ} (route : Diagonal.RouteTableInputs ar dir α ξ n w a.frame link)
    (envelope : LabelIndex.wordEnvelope (ar).alphabet (Diagonal.ExternalSew.intercellWidth N cell+
      dir.teams*((dir.fields+1)*(dir.processors*dir.literal))) < 2^w)
    (keys : ∀ j,ref.key j=j.elim Sum.inr (fun k => Sum.inl (Sum.inl (suppliedPort N cell (live k)))))
    (rcv : ∀ i,(recv i).val=(rr)[i.val].cell) :
    let label := meanPackedLabel N cell recv dataBits (List.finRange (ar).cells) (ar).n (ar).header.d (Nat.zero_lt_of_lt two)
    let mass := declarationWeight (ar).header.blocks (ar).b (ar).K (ar).h decl label recv dataBits
    let group := fun j : Fin (ar).header.d => TeamNative.owner R mass j.val
    let owner := fun c : ℕ => if h:c<(ar).cells then group (label ⟨c,h⟩ axis) else 0
    ∃ (epoch : Returns epochPlacement pub mac postPin pinMem)
      (published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2) (mid : Memory w),
      epoch.val.2.2=mid ∧ published.val.2.2=Directory.ISA.publish mid (pub 0).val a.next rr ∧
      epoch.val.1.flatMap TeamRAM.Event.choices=[] ∧
      used+traceCost epoch.val.1+traceCost published.val.1 ≤ profCost+deliveryScanTicks dir.entries dir.teams dir.sites ∧
      ProfileRouteInputs field f pub (Pins.extendGuess v) published.val.2.2 ∧
      field.header.length=(pub 0).val ∧ (∀ count,TablePointers ((ar).table a.frame count) (readings published.val.2.2)) ∧
      Nonempty (SlottedWriter ar dir rep liveRep (B).layout pub mid a.next host key sizes) ∧
      SignedPrep.PinnedRawInput («ar»:=ar) (D:=dir) (pp:=rep) (lp:=liveRep) («pub»:=pub) (slotted:=mid) (base:=a.next)
        f prev fresh gates outputs width off ell control profile claims pad word R X ∧
      PublishedRowPlacement N cell recv dataBits (pub 0).val published.val.2.2 ∧
      (∃ scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) pub mac preRegs start,
        scan.val.2=published.val.2 ∧ traceCost scan.val.1≤deliveryScanTicks dir.entries dir.teams dir.sites) ∧
      (declarationInRange word → broadcastAllowed R X (ar).header.blocks (ar).b (ar).K (ar).h label recv dataBits word →
      Nonempty (SignedPrep.HeaderWriterReceipt ar dir rep liveRep owner decl group (B).layout f pub mac
        published.val.2.1 published.val.2.2)) ∧
      let lab := LabelIndex.layout a.frame (readings published.val.2.2)
      lab.cells=(ar).cells ∧ lab.cableCount=(ar).cables ∧ lab.deliveryCount=(rr).length ∧ lab.labels=(ar).alphabet := by
  intro label mass group owner
  obtain ⟨epoch,published,mid,lastMem,epochAt,pubAt,empty,_,cost,memEq,fit,placed,sources,pins,header,pointers,
    ⟨writer,keyEq⟩,⟨number,ep,edges,del,rcv',values,traffic⟩,scan⟩ := pubRun
  obtain ⟨_,_,_,_,state,resident⟩ := kept
  have base : (pub 0).val=a.frame := (B).frameBase_word _ operands
  have rawInput := signed_raw_writer_input task dir a u slot packet other old raw team subtotal fresh gates
    outputs width off ell origin gap profile claims pad word R X start mid N cell aux siteID edgeID portID F original live
    (Pins.extendGuess v) net ids wireFit hk hb positive liveWidth bounds fields tail writer state resident installed dst len
    (memEq ▸ pins) operands img gapControl placed fit span controlLo dimension room sh two replay count teams budget million scaled proc
    rawSpace route envelope
  have same j := (keyEq j).trans (keys j).symm
  let originalData := dir.directory (Directory.ISA.placement (readings mid) (loc).raw)
    (Directory.ISA.placement (readings mid) (tabs).livePairs)
  have dataEq : originalData=rr := writer.placement.directory_eq ref same bounds
  have newMem : published.val.2.2 = Directory.ISA.publish mid (pub 0).val a.next rr := by
    rw [base,←dataEq]; exact pubAt.trans memEq
  let fixedWriter := writer.commonPlacement ref same
  have fixedInput := rawInput.commonPlacement dataEq
  obtain ⟨order,assigned⟩ := align_directory_receivers N cell _ _ _ ep number edges del rcv' recv values rcv dataEq traffic
  have canonical : PublishedRowPlacement N cell recv dataBits a.frame lastMem := ⟨number,ep,edges,order,assigned⟩
  have actual : PublishedRowPlacement N cell recv dataBits (pub 0).val published.val.2.2 := by
    rw [base,pubAt]; exact canonical
  have order := (ar).writer_order
  have first : origin ≤ control := by dsimp only [controlsBase,bases]; omega
  have headerBelow := (LocalRow.header_le_publicBase ar).trans (by omega : (ar).publicBase ≤ (ar).stop)
  have smallControl : control+8<2^w := (by omega : control+8<(ar).header.header).trans_le headerBelow |>.trans replay.stopFit
  obtain ⟨shape,_,_,_⟩ := signed_publication_fields task dir a u slot packet other old origin raw team subtotal fresh
    profile.length gates outputs width off ell (ar).cellStride (Pins.extendGuess v) installed smallControl (by omega : 1<2^w)
    bounds.fields replay.stopFit room operands state resident
  have low : a.frame+112 ≤ a.next := by unfold StartupArena.next StartupArena.hbase StartupArena.ibase StartupArena.broadcastBase StartupArena.dense; omega
  have pinWords : BootPins pub f ext copy (Directory.ISA.publish mid a.frame a.next rr) := by
    rw [←installed,←dataEq,←memEq]; exact pins
  have basedHeader : Header a.frame origin (ar).cables (ar).cells dir.entries (readings start) := by simpa only [base] using shape
  have dims := signed_published_label_layout task dir a.frame origin a.next gap start mid rep liveRep old raw team subtotal
    fresh profile.length gates outputs width off ell pub f copy base low span (by omega) (Nat.zero_lt_of_lt two)
    rawInput.blocks replay.stopFit basedHeader placed pinWords
  refine ⟨epoch,published,mid,epochAt,newMem,empty,cost,pubAt.symm ▸ sources,header,pubAt.symm ▸ pointers,
    ⟨fixedWriter⟩,fixedInput,actual,scan,?_,?_⟩
  swap
  · rw [newMem,base]
    exact dims
  intro valid allowed
  rw [newMem] at actual
  obtain ⟨_,_,_,_,rows⟩ := actual
  let result := SignedPrep.geometricHeaderReceipt (mac:=mac) (reg:=published.val.2.1) fixedWriter f prev fresh gates outputs
    width off ell control profile claims pad word fixedInput N cell recv dataBits rows valid allowed ref (fun _ => rfl)
    published.val.2.2 newMem
  exact ⟨result⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedSharedCandidate
section
/-! # Preparing the true physical rows of one admissible signed declaration -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Tally JointHeader PackedHistoryCircuit LocalRow

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (skeleton : WireLayout (R+1) r link) (header : List Bool) (len : header.length=skeleton.header)
    (ar : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)
    (frame : ℕ) (owner : ℕ → Fin (R+1)) (group : Fin ar.header.d → Fin (R+1))
    (word : Broadcast ar.n ar.header.d ar.header.cap)

local notation3 (prettyPrint := false) "X" => HeaderExterior skeleton header
local notation3 (prettyPrint := false) "decl" => Prod.mk (Fin.ofNat (ar.n+1) (readCode (ar.n+1) word.1))
  (fun (p : Sym2 (Fin ar.header.d)) (j : Fin (ar.n+1)) => readCode (ar.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "tab" => ar.table frame ((D.directory pp lp).length+ar.header.d.choose 2)
local notation3 (prettyPrint := false) "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation3 (prettyPrint := false) "BF" u => G.transferFrame u skeleton.header (dst u)

variable (pub : HeaderExterior skeleton header → Fin (R+1) → Arg → Word w)
    (mac : HeaderExterior skeleton header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior skeleton header → Fin (R+1) → Bank w) (mem : HeaderExterior skeleton header → Fin (R+1) → Memory w)
    (epoch : ∀ x u, Returns epochPlacement (pub x u) (mac x u) (reg x u) (mem x u))
    (published : ∀ x u, Returns Packing.Directory.ISA.program (pub x u) (mac x u)
      (epoch x u).val.2.1 (epoch x u).val.2.2)

/-- Widening the two route legs preserves the exact preceding header-copy
returns, including their original stream and final RAM. -/
def ReturnedHeaders.relayout {a b : WireLayout (R+1) r link} (eqn : b.header=a.header)
    {ext : Exterior R r link → Bool} (h : ReturnedHeaders G pin ext a w) : ReturnedHeaders G pin ext b w :=
  { h with resident := by simpa only [eqn] using h.resident
           room := by simpa only [eqn] using h.room }

set_option maxHeartbeats 3500000
set_option maxRecDepth 6000

include len in
/-- A single static allocation computed from the reference return serves every
exterior reading the same raw header. Each attached physical receipt is the
one executed at that exterior and team by the native directory and writer. -/
theorem signed_shared_candidate
    (received : ∀ (x : X) u, SignedPrep.HeaderWriterReceipt ar D pp lp owner decl group (PL u) (BF u)
      (pub x u) (mac x u) (published x u).val.2.1 (published x u).val.2.2)
    (empty : ∀ x u, (epoch x u).val.1.flatMap TeamRAM.Event.choices=[])
    {α ξ : ℝ} {scale : ℕ} (fit : Diagonal.RouteTableInputs ar D α ξ scale w frame link)
    (base : ∀ x u,(pub x u 0).val=frame) (pointers : ∀ x u, TablePointers tab (readings (published x u).val.2.2))
    (sources : ∀ (x : X) u, ProfileRouteInputs (G.processorFields u pin x.val (ib u) (hb u) (sb u))
      (BF u) (pub x u) (guess u) (published x u).val.2.2)
    (inputRoom : ∀ (x : X) u, (G.processorFields u pin x.val (ib u) (hb u) (sb u)).header.length ≤ frame)
    (subRoom : ∀ u, frame+13 < ib u ∧ ib u+(PL u).count ≤ ar.header.header)
    (frameFit : ∀ x u, (BF u).Fits w (pub x u 0).val)
    (copied : ∀ x : X,ReturnedHeaders G pin x.val skeleton w)
    (x₀ : X) {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (id : I ↪ ℕ) (widths : I → ℕ)
    (slotted : Memory w) (dest : ℕ) (P : SlottedWriter ar D pp lp (PL 0) (pub x₀ 0) slotted dest cell id widths)
    (start : (published x₀ 0).val.2.2 = Packing.Directory.ISA.publish slotted (pub x₀ 0 0).val dest (D.directory pp lp))
    (processors : D.processors=r) (literal : D.literal=G.program.length+t) (sourceTeams : D.teams=R+1)
    (literalRoom : D.literal ≤ TeamScales.literal α scale) (headerRoom : (skeleton.header:ℝ) ≤ r*(scale:ℝ)^(24/25:ℝ))
    (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ) (profile : List Bool)
    (claims : List (List Bool)) (pad : ℕ)
    (room : SignedPrep.PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub x₀ 0) (slotted:=slotted)
      (base:=dest) (BF 0) old fresh gates outputs bitWidth off ell controls profile claims pad word R (TeamScales.exterior ξ r scale))
    (valid : declarationInRange word) :
    ∃ (wire : WireLayout (R+1) r link) (same : wire.header=skeleton.header),
      let back := (HeaderExterior.changeLayout skeleton wire same header).symm
      ∃ F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back),
        PreparationFrame.WriterProjection G wire ar D pp lp owner decl group frame header pin guess dst ib hb sb
          (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back) (fun x u => epoch (back x) u)
          (fun x u => published (back x) u) (fun x u => (received (back x) u).endReg)
          (fun x u => (received (back x) u).out) (fun x u => (received (back x) u).events)
          (fun x u => (received (back x) u).history) F := by
  let H := fun u => (received x₀ u).history
  let label := (received x₀ 0).labeling
  obtain ⟨wire,same,calibrated⟩ := signed_reference_writer_layout fit H (base x₀) (pointers x₀)
    (sources x₀) (inputRoom x₀) subRoom (frameFit x₀) cell id widths slotted dest P start processors literal sourceTeams
    literalRoom headerRoom old fresh gates outputs bitWidth off ell controls profile claims pad word room owner group
    valid label.val.2.2 label.property (fun c => by rw [←base x₀ 0]; exact (received x₀ 0).owners c)
    (by funext j; rw [←base x₀ 0]; exact (received x₀ 0).groups j) (fun u => (received x₀ u).done)
  refine ⟨wire,same,?_⟩
  let back := (HeaderExterior.changeLayout skeleton wire same header).symm
  let e := fun (x : HeaderExterior wire header) u => epoch (back x) u
  let p := fun (x : HeaderExterior wire header) u => published (back x) u
  let A := fun (x : HeaderExterior wire header) u => received (back x) u
  have source (x : HeaderExterior wire header) u : ProfileRouteInputs
      (G.processorFields u pin x.val (ib u) (hb u) (sb u)) (G.transferFrame u wire.header (dst u))
      (pub (back x) u) (guess u) (p x u).val.2.2 := by rw [same]; exact sources (back x) u
  have room' (x : HeaderExterior wire header) u : (G.transferFrame u wire.header (dst u)).Fits w (pub (back x) u 0).val := by
    rw [same]; exact frameFit (back x) u
  let hdrs := fun x : HeaderExterior wire header => (copied (back x)).relayout G pin same
  let F := PreparationFrame.ofReferenceWriters G wire ar D pp lp owner decl group frame header (len.trans same.symm)
    pin guess dst ib hb sb (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back) e p (fun x u => (A x u).endReg)
    (fun x u => (A x u).out) (fun x u => (A x u).events) (fun x u => (A x u).history)
    (fun x => empty (back x)) (fun x u => (A x u).done) fit room.teamArena.symm calibrated (fun x => base (back x))
    (fun x => pointers (back x)) source (fun x => inputRoom (back x)) subRoom room' cell id widths P.placement
    P.destinations P.slabs processors literal hdrs
  exact ⟨F, PreparationFrame.reference_sources G wire ar D pp lp owner decl group frame header (len.trans same.symm)
    pin guess dst ib hb sb (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back) e p (fun x u => (A x u).endReg)
    (fun x u => (A x u).out) (fun x u => (A x u).events) (fun x u => (A x u).history)
    (fun x => empty (back x)) (fun x u => (A x u).done) fit room.teamArena.symm calibrated (fun x => base (back x))
    (fun x => pointers (back x)) source (fun x => inputRoom (back x)) subRoom room' cell id widths P.placement
    P.destinations P.slabs processors literal hdrs⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedCandidateSite
section
/-! # Bare-header signed sites and the common physical frame of an admitted declaration -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM TeamContraction JointHeader Packing BorderVNP.Cube Physical LocalRow
open PackedHistoryCircuit Crossing

/-- The public information of an individual physical team on one bare header.
The retained row image, raw guard, and both executions refer to this same pin.
An admitted declaration can therefore be replayed before a joint-preparation
tuple has been selected. -/
structure CandidateSite {w R X : ℕ} (ar : CubeArena.Layout) (D : Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (word : Broadcast ar.n ar.header.d ar.header.cap) (owner : ℕ → Fin (R+1))
    (decl : LengthDeclaration ar.n ar.header.d) (group : Fin ar.header.d → Fin (R+1))
    (frame receivingBase : ℕ) (pins : Pins.Layout) (fields : Pins.ProcessorFields pins) (f : BroadcastFrame)
    (guess : ℕ → Bool) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (reg : Bank w) (mem : Memory w)
    {I : Type*} [Fintype I] (host : I → Fin ar.cells) (key : I ↪ ℕ) (sizes : I → ℕ)
    {D₀ : ℕ} {P A : Type*} {bits : P → ℕ} (N : Network D₀ P bits) (cell : N.Site → Fin ar.cells)
    (recv : A → Fin ar.cells) (amount : A → ℕ) where
  /-- Epoch and private placement on the actual chosen pin memory. -/
  epoch : Returns epochPlacement pub mac reg mem
  /-- Next header and seven-word demand-directory publication. -/
  published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2
  /-- RAM among the two native passes, before the public table is written. -/
  middle : Memory w
  epochMemory : epoch.val.2.2=middle
  actual : published.val.2.2=Directory.ISA.publish middle (pub 0).val receivingBase (D.directory pp lp)
  empty : epoch.val.1.flatMap TeamRAM.Event.choices=[]
  /-- Cost at the pinned entry, including its returned boot and pin. -/
  used : ℕ
  /-- Measured cost of the complete frozen geometry interpreter. -/
  profileCost : ℕ
  cost : used+traceCost epoch.val.1+traceCost published.val.1 ≤ profileCost+deliveryScanTicks D.entries D.teams D.sites
  origin : (pub 0).val=frame
  sources : ProfileRouteInputs fields f pub guess published.val.2.2
  fieldLength : fields.header.length=(pub 0).val
  pointers : ∀ count, TablePointers (ar.table frame count) (readings published.val.2.2)
  space : f.Fits w (pub 0).val
  /-- The occupied rows use the common actual keys, including live zero-width entries. -/
  placement : SlottedWriter ar D pp lp pins pub middle receivingBase host key sizes
  /-- Prior machine fields and budget of this site's physical frame. -/
  old : Fin 81 → Word w
  /-- Beginning of the geometry's scratch region. -/
  fresh : ℕ
  /-- Actual number of native gates in the profile. -/
  gates : ℕ
  /-- Actual geometry output count. -/
  outputs : ℕ
  /-- Number of bits in each emitted field. -/
  width : ℕ
  /-- Offset of the striped input. -/
  off : ℕ
  /-- Length of the striped input. -/
  ell : ℕ
  /-- Base of the signed physical controls. -/
  control : ℕ
  /-- Copied geometry history. -/
  profile : List Bool
  /-- Copied report claims of the selected header. -/
  claims : List (List Bool)
  /-- Trailing header padding length. -/
  pad : ℕ
  input : PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=middle) (base:=receivingBase)
    f old fresh gates outputs width off ell control profile claims pad word R X
  rows : PublishedRowPlacement N cell recv amount (pub 0).val published.val.2.2
  /-- Registers at the end of geometry, before private placements. -/
  geometryRegs : Bank w
  /-- The terminal frozen geometry's actual RAM. -/
  geometry : Memory w
  /-- The chronological return of the two publication passes on the terminal frozen memory. -/
  scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) pub mac geometryRegs geometry
  scanState : scan.val.2=published.val.2
  scanCost : traceCost scan.val.1≤deliveryScanTicks D.entries D.teams D.sites
  dimensions : let l := LabelIndex.layout frame (readings published.val.2.2)
    l.cells=ar.cells ∧ l.cableCount=ar.cables ∧ l.deliveryCount=(D.directory pp lp).length ∧ l.labels=ar.alphabet
  /-- The real native scheduler of this admitted declaration at this own team. -/
  receipt : HeaderWriterReceipt ar D pp lp owner decl group pins f pub mac published.val.2.1 published.val.2.2

end RoutingISA.Evaluator.SignedPrep

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open BorderVNP.Cube Physical Tally JointHeader PackedHistoryCircuit LocalRow Crossing

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (skeleton : WireLayout (R+1) r link) (header : List Bool) (len : header.length=skeleton.header)
    (ar : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)
    (frame receivingBase : ℕ) (owner : ℕ → Fin (R+1)) (group : Fin ar.header.d → Fin (R+1))
    (word : Broadcast ar.n ar.header.d ar.header.cap)
    (pub : HeaderExterior skeleton header → Fin (R+1) → Arg → Word w)
    (mac : HeaderExterior skeleton header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior skeleton header → Fin (R+1) → Bank w) (mem : HeaderExterior skeleton header → Fin (R+1) → Memory w)

local notation3 (prettyPrint := false) "X" => HeaderExterior skeleton header
local notation3 (prettyPrint := false) "decl" => Prod.mk (Fin.ofNat (ar.n+1) (readCode (ar.n+1) word.1))
  (fun (p : Sym2 (Fin ar.header.d)) (j : Fin (ar.n+1)) => readCode (ar.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation3 (prettyPrint := false) "BF" u => G.transferFrame u skeleton.header (dst u)

set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

include len in
/-- Choose the checked header's layout from its bare physical sites. Every exterior
and team is represented by a site at the actual epoch and directory memories,
independently of whether a joint-preparation prefix has previously been supplied.
All public data and paid report inputs on those sites remain accessible after relayout. -/
theorem signed_candidate_frame {α ξ : ℝ} {scale : ℕ} (fit : Diagonal.RouteTableInputs ar D α ξ scale w frame link)
    {I : Type*} [Fintype I] (host : I → Fin ar.cells) (key : I ↪ ℕ) (sizes : I → ℕ)
    {D₀ : ℕ} {P A : Type*} {bits : P → ℕ} (N : Network D₀ P bits) (cell : N.Site → Fin ar.cells)
    (recv : A → Fin ar.cells) (amount : A → ℕ)
    (site : ∀ (x : X) u, SignedPrep.CandidateSite («X»:=TeamScales.exterior ξ r scale) ar D pp lp word owner decl group
      frame receivingBase (PL u) (G.processorFields u pin x.val (ib u) (hb u) (sb u)) (BF u) (guess u) (pub x u) (mac x u) (reg x u) (mem x u)
      host key sizes N cell recv amount)
    (subRoom : ∀ u, frame+13 < ib u ∧ ib u+(PL u).count≤ar.header.header)
    (copied : ∀ x : X,ReturnedHeaders G pin x.val skeleton w) (x₀ : X)
    (processors : D.processors=r) (literal : D.literal=G.program.length+t) (teams : D.teams=R+1)
    (literalRoom : D.literal ≤ TeamScales.literal α scale) (headRoom : (skeleton.header:ℝ) ≤ r*(scale:ℝ)^(24/25:ℝ))
    (valid : declarationInRange word) :
    ∃ (wire : WireLayout (R+1) r link) (same : wire.header=skeleton.header),
      let back := (HeaderExterior.changeLayout skeleton wire same header).symm
      let W := fun (x : HeaderExterior wire header) u => (site (back x) u).receipt
      ∃ F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back),
        PreparationFrame.WriterProjection G wire ar D pp lp owner decl group frame header pin guess dst ib hb sb
          (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back) (fun x u => (site (back x) u).epoch)
          (fun x u => (site (back x) u).published) (fun x u => (W x u).endReg)
          (fun x u => (W x u).out) (fun x u => (W x u).events) (fun x u => (W x u).history) F := by
  let first := site x₀ 0
  exact signed_shared_candidate G skeleton header len ar D pp lp pin guess dst ib hb sb frame owner group word pub mac reg mem
    (fun x u => (site x u).epoch) (fun x u => (site x u).published) (fun x u => (site x u).receipt)
    (fun x u => (site x u).empty) fit (fun x u => (site x u).origin) (fun x u => (site x u).pointers _)
    (fun x u => (site x u).sources) (fun x u => (site x u).fieldLength.le.trans_eq (site x u).origin)
    subRoom (fun x u => (site x u).space) copied x₀ host key sizes first.middle receivingBase first.placement
    first.actual processors literal teams literalRoom headRoom first.old first.fresh first.gates first.outputs
    first.width first.off first.ell first.control first.profile first.claims first.pad first.input valid

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedCandidateCubeWords
section
/-! # The field operands at a candidate's actual returned writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally TeamContraction JointHeader
open PackedHistoryCircuit Packing Packing.Directory LocalRow Transmission Crossing

variable {w R X : ℕ} (task : SignedTaskArena.Layout) {D : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    (raw : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
local notation3 (prettyPrint := false) "decl" => Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) raw.1))
  (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (raw.2 p j))
variable {owner : ℕ → Fin (R+1)} {group : Fin task.cube.header.d → Fin (R+1)}
    {frame receiving : ℕ} {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {mem : Memory w}
    {I : Type*} [Fintype I] {host : I → Fin task.cube.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {dim : ℕ} {P A : Type*} {bits : P → ℕ} {N : Network dim P bits} {cell : N.Site → Fin task.cube.cells}
    {recv : A → Fin task.cube.cells} {amount : A → ℕ}

set_option maxHeartbeats 1500000 in
/-- The candidate's own label run, field installer words and private report
pointers are read from the selected public writer at this exact exterior. -/
theorem CandidateSite.signed_witness_words
    (site : CandidateSite (X:=X) task.cube D pp lp raw owner decl group frame receiving
      pins fields f guess pub mac reg mem host key sizes N cell recv amount)
    (old : Fin 81 → Word w) (origin edges cells pinned subtotal : ℕ)
    (signed : site.old=routingExtension (task.extension pinned f.team subtotal old) D origin edges cells)
    (range : declarationInRange raw) (axes : task.cube.header.a=task.cube.n+1) (space : task.after.packed≤2^w)
    (descriptors : task.after.descriptors<2^w) (params : task.p.parameters<2^w) (src : ℕ → ℕ)
    (image : src=readings site.receipt.history.sharedInput) :
    let W := site.receipt.history
    SharedCubeWords task decl group f.team (readings pub) src (D.directory pp lp).length ∧
    NativeEntry task.cube frame site.control decl.1 R
      (powerHeaderImage task.cube f.dst (readings site.receipt.labeling.val.2.2))
      (readings site.published.val.2.2) (readings W.dataInput) ∧
    readings W.dataInput (frame+44)=task.after.descriptors ∧ readings W.dataInput (frame+81)=task.cube.stop ∧
      readings W.dataInput (frame+95)=task.p.parameters := by
  intro W
  have boot := site.input
  rw [signed] at boot
  have native := site.receipt.native_entry task site.placement f old origin edges cells pinned subtotal site.fresh
    site.gates site.outputs site.width site.off site.ell site.control site.profile site.claims site.pad raw site.actual boot
  have words := site.receipt.report_input_words task f old origin edges cells pinned subtotal site.fresh site.gates
    site.outputs site.width site.off site.ell site.control site.profile site.claims site.pad raw site.actual boot descriptors params
  rw [site.origin] at native words
  exact ⟨site.receipt.shared_cube_words task site.placement f old origin edges cells pinned subtotal site.fresh site.gates
      site.outputs site.width site.off site.ell site.control site.profile site.claims site.pad raw site.actual boot range axes space image,
    native,words⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end
