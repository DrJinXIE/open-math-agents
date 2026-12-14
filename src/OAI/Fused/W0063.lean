-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0037
import OAI.Fused.W0043
import OAI.Fused.B0357
import OAI.Computability.BorderVNP.PackedRoutingTeamAgreement
import OAI.Fused.W0007
import OAI.Fused.B0346
import OAI.Fused.W0031
import OAI.Fused.W0016
import OAI.Fused.W0042
import OAI.Fused.W0057
import OAI.Fused.W0017
import OAI.Fused.B0356
import OAI.Fused.W0012
import OAI.Fused.W0048

-- SOURCE OAI.Computability.BorderVNP.FiniteProfileSlottedFrame
section
/-! # Slotted writer operands on the true finite-field processor's prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open PackedHistoryCircuit Packing RoutingOutputs

private theorem pin_frame_of_core {w : ℕ} (B : PacketOperands) (other : Arg → Word w)
    (m : Memory w) (fitted : B.Fits w)
    (read : ∀ j : Fin 31, m (((B.bank other) 0).val+j.val)=(B.bank other) (Fin.ofNat 32 (j.val+1))) :
    Pins.Frame B.layout (readings (B.bank other)) (readings m) := by
  let pub := B.bank other
  have atWord (j : ℕ) (hj : j<31) : frameField (readings pub) (readings m) j = frameField
      (fun _ => 0) (operand pub) j := by
    simpa only [frameField,readings,operand,Nat.zero_add,pub] using congrArg Fin.val (read ⟨j,hj⟩)
  have p := (B.packetFrame other fitted).pins
  exact ⟨(atWord 0 (by decide)).trans p.team,(atWord 1 (by decide)).trans p.teams,
    (atWord 2 (by decide)).trans p.processors,(atWord 3 (by decide)).trans p.literal,
    (atWord 4 (by decide)).trans p.link,(atWord 21 (by decide)).trans p.ibase,
    (atWord 22 (by decide)).trans p.hbase,(atWord 23 (by decide)).trans p.width,
    (atWord 24 (by decide)).trans p.starbase⟩

variable {R r lit link inner n w o nt ng : ℕ} {Edge : Type} {Q Γ : Type} {K : Type*} [Field K]
variable (G : Wiring R r lit 0 link inner n Edge) (L : Routing.WireLayout (R+1) r link) (u : Fin (R+1))
variable (ext : Exterior R r link → Bool) (bank : Bank w)
variable (lib : Fin 8 → TeamSite.Macro Q Γ nt ng) (ret : FieldProcessor.Returns Q Γ K nt 8) (fuel : ℕ)

set_option maxRecDepth 5000 in
/-- Read the actual pin frame, five native schedule pointers and three writer
pointers on the intermediate private-placement memory of any finite exterior.
Only the immutable scalar choices are common between different exteriors. -/
theorem FrontReceipt.slotted_frame (task : SignedTaskArena.Layout) (D : Directory.Layout)
    (other : Arg → Word w) (extra : Fin 81 → Word w) (start pinClock fresh origin gap : ℕ)
    (headerBits : List Bool) (words : Fin o → ℕ) :
    let A := ProfileArena.arena G L ([] : List (Word w))
    let B := ProfileArena.operands G L ([] : List (Word w)) extra Fin.elim0 start u
    let params := core (withDemandBase (task.routeBank A.frame other) A.next) origin task.cube.cables task.cube.cells
    let pub := B.bank params
    let fields := G.processorFields u Fin.elim0 ext A.ibase A.hbase A.dense
    let pl := privateLayout A.frame origin task.cube.cables task.cube.cells D.entries D.description gap
    B.Fits w → A.next ≤ fresh → A.next ≤ origin → A.next < 2^w → task.cube.stop < 2^w →
    (extra 41).val=task.cube.hostDirectory →
    ∀ (z : Returns profileFront pub (TeamSiteEvents.macros lib fuel) bank (processorMemory fields w)),
      FrontReceipt G u ext A.ibase A.hbase A.dense L.header A.broadcastBase pub bank lib ret fuel z A.copied extra
        headerBits pinClock fresh origin words →
      ∀ placed : Memory w, pl.Image (readings z.val.2.2) D.entries (readings placed) →
      Pins.Frame B.layout (readings pub) (readings placed) ∧
      (∀ count, TablePointers (task.cube.table A.frame count) (readings placed)) ∧
      readings placed ((pub 0).val+8)=A.next ∧ readings placed ((pub 0).val+12)=task.cube.records ∧
      readings placed ((pub 0).val+72)=task.cube.hostDirectory := by
  intro A B params pub fields pl fitted freshLo originLo nextFit cubeFit host z receipt placed place
  have frame : (pub 0).val=A.frame := B.frameBase_word _ fitted
  have broadcast : A.frame+112 ≤ A.broadcastBase := by change A.frame+112 ≤ A.frame+112+A.copied; omega
  have lo : A.broadcastBase+L.header=A.ibase := rfl
  have endLo : A.ibase+A.count ≤ A.next := by change A.ibase+A.count ≤ A.ibase+A.count+A.count; omega
  have high : A.ibase ≤ A.hbase := Nat.le_add_right ..
  obtain ⟨_,hw,he⟩ := receipt.route_sources G u ext A.ibase A.hbase A.dense L.header A.broadcastBase pub bank
    lib ret fuel (frame ▸ broadcast) (by omega) (by omega) (endLo.trans freshLo)
  have low (j : ℕ) (hj : j<112) : placed ((pub 0).val+j) = z.val.2.2 ((pub 0).val+j) := by
    apply Fin.ext
    apply private_before_ends place
    dsimp only [bases]; omega
  have ordinary (j : Fin 31) := (low j.val (by have := j.isLt; omega)).trans (hw j)
  have pointers (c : ℕ) : TablePointers (task.cube.table A.frame c) (readings placed) := by
    apply pinnedTablePointers task B A.frame c other origin task.cube.cables task.cube.cells placed cubeFit
    intro i hi
    have lt : i<31 := by simp at hi; omega
    have raw := ordinary ⟨i,lt⟩
    rw [frame] at raw
    convert raw using 1
    simp at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> rfl
  have raw : (pub 9).val=A.next := Nat.mod_eq_of_lt nextFit
  have rawAt := congrArg Fin.val (ordinary (8 : Fin 31))
  have hostAt := congrArg Fin.val (he (41 : Fin 81))
  change (z.val.2.2 ((pub 0).val+31+41)).val=(extra 41).val at hostAt
  refine ⟨pin_frame_of_core B params placed fitted ordinary,pointers,rawAt.trans raw,?_,?_⟩
  · rw [frame]; exact (pointers 0).records
  · exact (congrArg Fin.val (low 72 (by decide))).trans (by rw [←host]; exact hostAt)

end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteProfileSlottedNetwork
section
/-! # Genuine seven-word receiving slots on a finite candidate's selected network -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open PackedHistoryCircuit Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank
open scoped Classical

private theorem private_size_le {C E : ℕ} {A : Type*} [Fintype A] (sc : A → Fin C) (sw : A → ℕ)
    (old : Fin E → Fin C) (gap desc : ℕ) (c : Fin C) :
    DataSlabs.size (Sum.elim (Sum.elim sc id) old)
      (Sum.elim (Sum.elim sw (fun _ : Fin C => gap)) (fun _ : Fin E => desc)) c ≤
        DataSlabs.size sc sw c+gap+E*desc := by
  let cell := Sum.elim sc (id : Fin C → Fin C)
  let width := Sum.elim sw (fun _ : Fin C => gap)
  change DataSlabs.size (Sum.elim cell old) (Sum.elim width (fun _ => desc)) c ≤ _
  rw [←reservedSize sc sw gap c]
  change (∑ i : (A ⊕ Fin C) ⊕ Fin E, if Sum.elim cell old i = c then Sum.elim width (fun _ => desc) i else 0) ≤ _
  rw [Fintype.sum_sum_type]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _i : Fin E, desc := Finset.sum_le_sum fun i _ => by
      simp only [Sum.elim_inr]
      by_cases h : old i = c <;> simp [h]
    _ = E*desc := by simp

variable {R r lit link inner n w o nt ng : ℕ} {Edge : Type} {Q Γ : Type} {K : Type*} [Field K]
variable (G : Wiring R r lit 0 link inner n Edge) (L : Routing.WireLayout (R+1) r link) (u : Fin (R+1))
variable (ext : Exterior R r link → Bool) (bank : Bank w)
variable (lib : Fin 8 → TeamSite.Macro Q Γ nt ng) (ret : FieldProcessor.Returns Q Γ K nt 8) (fuel : ℕ)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
/-- At a reached finite profile, derive all writer operands from actual network
representation, geometry output and native private placement. The slot model includes
the report gap and every retained original private description. -/
noncomputable def FrontReceipt.slottedNetwork {D s p depth k b : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {σ : Type*} [Fintype σ] (task : SignedTaskArena.Layout) (dir : Directory.Layout)
    (N : Network D P bits) (cell : N.Site → Fin task.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (F : Fields s task.cube.cables p task.cube.cells depth k b σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c, (F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ t, bits (live t)=dir.block)
    (other : Arg → Word w) (extra : Fin 81 → Word w) (start pinClock fresh origin gap : ℕ)
    (headerBits : List Bool) (words : Fin o → ℕ) :
    let A := ProfileArena.arena G L ([] : List (Word w))
    let B := ProfileArena.operands G L ([] : List (Word w)) extra Fin.elim0 start u
    let pub := B.bank (core (withDemandBase (task.routeBank A.frame other) A.next) origin task.cube.cables task.cube.cells)
    let fields := G.processorFields u Fin.elim0 ext A.ibase A.hbase A.dense
    let pl := privateLayout A.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
    let lo := (bases origin task.cube.cables task.cube.cells dir.entries).livePairs
    let sc := Sum.elim (fun x : SuppliedWord N cell => x.1) (id : Fin task.cube.cells → Fin task.cube.cells)
    let sw := Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)
    let si := reserveID (C:=task.cube.cells) (suppliedID N cell edgeID portID)
    B.Fits w → A.next ≤ fresh → A.next ≤ origin → A.next < 2^w → task.cube.stop < 2^w →
    (extra 41).val=task.cube.hostDirectory → A.next+7*dir.candidates ≤ task.cube.header.header →
    dir.teams=R+1 → dir.processors=r → dir.literal=G.program.length+lit → 0<dir.fields →
    dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2) → dir.DestinationBounds →
    (∀ c, suppliedSize N cell c+gap+dir.entries*dir.description ≤ task.cube.cellStride) →
    ∀ (z : Returns profileFront pub (TeamSiteEvents.macros lib fuel) bank (processorMemory fields w)),
      FrontReceipt G u ext A.ibase A.hbase A.dense L.header A.broadcastBase pub bank lib ret fuel z A.copied extra
        headerBits pinClock fresh origin words →
      Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings z.val.2.2) →
      pl.Fits w (readings z.val.2.2) →
      ∀ mid : Memory w, pl.Image (readings z.val.2.2) dir.entries (readings mid) →
      SlottedWriter task.cube dir (ISA.placement (readings mid) pl.raw) (ISA.placement (readings mid) lo)
        B.layout pub mid A.next (Sum.elim sc (cell ∘ original)) (numbered si)
        (Sum.elim sw (fun _ => dir.description)) := by
  intro A B pub fields pl lo sc sw si fits freshLo originLo nextFit cubeFit host rawRoom dt dp dl active
    tail bound cap z receipt img fit mid place
  have pointers := receipt.slotted_frame G L u ext bank lib ret fuel task dir other extra start pinClock
    fresh origin gap headerBits words fits freshLo originLo nextFit cubeFit host z mid place
  have placed := img.networkPlacement N cell aux siteID edgeID portID F net ids wireFit dir original live liveWidth
    A.frame origin gap (readings z.val.2.2) (readings mid) place fit
  have sep := task.cube.separated
  have headLow : task.cube.header.header ≤ task.cube.packetEnd := by
    unfold CubeArena.Layout.packetEnd CubeHeaderInstall.bankStop CubeHeaderInstall.Inputs.packetBase; omega
  have upto : A.next ≤ task.cube.pairBase := by omega
  have ht : B.layout.stride=A.stride := by
    dsimp only [B,ProfileArena.operands,operandsAtSite,Wiring.pinLayout,A,ProfileArena.arena,Pins.Layout.stride,
      Pins.Layout.offset,StartupArena.stride]
    omega
  have lower : A.frame+112 ≤ A.next := by
    dsimp only [StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]; omega
  refine ⟨pointers.1,pointers.2.2,?_,?_,dt,active,tail,Nat.zero_lt_succ _,dp,dl,?_,?_,placed,bound,?_⟩
  · have base : (pub 0).val=A.frame := B.frameBase_word _ fits
    rw [base]; exact lower
  · have len := dir.directory_length_le (ISA.placement (readings mid) pl.raw) (ISA.placement (readings mid) lo)
    omega
  · rw [ht]; exact (show r*A.stride ≤ A.next by change A.frame ≤ A.next; omega).trans upto
  · change A.ibase+A.count ≤ task.cube.pairBase
    exact (show A.ibase+A.count ≤ A.next by unfold StartupArena.next StartupArena.hbase; omega).trans upto
  · intro c
    apply (private_size_le _ _ _ gap dir.description c).trans
    simpa only [dataSlabs_size] using cap c

end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteProfilePublishedLabels
section
/-! # The actual label chooser on a published finite-field directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open PackedHistoryCircuit Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

variable {w : ℕ}

/-- Every occupied natural descriptor from the slotted writer is encoded
without wrapping, by its own real key and the size of that key's cell. -/
theorem slotted_row_words {a : CubeArena.Layout} {D : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pins : Pins.Layout} {pub : Arg → Word w} {mid : Memory w} {base : ℕ}
    {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {width : I → ℕ}
    (write : SlottedWriter a D pp lp pins pub mid base cell id width)
    (teams : D.teams ≤ 2^w) (procs : D.processors ≤ 2^w) (fields : D.fields ≤ 2^w)
    (literal : D.literal<2^w) (cells : a.cells ≤ 2^w) (stride : a.cellStride ≤ 2^w) :
    ∀ i : Fin (D.directory pp lp).length,∀ j ∈ (D.directory pp lp)[i.val].words,j<2^w := by
  apply D.populated_words_fit_of_slabs pp lp write.destinations write.fields write.tailRoom teams procs fields literal
  · intro key
    rw [write.placement.entry]
    exact (cell (write.placement.key key)).isLt.trans_le cells
  · intro key
    rw [write.placement.entry,←write.placement.width_eq]
    exact (DataSlabs.base_end_le cell id width (write.placement.key key)).trans ((write.slabs _).trans stride)

/-- The public cells, cable endpoints and receiving rows read by the
actual chooser after publication. The equivalence of cell IDs is the
canonical cast by the computed count, so separate exterior runs can use it. -/
theorem slotted_label_placement {D s t d k b : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (a : CubeArena.Layout) (dir : Directory.Layout) (N : Network D P bits) (cell : N.Site → Fin a.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin a.cables) (portID : P ↪ Fin t)
    (F : Fields s a.cables t a.cells d k b σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (widthFit : b ≤ w) (positive : 0<a.cells)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ j,bits (live j)=dir.block)
    (pub : Arg → Word w) (base origin gap : ℕ) (before mid : Memory w) :
    let head := (pub 0).val
    let h := privateLayout head origin a.cables a.cells dir.entries dir.description gap
    let tables := bases origin a.cables a.cells dir.entries
    let pp := ISA.placement (readings mid) h.raw
    let lp := ISA.placement (readings mid) tables.livePairs
    let rows := dir.directory pp lp
    let m := readings (ISA.publish mid head base rows)
    let l := LabelIndex.layout head m
    ∀ {I : Type*} [Fintype I] {sc : I → Fin a.cells} {sid : I ↪ ℕ} {sw : I → ℕ} {pins},
    SlottedWriter a dir pp lp pins pub mid base sc sid sw →
    Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings before) →
    h.Image (readings before) dir.entries (readings mid) → h.Fits w (readings before) →
    Header head origin a.cables a.cells dir.entries (readings before) →
    base+7*dir.candidates ≤ origin → origin < 2^w →
    dir.teams ≤ 2^w → dir.processors ≤ 2^w → dir.fields ≤ 2^w → dir.literal<2^w →
    a.cells ≤ 2^w → a.cellStride ≤ 2^w →
    ∃ (count : l.cells=a.cells) (ep : Endpoints l m) (edges : N.CrossingEdge cell ↪ Fin l.cableCount)
      (del : Fin rows.length ≃ Fin l.deliveryCount) (recv : Fin rows.length → Fin a.cells),
      (∀ i, (recv i).val=rows[i.val].cell) ∧
      RowPlacement (networkRows N cell recv (fun i => rows[i.val].width)) (fromTables l m ep)
        (finCongr count.symm) (edges.sumMap del.toEmbedding) := by
  intro head h tables pp lp rows m l I _ sc sid sw pins write img placed fit headWords span hi
    teams procs fields literal cells stride
  have num : rows.length ≤ dir.candidates := dir.directory_length_le pp lp
  have low := write.rawStart
  change head+112 ≤ base at low
  have early : head+11 < origin := by omega
  have src : readings before (head+8)=base :=
    (private_before_ends placed _ (by dsimp [bases]; omega)).symm.trans write.pointers.1
  obtain ⟨ca,cc,de,rc,cn⟩ := chooser_header (readings before) mid rows headWords src early (by omega) placed (by omega)
  change l.cables=origin at ca
  change l.cableCount=a.cables at cc
  change l.deliveries=base at de
  change l.deliveryCount=rows.length at rc
  change l.cells=a.cells at cn
  let named : LabelIndex.Layout := {l with cables:=origin,cableCount:=a.cables,deliveries:=base,deliveryCount:=rows.length,cells:=a.cells}
  have same : named=l := by dsimp only [named]; rw [←ca,←cc,←de,←rc,←cn]
  obtain ⟨recv,atCell,ep,del,matchRows⟩ := after_private_placement named N cell aux siteID edgeID portID F x net ids
    wireFit hk widthFit positive dir original live liveWidth write.destinations head gap (readings before) mid
    img placed fit rfl (by change head+9<origin; omega) (by change head+9<base; omega)
    (Or.inr (by change base+7*rows.length ≤ origin; omega)) (slotted_row_words write teams procs fields literal cells stride)
  let witness (v : LabelIndex.Layout) := ∃ (count : v.cells=a.cells) (ep : Endpoints v m)
    (edges : N.CrossingEdge cell ↪ Fin v.cableCount) (del : Fin rows.length ≃ Fin v.deliveryCount)
    (recv : Fin rows.length → Fin a.cells), (∀ i, (recv i).val=rows[i.val].cell) ∧
      RowPlacement (networkRows N cell recv (fun i => rows[i.val].width)) (fromTables v m ep)
        (finCongr count.symm) (edges.sumMap del.toEmbedding)
  exact (congrArg witness same).mp ⟨rfl,ep,CableTriples.wireOrd N cell edgeID,del,recv,atCell,matchRows⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteProfilePinnedHeaders
section
/-! # The finite candidate's common routing, geometry and cube frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open PackedHistoryCircuit Packing RoutingOutputs GeometryAdvice DiagonalResidueRAM CubeHeaderInstall

variable {R r lit link inner n w o nt ng : ℕ} {Edge : Type} {Q Γ : Type} {K : Type*} [Field K]
variable (G : Wiring R r lit 0 link inner n Edge) (L : Routing.WireLayout (R+1) r link) (u : Fin (R+1))
variable (ext : Exterior R r link → Bool) (bank : Bank w)
variable (lib : Fin 8 → TeamSite.Macro Q Γ nt ng) (ret : FieldProcessor.Returns Q Γ K nt 8) (fuel : ℕ)

set_option maxRecDepth 4500 in
/-- One concrete wide extension supplies both the geometry output schema and
the true native cube-table pointers, including the host bank at word 72. -/
theorem FrontReceipt.routing_headers (task : SignedTaskArena.Layout) (D : Directory.Layout)
    (other : Arg → Word w) (old : Fin 81 → Word w)
    (raw subt start clock fresh origin profile gates outputs width off ell : ℕ)
    (hdr : List Bool) (words : Fin o → ℕ) :
    let A := ProfileArena.arena G L ([] : List (Word w))
    let extra := signedProfileExtension task old D origin task.cube.cables task.cube.cells raw u.val subt
      fresh profile gates outputs width off ell
    let B := ProfileArena.operands G L ([] : List (Word w)) extra Fin.elim0 start u
    let other' := withDemandBase (task.routeBank A.frame other) A.next
    let pub := B.bank (core other' origin task.cube.cables task.cube.cells)
    let F := G.processorFields u Fin.elim0 ext A.ibase A.hbase A.dense
    B.Fits w → A.next ≤ fresh → A.next < 2^w → task.cube.stop < 2^w →
    controlsBase origin task.cube.cables task.cube.cells D.entries (D.teams*D.sites)+8 < 2^w →
    ∀ z : Returns profileFront pub (TeamSiteEvents.macros lib fuel) bank (processorMemory F w),
    FrontReceipt G u ext A.ibase A.hbase A.dense L.header A.broadcastBase pub bank lib ret fuel z A.copied extra
      hdr clock fresh origin words →
      (pub 0).val=A.frame ∧ (extra 41).val=task.cube.hostDirectory ∧
      Header A.frame origin task.cube.cables task.cube.cells D.entries (readings z.val.2.2) ∧
      readings z.val.2.2 (A.frame+92)=controlsBase origin task.cube.cables task.cube.cells D.entries (D.teams*D.sites) ∧
      readings z.val.2.2 (A.frame+8)=A.next := by
  intro A extra B other' pub F fitted reserve small room control z receipt
  have frame : (pub 0).val=A.frame := B.frameBase_word _ fitted
  have fr : A.frame+112 ≤ A.broadcastBase := by change A.frame+112 ≤ A.frame+112+A.copied; omega
  have ib : A.broadcastBase+L.header=A.ibase := rfl
  have hb : A.ibase+A.count=A.hbase := rfl
  have nx : A.hbase+A.count=A.next := rfl
  obtain ⟨_,ordinary,extended⟩ := receipt.route_sources G u ext A.ibase A.hbase A.dense L.header
    A.broadcastBase pub bank lib ret fuel (frame ▸ fr) (by omega) (by omega) (by change A.ibase+A.count ≤ fresh; omega)
  let prev := pinFields (task.extension raw u.val subt old) (Allocation.stop fresh profile gates outputs width w)
    task.cube.header.d (task.cube.n+1) (task.cube.h*task.cube.b) task.cube.header.blocks profile
    (Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
  have before := routing_frame_of_words B other' (directoryFields prev D) origin task.cube.cables task.cube.cells D.entries
    (D.teams*D.sites) fresh profile gates outputs width off ell z.val.2.2 (by omega) ordinary (fun i => by
      rw [extended i]; exact congrFun (signedProfileExtension_geometry ..) i)
  have hostFit : task.cube.hostDirectory<2^w := by
    have ord := task.cube.writer_order
    omega
  have get : (extra 41).val=task.cube.hostDirectory := by
    rw [show extra 41=task.extension raw u.val subt old 41 from signedProfileExtension_taskWord task old D origin task.cube.cables task.cube.cells raw u.val subt fresh profile gates outputs width off ell 41 (by decide)]
    rw [task.extension_cube raw u.val subt old 41 (by decide)]
    exact Nat.mod_eq_of_lt hostFit
  have rawAt := congrArg Fin.val (ordinary (8 : Fin 31))
  have arg : (pub 9).val=A.next := Nat.mod_eq_of_lt small
  exact ⟨frame,get,frame ▸ before.header,frame ▸ before.control,frame ▸ rawAt.trans arg⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteProfilePublishedWriter
section
/-! # Slotted writer and chooser returned by the actual finite publication program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open PackedHistoryCircuit Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank GeometryAdvice DiagonalResidueRAM CubeHeaderInstall
open BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

variable {R r lit link inner n w nt ng : ℕ} {Edge : Type} {Q Γ : Type} {K : Type*} [Field K]
variable (G : Wiring R r lit 0 link inner n Edge) (L : Routing.WireLayout (R+1) r link) (u : Fin (R+1))
variable (ext : Exterior R r link → Bool) (bank : Bank w)
variable (lib : Fin 8 → TeamSite.Macro Q Γ nt ng) (ret : FieldProcessor.Returns Q Γ K nt 8) (fuel : ℕ)

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2500000 in
/-- For every actual accepted field profile, execute the two publication passes
on its own native memory, yielding the complete writer input and the corresponding
physical chooser placement, on exactly the same private placement return. -/
theorem FrontReceipt.published_writer {D s p depth k b v : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits) (cell : N.Site → Fin task.cube.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (F : Fields s task.cube.cables p task.cube.cells depth k b σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^b)
    (hk : k ≤ b) (widthFit : b ≤ w) (positive : 0<task.cube.cells)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ t,bits (live t)=dir.block)
    (other : Arg → Word w) (old : Fin 81 → Word w) (gapIndex : 8<v) (controls : Fin v → Fin (2^b))
    (raw subt o start clock profile gates off ell : ℕ) (hdr : List Bool) (len : hdr.length=L.header) :
    let a := task.cube
    let A := ProfileArena.arena G L ([] : List (Word w))
    let outputs := a.cables*3+(RoutingOutputs.count a.cables a.cells dir.entries (dir.teams*dir.sites)+
      ((a.cells+(dir.entries+a.cells))+(v+o)))
    let fresh := A.next+7*dir.candidates
    let origin := Allocation.dest fresh profile gates outputs b
    let extra := signedProfileExtension task old dir origin a.cables a.cells raw u.val subt fresh profile gates outputs b off ell
    let B := ProfileArena.operands G L ([] : List (Word w)) extra Fin.elim0 start u
    let params := core (withDemandBase (task.routeBank A.frame other) A.next) origin a.cables a.cells
    let pub := B.bank params
    let fields := G.processorFields u Fin.elim0 ext A.ibase A.hbase A.dense
    let mac := TeamSiteEvents.macros lib fuel
    let f := G.transferFrame u L.header A.broadcastBase
    let h := privateLayout A.frame origin a.cables a.cells dir.entries dir.description (controls ⟨8,gapIndex⟩).val
    let tables := bases origin a.cables a.cells dir.entries
    let sc := Sum.elim (fun j : SuppliedWord N cell => j.1) (id : Fin a.cells → Fin a.cells)
    let sw := Sum.elim (supplyWidth N cell) (fun _ : Fin a.cells => (controls ⟨8,gapIndex⟩).val)
    let si := reserveID (C:=a.cells) (suppliedID N cell edgeID portID)
    B.Fits w → A.next < 2^w → a.stop < 2^w → fresh ≤ a.header.header →
    controlsBase origin a.cables a.cells dir.entries (dir.teams*dir.sites)+8<2^w →
    dir.teams=R+1 → dir.processors=r → dir.literal=G.program.length+lit → dir.link=link →
    dir.DestinationBounds → 0<dir.fields → dir.processors≤dir.sites → dir.entries≤dir.teams*dir.sites →
    dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2) →
    (∀ c, suppliedSize N cell c+(controls ⟨8,gapIndex⟩).val+dir.entries*dir.description ≤ a.cellStride) →
    ISA.wordBound (ISA.placementBound dir tables.privatePairs tables.livePairs a.cellStride)<2^w →
    a.cells ≤ 2^w → ∀ words : Fin outputs → ℕ, ∀ z : Returns profileFront pub mac bank (processorMemory fields w),
    FrontReceipt G u ext A.ibase A.hbase A.dense L.header A.broadcastBase pub bank lib ret fuel z A.copied extra
      hdr clock fresh origin words →
    Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings z.val.2.2) →
    readings z.val.2.2 (controlsBase origin a.cables a.cells dir.entries (dir.teams*dir.sites)+8)=(controls ⟨8,gapIndex⟩).val →
    ∃ (es fs : List (TeamRAM.Event w)) (mr fr : Bank w) (mid : Memory w),
      let pp := ISA.placement (readings mid) h.raw
      let lp := ISA.placement (readings mid) tables.livePairs
      let rows := dir.directory pp lp
      let out := ISA.publish mid A.frame A.next rows
      let lab := LabelIndex.layout A.frame (readings out)
      Runs pub mac PrivatePlacement.program z.val.2.1 z.val.2.2 es mr mid ∧
      h.Image (readings z.val.2.2) dir.entries (readings mid) ∧ h.Fits w (readings z.val.2.2) ∧
      Runs pub mac ISA.program mr mid fs fr out ∧
      Runs pub mac (.seq PrivatePlacement.program ISA.program) z.val.2.1 z.val.2.2 (es++fs) fr out ∧
      traceCost (es++fs) ≤ deliveryScanTicks dir.entries dir.teams dir.sites ∧
      (∀ e∈es++fs,e.choices=[] ∧ e.sign=.plus) ∧
      ProfileRouteInputs fields f pub (Pins.extendGuess (noPin G u A.ibase A.hbase A.dense)) out ∧
      LocalRow.BootPins pub f extra hdr out ∧
      (∃ writer : SlottedWriter a dir pp lp B.layout pub mid A.next (Sum.elim sc (cell ∘ original))
        (numbered si) (Sum.elim sw (fun _ => dir.description)), ∀ key,
        writer.placement.key key = key.elim Sum.inr (fun j => Sum.inl (Sum.inl (suppliedPort N cell (live j))))) ∧
      ∃ (count : lab.cells=a.cells) (ep : Endpoints lab (readings out))
        (edges : N.CrossingEdge cell ↪ Fin lab.cableCount) (del : Fin rows.length ≃ Fin lab.deliveryCount)
        (recv : Fin rows.length → Fin a.cells), (∀ i,(recv i).val=rows[i.val].cell) ∧
        RowPlacement (networkRows N cell recv (fun i => rows[i.val].width)) (fromTables lab (readings out) ep)
          (finCongr count.symm) (edges.sumMap del.toEmbedding) := by
  intro a A outputs fresh origin extra B params pub fields mac f h tables sc sw si fitted nextFit cubeFit
    headerFloor control dt dp dl dlink bounds fieldsPos procs entries tail cellRoom wordRoom cells words z receipt img gap
  let prev := pinFields (task.extension raw u.val subt old) (Allocation.stop fresh profile gates outputs b w)
    a.header.d (a.n+1) (a.h*a.b) a.header.blocks profile (declarationCap a.n a.header.d a.header.blocks a.b a.h a.s)
  have geom : extra=Allocation.fields (controlsExtension (directoryFields prev dir) origin a.cables a.cells dir.entries
      (dir.teams*dir.sites)) fresh profile gates outputs b off ell := signedProfileExtension_geometry ..
  have fd : fresh ≤ origin := by dsimp only [origin,Allocation.dest,Allocation.temp]; omega
  have nf : A.next ≤ fresh := Nat.le_add_right ..
  have ht : dir.teams ≤ 2^w := by rw [dt]; exact (fitted B.layout.teams (by simp [PacketOperands.values])).le
  have hp : dir.processors ≤ 2^w := by rw [dp]; exact (fitted B.layout.processors (by simp [PacketOperands.values])).le
  have hl : dir.literal < 2^w := by rw [dl]; exact fitted B.layout.literal (by simp [PacketOperands.values])
  have small : ISA.placementBound dir tables.privatePairs tables.livePairs a.cellStride < 2^w := by
    let v := ISA.placementBound dir tables.privatePairs tables.livePairs a.cellStride
    change 32*(v+1)^4 < 2^w at wordRoom
    nlinarith only [wordRoom,Nat.zero_le (v^4),Nat.zero_le (v^3),Nat.zero_le (v^2)]
  have wide : tables.livePairs<2^w ∧ a.cellStride<2^w := by dsimp only [ISA.placementBound] at small; omega
  have hf : dir.fields ≤ 2^w := by
    have count := bounds.fields
    have two : 2 ≤ 2^w := by
      dsimp only [StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense] at nextFit
      omega
    omega
  obtain ⟨base,host,head,controlAt,_⟩ := receipt.routing_headers G L u ext bank lib ret fuel task dir other old raw subt
    start clock fresh origin profile gates outputs b off ell hdr words fitted nf nextFit cubeFit control z
  have primary : A.frame+92<2^w := by
    dsimp only [StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense] at nextFit
    omega
  have ready := img.privateFit N cell aux siteID edgeID portID F net ids wireFit original (live ∘ finProdFinEquiv.symm)
    A.frame origin dir.description (controls ⟨8,gapIndex⟩).val (readings z.val.2.2) primary (by rw [controlAt]; exact control)
    wide.1 (fun c => (cellRoom c).trans_lt wide.2)
  have receipt' := receipt
  rw [geom] at receipt'
  obtain ⟨es,fs,mr,fr,mid,first,placed,second,joined,paid,ordinary,source,boot⟩ :=
    FrontReceipt.publish_image G L u ext bank lib ret fuel o v gapIndex dir N cell aux siteID edgeID portID F x net ids wireFit
      original (live ∘ finProdFinEquiv.symm) controls (task.routeBank A.frame other) prev start profile gates off ell
      a.cellStride clock hdr len fitted ⟨dt,dp,dl,dlink⟩ bounds (dt ▸ Nat.zero_lt_succ R) fieldsPos procs entries
      (by omega) control cellRoom wordRoom words z receipt' img gap
  rw [←geom] at boot
  let W := receipt.slottedNetwork G L u ext bank lib ret fuel task dir N cell aux siteID edgeID portID F x net
    ids wireFit original live liveWidth other extra start clock fresh origin (controls ⟨8,gapIndex⟩).val hdr words fitted nf
    (nf.trans fd) nextFit cubeFit host headerFloor dt dp dl fieldsPos tail bounds cellRoom z img ready mid placed
  refine ⟨es,fs,mr,fr,mid,first,placed,ready,second,joined,paid,ordinary,source,boot,⟨W,fun key => by cases key <;> rfl⟩,?_⟩
  have labels := slotted_label_placement a dir N cell aux siteID edgeID portID F x net ids wireFit hk widthFit positive
    original live liveWidth pub A.next origin (controls ⟨8,gapIndex⟩).val z.val.2.2 mid W img
    (base ▸ placed) (base ▸ ready) (base ▸ head) fd (by dsimp only [controlsBase,bases] at control; omega)
    ht hp hf hl cells wide.2.le
  rw [←base]
  exact labels

end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorMergedHostScore
section
/-! # The post-splice native host product at the routed physical cell inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Merged

open Crossing Packing Packing.Inherited FiniteDiagonal FiniteDiagonal.CellTrace BorderVNP.Cube BorderVNP.Cube.Physical
open VPVNP.BurstRAM RoutingISA RoutingISA.CellPacket.Supplement TeamRAM
open scoped Classical BigOperators

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ) (bank : Ports bits) (z : V.Public R)
  (u : Fin (R+1)) (digits : ℕ) (rows : List Reports.Row)
  (order : Fin rows.length ≃ {c : L.Cell // V.cellOwner R z c = u})
  {Orig : Type} {w : ℕ} (l : TypedTaskBuilder.Layout) (raw : ℕ → ℕ) (owned : ℕ → Batch.Owned Orig)
  (supplied : ℕ → List Bool) (claim : ℕ → Fin (Fintype.card F) → Fin digits → Bool)

private noncomputable abbrev X := Reports.inputs l raw owned supplied (fun _ => digits) claim
local notation "site₀" i => rowSite V R z u rows order i
local notation "input₀" i => rowInput V R bank z u rows order i

/-- The true placed typed input and the merged validator coincide, from the
original sparse geometry fields, the delivered boundary order and the
same scalar report stream that the checker and scalar macro share. -/
theorem placed_validator {i : Fin rows.length}
    (geometry : (owned i.val).placed.directory = Placement.packet N L.cell (order i).val
      V.siteID S.edgeID S.portID S.site (Reports.fields (site₀ i).size (Fintype.card F) digits))
    (work : (owned i.val).placed.privateWires=(site₀ i).work)
    (external : (owned i.val).placed.external=supplied i.val++FiniteScalarRounds.stream F (claim i.val))
    (delivered : supplied i.val=List.ofFn (input₀ i)) :
    TypedBatch.cellInput (owned i.val).placed = validator (site₀ i) digits (input₀ i) (claim i.val) := by
  rw [← report_directory N L.cell (order i).val V.siteID S.edgeID S.portID S.site] at geometry
  unfold TypedBatch.cellInput validator
  rw [geometry,work,external,delivered]
  rfl

/-- Each actual native owned-row contribution is the physical merged row
score on its true public endpoints and chronological field-report matrix. -/
theorem hostFactor_rowScore (pub : Arg → Word w) (m : Memory w) (published : readings m=l.published raw)
    (apart : Reports.MetaOutside l (l.before raw l.cells) owned) {n : ℕ}
    (ready : Cells.Prepared (X digits l raw owned supplied claim) pub
      (Batch.written m (fun j => (owned j).cell) (l.before raw l.cells)) n)
    (count : l.before raw l.cells=rows.length)
    (geometry : ∀ i : Fin rows.length, (owned i.val).placed.directory = Placement.packet N L.cell (order i).val
      V.siteID S.edgeID S.portID S.site (Reports.fields (site₀ i).size (Fintype.card F) digits))
    (work : ∀ i : Fin rows.length, (owned i.val).placed.privateWires=(site₀ i).work)
    (delivered : ∀ i : Fin rows.length, supplied i.val=List.ofFn (input₀ i)) :
    (X digits l raw owned supplied claim).hostFactor pub
      (Batch.written m (fun j => (owned j).cell) (l.before raw l.cells)) =
      ∏ i : Fin rows.length, rowScore V R bank z u digits rows order i (claim i.val) := by
  rw [Reports.hostFactor_after_splice _ _ _ _ _ _ _ _ published apart ready]
  have cast : (∏ i : Fin (l.before raw l.cells), ((TypedBatch.cellInput (owned i.val).placed).weight : F) *
      reportScalar digits (claim i.val)) = ∏ i : Fin rows.length, ((TypedBatch.cellInput (owned i.val).placed).weight : F) *
      reportScalar digits (claim i.val) :=
    (finCongr count).prod_comp (fun i => ((TypedBatch.cellInput (owned i.val).placed).weight : F) * reportScalar digits (claim i.val))
  rw [cast]
  apply Finset.prod_congr rfl
  intro i _
  have data := ready.bank i.val (i.isLt.trans_eq count.symm)
  have hv := placed_validator V R bank z u digits rows order owned supplied claim (geometry i) (work i) data (delivered i)
  rw [hv]
  rfl

end FiniteEvaluator.Merged

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorMergedLogicalRows
section
/-! # Host factors on decoded logical cells for both real argument formats -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA RoutingISA.CellPacket.Supplement
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F] {Orig : Type} {w : ℕ}

/-- The true global owner scan and compact scalar scan on any physical
memory with the current frame and owner-column readback. -/
theorem hostFactor_rows_for (X : Cells.Inputs F) (pub : Arg → Word w) (after : Memory w)
    (frame : CellDispatch.Frame.ofMemory pub after=⟨X.layout.team,X.layout.calls,X.layout.cells⟩)
    (owners : ∀ c < X.layout.cells, (after (X.layout.call c)).val=X.layout.owner X.publicMem c) :
    X.hostFactor pub after = ∏ i : Fin X.count,
      ((X.cells (TypedTaskBuilder.globalCell X.layout X.publicMem i.val)).weight : F) *
        Merged.reportScalar (X.digits i.val) (X.claim i.val) := by
  let l := X.layout
  let raw := X.publicMem
  let f := (⟨l.team,l.calls,l.cells⟩ : CellDispatch.Frame)
  let val := fun j => (X.cells (TypedTaskBuilder.globalCell l raw j)).weight
  have owned : ((f.ownedRows after 0 f.count).map (fun c => (X.cells c).weight)).prod =
      ∏ i : Fin X.count, val i.val := by
    refine (congrArg List.prod (List.map_congr_left ?_)).trans (owned_product l raw after val owners)
    intro c hc
    obtain ⟨pos,test⟩ := List.mem_filter.mp hc
    obtain ⟨j,hj,eq⟩ := List.mem_range'.mp pos
    have cn : c < l.cells := by simpa [eq,f] using hj
    have addr : f.address c=l.call c := by simp [f,CellDispatch.Frame.address,TypedTaskBuilder.Layout.call,Nat.mul_comm,Nat.add_comm]
    have ownedHere := of_decide_eq_true test
    change (after (f.address c)).val=l.team at ownedHere
    rw [addr,owners c cn] at ownedHere
    simp only [val,TypedTaskBuilder.global_at l raw cn ownedHere]
  change X.hostFactor pub after=_
  rw [Cells.Inputs.hostFactor,frame,owned,Int.cast_prod]
  have rng : List.range X.count=List.ofFn (fun i : Fin X.count => i.val) := by
    apply List.ext_getElem <;> simp
  rw [Cells.Inputs.outputs,rng,List.map_ofFn,List.prod_ofFn,← Finset.prod_mul_distrib]
  rfl

/-- The native signed and scalar scans use the same globally numbered logical
cell for every compact owned task. This result applies to the actual sparse
decoder and to dense packets. -/
theorem hostFactor_after_splice_for (X : Cells.Inputs F) (codec : Cells.Codec) (pub : Arg → Word w) (m : Memory w)
    (owned : ℕ → Batch.Owned Orig) (published : readings m=X.layout.published X.publicMem)
    (apart : MetaOutside X.layout X.count owned) {n : ℕ}
    (ready : Cells.Prepared X pub (Batch.written m (fun j => (owned j).cell) X.count) n codec) :
    X.hostFactor pub (Batch.written m (fun j => (owned j).cell) X.count) =
      ∏ i : Fin X.count, ((X.cells (TypedTaskBuilder.globalCell X.layout X.publicMem i.val)).weight : F) *
        Merged.reportScalar (X.digits i.val) (X.claim i.val) := by
  let l := X.layout
  let raw := X.publicMem
  let after := Batch.written m (fun j => (owned j).cell) X.count
  let f := (⟨l.team,l.calls,l.cells⟩ : CellDispatch.Frame)
  have frame : CellDispatch.Frame.ofMemory pub after=f := by
    unfold CellDispatch.Frame.ofMemory
    rw [ready.pointer]
    congr 1
    · exact ready.fields.outer.1
    · exact ready.fields.outer.2.2.1
    · exact ready.fields.outer.2.2.2.1
  have owners (c : ℕ) (hc : c < l.cells) : (after (l.call c)).val=l.owner raw c := by
    have kept := Batch.preserve m (fun j => (owned j).cell) (i:=0) (Nat.zero_le X.count)
      (l.call c) (fun j _ hj => ((apart j hj).2.2 c hc).2)
    change readings after (l.call c)=_
    rw [show readings after (l.call c)=readings m (l.call c) from congrArg Fin.val kept,published]
    exact l.published_owner raw ready.room hc
  exact hostFactor_rows_for X pub after frame owners

end FiniteEvaluator.Reports

namespace FiniteEvaluator.Merged

open Crossing Packing Packing.Inherited FiniteDiagonal FiniteDiagonal.CellTrace BorderVNP.Cube Cube.Physical
open VPVNP.BurstRAM RoutingISA RoutingISA.CellPacket.Supplement TeamRAM
open scoped Classical BigOperators

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ) (bank : Ports bits) (z : V.Public R)
  (u : Fin (R+1)) (digits : ℕ) (rows : List Reports.Row)
  (order : Fin rows.length ≃ {c : L.Cell // V.cellOwner R z c = u})
  (X : Cells.Inputs F) (claim : ∀ _ : Fin rows.length, Fin (Fintype.card F) → Fin digits → Bool)
local notation "site₀" i => rowSite V R z u rows order i
local notation "input₀" i => rowInput V R bank z u rows order i
local notation "cell₀" i => X.cells (TypedTaskBuilder.globalCell X.layout X.publicMem (Fin.val i))

/-- Logical field inputs at their real compact task ordinals. Sparse packet bytes
are decoded before taking the logical supplied bank below. -/
structure RowInputs : Prop where
  /-- Number of true owned cells, published in frame word 90. -/
  count : X.count=rows.length
  /-- Genuine boxes, rebased bindings and field count addresses of each merged cell. -/
  directory : ∀ i : Fin rows.length, (cell₀ i).directory=Placement.packet N L.cell (order i).val
    V.siteID S.edgeID S.portID S.site (Reports.fields (site₀ i).size (Fintype.card F) digits)
  /-- Exact count of internal and staged private bits. -/
  wires : ∀ i : Fin rows.length, (cell₀ i).privateWires=(site₀ i).work
  /-- The physical endpoint values and true chronological report suffix after decoding. -/
  external : ∀ i : Fin rows.length, (cell₀ i).external=List.ofFn (input₀ i)++FiniteScalarRounds.stream F (claim i)
  /-- The scalar scanner uses the fixed number of binary places of these reports. -/
  digitsAt : ∀ i : Fin rows.length, X.digits i.val=digits
  /-- Every physical report digit is the corresponding bit of the indexed matrix. -/
  claimsAt : ∀ (i : Fin rows.length) v j, X.claim i.val v j=claim i v (Fin.cast (digitsAt i) j)

private theorem cast_scalar {a b : ℕ} (h : a=b) (p : Fin (Fintype.card F) → Fin a → Bool)
    (q : Fin (Fintype.card F) → Fin b → Bool) (same : ∀ v j, p v j=q v (Fin.cast h j)) :
    reportScalar a p=reportScalar b q := by
  subst b
  exact congrArg _ (funext fun v => funext fun j => same v j)

private theorem rowProduct (h : RowInputs V R bank z u digits rows order X claim) :
    (∏ i : Fin X.count, ((X.cells (TypedTaskBuilder.globalCell X.layout X.publicMem i.val)).weight : F) *
      reportScalar (X.digits i.val) (X.claim i.val)) =
    ∏ i : Fin rows.length, rowScore V R bank z u digits rows order i (claim i) := by
  let term := fun j => ((X.cells (TypedTaskBuilder.globalCell X.layout X.publicMem j)).weight : F) *
    reportScalar (X.digits j) (X.claim j)
  change (∏ i : Fin X.count, term i.val)=_
  refine ((finCongr h.count).prod_comp (fun i => term i.val)).trans (Finset.prod_congr rfl ?_)
  intro i _
  have dir := h.directory i
  rw [← report_directory N L.cell (order i).val V.siteID S.edgeID S.portID S.site] at dir
  have hv : (cell₀ i)=validator (site₀ i) digits (input₀ i) (claim i) := by
    cases eq : (cell₀ i) with
    | mk d k bs =>
      have work := h.wires i
      have ext := h.external i
      rw [eq] at dir work ext
      unfold validator
      change d=_ at dir
      change k=_ at work
      change bs=_ at ext
      rw [dir,work,ext]
      rfl
  change ((cell₀ i).weight : F)*reportScalar (X.digits i.val) (X.claim i.val)=_
  rw [hv,cast_scalar (h.digitsAt i) _ (claim i) (h.claimsAt i)]
  rfl

/-- Host field weight on an arbitrary genuine runtime memory, including
the rewritten external task pointers produced by the sparse prepass. -/
theorem hostFactor_rowScore_memory (h : RowInputs V R bank z u digits rows order X claim)
    {w : ℕ} (pub : Arg → Word w) (after : Memory w)
    (frame : CellDispatch.Frame.ofMemory pub after=⟨X.layout.team,X.layout.calls,X.layout.cells⟩)
    (owners : ∀ c < X.layout.cells, (after (X.layout.call c)).val=X.layout.owner X.publicMem c) :
    X.hostFactor pub after=∏ i : Fin rows.length, rowScore V R bank z u digits rows order i (claim i) := by
  rw [Reports.hostFactor_rows_for X pub after frame owners]
  exact rowProduct V R bank z u digits rows order X claim h

/-- Full owned host weight on the real post-splice memory for either decoder,
using decoded endpoint and field-matrix data at their true physical rows. -/
theorem hostFactor_rowScore_for (h : RowInputs V R bank z u digits rows order X claim) (codec : Cells.Codec)
    {w n : ℕ} {Orig : Type} (pub : Arg → Word w) (m : Memory w) (owned : ℕ → Batch.Owned Orig)
    (published : readings m=X.layout.published X.publicMem) (apart : Reports.MetaOutside X.layout X.count owned)
    (ready : Cells.Prepared X pub (Batch.written m (fun j => (owned j).cell) X.count) n codec) :
    X.hostFactor pub (Batch.written m (fun j => (owned j).cell) X.count) =
      ∏ i : Fin rows.length, rowScore V R bank z u digits rows order i (claim i) := by
  rw [Reports.hostFactor_after_splice_for X codec pub m owned published apart ready]
  exact rowProduct V R bank z u digits rows order X claim h

end FiniteEvaluator.Merged

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorOwnedSources
section
/-! # Source words for the returned owned-cell evaluator

The opening uses the actual task, report, and supplemental regions. The
native row sources below identify the cell packet, the supplied end bits,
and the scalar stream that is shared by the validator and scalar routines.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OwnedContinuation

open Crossing Packing Packing.Inherited FiniteDiagonal BorderVNP.Cube Cube.Physical
open VPVNP.BurstRAM RoutingISA CellPacket.Supplement
open scoped Classical BigOperators

variable {w n b h K s : ℕ} {F : Type*} [Field F] [Fintype F]

/-- The authenticated opening, report, and task tables of one physical team. -/
structure Opening (pub : Arg → Word w) (mem : Memory w) (Y : CubePacket.Inputs n b h K s F) where
  /-- The physical pin tests, cell copies and bundle-control writer. -/
  stage : OpenSuffix.Inputs
  /-- Addresses of the received packet, cell and selector banks. -/
  arena : CubeArena.Layout
  /-- The task allocation following the fragment and fixed-field storage. -/
  reserved : DiagonalTallyAllocation.BeforeTasks
  /-- Exclusive end of the constant field table. -/
  deckEnd : ℕ
  /-- Pointers to the report rows and subtotal counters. -/
  report : Reports.Layout
  /-- Owned report rows in native visit order. -/
  rows : List Reports.Row
  /-- Shared call table and local task source pointers. -/
  tasks : TypedTaskBuilder.Layout
  /-- The supplemental row metadata for each owned ordinal. -/
  supp : ℕ → Batch.Cell
  /-- Number of supplemental cells physically visited. -/
  count : ℕ
  /-- Base of the four-word supplemental controls. -/
  controls : ℕ
  ready : OpenSuffix.Ready stage (pub 0).val (readings mem) w
  openPlace : OpenSuffix.Placement stage arena reserved (pub 0).val (readings mem)
  writePlace : TaskReadback.Placement pub Y report rows tasks supp count arena.header.packetBase arena.cellBank arena.stop deckEnd
  gap : deckEnd ≤ reserved.start
  source : ∀ out : Memory w, readings out=stage.image (pub 0).val (readings mem) →
    TaskReadback.Setup pub out report rows tasks supp count controls
  scalarCount : report.scalars=Fintype.card F

private theorem written_congr (middle : Memory w) (a b : ℕ → Batch.Cell) {count : ℕ}
    (same : ∀ i < count, a i=b i) : Batch.written middle a count=Batch.written middle b count := by
  induction count with
  | zero => rfl
  | succ i ih => rw [Batch.written,Batch.written,same i i.lt_succ_self,ih (fun j hj => same j (hj.trans i.lt_succ_self))]

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ) (bank : Ports bits) (z : V.Public R) (u : Fin (R+1))
  {pub : Arg → Word w} {mem : Memory w} {Y : CubePacket.Inputs n b h K s F} (A : Opening pub mem Y)
  (order : Fin A.rows.length ≃ {c : L.Cell // V.cellOwner R z c=u})
  {Orig : Type} (codec : Cells.Codec) (raw : ℕ → ℕ) (c : TaskReadback.Matrices F A.report.digits A.rows)
  (X : Cells.Inputs F) (owned : ℕ → Batch.Owned Orig)

/-- The genuine geometry and delivered logical bits at the image before the
supplemental splice. The field scanner's physical reports are read from the
same real task bank. -/
structure PacketSources (out : Memory w) (length : ℕ) : Prop where
  prepared : Cells.Prepared X pub out length codec
  cube : CubePacket.Sources Y X.layout
  /-- Owned report rows in native visit order. -/
  rows : Merged.RowInputs V R bank z u A.report.digits A.rows order X c
  layout : X.layout=A.tasks
  publicMem : X.publicMem=raw
  /-- Number of supplemental cells physically visited. -/
  count : A.count=X.count
  same : ∀ i < A.count, A.supp i=(owned i).cell
  apart : Reports.MetaOutside X.layout X.count owned

/-- Numerical field weight of these physically delivered rows, from their
actual decoded directories, their endpoint bits, and their scalar stream. -/
theorem PacketSources.host_rows {out middle : Memory w} {length : ℕ}
    (H : PacketSources V R bank z u A order codec raw c X owned out length)
    (published : readings middle=A.tasks.published raw) (splice : out=Batch.written middle A.supp A.count) :
    X.hostFactor pub out=∏ i, Merged.rowScore V R bank z u A.report.digits A.rows order i (c i) := by
  have post := splice.trans (written_congr middle _ _ H.same)
  rw [H.count] at post
  refine (congrArg (X.hostFactor pub) post).trans ?_
  exact Merged.hostFactor_rowScore_for V R bank z u A.report.digits A.rows order X c H.rows codec pub middle owned
    (by rw [H.layout,H.publicMem]; exact published) H.apart (post ▸ H.prepared)

end FiniteEvaluator.OwnedContinuation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorOwnedPublic
section
/-! # The actual field value returned by one owned public assignment

On a passing endpoint pin check, each returned physical report history
recovers its preceding typed RAM. Its logical packet data determine the
corresponding field summand. Summing over all matrices gives the checked
public team value, including reports and cube entries with value zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OwnedContinuation

open Crossing Packing Packing.Inherited FiniteDiagonal BorderVNP.Cube Cube.Physical
open VPVNP.BurstRAM RoutingISA CellPacket.Supplement
open scoped BigOperators Classical

set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ) (routed : V.Raw R) (bank : Ports bits) (z : V.Public R) (u : Fin (R+1))
  (header profile cells cables maxRows stride : ℕ)
  (entry : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F) (params : SignedTaskArena.Parameters)
  (codec : Cells.Codec) (pub : Arg → Word w) (regs : Bank w) (mem : Memory w)
  (length ticks burst clock : ℕ)

local notation "Y" => V.signedInputs R routed u header profile cells cables maxRows stride entry params
local notation "lib" => Cells.library F codec
local notation "ret" => Cells.terminals F codec
local notation "fuel" => CompactMachine.nativeClock length
local notation "mac" => TeamSiteEvents.macros (w:=w) lib fuel

/-- Actual source rows, native readback and measured private and team clocks
at the returned signed allocator. The packet hypotheses are on the concrete
middle memory and the physical report tape consumed at this endpoint. -/
structure Physical where
  /-- The authenticated opening and task tables before the report choices. -/
  opening : Opening pub mem Y
  /-- Physical ordinal of each host cell assigned to this team. -/
  order : Fin opening.rows.length ≃ {c : L.Cell // V.cellOwner R z c=u}
  /-- Type of the source site identifiers in the placed packets. -/
  Orig : Type
  localSites : ∀ v, (S.site v).Local
  schemas : ∀ v, (S.site v).Schema
  relative : ∀ v, (S.site v).RelativeBoxes
  fieldCodes : S.values=FieldPowers.entry (Fintype.equivFin F).symm
  locality : ∀ i, (Merged.rowSite V R z u opening.rows order i).Local
  range : ∀ i, let site := Merged.rowSite V R z u opening.rows order i
    ∀ (g : Fin site.work → Bool) obs, site.observe (Inherited.bits g (Merged.rowInput V R bank z u opening.rows order i))=some obs →
      ∀ j ∈ obs.filterMap Prod.snd, j < Fintype.card F
  fit : ∀ i, let site := Merged.rowSite V R z u opening.rows order i
    ∀ (g : Fin site.work → Bool) obs, site.observe (Inherited.bits g (Merged.rowInput V R bank z u opening.rows order i))=some obs →
      (obs.filterMap Prod.snd).length < 2^opening.report.digits
  openingTime : opening.stage.cost (pub 0).val (readings mem) ≤ ticks
  wide : 2*Fintype.card F<w
  privateRoom : 2*Fintype.card F<fuel
  oneWord : 1 ≤ TeamScales.width length (1/2)
  wordCap : TeamScales.width length (1/2) ≤ burst
  choiceCap : length^25 ≤ clock
  sources : ∀ opened : Evaluator.Returns OpenSuffix.code pub mac regs mem,
    readings opened.val.2.2=opening.stage.image (pub 0).val (readings mem) →
    ∀ (c : TaskReadback.Matrices F opening.report.digits opening.rows)
      (out : Evaluator.Returns prepareTasks pub mac opened.val.2.1 opened.val.2.2),
    let observed := Reports.rebit opening.rows (out.val.1.flatMap TeamRAM.Event.choices)
    let raw := Reports.image opening.report observed (readings opened.val.2.2)
    (∀ i : Fin opening.rows.length, (observed[i.val]'(by simp [observed])).bits=FiniteScalarRounds.stream F (c i)) →
    ∀ middle : Memory w, readings middle=opening.tasks.published raw → out.val.2.2=Batch.written middle opening.supp opening.count →
    ∃ (X : Cells.Inputs F) (owned : ℕ → Batch.Owned Orig),
      PacketSources V R bank z u opening order codec raw c X owned out.val.2.2 length ∧
      traceCost opened.val.1+traceCost out.val.1+X.validatorCost pub out.val.2.2+X.scalarCost+(Y).cost ≤ ticks

variable {V R routed bank z u header profile cells cables maxRows stride entry params codec pub regs mem length ticks burst clock}

/-- Exact bounded field contribution of this passing team. The proof uses
only the native return history, the actual report sources and measured clocks. -/
theorem Physical.passing_public
    (H : Physical V R routed bank z u header profile cells cables maxRows stride entry params codec pub regs mem length ticks burst clock)
    (fixed : ∀ p, L.table p=entry) (decoded : V.readPublic R z=routed.1) (original : CubePacket.Prepared Y pub mem)
    (pad : (Padding.Layout.fromFrame (pub 0).val (readings mem)).Valid (readings mem)) :
    boundedWeight pub lib ret fuel code regs mem ticks burst clock=V.ownedPublicValue R entry bank z u := by
  let A := H.opening
  obtain ⟨opened,E,image,bits,calcValue⟩ := passing_factors_for pub length regs mem A.stage A.ready A.arena A.reserved A.deckEnd Y
    original A.report A.rows A.tasks A.supp A.count A.controls A.openPlace A.writePlace A.gap A.source A.scalarCount codec
    ticks burst clock pad H.openingTime H.wide H.privateRoom H.oneWord H.wordCap H.choiceCap
  have held := original.transfer Y (OpenSuffix.placed_words A.stage A.arena A.reserved A.deckEnd Y A.ready A.openPlace opened.property
    A.writePlace.ordered.1 A.writePlace.ordered.2.2.2 A.gap A.writePlace.operands)
  let raw (c) := Reports.image A.report (Reports.rebit A.rows ((E c).val.1.flatMap TeamRAM.Event.choices)) (readings opened.val.2.2)
  have middle (c) := TaskReadback.return_image pub mac Y A.report A.rows A.tasks A.supp A.count A.controls
    opened.val.2.1 opened.val.2.2 (A.source _ image) A.writePlace held (E c)
  choose mid published splice using middle
  have receipt (c) := H.sources opened image c (E c) (bits c) (mid c) (published c) (splice c)
  choose X owned hX time using receipt
  have native := calcValue X fun c => ⟨(hX c).prepared,(hX c).cube,time c⟩
  have scores (c) := (hX c).host_rows V R bank z u A H.order codec (raw c) c (X c) (owned c) (published c) (splice c)
  have host := Merged.owned_validators V R bank z u A.report.digits A.rows H.order H.localSites H.schemas H.relative H.fieldCodes
    H.locality H.range H.fit
  refine native.trans ?_
  rw [V.ownedPublicValue_signed R routed u header profile cells cables maxRows stride entry params fixed bank z decoded]
  apply congrArg (· * ∏ i,(Y).scalar i)
  exact (Finset.sum_congr rfl fun c _ => scores c).trans (by simpa only [← decoded] using host)

end FiniteEvaluator.OwnedContinuation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorPreparedTeam
section
/-! # Checked public values after an actual physical task preparation

The supplied preparation can include stable fragment bucketing and sparse
exterior emission. The numerical proof uses the frame, call owners, logical
cell inputs and field reports of the RAM actually returned by that program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OwnedContinuation

open Crossing Packing Packing.Inherited FiniteDiagonal BorderVNP.Cube Cube.Physical
open VPVNP.BurstRAM RoutingISA TeamContraction
open scoped BigOperators Classical

set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ) (routed : V.Raw R) (bank : Ports bits) (z : V.Public R) (u : Fin (R+1))
  (header profile cells cables maxRows stride : ℕ)
  (entry : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F) (params : SignedTaskArena.Parameters)
  (codec : Cells.Codec) (prep : Code) (pub : Arg → Word w) (regs : Bank w) (mem : Memory w)
  (length ticks burst clock : ℕ)

local notation "Y" => V.signedInputs R routed u header profile cells cables maxRows stride entry params
local notation "lib" => Cells.library F codec
local notation "ret" => Cells.terminals F codec
local notation "fuel" => CompactMachine.nativeClock length
local notation "mac" => TeamSiteEvents.macros (w:=w) lib fuel

/-- Physical report chronology and the decoded operands at a team's actual
returned preparation, including its separate private, burst and outer clocks. -/
structure PreparedTeam where
  /-- The physical pin tests, cell copies and bundle-control writer. -/
  stage : OpenSuffix.Inputs
  ready : OpenSuffix.Ready stage (pub 0).val (readings mem) w
  /-- Owned report rows in native visit order. -/
  rows : List Reports.Row
  /-- Number of binary digits in each reported field-element count. -/
  digits : ℕ
  /-- Physical ordinal of each host cell assigned to this team. -/
  order : Fin rows.length ≃ {c : L.Cell // V.cellOwner R z c=u}
  localSites : ∀ v, (S.site v).Local
  schemas : ∀ v, (S.site v).Schema
  relative : ∀ v, (S.site v).RelativeBoxes
  fieldCodes : S.values=FieldPowers.entry (Fintype.equivFin F).symm
  locality : ∀ i, (Merged.rowSite V R z u rows order i).Local
  range : ∀ i, let site := Merged.rowSite V R z u rows order i
    ∀ (g : Fin site.work → Bool) obs, site.observe (Inherited.bits g (Merged.rowInput V R bank z u rows order i))=some obs →
      ∀ j ∈ obs.filterMap Prod.snd, j < Fintype.card F
  fit : ∀ i, let site := Merged.rowSite V R z u rows order i
    ∀ (g : Fin site.work → Bool) obs, site.observe (Inherited.bits g (Merged.rowInput V R bank z u rows order i))=some obs →
      (obs.filterMap Prod.snd).length < 2^digits
  openingTime : stage.cost (pub 0).val (readings mem) ≤ ticks
  native : prep.nativeOnly=true
  wide : 2*Fintype.card F<w
  privateRoom : 2*Fintype.card F<fuel
  oneWord : 1 ≤ TeamScales.width length (1/2)
  wordCap : TeamScales.width length (1/2) ≤ burst
  choiceCap : length^25 ≤ clock
  reports : ∀ opened : Evaluator.Returns OpenSuffix.code pub mac regs mem,
    readings opened.val.2.2=stage.image (pub 0).val (readings mem) → CubePacket.Prepared Y pub mem →
    ∃ E : TaskReadback.Matrices F digits rows ≃ Evaluator.Returns prep pub mac opened.val.2.1 opened.val.2.2,
    ∀ c, let out := E c
      (∀ i : Fin rows.length, ((Reports.rebit rows (out.val.1.flatMap TeamRAM.Event.choices))[i.val]'(by simp)).bits =
        FiniteScalarRounds.stream F (c i)) ∧
      ∃ (X : Cells.Inputs F) (fields : ℕ → SparseExterior.Field), Cells.Prepared X pub out.val.2.2 length (codec.withFields fields) ∧ CubePacket.Prepared Y pub out.val.2.2 ∧
        CubePacket.Sources Y X.layout ∧ Merged.RowInputs V R bank z u digits rows order X c ∧
        CellDispatch.Frame.ofMemory pub out.val.2.2=⟨X.layout.team,X.layout.calls,X.layout.cells⟩ ∧
        (∀ i < X.layout.cells, (out.val.2.2 (X.layout.call i)).val=X.layout.owner X.publicMem i) ∧
        traceCost opened.val.1+traceCost out.val.1+X.validatorCost pub out.val.2.2+X.scalarCost+(Y).cost ≤ ticks

variable {V R routed bank z u header profile cells cables maxRows stride entry params codec prep pub regs mem length ticks burst clock}

/-- The field contribution of the actual preparation and both native private
routines at a passing routed team equals its checked public factor. -/
theorem PreparedTeam.passing_public
    (H : PreparedTeam V R routed bank z u header profile cells cables maxRows stride entry params codec prep pub regs mem length ticks burst clock)
    (fixed : ∀ p, L.table p=entry) (decoded : V.readPublic R z=routed.1) (original : CubePacket.Prepared Y pub mem)
    (pad : (Padding.Layout.fromFrame (pub 0).val (readings mem)).Valid (readings mem)) :
    boundedWeight pub lib ret fuel (codeFor prep) regs mem ticks burst clock=V.ownedPublicValue R entry bank z u := by
  obtain ⟨opened,image,_,after⟩ := passing_stage (F:=F) pub length regs mem codec prep H.stage H.ready ticks burst clock pad H.openingTime
  obtain ⟨E,receipt⟩ := H.reports opened image original
  choose X fields prepared held loc rowInputs frame owner costs using fun c => (receipt c).2
  let Bnd := Evaluator.BoundedReturns prep pub mac opened.val.2.1 opened.val.2.2 (ticks-traceCost opened.val.1) burst clock
  let := Fintype.ofFinite Bnd
  have clockOne : 1 ≤ clock := by
    have nonzero : length≠0 := by
      intro h
      have one := H.oneWord
      rw [h] at one
      norm_num [TeamScales.width,Real.zero_rpow] at one
    exact (Nat.one_le_pow _ _ (Nat.pos_of_ne_zero nonzero)).trans H.choiceCap
  have within c : Within (ticks-traceCost opened.val.1) burst clock (E c).val.1 :=
    ((E c).property.nativeOnly_limits H.native).mono (by have := costs c; omega) (Nat.zero_le _) clockOne
  let real : TaskReadback.Matrices F H.digits H.rows ≃ Bnd := E.trans
    ⟨fun out => ⟨out,by simpa only [Equiv.apply_symm_apply] using within (E.symm out)⟩,
      Subtype.val,fun _ => rfl,fun _ => rfl⟩
  have scored (c) := Merged.hostFactor_rowScore_memory V R bank z u H.digits H.rows H.order (X c) c (rowInputs c)
    pub (E c).val.2.2 (frame c) (owner c)
  have native c : weight pub lib ret fuel prep opened.val.2.1 (E c).val.1 *
      boundedWeight pub lib ret fuel privateReturns (E c).val.2.1 (E c).val.2.2
        (ticks-traceCost opened.val.1-traceCost (E c).val.1) burst clock =
        (∏ i, Merged.rowScore V R bank z u H.digits H.rows H.order i (c i)) * ∏ i,(Y).scalar i := by
    rw [weight_native pub lib ret fuel (E c).property H.native,one_mul,← scored c]
    refine (codec.bounded_withFields (F:=F) (fields c) pub fuel privateReturns (E c).val.2.1 (E c).val.2.2
      (ticks-traceCost opened.val.1-traceCost (E c).val.1) burst clock).symm.trans ?_
    exact CellsCube.bounded_prepared_for (X c) Y pub (codec.withFields (fields c)) (E c).val.2.1 (E c).val.2.2 length _ _ _ (prepared c)
      (CubePacket.Prepared.post (X c) (prepared c) Y (held c) (loc c)) H.wide H.privateRoom H.oneWord
      (by have := costs c; omega) H.wordCap H.choiceCap
  have host := Merged.owned_validators V R bank z u H.digits H.rows H.order H.localSites H.schemas H.relative H.fieldCodes
    H.locality H.range H.fit
  let hostValue (q : Cube.Physical.NativeAssignments.Routed (b:=L.bitWidth) (s:=L.supply) (V.owners R)) :=
    ∏ c : {c : L.Cell // V.cellOwner R z c=u}, ∑ g, S.rawCell L V.siteID (V.owners R) bank q c.val g
  have counted : (∑ c : TaskReadback.Matrices F H.digits H.rows,
    ∏ i, Merged.rowScore V R bank z u H.digits H.rows H.order i (c i))=hostValue routed.1 :=
    host.trans (congrArg hostValue decoded)
  refine Eq.trans ?_ (V.ownedPublicValue_signed R routed u header profile cells cables maxRows stride entry params fixed bank z decoded).symm
  refine Eq.trans ?_ (congrArg (· * ∏ i,(Y).scalar i) counted)
  rw [after,boundedWeight_seq,← real.sum_comp,Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => native c

end FiniteEvaluator.OwnedContinuation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorMergedSparseScore
section
/-! # Logical merged cell scores on the real compressed argument memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Merged

open Crossing Packing Packing.Inherited FiniteDiagonal FiniteDiagonal.CellTrace BorderVNP.Cube Cube.Physical
open VPVNP.BurstRAM RoutingISA RoutingISA.CellPacket.Supplement
open scoped Classical BigOperators

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ) (bank : Ports bits) (z : V.Public R)
  (u : Fin (R+1)) (digits : ℕ) (rows : List Reports.Row)
  (order : Fin rows.length ≃ {c : L.Cell // V.cellOwner R z c=u})
  {Orig : Type} (l : TypedTaskBuilder.Layout) (raw : ℕ → ℕ) (src : ℕ → Batch.Owned Orig)
  (sl : SparseExterior.Layout) (os : ℕ → SparseExterior.Owned) (fields : ℕ → SparseExterior.Field)
  (claim : ℕ → Fin (Fintype.card F) → Fin digits → Bool)
local notation "site₀" i => rowSite V R z u rows order i
local notation "input₀" i => rowInput V R bank z u rows order i
local notation3 "X₀" => Reports.sparseInputs l raw (fun i => (os i).supplemental sl (src i)) fields (fun _ => digits) claim
local notation "global" i => TypedTaskBuilder.globalCell l raw (Fin.val i)

/-- The sparse argument writer changes the two external operand fields only.
The original geometry and private extent remain the validator's, while the
new compressed field gives the logical delivered endpoints and raw suffix. -/
theorem sparse_rowInputs (count : l.before raw l.cells=rows.length)
    (geometry : ∀ i : Fin rows.length, (src i.val).placed.directory=Placement.packet N L.cell (order i).val
      V.siteID S.edgeID S.portID S.site (Reports.fields (site₀ i).size (Fintype.card F) digits))
    (work : ∀ i : Fin rows.length, (src i.val).placed.privateWires=(site₀ i).work)
    (delivered : ∀ i : Fin rows.length, let e := fields (global i)
      SparseExterior.expand e.width [] 0 e.spans=List.ofFn (input₀ i))
    (tail : ∀ i : Fin rows.length, (fields (global i)).tail=FiniteScalarRounds.stream F (claim i.val)) :
    RowInputs V R bank z u digits rows order X₀ (fun i => claim i.val) := by
  have rank (i : Fin rows.length) : l.before raw (global i)=i.val :=
    (TypedTaskBuilder.global_spec l raw (i.isLt.trans_eq count.symm)).2.2
  refine ⟨count,?_,?_,?_,fun _ => rfl,fun _ _ _ => rfl⟩
  · intro i
    change (src (l.before raw (global i))).placed.directory=_
    rw [rank]
    exact geometry i
  · intro i
    change (src (l.before raw (global i))).placed.privateWires=_
    rw [rank]
    exact work i
  · intro i
    let e := fields (global i)
    change SparseExterior.expand e.width e.tail 0 e.spans=_
    rw [SparseExterior.expand_append_tail,delivered i,tail i]

/-- The native signed and scalar host factors on the actual rewritten sparse
memory. The stored owner bytes survive both the descriptor splice and the
subsequent compression pass. -/
theorem sparse_hostFactor {w n : ℕ} (pub : Arg → Word w) (m mt : Memory w)
    (published : readings m=l.published raw) (splice : Reports.MetaOutside l (l.before raw l.cells) src)
    (post : readings mt=SparseExterior.written sl os
      (readings (Batch.written m (fun j => (src j).cell) (l.before raw l.cells))) sl.count)
    (safe : Reports.SparseMetaOutside l sl os)
    (ready : Cells.Prepared X₀ pub mt n (.sparse fields))
    (facts : RowInputs V R bank z u digits rows order X₀ (fun i => claim i.val)) :
    (X₀).hostFactor pub mt=∏ i : Fin rows.length, rowScore V R bank z u digits rows order i (claim i.val) := by
  apply hostFactor_rowScore_memory V R bank z u digits rows order X₀ (fun i => claim i.val) facts pub mt
  · unfold CellDispatch.Frame.ofMemory
    rw [ready.pointer]
    congr 1
    · exact ready.fields.outer.1
    · exact ready.fields.outer.2.2.1
    · exact ready.fields.outer.2.2.2.1
  · intro c hc
    let patched := Batch.written m (fun j => (src j).cell) (l.before raw l.cells)
    let a := l.call c
    have preserved := SparseExterior.written_preserve sl os (readings patched) (i:=0) (Nat.zero_le sl.count)
      a (fun j _ hj => ((safe j hj).2.2 c hc).2)
    have spliceKept := Batch.preserve m (fun j => (src j).cell) (i:=0) (Nat.zero_le (l.before raw l.cells))
      a (fun j _ hj => ((splice j hj).2.2 c hc).2)
    change readings mt a=l.owner raw c
    exact (congrFun post a).trans (preserved.trans ((congrArg Fin.val spliceKept).trans
      ((congrFun published a).trans (l.published_owner raw ready.room hc))))

end FiniteEvaluator.Merged

end BorderVNP
end Computability
end OAI
end
