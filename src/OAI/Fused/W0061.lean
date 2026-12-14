-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0031
import OAI.Fused.W0043
import OAI.Fused.B0357
import OAI.Fused.W0007
import OAI.Fused.B0358
import OAI.Fused.W0008
import OAI.Fused.W0044
import OAI.Fused.B0254
import OAI.Fused.B0339
import OAI.Fused.W0033
import OAI.Fused.W0018a
import OAI.Fused.B0338

-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedSlottedNetwork
section
/-! # The signed writer at a returned network geometry and private placement -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank
open scoped Classical BigOperators

private theorem placedSize {A : Type*} [Fintype A] {C E : ℕ}
    (sc : A → Fin C) (sw : A → ℕ) (old : Fin E → Fin C) (gap desc : ℕ) (c : Fin C) :
    DataSlabs.size (Sum.elim (Sum.elim sc id) old)
        (Sum.elim (Sum.elim sw (fun _ : Fin C => gap)) (fun _ : Fin E => desc)) c =
      DataSlabs.size sc sw c + gap + ∑ j, if old j=c then desc else 0 := by
  rw [← reservedSize sc sw gap c]
  change (∑ v : (A ⊕ Fin C) ⊕ Fin E, if Sum.elim (Sum.elim sc id) old v = c
    then Sum.elim (Sum.elim sw (fun _ => gap)) (fun _ => desc) v else 0) = _
  rw [Fintype.sum_sum_type]
  rfl

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1400000 in
/-- The reached physical scalar and packet frames plus the retained terminal
geometry determine the writer's real pointers and all receiving slots.
Its size counts the descriptions delivered to the specified cell. -/
noncomputable def signedSlottedWriter {D s p depth k b w d : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {σ : Type*} [Fintype σ] (task : SignedTaskArena.Layout) (dir : Directory.Layout)
    (N : Network D P bits) (cell : N.Site → Fin task.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (F : Fields s task.cube.cables p task.cube.cells depth k b σ) (x : σ → Bool)
    (net : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x) (ids : ∀ c, (F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ t, bits (live t)=dir.block) (arena : StartupArena) (u : Fin arena.teams)
    (slot : ℕ) (packet : ReferencePacket w d) (other : Arg → Word w) (origin gap : ℕ)
    {f : BroadcastFrame} {advice : AdviceLayout} {hdr : List Bool} {z : Bank w} {saved profile mid : Memory w}
    (guess : ℕ → Bool) :
    let B := arena.operands u slot packet
    let args := core (withDemandBase (task.routeBank arena.frame other) arena.next) origin task.cube.cables task.cube.cells
    let pub := B.bank args
    let pl := privateLayout arena.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
    let lo := (bases origin task.cube.cables task.cube.cells dir.entries).livePairs
    let sc := Sum.elim (fun v : SuppliedWord N cell => v.1) (id : Fin task.cube.cells → Fin task.cube.cells)
    let sw := Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)
    let si := reserveID (C := task.cube.cells) (suppliedID N cell edgeID portID)
    B.Fits w → arena.next ≤ origin → arena.next < 2^w → task.cube.records < 2^w →
    (packet.extension (41 : Fin 81)).val = task.cube.hostDirectory →
    arena.next+7*dir.candidates ≤ task.cube.header.header →
    dir.teams=arena.teams → dir.processors=arena.processors → dir.literal=arena.literal → 0<dir.fields →
    dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2) → dir.DestinationBounds →
    (∀ c, suppliedSize N cell c+gap+(∑ j, if cell (original j)=c then dir.description else 0) ≤ task.cube.cellStride) →
    ∀ {fields : Pins.ProcessorFields B.layout}, JointHeader.BootHeaderState fields f advice packet pub hdr z saved →
    (∀ j < arena.next, profile j=Pins.preparedMemory B.layout guess saved B.layout.count j) →
    Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings profile) →
    pl.Fits w (readings profile) → pl.Image (readings profile) dir.entries (readings mid) →
    SlottedWriter task.cube dir (Directory.ISA.placement (readings mid) pl.raw) (Directory.ISA.placement (readings mid) lo)
      B.layout pub mid arena.next (Sum.elim sc (cell ∘ original)) (numbered si)
      (Sum.elim sw (fun _ => dir.description)) := by
  intro B args pub pl lo sc sw si fits originLo nextFit recordsFit host rawRoom dt dp dl fieldsPos tail bound
    cap fields boot resident img fit place
  have base : (pub 0).val=arena.frame := B.frameBase_word args fits
  have pointers := slotted_dataFrame task arena u slot packet other origin task.cube.cables task.cube.cells dir.entries
    dir.description gap guess originLo nextFit recordsFit host fits boot resident place
  have placed := img.networkPlacement N cell aux siteID edgeID portID F net ids wireFit dir original live liveWidth
    arena.frame origin gap (readings profile) (readings mid) place fit
  have sep := task.cube.separated
  have headLow : task.cube.header.header ≤ task.cube.packetEnd := by
    unfold CubeArena.Layout.packetEnd CubeHeaderInstall.bankStop CubeHeaderInstall.Inputs.packetBase; omega
  have upto : arena.next ≤ task.cube.pairBase := by omega
  have lower : arena.frame+112 ≤ arena.next := by
    dsimp only [StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]; omega
  refine ⟨pointers.1,?_,?_,?_,dt,fieldsPos,tail,Nat.zero_lt_of_lt u.isLt,dp,dl,?_,?_,placed,bound,?_⟩
  · rw [base]
    exact pointers.2
  · rw [base]; exact lower
  · have len := dir.directory_length_le (Directory.ISA.placement (readings mid) pl.raw) (Directory.ISA.placement (readings mid) lo)
    omega
  · have layout : B.layout.stride = arena.stride := by
      dsimp only [B, StartupArena.operands, Pins.Layout.stride, Pins.Layout.offset, StartupArena.stride]; omega
    rw [layout]
    exact (show arena.frame ≤ arena.next by omega).trans upto
  · change arena.ibase+arena.count ≤ task.cube.pairBase
    exact (show arena.ibase+arena.count ≤ arena.next by unfold StartupArena.next StartupArena.hbase; omega).trans upto
  · intro c
    rw [placedSize, dataSlabs_size]
    exact cap c

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedDemandPublication
section
/-! # The actual signed demand publication and its slotted writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank
open scoped Classical BigOperators

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
/-- The same true terminal image produces the two native publication runs, their
time bound, their exact final RAM, and the bounded sparse writer for this team.
The global addressing extent and the local cell stride can be charged separately. -/
theorem signed_publication {D s p depth k b w d : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {σ : Type*} [Fintype σ] (task : SignedTaskArena.Layout) (dir : Directory.Layout)
    (N : Network D P bits) (cell : N.Site → Fin task.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (F : Fields s task.cube.cables p task.cube.cells depth k b σ) (x : σ → Bool)
    (net : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x) (ids : ∀ c, (F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ t, bits (live t)=dir.block) (arena : StartupArena) (u : Fin arena.teams)
    (slot : ℕ) (packet : ReferencePacket w d) (other : Arg → Word w) (origin gap : ℕ)
    {f : BroadcastFrame} {advice : AdviceLayout} {hdr : List Bool} {z : Bank w} {saved profile : Memory w}
    (guess : ℕ → Bool) (extent : ℕ) (mac : TeamOpcode.Macros w 8) (reg : Bank w) :
    let B := arena.operands u slot packet
    let args := core (withDemandBase (task.routeBank arena.frame other) arena.next) origin task.cube.cables task.cube.cells
    let pub := B.bank args
    let pl := privateLayout arena.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
    let lo := (bases origin task.cube.cables task.cube.cells dir.entries).livePairs
    let sc := Sum.elim (fun v : SuppliedWord N cell => v.1) (id : Fin task.cube.cells → Fin task.cube.cells)
    let sw := Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)
    let si := reserveID (C := task.cube.cells) (suppliedID N cell edgeID portID)
    B.Fits w → arena.next+7*dir.candidates ≤ origin → task.cube.records < 2^w →
    (packet.extension (41 : Fin 81)).val = task.cube.hostDirectory →
    arena.next+7*dir.candidates ≤ task.cube.header.header →
    dir.teams=arena.teams → dir.processors=arena.processors → dir.literal=arena.literal → dir.link=arena.link → 0<dir.fields →
    dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2) → dir.DestinationBounds →
    (∀ c, suppliedSize N cell c+gap+(∑ j, if cell (original j)=c then dir.description else 0) ≤ task.cube.cellStride) →
    ∀ {fields : Pins.ProcessorFields B.layout}, JointHeader.BootHeaderState fields f advice packet pub hdr z saved →
    (∀ j < arena.next, profile j=Pins.preparedMemory B.layout guess saved B.layout.count j) →
    Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings profile) →
    Header arena.frame origin task.cube.cables task.cube.cells dir.entries (readings profile) →
    DirectoryHeader dir arena.frame profile →
    let controls := controlsBase origin task.cube.cables task.cube.cells dir.entries (dir.teams*dir.sites)
    readings profile (arena.frame+92) = controls → readings profile (controls+8) = gap →
    controls+8 < 2^w → 0 < dir.teams → dir.processors ≤ dir.sites → dir.entries ≤ dir.teams*dir.sites →
    (∀ c, suppliedSize N cell c+gap+dir.entries*dir.description ≤ extent) →
    Directory.ISA.wordBound (Directory.ISA.placementBound dir pl.raw lo extent) < 2^w →
    ∃ (es fs : List (TeamRAM.Event w)) (r₁ r₂ : Bank w) (mid : Memory w),
      let pp := Directory.ISA.placement (readings mid) pl.raw
      let lp := Directory.ISA.placement (readings mid) lo
      let final := Directory.ISA.publish mid arena.frame arena.next (dir.directory pp lp)
      Runs pub mac PrivatePlacement.program reg profile es r₁ mid ∧
      pl.Fits w (readings profile) ∧ pl.Image (readings profile) dir.entries (readings mid) ∧
      Runs pub mac Directory.ISA.program r₁ mid fs r₂ final ∧
      Runs pub mac (.seq PrivatePlacement.program Directory.ISA.program) reg profile (es++fs) r₂ final ∧
      traceCost (es++fs) ≤ deliveryScanTicks dir.entries dir.teams dir.sites ∧
      (∀ e ∈ es++fs, e.choices = [] ∧ e.sign = .plus) ∧
      ∃ writer : SlottedWriter task.cube dir pp lp B.layout pub mid arena.next (Sum.elim sc (cell ∘ original))
        (numbered si) (Sum.elim sw (fun _ => dir.description)), ∀ key,
          writer.placement.key key = key.elim Sum.inr (fun j => Sum.inl (Sum.inl (suppliedPort N cell (live j)))) := by
  intro B args pub pl lo sc sw si fits reserve recordsFit host rawRoom dt dp dl link fieldsPos tail bound
    localCap fields boot resident img header directory controls ptr gapAt controlRoom teams sites originals globalCap enough
  have same : (pub 0).val = arena.frame := B.frameBase_word _ fits
  have start : arena.frame+112 ≤ arena.next := by
    dsimp [StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]
    omega
  have prior : arena.next ≤ origin := (Nat.le_add_right ..).trans reserve
  have low : lo ≤ controls := by dsimp only [lo,controls,controlsBase]; omega
  have o : origin ≤ lo := by dsimp only [lo,bases]; omega
  have nextFit : arena.next < 2^w := (prior.trans (o.trans low)).trans_lt (by omega)
  let live₀ := live ∘ finProdFinEquiv.symm
  let num := Directory.ISA.placementBound dir pl.raw lo extent
  have small : num < 2^w := by
    refine lt_of_le_of_lt ?_ enough
    change num ≤ Directory.ISA.wordBound num
    unfold Directory.ISA.wordBound
    nlinarith [Nat.zero_le (num^4),Nat.zero_le (num^3),Nat.zero_le (num^2)]
  have extentRoom : extent < 2^w := (show extent ≤ num by dsimp only [num,Directory.ISA.placementBound]; omega).trans_lt small
  have frameRoom : arena.frame+92 < 2^w := by omega
  have fr := (resident_frames arena u slot packet guess same boot resident).1
  have dims : dir.teams=B.layout.teams ∧ dir.processors=B.layout.processors ∧
      dir.literal=B.layout.literal ∧ dir.link=B.layout.link := ⟨dt,dp,dl,link⟩
  obtain ⟨shape,base⟩ := decoded_demand_header dir B (task.routeBank arena.frame other) arena.next origin
    task.cube.cables task.cube.cells profile dims fits nextFit fieldsPos fr (same ▸ directory)
  have ready := img.privateFit N cell aux siteID edgeID portID F net ids wireFit original live₀ arena.frame origin
    dir.description gap (readings profile) frameRoom (ptr ▸ controlRoom) (low.trans_lt (by omega))
    (fun c => (globalCap c).trans_lt extentRoom)
  have made := img.publish_directory dir N cell aux siteID edgeID portID F net ids wireFit original live₀ origin
    arena.next gap extent pub mac reg profile (same ▸ header) shape base (by rw [same,ptr]; exact gapAt)
    (by rw [same,ptr]; exact controlRoom) (by rw [same]; omega) reserve bound teams fieldsPos sites originals globalCap enough
  rw [same] at made
  obtain ⟨es,fs,r₁,r₂,mid,first,middle,second,both,cost,events⟩ := made
  refine ⟨es,fs,r₁,r₂,mid,first,ready,middle,second,both,cost,events,?_⟩
  refine ⟨signedSlottedWriter task dir N cell aux siteID edgeID portID F x net ids wireFit original live liveWidth
    arena u slot packet other origin gap guess fits prior nextFit recordsFit host rawRoom dt dp dl fieldsPos tail
    bound localCap boot resident img ready middle,?_⟩
  intro key
  cases key <;> rfl

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedPublicationFields
section
/-! # The true combined signed reference packet supplies the demand publisher's inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots
open Packing RoutingOutputs DiagonalResidueRAM GeometryAdvice
open scoped Classical

/-- The global demand-table address bound covers each scalar in the directory
frame, including the occupied extent and the supplied-bit block length. -/
theorem publication_dimensions {w : ℕ} (dir : Directory.Layout) (pb lb extent : ℕ)
    (fields : dir.fields≤2) (wordFit : 1<2^w)
    (room : Directory.ISA.wordBound (Directory.ISA.placementBound dir pb lb extent) < 2^w) :
    dir.entries < 2^w ∧ dir.sites < 2^w ∧ dir.block < 2^w ∧ dir.description < 2^w ∧ dir.fields-1 < 2^w := by
  let M := Directory.ISA.placementBound dir pb lb extent
  have small : M < 2^w := by
    apply lt_of_le_of_lt _ room
    change M ≤ Directory.ISA.wordBound M
    unfold Directory.ISA.wordBound
    nlinarith [Nat.zero_le (M^4),Nat.zero_le (M^3),Nat.zero_le (M^2)]
  dsimp only [M,Directory.ISA.placementBound,Directory.Layout.candidates] at small
  omega

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
/-- Read the actual host address, complete directory dimensions and geometry
control bank from the single combined signed extension on this returning pin.
All 31 ordinary operands and the booked pair/host intervals use the original
native bootstrap and the same live geometry directory. -/
theorem signed_publication_fields {w d : ℕ} (task : SignedTaskArena.Layout) (dir : Directory.Layout)
    (arena : StartupArena) (u : Fin arena.teams) (slot : ℕ) (packet : ReferencePacket w d)
    (other : Arg → Word w) (old : Fin 81 → Word w)
    (origin raw team subtotalWidth fresh reserve gates outputs width off ell extent : ℕ)
    (guess : ℕ → Bool) {f : BroadcastFrame} {advice : AdviceLayout} {hdr : List Bool}
    {z : Bank w} {saved after : Memory w} :
    let B := arena.operands u slot packet
    let args := withDemandBase (task.routeBank arena.frame other) arena.next
    let pub := B.bank (core args origin task.cube.cables task.cube.cells)
    let live := dir.teams*dir.sites
    let controls := controlsBase origin task.cube.cables task.cube.cells dir.entries live
    let addr := bases origin task.cube.cables task.cube.cells dir.entries
    packet.extension = signedProfileExtension task old dir origin task.cube.cables task.cube.cells raw team
      subtotalWidth fresh reserve gates outputs width off ell →
    controls+8 < 2^w → 1<2^w → dir.fields≤2 → task.cube.stop < 2^w →
    Directory.ISA.wordBound (Directory.ISA.placementBound dir addr.privatePairs addr.livePairs extent) < 2^w →
    B.Fits w → ∀ {F : Pins.ProcessorFields B.layout}, JointHeader.BootHeaderState F f advice packet pub hdr z saved →
    (∀ i < arena.next, after i=Pins.preparedMemory B.layout guess saved B.layout.count i) →
    Header arena.frame origin task.cube.cables task.cube.cells dir.entries (readings after) ∧
      readings after (arena.frame+92)=controls ∧ DirectoryHeader dir arena.frame after ∧
      (packet.extension (41 : Fin 81)).val=task.cube.hostDirectory := by
  intro B args pub live controls addr installed ctrl word fields cubeFit room fits F boot resident
  have packed := installed.trans (signedProfileExtension_geometry task old dir origin task.cube.cables
    task.cube.cells raw team subtotalWidth fresh reserve gates outputs width off ell)
  have frame := routing_header arena u slot packet args _ origin task.cube.cables task.cube.cells dir.entries live
    reserve gates outputs width off ell guess fits (by change controls < 2^w; omega) packed boot resident
  obtain ⟨header,ptr,dimensions⟩ := routing_directory _ dir frame
    (publication_dimensions dir addr.privatePairs addr.livePairs extent fields word room)
  refine ⟨header,ptr,dimensions,?_⟩
  rw [installed]
  change task.cube.hostDirectory % 2^w = task.cube.hostDirectory
  apply Nat.mod_eq_of_lt
  have start : task.cube.hostDirectory ≤ task.cube.records := by unfold CubeArena.Layout.records; omega
  have pair : task.cube.records ≤ task.cube.pairBase := by unfold CubeArena.Layout.pairBase TableLayout.reserveEnd; omega
  exact (start.trans (pair.trans (show task.cube.pairBase ≤ task.cube.stop by
    unfold CubeArena.Layout.stop CubeArena.Layout.cellBank; omega))).trans_lt cubeFit

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedScheduleWords
section
/-! # Schedule parameters read from the real published signed directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots RoutingISA.LocalRow
open Packing RoutingOutputs DiagonalResidueRAM GeometryAdvice BorderVNP.Cube

set_option maxRecDepth 6000 in
/-- The placement and directory opcodes preserve the original geometry frame;
the count consumed by the chooser is exactly the length of the array they wrote.
The original signed bootstrap supplies its product-label alphabet at frame 56. -/
theorem signed_published_label_layout {w : ℕ} (task : SignedTaskArena.Layout) (dir : Directory.Layout)
    (frame origin next gap : ℕ) (profile placed : Memory w) (pp lp : ℕ → ℕ × ℕ)
    (old : Fin 81 → Word w) (raw team subtotal fresh reserve gates outputs width off ell : ℕ)
    (pub : Arg → Word w) (f : BroadcastFrame) (hdr : List Bool) :
    let ar := task.cube
    let pl := privateLayout frame origin ar.cables ar.cells dir.entries dir.description gap
    let rows := dir.directory pp lp
    let out := Directory.ISA.publish placed frame next rows
    let l := LabelIndex.layout frame (readings out)
    (pub 0).val=frame → frame+112 ≤ next → next+7*dir.candidates ≤ origin → origin < 2^w →
    0 < ar.header.d → 0 < ar.header.blocks → ar.stop < 2^w →
    Header frame origin ar.cables ar.cells dir.entries (readings profile) →
    pl.Image (readings profile) dir.entries (readings placed) →
    BootPins pub f (signedProfileExtension task old dir origin ar.cables ar.cells raw team subtotal fresh reserve
      gates outputs width off ell) hdr out →
    l.cells=ar.cells ∧ l.cableCount=ar.cables ∧ l.deliveryCount=rows.length ∧ l.labels=ar.alphabet := by
  intro ar pl rows out l same low span endFit symbols blocks fit header slots boot
  have keep {j : ℕ} (hj : j<112) (skip : j≠9) : readings out (frame+j)=readings profile (frame+j) := by
    have first := CableTriples.published_outside placed frame next rows (frame+j) (by omega) (Or.inl (by omega))
    have before := slots.outside (frame+j) (fun i _ => by dsimp only [pl,privateLayout,bases]; omega)
      (by dsimp only [pl,privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied]; left; omega)
    exact (congrArg Fin.val first).trans before
  have count : rows.length < 2^w := by
    have := dir.directory_length_le pp lp
    dsimp only [rows]
    omega
  have product := (bootScalars_of_arena ar w symbols blocks fit).2
  have lab := congrArg Fin.val (boot.extension (25 : Fin 81))
  rw [same] at lab
  change readings out (frame+31+25)=ar.alphabet % 2^w at lab
  refine ⟨(keep (by decide : 11<112) (by decide)).trans header.cells,
    (keep (by decide : 7<112) (by decide)).trans header.edges,?_,?_⟩
  · change (Directory.ISA.publish placed frame next rows (frame+9)).val=_
    rw [Directory.ISA.publish,Function.update_self]
    exact Nat.mod_eq_of_lt count
  · change readings out (frame+56)=ar.alphabet
    simpa only [Nat.add_assoc] using lab.trans (Nat.mod_eq_of_lt product)

/-- Even the largest raw declaration fits the decoder's two logarithmic width
fields. Both widths are paid by the same cube arena used by the signed route. -/
theorem signed_decoder_widths {w : ℕ} (ar : CubeArena.Layout) (saved : ℕ) (symbols : 2 ≤ ar.header.d)
    (blocks : 0 < ar.header.blocks) (axes : ar.header.a=ar.n+1) (fit : ar.stop < 2^w) :
    (ar.header.decoder saved).cw ≤ w ∧ (ar.header.decoder saved).rw ≤ w := by
  have sym : 0<ar.header.d := by omega
  have product := (bootScalars_of_arena ar w sym blocks fit).2
  have a : ar.header.a ≤ 2^w := by
    rw [axes]
    have pow := Nat.pow_le_pow_left symbols (ar.n+1)
    have base : ar.n+1 < 2^(ar.n+1) := Nat.lt_two_pow_self
    omega
  have c : ar.header.cap+1 ≤ ar.pairStride := by unfold CubeArena.Layout.pairStride; omega
  have positive : 0 < ar.header.d^2 := Nat.pow_pos sym
  have stride : ar.pairStride ≤ ar.header.d^2*ar.pairStride := Nat.le_mul_of_pos_left _ positive
  have room : ar.header.d^2*ar.pairStride ≤ ar.stop := by unfold CubeArena.Layout.stop CubeArena.Layout.cellBank; omega
  exact ⟨Nat.clog_le_of_le_pow a,Nat.clog_le_of_le_pow (c.trans (stride.trans (room.trans fit.le)))⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativePositivePacket
section
/-! # Positive teams at the actual post-broadcast signed packet state -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator RoutingISA.CompactMachine
open BorderVNP.Cube CellMacro.Generator

variable {dim box lanes selectors symbols w d : ℕ}

/-- Boot information carried into the positive program. The 31 scalar words,
81 extension words, packed entry circuit, reference index and copied common header
all come from the executed startup on the original processor fields. -/
structure PositivePacketBoot (L : Layout) (F : ProcessorFields L) (f : BroadcastFrame)
    (p : ReferencePacket w d) (pub : Arg → Word w) (a : UnitAddresses)
    (initial : Memory w) (used : ℕ) (saved : Memory w) : Prop where
  spent : used ≤ jointBudget a.advice.count w+f.readTicks+2
  input : F.ContainsInput saved
  frame : Frame L (readings pub) (readings saved)
  copied : ∀ j < a.header, readings saved (a.dst+j) = readings initial (f.addr f.partner j)
  packet : ∃ m, PacketFrame L f a.advice p.entry.length w (readings pub) (readings m) ∧
    (∀ i : Fin 81, m ((pub 0).val+31+i.val) = p.extension i) ∧
    DiagonalTallyBits.WordsAt m a.advice.dst (p.entry.map wordBits) ∧
    (∀ i : Fin d, m (a.starbase+i.val) = TeamTapeInputEmit.word w (p.reference i).toNat) ∧
    (∀ i : Fin 31, m ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) ∧
    readings saved = f.copied (readings m) f.header

/-- Exact cost, choice spelling and scratch memory of every true substituted pin
return used for the positive team's prefix dictionary. -/
def PositivePinOutputs {k : ℕ} (L : Layout) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s : Bank w} {m : Memory w} (E : (Fin k → Bool) ≃ Pins.Return pub mac s m) : Prop :=
  ∀ b, (E b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b ∧
    traceCost (E b).val.1 ≤ pinSetup.slots+17*L.count+1 ∧
    (∀ e ∈ (E b).val.1, e.sign = .plus) ∧ Ready L L.count (E b).val.2.1 ∧
    (E b).val.2.2 = preparedMemory L (extendGuess b) m L.count

/-- Measured continuation evidence on the actual startup and pin state. -/
structure PositiveContinuation (id : TableEntry dim box lanes selectors symbols → ℕ) (gen : Fragment IO)
    (n : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    {k : ℕ} (E : (Fin k → Bool) ≃ Pins.Return pub (install gen n mac) s m) (used limit : ℕ) where
  /-- Packed private inputs on the true native directory. -/
  cells : ∀ b (p : SignedPreps id pub mac gen n s m E b), GeneratedCells gen n pub p.val.2.2
  /-- Actual allocation of all rows read by private cell calls. -/
  room : ∀ b (p : SignedPreps id pub mac gen n s m E b), let f := CellDispatch.Frame.ofMemory pub p.val.2.2
    f.base+3*f.count ≤ 2^w
  /-- The real phase costs fit the original cutoff with the startup already charged. -/
  window : SignedStageWindow id pub mac gen n s m E used limit

/-- Every agreeing positive tag selects a real positive team, including when its
bounded body has signed value zero. The pin bijection is constructed by executing the
native pin code; the continuation evidence is evaluated in precisely this saved state. -/
theorem positiveMasked_team (physical : UniversalMachine.Program) {R r a link n e : ℕ}
    (id : TableEntry dim box lanes selectors symbols → ℕ) (gen : Fragment IO)
    (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
    (fit : fitsWith physical 64 32 r w a R link n e) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (u : Fin (R+1))
    (cap : TeamScales.width n (1/2) ≤ S.burst.val) :
    let P := (withStartup (signedBody id)).program
    let G := wiringWith physical P (S.withPacket pack) d link n e fit
    let ad := args u
    let f := G.transferFrame u ad.header ad.dst
    let L := G.pinLayout u ad.ibase ad.hbase ad.starbase
    let F := G.processorFields u pin ext ad.ibase ad.hbase ad.starbase
    let pub := S.publicWords u
    let initial := processorMemory F w
    let mac := TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
    ad.Fitted G u (pack u) pub (adviceOffsetWith physical r 32 64 w n) →
    jointBudget ad.advice.count w+f.readTicks+2 ≤ S.limit.val →
    LoopFits w L → modeTag (w := w) G args pin ext u ≠ 0 → f.Agrees (readings initial) →
    (∀ used b mb, PositivePacketBoot L F f (pack u) pub ad initial used mb →
      ∀ pins : (Fin L.guessWidth → Bool) ≃ Pins.Return pub (install gen n mac) b mb,
      PositivePinOutputs L pins → Nonempty (PositiveContinuation id gen n pub mac b mb pins used S.limit.val)) →
    ∃ T : PositiveTeam id gen n w,
      T.pub = pub ∧ T.routines = mac ∧ T.limit = S.limit.val ∧ T.burst = S.burst.val ∧
      T.guessWidth = L.guessWidth ∧ PositivePinOutputs L T.pins ∧
      PositivePacketBoot L F f (pack u) pub ad initial T.used T.memory ∧
      positiveMaskedNativeValue G (signedBody id) mac S.publicWords S.registers args pin S.limit.val
        S.burst.val (n^25) ext u =
        boundedValue (signedBody id) T.pub (install gen n T.routines) T.bank T.memory (T.limit-T.used) T.burst (n^25) := by
  intro P G ad f L F pub initial mac ready time fits tag good stages
  have replay := jointPacket_eval_valueCoreWith physical P S pack link n e fit u pin ext ad.header ad.dst
    ad.ibase ad.hbase ad.starbase pub mac (S.registers u) ad.advice (signedBody id) (signedBody_withoutAccept id)
    S.limit.val S.burst.val (n^25) ready.operands ready.physical ready.gather ready.extended
    ready.literalOffset ready.packet ready.reference tag time
  obtain ⟨used,b,mb,cost,input,frame,copy,packet,eq⟩ := replay.2 good
  have boot : PositivePacketBoot L F f (pack u) pub ad initial used mb := ⟨cost,input,frame,copy,packet⟩
  obtain ⟨stride,count,width,_⟩ := ready.pinRoom
  have regRoom : readings pub 0+24 < 2^w := by
    have before := ready.physical.frame
    have after := ready.physical.out
    change (pub 0).val+31 ≤ f.dst at before
    change f.dst+f.header < 2^w at after
    change (pub 0).val+24 < 2^w
    omega
  obtain ⟨pins,outputs⟩ := preparePins_exact L pub (install gen n mac) mb b frame regRoom
    (show 0<L.teams by change 0<R+1; omega) stride count width fits
  obtain ⟨c⟩ := stages used b mb boot pins outputs
  let T : PositiveTeam id gen n w :=
    ⟨pub,mac,b,mb,L.guessWidth,pins,used,S.limit.val,S.burst.val,cap,by change (pub 0).val+24 < 2^w at regRoom; omega,
      c.room,c.cells,c.window⟩
  refine ⟨T,rfl,rfl,rfl,rfl,rfl,outputs,boot,?_⟩
  rw [positiveMaskedNativeValue,ite_eq_right tag]
  change packetNative G (signedBody id) mac S.publicWords S.registers args pin S.limit.val S.burst.val (n^25) ext u =
    boundedValue (signedBody id) pub (install gen n mac) b mb (S.limit.val-used) S.burst.val (n^25)
  have installed : mac = install gen n mac := siteLibrary_installed gen n
  rw [← installed]
  exact eq

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeCanonicalBoot
section
/-! # The positive team on the boot trace used by the checked adaptive profile -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator RoutingISA.CompactMachine
open PackedHistoryCircuit BorderVNP.Cube CellMacro.Generator

variable {w d k : ℕ}

/-- Compare the genuine geometric result after a prescribed local pin with the result
of the complete profiled startup on those very bits. The signed processor, boot trace,
initial memory and pin indices agree at the machine instruction level. -/
theorem profile_at_pin_return (f : BroadcastFrame) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s : Bank w} {initial : Memory w} {es z saved} (boot : Runs pub mac JointHeader.bootHeader s initial es z saved)
    (stable : f.Stable (readings z)) (positive : (saved f.dst).val ≠ 0)
    (pins : (Fin k → Bool) ≃ Pins.Return pub mac (Function.update z 10 (saved f.dst)) saved)
    (streams : ∀ b, (pins b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b)
    (profile : (Fin k → Bool) ≃ Returns (withStartup pinGeometry) pub mac s initial)
    (guesses : ∀ b, (profile b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b)
    (b : Fin k → Bool) (geo : Returns GeometryAdvice.reconstruct pub mac (pins b).val.2.1 (pins b).val.2.2) :
    (profile b).val.2 = geo.val.2 ∧ geo.val.1.flatMap TeamRAM.Event.choices = [] ∧
      traceCost (profile b).val.1 = traceCost es + 2 + traceCost (pins b).val.1 + traceCost geo.val.1 := by
  obtain ⟨u,mu,pre,head,rfl,start,copy⟩ := Runs.seq_iff.mp boot
  let front := dispatchPrefix f saved pre head
  let all : Returns (withStartup pinGeometry) pub mac s initial :=
    ⟨(front++((pins b).val.1++geo.val.1),geo.val.2),
      (evaluation_startup_iff f pinGeometry start copy stable positive).mpr
        ⟨_,rfl,(pins b).property.seq geo.property⟩⟩
  have noFront : front.flatMap TeamRAM.Event.choices = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro e he
    have small := (dispatchPrefix_effects f start copy).1.choices e he
    exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero small)
  obtain ⟨a,eq⟩ := profile.surjective all
  have stream := guesses a
  rw [eq] at stream
  change (front++((pins b).val.1++geo.val.1)).flatMap TeamRAM.Event.choices = List.ofFn a at stream
  simp only [List.flatMap_append,noFront,streams,List.nil_append] at stream
  have lengths := congrArg List.length stream
  simp only [List.length_append,List.length_ofFn] at lengths
  have rest : geo.val.1.flatMap TeamRAM.Event.choices = [] := List.length_eq_zero_iff.mp (by omega)
  rw [rest,List.append_nil] at stream
  have same := List.ofFn_injective stream
  subst a
  refine ⟨congrArg (fun p => p.val.2) eq,rest,?_⟩
  rw [eq]
  change traceCost (front++((pins b).val.1++geo.val.1)) = _
  simp only [front,dispatchPrefix,traceCost,RAMBuckets.cost_append]
  change (traceCost pre+(traceCost head+2))+(traceCost (pins b).val.1+traceCost geo.val.1) =
    (traceCost pre+traceCost head)+2+traceCost (pins b).val.1+traceCost geo.val.1
  omega

variable {dim box lanes selectors symbols R r t link inner n : ℕ} {Edge : Type}

/-- The positive team at the specified measured continuation, retaining its exact
pin equivalence, packed row functions and clock. -/
def PositiveContinuation.team {id : TableEntry dim box lanes selectors symbols → ℕ} {gen : Fragment IO}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bank : Bank w} {saved : Memory w}
    {pins : (Fin k → Bool) ≃ Pins.Return pub (install gen n mac) bank saved} {used limit : ℕ}
    (C : PositiveContinuation id gen n pub mac bank saved pins used limit) (burst : ℕ)
    (cap : TeamScales.width n (1/2) ≤ burst) (frame : (pub 0).val+15 < 2^w) : PositiveTeam id gen n w :=
  ⟨pub,mac,bank,saved,k,pins,used,limit,burst,cap,frame,C.room,C.cells,C.window⟩

/-- Construct the physical positive team at a specified boot execution. This version
uses the exact saved state of the adaptive history interpreter and the measured startup
cost, so all local history and cell arguments refer to that same state. -/
theorem positiveMasked_at_boot (id : TableEntry dim box lanes selectors symbols → ℕ) (gen : Fragment IO)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (u : Fin (R+1)) (limit burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst)
    (trace : List (TeamRAM.Event w)) (z : Bank w) (saved : Memory w) :
    let ad := args u
    let F := G.processorFields u pin ext ad.ibase ad.hbase ad.starbase
    let f := G.transferFrame u ad.header ad.dst
    let L := G.pinLayout u ad.ibase ad.hbase ad.starbase
    let mac := TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
    let bank := Function.update z 10 (saved f.dst)
    Runs (pub u) mac JointHeader.bootHeader (reg u) (processorMemory F w) trace z saved →
    f.Stable (readings z) → (saved f.dst).val ≠ 0 → modeTag (w := w) G args pin ext u ≠ 0 →
    traceCost trace + 2 ≤ limit → ∀ (frame : (pub u 0).val+15 < 2^w)
      (pins : (Fin L.guessWidth → Bool) ≃ Pins.Return (pub u) (install gen n mac) bank saved)
      (C : PositiveContinuation id gen n (pub u) mac bank saved pins (traceCost trace+2) limit),
      let T := C.team burst cap frame
      positiveMaskedNativeValue G (signedBody id) mac pub reg args pin limit burst (n^25) ext u =
          boundedValue (signedBody id) T.pub (install gen n T.routines) T.bank T.memory (T.limit-T.used) T.burst (n^25) := by
  intro ad F f L mac bank boot stable savedPositive tagged room frame pins C T
  obtain ⟨v,mv,first,head,spelling,start,copy⟩ := Runs.seq_iff.mp boot
  have use : traceCost trace=first.length+head.length := by
    rw [spelling,show traceCost (first++head)=traceCost first+traceCost head from RAMBuckets.cost_append ..,
      start.deterministic_cost (by decide),copy.deterministic_cost (by decide)]
  have val := startup_selected_value f (signedBody id) F (reg u) start copy stable (signedBody_withoutAccept id)
    limit burst (n^25) (by rw [use] at room; omega)
  rw [selected,ite_eq_right savedPositive] at val
  rw [positiveMaskedNativeValue,ite_eq_right tagged]
  change packetNative G (signedBody id) mac pub reg args pin limit burst (n^25) ext u =
    boundedValue (signedBody id) (pub u) (install gen n mac) bank saved (limit-(traceCost trace+2)) burst (n^25)
  rw [←siteLibrary_installed gen n,use]
  exact val

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeProfileReject
section
/-! # Rejection of every positive signed path on an invalid encoded profile -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator PackedHistoryCircuit BorderVNP.Cube BorderVNP.Cube.Tally

/-- On a completed positive header, failure of the actual geometry profile forces the
positive native value to vanish for every time and burst cutoff. This covers exterior
assignments for which there is no authenticated source layout to charge. -/
theorem positiveMasked_zero_of_profile_empty {dim box lanes selectors symbols R r t d link inner n w : ℕ} {Edge : Type}
    (id : TableEntry dim box lanes selectors symbols → ℕ) (G : Wiring R r t d link inner n Edge)
    (mac : TeamOpcode.Macros w 8) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (u : Fin (R+1)) (ticks burst clock : ℕ) (trace : List (TeamRAM.Event w)) (z : Bank w) (saved : Memory w) :
    let ad := args u
    let F := G.processorFields u pin ext ad.ibase ad.hbase ad.starbase
    let f := G.transferFrame u ad.header ad.dst
    let initial := processorMemory F w
    Runs (pub u) mac JointHeader.bootHeader (reg u) initial trace z saved →
    f.Stable (readings z) → (saved f.dst).val ≠ 0 →
    ¬ Nonempty (Returns (withStartup pinGeometry) (pub u) mac (reg u) initial) →
    positiveMaskedNativeValue G (signedBody id) mac pub reg args pin ticks burst clock ext u = 0 := by
  intro ad F f initial boot stable positive empty
  by_cases zero : modeTag (w := w) G args pin ext u = 0
  · exact ite_eq_left zero
  rw [positiveMaskedNativeValue,ite_eq_right zero]
  let machine := processorMachine (signedProgram id) (pub u) mac (reg u) F
  have impossible : IsEmpty (NativePath machine ticks burst clock) := by
    constructor
    intro p
    obtain ⟨⟨v,mv,run⟩,_⟩ := (signedProgram_execute_iff id).mp p.property.1
    obtain ⟨history,_,_,_⟩ := (evaluation_geometry_iff f PrivatePlacement.program
      (scheduleGroups dim (selectorWidth dim selectors lanes))
      (signedInputs id (TeamRows.ownedGroups dim box lanes selectors symbols)) signedOccurrences boot stable positive).mp run
    exact empty ⟨history⟩
  change nativeValue machine ticks burst clock = 0
  simp [nativeValue]

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeProfileDirectory
section
/-! # The true demand directory starts on the decoded enriched profile's output -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open PackedHistoryCircuit Packing
open private before_iff from OAI.Fused.W0033

/-- The physical original-site and demand-directory passes in a complete native
preparation begin in the exact state of the chosen adaptive history. This identifies
the live profile words and charges the original startup, pins and geometry once. -/
theorem beforeRoute_after_profile {w k : ℕ} (f : BroadcastFrame) {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {s : Bank w} {initial : Memory w} {es z saved}
    (boot : Runs pub mac JointHeader.bootHeader s initial es z saved) (stable : f.Stable (readings z))
    (positive : (saved f.dst).val ≠ 0)
    (pins : (Fin k → Bool) ≃ Pins.Return pub mac (Function.update z 10 (saved f.dst)) saved)
    (streams : ∀ b, (pins b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b)
    (profile : (Fin k → Bool) ≃ Returns (withStartup pinGeometry) pub mac s initial)
    (guesses : ∀ b, (profile b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b)
    (b : Fin k → Bool) (dim bits : ℕ) (p : Returns (beforeRoute epochPlacement (scheduleGroups dim bits))
      pub mac (pins b).val.2.1 (pins b).val.2.2) :
    ∃ directory : Returns (.seq PrivatePlacement.program Directory.ISA.program) pub mac
        (profile b).val.2.1 (profile b).val.2.2,
      ∃ groups : Returns (scheduleGroups dim bits) pub mac directory.val.2.1 directory.val.2.2,
        p.val.2=groups.val.2 ∧ traceCost es+2+traceCost (pins b).val.1+traceCost p.val.1 =
          traceCost (profile b).val.1+traceCost directory.val.1+traceCost groups.val.1 := by
  obtain ⟨v,mv,gs,tail,events,g,after⟩ := Runs.seq_iff.mp ((before_iff dim bits).mp p.property)
  obtain ⟨u,mu,ds,ss,rfl,place,schedule⟩ := Runs.seq_iff.mp after
  have same := profile_at_pin_return f boot stable positive pins streams profile guesses b ⟨(gs,v,mv),g⟩
  obtain ⟨state,_,ticks⟩ := same
  rw [state]
  refine ⟨⟨(ds,u,mu),place⟩,⟨(ss,p.val.2),schedule⟩,rfl,?_⟩
  rw [events,ticks]
  simp only [traceCost,RAMBuckets.cost_append]
  change _ + (traceCost gs + (traceCost ds + traceCost ss)) = _ + traceCost gs + traceCost ds + traceCost ss
  omega

/-- Use the directory actually published on an authenticated profile return to charge
all preceding instructions and the true eleven-pass group scheduler. The descriptor and
declaration clocks refer to that publication's memory. -/
theorem profile_schedule_charge {w k : ℕ} (f : BroadcastFrame) {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {s : Bank w} {initial : Memory w} {es z saved}
    (boot : Runs pub mac JointHeader.bootHeader s initial es z saved) (stable : f.Stable (readings z))
    (positive : (saved f.dst).val ≠ 0)
    (pins : (Fin k → Bool) ≃ Pins.Return pub mac (Function.update z 10 (saved f.dst)) saved)
    (streams : ∀ b, (pins b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b)
    (profile : (Fin k → Bool) ≃ Returns (withStartup pinGeometry) pub mac s initial)
    (guesses : ∀ b, (profile b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b)
    (b : Fin k → Bool) (dim bits zLabels time entries teams sites : ℕ) (p : ScheduleClock.Placements)
    (paid : traceCost (profile b).val.1 ≤ time)
    (directory : Returns (.seq PrivatePlacement.program Directory.ISA.program) pub mac (profile b).val.2.1 (profile b).val.2.2)
    (scan : traceCost directory.val.1 ≤ deliveryScanTicks entries teams sites)
    (ready : ScheduleClock.AtEntries pub mac (ScheduleClock.passes pub mac zLabels dim bits directory.val.2.2 p)
      directory.val.2.1 directory.val.2.2)
    (r : Returns (beforeRoute epochPlacement (scheduleGroups dim bits)) pub mac (pins b).val.2.1 (pins b).val.2.2) :
    let mem := readings directory.val.2.2
    let labels := Cube.LabelIndex.layout (pub 0).val mem
    traceCost es+2+traceCost (pins b).val.1+traceCost r.val.1 ≤ time+
      ScheduleClock.beforeDirectory teams sites entries+ScheduleClock.descriptorTicks labels mem zLabels p.header.a p.groups p.teams+
      ScheduleClock.declarationTicks (p.header.decoder p.broadcast) dim bits := by
  intro mem labels
  obtain ⟨actual,groups,_,joined⟩ := beforeRoute_after_profile f boot stable positive pins streams profile guesses b dim bits r
  have same : actual = directory := by
    obtain ⟨events,bank,memory⟩ := actual.property.unique_of_deterministic (by decide) directory.property
    exact Subtype.ext (Prod.ext events (Prod.ext bank memory))
  subst actual
  have cost := ScheduleClock.scheduleGroups_traceCost pub mac zLabels dim bits p ready groups.property
  change traceCost groups.val.1 ≤ ScheduleClock.descriptorTicks labels mem zLabels p.header.a p.groups p.teams +
    ScheduleClock.declarationTicks (p.header.decoder p.broadcast) dim bits at cost
  have scanned : traceCost directory.val.1 ≤ ScheduleClock.beforeDirectory teams sites entries := by
    simpa only [deliveryScanTicks,ScheduleClock.beforeDirectory,Nat.add_assoc] using scan
  omega

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeProfilePrefix
section
/-! # Every returning pre-call path has a genuine decoded geometry history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine
open PackedHistoryCircuit CellMacro.Generator BorderVNP.Cube BorderVNP.Cube.Tally
open private before_iff from OAI.Fused.W0033

variable {dim box lanes selectors symbols n w k : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ}
    {gen : Fragment IO} {pub : Arg → Word w} {routines : TeamOpcode.Macros w 8}
    (f : BroadcastFrame) {bank : Bank w} {initial : Memory w} {trace z saved}
local notation "mac" => install gen n routines

/-- The public history check occurs before all private cells and before any
subtotal test. Extract its genuine returning execution from an arbitrary
returned pre-call path, even when that path's future contribution vanishes. -/
theorem profile_from_preparation (boot : Runs pub mac JointHeader.bootHeader bank initial trace z saved)
    (stable : f.Stable (readings z)) (positive : (saved f.dst).val ≠ 0)
    (pins : (Fin k → Bool) ≃ Pins.Return pub mac (Function.update z 10 (saved f.dst)) saved)
    (bits : Fin k → Bool) (p : SignedPreps id pub routines gen n _ saved pins bits) :
    Nonempty (Returns (withStartup pinGeometry) pub mac bank initial) := by
  let stages := (SignedPrep.visitsEquiv id pub mac (pins bits).val.2.1 (pins bits).val.2.2).symm p
  obtain ⟨g,mg,ge,_,_,geo,_⟩ := Runs.seq_iff.mp ((before_iff dim (selectorWidth dim selectors lanes)).mp stages.profile.property)
  obtain ⟨_,_,pre,head,_,start,copy⟩ := Runs.seq_iff.mp boot
  exact ⟨⟨(dispatchPrefix f saved pre head++((pins bits).val.1++ge),g,mg),
    (evaluation_startup_iff f pinGeometry start copy stable positive).mpr ⟨_,rfl,(pins bits).property.seq geo⟩⟩⟩

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalChosenPinPublication
section
/-! # Publishing the reached frozen profile after its own physical pin return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP.BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator RoutingISA.CompactMachine
open PackedHistoryCircuit Packing

variable {w k : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s : Bank w} {initial : Memory w} {trace out saved} (f : BroadcastFrame)
    (boot : Runs pub mac JointHeader.bootHeader s initial trace out saved) (stable : f.Stable (readings out))
    (positive : (saved f.dst).val ≠ 0)
    (pins : (Fin k → Bool) ≃ Pins.Return pub mac (Function.update out 10 (saved f.dst)) saved)
    (pinChoices : ∀ v, (pins v).val.1.flatMap TeamRAM.Event.choices = List.ofFn v)
    (profile : (Fin k → Bool) ≃ Returns (withStartup pinGeometry) pub mac s initial)
    (readChoices : ∀ v, (profile v).val.1.flatMap TeamRAM.Event.choices = List.ofFn v)

include boot stable positive pinChoices readChoices in
/-- Decompose the complete profile run on its selected Boolean pin. The
geometry finishes at exactly the returned RAM and registers, with its
entire clock accounted for before any group or private call. -/
theorem chosenGeometryAfterPin (v : Fin k → Bool) :
    ∃ geo : Returns GeometryAdvice.reconstruct pub mac (pins v).val.2.1 (pins v).val.2.2,
      geo.val.2 = (profile v).val.2 ∧ geo.val.1.flatMap TeamRAM.Event.choices=[] ∧
        traceCost (profile v).val.1 = traceCost trace+2+traceCost (pins v).val.1+traceCost geo.val.1 := by
  obtain ⟨z,m,pre,head,rfl,start,copy⟩ := Runs.seq_iff.mp boot
  obtain ⟨rest,shape,tail⟩ := (evaluation_startup_iff f pinGeometry start copy stable positive).mp (profile v).property
  obtain ⟨r,mem,ps,gs,split,prepare,read⟩ := Runs.seq_iff.mp tail
  let chosen : Pins.Return pub mac (Function.update out 10 (saved f.dst)) saved := ⟨(ps,r,mem),prepare⟩
  obtain ⟨a,ha⟩ := pins.surjective chosen
  have events : (pins a).val.1 = ps := congrArg (fun t => t.val.1) ha
  have exactPin : ps.flatMap TeamRAM.Event.choices = List.ofFn a := events ▸ pinChoices a
  have none : (dispatchPrefix f saved pre head).flatMap TeamRAM.Event.choices = [] :=
    List.flatMap_eq_nil_iff.mpr fun e he => List.length_eq_zero_iff.mp
      (Nat.eq_zero_of_le_zero ((dispatchPrefix_effects f start copy).1.choices e he))
  have stream := readChoices v
  rw [shape,split,List.flatMap_append,none,List.nil_append,List.flatMap_append,exactPin] at stream
  have len := congrArg List.length stream
  simp only [List.length_append,List.length_ofFn] at len
  have silent : gs.flatMap TeamRAM.Event.choices = [] := List.length_eq_zero_iff.mp (by omega)
  rw [silent,List.append_nil] at stream
  obtain rfl := List.ofFn_injective stream
  have pair : (pins a).val.2 = (r,mem) := congrArg (fun t => t.val.2) ha
  have actual : Runs pub mac GeometryAdvice.reconstruct (pins a).val.2.1 (pins a).val.2.2 gs
      (profile a).val.2.1 (profile a).val.2.2 := by
    rw [pair]
    exact read
  let geo : Returns GeometryAdvice.reconstruct pub mac (pins a).val.2.1 (pins a).val.2.2 :=
    ⟨(gs,(profile a).val.2),actual⟩
  exact ⟨geo,rfl,silent,(profile_at_pin_return f (start.seq copy) stable positive pins pinChoices profile readChoices a geo).2.2⟩

include boot stable positive pinChoices readChoices in
/-- A fitted placement and publication on the profile's output give the two
actual consecutive stage returns on that pin, with the same intermediate and
final RAM, even before the group scheduler has run. -/
theorem chosenPin_publication (v : Fin k → Bool) {es fs mid placed after published}
    (place : Runs pub mac PrivatePlacement.program (profile v).val.2.1 (profile v).val.2.2 es mid placed)
    (publish : Runs pub mac Directory.ISA.program mid placed fs after published) :
    ∃ epoch : Returns epochPlacement pub mac (pins v).val.2.1 (pins v).val.2.2,
    ∃ dir : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2,
      epoch.val.2=(mid,placed) ∧ dir.val=(fs,after,published) ∧
      epoch.val.1.flatMap TeamRAM.Event.choices=[] ∧ dir.val.1.flatMap TeamRAM.Event.choices=[] ∧
      traceCost trace+2+traceCost (pins v).val.1+traceCost epoch.val.1+traceCost dir.val.1 =
        traceCost (profile v).val.1+traceCost es+traceCost fs := by
  obtain ⟨geo,endState,silent,cost⟩ := chosenGeometryAfterPin f boot stable positive pins pinChoices profile readChoices v
  have first := geo.property
  change Runs pub mac GeometryAdvice.reconstruct _ _ geo.val.1 (geo.val.2).1 (geo.val.2).2 at first
  rw [endState] at first
  let epoch : Returns epochPlacement pub mac (pins v).val.2.1 (pins v).val.2.2 :=
    ⟨(geo.val.1++es,mid,placed),first.seq place⟩
  have ep : es.flatMap TeamRAM.Event.choices=[] := List.flatMap_eq_nil_iff.mpr fun a ha => (place.unsigned_events (by decide) a ha).1
  have de : fs.flatMap TeamRAM.Event.choices=[] := List.flatMap_eq_nil_iff.mpr fun a ha => (publish.unsigned_events (by decide) a ha).1
  refine ⟨epoch,⟨(fs,after,published),publish⟩,rfl,rfl,?_,de,?_⟩
  · change (geo.val.1++es).flatMap TeamRAM.Event.choices=[]
    simp only [List.flatMap_append,silent,ep,List.nil_append]
  · change _ + traceCost (geo.val.1++es) + traceCost fs = _
    rw [Transmission.cost_append,cost]
    omega

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeTypedContinuation
section
/-! # Actual task inputs at the final instruction of a signed preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally

variable {dim box lanes selectors symbols w : ℕ}
variable (id : TableEntry dim box lanes selectors symbols → ℕ)
variable (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) {s : Bank w} {m : Memory w}

/-- Final public report return, immediately before writing the typed task directory. -/
abbrev reportReturn (v : Visits id pub mac s m) := v.reports

/-- The true task producers and final seven-word serializer on the saved report state. -/
abbrev TypedParts (v : Visits id pub mac s m) :=
  Σ a : Returns beforeTyped pub mac (reportReturn id pub mac v).val.2.1 (reportReturn id pub mac v).val.2.2,
    Returns TypedBatch.entry pub mac a.val.2.1 a.val.2.2

private noncomputable def argumentEquiv (v : Visits id pub mac s m) :
    TypedParts id pub mac v ≃ Returns arguments pub mac (reportReturn id pub mac v).val.2.1 (reportReturn id pub mac v).val.2.2 :=
  (seqReturnEquiv beforeTyped TypedBatch.entry pub mac (reportReturn id pub mac v).val.2.1
    (reportReturn id pub mac v).val.2.2).trans (Equiv.subtypeEquivRight fun _ => (arguments_split pub mac).symm)

/-- The true boundaries of one signed preparation's typed task and input construction. -/
noncomputable def typedParts (v : Visits id pub mac s m) : TypedParts id pub mac v :=
  (argumentEquiv id pub mac v).symm v.arguments

/-- Final typed publication and the original complete native preparation have exactly
the same outgoing register bank and memory. -/
theorem typedParts_state (v : Visits id pub mac s m) :
    (typedParts id pub mac v).2.val.2 = (visitsEquiv id pub mac s m v).val.2 :=
  (congrArg (fun z => z.val.2) ((argumentEquiv id pub mac v).apply_symm_apply v.arguments)).trans
    (visitsEquiv_outState id pub mac v).symm

end RoutingISA.Evaluator.SignedPrep

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CompactMachine CellDispatch CellMacro.Generator BorderVNP.Cube
open TeamContraction.ProcessorSlots
variable {dim box lanes selectors symbols w k : ℕ}
variable (id : TableEntry dim box lanes selectors symbols → ℕ)
variable (pub : Arg → Word w) (routines : TeamOpcode.Macros w 8) (gen : Fragment IO) (n : ℕ)
variable (s : Bank w) (m : Memory w)
variable (pins : (Fin k → Bool) ≃ Pins.Return pub (install gen n routines) s m)
local notation "mac" => install gen n routines

/-- The actual typed source data before the last native writer determine the local
cell and payload function and certify the final dispatch directory for each true prefix. -/
theorem signedPrep_generated (b : Fin k → Bool) (p : SignedPreps id pub routines gen n s m pins b) :
    let v := (SignedPrep.visitsEquiv id pub mac (pins b).val.2.1 (pins b).val.2.2).symm p
    let cut := SignedPrep.typedParts id pub mac v
    ∀ rows : TypedRowsAt gen n pub cut.1.val.2.2,
      ∃ C : GeneratedCells gen n pub p.val.2.2, C.cell = rows.cells ∧ C.payload = rows.payload ∧
        let f := Frame.ofMemory pub p.val.2.2
        f.base+3*f.count ≤ 2^w := by
  intro v cut rows
  have final := SignedPrep.typedParts_state id pub mac v
  rw [show SignedPrep.visitsEquiv id pub mac (pins b).val.2.1 (pins b).val.2.2 v=p from Equiv.apply_symm_apply _ _] at final
  change cut.2.val.2 = p.val.2 at final
  rw [← final]
  exact rows.returned cut.2

/-- A window together with the real typed sources produces the positive team's entire
local continuation. Each prefix retains the exact logical input and physical payload
functions of the row model selected for that prefix. -/
theorem exists_positive_continuation {used limit : ℕ}
    (window : SignedStageWindow id pub routines gen n s m pins used limit)
    (rows : ∀ b (p : SignedPreps id pub routines gen n s m pins b),
      let v := (SignedPrep.visitsEquiv id pub mac (pins b).val.2.1 (pins b).val.2.2).symm p
      TypedRowsAt gen n pub (SignedPrep.typedParts id pub mac v).1.val.2.2) :
    ∃ C : PositiveContinuation id gen n pub routines s m pins used limit, ∀ b p,
      (C.cells b p).cell = (rows b p).cells ∧ (C.cells b p).payload = (rows b p).payload := by
  classical
  have existsRows b p := signedPrep_generated id pub routines gen n s m pins b p (rows b p)
  let C : PositiveContinuation id gen n pub routines s m pins used limit :=
    ⟨fun b p => (existsRows b p).choose,fun b p => (existsRows b p).choose_spec.2.2,window⟩
  exact ⟨C,fun b p => ⟨(existsRows b p).choose_spec.1,(existsRows b p).choose_spec.2.1⟩⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end
