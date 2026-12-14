-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0092
import OAI.Fused.W0083
import OAI.Computability.BorderVNP.PackedNativeDemandImage
import OAI.Fused.W0096
import OAI.Fused.W0060
import OAI.Fused.W0082
import OAI.Fused.W0081
import OAI.Computability.BorderVNP.PackedNativeDemandIntervals
import OAI.Fused.W0062
import OAI.Fused.W0104b
import OAI.Fused.W0048
import OAI.Fused.W0045
import OAI.Fused.W0074
import OAI.Fused.W0090
import OAI.Fused.B0381x1
import OAI.Fused.W0108

-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedSharedCubeReadback
section
/-! # The signed finite-field operands at the selected header writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally TeamContraction JointHeader
open PackedHistoryCircuit Packing Packing.Directory LocalRow Transmission

variable {w R X : ℕ} (task : SignedTaskArena.Layout)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {m : Memory w}
    {D : Packing.Directory.Layout} {pp lp refP refL : ℕ → ℕ × ℕ} {pins : Pins.Layout}
    {slotted : Memory w} {base : ℕ} {I : Type*} [Fintype I] {host : I → Fin task.cube.cells}
    {id : I ↪ ℕ} {width : I → ℕ}
    (P : SlottedWriter task.cube D pp lp pins pub slotted base host id width)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (origin edges cells raw subtotal fresh gates outputs bits off ell controls : ℕ)
    (profile : List Bool) (claims : List (List Bool)) (pad : ℕ)
    (word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
local notation3 (prettyPrint := false) "prev" =>
  routingExtension (task.extension raw f.team subtotal old) D origin edges cells
local notation3 (prettyPrint := false) "idx" => readCode (task.cube.n+1) word.1
local notation3 (prettyPrint := false) "axis" => Fin.ofNat (task.cube.n+1) idx
local notation3 (prettyPrint := false) "decl" => Prod.mk axis
  (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) =>
    readCode (task.cube.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "ram" => ISA.publish slotted (pub 0).val base (D.directory pp lp)

include P in
set_option maxHeartbeats 1200000 in
/-- The directory cells and interval scanner at the input of the data writer
are from the very label pass recorded on this exterior. -/
theorem HeaderWriterReceipt.native_entry
    {owner : ℕ → Fin (R+1)} {group : Fin task.cube.header.d → Fin (R+1)}
    (H : HeaderWriterReceipt task.cube D refP refL owner decl group pins f pub mac reg m)
    (published : m=ram)
    (room : PinnedRawInput (ar := task.cube) (D := D) (pp := pp) (lp := lp) (pub := pub)
      (slotted := slotted) (base := base) f prev fresh gates outputs bits off ell controls profile claims pad word R X) :
    NativeEntry task.cube (pub 0).val controls axis R (powerHeaderImage task.cube f.dst (readings H.labeling.val.2.2))
      (readings m) (readings H.history.dataInput) := by
  subst m
  obtain ⟨es,z,m₀,run,_,_,cert,_⟩ :=
    P.raw_schedule f prev fresh gates outputs bits off ell controls mac reg profile claims pad word R X
      room.boot room.geometry room.frameSpace room.copied room.alphabet room.blocks room.bank room.arena
      room.labels room.cells room.teamCount room.teamArena room.budget room.million room.scaled room.controlLow
      room.pointers room.processors room.payload room.fields room.rawSpace room.records
  obtain ⟨_,_,same⟩ := run.unique_of_deterministic (by decide) H.labeling.property
  rw [←same]
  exact ((cert.sound H.history.prefixRun).2).1

include P in
set_option maxHeartbeats 1800000 in
/-- For the writer that actually ran at this header, recover the symbols,
scanner words, lookup pointers, and field constants on its own shared-input
RAM. Its common record length includes all the reference directory's slots. -/
theorem HeaderWriterReceipt.shared_cube_words
    {owner : ℕ → Fin (R+1)} {group : Fin task.cube.header.d → Fin (R+1)}
    (H : HeaderWriterReceipt task.cube D refP refL owner decl group pins f pub mac reg m)
    (published : m=ram)
    (room : PinnedRawInput (ar := task.cube) (D := D) (pp := pp) (lp := lp) (pub := pub)
      (slotted := slotted) (base := base) f prev fresh gates outputs bits off ell controls profile claims pad word R X)
    (range : declarationInRange word) (axes : task.cube.header.a=task.cube.n+1)
    (space : task.after.packed ≤ 2^w) {src : ℕ → ℕ} (selected : src=readings H.history.sharedInput) :
    SharedCubeWords task decl group f.team (readings pub) src (D.directory refP refL).length := by
  subst m
  rw [selected]
  obtain ⟨es,z,m₀,run,_,_,cert,_⟩ :=
    P.raw_schedule f prev fresh gates outputs bits off ell controls mac reg profile claims pad word R X
      room.boot room.geometry room.frameSpace room.copied room.alphabet room.blocks room.bank room.arena
      room.labels room.cells room.teamCount room.teamArena room.budget room.million room.scaled room.controlLow
      room.pointers room.processors room.payload room.fields room.rawSpace room.records
  obtain ⟨_,_,same⟩ := run.unique_of_deterministic (by decide) H.labeling.property
  have coordinate : (axis).val=idx := Nat.mod_eq_of_lt range.1
  have ownerMap :
      (fun j : Fin task.cube.header.d => TeamNative.owner R
        ((weightLayout task.cube (pub 0).val idx).weight (powerHeaderImage task.cube f.dst (readings m₀))) j.val)=group := by
    funext j
    rw [same]
    simpa only [coordinate] using H.groups j
  rw [ownerMap] at cert
  exact H.history.shared_cube_words task old D origin edges cells raw f.team subtotal fresh profile.length gates outputs
    bits off ell decl group H.done room.boot space room.frameSpace axes controls f.team _ cert

/-- The three scalar operands used by the private report setup are read from
the signed hardware packet by this same returned directory. -/
theorem HeaderWriterReceipt.report_input_words
    {owner : ℕ → Fin (R+1)} {group : Fin task.cube.header.d → Fin (R+1)}
    (H : HeaderWriterReceipt task.cube D refP refL owner decl group pins f pub mac reg m)
    (published : m=ram)
    (room : PinnedRawInput (ar := task.cube) (D := D) (pp := pp) (lp := lp) (pub := pub)
      (slotted := slotted) (base := base) f prev fresh gates outputs bits off ell controls profile claims pad word R X)
    (descriptors : task.after.descriptors<2^w) (parameters : task.p.parameters<2^w) :
    readings H.history.dataInput ((pub 0).val+44)=task.after.descriptors ∧
      readings H.history.dataInput ((pub 0).val+81)=task.cube.stop ∧
      readings H.history.dataInput ((pub 0).val+95)=task.p.parameters := by
  subst m
  have scalar (i : Fin 81) := congrArg Fin.val
    ((H.done.low ((pub 0).val+31+i.val) (by have := room.frameSpace; omega)).trans (room.boot.extension i))
  have d := scalar 13
  have z := scalar 50
  have p := scalar 64
  change _ = task.after.descriptors % 2^w at d
  change _ = task.cube.stop % 2^w at z
  change _ = task.p.parameters % 2^w at p
  refine ⟨d.trans (Nat.mod_eq_of_lt descriptors),?_,p.trans (Nat.mod_eq_of_lt parameters)⟩
  exact z.trans (Nat.mod_eq_of_lt room.arena)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedPublishedMeanRows
section
/-! # The public traffic rows of the signed network after actual directory publication -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP BurstRAM TeamContraction ProcessorSlots PackedHistoryCircuit Packing RoutingOutputs Crossing
open CellAddresses CellAddressCircuit CellAddressPhysical Packing.Directory BorderVNP.Cube
open Cube.Physical Cube.MeanChoice Cube.LabelIndex
open private transfer_rows from OAI.Fused.W0096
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
    (pub : Arg → Word w) (base origin gap : ℕ) (before mid : Memory w)

local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "pr" => privateLayout head origin a.cables a.cells dir.entries dir.description gap
local notation3 (prettyPrint := false) "tables" => bases origin a.cables a.cells dir.entries
local notation3 (prettyPrint := false) "pp" => ISA.placement (readings mid) (pr).raw
local notation3 (prettyPrint := false) "lp" => ISA.placement (readings mid) (tables).livePairs
local notation3 (prettyPrint := false) "rows" => dir.directory pp lp
local notation3 (prettyPrint := false) "published" => readings (ISA.publish mid head base rows)
local notation3 (prettyPrint := false) "geometry" => LabelIndex.layout head published
local notation3 (prettyPrint := false) "list" => NativeDemands.rows N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "recv" => NativeDemands.receiver N cell edgeID portID dir original live gap bounds

include net ids wireFit hk wordFit positive liveWidth in
set_option maxHeartbeats 850000 in
/-- The real returned private-placement RAM determines every label input. Its
data receiver and width are the original signed demand row's receiver and
width, independently of the chosen physical exterior. The sparse IDs and the
canonical numerical cell enumeration address the hardware directory itself. -/
theorem signed_published_mean_rows {I : Type} [Fintype I] {sc : I → Fin a.cells} {sid : I ↪ ℕ} {sw : I → ℕ} {pins}
    (write : SlottedWriter a dir pp lp pins pub mid base sc sid sw)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings before))
    (placed : (pr).Image (readings before) dir.entries (readings mid)) (fit : (pr).Fits w (readings before))
    (hdr : Header head origin a.cables a.cells dir.entries (readings before))
    (scratch : base+7*dir.candidates ≤ origin) (originFits : origin<2^w)
    (teams : dir.teams≤2^w) (procs : dir.processors≤2^w) (fields : dir.fields≤2^w) (literal : dir.literal<2^w)
    (cells : a.cells≤2^w) (stride : a.cellStride≤2^w) :
    list = rows ∧ ∃ (count : (geometry).cells=a.cells) (ep : Endpoints geometry published)
      (edges : N.CrossingEdge cell ↪ Fin (geometry).cableCount) (data : Fin (list).length ≃ Fin (geometry).deliveryCount),
      RowPlacement (networkRows N cell recv (fun i : Fin (list).length => list[i.val].width))
        (fromTables geometry published ep) (finCongr count.symm) (edges.sumMap data.toEmbedding) := by
  have same := NativeDemands.rows_eq_native N cell edgeID portID dir original live gap aux siteID F x
    head origin (readings before) (readings mid) net ids wireFit bounds liveWidth img placed fit
  have chosen := FiniteDiagonal.slotted_label_placement a dir N cell aux siteID edgeID portID F x net ids wireFit
    hk wordFit positive original live liveWidth pub base origin gap before mid write img placed fit hdr scratch
    originFits teams procs fields literal cells stride
  obtain ⟨count,ep,edges,data,receiver,cellID,network⟩ := chosen
  exact ⟨same,count,ep,transfer_rows N cell list rows same recv
    (NativeDemands.receiver_val N cell edgeID portID dir original live gap bounds) geometry published count ep
    ⟨count,ep,edges,data,receiver,cellID,network⟩⟩

include net ids wireFit hk wordFit positive liveWidth in
set_option maxHeartbeats 950000 in
/-- The common input rows retain the particular occupied cable slot used
by the original signed packet at each crossing.
All four directory pointers/counts are read from the actual published RAM. -/
theorem signed_published_cable_rows {I : Type} [Fintype I] {sc : I → Fin a.cells} {sid : I ↪ ℕ} {sw : I → ℕ} {pins}
    (write : SlottedWriter a dir pp lp pins pub mid base sc sid sw)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings before))
    (placed : (pr).Image (readings before) dir.entries (readings mid)) (fit : (pr).Fits w (readings before))
    (hdr : Header head origin a.cables a.cells dir.entries (readings before))
    (scratch : base+7*dir.candidates ≤ origin) (originFits : origin<2^w)
    (teams : dir.teams≤2^w) (procs : dir.processors≤2^w) (fields : dir.fields≤2^w) (literal : dir.literal<2^w)
    (cells : a.cells≤2^w) (stride : a.cellStride≤2^w) :
    (geometry).cables=origin ∧ (geometry).cableCount=a.cables ∧ (geometry).deliveries=base ∧
      (geometry).deliveryCount=(list).length ∧ ∃ (count : (geometry).cells=a.cells)
        (ep : Endpoints geometry published) (edges : N.CrossingEdge cell ↪ Fin (geometry).cableCount)
        (data : Fin (list).length ≃ Fin (geometry).deliveryCount),
        (∀ e, (edges e).val=(edgeID e.val).val) ∧
        RowPlacement (networkRows N cell recv (fun i : Fin (list).length => list[i.val].width))
          (fromTables geometry published ep) (finCongr count.symm) (edges.sumMap data.toEmbedding) := by
  have same := NativeDemands.rows_eq_native N cell edgeID portID dir original live gap aux siteID F x
    head origin (readings before) (readings mid) net ids wireFit bounds liveWidth img placed fit
  have num : (rows).length ≤ dir.candidates := dir.directory_length_le pp lp
  have low : head+112 ≤ base := write.rawStart
  have early : head+11<origin := by omega
  have src : readings before (head+8)=base :=
    (private_before_ends placed _ (by dsimp [bases]; omega)).symm.trans write.pointers.1
  obtain ⟨ca,cc,de,rc,cn⟩ := chooser_header (readings before) mid rows hdr src early (by omega) placed (by omega)
  change (geometry).cables=origin at ca
  change (geometry).cableCount=a.cables at cc
  change (geometry).deliveries=base at de
  change (geometry).deliveryCount=(rows).length at rc
  change (geometry).cells=a.cells at cn
  let named : LabelIndex.Layout :=
    {geometry with cables:=origin,cableCount:=a.cables,deliveries:=base,deliveryCount:=(list).length,cells:=a.cells}
  have dataCount := rc.trans (congrArg List.length same.symm)
  have unchanged (l : LabelIndex.Layout) (v e u t c : ℕ) (h₁ : v=l.cables) (h₂ : e=l.cableCount)
      (h₃ : u=l.deliveries) (h₄ : t=l.deliveryCount) (h₅ : c=l.cells) :
      {l with cables:=v,cableCount:=e,deliveries:=u,deliveryCount:=t,cells:=c}=l := by
    subst_vars
    rfl
  have numbered : named=geometry := unchanged _ _ _ _ _ _ ca.symm cc.symm de.symm dataCount.symm cn.symm
  have shortRows : base+7*(list).length ≤ origin :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left 7 ((congrArg List.length same).le.trans num)) base).trans scratch
  let wordsFit (rs : List Directory.Row) := ∀ i : Fin rs.length,∀ j ∈ rs[i.val].words,j<2^w
  have rawFits : wordsFit list := (congrArg wordsFit same).mpr
    (FiniteDiagonal.slotted_row_words write teams procs fields literal cells stride)
  obtain ⟨ep,data,model⟩ := NativeDemands.published_placement named N cell aux siteID edgeID portID F x net ids
    wireFit hk wordFit positive dir original live liveWidth bounds head gap (readings before) mid img placed fit
    rfl (by change head+9<origin; omega) (by change head+9<base; omega)
    (Or.inr shortRows) rawFits
  let image (names : LabelIndex.Layout) (rs : List Directory.Row) :=
    ∃ (count : names.cells=a.cells) (ep : Endpoints names (readings (ISA.publish mid head base rs)))
      (edges : N.CrossingEdge cell ↪ Fin names.cableCount) (data : Fin (list).length ≃ Fin names.deliveryCount),
      (∀ e, (edges e).val=(edgeID e.val).val) ∧
        RowPlacement (networkRows N cell recv (fun i : Fin (list).length => list[i.val].width))
          (fromTables names _ ep) (finCongr count.symm) (edges.sumMap data.toEmbedding)
  have fixed : image named list := ⟨rfl,ep,CableTriples.wireOrd N cell edgeID,data,fun _ => rfl,model⟩
  exact ⟨ca,cc,de,dataCount,(congrArg₂ image numbered same).mp fixed⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedChooserLayout
section
/-! # A common physical interval layout on all native returns of the signed history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing BorderVNP.Cube Cube.Physical Cube.NativeIntervals LocalRow CubeArena CubeHeaderInstall
open TeamContraction.JointHeader VPVNP.BurstRAM

/-- The single absolute interval directory for the selected sparse cable slots. -/
def signedChooserLayout (a : CubeArena.Layout) (frame origin : ℕ) : Cube.NativeIntervals.Layout :=
  ⟨frame,origin,a.cables,a.publicBase,a.alphabet,a.widthBase,a.ordinalBase⟩

variable {w R X : ℕ} {a : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {slotted : Memory w} {base : ℕ} {pub : Arg → Word w} {f : BroadcastFrame} {old : Fin 81 → Word w}
    {fresh gates outputs width off ell controls : ℕ} {G : List Bool} {claims : List (List Bool)}
    {pad : ℕ} {raw : Broadcast a.n a.header.d a.header.cap}
    (room : PinnedRawInput (ar := a) (D := D) (pp := pp) (lp := lp) (pub := pub) (slotted := slotted) (base := base)
      f old fresh gates outputs width off ell controls G claims pad raw R X)
include room

local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "image" => readings (Packing.Directory.ISA.publish slotted head base (D.directory pp lp))
local notation3 (prettyPrint := false) "t" => LabelIndex.layout head image

/-- Control words 48, 56, 57 and 58, together with the two occupied cable
fields published by the signed directory writer, give exactly the same
interval layout at every calling team. -/
theorem PinnedRawInput.signed_chooser_layout (origin : ℕ) (start : (t).cables=origin) (count : (t).cableCount=a.cables) :
    NativeIntervals.chooserLayout t head (image (head+48)) (image (head+57)) (image (head+58)) =
      signedChooserLayout a head origin := by
  have bound := room.arena
  have pos : 0<a.header.d := (Nat.succ_pos 1).trans_le room.alphabet
  have square : a.alphabet ≤ a.alphabet^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (pow_pos pos _)
  obtain ⟨_,_,_,_,_,_,_,_⟩ := a.writer_order
  obtain ⟨_,_,_,_,_⟩ := arena_label_arrays a
  have growth : a.powerBase+a.n+1=a.groupWeights := by simp only [Layout.groupWeights,Nat.add_assoc]
  have prior : a.ordinalBase≤a.powerBase := by
    dsimp only [Layout.powerBase]
    omega
  have f48 := room.boot.arenaOperand a old fresh G.length gates outputs width off ell
    (k := 48) (value := a.publicBase) rfl (by omega)
  have f56 := room.boot.arenaOperand a old fresh G.length gates outputs width off ell
    (k := 56) (value := a.alphabet) rfl (by omega)
  have f57 := room.boot.arenaOperand a old fresh G.length gates outputs width off ell
    (k := 57) (value := a.widthBase) rfl (by omega)
  have f58 := room.boot.arenaOperand a old fresh G.length gates outputs width off ell
    (k := 58) (value := a.ordinalBase) rfl (by omega)
  change image (head+48)=a.publicBase at f48
  change (t).labels=a.alphabet at f56
  change image (head+57)=a.widthBase at f57
  change image (head+58)=a.ordinalBase at f58
  unfold NativeIntervals.chooserLayout signedChooserLayout
  rw [start,count,f48,f56,f57,f58]

/-- The genuine joint header also contains the pair directory and the two
static row widths read by the cable-host writer. -/
theorem PinnedRawInput.signed_host_operands :
    image (head+91)=a.pairDirectory ∧ image (head+93)=Tally.bankWidth a.n a.b a.h a.K a.s ∧
      image (head+94)=Tally.selectorWidth a.n a.K a.h := by
  have fit := room.arena
  have symbols := room.alphabet
  have base : 0<a.header.d*a.header.d := Nat.mul_pos (by omega) (by omega)
  have times : 0<(a.header.d*a.header.d)^(a.n+1)*2*a.header.blocks := by
    have positive := room.blocks
    positivity
  have words := Nat.le_mul_of_pos_left (Tally.bankWidth a.n a.b a.h a.K a.s) times
  have high : a.header.packetBase+(a.header.d*a.header.d)^(a.n+1)*2*a.header.blocks*Tally.bankWidth a.n a.b a.h a.K a.s ≤ a.publicBase := by
    dsimp only [Layout.publicBase,Layout.vertexBase,Layout.singleBank,Layout.packetEnd,bankStop]
    omega
  obtain ⟨_,_,_,_,_,_,_,_⟩ := a.writer_order
  have select := selector_room a.n a.b a.h a.K a.s
  exact ⟨room.boot.arenaOperand a old fresh G.length gates outputs width off ell
      (k := 91) (value := a.pairDirectory) rfl (by omega),
    room.boot.arenaOperand a old fresh G.length gates outputs width off ell
      (k := 93) (value := Tally.bankWidth a.n a.b a.h a.K a.s) rfl (by omega),
    room.boot.arenaOperand a old fresh G.length gates outputs width off ell
      (k := 94) (value := Tally.selectorWidth a.n a.K a.h) rfl (by omega)⟩

/-- The published geometry begins at the real allocation destination.
Every initial triple fitting the emitted word count precedes the next cube header. -/
theorem PinnedRawInput.signed_cable_extent (occupied : 3*a.cables≤outputs) :
    GeometryAdvice.Allocation.dest fresh G.length gates outputs width+3*a.cables≤a.header.header := by
  have header := congrArg CubeHeaderInstall.Inputs.header room.geometry
  change a.header.header=GeometryAdvice.Allocation.stop fresh G.length gates outputs width w at header
  rw [header]
  change _≤GeometryAdvice.Allocation.dest fresh G.length gates outputs width+outputs+_+_
  omega

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedPublishedIntervalRows
section
/-! # Intervals on the actual signed cable addresses after the native chooser -/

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
    (pub : Arg → Word w) (base origin gap : ℕ) (before mid : Memory w)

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
set_option maxHeartbeats 1200000 in
/-- An actual signed chooser and interval return yields the signed history's
fixed cable order, its true mean label and the common interval geometry.
The original post-chooser RAM is retained for subsequent owned reads. -/
theorem signed_published_interval_rows {I : Type} [Fintype I] {sc : I → Fin a.cells} {sid : I ↪ ℕ} {sw : I → ℕ} {pins}
    (write : SlottedWriter a dir rawPlace livePlace pins pub mid base sc sid sw)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings before))
    (placed : (pr).Image (readings before) dir.entries (readings mid)) (fit : (pr).Fits w (readings before))
    (hdr : Header head origin a.cables a.cells dir.entries (readings before))
    (scratch : base+7*dir.candidates ≤ origin) (originFits : origin<2^w)
    (teams : dir.teams≤2^w) (procs : dir.processors≤2^w) (fields : dir.fields≤2^w) (literal : dir.literal<2^w)
    (cells : a.cells≤2^w) (stride : a.cellStride≤2^w)
    {f : BroadcastFrame} {old : Fin 81 → Word w} {fresh gates outputs width off ell controls R X : ℕ}
    {G : List Bool} {claims : List (List Bool)} {pad : ℕ} {raw : Broadcast a.n a.header.d a.header.cap}
    (room : PinnedRawInput (ar := a) (D := dir) (pp := rawPlace) (lp := livePlace) (pub := pub) (slotted := mid) (base := base)
      f old fresh gates outputs width off ell controls G claims pad raw R X)
    (below : origin+3*a.cables≤a.header.header)
    {mac : TeamOpcode.Macros w 8} {r z : Bank w} {tr : List (TeamRAM.Event w)} {endMem : Memory w}
    (run : Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) r (ISA.publish mid head base rows) tr z endMem) :
    let alphabet : 0<a.header.d := by have := room.alphabet; omega
    let labels := meanPackedLabel N cell recv sizes (List.finRange a.cells) a.n a.header.d alphabet
    ∃ memory : Memory w, (il).Image (readings memory) (il).count (readings endMem) ∧
      (il).Fits w (readings memory) ∧ (il).Fields (readings memory) ∧ CableColumns a head il (readings memory) ∧
      (∀ x<a.publicBase, readings endMem x=published x) ∧
      ∃ row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin a.cables,
        (∀ e, row (NativeDemands.cableOrder N cell edgeID e)=edgeID e.val) ∧
        PhysicalRows N cell il (readings memory) (NativeDemands.cableOrder N cell edgeID) row
          Fin.valEmbedding labels (productCode a.n a.header.d a.alphabet rfl) := by
  intro alphabet labels
  obtain ⟨cables,slots,deliveries,number,count,ep,edges,data,aligned,model⟩ :=
    signed_published_cable_rows a dir N cell aux siteID edgeID portID F x net ids wireFit hk wordFit positive
      original live liveWidth bounds pub base origin gap before mid write img placed fit hdr scratch originFits
      teams procs fields literal cells stride
  let loc := chooserLayout geometry head (published (head+48)) (published (head+57)) (published (head+58))
  have fixed : loc=il := room.signed_chooser_layout origin cables slots
  have labs : loc.labels=a.publicBase := congrArg NativeIntervals.Layout.labels fixed
  have offsets : loc.ordinals=a.ordinalBase := congrArg NativeIntervals.Layout.ordinals fixed
  have letters : a.header.d^(a.n+1)=(geometry).labels := (congrArg NativeIntervals.Layout.alphabet fixed).symm
  have rowsEq := NativeDemands.rows_eq_native N cell edgeID portID dir original live gap aux siteID F x
    head origin (readings before) (readings mid) net ids wireFit bounds liveWidth img placed fit
  have dataEnd : (geometry).deliveries+(geometry).deliveryCount*7≤loc.labels := by
    rw [deliveries,number,rowsEq,labs]
    have lower := a.writer_order.1
    exact write.rawEnd.trans (by omega)
  obtain ⟨memory,image,fits,headers,space,low,ord,row,rowEdges,physical⟩ :=
    HostScatter.chooser_columns (ar := a) N cell recv sizes room.labels run (finCongr count.symm) edges data.toEmbedding
      alphabet letters model dataEnd (by rw [cables]; exact write.rawStart.trans (by omega))
      (by rwa [cables,slots]) count slots.le labs offsets
  have ascending {m n : ℕ} (h : m=n) : (List.finRange n).map (finCongr h).symm=List.finRange m := by
    subst n
    simp
  have codes {m n : ℕ} (h : m=n) : (finCongr h).toEmbedding.trans Fin.valEmbedding=Fin.valEmbedding := by
    subst n
    rfl
  rw [ascending count.symm,codes count.symm] at physical
  let columns (l : NativeIntervals.Layout) := ∃ mem : Memory w, l.Image (readings mem) l.count (readings endMem) ∧
    l.Fits w (readings mem) ∧ l.Fields (readings mem) ∧ CableColumns a head l (readings mem) ∧
    (∀ x<a.publicBase, readings endMem x=published x) ∧
    ∃ (order : N.CrossingEdge cell ≃ Fin (Fintype.card (N.CrossingEdge cell)))
      (table : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin l.count),
      (∀ e,(table (order e)).val=(edgeID e.val).val) ∧ ∀ h : a.header.d^(a.n+1)=l.alphabet,
        PhysicalRows N cell l (readings mem) order table Fin.valEmbedding labels (productCode a.n a.header.d l.alphabet h)
  have actual : columns loc := ⟨memory,image,fits,headers,space,low,ord,row,
    fun e => (congrArg Fin.val (rowEdges e)).trans (aligned e), fun _ => physical⟩
  obtain ⟨mem,img,fit,hdr,room',low',order,table,slots,rows'⟩ := (congrArg columns fixed).mp actual
  have exactRows : ∀ e, table (order e)=edgeID e.val := fun e => Fin.ext (slots e)
  obtain rfl := (NativeDemands.cableOrder_eq_of_aligned N cell edgeID order table exactRows).symm
  exact ⟨mem,img,fit,hdr,room',low',table,exactRows,rows' rfl⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedPublishedHostPointers
section
/-! # Signed host pointers in the reached directory publication -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing BorderVNP.Cube Cube.Physical Cube.NativeIntervals LocalRow CubeArena CubeHeaderInstall
open TeamContraction.JointHeader VPVNP.BurstRAM FiniteEvaluator

variable {w R X : ℕ} {a : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {slotted : Memory w} {base : ℕ} {pub : Arg → Word w} {f : BroadcastFrame} {old : Fin 81 → Word w}
    {fresh gates outputs width off ell controls : ℕ} {G : List Bool} {claims : List (List Bool)}
    {pad : ℕ} {raw : Broadcast a.n a.header.d a.header.cap}
    (room : PinnedRawInput (ar := a) (D := D) (pp := pp) (lp := lp) (pub := pub) (slotted := slotted) (base := base)
      f old fresh gates outputs width off ell controls G claims pad raw R X)
include room

/-- All eight host operands in the reached signed RAM have their physical
addresses and native row widths. The bound for each bank comes from the
allocated arena and the signed packet widths in this same publication. -/
theorem PinnedRawInput.signed_host_pointers :
    CubeAllocation.HostPointers a (pub 0).val
      (readings (Packing.Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp))) := by
  intro k member value field
  have fits := room.arena
  obtain ⟨_,labels,group,pair,host,records,reserved,endRoom⟩ := a.writer_order
  have ordPower : a.ordinalBase+a.cables=a.powerBase := rfl
  have powerGroup := a.group_order.2.2.2.2.2.2.2.1
  have alpha : a.dataMean+a.alphabet=a.widthBase := rfl
  have widthOrd : a.widthBase≤a.ordinalBase := Nat.le_add_right ..
  have single := a.separated.2.1
  have vertex : a.vertexBase ≤ a.publicBase := Nat.le_add_right ..
  obtain ⟨dirWord,bankWord,selectorWord⟩ := room.signed_host_operands
  simp only [CubeAllocation.hostPointerFields,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [CubeArena.Layout.operand,Option.some.injEq] at field <;> subst value
  all_goals first | exact dirWord | exact bankWord | exact selectorWord |
    exact room.boot.arenaOperand a old fresh G.length gates outputs width off ell rfl (by omega)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedPublishedWeightImage
section
/-! # Actual group weights of the published signed network and canonical packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP BurstRAM TeamContraction ProcessorSlots PackedHistoryCircuit Packing RoutingOutputs Crossing
open CellAddresses CellAddressCircuit CellAddressPhysical Packing.Directory BorderVNP.Cube
open Cube.Physical Cube.MeanChoice Cube.LabelIndex
open TeamContraction.JointHeader CubeHeaderInstall LocalRow CubeArena Tally Physical.NativeAssignments
open private canonicalRead from OAI.Fused.W0039
open private actualMinimum from OAI.Fused.W0062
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
    (pub : Arg → Word w) (base origin gap : ℕ) (before mid : Memory w)

local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "pr" => privateLayout head origin a.cables a.cells dir.entries dir.description gap
local notation3 (prettyPrint := false) "tables" => bases origin a.cables a.cells dir.entries
local notation3 (prettyPrint := false) "pp" => ISA.placement (readings mid) (pr).raw
local notation3 (prettyPrint := false) "lp" => ISA.placement (readings mid) (tables).livePairs
local notation3 (prettyPrint := false) "rows" => dir.directory pp lp
local notation3 (prettyPrint := false) "published" => readings (ISA.publish mid head base rows)
local notation3 (prettyPrint := false) "geometry" => LabelIndex.layout head published
local notation3 (prettyPrint := false) "list" => NativeDemands.rows N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "recv" => NativeDemands.receiver N cell edgeID portID dir original live gap bounds

local notation3 (prettyPrint := false) "width₀" => fun i : Fin (list).length => list[i.val].width

include net ids wireFit hk wordFit positive liveWidth in
set_option maxRecDepth 4800 in
set_option maxHeartbeats 1200000 in
/-- The pinned signed route yields exactly the original network's packed
cell labels and the sum of its genuine delivered widths at each receiving
cell, on the native post-interval memory and the actual cube declaration. -/
theorem signed_published_weight_image {I : Type} [Fintype I] {sc : I → Fin a.cells} {sid : I ↪ ℕ} {sw : I → ℕ} {pins}
    (write : SlottedWriter a dir pp lp pins pub mid base sc sid sw)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings before))
    (placed : (pr).Image (readings before) dir.entries (readings mid)) (fit : (pr).Fits w (readings before))
    (hdr : Header head origin a.cables a.cells dir.entries (readings before))
    (scratch : base+7*dir.candidates ≤ origin) (originFits : origin<2^w)
    (teams : dir.teams≤2^w) (procs : dir.processors≤2^w) (fields : dir.fields≤2^w) (literal : dir.literal<2^w)
    (cells : a.cells≤2^w) (stride : a.cellStride≤2^w)
    {R : ℕ} (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (G : List Bool) (claims : List (List Bool)) (pad X : ℕ)
    (raw : Broadcast a.n a.header.d a.header.cap)
    (room : PinnedRawInput (ar := a) (D := dir) («pp» := pp) («lp» := lp) (pub := pub) (slotted := mid) (base := base)
      f old fresh gates outputs width off ell controls G claims pad raw R X)
    (z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg
      (ISA.publish mid head base rows)) (alphabet : 0<a.header.d) :
    let label := meanPackedLabel N cell recv width₀ (List.finRange a.cells) a.n a.header.d alphabet
    let owner := greedyOwner (blocks := a.header.blocks) (K := a.K) (h := a.h) R a.b a.s label recv width₀
    ∀ q : NativeAssignments.Routed (b := a.b) (s := a.s) owner,
      (show a.header.cap=declarationCap a.n a.header.d a.header.blocks a.b a.h a.s by rw [room.geometry]; rfl) ▸
        raw = broadcast a.b a.s q.1 →
      let decl := Scatter.Assignment.Routed.trueDeclaration a.b a.s q.1
      GroupWeights.PhysicalImage (weightLayout a head decl.1.val) (powerHeaderImage a f.dst (readings z.val.2.2))
        a.header.blocks a.b a.K a.h decl label recv width₀ := by
  intro label owner q spells decl
  obtain ⟨_,_,_,cross,delivery,traffic⟩ := signed_published_mean_rows a dir N cell aux siteID edgeID portID F x
    net ids wireFit hk wordFit positive original live liveWidth bounds pub base origin gap before mid
    write img placed fit hdr scratch originFits teams procs fields literal cells stride
  have cap : a.header.cap=declarationCap a.n a.header.d a.header.blocks a.b a.h a.s := by rw [room.geometry]; rfl
  let axis := Fin.ofNat (a.n+1) (readCode (a.n+1) raw.1)
  let decoded : LengthDeclaration a.n a.header.d := (axis,fun pair j => readCode (a.header.cap+1) (raw.2 pair j))
  have valid := (actualMinimum q.1 raw cap spells).1
  obtain ⟨word,counts⟩ := canonicalRead q.1 raw cap spells
  have axisEq : axis=chosen a.b a.s q.1 := Fin.ext ((Nat.mod_eq_of_lt valid.1).trans word)
  have same : decoded=decl := Prod.ext axisEq counts
  rw [←same]
  exact pinned_declaration_image a f old fresh gates outputs width off ell controls G claims pad raw R X room
    N cell recv width₀ alphabet traffic valid reg z

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPrivatePathRead
section
/-! # Reading a full mathematical cube path directly from physical private cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.Inherited Packing.Inherited.Placement Diagonal.CellEntries
open Scatter.Assignment
open private wire_ends supplied_at from OAI.Fused.W0041
open scoped Classical

variable {D ns ne np n d blocks b h K s : ℕ} {P Cell Team : Type} [Fintype P] [DecidableEq Cell]
    {bits' : P → ℕ} (N : Network D P bits') (cell : N.Site → Cell)
    (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (state : Site.Programs N)
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (bank : Ports bits')
    (q : Routed (b:=b) (s:=s) owners)

local notation3 "size" => placedSize N state

/-- The physical cube path obtained before checking any staging or
reports. It reads exactly the real within-cell cables and routed bits. -/
noncomputable def rawPath (raw : (c : Cell) → Fin (externalBase N cell c (placedSize N state)) → Bool) :
    Path N cell n d blocks b h K s :=
  (adaptivePathEquiv N cell n d blocks b h K s owners).symm
    (fun c => guessedWords N cell c edgeID (privateWires N cell size c (raw c)),q)

/-- The independent two endpoint words provided by one distributed
assignment at the selected public packed slots. -/
def routedEnds (direction : Bool) (i : LiveBit N cell) : Bool :=
  let z := (payloadEquiv (D:=D) q.1).symm (lookup q.2)
  readEnd z.1 z.2.1 direction (slot i)

/-- The actual per-cell logical supply vector in sorted physical ordinal
order, including its independent source and destination ends. -/
noncomputable def pathSupply (c : Cell) : Fin (suppliedSize N cell c) → Bool :=
  endSupply N cell c edgeID portID bank (routedEnds N cell owners slot q)

/-- Every private or supplied cable digit in the candidate cell is the
corresponding factor input of the decoded full path, even when two
different ends of an opened wire carry different bits. -/
theorem localWire_path (raw : (c : Cell) → Fin (externalBase N cell c (placedSize N state)) → Bool)
    (c : Cell) (v : {v : N.Site // cell v=c}) :
    localWire N cell edgeID portID owners (pathSupply N cell edgeID portID owners slot bank) q c
      (privateWires N cell size c (raw c)) v = pathEdges slot (rawPath N cell edgeID state owners q raw) v.val := by
  let old := fun v : N.Site => (state v).program
  let g := fun c => privateWires N cell size c (raw c)
  let prior : RawWork N cell old := fun c => Fin.append (g c) (fun _ => false)
  have prefixEq (c : Cell) : privateWires N cell (fun v => (old v).work) c (prior c) = g c := by
    funext i
    exact Fin.append_left _ _ i
  have interior : insideOfRaw N cell edgeID old prior = fun c => guessedWords N cell c edgeID (g c) := by
    funext c
    exact congrArg (guessedWords N cell c edgeID) (prefixEq c)
  funext e j
  have hw := wire_ends N cell c edgeID portID old bank (routedEnds N cell owners slot q) prior v e j
  change (wire N cell c edgeID portID v e j).elim (privateWires N cell (fun u => (old u).work) c (prior c))
      (pathSupply N cell edgeID portID owners slot bank q c) =
    siteWord N cell v.val e (insideOfRaw N cell edgeID old prior) (routedEnds N cell owners slot q) j at hw
  rw [prefixEq,interior] at hw
  exact hw

/-- Every supplied exterior bit of this site's sparse table agrees with
the separately delivered free-group word used in the tagged expansion. -/
theorem localPort_path (c : Cell) (v : {v : N.Site // cell v=c}) :
    localPort N cell edgeID portID owners (pathSupply N cell edgeID portID owners slot bank) q c v =
      fun (p : Attached N v.val) => bank p.val := by
  funext p j
  exact supplied_at N cell c edgeID portID bank (routedEnds N cell owners slot q)
    (.inr ⟨p.val,(congrArg cell p.property).trans v.property⟩) j

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPrivateCoreEquiv
section
/-! # Recovering one fully tagged mathematical assignment from the checked private banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs Diagonal.CellEntries
open scoped Classical

variable {D ns ne np n d blocks b h K s : ℕ} {P Cell J Param Gadget Team : Type} [Fintype P] [Fintype Cell]
    [DecidableEq Cell] {bits' : P → ℕ} (N : Network D P bits') (cell : N.Site → Cell)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (state : Site.Programs N)
    (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (birthWidth : ∀ j, (state (host j)).birth.work = mult j*(slabs j).stride)
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (bank : Ports bits')
    (number : Gadget ↪ ℕ) (tags : BottomChoices slabs mult → N.Tables (Entry Param Gadget))
    (model : ∀ z, TagModels N edgeID portID state (tags z) number (carryPred host (birthPredicate slabs mult z)))

local notation3 "size" => placedSize N state
local notation3 "supply" => pathSupply N cell edgeID portID owners slot bank
local notation3 "whereAt" => (fun (_ : Routed (b:=b) (s:=s) owners) j => retainedLocation N state host slabs mult birthWidth j)
local notation3 "expected" => taggedExpected N cell edgeID portID state host slabs mult owners supply number tags model
local notation3 "extract" => extractBottom N cell siteID size owners slabs mult whereAt
local notation3 "Bank" => (c : Cell) → Fin (externalBase N cell c size) → Bool
local notation3 "full" => taggedCellsEquiv N cell siteID edgeID portID state host slabs mult birthWidth owners supply number tags model

/-- The physical prefix supplied both endpoint zero pins and a successful
original site table with its uniquely completed staging bank in every cell. -/
def CorePassed (q : Routed (b:=b) (s:=s) owners) (raw : (c : Cell) → Fin (externalBase N cell c (placedSize N state)) → Bool) :
    Prop :=
  let z := extract q raw
  let g := fun c => privateWires N cell size c (raw c)
  Path.Pins N cell slot (rawPath N cell edgeID state owners q raw) ∧
    ∀ c (v : {v : N.Site // cell v=c}), (tags z) v.val (localWire N cell edgeID portID owners supply q c (g c) v)
      (localPort N cell edgeID portID owners supply q c v) ≠ 0 ∧
      siteWords N cell c siteID size (privateStaging N cell size c (raw c)) v = expected z q c (g c) v

local notation3 "passes" => CorePassed N cell siteID edgeID portID state host slabs mult birthWidth owners slot bank number tags model

variable (pos : Packet n d blocks → TableEntry n b h K s → Gadget)

/-- The physical predicate splits into its stage-image condition and
the very tag guard used in the polynomial expansion. -/
theorem corePassed_iff (q : Routed (b:=b) (s:=s) owners) (raw : Bank) :
    passes q raw ↔
      (∀ c, siteWords N cell c siteID size (privateStaging N cell size c (raw c)) =
        expected (extract q raw) q c (privateWires N cell size c (raw c))) ∧
      pathTag N cell slot (tags (extract q raw)) bank pos (rawPath N cell edgeID state owners q raw) ≠ 0 := by
  let z := extract q raw
  let path := rawPath N cell edgeID state owners q raw
  rw [pathTag_nonzero_iff]
  constructor
  · rintro ⟨pad,good⟩
    refine ⟨fun c => funext fun v => (good c v).2,pad,?_⟩
    intro v
    have live := (good (cell v) ⟨v,rfl⟩).1
    rw [localWire_path,localPort_path] at live
    exact live
  · rintro ⟨staging,pad,alive⟩
    refine ⟨pad,fun c v => ⟨?_,congrFun (staging c) v⟩⟩
    rw [localWire_path,localPort_path]
    exact alive v.val

/-- Every true physical core with all pads, cells and staged words checked
has exactly one bottom witness and one passing cube path, and conversely.
No field evaluation or total-count hypothesis is used by this bijection. -/
noncomputable def coreEquiv :
    {a : Routed (b:=b) (s:=s) owners × Bank // passes a.1 a.2} ≃
      (Σ z : BottomChoices slabs mult, {p : Path N cell n d blocks b h K s // pathTag N cell slot (tags z) bank pos p ≠ 0}) := by
  let Native := CheckedCells N cell siteID size owners expected extract
  let good := fun p : BottomChoices slabs mult × Path N cell n d blocks b h K s =>
    pathTag N cell slot (tags p.1) bank pos p.2 ≠ 0
  let e : {a : Routed (b:=b) (s:=s) owners × Bank // passes a.1 a.2} ≃ {u : Native // good (full u)} :=
    { toFun a := by
        have ok := (corePassed_iff N cell siteID edgeID portID state host slabs mult birthWidth owners slot bank number tags
          model pos a.val.1 a.val.2).mp a.property
        exact ⟨⟨a.val.1,a.val.2,ok.1⟩,ok.2⟩
      invFun u := ⟨(u.val.1,u.val.2.val),(corePassed_iff N cell siteID edgeID portID state host slabs mult birthWidth
        owners slot bank number tags model pos u.val.1 u.val.2.val).mpr ⟨u.val.2.property,u.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let rest : {p // good p} ≃ (Σ z : BottomChoices slabs mult, {p : Path N cell n d blocks b h K s //
      pathTag N cell slot (tags z) bank pos p ≠ 0}) :=
    ⟨fun p => ⟨p.val.1,p.val.2,p.property⟩,fun p => ⟨(p.1,p.2.val),p.2.property⟩,fun _ => rfl,fun _ => rfl⟩
  exact (e.trans (Equiv.subtypeEquivOfSubtype (p:=good) full)).trans rest

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRegisteredRoutedEnds
section
/-! # Recovering both routed endpoints at the original receiving team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.Inherited Packing.Inherited.Placement Diagonal.CellEntries

variable {n d blocks K h b s : ℕ} {Team : Type}
    {registered resident : (Packet n d blocks → Selector n K h) → Fin d → Team}

/-- The entire returned route, including every assigned word, indexed by the equal registered owner. -/
def Routed.atRegisteredOwner (physical : Routed (b:=b) (s:=s) resident) (names : registered=resident) :
    Routed (b:=b) (s:=s) registered := by
  cases names
  exact physical

/-- The heterogeneously equal physical return recovers the submitted route at its original type. -/
theorem Routed.atRegisteredOwner_eq (physical : Routed (b:=b) (s:=s) resident)
    (names : registered=resident) {original : Routed (b:=b) (s:=s) registered} (same : HEq physical original) :
    physical.atRegisteredOwner names=original := by
  cases names
  exact eq_of_heq same

/-- Both endpoint words at every live bit agree after changing the owner index of the original route. -/
theorem Routed.ends_atRegisteredOwner {D : ℕ} {P Cell : Type}
    {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Cell)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (physical : Routed (b:=b) (s:=s) resident) (names : registered=resident) :
    routedEnds N cell registered slot (physical.atRegisteredOwner names)=routedEnds N cell resident slot physical := by
  cases names
  rfl

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSourceOwnedLookup
section
/-! # Reading the selected gadget deck at the actual source-owned return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.Inherited Packing.Inherited.Placement
open Scatter.Assignment Diagonal.CellEntries
open scoped Classical

variable {D ne n d blocks b h K s : ℕ} {P Cell Team : Type} [Fintype P] [DecidableEq Cell]
  {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Cell) (edge : N.Edge ↪ Fin ne)
  (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
  (q : Routed (b:=b) (s:=s) owners)

omit [DecidableEq Cell] in
/-- The three physical payload arrays of the recovered path are exactly the
ones installed by the routed tape, at both native base addresses. -/
theorem rawPath_banks (bank : (c : Cell) → Fin (externalBase N cell c (placedSize N state)) → Bool)
    (packet single : ℕ) :
    NativeLedger.pathBanks (rawPath N cell edge state owners q bank) packet single =
      bankData q.2 packet single := rfl

end Cube.Physical.NativeAssignments

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Scatter Scatter.Assignment SignedPrep TeamRows Tally
open DiagonalTallyPacketEmit CellMacro.Generator JointHeader ProcessorSlots SignedTaskArena FiniteEvaluator
open private recover_decoded from OAI.Fused.W0031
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

private theorem declared_shared_image
    (v : NativeAssignments.Routed (b:=sa.cube.b) (s:=sa.cube.s) owners)
    (D : LengthDeclaration sa.cube.n sa.cube.header.d)
    (h : Routed.trueDeclaration sa.cube.b sa.cube.s v.1 = D) :
    let a : DeclaredShared sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.K sa.cube.s D :=
      h ▸ Routed.physicalShared owners v
    sharedWords D a=(Routed.encode owners v).shared ∧ a.1.val=v.1 := by
  subst D
  exact ⟨(Routed.encode_shared owners v).symm,rfl⟩

/-- Decode the public selector once and recover this very original assignment
from the replayed writer and its installed ownership scan. -/
theorem PreparationFrame.replay_observed_owned
    (template : Frame) (slots : ℕ) {teams : Fin (R+1) → TeamHistory w}
    (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner F.origin F.stride
      teams (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u)))
    (writer : SharedWriters f F.rows (F.source z.1)) (rows : f.receivedRows F.rows F.group=(raw).val)
    (handoff : OwnedHandoff f F.rows (F.source z.1) sa.cube decl F.group template sa.id slots family)
    (groupMap : F.group = owners q.val.val.1)
    : ObservedOwned sa.cube decl F.group family owners (f.receivedRows F.rows F.group) q.val.val := by
  have observed : ∃ path, ObservedOwned sa.cube decl F.group family owners (f.receivedRows F.rows F.group) path := by
    let q₀ := q.val.val
    have declEq : Routed.trueDeclaration sa.cube.b sa.cube.s q₀.1 = decl := q.val.property
    let transported : DeclaredShared sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.K sa.cube.s decl :=
      declEq ▸ Routed.physicalShared owners q₀
    have restored := declared_shared_image sa q₀ decl declEq
    exact (recover_decoded sa.cube decl F.group family owners writer (F.frame z.1) handoff transported
      (restored.1.trans rows.symm) (groupMap.trans (congrArg owners restored.2.symm))).exists
  let seen (v : Symbols sa.cube.header.d → List Bool) := ∃ a, ObservedOwned sa.cube decl F.group family owners v a
  have exactReceipt := (B raw).observedReceipt physical ((congrArg seen rows).mp observed)
  simp only [Equiv.apply_symm_apply] at exactReceipt
  have actual : ObservedOwned sa.cube decl F.group family owners (f.receivedRows F.rows F.group) q.val.val :=
    (congrArg (fun v => ObservedOwned sa.cube decl F.group family owners v q.val.val) rows).mpr exactReceipt
  exact actual

/-- The live register bank and memory in the reconstructed ownership segment
carry the gadget IDs of the declared route, for arbitrary original report
guesses. The owner and packet lookups use the same routing witness. -/
theorem PreparationFrame.sourceEquiv_owned_lookup
    (template : Frame) (slots : ℕ) {teams : Fin (R+1) → TeamHistory w}
    (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner F.origin F.stride
      teams (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u)))
    (writer : SharedWriters f F.rows (F.source z.1)) (rows : f.receivedRows F.rows F.group=(raw).val)
    (handoff : OwnedHandoff f F.rows (F.source z.1) sa.cube decl F.group template sa.id slots family)
    (groupMap : F.group = owners q.val.val.1)
    (u : Fin (R+1)) (demand : ℕ)
    (ptr : LookupPointers
      (sa.lookupFrame (CubeVisits.teamList (data).axis sa.cube.header.blocks numbering u.val).length)
      sa.after.ids (readings (pub z.1 u) 0) (F.source z.1 u))
    (room : sa.after.packed ≤ 2^w)
    (capacity : (CubeVisits.teamList (data).axis sa.cube.header.blocks numbering u.val).length ≤
      sa.p.report.vertices)
    (width : argumentWidth sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s ≤ sa.p.report.cubeWidth) :
    CubePacket.WordPrepared (gadgetLookup sa (pub full.1 u) numbering u.val demand data)
      sa.id (pub full.1 u) (visited u).owned.val.2.2 := by
  have actual := F.replay_observed_owned sa fixed S B q template slots f writer rows handoff groupMap
  have deck := writer.returned_gadget_lookup sa (F.frame z.1) handoff actual u demand ptr room capacity width
  have same := F.sourceEquiv_owned_history fixed S B agree q reports
  let good (a : TeamRows.Returns (Fin (R+1)) sa.cube w) :=
    CubePacket.WordPrepared (gadgetLookup sa (a.pub u) numbering u.val demand data) sa.id (a.pub u) (a.output u)
  exact Eq.mpr (congrArg good same) deck

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPretypedFundedInputs
section
/-! Elaborate original packet data that already has a type before passing it
to the ordinary funded input compiler. The compiled program and its implicit
indices still come from the original native operand implementation. -/

namespace OAI
namespace Computability
namespace BorderVNP

open Lean Meta Elab Term

namespace Diagonal.FundedNativeInputs

open private fromEvidence fill from OAI.Fused.W0108

private def physicalInputs :=
  #[`repNet,`routingImage,`limit,`image,`rows,`scheduled,`observed₀,`writer,`keep]

/-- These expressions name existing data. Dependent introductions and holes
still need the original elaborator's expected type. -/
private partial def hasIndependentType (term : Syntax) : TermElabM Bool := do
  if term.isOfKind ``Lean.Parser.Term.paren then return ← hasIndependentType term[1]
  if term.isOfKind ``Lean.Parser.Term.proj then return ← hasIndependentType term[0]
  if term.isIdent then
    let name := term.getId
    let ctx ← getLCtx
    return (ctx.findFromUserName? name).isSome || (ctx.findFromUserName? name.getRoot).isSome
  if term.isOfKind ``Lean.Parser.Term.app then
    let fn := term[0]
    let name := fn.getId.eraseMacroScopes
    if fn.isIdent && #[`readings,`RoutingISA.readings,``RoutingISA.readings].contains name &&
        term[1].getArgs.size == 1 then
      return ← hasIndependentType term[1][0]
    return false
  return #["issuedNetworkField%","capturedReportWidth%","issuedOpenBits%","issuedOpenHeader%"].contains
    term[0].getAtomVal

/-- Store the written positional arguments under their original parameter names.
Only the explicit parameters consumed by the original call appear here. -/
private def namePositions (head : Expr) (given : NameMap Syntax) (positions : Array Syntax) :
    TermElabM (NameMap Syntax) := do
  forallTelescopeReducing (← inferType head) fun binders _ => do
    let mut named := given
    let mut index := 0
    let mut seen : NameSet := {}
    for b in binders do
      let decl ← b.fvarId!.getDecl
      let key := decl.userName
      if named.contains key && seen.contains key then throwError "ambiguous physical parameter {key}"
      seen := seen.insert key
      if decl.binderInfo.isExplicit && !named.contains key then
        let some term := positions[index]? | throwError "missing original positional operand {key}"
        named := named.insert key term
        index := index+1
    unless index == positions.size do throwError "unused positional operands for original source"
    return named

/-- Return the original nine data terms and every additional typed field which
can be obtained directly from the written expression. -/
private def recordedInputs (named : NameMap Syntax) : TermElabM (NameMap Expr) := do
  let mut typed := {}
  for key in physicalInputs do
    let some term := named.find? key | throwError "missing the original {key}"
    typed := typed.insert key (← elabTerm term none)
  for (key,term) in named.toList do
    if !typed.contains key && (← hasIndependentType term) then
      let state ← saveState
      try
        let value ← withoutErrToSorry <| elabTerm term none
        synthesizeSyntheticMVarsNoPostponing
        let value ← instantiateMVars value
        if value.hasMVar || value.hasSorry then state.restore
        else typed := typed.insert key value
      catch _ => state.restore
  return typed

/-- Assemble the original native reader using its recorded operand types.
Explicitly dependent terms are elaborated at the reader's expected types. -/
elab "originalFundedTypedInputs% " call:term:max : term => do
  let mut app := call.raw
  while app.isOfKind ``Lean.Parser.Term.paren do app := app[1]
  unless app.isOfKind ``Lean.Parser.Term.app do throwErrorAt call "expected an original funded reader application"
  let head ← elabTerm app[0] none
  let mut named : NameMap Syntax := {}
  let mut pos := #[]
  for term in app[1].getArgs do
    if term.isOfKind ``Lean.Parser.Term.namedArgument then
      let key := term[1].getId.eraseMacroScopes
      if named.contains key then throwErrorAt term "repeated funded reader input {key}"
      named := named.insert key term[3]
    else pos := pos.push term
  named ← namePositions head named pos
  let typed ← recordedInputs named
  let hidden ← fromEvidence typed
  fill head (← inferType head) named typed [] hidden

end Diagonal.FundedNativeInputs

end BorderVNP
end Computability
end OAI
end
