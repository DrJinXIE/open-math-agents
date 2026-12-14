-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0077
import OAI.Fused.W0073
import OAI.Fused.W0075
import OAI.Fused.W0042
import OAI.Fused.B0341
import OAI.Fused.W0015
import OAI.Fused.W0079
import OAI.Fused.W0064b
import OAI.Fused.W0087
import OAI.Fused.W0081
import OAI.Fused.W0055
import OAI.Fused.W0035
import OAI.Fused.W0029
import OAI.Fused.W0068
import OAI.Fused.W0084
import OAI.Fused.W0067a
import OAI.Fused.W0080
import OAI.Fused.B0332
import OAI.Fused.W0065
import OAI.Fused.W0083
import OAI.Fused.W0074

-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeReaderOwned
section
/-! # Retained reader fields on the genuine pin, schedule and cube-owned returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP.BurstRAM RoutingISA RoutingISA.CompactMachine RoutingISA.Evaluator RoutingISA.Pins CellMacro.Generator
open scoped Classical

variable {R r t d link inner n w : ℕ} {Edge : Type} {gen : Fragment IO}
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w}
    {regs : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    {live : Fin d → Bool} {ext : Exterior R r link → Bool} {u : Fin (R+1)}
    (B : BootedPinStart gen G pub regs args live ext u)

/-- The actual pin choice changes precisely the two input arrays. The startup
control and advice words still contain the snapshot of the copied packet. -/
theorem BootedPinStart.readerAtPin (A : StartupArena) (entries count : ℕ)
    (old : entries*w ≤ A.copied) (row : (args u).ibase=A.ibase) (col : (args u).hbase=A.hbase)
    (bits : Fin (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase).guessWidth → Bool) :
    ReaderKept A entries count B.memory (B.pins bits).val.2.2 (B.pins bits).val.2.2 := by
  rw [(B.outputs bits).2.2.2.2]
  exact ReaderKept.of_prepared A _ (extendGuess bits) B.memory entries count old row col

/-- The geometry profile may have been decoded by a separately enumerated
public run. Its real deterministic boot has the same memory as the pin
dictionary's boot, so its preserved low addresses refer to the actual chosen
pin on this positive execution. -/
theorem BootedPinStart.readerAfterProfile (A : StartupArena) (entries count : ℕ)
    (packet : entries*w ≤ A.copied) (index : count ≤ A.count)
    (row : (args u).ibase=A.ibase) (col : (args u).hbase=A.hbase)
    (bits : Fin (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase).guessWidth → Bool)
    (out saved : Memory w) (bank : Bank w) (trace : List (TeamRAM.Event w))
    (boot : Runs (pub u) (TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)) JointHeader.bootHeader
      (regs u) (processorMemory (G.processorFields u live ext (args u).ibase (args u).hbase (args u).starbase) w)
      trace bank saved)
    (image : let L := G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
      ∀ i<A.next, out i=Pins.preparedMemory L (Pins.extendGuess bits) saved L.count i) :
    ReaderKept A entries count B.memory (B.pins bits).val.2.2 out := by
  have same := (B.boot.unique_of_deterministic (by decide) boot).2.2
  apply (B.readerAtPin A entries count packet row col bits).advance
  intro i hi
  rw [(B.outputs bits).2.2.2.2,same]
  exact image i (hi.below packet index)

open SignedTaskArena

/-- The real packet boot initializes the header seed for this physical team.
The actual combined extension may contain all geometry, routing, cube and
task controls; the subtotal reader uses their specified address range. -/
theorem BootedPinStart.taskHeader (l : SignedTaskArena.Layout) (A : StartupArena)
    {reserve axes groups cap width : ℕ} (fields : JointHeader.PositiveFields reserve axes groups cap l.cube.teams l.dim width)
    (ref : ReferencePacket w d) (old : Fin 81 → Word w) (D : Packing.Directory.Layout)
    (origin edges cells fresh profile gates outputs geomWidth off ell : ℕ)
    (literal : ref.extension=PackedHistoryCircuit.signedProfileExtension l old D origin edges cells
      (rawAddress A reserve axes groups cap) u.val width fresh profile gates outputs geomWidth off ell)
    (boot : JointHeader.BootHeaderState (G.processorFields u live ext (args u).ibase (args u).hbase (args u).starbase)
      (G.transferFrame u (args u).header (args u).dst) (args u).advice ref (pub u) fields.bits B.out B.memory)
    (dst : (args u).dst=A.broadcastBase) (size : A.header=JointHeader.PositiveFields.width
      reserve axes groups cap l.cube.teams l.dim width)
    (side : l.cube.teams=R+1) (placement : A.next ≤ l.cube.header.header)
    {gateInputs guessed circuit : ℕ} (room : l.endAddress w gateInputs guessed circuit<2^w)
    (teamFit : R+1<2^w) (widthFit : width≤w) (wpos : 0<w) :
    HeaderSeed l fields (pub u) (rawAddress A reserve axes groups cap) u.val B.memory := by
  obtain ⟨_,_,_,_,dimFit,localFit,rawFit⟩ := finishSeedRoom l A size placement room
  apply headerSeed_boot l fields (pub u) (rawAddress A reserve axes groups cap) u.val old D origin edges cells
    fresh profile gates outputs geomWidth off ell _ literal boot dimFit localFit rawFit (by simpa only [side] using teamFit)
    (by simpa only [side] using u.isLt) widthFit wpos
  change A.broadcastBase+1+reserve+Cube.DeclarationBits.length axes groups cap =
    (args u).dst+1+reserve+Cube.DeclarationBits.length axes groups cap
  rw [dst]

/-- The chosen physical profile also retains the arbitrary subtotal
broadcast and its descriptor fields. This holds before any team checks
its own claimed row. -/
theorem BootedPinStart.headerAfterProfile (l : SignedTaskArena.Layout) (A : StartupArena)
    {reserve axes groups cap width : ℕ} (fields : JointHeader.PositiveFields reserve axes groups cap l.cube.teams l.dim width)
    (row : (args u).ibase=A.ibase) (col : (args u).hbase=A.hbase) (frame : (pub u 0).val=A.frame)
    (size : A.header=JointHeader.PositiveFields.width reserve axes groups cap l.cube.teams l.dim width)
    (bits : Fin (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase).guessWidth → Bool)
    (out saved : Memory w) (bank : Bank w) (trace : List (TeamRAM.Event w))
    (boot : Runs (pub u) (TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)) JointHeader.bootHeader
      (regs u) (processorMemory (G.processorFields u live ext (args u).ibase (args u).hbase (args u).starbase) w)
      trace bank saved)
    (image : let L := G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
      ∀ i<A.next, out i=Pins.preparedMemory L (Pins.extendGuess bits) saved L.count i)
    (initial : HeaderSeed l fields (pub u) (rawAddress A reserve axes groups cap) u.val B.memory) :
    HeaderSeed l fields (pub u) (rawAddress A reserve axes groups cap) u.val out := by
  let L := G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
  have pinSeed := HeaderSeed.afterPins l A fields (pins := L) (Pins.extendGuess bits) initial frame row col size
  apply pinSeed.transfer
  intro x hx
  have low := seedRead_before_pins l A size (frame ▸ hx)
  have top := (rawAddress_room l A size).2.2
  have same := (B.boot.unique_of_deterministic (by decide) boot).2.2
  rw [same]
  exact image x (low.trans_le top)

end TeamContraction.ProcessorSlots

namespace RoutingISA

open VPVNP.BurstRAM Evaluator TeamContraction TeamContraction.ProcessorSlots BorderVNP.Cube
open BorderVNP.Cube.Physical Transmission

variable {w entries count : ℕ} {A : StartupArena} {boot pinMem : Memory w}

/-- The seven-column delivery publisher shares its actual base with the
end of the boot storage. It changes an ordinary control at field nine.
The selected reader controls and both pin banks lie outside those writes. -/
theorem ReaderKept.directoryPublished {origin edges cells descriptions desc gap : ℕ}
    {before placed : Memory w} (packed : ReaderKept A entries count boot pinMem before)
    (rows : List Packing.Directory.Row)
    (image : (Packing.RoutingOutputs.privateLayout A.frame origin edges cells descriptions desc gap).Image
      (readings before) descriptions (readings placed)) (room : A.next ≤ origin)
    (packet : entries*w ≤ A.copied) (index : count ≤ A.count) :
    ReaderKept A entries count boot pinMem (Packing.Directory.ISA.publish placed A.frame A.next rows) := by
  apply packed.advance
  intro k hk
  exact PackedHistoryCircuit.directoryPublished_low rows image room k (hk.below packet index)
    (hk.ne_field (k:=9) (by decide) (by decide))

/-- Read the actual data-writer output. All low reader fields survive its
published rows and count, even when the report that follows will be rejected. -/
theorem ReaderKept.sharedInput {R : ℕ} (ar : CubeArena.Layout) {D : Packing.Directory.Layout}
    {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration ar.n ar.header.d}
    {group : Fin ar.header.d → Fin (R+1)} {pins : Pins.Layout} {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {s t : Bank w} {m mt : Memory w} {es}
    (H : WriterHistory ar.n (Tally.selectorWidth ar.n ar.K ar.h) pub mac s m es t mt)
    (cert : ReturnedWriters ar D pp lp owner decl group pins H)
    (keep : ReaderKept A entries count boot pinMem m) (frame : (pub 0).val=A.frame)
    (position : A.next ≤ ar.header.header) (packet : entries*w ≤ A.copied) (index : count ≤ A.count) :
    ReaderKept A entries count boot pinMem H.sharedInput := by
  apply keep.advance
  intro x hx
  have primary := (hx.below packet index).trans_le position
  have ne : x ≠ (pub 0).val+13 := frame ▸ hx.ne_field (by decide) (by decide)
  have data : x < (DataWriter.layout (readings pub) (readings H.dataInput)).output :=
    cert.emission.demand.records ▸ primary.trans_le (secondary_le_records ar)
  rw [H.dataImage cert.emission.demand.ready,DataWriter.publish,Function.update_of_ne ne,
    Packing.Directory.ISA.putWords_outside _ _ _ _ (.inl data)]
  exact cert.low x primary

/-- From the physical private placement to the writer whose submitted rows
are checked across the teams. The same pin and geometry snapshot survives
both native publications. -/
theorem ReaderKept.atSharedWriter {R origin edgeCap cellCap descriptions desc gap : ℕ}
    (ar : CubeArena.Layout) {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)}
    {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)} {pins : Pins.Layout}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s t : Bank w} {geometry placed mt : Memory w} {es}
    (directory : List Packing.Directory.Row)
    (output : (Packing.RoutingOutputs.privateLayout A.frame origin edgeCap cellCap descriptions desc gap).Image
      (readings geometry) descriptions (readings placed))
    (H : WriterHistory ar.n (Tally.selectorWidth ar.n ar.K ar.h) pub mac s
      (Packing.Directory.ISA.publish placed A.frame A.next directory) es t mt)
    (writer : ReturnedWriters ar D pp lp owner decl group pins H)
    (source : ReaderKept A entries count boot pinMem geometry) (frame : (pub 0).val=A.frame)
    (room : A.next ≤ origin) (position : A.next ≤ ar.header.header)
    (packet : entries*w ≤ A.copied) (index : count ≤ A.count) :
    ReaderKept A entries count boot pinMem H.sharedInput :=
  (source.directoryPublished directory output room packet index).sharedInput ar H writer frame position packet index

/-- The same public placement carries the copied subtotal array, wire
dimensions and descriptor pointers into the real scheduler; the single
changed frame word is the delivery count. -/
theorem SignedTaskArena.HeaderSeed.directoryPublished {w reserve axes groups cap width team : ℕ}
    {pub : Arg → Word w} {a : SignedTaskArena.Layout} {A : StartupArena}
    (p : TeamContraction.JointHeader.PositiveFields reserve axes groups cap a.cube.teams a.dim width)
    {origin edgeCap cellCap descriptions desc gap : ℕ} {before placed : Memory w}
    (seed : SignedTaskArena.HeaderSeed a p pub (SignedTaskArena.rawAddress A reserve axes groups cap) team before)
    (frame : (pub 0).val=A.frame) (size : A.header=TeamContraction.JointHeader.PositiveFields.width
      reserve axes groups cap a.cube.teams a.dim width)
    (directory : List Packing.Directory.Row)
    (output : (Packing.RoutingOutputs.privateLayout A.frame origin edgeCap cellCap descriptions desc gap).Image
      (readings before) descriptions (readings placed)) (room : A.next ≤ origin) :
    SignedTaskArena.HeaderSeed a p pub (SignedTaskArena.rawAddress A reserve axes groups cap) team
      (Packing.Directory.ISA.publish placed A.frame A.next directory) := by
  apply seed.transfer
  intro x hx
  rw [frame] at hx
  obtain ⟨low,_,upper⟩ := SignedTaskArena.rawAddress_room a A size
  exact PackedHistoryCircuit.directoryPublished_low directory output room x
    ((SignedTaskArena.seedRead_before_pins a A size hx).trans_le upper)
    (SignedTaskArena.headerSeedRead_other hx low (j:=9) (by decide) (by decide))

end RoutingISA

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
    {F : TeamRows.Returns (Fin (R+1)) sa.cube w}
    {owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks → Selector sa.cube.n sa.cube.K sa.cube.h) →
      Fin sa.cube.header.d → Fin (R+1)} {template : Frame} {rows : ℕ}

/-- A joint routing receipt from the same exterior, followed by the actual
owned traversal, transports the complete reader snapshot into its returning RAM. -/
theorem SharedWriters.returned_reader (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) sa.cube.header.blocks sa.cube.K sa.cube.h decl group)
    (handoff : OwnedHandoff f g src sa.cube decl group template sa.id rows F)
    {q : NativeAssignments.Routed (b := sa.cube.b) (s := sa.cube.s) owners}
    (receipt : ObservedOwned sa.cube decl group F owners (f.receivedRows g group) q)
    {A : StartupArena} {entries count : ℕ} {boot pinMem : Memory w}
    (u : Fin (R+1)) (prior : Memory w) (source : src u=readings prior)
    (keep : ReaderKept A entries count boot pinMem prior) (frame : (F.pub u 0).val=A.frame)
    (position : A.next ≤ sa.cube.header.header) (packet : entries*w ≤ A.copied) (index : count ≤ A.count) :
    ReaderKept A entries count boot pinMem (F.output u) := by
  apply keep.advance
  intro x hx
  have low := (hx.below packet index).trans_le position
  exact Fin.ext ((writer.returned_header_word sa symbols handoff receipt u x low
    (frame ▸ hx.ne_field (k := 13) (by decide) (by decide))
    (frame ▸ hx.ne_field (k := 46) (by decide) (by decide))).trans (congrFun source x))

open CellMacro.Generator RoutingISA.CompactMachine RoutingISA.Evaluator RoutingISA.Pins JointHeader SignedTaskArena

/-- Starting at one actual substituted pin, the physical profile, private
placement, two public row writers, common routing and owned traversals
preserve both the copied receipt inputs. The same geometry memory and
returned writer supply both conclusions on this execution. -/
theorem SharedWriters.boot_to_owned {gen : Fragment IO} (args : Fin (R+1) → UnitAddresses)
    (reg : Fin (R+1) → Bank w) (u : Fin (R+1))
    (B : BootedPinStart gen G F.pub reg args pin ext u)
    {res side blocks hdrCap digits : ℕ} (A : StartupArena)
    (p : PositiveFields res side blocks hdrCap sa.cube.teams sa.dim digits)
    (sub : Fin (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase).guessWidth → Bool)
    {entries indices : ℕ} (packet : entries*w ≤ A.copied) (index : indices ≤ A.count)
    (posI : (args u).ibase=A.ibase) (posH : (args u).hbase=A.hbase) (frame : (F.pub u 0).val=A.frame)
    (size : A.header=PositiveFields.width res side blocks hdrCap sa.cube.teams sa.dim digits)
    (seed : HeaderSeed sa p (F.pub u) (rawAddress A res side blocks hdrCap) u.val B.memory)
    (out saved : Memory w) (bank : Bank w) (trace : List (TeamRAM.Event w))
    (boot : Runs (F.pub u) (TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)) bootHeader
      (reg u) (processorMemory (G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase) w) trace bank saved)
    (image : let L₀ := G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
      ∀ j<A.next,out j=Pins.preparedMemory L₀ (Pins.extendGuess sub) saved L₀.count j)
    {dest edgeCap cellCap desc gap : ℕ} (directory : List Packing.Directory.Row) (placed : Memory w)
    (placement : (Packing.RoutingOutputs.privateLayout A.frame dest edgeCap cellCap D.entries desc gap).Image
      (readings out) D.entries (readings placed)) (placedAbove : A.next ≤ dest)
    {mac : TeamOpcode.Macros w 8} {s z : Bank w} {after : Memory w} {es}
    (schedule : WriterHistory sa.cube.n (Tally.selectorWidth sa.cube.n sa.cube.K sa.cube.h) (F.pub u) mac s
      (Packing.Directory.ISA.publish placed A.frame A.next directory) es z after)
    (schedOutput : ReturnedWriters sa.cube D pp lp owner decl group (pins u) schedule)
    (readerBase : A.next ≤ sa.cube.header.header) (source : src u=readings schedule.sharedInput)
    (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) sa.cube.header.blocks sa.cube.K sa.cube.h decl group)
    (handoff : OwnedHandoff f g src sa.cube decl group template sa.id rows F)
    {q : NativeAssignments.Routed (b := sa.cube.b) (s := sa.cube.s) owners}
    (receipt : ObservedOwned sa.cube decl group F owners (f.receivedRows g group) q) :
    ReaderKept A entries indices B.memory (B.pins sub).val.2.2 (F.output u) ∧
      HeaderSeed sa p (F.pub u) (rawAddress A res side blocks hdrCap) u.val (F.output u) := by
  have initialReader := B.readerAfterProfile A entries indices packet index posI posH sub out saved bank trace boot image
  have initialHeader := B.headerAfterProfile sa A p posI posH frame size sub out saved bank trace boot image seed
  have reader := initialReader.atSharedWriter sa.cube directory placement schedule schedOutput frame placedAbove readerBase packet index
  have written := HeaderSeed.directoryPublished p initialHeader frame size directory placement placedAbove
  have header := HeaderSeed.sharedInput sa A p u.val frame size schedule schedOutput written readerBase
  exact ⟨writer.returned_reader sa symbols handoff receipt u schedule.sharedInput source reader frame readerBase packet index,
    writer.returned_header_seed sa A p symbols handoff receipt u schedule.sharedInput frame size readerBase header
      (fun j _ => congrFun source j)⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedDictionaryRoom
section
/-! # Fitting the actual fixed cube dictionary on the selected signed processor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Branch Crossing Cover TeamScales RoutingISA PackedHistoryCircuit.Normalized

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] (G : PaidIdentity F D m)
    (cube : FixedCube K) {S : SiteSchedule G} {a extra E d Q A B j : ℕ}
    {s : EpochScales S a extra} (b : JointSchedule s E d Q A B j)

/-- Every literal of the actual fixed cube table fits a selected RAM word,
uniformly over its later chart, selector, raw exterior and private claims. -/
theorem JointSchedule.eventually_signed_dictionary_values :
    ∀ᶠ n : ℕ in atTop, CubeConstants.valueBound (cube.cubeID G) < 2^(b.physical.word n) := by
  let bound := CubeConstants.valueBound (cube.cubeID G)
  filter_upwards [eventually_ge_atTop (max 1 bound)] with n large
  have hn : 1 ≤ n := (le_max_left ..).trans large
  let r := stretch b.ρ n
  have fitted := Nat.size_le.mp (CellMacro.Generator.size_le_logWidth n r (stretch_one ..))
  have grow : logWidth r n ≤ (logWidth r n)^(E+1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
  rw [(b.sizes hn).2.2.1]
  exact ((le_max_right 1 bound).trans large).trans_lt
    (fitted.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) grow))

end Diagonal

namespace RoutingISA.SignedTaskArena

open DiagonalTallyPacketEmit
open private lookup_order from OAI.Fused.W0016
open private deck_room from OAI.Fused.W0042
open private payload_room from OAI.Fused.B0341

/-- The concrete signed arena places the full constant dictionary between
the fixed frame and the paid physical word bound. -/
theorem Layout.signed_dictionary_addresses (t : Layout) {frame w : ℕ}
    (base : frame+112 ≤ t.cube.header.header) (room : t.after.packed ≤ 2^w) :
    frame+112 ≤ t.cube.stop ∧ CubeConstants.arenaEnd t.cube.stop t.id < 2^w := by
  obtain ⟨head,pack,ends,pub,_⟩ := lookup_order t
  have vertex : t.cube.vertexBase ≤ t.cube.publicBase :=
    (Nat.le_add_right ..).trans_eq t.cube.separated.2.2.1
  refine ⟨(((base.trans head).trans pack).trans ends).trans (vertex.trans pub),?_⟩
  simpa only [CubeConstants.arenaEnd,CubeConstants.ids,List.length_ofFn] using deck_room t room

/-- The two factors needed by the owned scanner already fit its physical
arena, including unused mixed-radix packet trials. -/
theorem Layout.signed_owned_scan_words (t : Layout) {frame w : ℕ} (fit : t.cube.ReplayRoom w frame) :
    t.cube.header.d^(t.cube.n+1) ≤ 2^w ∧
      Cube.Physical.Owned.packetTrials t.cube.n t.cube.header.d t.cube.header.blocks*(t.cube.h*t.cube.s) < 2^w := by
  have rows := t.cube.writer_order
  obtain ⟨_,_,_,_,pair,host,pairs,stop⟩ := rows
  have power : t.cube.alphabet ≤ t.cube.alphabet^2 := Nat.le_self_pow (by decide) _
  have lfit := fit.stopFit
  have first : t.cube.alphabet ≤ 2^w := by omega
  refine ⟨first,?_⟩
  obtain ⟨_,_,packets,pub,_⟩ := lookup_order t
  have vertex : t.cube.vertexBase ≤ t.cube.publicBase :=
    (Nat.le_add_right ..).trans_eq t.cube.separated.2.2.1
  have p := Nat.pow_le_pow_right (Nat.mul_pos fit.alphabet fit.alphabet) (Nat.le_succ t.cube.n)
  have count := Nat.mul_le_mul_right t.cube.header.blocks (Nat.mul_le_mul_right 2 p)
  have width := (payload_room t.cube.n t.cube.b t.cube.h t.cube.K t.cube.s).2
  have raw := Nat.mul_le_mul count width
  have paid : Cube.Physical.Owned.packetTrials t.cube.n t.cube.header.d t.cube.header.blocks*(t.cube.h*t.cube.s) ≤ t.cube.packetEnd :=
    raw.trans (Nat.le_add_left _ _)
  exact paid.trans_lt ((packets.trans (vertex.trans pub)).trans_lt fit.stopFit)

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEnrichedReaderBounds
section
/-! # Numerical residue-reader bounds for the actual public program's assigned paths -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u v

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 850000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance readerBatchFinite {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j

variable {cn cd cb ch cK cs : ℕ} {Pin : Type}
    (packet : ∀ q, PacketPlacement (Port (EnrichedOuter.fan S) (Fin copies × Unit) T)
      cn cd cb ch cK (network p fit position free count M bottom installed q))
    (cubePos : TableEntry cn cb ch cK cs → Gadget)
    (bank : Pin → Ports (fun _ : FreeBlock R (tileCount axes gridDepth) =>
      inputBlockWidth r (k+1) axes gridDepth))

open TeamScales Branch ResidueBox ResidueIndex BorderVNP.Cube.Physical Epoch.Round
attribute [local instance] portFintype

/-- On each genuine assigned term of (11.2), every input to the chosen
residue entry lies in its physical field. The start and packet hypotheses
are precisely the measured loads of this installed profile. The uniform
length threshold is supplied by `JointSchedule.eventually_reader_tally_inputs`. -/
theorem assigned_reader_bounds {F₀ : Type*} [Field F₀] (cube : FixedCube F₀)
    {extra E₀ d Q A B j : ℕ} (scales : EpochScales S (cube.pred+1) extra)
    (b : JointSchedule.{v} scales (E₀+1) d Q A B j)
    (room : ReaderTallyInputsAt cube b (k+1))
    (batchEq : r = stretch b.ρ (k+1)) (candidateEq : s = stretch b.σ (k+1))
    (teamsEq : R = b.physical.teamsPred (k+1)) (cubeEq : cn = cube.pred)
    (alphabetEq : cd = BorderVNP.Cube.alphabet scales.α (k+1))
    (fields : Epoch.Round.RecordData bottom.val.pack.layout) {B₀ : ℕ}
    (cover : (CoverScale.sites (Epoch.Cube D) start : ℝ) ≤ r*((k+1:ℕ):ℝ)^(9/10:ℝ))
    (small : 1+B₀ ≤ TeamScales.width (k+1) (1/2:ℝ)) (seedCap : PhysicalEpochs.SiteCap bottom.val.route fields true B₀)
    (time : T ≤ epochs scales.τ (k+1))
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (i : Pin)
    (u : assignedPath p fit W position free count M bottom installed y hy pos hg packet cubePos bank i)
    (occupied : ℝ) (occupied_le : occupied ≤ ((R+1)*exterior ((scales.τ:ℝ)/5) r (k+1):ℕ))
    (packed : (packet u.1).blocks = blocksFor occupied (cube.h*cube.b) (cd^(cn+1)))
    (degree : ℕ) :
    let t := assigned p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord i u
    Fits (radius (batchDegree (R+1) (pairedTableParameters (k+1) s) r k) degree) (parameterShift t.exponents) ∧
    (∀ l, t.exponents l < 2^b.physical.tally (k+1)) ∧
    (∀ g, (∑ team, t.counts team g) < 2^b.physical.multBits (k+1)) ∧
    (∀ g, (∑ team, t.counts team g) < 2^b.physical.tally (k+1)) := by
  subst r s R cn cd
  intro t
  let payload := ∑ v, (M.historyFields bottom fields T u.1).payload v
  have measured := M.historyFields_total_payload_at_scale bottom fields scales
    (Nat.succ_pos k) (stretch_one b.ρ (k+1)) cover small seedCap T time u.1
  apply room k rfl occupied occupied_le Gadget degree t payload measured
  intro g
  have h := assigned_counts_bound p fit W position free count M bottom installed y hy pos hg
    packet cubePos bank fields ord i u g
  exact packed ▸ h

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEnrichedNativeRowBounds
section
/-! # Native tally and multiplicity widths for the actual enriched arithmetic term -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u v

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 850000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance nativeBoundsBatchFinite {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j

variable {cn cd cb ch cK cs : ℕ} {Pin : Type}
    (packet : ∀ q, PacketPlacement (Port (EnrichedOuter.fan S) (Fin copies × Unit) T)
      cn cd cb ch cK (network p fit position free count M bottom installed q))
    (cubePos : TableEntry cn cb ch cK cs → Gadget)
    (bank : Pin → Ports (fun _ : FreeBlock R (tileCount axes gridDepth) =>
      inputBlockWidth r (k+1) axes gridDepth))

open TeamScales Branch ResidueBox ResidueIndex BorderVNP.Cube.Physical Epoch.Round
attribute [local instance] portFintype


/-- The shared tally field can represent all current-owner rows and their
totals for this genuine assigned history. The dense multiplicity field at
each physical scalar ID stores the very same sum with its smaller width. -/
theorem native_reader_bounds {F₀ : Type*} [Field F₀] (cube : FixedCube F₀)
    {extra E₀ d Q A B j : ℕ} (scales : EpochScales S (cube.pred+1) extra)
    (b : JointSchedule.{v} scales (E₀+1) d Q A B j)
    (room : ReaderTallyInputsAt cube b (k+1))
    (batchEq : r = stretch b.ρ (k+1)) (candidateEq : s = stretch b.σ (k+1))
    (teamsEq : R = b.physical.teamsPred (k+1)) (cubeEq : cn = cube.pred)
    (alphabetEq : cd = BorderVNP.Cube.alphabet scales.α (k+1))
    (fields : Epoch.Round.RecordData bottom.val.pack.layout) {B₀ : ℕ}
    (cover : (CoverScale.sites (Epoch.Cube D) start : ℝ) ≤ r*((k+1:ℕ):ℝ)^(9/10:ℝ))
    (small : 1+B₀ ≤ TeamScales.width (k+1) (1/2:ℝ)) (seedCap : PhysicalEpochs.SiteCap bottom.val.route fields true B₀)
    (time : T ≤ epochs scales.τ (k+1))
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (i : Pin)
    (u : assignedPath p fit W position free count M bottom installed y hy pos hg packet cubePos bank i)
    (occupied : ℝ) (occupied_le : occupied ≤ ((R+1)*exterior ((scales.τ:ℝ)/5) r (k+1):ℕ))
    (packed : (packet u.1).blocks = blocksFor occupied (cube.h*cube.b) (cd^(cn+1)))
    {U : ℕ} (scalar : Gadget ≃ Fin U) (degree : ℕ) :
    let t := assigned p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord i u
    let rows := nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i u
    Fits (radius (batchDegree (R+1) (pairedTableParameters (k+1) s) r k) degree) (parameterShift t.exponents) ∧
      (∀ team j, rows team j < 2^b.physical.tally (k+1)) ∧
      (∀ j, (∑ team, rows team j) < 2^b.physical.tally (k+1)) ∧
      (∀ g : Fin U, (∑ team, rows team (Fin.natAdd (pairedTableParameters (k+1) s) g)) <
        2^b.physical.multBits (k+1)) := by
  intro t rows
  obtain ⟨fit₀,param,gmult,gcount⟩ := assigned_reader_bounds p fit W position free count M bottom installed y hy pos hg
    packet cubePos bank cube scales b room batchEq candidateEq teamsEq cubeEq alphabetEq fields cover small seedCap
    time ord i u occupied occupied_le packed degree
  let t' := t.numberScalars scalar
  have eq (j : Fin (pairedTableParameters (k+1) s + U)) :
      (∑ team, rows team j) = ∑ team, DiagonalTallyRAM.tallyRow t' team j :=
    sum_nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i u j
  have sumFits (j : Fin (pairedTableParameters (k+1) s + U)) :
      (∑ team, rows team j) < 2^b.physical.tally (k+1) := by
    refine Fin.addCases (fun p => ?_) (fun g => ?_) j
    · exact ((eq (Fin.castAdd U p)).trans (DiagonalTallyRAM.tallyRow_parameter t' p)).le.trans_lt (param p)
    · exact ((eq (Fin.natAdd (pairedTableParameters (k+1) s) g)).trans (DiagonalTallyRAM.tallyRow_gadget t' g)).le.trans_lt
        (gcount (scalar.symm g))
  refine ⟨fit₀,fun team j => ?_,sumFits,fun g => ?_⟩
  · exact (Finset.single_le_sum (fun j _ => Nat.zero_le (rows j _)) (Finset.mem_univ team)).trans_lt (sumFits j)
  · exact ((eq (Fin.natAdd (pairedTableParameters (k+1) s) g)).trans (DiagonalTallyRAM.tallyRow_gadget t' g)).le.trans_lt
      (gmult (scalar.symm g))

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeOwnerBank
section
/-! # Physical receiving-team words at the signed task builder

The two-word cell directory precedes the transfer records, the private receiving
banks and the signed fragment arrays. Its owner column survives every report
choice and the subsequent stable fragment bucket.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube FiniteEvaluator DiagonalTallyAllocation DiagonalTallyCellReports
open FragmentRows

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}

/-- Every signed report return leaves the lower region intact apart from the
single descriptor count. The actual tape is recovered from the return, so the
claim applies to arbitrary digits, use flags, and empty owner lists. -/
theorem report_return_before_cells {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {description : ℕ}
    (seed : PreparedReportInput pub m cs q description) (alloc : ReportAllocation pre post banks l cs q)
    (r : Returns prepareCellReports pub mac s m) {x : ℕ} (low : x<banks.bankStart) (ne : x≠l.frame+35) :
    r.val.2.2 x=m x := by
  let E := reportReturnEquiv seed mac s
  let tape := E.symm r
  have eq : E tape=r := E.apply_symm_apply r
  have im := (reportReturnEquiv_spec seed mac s tape).2.2
  rw [prepareWrites_image] at im
  have allocated : ReportAllocation pre post banks l (cellsOfTape cs tape) q := alloc.tape _ _
  rw [←eq]
  exact ReaderKept.afterReports_word allocated im x low ne

variable {a : SignedTaskArena.Layout} {ctl u v k : ℕ}
local notation "head" => readings pub 0
local notation "f" => FragmentRows.Layout.fromFrame head (readings m)

/-- The emitter publishes only its occupied count at control slot 29 below the
fragment arena. The following bucket retains every other word below the cells. -/
theorem fragment_return_before_cells (fit : (f).Fits w (readings m)) (ptr : readings m (head+92)=ctl)
    (words : ∀ i : Fin 37, readings m (ctl+i.val)=a.controls i.val)
    (place : a.SparsePlacement head ctl) (cables : (f).host.count=a.cube.cables)
    (raw : readings m (head+9) ≤ a.cube.maxRows) (cells : readings m (head+11)=a.cube.cells)
    (high : a.endAddress w u v k < 2^w)
    (r : Returns (.seq FragmentRows.program FragmentBucket.program) pub mac s m)
    {x : ℕ} (low : x<a.cube.cellBank) (ne : x≠ctl+29) : readings r.val.2.2 x=readings m x := by
  have order := a.sparse_order place.cells
  have below : ctl+37 ≤ a.fragments.quads := place.beforeBank.trans (order.1.trans order.2.1)
  obtain ⟨e,_,out⟩ := emission_of_return pub mac s m a fit ptr words place.beforeControl below cables raw cells high r.property
  rw [←out]
  have control : (f).control=ctl := ptr
  exact e.original x (control ▸ ne) (.inl (low.trans_le (order.1.trans order.2.1)))

variable {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    {R team offsets live ports bundles b : ℕ} {axis : Fin (a.cube.n+1)}
    {input orig written : ℕ → ℕ} {l : ReportLayout} {q : ReportCursor}
    {cs : List (ReportCell l)} {description : ℕ}
    (owner : Fin bundles → Fin a.cube.cells) (header : Fin bundles → Packing.BottomReports.BundleHeader)

local notation "H" => a.openInputs team head offsets ctl live ports bundles b owner header
local notation "banks" => a.cube.cellWriter head ctl axis
local notation "weights" => LocalRow.weightLayout a.cube head axis.val
local notation "teams" => LocalRow.teamLayout a.cube R

/-- The exact word input of the real task builder on a complete signed return
is the owner column published by the actual checked team schedule. The owned
handoff supplies the protected public tables, and all following word images
are recovered from the consecutive native returns. -/
theorem owner_bank_on_visits (V : SignedPrep.Visits id pub mac s m)
    (entry : NativeEntry a.cube head ctl axis R input orig written)
    (kept : CubeAllocation.HostRetention a.cube head orig written (readings V.owned.val.2.2))
    (openRoom : a.OpenRoom head offsets ctl live ports bundles (2^b) w)
    (position : OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2))
    (ready : OpenSuffix.Ready H head (readings V.owned.val.2.2) w)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after banks l cs q)
    (place : a.SparsePlacement head ctl)
    (fit : (FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)).Fits w (readings V.reports.val.2.2))
    (ptr : readings V.reports.val.2.2 (head+92)=ctl)
    (words : ∀ i : Fin 37, readings V.reports.val.2.2 (ctl+i.val)=a.controls i.val)
    (cables : (FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)).host.count=a.cube.cables)
    (raw : readings V.reports.val.2.2 (head+9) ≤ a.cube.maxRows)
    (cells : readings V.reports.val.2.2 (head+11)=a.cube.cells) (high : a.endAddress w u v k < 2^w) :
    let parts := (argumentVisitsEquiv pub mac V.reports.val.2.1 V.reports.val.2.2).symm V.arguments
    ∃ scheduled, GroupWeights.ScheduleResult weights teams input scheduled ∧
      ∀ c : Fin a.cube.cells, readings parts.1.val.2.2 ((banks).dest+2*c.val)=
        (banks).written scheduled (banks).cells ((banks).dest+2*c.val) := by
  intro parts
  obtain ⟨scheduled,actual,dir⟩ := entry.image
  refine ⟨scheduled,actual,fun c => ?_⟩
  let x := a.cube.hostDirectory+2*c.val
  obtain ⟨hh,lab,gw,ow,pair,host,_,_⟩ := a.cube.writer_order
  have lt := c.isLt
  have bankEnd := a.open_table_order.2.1
  have floor := kept.primary
  have lower : a.cube.publicBase ≤ x := by dsimp only [x]; omega
  have records : x<a.cube.records := by dsimp only [x]; omega
  have inside : x<a.cube.cellBank := by dsimp only [x]; omega
  have gt : head+112 ≤ x := by omega
  have above : ctl+37 ≤ x := by have := openRoom.controlEnd; omega
  have cut := fragment_return_before_cells fit ptr words place cables raw cells high parts.1 inside (by omega)
  have frame : l.frame=head := seed.framePointer.symm
  have reports := report_return_before_cells seed alloc V.reports (x:=x) inside (by omega)
  have img : readings V.controls.val.2.2=(H).image head (readings V.owned.val.2.2) :=
    ((OpenSuffix.run (H) ready).sound V.controls.property).2
  have clear := a.open_image_low owner header position x inside (by omega)
  have pairEnd : (a.cube.pairWriter head).table+3*(a.cube.pairWriter head).count=a.cube.hostDirectory := by
    change a.cube.pairDirectory+3*(a.cube.alphabet*a.cube.alphabet)=a.cube.pairDirectory+3*a.cube.alphabet^2
    rw [pow_two]
  exact cut.trans ((congrArg Fin.val reports).trans ((congrFun img x).trans (clear.trans
    ((kept.tables x lower records).trans (dir.pairRows.outside x (.inr (by dsimp only [x]; omega)))))))

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeOwnerBankRoster
section
/-! # The reached selector's cell owners on the native positive prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch CellPacket CellPacket.Supplement.Batch TypedTaskBuilder
open BorderVNP.Cube Physical FiniteEvaluator DiagonalTallyCellReports PositiveTeam

variable {w n : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    {Site : Type}

/-- The actual two-word cell writer shares the checked native scheduler's label,
digit, and owner fields. The layout proof uses the length-only cube address order. -/
theorem cell_schedule_layout (ar : CubeArena.Layout) (head ctl R : ℕ) (axis : Fin (ar.n+1)) :
    CellBanks.ScheduleLayout (ar.cellWriter head ctl axis) (LocalRow.weightLayout ar head axis.val) (LocalRow.teamLayout ar R) := by
  obtain ⟨_,labels,owner,_,_,_,_,_⟩ := ar.writer_order
  have totals : ar.groupWeights≤ar.teamTotals := Nat.le_add_right ..
  exact ⟨rfl,rfl,rfl,rfl,rfl,labels,labels.trans totals,labels.trans owner⟩

variable {a : SignedTaskArena.Layout} {ctl u v k R team offsets live ports bundles b description : ℕ}
    {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    {decl : LengthDeclaration a.cube.n a.cube.header.d} {input orig written : ℕ → ℕ}
    {l : ReportLayout} {q : ReportCursor} {cs : List (ReportCell l)}
    {A : Type*} [Fintype A] (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d)
    (recv : A → Fin a.cube.cells) (width : A → ℕ)
    (select : Packet a.cube.n a.cube.header.d a.cube.header.blocks → Selector a.cube.n a.cube.K a.cube.h)
    (owner : Fin bundles → Fin a.cube.cells) (header : Fin bundles → Packing.BottomReports.BundleHeader)

set_option quotPrecheck false
local notation "head" => readings pub 0
local notation "H" => a.openInputs team head offsets ctl live ports bundles b owner header
local notation "rows" => a.controlRows team head offsets ctl live ports
local notation "banks" => a.cube.cellWriter head ctl decl.1
local notation "weights" => LocalRow.weightLayout a.cube head decl.1.val
set_option quotPrecheck false in
local notation "actualOwner" => fun c : Fin a.cube.cells =>
  greedyOwner R a.cube.b a.cube.s label recv width select (label c (chosen a.cube.b a.cube.s select))

set_option maxHeartbeats 1200000 in
/-- The actual complete positive preparation returns a directory of all global
cells whose first column contains the selector-dependent greedy owner. Its
source includes the received physical declaration, the original report headers
and the sparse input on this very prefix's native task-builder output. -/
theorem selected_ownerTable_on_visits (V : SignedPrep.Visits id pub mac s m)
    (passing : passesLengths a.cube.b a.cube.s select decl)
    (physical : GroupWeights.PhysicalImage weights input a.cube.header.blocks a.cube.b a.cube.K a.cube.h decl label recv width)
    (entry : NativeEntry a.cube head ctl decl.1 R input orig written)
    (kept : CubeAllocation.HostRetention a.cube head orig written (readings V.owned.val.2.2))
    (openRoom : a.OpenRoom head offsets ctl live ports bundles (2^b) w)
    (position : OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2))
    (ready : OpenSuffix.Ready H head (readings V.owned.val.2.2) w)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after banks l cs q)
    (place : a.SparsePlacement head ctl)
    (fit : (FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)).Fits w (readings V.reports.val.2.2))
    (ptr : readings V.reports.val.2.2 (head+92)=ctl)
    (words : ∀ i : Fin 37, readings V.reports.val.2.2 (ctl+i.val)=a.controls i.val)
    (cables : (FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)).host.count=a.cube.cables)
    (raw : readings V.reports.val.2.2 (head+9) ≤ a.cube.maxRows)
    (cells : readings V.reports.val.2.2 (head+11)=a.cube.cells) (high : a.endAddress w u v k < 2^w)
    (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record) :
    let parts := (argumentVisitsEquiv pub mac V.reports.val.2.1 V.reports.val.2.2).symm V.arguments
    let old := readings parts.1.val.2.2
    ∀ src : SparseCallInput pub parts.2.1.val.2.2, ProducedRoster a rows old p geom extra src →
    OwnerTable pub (SignedPrep.visitsEquiv id pub mac s m V).val.2.2 ⟨team,a.before.limit,a.cube.cells⟩
      (ownerWord actualOwner) := by
  intro parts old src data
  obtain ⟨scheduled,sched,held⟩ := owner_bank_on_visits owner header V entry kept openRoom position ready seed alloc
    place fit ptr words cables raw cells high
  have roster := ownerTable_on_arguments V.arguments rows a ctl p geom extra src rfl data.fields data.room data.span
    data.frameLow.1 data.frameLow.2 data.callsHigh.1 data.callsHigh.2 data.merge data.count data.layout
    data.globals data.widths data.early rfl le_rfl
  rw [SignedPrep.visitsEquiv_outState id pub mac V]
  exact OwnerTable.from_selected_bank (pub := pub) (m := V.arguments.val.2.2)
    (g := weights) (teams := LocalRow.teamLayout a.cube R) («banks» := banks)
    (orig := input) (scheduled := scheduled) (decl := decl)
    select passing label recv width (cell_schedule_layout a.cube head ctl R decl.1) sched physical
    (rows).toLayout old team a.before.limit rfl rfl rfl rfl held roster

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalVisitedReaderWords
section
/-! # Protected words through all signed controls, reports, and private task writers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch FiniteEvaluator BorderVNP.Cube DiagonalTallyAllocation
open DiagonalTallyCellReports TeamContraction.ProcessorSlots CellPacket CellPacket.Supplement.Batch
open SignedTaskArena
set_option maxHeartbeats 1600000

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    {a : SignedTaskArena.Layout} {u v k ctl team offsets live ports bundles b description : ℕ}
    {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    (owner : Fin bundles → Fin a.cube.cells) (header : Fin bundles → Packing.BottomReports.BundleHeader)
local notation "head" => readings pub 0
local notation "H" => a.openInputs team head offsets ctl live ports bundles b owner header
local notation "rows" => a.controlRows team head offsets ctl live ports

/-- A returning public suffix through its actual published compact task list
preserves all low startup banks. Only the report and owned-task counts are
published below the public control directory. -/
def KeptToCalls {w : ℕ} (A : StartupArena) (frame : ℕ) (owned calls : Memory w) : Prop :=
  ∀ x < A.next, x≠frame+35 → x≠frame+90 → calls x=owned x

/-- Inspect the actual emitted reports and all six returning argument stages.
The physical task source bounds the writes of the sparse compressor and typed
serializer at their true destination row, even for a zero-length task list. -/
theorem keptToCalls_on_visits {Site : Type} (A : StartupArena)
    (V : SignedPrep.Visits id pub mac s m) (axis : Fin (a.cube.n+1))
    (position : OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2))
    (ready : OpenSuffix.Ready H head (readings V.owned.val.2.2) w)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter head ctl axis) l cs q)
    (place : a.SparsePlacement head ctl)
    (fit : (FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)).Fits w (readings V.reports.val.2.2))
    (ptr : readings V.reports.val.2.2 (head+92)=ctl)
    (words : ∀ i : Fin 37,readings V.reports.val.2.2 (ctl+i.val)=a.controls i.val)
    (cables : (FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)).host.count=a.cube.cables)
    (rawCount : readings V.reports.val.2.2 (head+9)≤a.cube.maxRows)
    (cells : readings V.reports.val.2.2 (head+11)=a.cube.cells) (high : a.endAddress w u v k < 2^w)
    (belowCube : A.next ≤ a.cube.header.header) (belowControl : A.next ≤ ctl)
    (belowGeometry : A.next ≤ a.p.sorted)
    (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record) :
    let parts := (argumentVisitsEquiv pub mac V.reports.val.2.1 V.reports.val.2.2).symm V.arguments
    let old := readings parts.1.val.2.2
    ∀ src : SparseCallInput pub parts.2.1.val.2.2, ProducedRoster a rows old p geom extra src →
      KeptToCalls A head V.owned.val.2.2 (SignedPrep.visitsEquiv id pub mac s m V).val.2.2 := by
  intro parts old src roster x hx ne35 ne90
  obtain ⟨bank,_,_,_,_,_,external,counts,_,merged,calls,tasks,_⟩ :=
    a.reader_bounds A team head offsets ctl belowCube
  have cellLow : x < a.cube.cellBank := hx.trans_le bank
  have controls := ((OpenSuffix.run H ready).sound V.controls.property).2
  have ctlWord : V.controls.val.2.2 x = V.owned.val.2.2 x :=
    Fin.ext ((congrFun controls x).trans (a.open_image_low owner header position x cellLow ne90))
  have repWord := report_return_before_cells seed alloc V.reports (x:=x) cellLow
    (by rw [←seed.framePointer]; exact ne35)
  have frWord := fragment_return_before_cells fit ptr words place cables rawCount cells high parts.1 cellLow (by omega)
  obtain ⟨_,_,_,taskRun,_,taskImage⟩ := TypedTaskBuilder.program_run pub mac parts.1.val.2.1 parts.1.val.2.2
    (rows).toLayout rfl roster.fields roster.room
  have im : readings parts.2.1.val.2.2=(rows).toLayout.published old := by
    rw [(parts.2.1.property.unique_of_deterministic (by decide) taskRun).2.2]
    exact taskImage
  let patched := written parts.2.1.val.2.2 src.merge src.count
  have patch : patched x=parts.1.val.2.2 x := by
    dsimp only [patched]
    rw [roster.merge,roster.count]
    exact ReaderKept.afterSupplement_word (rows) parts.1.val.2.2 parts.2.1.val.2.2 p geom extra
      roster.room im roster.span A.next x hx ne90 ⟨calls,tasks,belowGeometry,merged⟩
  have sparse := ReaderKept.afterSparse_word src.layout src.owned src.image A.next x hx (by
    rw [roster.layout]; exact ⟨external,tasks,counts⟩)
  have tab : TypedBatch.written src.compressed src.tasks src.count x=src.compressed x := by
    apply TypedBatch.preserve src.compressed src.tasks (i:=0) (Nat.zero_le _) x
    intro i _ hi
    rw [roster.count] at hi
    exact TypedTaskBuilder.below (rows).toLayout old roster.taskArena hi
      (hx.trans_le (calls.trans ((Nat.le_add_right ..).trans roster.taskArena.calls))) (.inl (hx.trans_le calls))
  have endState := congrArg (fun r : Returns SignedPrep.arguments pub mac V.reports.val.2.1 V.reports.val.2.2 => r.val.2.2)
    ((argumentVisitsEquiv pub mac V.reports.val.2.1 V.reports.val.2.2).apply_symm_apply V.arguments)
  change parts.2.2.val.2.2=V.arguments.val.2.2 at endState
  rw [SignedPrep.visitsEquiv_outState,←endState,src.return_memory parts.2.2]
  exact tab.trans (sparse.trans (patch.trans ((Fin.ext frWord).trans (repWord.trans ctlWord))))

/-- Reader snapshot at the actual entry to the private calls. -/
theorem KeptToCalls.reader {A : StartupArena} {entries pins : ℕ} {boot pinMem owned calls : Memory w}
    (h : KeptToCalls A A.frame owned calls) (old : ReaderKept A entries pins boot pinMem owned)
    (packet : entries*w≤A.copied) (index : pins≤A.count) : ReaderKept A entries pins boot pinMem calls := by
  apply old.advance
  intro x hx
  exact h x (hx.below packet index) (hx.ne_field (by decide) (by decide)) (hx.ne_field (by decide) (by decide))

/-- The copied subtotal field and every boot operand used for its later
comparison are protected by the same stage-by-stage word equality. -/
theorem KeptToCalls.headerSeed {reserve axes groups cap width : ℕ} {A : StartupArena} {a : SignedTaskArena.Layout}
    {u : ℕ} {owned calls : Memory w}
    (p : TeamContraction.JointHeader.PositiveFields reserve axes groups cap a.cube.teams a.dim width)
    (h : KeptToCalls A (pub 0).val owned calls) (frame : (pub 0).val=A.frame)
    (size : A.header=TeamContraction.JointHeader.PositiveFields.width reserve axes groups cap a.cube.teams a.dim width) :
    let raw := rawAddress A reserve axes groups cap
    HeaderSeed a p pub raw u owned → HeaderSeed a p pub raw u calls := by
  intro raw old
  apply old.transfer
  intro x hx
  have read := frame ▸ hx
  obtain ⟨low,_,next⟩ := rawAddress_room a A size
  exact h x ((seedRead_before_pins a A size read).trans_le next)
    (frame ▸ headerSeedRead_other read low (j:=35) (by decide) (by decide))
    (frame ▸ headerSeedRead_other read low (j:=90) (by decide) (by decide))

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEnrichedRealization
section
/-! # Realization on the common tape used by the native program and the parsed verifier -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Branch Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ProcessorSlots ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube
open RoutingISA RoutingISA.Evaluator CompactMachine CellMacro.Generator VPVNP.BurstRAM ResidueBox ResidueIndex ResiduePins
open scoped BigOperators Classical

universe u

variable {D m start T : ℕ} [NeZero D] {K₀ K : Type} [Field K₀] [Field K] {e : PaidIdentity K D m}
    (cube : FixedCube K₀) (φ : K₀ →+* K) {S : Normalized.SiteSchedule e}
    {shape : ℕ → Shape} {Word₀ : ℕ → Type} [∀ t, Fintype (Word₀ t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w₀ : ℕ → ℕ → ℕ}
    {R r link k axes gridDepth a regs w ec width s copies mult tally pin cd q : ℕ}
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    {C : CommonField e (φ ∘ cube.table) q k s ord} (chart : AdvisedBranch C)
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    (reader : ChosenReader chart (R+1) r mult tally w pin)

local notation "h" => pairedTableParameters (k+1) s
local notation "Raw" => Fin ((h+2)*pin) → Bool
local notation "Idx" => Index (Fin (Module.finrank (ZMod C.p) chart.E)) (Fin h) (chart.pinRadius (R+1) r)
local notation "codec" => boxPinCodec h reader.rankFits reader.boxFits

variable (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs w ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word₀ j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w₀) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))
      axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 2000000

/-- Row-major original team indices of the wired bottom network. -/
noncomputable local instance columnBatchFinite {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j

variable (packet : ∀ hist, PacketPlacement (Port (EnrichedOuter.fan S) (Fin copies × Unit) T)
      cube.pred cd cube.b cube.h cube.copies (network p fit position free count M bottom installed hist))
    (bank : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → Ports (fun _ : FreeBlock R (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth))

local notation "G" => SewnTape.wiring p fit free ((h+2)*pin)
local notation "scalarIDs" => e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation "Y" => (chart.gadgets ∘ Sum.inl)
local notation "Paths" => assignedPath (Gadget := scalarIDs) (cs := cube.width) p fit W position free count M bottom installed Y chart.preserves_paid
  Sum.inl hg packet Sum.inr bank
local notation "Terms" => assigned (Gadget := scalarIDs) (cs := cube.width) p fit W position free count M bottom installed Y chart.preserves_paid
  Sum.inl hg packet Sum.inr bank ord

/-- Combine the true numbered expansion and the accepted wired execution on exactly
the same pins, literal data, sorter, public history and private assignments. The
producer of a live column must supply its returning physical path bijections. -/
noncomputable def realizationOfWiredRuns
    (delivered : ∀ (raw : Raw) z, let lane := freeLane hg (gridRoom G Fintype.card_pos) z
      bank raw lane.1 lane.2 = freeBits G raw z)
    (id : TableEntry cube.pred cube.b cube.h cube.copies cube.width → ℕ) (gen : Fragment IO)
    (args : Fin (R+1) → UnitAddresses) (mac : TeamOpcode.Macros w 8)
    (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w) (limit burst : ℕ)
    (modes : ∀ j : Idx, signedContraction (G).slot ((codec).encode j) =
      (if (codec).encode j = (codec).encode reader.star then 1 else 0) +
        ∑ ext, ∏ u, positiveMaskedNativeValue G (signedBody id) mac pub reg args
          ((codec).encode j) limit burst ((k+1)^25) ext u)
    (reject : ∀ (j : Idx) ext, ¬ PositiveExterior G args ((codec).encode j) w ext →
      (∏ u, positiveMaskedNativeValue G (signedBody id) mac pub reg args
        ((codec).encode j) limit burst ((k+1)^25) ext u) = 0)
    (runs : ∀ j : Idx, reader.WiredPinExecution id gen G args mac pub reg limit burst Paths Terms j)
    (bounds : ∀ (raw : Raw) (a : Paths raw), let z := Terms raw a
      Fits (chart.pinRadius (R+1) r) (parameterShift z.exponents) ∧
      (∀ i, z.exponents i < 2^tally) ∧ (∀ g, ∑ u, z.counts u g < 2^mult) ∧ (∀ g, ∑ u, z.counts u g < 2^tally)) :
    reader.Realization (TeamContraction.cutWidth (k+1)+a) link (Wires.innerWidth r regs w ec width)
      (Wires.Edge r regs w ec width) where
  wiring := G
  Path i := Paths ((codec).encode i)
  pathFinite _ := inferInstance
  assigned i := Terms ((codec).encode i)
  expansion i := numbered_expansion (Gadget := scalarIDs) (cs := cube.width) p fit W position free count M bottom installed Y chart.preserves_paid
    Sum.inl hg packet Sum.inr _root_.id bank ord chart.gadgets (fun _ => rfl) (cube.chart_valid φ chart)
    ((codec).encode i) (delivered ((codec).encode i))
  column j := (runs j).column (modes j) (reject j) bounds

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedWriterDictionary
section
/-! # The actual signed cube operand table at the end of a scheduled delivery -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube Physical DiagonalTallyPacketEmit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins}
    (tape : SignedTaskArena.Layout) (decl : LengthDeclaration tape.cube.n tape.cube.header.d)
    (group : Fin tape.cube.header.d → Fin (R+1)) (template : Frame) (frame dataCount : ℕ)
    {src : Fin (R+1) → ℕ → ℕ}
    (writer : SharedWriters f (tape.cube.sharedRows frame decl.1.val dataCount) src)

local notation "pack" => CubeConstants.inArena template tape.cube.stop tape.cube.n tape.cube.b tape.cube.h tape.cube.K tape.cube.s
local notation "ids" => CubeConstants.idBase tape.cube.stop tape.cube.n tape.cube.b tape.cube.h tape.cube.K tape.cube.s

include writer in
/-- The physical writer's actual scanner and source-frame readback supplies
the signed numeric dictionary on every replayed team. Both register files
and RAM used for the next owned traversal are the installer outputs. -/
theorem SharedWriters.signedInstallFromWriterWords
    (common : ∀ u, readings (H u).pub 0=frame) (tab : f.table=tape.cube.table frame (dataCount+tape.cube.header.d.choose 2))
    (space : tape.after.packed ≤ 2^w) (values : CubeConstants.valueBound tape.id < 2^w)
    (room : ∀ u, tape.cube.ReplayRoom w (readings (H u).pub 0))
    (words : ∀ u, SharedCubeWords tape decl group u.val (readings (H u).pub) (src u) dataCount) :
    ∃ installed : (u : Fin (R+1)) → Returns (CubeConstants.install tape.id) (H u).pub (H u).macros
      (H u).history.val.2.1 (H u).history.val.2.2,
      ∀ u, CubeConstants.Fits pack w (readings (H u).pub 0) ids tape.id ∧
        CubeConstants.Fields pack (readings (H u).pub 0) ids (readings (H u).history.val.2.2) ∧
        traceCost (installed u).val.1 ≤ (CubeConstants.install tape.id).slots ∧
        readings (installed u).val.2.2=CubeConstants.image pack ids tape.id (readings (H u).history.val.2.2) := by
  have bounds u := tape.signed_dictionary_addresses (room u).primary space
  have ownTable u : f.table=tape.cube.table (readings (H u).pub 0) (dataCount+tape.cube.header.d.choose 2) :=
    (common u).symm ▸ tab
  have data := writer.signedInstallOnRoute tape.cube template tape.id (dataCount+tape.cube.header.d.choose 2)
    ownTable (fun u => (words u).fields template) (fun u => (room u).primary) (fun u => (bounds u).1)
    (fun u => (common u).symm) (bounds 0).2 values
  let z u := (data u).2.2.choose
  exact ⟨z,fun u => ⟨(data u).1,(data u).2.1,(data u).2.2.choose_spec.1⟩⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedWriterOwnership
section
/-! # The signed owned scanner chosen by the checked public declaration -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment DiagonalTallyPacketEmit
open private declaredTeam_eq from OAI.Fused.W0031
open FiniteEvaluator
open scoped BigOperators

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins}
    (task : SignedTaskArena.Layout) (decl : LengthDeclaration task.cube.n task.cube.header.d)
    {Cell Data : Type*} [Fintype Data] (label : Cell → Label (task.cube.n+1) task.cube.header.d)
    (recv : Data → Cell) (dataWidth : Data → ℕ)
    (group : Fin task.cube.header.d → Fin (R+1)) (template : Frame) (frame dataCount : ℕ)
    {src : Fin (R+1) → ℕ → ℕ} (writer : SharedWriters f (task.cube.sharedRows frame decl.1.val dataCount) src)

local notation "ar" => task.cube
local notation3 (prettyPrint := false) "g" => task.cube.sharedRows frame decl.1.val dataCount
local notation3 (prettyPrint := false) "raw" => f.receivedRows g group
local notation3 (prettyPrint := false) "own" => greedyOwner R task.cube.b task.cube.s label recv dataWidth
local notation "total" => dataCount+task.cube.header.d.choose 2
local notation3 (prettyPrint := false) "pub" => fun u : Fin (R+1) => (H u).pub
local notation3 (prettyPrint := false) "mac" => fun u : Fin (R+1) => (H u).macros

set_option maxHeartbeats 1250000 in
include writer in
/-- Every physical return determines a distributed routed assignment and
every matching assignment runs on the same installed hardware. The receive
buffers, owned endpoints and selector observations refer to this scanner's
actual execution, before any report digits are sampled. -/
theorem SharedWriters.signedOwnedAtMinimum
    (common : ∀ u, readings (H u).pub 0=frame)
    (tab : f.table=(ar).table frame total) (space : task.after.packed ≤ 2^w)
    (values : CubeConstants.valueBound task.id < 2^w)
    (room : ∀ u, (ar).ReplayRoom w (readings (H u).pub 0))
    (words : ∀ u, SharedCubeWords task decl group u.val (readings (H u).pub) (src u) dataCount)
    (scheduled : group=declaredTeam ar decl label recv dataWidth R)
    (least : decl.1=firstMinimum (fun j => ∑ pair,decl.2 pair j))
    (copies : 1≤(ar).K) (labels : (ar).header.d^((ar).n+1)≤2^w)
    (packets : Physical.Owned.packetTrials (ar).n (ar).header.d (ar).header.blocks*((ar).h*(ar).s)<2^w) :
    ∃ installed : (u : Fin (R+1)) → Returns (CubeConstants.install task.id) (H u).pub (H u).macros
        (H u).history.val.2.1 (H u).history.val.2.2,
    let regs := fun u => (installed u).val.2.1
    let mem := fun u => (installed u).val.2.2
    ∃ E : OwnedRuns ar pub mac regs mem ≃ Matching ar own decl raw,
      ∀ z, let observed := ownedHistory ar pub mac regs mem z
        OwnedHandoff f g src ar decl group template task.id total observed ∧
          ObservedOwned ar decl group observed own raw (E z).val := by
  obtain ⟨installed,loaded⟩ := writer.signedInstallFromWriterWords task decl group template frame dataCount
    common tab space values room words
  refine ⟨installed,?_⟩
  intro regs mem
  have physical u : f.table=(ar).table (readings (H u).pub 0) total := (common u).symm ▸ tab
  have handoff (z : OwnedRuns ar pub mac regs mem) : OwnedHandoff f g src ar decl group template task.id total
      (ownedHistory ar pub mac regs mem z) :=
    ⟨fun _ => rfl,fun _ => rfl,rfl,rfl,room,physical,fun u => (common u).symm,fun u => (words u).scanner,
      fun u => (loaded u).1,fun u => (loaded u).2.1,fun u => ⟨_,(installed u).property⟩⟩
  have symbols : SymbolFrame g (src 0) (ar).header.blocks (ar).K (ar).h decl group := common 0 ▸ (words 0).symbols
  let E := writer.minimumOwnedEquiv ar decl label recv dataWidth group template task.id total scheduled symbols
    rfl rfl room physical (fun u => (common u).symm) (fun u => (words u).scanner)
    (fun u => (loaded u).1) (fun u => (loaded u).2.1) installed copies labels packets least
  refine ⟨E,fun z => ⟨handoff z,?_⟩⟩
  exact writer.minimumOwnedReceipt ar decl label recv dataWidth group template task.id total scheduled symbols
    rfl rfl room physical (fun u => (common u).symm) (fun u => (words u).scanner)
    (fun u => (loaded u).1) (fun u => (loaded u).2.1) installed copies labels packets least z

include writer in
/-- Join the physically reconstructed public rows and owned histories to
the actual four controls and their certified local report/argument
producers. The resulting builder has both the source's padding predicate
and its exact immutable per-team report files. -/
theorem SharedWriters.signedReportBuilder (reports : SourceReports ar own)
    (common : ∀ u, readings (H u).pub 0=frame)
    (tab : f.table=(ar).table frame total) (space : task.after.packed ≤ 2^w)
    (values : CubeConstants.valueBound task.id < 2^w)
    (room : ∀ u, (ar).ReplayRoom w (readings (H u).pub 0))
    (words : ∀ u, SharedCubeWords task decl group u.val (readings (H u).pub) (src u) dataCount)
    (scheduled : group=declaredTeam ar decl label recv dataWidth R)
    (least : decl.1=firstMinimum (fun j => ∑ pair,decl.2 pair j)) (copies : 1≤(ar).K)
    (afterOwned : ∀ (q : Matching ar own decl raw) (F : TeamRows.Returns (Fin (R+1)) ar w),
      OwnedHandoff f g src ar decl group template task.id total F →
      ObservedOwned ar decl group F own raw q.val →
      ∃ program : Fin (R+1) → OpenSuffix.Inputs,
        OpenSuffix.ControlFamily program F.pub F.macros F.finalRegs F.output (reports.pins q.val) ∧
          (reports.pins q.val → ∀ u, ∃ v : LocalReportData (F.pub u) (F.macros u) (F.finalRegs u) (F.output u),
            SameReportCells v.cells (reports.cells q.val u))) :
    ∃ B : DeliveredBuilder ar own decl raw task.id pub mac (fun u => (H u).history.val.2.1)
      (fun u => (H u).history.val.2.2), B.matchesSource reports ∧
      ∀ q : Matching ar own decl raw,
        let endRows := ownedHistory ar pub mac (fun u => (B.constants u).val.2.1) (fun u => (B.constants u).val.2.2)
          (B.owned.symm q)
        OwnedHandoff f g src ar decl group template task.id total endRows ∧
          ObservedOwned ar decl group endRows own raw q.val := by
  classical
  have scan := task.signed_owned_scan_words (room 0)
  obtain ⟨installed,E,attained⟩ := writer.signedOwnedAtMinimum task decl label recv dataWidth group template frame dataCount
    common tab space values room words scheduled least copies scan.1 scan.2
  let regs u := (installed u).val.2.1
  let mem u := (installed u).val.2.2
  let F := ownedHistory ar pub mac regs mem
  have reached (q : Matching ar own decl raw) :
      ObservedOwned ar decl group (F (E.symm q)) own raw q.val := by
    exact Eq.mp (congrArg (fun v => ObservedOwned ar decl group (F (E.symm q)) own raw v)
      (congrArg Subtype.val (E.apply_symm_apply q))) (attained (E.symm q)).2
  choose program control cells using fun q => afterOwned q (F (E.symm q)) (attained (E.symm q)).1 (reached q)
  let passes (q : Matching ar own decl raw) := reports.pins q.val
  choose row correct using fun (q : Subtype passes) u => cells q.val q.property u
  let B : DeliveredBuilder ar own decl raw task.id pub mac (fun u => (H u).history.val.2.1)
      (fun u => (H u).history.val.2.2) :=
    { constants := installed
      owned := E
      observes z := (Routed.realizes_iff own Fin.valEmbedding ((F z).layout ar Fin.valEmbedding decl)
        (fun _ => (ar).header.packetBase) (fun _ => (ar).singleBank) (fun _ => rfl) (fun _ => rfl)
        (E z).val ((F z).observed ar decl raw)).mp (attained z).2.observed
      pins := passes
      controlsAt := program
      paths := control
      localRows := row }
  exact ⟨B,⟨fun _ => Iff.rfl,correct⟩,fun q => ⟨(attained (E.symm q)).1,reached q⟩⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end
