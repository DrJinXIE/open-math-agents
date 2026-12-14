-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0369x1
import OAI.Computability.BorderVNP.PackedRoutingOccupiedOffsets
import OAI.Fused.B0357
import OAI.Fused.B0370x1
import OAI.Fused.B0370x0
import OAI.Fused.B0339
import OAI.Fused.B0346
import OAI.Fused.B0320x1
import OAI.Fused.B0341
import OAI.Fused.B0362
import OAI.Fused.B0375x0
import OAI.Fused.B0267
import OAI.Fused.B0338
import OAI.Computability.BorderVNP.PackedTerminalRoutingFields
import OAI.Fused.B0377x0
import OAI.Fused.B0377x1a
import OAI.Computability.BorderVNP.PackedSewnFragmentSortCover
import OAI.Fused.B0364
import OAI.Fused.B0349x2

-- SOURCE OAI.Computability.BorderVNP.PackedRoutingChooserHeader
section
/-! # The sparse chooser decodes its actual frame after the two placement passes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open RoutingISA VPVNP.BurstRAM DiagonalResidueRAM Cube.LabelIndex

/-- The private placement writes after the cable triples, so it preserves the
public frame and the entire triple array at their original addresses. -/
theorem private_before_ends {head origin m C J desc gap i : ℕ} {before after : ℕ → ℕ}
    (run : (privateLayout head origin m C J desc gap).Image before i after) (a : ℕ)
    (lt : a < (bases origin m C J).ends) : after a = before a := by
  apply run.outside
  · intro j _
    dsimp [privateLayout,bases] at *
    omega
  · left
    dsimp [privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied] at *
    omega

/-- Frame 6 is the actual geometry result, 7 the full physical cable count, 8 the
demand base, 9 its populated length, and 11 the true cell count after publication. -/
theorem chooser_header {W head origin m C J desc gap base : ℕ} (before : ℕ → ℕ)
    (after : Memory W) (rows : List Directory.Row) (initial : Header head origin m C J before)
    (f8 : before (head+8) = base) (headGeom : head+11 < origin) (headDemand : head+11 < base)
    (run : (privateLayout head origin m C J desc gap).Image before J (readings after))
    (fit : rows.length < 2^W) :
    let mem := readings (Directory.ISA.publish after head base rows)
    let l := Cube.LabelIndex.layout head mem
    l.cables = origin ∧ l.cableCount = m ∧ l.deliveries = base ∧
      l.deliveryCount = rows.length ∧ l.cells = C := by
  intro mem l
  have kept (i : ℕ) (hi : i ≤ 11) (ne : i ≠ 9) : mem (head+i) = before (head+i) := by
    have d := CableTriples.published_outside after head base rows (head+i) (by omega) (Or.inl (by omega))
    have p := private_before_ends run (head+i) (by dsimp [bases]; omega)
    exact (congrArg Fin.val d).trans p
  have cnt := (Directory.ISA.publish_read after head base rows (by omega)).1
  exact ⟨(kept 6 (by decide) (by decide)).trans initial.cables,
    (kept 7 (by decide) (by decide)).trans initial.edges,
    (kept 8 (by decide) (by decide)).trans f8,(congrArg Fin.val cnt).trans (word_val _ _ fit),
    (kept 11 (by decide) (by decide)).trans initial.cells⟩

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRoutingPublishedRun
section
/-! # Native private placement and demand publication in one execution

From the actual geometry result, run the original-site prefix pass and then the compact
directory writer in the same memory. The output includes exactly the positive rows and
the true row count. Address room is obtained from the real cell-bank sizes and public
dimensions. An arbitrary value read by an unused terminal slice places no constraint on
the initial memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA VPVNP.BurstRAM
open scoped Classical

variable {D s m n C d k b W : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable {σ : Type*} [Fintype σ]

set_option maxHeartbeats 1000000 in
/-- One real native instruction trace computes the occupied placements and all seven-word
delivery records. Its two portions make no guesses and have positive sign. -/
theorem Image.publish_directory (dir : Directory.Layout) (N : Network D P bits) (cell : N.Site → Fin C)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : Fields s m n C d k b σ) {x : σ → Bool}
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (original : Fin dir.entries → N.Site) (live : Fin (dir.teams*dir.sites) → P)
    (origin base gap extent : ℕ) (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (bank : Bank W) (mem : Memory W)
    (img : Image F (siteID ∘ original) (portID ∘ live) x origin (readings mem))
    (header : Header (pub 0).val origin m C dir.entries (readings mem))
    (shape : Directory.ISA.frameLayout (readings pub) (readings mem) = dir)
    (dest : frameField (readings pub) (readings mem) 8 = base)
    (readGap : readings mem (readings mem ((pub 0).val+92)+8) = gap)
    (controlRoom : readings mem ((pub 0).val+92)+8 < 2^W)
    (before : (pub 0).val+92 < base) (reserve : base+7*dir.candidates ≤ origin)
    (bounds : dir.DestinationBounds) (teams : 0 < dir.teams) (fields : 0 < dir.fields)
    (sites : dir.processors ≤ dir.sites) (originals : dir.entries ≤ dir.teams*dir.sites)
    (cap : ∀ c, suppliedSize N cell c+gap+dir.entries*dir.description ≤ extent) :
    let head := (pub 0).val
    let b₀ := bases origin m C dir.entries
    let q := privateLayout head origin m C dir.entries dir.description gap
    Directory.ISA.wordBound (Directory.ISA.placementBound dir b₀.privatePairs b₀.livePairs extent) < 2^W →
    ∃ (es fs : List (TeamRAM.Event W)) (t u : Bank W) (mid : Memory W),
      let rows := dir.directory (Directory.ISA.placement (readings mid) b₀.privatePairs)
        (Directory.ISA.placement (readings mid) b₀.livePairs)
      let result := Directory.ISA.publish mid head base rows
      Runs pub mac PrivatePlacement.program bank mem es t mid ∧ q.Image (readings mem) dir.entries (readings mid) ∧
      Runs pub mac Directory.ISA.program t mid fs u result ∧
      Runs pub mac (.seq PrivatePlacement.program Directory.ISA.program) bank mem (es++fs) u result ∧
      traceCost (es++fs) ≤ PackedHistoryCircuit.deliveryScanTicks dir.entries dir.teams dir.sites ∧
      ∀ ev ∈ es++fs, ev.choices = [] ∧ ev.sign = .plus := by
  intro head b₀ q room
  let B := Directory.ISA.placementBound dir b₀.privatePairs b₀.livePairs extent
  have small : B < 2^W := by
    refine lt_of_le_of_lt ?_ room
    unfold Directory.ISA.wordBound
    nlinarith [Nat.zero_le (B^4),Nat.zero_le (B^3),Nat.zero_le (B^2)]
  have limits : b₀.livePairs ≤ B ∧ extent ≤ B := by dsimp [B,Directory.ISA.placementBound]; omega
  have lo : origin ≤ b₀.livePairs := by dsimp [b₀,bases]; omega
  have hl : base ≤ origin := (Nat.le_add_right ..).trans reserve
  have headerRoom := before.trans_le (hl.trans (lo.trans limits.1))
  have entries : readings mem (head+66) = dir.entries := congrArg Directory.Layout.entries shape
  have desc : readings mem (head+69) = dir.description := congrArg Directory.Layout.description shape
  obtain ⟨es,t,mid,run,ct,pref⟩ := img.private_run N cell aux siteID edgeID portID F net code fit original live
    pub mac bank mem origin dir.description gap header entries desc readGap (headerRoom.trans small) controlRoom
    (limits.1.trans_lt small) (fun c => (cap c).trans_lt (limits.2.trans_lt small))
  change q.Image (readings mem) dir.entries (readings mid) at pref
  have kept (j : ℕ) (hj : j≤92) : frameField (readings pub) (readings mid) j =
      frameField (readings pub) (readings mem) j := by
    apply private_before_ends pref
    change head+j < (bases origin m C dir.entries).ends
    dsimp only [bases]
    omega
  have now : Directory.ISA.frameLayout (readings pub) (readings mid) = dir := by
    rw [←shape]
    dsimp only [Directory.ISA.frameLayout]
    rw [kept 1 (by decide),kept 2 (by decide),kept 3 (by decide),kept 4 (by decide),
      kept 66 (by decide),kept 67 (by decide),kept 68 (by decide),kept 69 (by decide),kept 70 (by decide)]
  have offsets := img.occupied_offsets N cell aux siteID edgeID portID F net code fit original live
    head origin dir.description gap extent (readings mem) (readings mid) pref cap
  have hp : origin ≤ b₀.privatePairs := by dsimp [b₀,bases]; omega
  obtain ⟨fs,u,writer,cf⟩ := Directory.ISA.occupied_program_runs pub mac t mid dir base b₀.privatePairs b₀.livePairs
    extent bounds teams fields sites originals now ⟨(kept 8 (by decide)).trans dest,
      (kept 64 (by decide)).trans header.privatePairs,(kept 65 (by decide)).trans header.livePairs⟩
    offsets.1 offsets.2 room (by change head+70<base; omega) ⟨reserve.trans hp,reserve.trans lo⟩
  have joint := run.seq writer
  refine ⟨es,fs,t,u,mid,run,pref,writer,joint,?_,?_⟩
  · rw [show traceCost (es++fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    exact Nat.add_le_add ct cf
  · exact joint.unsigned_events (by decide)

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryDemandPublication
section
/-! # The positive demand directory on each real chosen profile return

The actual return carries the installed ordinary and extended scalar words, the emitted
28 controls, and the final placement image. Both native placement passes continue from
that return's registers and memory, with no further profile choice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM VerifierNetwork RoutingISA RoutingISA.Evaluator Crossing GeometryFrameEncoding
open Packing Packing.RoutingOutputs Diagonal.ExternalSew.FieldExport TeamContraction.ProcessorSlots
open DiagonalResidueRAM

variable {K s m n C d k b W o guesses time origin dg : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable {S Z : Type*} [Fintype S] [Fintype Z]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
/-- On every accepting execution of the real profile reader, the private prefix and
directory scanner publish exactly the chosen physical rows into the reserved workspace.
The initial scalar words are decoded from the actual startup. -/
theorem profile_demand_publication (D : Directory.Layout) (N : Network K P bits) (cell : N.Site → Fin C)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : CellAddressCircuit.Fields s m n C d k b (S ⊕ Bool)) (source : Frame Z S) (input : Z → Bool)
    (rep : CellAddressPhysical.Represents N cell aux siteID edgeID portID F ((withSewnFields source).eval input))
    (ids : ∀ c, (F.cells c).val = c.val) (wireFit : ∀ c,
      CellAddresses.guessedSize N cell c+CellAddresses.siteSize N cell c aux+CellAddresses.suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (width : b ≤ W) (original : Fin D.entries → N.Site) (live : Fin (D.teams*D.sites) → P)
    (controls : Fin 28 → Fin (2^b)) (rest : Frame (S ⊕ Bool) (Outputs o b))
    (arena : StartupArena) (team : Fin arena.teams) (slot : ℕ) (p : ReferencePacket W dg)
    (other : Arg → Word W) (body : Code) (mac : TeamOpcode.Macros W 8) (bank : Bank W) (mem : Memory W) (ok : Prop)
    {PF : Pins.ProcessorFields (arena.operands team slot p).layout} (frame : BroadcastFrame) (A : AdviceLayout)
    (headerBits : List Bool) (extent : ℕ) :
    let a := D.teams*D.sites
    let B := arena.operands team slot p
    let pub := B.bank (core (withDemandBase other arena.next) origin m C)
    let words := fun i => ParseBatchSort.value (fun j => (controlEmitter F hk (siteID ∘ original) (portID ∘ live)
      rest source controls).eval input (i,j))
    let resident := fun g after => BootResidence (F:=PF) (k:=guesses) arena team slot p frame A pub mac headerBits mem bank g after ∧
      Header arena.frame origin m C D.entries (readings after) ∧
      readings after (arena.frame+92) = controlsBase origin m C D.entries a ∧ DirectoryHeader D arena.frame after
    let q := privateLayout arena.frame origin m C D.entries D.description (controls 8).val
    let t := bases origin m C D.entries
    ProfilePaths body guesses pub mac bank mem ok time origin words resident →
    B.Fits W → D.teams = B.layout.teams ∧ D.processors = B.layout.processors ∧
      D.literal = B.layout.literal ∧ D.link = B.layout.link →
    D.DestinationBounds → 0 < D.teams → 0 < D.fields → D.processors ≤ D.sites → D.entries ≤ a →
    arena.next+7*D.candidates ≤ origin → controlsBase origin m C D.entries a+8 < 2^W →
    (∀ c, CellAddresses.suppliedSize N cell c+(controls 8).val+D.entries*D.description ≤ extent) →
    Directory.ISA.wordBound (Directory.ISA.placementBound D t.privatePairs t.livePairs extent) < 2^W →
    ∀ v : Returns body pub mac bank mem, ∃ (es fs : List (TeamRAM.Event W)) (z u : Bank W) (mid : Memory W),
      let rows := D.directory (Directory.ISA.placement (readings mid) t.privatePairs)
        (Directory.ISA.placement (readings mid) t.livePairs)
      let result := Directory.ISA.publish mid arena.frame arena.next rows
      Runs pub mac PrivatePlacement.program v.val.2.1 v.val.2.2 es z mid ∧
      q.Image (readings v.val.2.2) D.entries (readings mid) ∧
      Runs pub mac Directory.ISA.program z mid fs u result ∧
      Runs pub mac (.seq PrivatePlacement.program Directory.ISA.program) v.val.2.1 v.val.2.2 (es++fs) u result ∧
      traceCost (es++fs) ≤ deliveryScanTicks D.entries D.teams D.sites ∧
      ∀ ev ∈ es++fs, ev.choices = [] ∧ ev.sign = .plus := by
  intro a B pub words resident q t paths fit dims bounds teams fields sites originalCap reserve controlRoom cap wordRoom v
  obtain ⟨E,effects⟩ := paths.outputs (paths.passes.mp ⟨v⟩)
  obtain ⟨g,rfl⟩ := E.surjective v
  let h := E g
  obtain ⟨⟨_,z,saved,_,boot,kept⟩,header,ptr,ext⟩ := paths.memory h g (effects g).1
  have same : (pub 0).val = arena.frame := B.frameBase_word _ fit
  have first := (resident_frames arena team slot p (Pins.extendGuess g) same boot kept).1
  have low : arena.frame+112 ≤ arena.next := by
    dsimp [StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]
    omega
  have nextRoom : arena.next < 2^W :=
    ((Nat.le_add_right ..).trans reserve).trans_lt
      ((show origin ≤ controlsBase origin m C D.entries a by dsimp [controlsBase,bases]; omega).trans_lt (by omega))
  have ext' : DirectoryHeader D (pub 0).val h.val.2.2 := same ▸ ext
  obtain ⟨shape,base⟩ := decoded_demand_header D B other arena.next origin m C h.val.2.2 dims fit nextRoom fields first ext'
  obtain ⟨img,_,control⟩ := profile_controls F hk (siteID ∘ original) (portID ∘ live) rest source controls input
    origin h.val.2.2 width (effects g).2.2.2
  have run := img.publish_directory D N cell aux siteID edgeID portID F rep ids wireFit original live
    origin arena.next (controls 8).val extent pub mac h.val.2.1 h.val.2.2 (same ▸ header) shape base
    (by rw [same,ptr]; exact control 8) (by rw [same,ptr]; exact controlRoom)
    (by rw [same]; omega) reserve bounds teams fields sites originalCap cap wordRoom
  simpa only [same] using run

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteProfileInputs
section
/-! # Physical routing sources on the chosen profile return

The signed startup initializes the processor words, substitution bank and
broadcast operands. These three source regions lie below the true geometry
scratch and delivery directory. The private placement and publication stages
preserve them while writing the compact delivery count in field nine.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots Packing
open private PinClear.read from OAI.Fused.B0325

variable {w d : ℕ} {P : Pins.Layout}

/-- Physical inputs for one team at the routing scheduler entry. -/
structure ProfileRouteInputs (F : Pins.ProcessorFields P) (f : BroadcastFrame)
    (pub : Arg → Word w) (guess : ℕ → Bool) (m : Memory w) : Prop where
  physical : F.ContainsInput m
  substituted : Pins.SubstitutionAt P guess m
  broadcast : f.At (readings pub) (readings m)

variable {f : BroadcastFrame} {pub : Arg → Word w} {guess : ℕ → Bool} {m after : Memory w}

/-- Agreement on the original input, frozen index and seven broadcast words suffices
to transfer the actual routing sources, independently of the other frame fields. -/
theorem ProfileRouteInputs.congr {F : Pins.ProcessorFields P} (src : ProfileRouteInputs F f pub guess m)
    (input : ∀ a < F.header.length, after a = m a)
    (pins : ∀ j < P.count, after (P.ibase+j) = m (P.ibase+j))
    (frame : ∀ k ∈ [0,1,2,3,4,5,25], after ((pub 0).val+k) = m ((pub 0).val+k)) :
    ProfileRouteInputs F f pub guess after := by
  refine ⟨fun a ha => (input a ha).trans (src.physical a ha),fun j hj => (pins j hj).trans (src.substituted j hj),?_⟩
  have eq (k : ℕ) (hk : k ∈ [0,1,2,3,4,5,25]) :
      frameField (readings pub) (readings after) k = frameField (readings pub) (readings m) k :=
    congrArg Fin.val (frame k hk)
  simpa only [BroadcastFrame.At,eq 0 (by decide),eq 1 (by decide),eq 2 (by decide),
    eq 3 (by decide),eq 4 (by decide),eq 5 (by decide),eq 25 (by decide)] using src.broadcast

/-- A prepared native memory retains the original input and seven broadcast operands
and has exactly the selected pin array. This form applies also to a finite profile
startup that reads the broadcast without installing a reference packet. -/
theorem profileRouteInputs_of_prepared {F : Pins.ProcessorFields P} {fresh : ℕ}
    (input : F.ContainsInput m) (frame : f.At (readings pub) (readings m)) (sep : Pins.Separated P)
    (inputClear : PinClear P 0 F.header.length) (frameClear : PinClear P (pub 0).val 112)
    (tapeRoom : F.header.length ≤ fresh) (frameRoom : (pub 0).val+112 ≤ fresh)
    (pinRoom : P.ibase+P.count ≤ fresh)
    (resident : ∀ j < fresh, after j = Pins.preparedMemory P guess m P.count j) :
    ProfileRouteInputs F f pub guess after := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have keep := PinClear.read inputClear guess m x hx
    rw [Nat.zero_add] at keep
    exact (resident x (hx.trans_le tapeRoom)).trans (keep.trans (input x hx))
  · intro j hj
    exact (resident _ (by omega)).trans (Pins.preparedMemory_substitute P guess m sep le_rfl hj)
  · have keep (k : ℕ) (hk : k < 112) :
        frameField (readings pub) (readings after) k = frameField (readings pub) (readings m) k :=
      congrArg Fin.val ((resident ((pub 0).val+k) (by omega)).trans (PinClear.read frameClear guess m k hk))
    simpa only [BroadcastFrame.At,keep 0 (by decide),keep 1 (by decide),keep 2 (by decide),
      keep 3 (by decide),keep 4 (by decide),keep 5 (by decide),keep 25 (by decide)] using frame

variable (a : StartupArena) (team : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d)
local notation "L" => PacketOperands.layout (a.operands team slot packet)

/-- The original processor tapes end exactly at the boot frame, and the entire
substitution bank and 112-word frame precede the first available scratch word. -/
theorem routeInput_room (F : Pins.ProcessorFields L) :
    F.header.length = a.frame ∧ a.frame+112 ≤ a.next ∧
      a.frame+112 ≤ (L).ibase ∧ (L).ibase+(L).count ≤ a.next := by
  have stride : (L).stride = a.stride := by
    change a.literal+(a.teams-1)*a.link+a.literal = 2*a.literal+(a.teams-1)*a.link
    omega
  refine ⟨by rw [F.header_length,stride]; rfl,?_⟩
  change a.frame+112 ≤ a.frame+112+a.copied+a.header+a.count+a.count ∧
    a.frame+112 ≤ a.frame+112+a.copied+a.header ∧
    a.ibase+a.count ≤ a.ibase+a.count+a.count
  omega

private theorem pinSeparated : Pins.Separated L := by
  have stride : (L).stride = a.stride := by
    change a.literal+(a.teams-1)*a.link+a.literal = 2*a.literal+(a.teams-1)*a.link
    omega
  apply Pins.Separated.of_intervals
  · rw [stride]
    change a.frame ≤ a.frame+112+a.copied+a.header
    omega
  · rw [stride]
    change a.frame ≤ a.frame+112+a.copied+a.header+a.count
    omega
  · exact .inl le_rfl

variable {F : Pins.ProcessorFields (a.operands team slot packet).layout}
variable {A : AdviceLayout} {bits : List Bool} {z : Bank w} {saved : Memory w}

/-- At any true geometry return, the signed boot and concrete prepared-memory
residence recover all three routing inputs for exactly that path's pin choices. -/
theorem profileRouteInputs_of_boot (base : (pub 0).val = a.frame)
    (boot : JointHeader.BootHeaderState F f A packet pub bits z saved)
    (resident : ∀ j < a.next, after j = Pins.preparedMemory L guess saved (L).count j) :
    ProfileRouteInputs F f pub guess after := by
  obtain ⟨input,fr,_,last⟩ := routeInput_room a team slot packet F
  have clear := arena_pin_clear a team slot packet
  exact profileRouteInputs_of_prepared boot.input boot.frame.broadcast (pinSeparated a team slot packet)
    (F.header_length ▸ clear.1) (base ▸ clear.2.1) (by omega) (base ▸ fr) last resident

/-- The low-memory part of the actual chosen-profile path certificate contains its
boot return and its own native substitution choices. -/
theorem BootResidence.routeInputs {k : ℕ} {mac : TeamOpcode.Macros w 8} {bank : Bank w}
    {initial : Memory w} {g : Fin k → Bool} (base : (pub 0).val = a.frame)
    (path : BootResidence (F := F) a team slot packet f A pub mac bits initial bank g after) :
    ProfileRouteInputs F f pub (Pins.extendGuess g) after := by
  obtain ⟨_,_,_,_,boot,resident⟩ := path
  exact profileRouteInputs_of_boot a team slot packet base boot resident

/-- The actual geometry interpreter supplies residence directly from its protected
prefix when run on the memory returned by native pin preparation. -/
theorem GeometryReturn.routeInputs {o fresh dest clock : ℕ} {output : Fin o → ℕ}
    {mac : TeamOpcode.Macros w 8} {s t : Bank w} {trace : List (TeamRAM.Event w)}
    (base : (pub 0).val = a.frame) (boot : JointHeader.BootHeaderState F f A packet pub bits z saved)
    (geo : GeometryReturn pub mac s (Pins.preparedMemory L guess saved (L).count) fresh dest clock output trace t after)
    (lower : a.next ≤ fresh) : ProfileRouteInputs F f pub guess after :=
  profileRouteInputs_of_boot a team slot packet base boot fun j hj => geo.preserved j (hj.trans_le lower)

/-- After the real private placement and directory publication, every word below
the first delivery record survives except the field where publication stores the count. -/
theorem directoryPublished_low {frame origin edges cells entries desc gap next : ℕ}
    {before placed : Memory w} (rows : List Directory.Row)
    (place : (RoutingOutputs.privateLayout frame origin edges cells entries desc gap).Image
      (readings before) entries (readings placed)) (room : next ≤ origin)
    (x : ℕ) (hx : x < next) (other : x ≠ frame+9) :
    Directory.ISA.publish placed frame next rows x = before x := by
  rw [CableTriples.published_outside placed frame next rows x other (Or.inl hx)]
  apply Fin.ext
  exact RoutingOutputs.private_before_ends place x (by dsimp [RoutingOutputs.bases]; omega)

/-- All physical source predicates hold on the memory from which the native
public group schedule starts. The delivery rows may have arbitrary contents. -/
theorem ProfileRouteInputs.atPublishedDirectory {origin edges cells entries desc gap : ℕ}
    {placed : Memory w} (src : ProfileRouteInputs F f pub guess m) (base : (pub 0).val = a.frame)
    (rows : List Directory.Row) (place : (RoutingOutputs.privateLayout a.frame origin edges cells entries desc gap).Image
      (readings m) entries (readings placed)) (room : a.next ≤ origin) :
    ProfileRouteInputs F f pub guess (Directory.ISA.publish placed a.frame a.next rows) := by
  obtain ⟨input,fr,ib,last⟩ := routeInput_room a team slot packet F
  apply src.congr
  · intro x hx
    rw [input] at hx
    exact directoryPublished_low rows place room x (by omega) (by omega)
  · intro j hj
    exact directoryPublished_low rows place room _ (by omega) (by omega)
  · intro k hk
    rw [base]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    exact directoryPublished_low rows place room _ (by omega) (by omega)

/-- The compact demand stream is compiled from the real placements at the end of the
private pass. This specializes the low-source proof to the exact pre-schedule state
published by the physical profile path. -/
theorem BootResidence.demandInputs {k origin edges cells gap : ℕ} {mac : TeamOpcode.Macros w 8}
    {bank : Bank w} {initial placed : Memory w} {g : Fin k → Bool}
    (base : (pub 0).val = a.frame) (D : Directory.Layout)
    (path : BootResidence (F := F) a team slot packet f A pub mac bits initial bank g after)
    (place : (RoutingOutputs.privateLayout a.frame origin edges cells D.entries D.description gap).Image
      (readings after) D.entries (readings placed)) (reserve : a.next+7*D.candidates ≤ origin) :
    let tables := RoutingOutputs.bases origin edges cells D.entries
    let rows := D.directory (Directory.ISA.placement (readings placed) tables.privatePairs)
      (Directory.ISA.placement (readings placed) tables.livePairs)
    ProfileRouteInputs F f pub (Pins.extendGuess g) (Directory.ISA.publish placed a.frame a.next rows) := by
  intro tables rows
  exact (path.routeInputs a team slot packet base).atPublishedDirectory a team slot packet base rows place (by omega)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRoutingWorkspace
section
/-! # Placement workspace for the actual selected geometry output

The one-field and two-field instances reserve the true candidate count before
the selected circuit's scratch. Both placement-table bases and all thirty-seven
indirect controls lie within that allocation. The site block width is the
ceiling obtained from the actual number of occupied verifier slots.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open Filter TeamScales Packing RoutingOutputs
open GeometryAdviceRate (packetWords)

/-- Uniform room for the real directory and geometry, including a verifier
whose occupied slots use just one live field. -/
theorem eventually_cover_workspace_fields (I : Type) [Fintype I] [Nonempty I]
    {α τ : ℝ} (ha : 0 < α) (ha' : α < 1/1000) (ht : 0 < τ) (hts : τ < α/100)
    {K : ℕ} (hK : 1 ≤ K) (fan : τ*Real.logb 2 K ≤ α) :
    ∀ᶠ n : ℕ in atTop, ∀ (r header copied w slots u k o b : ℕ) (D : Directory.Layout),
      0 < r → 0 < slots → r*literal α n ≤ slots → slots ≤ r*n →
      let N := teams α τ K n
      let V := CoverScale.sites I (CoverScale.initialDepth I r n)
      let arena : StartupArena := ⟨N,r,literal α n,link (τ/5) N n,header,copied⟩
      D.teams = N → D.processors = r → D.entries = K^epochs τ n*V → D.fields ≤ 2 →
      D.block = blockWidth slots V → D.literal = literal α n →
      header ≤ r*arena.link → copied ≤ r*block (τ/5) n → logWidth r n ≤ w → 1 ≤ b → 1 ≤ w →
      packetWords k u o b*w ≤ r*width n (95/100:ℝ) →
      let fresh := arena.next+7*D.candidates
      let stop := GeometryAdvice.Allocation.stop fresh u k o b w
      arena.frame+112 ≤ arena.next ∧ stop ≤ 2*r*n ∧ stop < 2^w := by
  have base := eventually_cover_workspace I ha ha' ht hts hK fan 1 (by decide)
  have arenas := StartupArena.eventually_fits (by linarith : 0<τ/5) (by linarith : τ/5≤α)
  filter_upwards [base,arenas,eventually_many_teams ha τ hK 3] with n cut asize three
  intro r header copied w slots u k o b D hr hs litSlots slotCap N V arena nt nr ne nf nb nl hH hC hw hb hw' cap fresh stop
  let two := { D with fields := 2 }
  have x := cut r header copied w slots u k o b two hr hs litSlots slotCap nt nr ne rfl nb nl hH hC hw hb hw' cap
  let top := GeometryAdvice.Allocation.stop (arena.next+7*two.candidates) u k o b w
  change arena.frame+112 ≤ arena.next ∧ _ ∧ 1*(top-arena.next) ≤ r*n ∧ top < 2^w at x
  have counts : D.candidates ≤ two.candidates := by
    change 2*D.entries+D.teams*D.processors*D.fields*(D.literal/D.block+2) ≤
      2*D.entries+D.teams*D.processors*2*(D.literal/D.block+2)
    gcongr
  have le : stop ≤ top := by
    dsimp only [stop,top,GeometryAdvice.Allocation.stop,GeometryAdvice.Allocation.packed,GeometryAdvice.Allocation.dense,
      GeometryAdvice.Allocation.dest,GeometryAdvice.Allocation.temp,fresh]
    omega
  have arenaRoom := (asize r N header copied w hr three hH hC hw).1
  change arena.next < r*n at arenaRoom
  have diff := x.2.2.1
  rw [one_mul] at diff
  exact ⟨x.1,by rw [Nat.mul_assoc]; omega,le.trans_lt x.2.2.2⟩

/-- Concrete placement room obtained from the real evaluator's output count
and the end of its allocated scratch, on each selected network. -/
theorem output_directory_room {n r W base u k o b gap m C slots : ℕ} {α ξ : ℝ}
    (D : Directory.Layout) (hn : 1 ≤ n) (hr : 1 ≤ r) (ha : 0 ≤ α) (hx : 0 ≤ ξ)
    (teams : D.teams ≤ n) (procs : D.processors = r) (fields : D.fields ≤ 2)
    (lit : D.literal = literal α n) (linkEq : D.link = link ξ D.teams n)
    (sites : r ≤ D.sites) (cover : D.sites ≤ r*n) (block : D.block = blockWidth slots D.sites)
    (pos : 0 < slots) (supply : r*D.literal ≤ slots) (slotCap : slots ≤ r*n)
    (desc : D.description ≤ D.literal/2) (entries : D.entries ≤ D.teams*D.sites)
    (tails : D.entries*D.description ≤ D.teams*r*(D.literal/2))
    (extra : gap ≤ n^2) (wide : 16*(logWidth r n+2) ≤ W) :
    let a := D.teams*D.sites
    let fresh := base+7*D.candidates
    let origin := GeometryAdvice.Allocation.dest fresh u k o b
    let stop := GeometryAdvice.Allocation.stop fresh u k o b W
    let p := bases origin m C D.entries
    m*3+RoutingOutputs.count m C D.entries a+((C+(D.entries+C))+37) ≤ o →
    stop ≤ 2*r*n → stop < 2^W →
    base+7*D.candidates ≤ origin ∧ controlsBase origin m C D.entries a+36 < 2^W ∧
      width n (1/5)+gap+D.entries*D.description ≤ 3*(r*n)^2 ∧
      Directory.ISA.wordBound (Directory.ISA.placementBound D p.privatePairs p.livePairs (3*(r*n)^2)) < 2^W := by
  intro a fresh origin stop p out small room
  have whole : controlsBase origin m C D.entries a+37 ≤ stop := by
    dsimp only [controlsBase,bases,RoutingOutputs.count] at out ⊢
    change _ ≤ origin+o+GeometryOutput.packetCount u k o b*W+GeometryOutput.packetCount u k o b
    omega
  have indices : p.privatePairs ≤ 2*r*n ∧ p.livePairs ≤ 2*r*n := by
    dsimp only [controlsBase,p,bases] at whole ⊢
    omega
  exact ⟨by dsimp only [origin,GeometryAdvice.Allocation.dest,GeometryAdvice.Allocation.temp,fresh]; omega,
    by omega,Directory.ISA.directory_slot_word_room D hn hr ha hx teams procs fields lit linkEq sites cover block
      pos supply slotCap desc entries tails indices extra wide⟩

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSeedBoxRate
section
/-! # Fixed common header and immutable body lengths for the original private tapes

The scalar field count of the body is linear in the initial fine-site and channel capacities.
Every wire operand is relative to this site. Its binary length therefore fits the ordinary
machine width uniformly in the number of processors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter Diagonal.ExternalSew
open private batch_mono from OAI.Fused.B0369x1

/-- Capacity of the private one-copy tape's relative addresses and its stored fine factors.
The incoming bank counts both ends of each possible directed channel and the single grouped port. -/
noncomputable def seedBoxCapacity (n r q depth degree : ℕ) :=
  5*seedSiteCapacity n r q depth + GridHosts.inputBlockWidth r n q depth +
    2*degree*seedChannelWidth n r q depth

/-- The actual padded route budget controls all relative indices in the one-copy body. -/
theorem seedBoxCapacity_le (n r q depth degree : ℕ) :
    seedBoxCapacity n r q depth degree ≤ (11+2*degree)*seedChannelWidth n r q depth := by
  have h := seed_capacity_le n r q depth
  unfold seedBoxCapacity
  nlinarith only [Nat.mul_le_mul_left 5 h.2,h.1]

private theorem box_bounds {n r q depth degree : ℕ} (hn : 8 ≤ n) (hr : 1 ≤ r)
    (cap : seedBoxCapacity n r q depth degree ≤ n) :
    BottomGridBank.bodyBudget (seedBoxCapacity n r q depth degree) ≤
      (4*(1+19*(11+2*degree)))*(seedChannelWidth n r q depth+1)*logWidth r n := by
  let C := seedChannelWidth n r q depth
  let K := seedBoxCapacity n r q depth degree
  let L := logWidth r n
  have bits := (Nat.size_le_size (max_le hn cap)).trans (CellMacro.Generator.size_le_logWidth n r hr)
  have length : 1 ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from Shortening.PublicCapacity.public_logWidth ..]
    exact (show 1 = Nat.clog 2 2 by decide).le.trans (Nat.clog_mono_right 2 (by nlinarith))
  have hcap := seedBoxCapacity_le n r q depth degree
  change K ≤ (11+2*degree)*C at hcap
  have hbase : 1+19*K ≤ (1+19*(11+2*degree))*(C+1) := by nlinarith only [hcap]
  have hbits : 2*(max 8 K).size+2 ≤ 4*L := by change (max 8 K).size ≤ L at bits; omega
  exact (Nat.mul_le_mul hbase hbits).trans_eq (by ring)

/-- Instantiate the original tape rate with the actual length formula for the stored
one-copy Boolean factors and the three-field weighted-occurrence sidecar. Both the
individual two-processor delivery and the simultaneous storage of every original site
hold for one common width fixed solely by the dimensions. -/
theorem eventually_padded_seed_description {α τ : ℝ} (hα : 0 < α) (hα' : α < 1/1000) (hτ : 0 < τ)
    (hτ' : τ < α/100) (q degree headerFactor : ℕ) [NeZero q] :
    ∃ ω B : ℝ, 0 < ω ∧ 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      (r:ℝ) ≤ 2^((n:ℝ)^ω) → ∀ depth : ℕ, depth+1 = initialDepth (Fin q) r n →
      let H := headerFactor*logWidth r n
      let cap := seedBoxCapacity n r q depth degree
      let dB := seedDescriptionWidth n r q depth H (BottomGridBank.bodyBudget cap)
      let V := GridHosts.tileCount q depth
      cap ≤ n ∧ (dB:ℝ) ≤ B*(n:ℝ)^(1/10+τ/20)*(logWidth r n:ℝ)^4 ∧
        ((V*dB : ℕ):ℝ) ≤ B*volume τ r n*(logWidth r n:ℝ)^4 ∧ dB ≤ literal α n/2 ∧
        ∀ K, K^epochs τ n * V * dB ≤ teams α τ K n*r*(literal α n/2) := by
  obtain ⟨u,hu,tapes⟩ := eventually_seed_tapes hα hα' hτ hτ' q 1
  let A := max headerFactor (4*(1+19*(11+2*degree)))
  obtain ⟨B,hB,rates⟩ := tapes A
  obtain ⟨v,hv,seed⟩ := eventually_seed_capacity q hτ
  obtain ⟨w,hw,poly⟩ := exists_polylog_budget 3 (show (0:ℝ)<1/10 by norm_num)
  let ω := min (min u v) w
  let C : ℝ := (11+2*(degree:ℝ))*((96*(4*q+1)+1:ℝ)*factor (Fin q))
  have hg := eventually_rpow_gap (show 1/10+τ/20+1/10 < (1:ℝ) by linarith) C
  refine ⟨ω,B,lt_min (lt_min hu hv) hw,hB,?_⟩
  filter_upwards [rates,seed,poly,hg,eventually_ge_atTop 8] with n rateN seedN polyN absorb hn
  intro r hr rmax depth hd H cap dB V
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have sm := (seedN r hr (batch_mono hn1 ((min_le_left _ _).trans (min_le_right _ _)) rmax) depth hd).1
  have log := polyN r hr (batch_mono hn1 (min_le_right _ _) rmax)
  have capBound : cap ≤ n := by
    apply (Nat.cast_le (α:=ℝ)).mp
    calc
      (cap:ℝ) ≤ (11+2*(degree:ℝ))*seedChannelWidth n r q depth := by exact_mod_cast seedBoxCapacity_le n r q depth degree
      _ ≤ C*(n:ℝ)^(1/10+τ/20)*(n:ℝ)^(1/10:ℝ) := by
        apply (mul_le_mul_of_nonneg_left sm (by positivity : 0 ≤ 11+2*(degree:ℝ))).trans
        dsimp only [C]
        calc
          _ = ((11+2*(degree:ℝ))*((96*(4*q+1)+1:ℝ)*factor (Fin q))*(n:ℝ)^(1/10+τ/20))*(logWidth r n:ℝ)^3 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left log (by positivity)
      _ = C*(n:ℝ)^(1/10+τ/20+1/10) := by rw [Real.rpow_add hn0 (1/10+τ/20) (1/10)]; ring
      _ ≤ _ := by simpa only [Real.rpow_one] using absorb
  have head : H ≤ A*(logWidth r n)^1 := by
    rw [pow_one]
    exact Nat.mul_le_mul_right _ (le_max_left ..)
  have body : BottomGridBank.bodyBudget cap ≤ A*(seedChannelWidth n r q depth+1)*(logWidth r n)^1 := by
    rw [pow_one]
    exact (box_bounds hn hr capBound).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right ..)))
  have run := rateN r hr (batch_mono hn1 ((min_le_left _ _).trans (min_le_left _ _)) rmax) depth hd H
    (BottomGridBank.bodyBudget cap)
  have one := run 1 head body
  exact ⟨capBound,one.1,one.2.1,one.2.2.1,fun K => (run K head body).2.2.2⟩

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSeedSewnCaps
section
/-!
# Sewn record budgets at the actual seed description and channel widths

The private one-copy payload includes the whole opaque padded description.
The sparse initial count uses only public names. One admissible processor
exponent controls both charges and all outer histories.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter Diagonal.ExternalSew
open scoped Classical

/-- Specializing the two sewn resource estimates to the true finite-cover
width and complete one-copy private descriptor, with integral copy, epoch and
cell thresholds. The fixed bound A may include the direction catalog and
the native per-record constants. -/
theorem eventually_seed_sewn_caps {α τ : ℝ} (hα : 0 < α) (hα' : α < 1/1000) (hτ : 0 < τ)
    (ht : τ < α/100) {fan C : ℕ} (hfan : 1 ≤ fan) (hc : 1 ≤ C)
    (fanGrowth : τ*Real.logb 2 fan ≤ α) (growth : τ*Real.logb 2 C ≤ α/10)
    (q degree headerFactor A : ℕ) [NeZero q] :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n:ℝ)^ω) →
      ∀ depth, depth+1 = initialDepth (Fin q) r n →
      let H := seedChannelWidth n r q depth
      let cap := seedBoxCapacity n r q depth degree
      let dB := seedDescriptionWidth n r q depth (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
      let b := width n α
      let T := epochs τ n
      ∀ BP BE : ℕ, BP ≤ A*b → BE ≤ A*b*(1+H+dB) →
        5*b*(C^T*BP) ≤ width n (1/100) ∧ 7*(C^T*BE) ≤ width n (1/5) ∧ BE ≤ width n (1/5) := by
  obtain ⟨u,hu,hw⟩ := eventually_seed_capacity q hτ
  obtain ⟨v,B,hv,hB,htape⟩ := eventually_padded_seed_description hα hα' hτ ht q degree headerFactor
  have hcr : 1 ≤ (C:ℝ) := by exact_mod_cast hc
  obtain ⟨z,hz,hbud⟩ := eventually_sewn_resources hα' hτ ht hfan fanGrowth hcr growth 4
  let A₁ := (96*(4*(q:ℝ)+1)+1)*factor (Fin q)
  have hA₁ : 0 ≤ A₁ := by dsimp [A₁]; positivity
  let A₂ := (A:ℝ)*(1+A₁+B)
  have hA₂ : 0 ≤ A₂ := by dsimp [A₂]; positivity
  refine ⟨min u (min v z),lt_min hu (lt_min hv hz),?_⟩
  filter_upwards [hw,htape,hbud A₂ hA₂,eventually_ge_atTop 1] with n hW hT hS hn
  intro r hr room depth level H cap dB b T BP BE hp he
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have mono (γ : ℝ) (hγ : min u (min v z) ≤ γ) : (r:ℝ) ≤ 2^((n:ℝ)^γ) :=
    room.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Real.rpow_le_rpow_of_exponent_le hn' hγ))
  have hH := (hW r hr (mono u (min_le_left ..)) depth level).1
  have hdB := (hT r hr (mono v ((min_le_right ..).trans (min_le_left ..))) depth level).2.1
  let L := (logWidth r n:ℝ)
  let N := (n:ℝ)^(1/10+τ/20)
  have hL : 1 ≤ L := by
    have h := Nat.clog_mono_right 2 (show 2 ≤ 2*n*r by nlinarith)
    change 1 ≤ (logWidth r n:ℝ)
    rw [Shortening.PublicCapacity.public_logWidth n r]
    exact_mod_cast ((by decide : 1 ≤ Nat.clog 2 2).trans h)
  have hN : 1 ≤ N := Real.one_le_rpow hn' (by linarith)
  have hH' : (H:ℝ) ≤ A₁*N*L^4 := hH.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide : 3 ≤ 4)) (by positivity))
  have hdB' : (dB:ℝ) ≤ B*N*L^4 := hdB
  have hsum : (1+H+dB:ℝ) ≤ (1+A₁+B)*(N*L^4) := by
    have h₁ : 1 ≤ N*L^4 := one_le_mul_of_one_le_of_one_le hN (one_le_pow₀ hL)
    nlinarith only [hH',hdB',h₁]
  have hA : (A:ℝ) ≤ A₂ := le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
  have pub : ((C^T*BP:ℕ):ℝ) ≤ A₂*(C:ℝ)^T*b := by
    push_cast
    have hp' : (BP:ℝ) ≤ A*b := by exact_mod_cast hp
    calc
      _ ≤ (C:ℝ)^T*(A₂*b) := mul_le_mul_of_nonneg_left (hp'.trans (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _))) (by positivity)
      _ = _ := by ring
  have mass : ((C^T*BE:ℕ):ℝ) ≤ A₂*(C:ℝ)^T*b*N*L^4 := by
    have he' : (BE:ℝ) ≤ A*b*(1+H+dB) := by exact_mod_cast he
    push_cast
    calc
      _ ≤ (C:ℝ)^T*((A:ℝ)*b*((1+A₁+B)*(N*L^4))) := by gcongr; exact he'.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
      _ = _ := by dsimp [A₂]; ring
  have h := hS r hr (mono z ((min_le_right ..).trans (min_le_right ..))) (C^T*BP) (C^T*BE) pub mass
  refine ⟨h.1,h.2,?_⟩
  have hpow : 0 < C^T := pow_pos (by omega) _
  exact ((Nat.le_mul_of_pos_left BE hpow).trans (Nat.le_mul_of_pos_left _ (by decide : 0<7))).trans h.2

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalEmitterCost
section
/-! # Cost of the terminal deck and routing emitter

The final catalog lookup uses one sparse table and one query per reserved
site. The same frame then supplies all cable, delivery, address and public
control words. The original history is read once by wire selection.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Cover Cover.AddressCircuit Crossing Packing Packing.CellAddressCircuit Packing.RoutingOutputs
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport VPVNP.VerifierNetwork GeometryFrameEncoding
open private padded lookup_poly from OAI.Fused.B0370x0

variable {I X Y Move : Type} [Fintype I] [Fintype X] [Fintype Y] [Fintype Move]
    {q d V E C b w L R n J o v reserve : ℕ} (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C)
    (cf : C ≤ 2^b)

omit [Fintype I] in
/-- Linear-in-rows cubic-in-word-length cost of the finite cover lookup. -/
theorem owner_cost (rows : C+V ≤ R) (hr : 0<R) (word : keyWidth q (d+1) ≤ L)
    (bits : b ≤ L) (logs : Nat.clog 2 R ≤ L) :
    (frame (V:=V) (E:=E) (w:=w) enum number cf Move).size ≤ 1000*R*(L+1)^3 := by
  have h := frame_size (V:=V) (E:=E) (w:=w) enum number cf Move
  have ord := (Nat.clog_mono_right 2 rows).trans logs
  exact h.trans ((Nat.mul_le_mul (padded rows hr) (lookup_poly word bits ord)).trans (by ring_nf; rfl))

omit [Fintype I] in
/-- Both immutable field bits and all dynamic source arrays contribute their
actual gate counts. The three slot-marker arrays and length-only control
fields are included. All remaining packet outputs contribute through rest. -/
theorem emitter_cost (p : Params) (vf : V ≤ 2^w) (host width : Fin n → ℕ)
    (name : ℕ → ℕ → ℕ) (hb : b ≤ w) (old : Fin J → Fin V)
    (aux : Frame ((X ⊕ Fin reserve) ⊕ Y) (Fin V × Fin w)) (read : RouteRows.Pins Move q (d+1) V E w → Y)
    (controls : Fin v → Fin (2^w)) (rest : Frame (Wires Move q d V E w b ⊕ Bool) (Outputs o w))
    (rows : 1+CellAddressCircuit.count V (E+p.slots) ((p.R+1)*p.sites) C + J + ((p.R+1)*p.sites) ≤ R)
    (word : keyWidth q (d+1) ≤ L) (widths : b ≤ L ∧ w ≤ L ∧ Nat.clog 2 R ≤ L) :
    let src := boundFrame enum number cf (Frame.initial (Sum.inr ∘ read)) aux
    let F := TerminalCells.fields (Move:=Move) (q:=q) (d:=d) (E:=E) vf cf host width
    let B := FieldExport.fields F p name
    let em := terminalEmitter B hb old id (withPrivateViews B old (withControls controls rest)) (withSewnFields src)
    em.size ≤ aux.size + rest.size + 16000*R*(L+1)^3 + 4 := by
  intro src F B em
  have base : 1+(((E+p.slots+C)+(V+C))+(((E+p.slots+(E+p.slots))+(p.R+1)*p.sites)+C))+J+(p.R+1)*p.sites ≤ R := rows
  have lookup := owner_cost (V:=V) (E:=E) (w:=w) (Move:=Move) enum number cf
    (show C+V ≤ R by omega) (by omega) word widths.1 widths.2.2
  have source := boundFrame_size enum number cf
    (Frame.initial (Sum.inr ∘ read) : Frame ((X ⊕ Fin reserve) ⊕ Y) _) aux
  have total := sewn_export_size p F src name hb old (withControls controls rest) rows
    ⟨widths.2.1,widths.1,widths.2.1,widths.2.2⟩
  simp only [Frame.initial_size,Nat.zero_add] at source
  simp only [terminalEmitter,Frame.subst_size,Frame.select_size,em]
  simp only [Frame.subst_size,withControls_size] at total
  change (withSewnFields src).size+(full B hb old id (withPrivateViews B old (withControls controls rest))).size ≤
    src.size+2+rest.size+15000*R*(L+1)^3 at total
  change src.size ≤ aux.size+_+2 at source
  have both : 1000*R*(L+1)^3+15000*R*(L+1)^3 = 16000*R*(L+1)^3 := by ring
  omega

/-- The actual interpreter output-word count includes the cable triples,
placement pairs, private-size views, immutable controls, and remaining
packet words. Its routing contribution is bounded by the same rectangle. -/
theorem output_count {s m n C J A v o R : ℕ}
    (rows : 1+CellAddressCircuit.count s m n C+J+A ≤ R) :
    3*m+(RoutingOutputs.count m C J A+((C+(J+C))+(v+o))) ≤ 3*R+v+o := by
  unfold CellAddressCircuit.count at rows
  unfold RoutingOutputs.count
  omega

/-- The actual quaternion-word key and both pointer widths are polylogarithmic
in the selected team parameters, even when most reserved site rows are vacant. -/
theorem sorting_width (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] {r n R d : ℕ} (hr : 1≤r) (hn : 1≤n)
    (tiles : Fintype.card (I → Deck (d+1)) ≤ R) (space : R ≤ r*n) :
    let H := TeamScales.logWidth r n
    let K := (360*Fintype.card I+60)*H
    keyWidth (Fintype.card I) (d+1) ≤ K ∧ 60*H ≤ K ∧ Nat.clog 2 R ≤ K := by
  classical
  intro H K
  have budget : Nat.clog 2 R ≤ H := by
    change Nat.clog 2 R ≤ TeamScales.logWidth r n
    rw [Shortening.PublicCapacity.public_logWidth]
    exact Nat.clog_mono_right 2 (space.trans (by nlinarith only [Nat.zero_le (r*n)]))
  have hH : 1≤H := by
    change 1 ≤ TeamScales.logWidth r n
    rw [Shortening.PublicCapacity.public_logWidth]
    exact (by decide : 1≤Nat.clog 2 2).trans (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hr hn]))
  have hdepth := Shortening.PublicPopulation.depth_le_clog_tiles I (d+1)
  have hsort := (Nat.clog_mono_right 2 tiles).trans budget
  have hd : d+2 ≤ 4*H := by omega
  have hkey := Nat.mul_le_mul_left (90*Fintype.card I) hd
  have eq : keyWidth (Fintype.card I) (d+1) = 90*Fintype.card I*(d+2) := by
    dsimp [keyWidth,Cover.AddressCircuit.width]; ring
  have base : 60*H ≤ K := Nat.mul_le_mul_right _ (Nat.le_add_left ..)
  have tail : H ≤ 60*H := Nat.le_mul_of_pos_left H (by decide)
  refine ⟨?_,base,budget.trans (tail.trans base)⟩
  rw [eq]
  exact hkey.trans (by dsimp only [K]; rw [Nat.add_mul]; nlinarith only [Nat.zero_le H])

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalPacketCost
section
/-! # One Boolean emitter for routing and the ordered sparse cell packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Cover Cover.AddressCircuit Crossing Packing Packing.CellAddressCircuit Packing.RoutingOutputs
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport VPVNP.VerifierNetwork GeometryFrameEncoding
open CellPacketGeometry CellPacketGeometry.LiveWords

variable {I X Y Move EPin IPin Orig HistoryPins : Type} [Fintype HistoryPins] [Fintype I] [Fintype X] [Fintype Y] [Fintype Move]
  [Fintype EPin] [Fintype IPin] {q d V E C PC b w L R n J v reserve s k a : ℕ}
  (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C) (cf : C ≤ 2^b)
  (p : Params) (vf : V ≤ 2^w) (host width : Fin n → ℕ)
  (name : ℕ → ℕ → ℕ) (hb : b ≤ w) (old : Fin J → Fin V)
  (aux : Frame ((X ⊕ Fin reserve) ⊕ Y) (Fin V × Fin w)) (read : RouteRows.Pins Move q (d+1) V E w → Y)
  (controls : Fin v → Fin (2^w)) (keep : Frame ((X ⊕ Fin reserve) ⊕ Y) HistoryPins)
  (T : Template EPin IPin Orig s PC)
  (up : Frame ((Wires Move q d V E w b ⊕ Bool) ⊕ HistoryPins) (Base s k w EPin IPin))
  (anchors : Frame ((Wires Move q d V E w b ⊕ Bool) ⊕ HistoryPins) (Fin s × Fin a)) (baseOwner : Fin s → Fin PC)
  (pin : Orig → T.Fields) (pad : s < 2^a) (dest H : ℕ)

local notation "rest" => T.orderedFrame up anchors baseOwner pin pad dest H
local notation "packetWords" => Total T.publicDepth T.chunkDepth
local notation "sites" => (p.R+1)*p.sites
local notation "cables" => E+p.slots
local notation "words" => cables*3+(RoutingOutputs.count cables C J sites+((C+(J+C))+(v+packetWords)))
local notation "src" => boundFrame enum number cf (Frame.initial (Sum.inr ∘ read)) aux
local notation "F" => TerminalCells.fields (Move:=Move) (q:=q) (d:=d) (E:=E) vf cf host width
local notation "B" => FieldExport.fields F p name

omit [Fintype I] in
/-- Actual retained-emitter cost for any joint packet program. In particular
the packet may share a single evaluation of its historical and final-row
feeds. Its gate count and output arity appear once each. -/
theorem retainedPacket_bits {o : ℕ} (packet : Frame ((Wires Move q d V E w b ⊕ Bool) ⊕ HistoryPins) (Outputs o w))
    (rows : 1+CellAddressCircuit.count V cables sites C+J+sites ≤ R)
    (key : keyWidth q (d+1) ≤ L) (widths : b ≤ L ∧ w ≤ L ∧ Nat.clog 2 R ≤ L) :
    let output := cables*3+(RoutingOutputs.count cables C J sites+((C+(J+C))+(v+o)))
    let emitted := Retained.emitter B hb old id (Retained.privateControls B old controls packet) (withSewnFields src) keep
    emitted.size+output*w ≤ aux.size+keep.size+packet.size+16000*R*(L+1)^3+4+(3*R+v+o)*w := by
  intro output emitted
  let view := packet.subst (Frame.initial (Sum.elim id (fun _ : HistoryPins => Sum.inr false)))
  let common := terminalEmitter B hb old id (withPrivateViews B old (withControls controls view)) (withSewnFields src)
  have shares : emitted.size = keep.size+common.size := by
    dsimp only [emitted]
    rw [Retained.emitter_size,Retained.privateControls_size]
    simp [common,terminalEmitter,RoutingOutputs.full,withPrivateViews,withControls_size,view]
    omega
  have size : view.size = packet.size := by simp [view]
  have legacy := emitter_cost (Move:=Move) enum number cf p vf host width name hb old aux read controls view rows key widths
  change common.size ≤ aux.size+view.size+16000*R*(L+1)^3+4 at legacy
  have arity : output ≤ 3*R+v+o := by
    simpa only [output,Nat.mul_comm 3 cables] using (output_count (v:=v) (o:=o) rows)
  have wordCost := Nat.mul_le_mul_right w arity
  omega

/-- The genuine pre-lowering Boolean emitter. The real cumulative history pins and the current terminal
field bus are both computed from the same public input. The packet gate DAG is joined to the real routing,
private-view and control words in the same native output table. -/
noncomputable def packetEmitter : Frame ((X ⊕ Fin reserve) ⊕ Y) (Fin words × Fin w) :=
  Retained.emitter B hb old id (Retained.privateControls B old controls rest) (withSewnFields src) keep

local notation "em" => packetEmitter enum number cf p vf host width name hb old aux read controls keep T
  up anchors baseOwner pin pad dest H

omit [Fintype I] in
/-- Gate and output-bit count of the single actual emitter. Its public-volume
term charges the sparse source words before padding and their expression nodes. -/
theorem packetEmitter_size
    (rows : 1+CellAddressCircuit.count V cables sites C+J+sites ≤ R)
    (key : keyWidth q (d+1) ≤ L) (widths : b ≤ L ∧ w ≤ L ∧ Nat.clog 2 R ≤ L)
    (wk : k≤L) (wa : a≤L) (wp : T.publicDepth≤L) (wd : T.chunkDepth≤L)
    (wb : T.recordDepth≤L) (wh : Nat.clog 2 (s+PC) ≤ L) :
    (em).size+words*w ≤ aux.size+keep.size+up.size+anchors.size+
      (20000*R+250050*T.publicVolume+v)*(L+1)^3 := by
  have route := retainedPacket_bits enum number cf p vf host width name hb old aux read controls keep rest rows key widths
  have packet := T.orderedFrame_cubic up anchors baseOwner pin pad dest H L wk widths.2.1 wa wp wd wb wh
  have ones : 1 ≤ (L+1)^3 := Nat.succ_le_of_lt (pow_pos (by omega) _)
  have hw : w ≤ (L+1)^3 := widths.2.1.trans (by nlinarith [Nat.zero_le (L^2),Nat.zero_le (L^3)])
  have num : (3*R+v+packetWords)*w ≤ (3*R+v+20*T.publicVolume)*(L+1)^3 :=
    Nat.mul_le_mul (Nat.add_le_add_left T.output_linear _) hw
  change (em).size+words*w ≤ aux.size+keep.size+(rest).size+16000*R*(L+1)^3+4+(3*R+v+packetWords)*w at route
  have add : 4 ≤ 4*R*(L+1)^3 := by
    have hr : 1 ≤ R := by omega
    calc
      4 = 4*1*1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hr) ones
  calc
    _ ≤ aux.size+keep.size+up.size+anchors.size+250000*T.publicVolume*(L+1)^3+
        16000*R*(L+1)^3+4+(3*R+v+20*T.publicVolume)*(L+1)^3 := by omega
    _ ≤ _ := by
      simp only [Nat.add_mul,Nat.mul_assoc] at add ⊢
      omega

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnFragmentMaximal
section
/-! # Public sparse circuit for the maximal exterior sewing intervals

Starting with unordered physical fragments, the circuit removes empty rows,
sorts by site and old start, combines every continuing translation or zero
clamp, and canonicalizes the absent-source word. All fields of a maximal row
are carried in its first physical slot in the sorted order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork

variable {n w old next : ℕ}

/-- Complete sparse maximal-run compiler, including physical sorting and clamp formatting. -/
noncomputable def maximal (n w : ℕ) : Frame (Pin n w) (Pin n w) :=
  ((canonical n w).subst (scan (pair w) n)).subst (sortedFrame n w)

/-- The raw gate count is linear in the number of physical fragment slots and cubic
in the public word width plus the logarithm of the sparse rectangle. -/
theorem maximal_size (n w : ℕ) : (maximal n w).size ≤
    3000*(n+1)*(w + Nat.clog 2 n + 1)^3 := by
  let W := w + Nat.clog 2 n + 1
  have pos : 1 ≤ W := by dsimp [W]; omega
  have hw : w+1 ≤ W := by dsimp [W]; omega
  have hlog : Nat.clog 2 n ≤ W := by dsimp [W]; omega
  have q : W^2 ≤ W^3 := Nat.pow_le_pow_right pos (by decide)
  have l : W ≤ W^3 := by simpa using Nat.pow_le_pow_right pos (by decide : 1≤3)
  have a : n*(2+4*w)*(30*w+6) ≤ 120*(n+1)*W^3 := by
    have row : 2+4*w ≤ 4*W := by omega
    have flag : 30*w+6 ≤ 30*W := by omega
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ _) row) flag).trans
      ((by ring : (n+1)*(4*W)*(30*W) = 120*(n+1)*W^2).trans_le (Nat.mul_le_mul_left _ q))
  have b : 2*(n+1)*(6*w+4)*2 ≤ 24*(n+1)*W^3 := by
    have row : 6*w+4 ≤ 6*W := by omega
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (2*(n+1)) row)).trans
      ((by ring : 2*(n+1)*(6*W)*2 = 24*(n+1)*W).trans_le (Nat.mul_le_mul_left _ l))
  have c : (Nat.clog 2 n)^2 * (2*(n+1)*(24*(6*w+4)+1)) ≤ 290*(n+1)*W^3 := by
    have row : 24*(6*w+4)+1 ≤ 145*W := by omega
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left hlog 2) (Nat.mul_le_mul_left _ row)).trans_eq (by ring)
  have d : n*(pair w).size ≤ 2000*(n+1)*W^3 := by
    exact (Nat.mul_le_mul (Nat.le_succ _) ((pair_size_quadratic w).trans (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left hw 2).trans q)))).trans_eq (by simp only [Nat.succ_eq_add_one]; ring)
  have f : n*(2+4*w)*3 ≤ 12*(n+1)*W^3 := by
    have row : 2+4*w ≤ 4*W := by omega
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_succ _) row)).trans
      ((by ring : (n+1)*(4*W)*3 = 12*(n+1)*W).trans_le (Nat.mul_le_mul_left _ l))
  unfold maximal
  rw [Frame.subst_size,Frame.subst_size]
  apply (Nat.add_le_add (sortedFrame_size n w) (Nat.add_le_add (scan_size _ n) canonical_size)).trans
  change _ ≤ 3000*(n+1)*W^3
  calc _ ≤ 120*(n+1)*W^3 + 24*(n+1)*W^3 + 290*(n+1)*W^3 + (2000*(n+1)*W^3 + 12*(n+1)*W^3) :=
             Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a b) c) (Nat.add_le_add d f)
       _ ≤ _ := by rw [show 3000*(n+1)*W^3 = 3000*((n+1)*W^3) by ring]; simp only [Nat.mul_assoc]; omega

/-- A clamped row has a zero source word on its actual public output wires. -/
theorem maximal_clamp (x : Pin n w → Bool) (i : Fin n) (off : (maximal n w).eval x (i,.inl true)=false) :
    word (fun j => (maximal n w).eval x (i,j)) 3 = 0 := by
  simp only [maximal,Frame.subst_eval] at off ⊢
  exact canonical_clamp _ i off

/-- The physical output has exactly the sparse, chronologically coalesced list. -/
theorem maximal_list (x : Pin n w → Bool) (fit : ∀ a ∈ list x, 0 < a.run.width → a.Fits w) :
    list ((maximal n w).eval x) = coalesce (list ((sortedFrame n w).eval x)) := by
  let y := (sortedFrame n w).eval x
  have correct := sortedFrame_values x
  have compact : Compact y := fun i j hij live => (correct.compact i).mpr (Nat.lt_of_le_of_lt hij ((correct.compact j).mp live))
  have hfit (a) (ha : a ∈ list y) := List.mem_filter.mp (correct.perm.subset ha)
  have allFit (a) (ha : a ∈ list y) := fit a (hfit a ha).1 (of_decide_eq_true (hfit a ha).2)
  have output : (maximal n w).eval x = (canonical n w).eval ((scan (pair w) n).eval y) := by
    funext i
    simp [maximal,Frame.subst_eval,y]
  rw [output,canonical_list]
  exact (scan_state _ (pair_spec w) n y compact allFit).1

/-- Each actual site sees precisely its mathematical maximal partial translations.
The raw rectangle may interleave arbitrary owners, and empty fragments are ignored. -/
theorem maximal_siteRuns (x : Pin n w → Bool) (fit : ∀ a ∈ list x, 0 < a.run.width → a.Fits w)
    (v : ℕ) (read : Fin old → Option (Fin next)) (roster : List Interval)
    (rows : (siteRuns v (list x)).Perm roster) (tiles : Partition old 0 roster)
    (good : ∀ p ∈ roster, Good read p) :
    siteRuns v (list ((maximal n w).eval x)) = intervals read := by
  rw [maximal_list x fit]
  exact (sortedFrame_values x).coalesced_siteRuns v read roster rows tiles good

/-- The true input may be supplied solely as an unordered, uniquely covering physical
roster. No predecessor bit is an input pin to the coalescing circuit. -/
theorem maximal_siteRuns_of_cover (x : Pin n w → Bool) (fit : ∀ a ∈ list x, 0 < a.run.width → a.Fits w)
    (v : ℕ) (read : Fin old → Option (Fin next)) (cover : Covers (siteRuns v (list x)) read)
    (one : UniqueCover old (siteRuns v (list x))) :
    siteRuns v (list ((maximal n w).eval x)) = intervals read := by
  rw [maximal_list x fit]
  exact (sortedFrame_values x).coalesced_siteRuns_of_cover v read cover.oldFit one
    (fun p hp j hj k hk => cover.agrees p hp j hj k hk)

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnFragmentOwnerBounds
section
/-! # Attained owners and exclusive address bounds of the sparse sewing stream

Every enabled raw fragment is read from its site's partial map. Sorting drops empty
fragments. A merge carries the left owner and the exclusive endpoints of its continuing
right fragment, so every emitted interval has a real site and both ends fit the word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open private coalesce_sites from OAI.Fused.B0364

variable {V : Type*} {w n : ℕ}

/-- The enable flag identifies an actual member of the decoded chronological list. -/
theorem active_mem {x : Pin n w → Bool} {i : Fin n} (live : active x i = true) : parse x i ∈ list x := by
  apply List.mem_filterMap.mpr
  exact ⟨i,List.mem_finRange i,by simp [live]⟩

/-- A fragment in the global array occurs at its owner without changing any interval fields. -/
theorem mem_at_owner {L : List Parsed} {a : Parsed} (ha : a ∈ L) {v : ℕ} (owner : a.site=v) :
    a.run ∈ siteRuns v L := by
  apply List.mem_filterMap.mpr
  exact ⟨a,ha,by simp [owner]⟩

/-- Each merged owner was already present in the original stream. The selected witness is
an actual input occurrence; the merged interval itself may be wider than that occurrence. -/
theorem coalesce_owner {L : List Parsed} {r : Parsed} (hr : r ∈ coalesce L) :
    ∃ a ∈ L, a.site = r.site := by
  have mem := (coalesce_sites L).subset (List.mem_map.mpr ⟨r,hr,rfl⟩)
  exact List.mem_map.mp mem

/-- The two exclusive addresses used by the comparison circuit fit whenever this true
owner's old and new incidence extents fit the word. This also applies to zero-width rows. -/
theorem fits_at_owner {L : List Parsed} {a : Parsed} (ha : a ∈ L) {key old next : ℕ}
    (owner : a.site = key) {read : Fin old → Option (Fin next)}
    (cover : Covers (siteRuns key L) read) (oldRoom : old < 2^w) (newRoom : next < 2^w) : a.Fits w := by
  have mem := mem_at_owner ha owner
  exact ⟨(cover.oldFit _ mem).trans_lt oldRoom,fun j hj => (cover.newFit _ mem j hj).trans_lt newRoom⟩

variable (key : V → ℕ) (old next : V → ℕ) (read : ∀ v, Fin (old v) → Option (Fin (next v)))

/-- Pointwise fit for all enabled raw occurrences, extracted from the true per-site covers. -/
theorem raw_fits {L : List Parsed} (owned : ∀ a ∈ L, ∃ v, a.site=key v)
    (cover : ∀ v, Covers (siteRuns (key v) L) (read v))
    (oldRoom : ∀ v, old v < 2^w) (newRoom : ∀ v, next v < 2^w) :
    ∀ a ∈ L, a.Fits w := by
  intro a ha
  obtain ⟨v,hv⟩ := owned a ha
  exact fits_at_owner ha hv (cover v) (oldRoom v) (newRoom v)

/-- The actual sorter exposes a positive input witness for every coalesced owner's word,
and the exclusive ends of its merged interval fit the public word width. Only the retained
positive raw fragments need valid owner keys and bounds. -/
theorem Sorted.coalesced_owner_fits {x y : Pin n w → Bool} (h : Sorted x y)
    (owned : ∀ a ∈ list x, 0 < a.run.width → ∃ v, a.site=key v)
    (fit : ∀ a ∈ list x, 0 < a.run.width → a.Fits w) {r : Parsed} (hr : r ∈ coalesce (list y)) :
    (∃ a ∈ list x, 0<a.run.width ∧ a.site=r.site) ∧ (∃ v, r.site=key v) ∧ r.Fits w := by
  have real {a : Parsed} (ha : a ∈ list y) : a ∈ list x ∧ 0 < a.run.width := by
    obtain ⟨mem,on⟩ := List.mem_filter.mp (h.perm.subset ha)
    exact ⟨mem,of_decide_eq_true on⟩
  obtain ⟨a,ha,site⟩ := coalesce_owner hr
  have src := real ha
  obtain ⟨v,hv⟩ := owned a src.1 src.2
  exact ⟨⟨a,src.1,src.2,site⟩,⟨v,site.symm.trans hv⟩,coalesce_fits (fun p hp => fit p (real hp).1 (real hp).2) r hr⟩

/-- A sorted stream produced from complete physical covers needs no separate arithmetic
or owner assumptions on its coalesced output. -/
theorem Sorted.covered_owner_fits {x y : Pin n w → Bool} (h : Sorted x y)
    (owned : ∀ a ∈ list x, ∃ v, a.site=key v)
    (cover : ∀ v, Covers (siteRuns (key v) (list x)) (read v))
    (oldRoom : ∀ v, old v < 2^w) (newRoom : ∀ v, next v < 2^w) {r : Parsed}
    (hr : r ∈ coalesce (list y)) : (∃ v, r.site=key v) ∧ r.Fits w :=
  (h.coalesced_owner_fits key (fun a ha _ => owned a ha)
    (fun a ha _ => raw_fits key old next read owned cover oldRoom newRoom a ha) hr).2

/-- Every enabled row of the actual sort/merge frame is owned by a genuine site and
contains two valid exclusive addresses. This is the owner condition consumed by the
frozen-tape image at the sewn state. -/
theorem maximal_active_owner_fits (x : Pin n w → Bool)
    (owned : ∀ a ∈ list x, ∃ v, a.site=key v)
    (cover : ∀ v, Covers (siteRuns (key v) (list x)) (read v))
    (oldRoom : ∀ v, old v < 2^w) (newRoom : ∀ v, next v < 2^w) (i : Fin n)
    (live : active ((maximal n w).eval x) i = true) :
    let r := parse ((maximal n w).eval x) i
    (∃ v, r.site=key v) ∧ r.Fits w := by
  intro r
  have fit := raw_fits key old next read owned cover oldRoom newRoom
  have member : r ∈ list ((maximal n w).eval x) := active_mem live
  rw [maximal_list x (fun a ha _ => fit a ha)] at member
  exact (sortedFrame_values x).covered_owner_fits key old next read owned cover oldRoom newRoom member

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI
end
