-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0309x0
import OAI.Fused.B0297x0
import OAI.Fused.B0358
import OAI.Fused.B0296
import OAI.Fused.B0239
import OAI.Fused.B0353x0
import OAI.Fused.B0341
import OAI.Fused.B0299x2
import OAI.Fused.B0266x0
import OAI.Computability.BorderVNP.CubeScatterCheckedPayload
import OAI.Fused.B0368x0
import OAI.Computability.BorderVNP.CubeTeamOwnedArenaFacts
import OAI.Fused.B0382x0
import OAI.Fused.B0270x0

-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingOperands
section
/-! # The padding verifier's operands in the actual primary and secondary headers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA RoutingISA.CubeHeaderInstall VPVNP.BurstRAM DiagonalResidueRAM Tally

/-- Native allocations whose pointers are read from the literal primary extension. -/
structure Pointers where
  /-- The base-d powers array. -/
  powers : ℕ
  /-- One owner number per grouping symbol. -/
  owners : ℕ
  /-- One occupied width per directed pair. -/
  widths : ℕ
  /-- Three native address fields per directed pair. -/
  triples : ℕ
  /-- First word of the complete singleton reservation. -/
  singles : ℕ

/-- Padding and host-scatter extension fields shared by the actual 81-word decoder. -/
def Pointers.operand (P : Pointers) (n d b h K s : ℕ) : ℕ → Option ℕ
  | 56 => some (d^(n+1)) | 57 => some P.widths | 62 => some P.powers | 77 => some P.owners
  | 88 => some P.singles | 91 => some P.triples | 93 => some (bankWidth n b h K s)
  | 94 => some (selectorWidth n K h) | _ => none

/-- Decode any of these eight real scalar words through both overlays in the supplied
literal stream. This lemma also applies when another frame builder spells the same words. -/
theorem Pointers.resident_at {w : ℕ} (P : Pointers) (pub : Arg → Word w) (m : Memory w)
    (old : Fin 81 → Word w) (fresh profile gates outputs width off ell d n blocks b h K s : ℕ)
    {field v : ℕ}
    (installed : ∀ j : Fin 81, 31+j.val=field → m ((pub 0).val+31+j.val) =
      jointFields old fresh profile gates outputs width off ell d n blocks b h s j)
    (literal : ∀ j : Fin 81, ∀ v, P.operand n d b h K s (31+j.val) = some v → (old j).val = v)
    (chosen : P.operand n d b h K s field = some v) :
    readings m ((pub 0).val+field) = v := by
  have active : field ∈ [56,57,62,77,88,91,93,94] := by unfold operand at chosen; split at chosen <;> simp_all
  have bounds : 31 ≤ field ∧ field ≤ 111 := by simp at active; omega
  let j : Fin 81 := ⟨field-31,by omega⟩
  have e : j.val+31 = field := by dsimp [j]; omega
  have raw := installed j (by omega)
  unfold jointFields at raw
  rw [GeometryAdvice.Allocation.fields_other _ _ _ _ _ _ _ _ j (by simp [e] at active ⊢; omega),
    pinFields_other _ _ _ _ _ _ _ _ j (by simp [e] at active ⊢; omega)] at raw
  have addr : (pub 0).val+31+j.val = (pub 0).val+field := by omega
  rw [addr] at raw
  exact (congrArg Fin.val raw).trans (literal j v (by simpa only [Nat.add_comm 31,e] using chosen))

/-- Read from a complete freshly installed extension. -/
theorem Pointers.resident {w : ℕ} (P : Pointers) (pub : Arg → Word w) (m : Memory w)
    (old : Fin 81 → Word w) (fresh profile gates outputs width off ell d n blocks b h K s : ℕ)
    (installed : ∀ j : Fin 81, m ((pub 0).val+31+j.val) =
      jointFields old fresh profile gates outputs width off ell d n blocks b h s j)
    (literal : ∀ j : Fin 81, ∀ v, P.operand n d b h K s (31+j.val) = some v → (old j).val = v)
    {field v : ℕ} (chosen : P.operand n d b h K s field = some v) :
    readings m ((pub 0).val+field) = v :=
  Pointers.resident_at P pub m old fresh profile gates outputs width off ell d n blocks b h K s (fun j _ => installed j) literal chosen

/-- The dynamic declaration decoder preserves its static block-count and packet pointer,
including when either packet rectangle is empty. -/
theorem secondary_banks (stat : CubeHeaderInstall.Inputs) (n bits broadcast : ℕ) (old : ℕ → ℕ) :
    let final := (stat.decoder broadcast).finalImage (stat.image n bits old)
    final (stat.header+7) = stat.blocks ∧ final (stat.header+8) = stat.packetBase := by
  intro final
  have preserve (j : ℕ) (lo : 7 ≤ j) (hi : j ≤ 8) :
      final (stat.header+j) = stat.value n bits j := by
    change (stat.decoder broadcast).finalImage _ _ = _
    rw [HeaderDecode.Layout.finalOutside _ _ (by change _ ≠ stat.header+5; omega)
      (Or.inl (by change _ < stat.header+13+stat.entries; omega))
      (Or.inl (by change _ < stat.header+13+2*stat.entries; omega))]
    simp [Inputs.image,show stat.header+j < stat.header+13 by omega]
  exact ⟨preserve 7 le_rfl (by decide),preserve 8 (by decide) le_rfl⟩

/-- Read the selected coordinate divisor from the actual image of the native powers install. -/
theorem installed_power {n d base : ℕ} (old : ℕ → ℕ) (i : Fin (n+1)) :
    CubePowers.image d base (n+1) old (base+i.val) = d^i.val := by simp [CubePowers.image,i.isLt]

end Cube.Padding

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingPublished
section
/-! # Recovering the native padding layout from the literal and computed frame words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA RoutingISA.CubeHeaderInstall VPVNP.BurstRAM Tally

/-- Inputs of the geometry allocation used by the genuine joint extension. -/
structure Bootstrap (w : ℕ) where
  /-- Base of the geometry allocation. -/
  fresh : ℕ
  /-- Encoded profile length. -/
  profile : ℕ
  /-- Number of emitted geometry gates. -/
  gates : ℕ
  /-- Number of gathered geometry outputs. -/
  outputs : ℕ
  /-- Encoding width of a geometry word. -/
  width : ℕ
  /-- Geometry stream offset and length. -/
  off : ℕ
  /-- Length of the geometry stream. -/
  ell : ℕ
  /-- Caller-supplied extension before the geometry and cube scalar overlays. -/
  old : Fin 81 → Word w

variable {w n d blocks b h K s : ℕ}

/-- The actual secondary header allocated by the geometry program. -/
def Bootstrap.stat (B : Bootstrap w) (d n blocks b h s : ℕ) :=
  geometryInputs B.fresh B.profile B.gates B.outputs B.width w d n blocks b h s

/-- The actual literal array decoded by the primary extension routine. -/
def Bootstrap.extension (B : Bootstrap w) (d n blocks b h s : ℕ) :=
  jointFields B.old B.fresh B.profile B.gates B.outputs B.width B.off B.ell d n blocks b h s

/-- Native table and bank layout in terms of the scalar geometry and placed allocations. -/
def Pointers.layout (P : Pointers) (frame team packet : ℕ) (axis : Fin (n+1)) (d blocks b h K s : ℕ) : Layout :=
  ⟨frame,d,d^(n+1),d^axis.val,P.owners,P.widths,P.triples,P.singles,packet,blocks,h*b,
    bankWidth n b h K s,selectorWidth n K h,team⟩

/-- Primary extension slots read by the padding routine. -/
def fixedFields : List ℕ := [56,57,59,61,62,63,77,88,91,93,94]

/-- Concrete readouts of the ordinary boot, joint literal array, decoded declaration and power install.
They may be transported to a later memory by agreement at their displayed addresses. -/
structure Published (P : Pointers) (B : Bootstrap w) (pub : Arg → Word w) (m : Memory w)
    (team : ℕ) (axis : Fin (n+1)) (d blocks b h K s : ℕ) : Prop where
  /-- The team number at primary word zero. -/
  core : readings m (readings pub 0) = team
  /-- The eleven literal words read by the verifier survive to its entry. -/
  extended : ∀ j : Fin 81, 31+j.val ∈ fixedFields → m ((pub 0).val+31+j.val) = B.extension d n blocks b h s j
  /-- The eight designated literal words in the caller's physical arena extension. -/
  literal : ∀ j : Fin 81, ∀ v, P.operand n d b h K s (31+j.val) = some v → (B.old j).val = v
  /-- Actual chosen coordinate in the returned dynamic declaration. -/
  axisWord : readings m ((B.stat d n blocks b h s).header+5) = axis.val
  /-- The two secondary words in the image returned by `prepare_after_geometry`. -/
  secondary : ∃ broadcast old, ∀ j ∈ [7,8],
    let stat := B.stat d n blocks b h s
    readings m (stat.header+j) = (stat.decoder broadcast).finalImage (stat.image n (selectorWidth n K h) old) (stat.header+j)
  /-- The selected power-table word from the complete native powers install. -/
  power : ∃ old, readings m (P.powers+axis.val) = CubePowers.image d P.powers (n+1) old (P.powers+axis.val)

/-- The numeric room supplied by the two genuine startup passes, including both loop bounds. -/
structure Bootstrap.Room (B : Bootstrap w) (P : Pointers) (pub : Arg → Word w) (d n blocks b h K s : ℕ) : Prop where
  /-- Verified secondary header allocation and primary frame extent. -/
  install : (B.stat d n blocks b h s).Fits w n (selectorWidth n K h) (readings pub 0)
  /-- Word for the geometry profile length. -/
  profile : B.profile < 2^w
  /-- Word for the actual block width. -/
  block : h*b < 2^w
  /-- Extent of the powers installation. -/
  powers : P.powers+(n+1) ≤ 2^w
  /-- The runtime pair counter including its last value. -/
  square : d^(n+1)*d^(n+1) < 2^w

/-- Reading the actual prepared frame gives precisely the physical layout, and all
addresses used by the fixed setup are representable. -/
theorem Published.decode {P : Pointers} {B : Bootstrap w} {pub : Arg → Word w} {m : Memory w}
    {team : ℕ} {axis : Fin (n+1)} (words : Published P B pub m team axis d blocks b h K s)
    (room : B.Room P pub d n blocks b h K s) :
    let stat := B.stat d n blocks b h s
    Layout.fromFrame (readings pub 0) (readings m) =
      P.layout (readings pub 0) team stat.packetBase axis d blocks b h K s ∧
    HeaderFits w (readings pub 0) (readings m) := by
  intro stat
  have take (f v : ℕ) (hh : P.operand n d b h K s f = some v) :=
    P.resident_at pub m B.old B.fresh B.profile B.gates B.outputs B.width B.off B.ell d n blocks b h K s
      (fun j eq => words.extended j (by rw [eq]; unfold Pointers.operand at hh; split at hh <;> simp_all [fixedFields]))
      words.literal hh
  have z := take 56 _ rfl
  have wi := take 57 _ rfl
  have po := take 62 _ rfl
  have ow := take 77 _ rfl
  have si := take 88 _ rfl
  have tr := take 91 _ rfl
  have bw := take 93 _ rfl
  have sw := take 94 _ rfl
  have scalar (k v : ℕ) (hk : k ∈ fixedFields)
      (chosen : CubeHeaderInstall.operand stat.header d (n+1) (h*b) blocks B.profile
        (Physical.declarationCap n d blocks b h s) k = some v) (fit : v < 2^w) :
      readings m ((pub 0).val+k) = v :=
    resident_operand_at pub m B.old B.fresh B.profile B.gates B.outputs B.width B.off B.ell d n blocks b h s
      (fun j eq => words.extended j (eq ▸ hk)) chosen fit
  have hd : readings m (readings pub 0+59) = d := by
    apply scalar 59 d (by decide) rfl
    have hs : d*d < 2^w := room.install.square
    by_cases zero : d=0
    · simp [zero]
    · exact (Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero zero)).trans_lt hs
  have head : readings m (readings pub 0+63) = stat.header := by
    apply scalar 63 stat.header (by decide) rfl
    have room' : stat.header+13+2*stat.entries+stat.a < 2^w := room.install.bank
    omega
  have block := scalar 61 (h*b) (by decide) rfl room.block
  obtain ⟨origin,old,store⟩ := words.secondary
  obtain ⟨hb,hp⟩ := secondary_banks stat n (selectorWidth n K h) origin old
  have blocksAt : readings m (stat.header+7) = blocks := (store 7 (by simp)).trans hb
  have packetAt : readings m (stat.header+8) = stat.packetBase := (store 8 (by simp)).trans hp
  obtain ⟨initial,pe⟩ := words.power
  have power : readings m (P.powers+axis.val) = d^axis.val := pe.trans (installed_power initial axis)
  change readings m (readings pub 0+61) = h*b at block
  have zz : readings m (readings pub 0+56) = d^(n+1) := z
  have pw : readings m (readings pub 0+62) = P.powers := po
  refine ⟨?_,?_⟩
  · dsimp only [Layout.fromFrame,Pointers.layout]
    rw [hd,zz,head,words.axisWord,pw,power,show readings m (readings pub 0+77)=P.owners from ow,
      show readings m (readings pub 0+57)=P.widths from wi,show readings m (readings pub 0+91)=P.triples from tr,
      show readings m (readings pub 0+88)=P.singles from si,blocksAt,packetAt,block,
      show readings m (readings pub 0+93)=bankWidth n b h K s from bw,
      show readings m (readings pub 0+94)=selectorWidth n K h from sw,words.core]
  · refine ⟨by have := room.install.primary; omega,?_,?_,by rw [zz]; exact room.square⟩
    · rw [head]; have bound := room.install.bank
      change stat.header+13+2*stat.entries+stat.a < 2^w at bound
      omega
    · rw [pw,head,words.axisWord]; exact (Nat.add_lt_add_left axis.isLt _).trans_le room.powers

end Cube.Padding

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingPublishedStages
section
/-! # Transporting the real boot, dynamic header, and powers images to the padding scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA RoutingISA.CubeHeaderInstall VPVNP.BurstRAM Tally
open TeamContraction.JointHeader TeamContraction.ProcessorSlots

variable {w n d blocks b h K s : ℕ}

/-- The actual boot state and the two native installation results give the published
frame at the verifier. Only primary words, three secondary header cells, and the
one selected divisor must survive the subsequent native stages. -/
theorem Published.of_native_fields {D : ℕ} {L : Pins.Layout} {F : Pins.ProcessorFields L}
    {broadcast : BroadcastFrame} {advice : AdviceLayout} {ref : ReferencePacket w D}
    {pub : Arg → Word w} {bits : List Bool} {registers : Bank w} {afterBoot : Memory w}
    (booted : BootHeaderState F broadcast advice ref pub bits registers afterBoot)
    (P : Pointers) (B : Bootstrap w) (team : ℕ) (axis : Fin (n+1))
    (pins : ref.extension = B.extension d n blocks b h s)
    (literal : ∀ j : Fin 81, ∀ v, P.operand n d b h K s (31+j.val) = some v → (B.old j).val = v)
    (publicTeam : readings pub 1 = team)
    (prior : ℕ → ℕ) (dynamic powers final : Memory w) (powerInput : ℕ → ℕ)
    (returnedHeader : readings dynamic = ((B.stat d n blocks b h s).decoder broadcast.dst).finalImage
      ((B.stat d n blocks b h s).image n (selectorWidth n K h) prior))
    (returnedAxis : readings dynamic ((B.stat d n blocks b h s).header+5) = axis.val)
    (returnedPowers : readings powers = CubePowers.image d P.powers (n+1) powerInput)
    (primaryKept : ∀ k, k=0 ∨ k ∈ fixedFields → final (readings pub 0+k) = afterBoot (readings pub 0+k))
    (headerKept : ∀ j ∈ [5,7,8], final ((B.stat d n blocks b h s).header+j) =
      dynamic ((B.stat d n blocks b h s).header+j))
    (powerKept : final (P.powers+axis.val) = powers (P.powers+axis.val)) :
    Published P B pub final team axis d blocks b h K s := by
  constructor
  · have boot := booted.core (0 : Fin 31)
    have same := primaryKept 0 (Or.inl rfl)
    change final (readings pub 0 + 0) = afterBoot (readings pub 0 + 0) at same
    change afterBoot (readings pub 0+0) = pub 1 at boot
    exact (congrArg Fin.val ((by simpa only [Nat.add_zero] using same.trans boot : final (readings pub 0) = pub 1))).trans publicTeam
  · intro j hj
    have retain := primaryKept (31+j.val) (Or.inr hj)
    exact (by simpa only [Nat.add_assoc,readings] using retain : final ((pub 0).val+31+j.val) = afterBoot ((pub 0).val+31+j.val)).trans
      ((booted.extension j).trans (congrFun pins j))
  · exact literal
  · exact (congrArg Fin.val (headerKept 5 (by simp))).trans returnedAxis
  · refine ⟨broadcast.dst,prior,?_⟩
    intro j hj
    exact (congrArg Fin.val (headerKept j (by simp_all))).trans (congrFun returnedHeader _)
  · exact ⟨powerInput,(congrArg Fin.val powerKept).trans (congrFun returnedPowers _)⟩

/-- A complete unchanged primary frame supplies the fixed fields as a special case. -/
theorem Published.of_native {D : ℕ} {L : Pins.Layout} {F : Pins.ProcessorFields L}
    {broadcast : BroadcastFrame} {advice : AdviceLayout} {ref : ReferencePacket w D}
    {pub : Arg → Word w} {bits : List Bool} {registers : Bank w} {afterBoot : Memory w}
    (booted : BootHeaderState F broadcast advice ref pub bits registers afterBoot)
    (P : Pointers) (B : Bootstrap w) (team : ℕ) (axis : Fin (n+1))
    (pins : ref.extension = B.extension d n blocks b h s)
    (literal : ∀ j : Fin 81, ∀ v, P.operand n d b h K s (31+j.val) = some v → (B.old j).val = v)
    (publicTeam : readings pub 1 = team)
    (prior : ℕ → ℕ) (dynamic powers final : Memory w) (powerInput : ℕ → ℕ)
    (returnedHeader : readings dynamic = ((B.stat d n blocks b h s).decoder broadcast.dst).finalImage
      ((B.stat d n blocks b h s).image n (selectorWidth n K h) prior))
    (returnedAxis : readings dynamic ((B.stat d n blocks b h s).header+5) = axis.val)
    (returnedPowers : readings powers = CubePowers.image d P.powers (n+1) powerInput)
    (primaryKept : ∀ k < 112, final (readings pub 0+k) = afterBoot (readings pub 0+k))
    (headerKept : ∀ j ∈ [5,7,8], final ((B.stat d n blocks b h s).header+j) =
      dynamic ((B.stat d n blocks b h s).header+j))
    (powerKept : final (P.powers+axis.val) = powers (P.powers+axis.val)) :
    Published P B pub final team axis d blocks b h K s :=
  of_native_fields booted P B team axis pins literal publicTeam prior dynamic powers final powerInput
    returnedHeader returnedAxis returnedPowers (fun k hk => primaryKept k (by
      rcases hk with rfl | h
      · decide
      · simp [fixedFields] at h
        omega)) headerKept powerKept

end Cube.Padding

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingArenaRoom
section
/-! # Padding guard allocations in the complete cube routing arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA CubeArena VPVNP.BurstRAM Tally

/-- The five pointers used by the padding verifier in the shared cube arena. -/
def arenaPointers (L : CubeArena.Layout) : Pointers :=
  ⟨L.powerBase,L.ownerBase,L.widthBase,L.pairDirectory,L.singleBank⟩

private theorem public_bounds (L : CubeArena.Layout) :
    L.widthBase+L.alphabet^2 ≤ L.stop ∧ L.powerBase+(L.n+1) ≤ L.stop ∧
    L.ownerBase+L.header.d ≤ L.stop ∧ L.pairDirectory+3*L.alphabet^2 ≤ L.stop ∧
    L.vertexBase ≤ L.stop := by
  have e : L.records ≤ L.stop := by
    unfold CubeArena.Layout.stop CubeArena.Layout.cellBank CubeArena.Layout.pairBase TableLayout.reserveEnd
    omega
  unfold CubeArena.Layout.records CubeArena.Layout.hostDirectory CubeArena.Layout.pairDirectory
    CubeArena.Layout.ownerBase CubeArena.Layout.teamTotals CubeArena.Layout.groupWeights
    CubeArena.Layout.powerBase CubeArena.Layout.ordinalBase at *
  have hv : L.vertexBase ≤ L.widthBase := by
    unfold CubeArena.Layout.widthBase CubeArena.Layout.dataMean CubeArena.Layout.cableMean
      CubeArena.Layout.demands CubeArena.Layout.nodes CubeArena.Layout.heads CubeArena.Layout.publicBase
    omega
  omega

/-- One bound on the actual arena's high-water address gives all physical array and
arithmetic extents for the native padding verifier. -/
theorem physicalRoom_of_arena {w : ℕ} (L : CubeArena.Layout) (frame team : ℕ)
    (axis : Fin (L.n+1)) (hd : 0 < L.header.d) (fit : L.stop < 2^w) :
    PhysicalRoom ((arenaPointers L).layout frame team L.header.packetBase axis L.header.d L.header.blocks L.b L.h L.K L.s)
      w L.n L.header.d L.header.blocks L.b L.h L.K L.s := by
  obtain ⟨widths,_,owners,triples,vertices⟩ := public_bounds L
  have hZ : 0 < L.alphabet := pow_pos hd _
  have pos : 0 < L.alphabet^2 := pow_pos hZ _
  have stride := Nat.le_mul_of_pos_left (L.header.blocks*(L.h*L.b)) pos
  have singles : L.singleBank+L.alphabet^2*(L.header.blocks*(L.h*L.b)) ≤ L.stop := vertices
  have packet : L.packetEnd ≤ L.stop :=
    (show L.packetEnd ≤ L.singleBank from by unfold CubeArena.Layout.singleBank; omega).trans
      (L.separated.2.1.trans vertices)
  have widthEnd := widths.trans_lt fit
  constructor
  · change L.header.d^(L.n+1)*L.header.d^(L.n+1) < 2^w
    change L.alphabet*L.alphabet < _
    rw [← pow_two]
    omega
  · omega
  · exact owners.trans fit.le
  · simpa only [arenaPointers,Pointers.layout,Layout.count,← pow_two,CubeArena.Layout.alphabet] using widths.trans fit.le
  · simpa only [arenaPointers,Pointers.layout,Layout.count,← pow_two,CubeArena.Layout.alphabet] using triples.trans fit.le
  · simpa only [arenaPointers,Pointers.layout,← pow_two,CubeArena.Layout.alphabet] using singles.trans fit.le
  · exact packet.trans fit.le

/-- The installed secondary header and a fitted cube arena also bound the selected
power-table address and the outer-loop count. -/
theorem bootstrapRoom_of_arena {w : ℕ} (L : CubeArena.Layout) (B : Bootstrap w) (pub : Arg → Word w)
    (axis : Fin (L.n+1)) (hd : 0 < L.header.d) (fit : L.stop < 2^w)
    (header : L.header = B.stat L.header.d L.n L.header.blocks L.b L.h L.s)
    (installed : L.header.Fits w L.n (selectorWidth L.n L.K L.h) (readings pub 0))
    (profile : B.profile < 2^w) (bc : L.h*L.b < 2^w) :
    B.Room (arenaPointers L) pub L.header.d L.n L.header.blocks L.b L.h L.K L.s := by
  have room := physicalRoom_of_arena L 0 0 axis hd fit
  exact ⟨header ▸ installed,profile,bc,(public_bounds L).2.1.trans fit.le,room.pairs⟩

end Cube.Padding

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingTableReadback
section
/-! # Native greedy, directed interval and packet-directory readout for padding -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open HostAddress Crossing Physical NativeIntervals PairDirectory VPVNP.MotifBase Tally
open private key_surj from OAI.Fused.B0297x0

variable {n blocks b h K s : ℕ}

/-- Words retained from the three actual native producers when the padding verifier
starts. Only the addressed owner and data words are needed. -/
structure TableReadback (P : Pointers) (d n : ℕ) (final : ℕ → ℕ) (teams : TeamNative.Layout)
    (scheduled : ℕ → ℕ) (interval : NativeIntervals.Layout) (widths : ℕ → ℕ)
    (pair : PairDirectory.Layout) (table : ℕ → ℕ) : Prop where
  /-- The greedy owner words. -/
  owner : ∀ g : Fin d, final (P.owners+g.val) = scheduled (teams.owners+g.val)
  /-- The occupied-width array written by the native crossing interval scan. -/
  width : ∀ key < d^(n+1)*d^(n+1), final (P.widths+key) = widths (interval.widths+key)
  /-- The three-word array filled by the native packet directory. -/
  fields : ∀ key < d^(n+1)*d^(n+1), ∀ f < 3, final (P.triples+3*key+f) = table (pair.table+3*key+f)

/-- The full physical header follows from the actual greedy scheduler for the passing
declaration, the directed-width readout, and the actual native three-word directory image. -/
theorem TableReadback.header {P : Pointers} {weights : GroupWeights.Layout} {teams : TeamNative.Layout}
    {orig scheduled final widths table origTable : ℕ → ℕ} {interval : NativeIntervals.Layout}
    {pair : PairDirectory.Layout} (words : TableReadback P weights.groups n final teams scheduled interval widths pair table)
    (result : GroupWeights.ScheduleResult weights teams orig scheduled)
    {decl : LengthDeclaration n weights.groups} (select : Packet n weights.groups blocks → Selector n K h)
    (pass : passesLengths b s select decl) (label : Fin weights.cells → Label (n+1) weights.groups)
    {X : Type*} [Fintype X] (recv : X → Fin weights.cells) (dataWidth : X → ℕ)
    (image : GroupWeights.PhysicalImage weights orig blocks b K h decl label recv dataWidth)
    (tableImage : PairDirectory.Image pair origTable pair.count table)
    (shape : pair.d = weights.groups ∧ pair.axes = n+1 ∧ pair.blocks = blocks)
    (team : Fin (teams.r+1)) (frame packetBase : ℕ) :
    TailHeader decl.1 (greedyOwner teams.r b s label recv dataWidth select) Fin.valEmbedding team
      (P.layout frame team.val packetBase decl.1 weights.groups blocks b h K s)
      final (fun k => widths (interval.widths+k)) blocks b h K s := by
  refine ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,rfl,?_,fun k hk => words.width k hk,?_⟩
  · intro g
    exact (words.owner g).trans (greedyOwner_stored result select pass label recv dataWidth image g)
  · intro u v
    let k := code u*weights.groups^(n+1)+code v
    have key : k < weights.groups^(n+1)*weights.groups^(n+1) := by
      have bound := (finProdFinEquiv (finFunctionFinEquiv u,finFunctionFinEquiv v)).isLt
      change code v + weights.groups^(n+1)*code u < _ at bound
      simpa only [k,Nat.mul_comm,Nat.add_comm] using bound
    have z : pair.Z = weights.groups^(n+1) := by simp [PairDirectory.Layout.Z,shape.1,shape.2.1]
    have lt (x : Label (n+1) weights.groups) : code x < pair.Z := z ▸ (finFunctionFinEquiv x).isLt
    obtain ⟨kind,first,vertex⟩ := tableImage.lookup (code u) (code v) (lt u) (lt v)
    simp only [z,shape.1,shape.2.1,shape.2.2] at kind first vertex
    have zero := words.fields k key 0 (by decide)
    simp only [Nat.add_zero] at zero
    exact ⟨zero.trans kind,
      (words.fields k key 1 (by decide)).trans first,(words.fields k key 2 (by decide)).trans vertex⟩

/-- Every used width from the final native square table satisfies the actual physical
slot cap, including all pairs whose interval is empty. -/
theorem occupied_le {D m d : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
    {N : Network D P bits} {cell : N.Site → Cell} {interval : NativeIntervals.Layout}
    {before dir : ℕ → ℕ} {ord : N.CrossingEdge cell ≃ Fin m} {row : Fin m ↪o Fin interval.count}
    {cells : Cell ↪ ℕ} {label : Cell → Label (n+1) d} {hz : d^(n+1) = interval.alphabet}
    (rows : PhysicalRows N cell interval before ord row cells label (productCode n d interval.alphabet hz))
    (image : interval.Image before interval.count dir)
    (cap : ∀ p, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
      (crossWidth N cell ∘ ord.symm) p ≤ blocks*(h*b))
    (key : ℕ) (hk : key < d^(n+1)*d^(n+1)) : dir (interval.widths+key) ≤ blocks*(h*b) := by
  obtain ⟨u,v,rfl⟩ := key_surj hk
  have codeEq : pairCode (productCode n d interval.alphabet hz) (u,v) = code u*d^(n+1)+code v := by
    change (finFunctionFinEquiv u).val*interval.alphabet+(finFunctionFinEquiv v).val = _
    rw [← hz]; rfl
  rw [← codeEq,rows.image_load image (u,v)]
  exact cap _

end Cube.Padding

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterRawPayload
section
/-! # Recovering the common payload from raw received prefixes and native returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {a q blocks K h b s : ℕ}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

/-- The actual lower-owner visits identify all selector words. Their declaration checkers and
native column/minimum instructions then force a unique interpretation of the raw deliveries,
including all rows with two groups on one team. No selector tuple is an input. -/
theorem SharedWriters.decode_raw_scheduled (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group)
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    (scans : RawScans group pub mac decl (fun sym => (f.receivedRows g group sym).take
      (rowSelectorBits a q blocks K h decl.1 (Sym2.mk sym.val.1 sym.val.2))) blocks b h K s) (labels : q^(a+1) ≤ 2^w)
    (packets : Cube.Physical.Owned.packetTrials a q blocks*(h*s) < 2^w) (cap : declarationCap a q blocks b h s < 2^w)
    (dyn : HeaderDecode.Layout) {p : Arg → Word w} {mc : TeamOpcode.Macros w 8}
    {reg : Bank w} {m : Memory w} {es u mu fs t' mt}
    (decode : Runs p mc HeaderDecode.program reg m es u mu) (minimum : Runs p mc CubeLengths.minimum u mu fs t' mt)
    (fits : HeaderDecode.Fits dyn w) (atFrame : HeaderDecode.AtFrame dyn (readings p) (readings m))
    (primary : readings p 0+63 < 2^w) (header : dyn.header+12 < 2^w) (totalsRoom : dyn.totals+dyn.a ≤ 2^w)
    (separate : dyn.dense+dyn.entries ≤ dyn.totals ∨ dyn.totals+dyn.a ≤ dyn.dense)
    (sumRoom : dyn.d*dyn.d*dyn.cap < 2^w) (radix : dyn.d = q) (axes : dyn.a = a+1) :
    let l := CubeLengths.layout (readings p) (readings mu)
    CubeLengths.Fits w (readings p) (readings mu) → l.claimed = dyn.dense → l.totals = dyn.totals →
      l.coordinates = dyn.a → l.chosen = decl.1.val → CubeLengths.StoredRows (readings mu) l.claimed decl.2 →
      (∃! x : DeclaredShared blocks b h K s decl, sharedWords decl x = f.receivedRows g group) ∧
        ∀ j : Fin (a+1), readings mu (l.totals+j.val) = ∑ row, decl.2 row j := by
  obtain ⟨select,⟨words,⟨checked⟩⟩,_⟩ := scans.recover
  exact writer.decode_scheduled frame select words checked labels packets cap dyn decode minimum fits atFrame
    primary header totalsRoom separate sumRoom radix axes

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowImage
section
/-! # Row setup words from the actual power-table and public-header returns

The program installs powers first and then writes the secondary header, its
decoded coordinate, the dense row words and the column totals. All these
writes have known addresses in the concrete cube arena.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally CubeHeaderInstall

/-- The shared-memory image of the actual secondary-header write and declaration decoding. -/
def headerImage (stat : Inputs) (n width saved : ℕ) (old : ℕ → ℕ) : ℕ → ℕ :=
  (stat.decoder saved).finalImage (stat.image n width old)

/-- Every address before the header or from the packet bank onward survives
both header phases. -/
theorem headerImage_outside (stat : Inputs) (n width saved : ℕ) (old : ℕ → ℕ)
    (x : ℕ) (outside : x < stat.header ∨ stat.packetBase ≤ x) :
    headerImage stat n width saved old x = old x := by
  let l := stat.decoder saved
  have cnt : l.entries = stat.entries := rfl
  have endBank : stat.packetBase = stat.header+13+2*stat.entries+stat.a := rfl
  have high : stat.header+13 ≤ stat.packetBase := by omega
  have dense : l.dense = stat.header+13+stat.entries := rfl
  have sums : l.totals = stat.header+13+2*stat.entries := rfl
  have ah : l.a = stat.a := rfl
  change l.finalImage _ x = old x
  rw [l.finalOutside _ (by change x ≠ stat.header+5; omega) (by omega) (by omega)]
  simp [Inputs.image,show ¬(stat.header ≤ x ∧ x < stat.header+13) by omega]

/-- Static secondary fields other than the decoded grouping coordinate retain
the exact contents written by the native initializer. -/
theorem headerImage_field (stat : Inputs) (n width saved : ℕ) (old : ℕ → ℕ)
    (k : ℕ) (hk : k < 13) (hk5 : k ≠ 5) :
    headerImage stat n width saved old (stat.header+k) = stat.value n width k := by
  let l := stat.decoder saved
  change l.finalImage _ _ = _
  rw [l.finalOutside _ (by change stat.header+k ≠ stat.header+5; omega)
    (.inl (by change stat.header+k < stat.header+13+stat.entries; omega))
    (.inl (by change stat.header+k < stat.header+13+2*stat.entries; omega))]
  simp [Inputs.image,hk]

/-- Compose the exact native power installation and the header return in their
actual order in the fixed public scheduling program. -/
def powerHeaderImage (a : CubeArena.Layout) (saved : ℕ) (old : ℕ → ℕ) :=
  headerImage a.header a.n (selectorWidth a.n a.K a.h) saved
    (CubePowers.image a.header.d a.powerBase (a.n+1) old)

/-- Every primary frame read, secondary header word and positional divisor of
local row setup is supplied by the two real installed images. The primary
metadata comes from the pinned physical frame before the power program. -/
theorem loaded_of_powerHeader (a : CubeArena.Layout) (pub : Arg → ℕ) (saved : ℕ) (old : ℕ → ℕ)
    (stat : a.header.Loaded pub old) (axes : a.header.a = a.n+1)
    (bc : frameField pub old 61 = a.h*a.b) (p62 : frameField pub old 62 = a.powerBase)
    (before : pub 0+112 ≤ a.header.header) :
    let l := rowLayout a.header a.b a.h a.powerBase
    let m := powerHeaderImage a saved old
    l.Loaded a.n pub m ∧ m a.header.header = a.header.header+13 ∧
      m (a.header.header+1) = a.header.header+13+a.header.entries := by
  intro l m
  let pw := CubePowers.image a.header.d a.powerBase (a.n+1) old
  have sep := arenaExtents a
  have ep : a.header.packetBase ≤ a.powerBase := by
    have := sep.1
    have := sep.2.1
    change a.packetEnd+8+a.h ≤ a.powerBase at this
    omega
  have hp : a.header.header+13 ≤ a.header.packetBase := by unfold Inputs.packetBase; omega
  have primary (k : ℕ) (hk : k < 112) : frameField pub m k = frameField pub old k := by
    change headerImage a.header a.n (selectorWidth a.n a.K a.h) saved pw (pub 0+k) = old (pub 0+k)
    rw [headerImage_outside _ _ _ _ _ _ (.inl (by omega))]
    simp only [pw,CubePowers.image,ite_eq_right (show ¬(a.powerBase ≤ pub 0+k ∧ pub 0+k-a.powerBase < a.n+1) by omega)]
  have field (k : ℕ) (hk : k < 13) (hk5 : k ≠ 5) :
      m (a.header.header+k) = a.header.value a.n (selectorWidth a.n a.K a.h) k :=
    headerImage_field _ _ _ _ _ _ hk hk5
  have power (j : ℕ) (hj : j ≤ a.n) : m (a.powerBase+j) = a.header.d^j := by
    change headerImage a.header a.n (selectorWidth a.n a.K a.h) saved pw (a.powerBase+j) = _
    rw [headerImage_outside _ _ _ _ _ _ (.inr (by omega))]
    simp [pw,CubePowers.image,hj]
  exact ⟨⟨(primary 59 (by decide)).trans stat.d,(primary 60 (by decide)).trans (stat.a.trans axes),
    (primary 61 (by decide)).trans bc,(primary 62 (by decide)).trans p62,
    (primary 63 (by decide)).trans stat.header,field 7 (by decide) (by decide),
    field 8 (by decide) (by decide),power⟩,field 0 (by decide) (by decide),field 1 (by decide) (by decide)⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowPublicBoot
section
/-! # Real public power-table and declaration execution supplying the row checkers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open CubeHeaderInstall TeamContraction.JointHeader

/-- The three consecutive native components of the public scheduling assembly
responsible for powers, static secondary fields, and the compact declaration. -/
def publicBoot (n selectorBits : ℕ) : Code := .seq CubePowers.install (prepare n selectorBits)

/-- The real power and declaration programs, starting from the addressed
primary metadata and the common broadcast. Their return directly satisfies
the physical row setup ABI and supplies the true advertised row words. -/
theorem publicBoot_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (a : CubeArena.Layout) (saved : ℕ)
    (geometry : List Bool) (claims : List (List Bool)) (pad : ℕ)
    (decl : Broadcast a.n a.header.d a.header.cap) :
    let raw := padded (TeamContraction.JointHeader.spelling (geometry++DeclarationBits.spelling decl) claims) pad
    let stat := a.header
    let dyn := stat.decoder saved
    let layout := rowLayout stat a.b a.h a.powerBase
    let width := selectorWidth a.n a.K a.h
    stat.Loaded (readings pub) (readings m) → stat.a = a.n+1 → stat.profile = geometry.length →
      frameField (readings pub) (readings m) 61 = a.h*a.b → frameField (readings pub) (readings m) 62 = a.powerBase →
      frameField (readings pub) (readings m) 25 = saved → FlatAt m saved raw →
      (pub 0).val+112 ≤ stat.header → saved+raw.length ≤ stat.header → 0 < stat.d →
      a.stop < 2^w → stat.d^(a.n+1) < 2^w → stat.Fits w a.n width (pub 0).val →
      HeaderDecode.Fits dyn w → stat.d*stat.d*stat.cap < 2^w →
      TestRun pub mac (publicBoot a.n width) r m
        ((16+5*(a.n+1))+(stat.cost a.n width+(HeaderDecode.cost dyn + HeaderTotals.cost (a.n+1) (stat.d*stat.d))))
        (readCode (a.n+1) decl.1 < a.n+1 ∧ ∀ pair j, readCode (stat.cap+1) (decl.2 pair j) < stat.cap+1)
        (fun z => z.mem = powerHeaderImage a saved (readings m) ∧
          layout.Loaded a.n (readings pub) z.mem ∧ z.mem stat.header = stat.header+13 ∧
          z.mem (stat.header+1) = stat.header+13+stat.entries ∧ z.mem (stat.header+5) = readCode (a.n+1) decl.1 ∧
          CubeLengths.StoredRows z.mem dyn.dense (fun pair j => readCode _ (decl.2 pair j)) ∧
          ∀ j : Fin (a.n+1), z.mem (dyn.totals+j.val) = ∑ pair, readCode _ (decl.2 pair j)) := by
  intro raw stat dyn layout width loaded axes profile bc powerPtr savedPtr copy before endCopy alphabet endRoom labels fit room sumRoom
  let pw := CubePowers.image stat.d a.powerBase (a.n+1) (readings m)
  have ex := arenaExtents a
  have away : stat.header+13 ≤ a.powerBase := by
    have ep : a.packetEnd+8+a.h ≤ a.powerBase := ex.2.1
    have sb : stat.header+13 ≤ stat.packetBase := by dsimp [stat,Inputs.packetBase]; omega
    have := ex.1
    change stat.packetBase ≤ a.packetEnd at this
    omega
  have powerRoom := ex.2.2.trans_lt endRoom
  have pri (k : ℕ) (hk : k < 112) : frameField (readings pub) pw k = frameField (readings pub) (readings m) k := by
    change pw ((pub 0).val+k) = _
    simp [pw,CubePowers.image,frameField,readings,show ¬a.powerBase ≤ (pub 0).val+k by omega]
  have state : stat.Loaded (readings pub) pw :=
    ⟨(pri 63 (by decide)).trans loaded.header,(pri 59 (by decide)).trans loaded.d,
     (pri 60 (by decide)).trans loaded.a,(pri 109 (by decide)).trans loaded.blocks,
     (pri 110 (by decide)).trans loaded.profile,(pri 111 (by decide)).trans loaded.cap⟩
  have powers := CubePowers.install_run pub mac r m stat.d (a.n+1) a.powerBase loaded.d
    (loaded.a.trans axes) powerPtr alphabet (by change (pub 0).val+62 < 2^w; have := fit.primary; omega) powerRoom labels
  apply ((powers.asTest (by decide)).seq (fun t mt eq => ?_)).mono le_rfl (by simp only [true_and]; exact Iff.rfl) (fun _ h => h)
  change readings mt = pw at eq
  have statLoaded : stat.Loaded (readings pub) (readings mt) := eq ▸ state
  have start : frameField (readings pub) (readings mt) 25 = saved := eq ▸ ((pri 25 (by decide)).trans savedPtr)
  have ini := install_run pub mac t mt stat statLoaded fit
  apply ((ini.asTest (install_deterministic ..)).seq (fun u mu image => ?_)).mono le_rfl (by simp only [true_and]; exact Iff.rfl) (fun _ h => h)
  change readings mu = stat.image a.n width (readings mt) at image
  have frame : HeaderDecode.AtFrame dyn (readings pub) (readings mu) :=
    image ▸ stat.decoder_at a.n width saved (readings pub) (readings mt) statLoaded start before
  have actual : FlatAt mu saved raw := by
    intro j
    apply Fin.ext
    change readings mu (saved+j.val) = _
    rw [image,eq]
    have early : saved+j.val < stat.header := by have := j.isLt; omega
    simp only [Inputs.image,ite_eq_right (show ¬(stat.header ≤ saved+j.val ∧ saved+j.val < stat.header+13) by omega)]
    rw [show pw (saved+j.val) = readings m (saved+j.val) from by
      simp [pw,CubePowers.image,show ¬a.powerBase ≤ saved+j.val by omega]]
    exact congrArg Fin.val (copy j)
  have dynEq : DeclarationBits.layout a.n stat.d stat.cap stat.header (saved+1+geometry.length)
      dyn.dense dyn.totals = dyn := by
    simp [DeclarationBits.layout,dyn,Inputs.decoder,axes,profile]
  have hw : 0 < w := by by_contra! hz; have h := room.small; simp [Nat.eq_zero_of_le_zero hz] at h
  have hHead : stat.header+12 < 2^w := by
    have hb := fit.bank
    change stat.header+13+2*stat.entries+stat.a < _ at hb
    omega
  have roomTotals : dyn.totals+(a.n+1) ≤ 2^w := by rw [← axes]; exact fit.bank.le
  have disjoint : dyn.dense+dyn.entries ≤ dyn.totals := by
    change stat.header+13+stat.entries+stat.entries ≤ stat.header+13+2*stat.entries
    omega
  have dhead : dyn.header+5 < dyn.totals := by
    change stat.header+5 < stat.header+13+2*stat.entries
    omega
  have good := DeclarationBits.program_from_copy decl geometry claims pad stat.header saved dyn.dense dyn.totals
    pub mac u mu actual hw (dynEq ▸ room) (dynEq ▸ frame) (by have := fit.primary; omega)
    hHead roomTotals (.inl (dynEq ▸ disjoint)) (.inl dhead) sumRoom
  rw [dynEq] at good
  apply good.mono le_rfl Iff.rfl
  rintro z ⟨out,coord,rows,sums⟩
  have exMem : z.mem = powerHeaderImage a saved (readings m) := by
    rw [out,image,eq]
    rfl
  obtain ⟨operands,h0,h1⟩ := loaded_of_powerHeader a (readings pub) saved (readings m) loaded axes bc powerPtr before
  exact ⟨exMem,exMem ▸ operands,exMem ▸ h0,exMem ▸ h1,coord,rows,sums⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedArenaSetup
section
/-! # Constructing the owned traversal input from actual native arena words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned
open BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRowSources BorderVNP.Cube.TeamRows
open BorderVNP.Cube.Scatter CubeHeaderInstall

/-- All physically read metadata at a particular team, after scheduling and
delivery. The mutable row scratch has no prescribed contents. -/
structure Layout.ScannerWords (a : Layout) (frame team axis : ℕ)
    (owner : Fin a.header.d → ℕ) (pub : Arg → ℕ) (m : ℕ → ℕ)
    (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ) : Prop where
  frameBase : pub 0 = frame
  setup : (LocalRow.rowLayout a.header a.b a.h a.powerBase).Loaded a.n pub m
  actual : m a.header.header = a.header.header+13
  claimed : m (a.header.header+1) = a.header.header+13+a.header.entries
  table : CubeLengths.StoredRows m (a.header.header+13+a.header.entries) rows
  teamID : m frame = team
  labelCount : m (frame+56) = a.alphabet
  ownersBase : m (frame+77) = a.ownerBase
  triples : m (frame+78) = a.vertexBase
  views : m (frame+85) = a.pairBase
  spacing : m (frame+86) = a.pairStride
  singleBase : m (frame+88) = a.singleBank
  chosen : m (a.header.header+5) = axis
  selectorCount : m (a.header.header+6) = a.rowSelectorBits
  owners : ∀ g : Fin a.header.d, m (a.ownerBase+g.val) = owner g

/-- The two oriented receiving intervals needed by a fixed team. Their bits
are the received selector and crossing parts of the honest physical row. -/
def Layout.HasViews (a : Layout) {w : ℕ} (frame team : ℕ)
    (A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s) (owner : Fin a.header.d → ℕ) (m : Memory w) : Prop :=
  let l := a.scanner frame team A.axis.val a.rowSelectorBits
  ∀ p : Symbols a.header.d, ∀ high : Bool, owner (oriented p high).1 = team →
    let q := key (oriented p high)
    let sel := commonSelectors A.select A.axis p
    let banks := Set.Ico l.viewBase (l.viewBase+l.stride*(l.d*l.d))
    Resident banks m (l.view q) sel ∧
      Resident banks m (l.view q+sel.length) (commonCrossings a.b A.axis p A.select A.supply (fun q => A.value q.1.val q.2))

/-- Genuine machine word readbacks and delivered views furnish the whole native
owned traversal input at once. Its resource, scratch, directory-capacity, local
row and protected-address requirements follow from the one concrete arena. -/
theorem Layout.physicalSetup_of_words (a : Layout) {w : ℕ} (frame team : ℕ)
    (A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s) (owner : Fin a.header.d → ℕ)
    (pub : Arg → Word w) (m : Memory w)
    (packet : A.packetBase = a.header.packetBase) (single : A.singleBase = a.singleBank)
    (axis : A.axis = Physical.chosen a.b a.s A.select)
    (axes : a.header.a = a.n+1) (alphabet : 0 < a.header.d)
    (payload : 0 < a.header.blocks*(a.h*a.b)) (positive : 0 < bankWidth a.n a.b a.h a.K a.s)
    (primary : frame+112 ≤ a.header.header) (stopFit : a.stop < 2^w)
    (fixedFit : LocalRow.templateLimit a.n a.b a.h a.K a.s < 2^w)
    (capFit : declarationCap a.n a.header.d a.header.blocks a.b a.h a.s < 2^w)
    (words : a.ScannerWords frame team A.axis.val owner (readings pub) (readings m) (subtotals itemRow (crossCount a.b a.s A.select) A.axis))
    (streams : a.HasViews frame team A owner m) :
    let l := a.scanner frame team A.axis.val a.rowSelectorBits
    PhysicalSetup (l := l) A owner a.powerBase a.vertexBase a.publicBase
      (a.header.header+13) (a.header.header+13+a.header.entries)
      (subtotals itemRow (crossCount a.b a.s A.select) A.axis) pub m := by
  intro l
  let row := TeamRowSources.rowLayout A l a.powerBase
  have eqLayout : row = LocalRow.rowLayout a.header a.b a.h a.powerBase :=
    a.rowLayout_eq frame team A.axis.val a.rowSelectorBits A packet
  have hblocks : 0 < a.header.blocks := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at payload
  have sp := LocalRow.space_of_arena a w frame axes alphabet hblocks (by omega) stopFit fixedFit positive
  have hdr : LocalRow.head row a.n a.b a.h a.K a.s = a.packetEnd := by
    rw [eqLayout,LocalRow.head_eq]
    rfl
  have sc := sp.1
  have finiteCube : max (Fintype.card (Selector a.n a.K a.h)) (2^(a.n+1)) < 2^w := by
    have edges : Fintype.card (Edge (a.n+1)) < 2^w := sc.edges
    simp [Edge,Vertex] at edges
    have lv : 2^(a.n+1) ≤ 2^(a.n+1)*(a.n+1) := Nat.le_mul_of_pos_right _ (by omega)
    exact max_lt sc.count (lv.trans_lt edges)
  have seed : Seed A l a.powerBase pub m :=
    ⟨words.frameBase,rfl,rfl,a.rowSelectorBits_eq,(by change row.Loaded a.n _ _; rw [eqLayout]; exact words.setup),words.labelCount,single ▸ words.singleBase⟩
  have ff : l.Fields (readings m) := by
    have fr := words.frameBase
    have sd := words.setup.d
    have sh := words.setup.header
    change readings m (readings pub 0+59) = a.header.d at sd
    change readings m (readings pub 0+63) = a.header.header at sh
    rw [fr] at sd sh
    exact ⟨words.teamID,sd,sh,words.ownersBase,words.views,words.spacing,words.chosen,words.selectorCount⟩
  have auth : passesLengths a.b a.s A.select (A.axis,subtotals itemRow (crossCount a.b a.s A.select) A.axis) := by
    apply (passesLengths_iff ..).mpr
    rw [axis]
  refine ⟨seed,a.scanner_allocation frame team A.axis.val a.rowSelectorBits w A packet single primary axes
    alphabet payload positive stopFit finiteCube,a.scanner_fits w frame team A.axis.val primary stopFit sc.frameFit.square,
    ff,words.triples,words.owners,a.scanner_capacity frame team A.axis.val a.rowSelectorBits (wordOwner owner),
    a.checkImage frame team A.axis.val a.rowSelectorBits A m _ axes words.actual words.claimed words.table,
    auth,?_,sp.2.1.le,sp.2.2,capFit,?_,?_,fun p high own => (streams p high own).1,
    fun p high own => (streams p high own).2⟩
  · change LocalRow.Space row w a.n a.b a.h a.K a.s (readings pub 0) _ _
    rw [words.frameBase,eqLayout]
    exact sc
  · change LocalRow.head row a.n a.b a.h a.K a.s+8+a.h ≤ A.singleBase
    rw [hdr,single]
    rfl
  · intro x hx
    change LocalRow.Protected a.n a.h (a.header.header+13) (LocalRow.head row a.n a.b a.h a.K a.s) x
    rw [hdr]
    exact a.scanner_checker_protected frame team A.axis.val a.rowSelectorBits primary axes alphabet hx

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterSharedArenaLayout
section
/-! # The actual shared interval emitter's ABI and word capacity -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open CubeHeaderInstall CubeLengths

/-- Shared interval writer layout, directly from the native cube allocation,
the selected coordinate, and the number of preceding data records. -/
def Layout.sharedRows (a : Layout) (frame axis dataCount : ℕ) : SharedRows.Layout :=
  ⟨frame,a.header.d,a.n+1,axis,a.header.header,a.header.header+13+a.header.entries,
    a.rowSelectorBits,a.ownerBase,a.pairBase,a.pairStride,a.records,dataCount⟩

/-- The group scanner addresses exactly the directed views that this writer emits. -/
theorem Layout.shared_scanner (a : Layout) (frame team axis dataCount : ℕ) :
    TeamRowPrepare.Layout.ofShared (a.sharedRows frame axis dataCount) team =
      a.scanner frame team axis a.rowSelectorBits := rfl

/-- The record array extends over both the data prefix and the triangular symbol-pair suffix. -/
private theorem records_end (a : Layout) : a.records+7*a.maxRows ≤ a.pairBase := by
  unfold Layout.pairBase TableLayout.reserveEnd; omega

/-- A bounded physically decoded declaration and the allocated high-water word
supply all size, disjointness and word-arithmetic obligations of the seven-column writer. -/
theorem Layout.shared_fits (a : Layout) (w frame dataCount : ℕ) (axis : Fin (a.n+1))
    (mem : ℕ → ℕ) (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ)
    (table : StoredRows mem (a.header.header+13+a.header.entries) rows)
    (cap : ∀ p j, rows p j ≤ a.header.cap)
    (low : frame+112 ≤ a.header.header) (axes : a.header.a = a.n+1)
    (space : dataCount+a.header.d.choose 2 ≤ a.maxRows) (fit : a.stop < 2^w) :
    (a.sharedRows frame axis.val dataCount).Fits w mem := by
  let l := a.sharedRows frame axis.val dataCount
  have dec : a.header.header+13+a.header.entries+a.header.d^2*(a.n+1) ≤ a.header.packetBase := by
    simp only [Inputs.packetBase,Inputs.entries,axes,pow_two]; omega
  have pkt : a.header.packetBase ≤ a.packetEnd := Nat.le_add_right _ _
  obtain ⟨scratch,single,_,vp,pair,stop⟩ := a.separated
  have vpub : a.vertexBase ≤ a.publicBase := Nat.le_add_right _ _
  obtain ⟨power,own,_⟩ := a.source_order
  have dir : a.ownerBase+a.header.d ≤ a.records := by
    unfold Layout.records Layout.hostDirectory Layout.pairDirectory; omega
  have rend := records_end a
  have plen := a.orderedViews_before_tables
  have positive : 0 < a.pairStride := by unfold Layout.pairStride; omega
  have square : a.header.d^2 < 2^w :=
    (Nat.le_mul_of_pos_left (a.header.d^2) positive).trans_lt ((Nat.le_add_left _ _).trans_lt (plen.trans_lt fit))
  have groupFit : a.header.d < 2^w := by
    rcases Nat.eq_zero_or_pos a.header.d with zero|pos
    · rw [zero]; positivity
    · rw [pow_two] at square
      exact (Nat.le_mul_of_pos_right _ pos).trans_lt square
  have ps : a.pairBase ≤ a.stop := (Nat.le_add_right _ _).trans plen
  have count := Nat.mul_le_mul_left 7 space
  have idx (t : ℕ) (ht : t < a.header.d) (s : ℕ) (hs : s < t) :
      (s*a.header.d+t)*(a.n+1)+axis.val < a.header.d^2*(a.n+1) := by
    let x : Fin a.header.d := ⟨s,hs.trans ht⟩
    let y : Fin a.header.d := ⟨t,ht⟩
    simpa only [entryOrder_val,x,y,pow_two] using (entryOrder a.header.d (a.n+1) ((x,y),axis)).isLt
  refine ⟨⟨?_,?_⟩,groupFit,axis.isLt,square,?_,?_,?_,plen.trans fit.le,?_,?_,?_⟩
  · change frame+86 < 2^w; omega
  · change a.header.header+6 < 2^w; omega
  · change a.header.header+13+a.header.entries+a.header.d^2*(a.n+1) ≤ _; omega
  · change a.ownerBase+a.header.d ≤ _; omega
  · intro t ht s hs
    let x : Fin a.header.d := ⟨s,hs.trans ht⟩
    let y : Fin a.header.d := ⟨t,ht⟩
    have row := table x y axis
    rw [entryOrder_val,ite_eq_left (show x ≤ y from hs.le),← Nat.add_assoc] at row
    change a.rowSelectorBits+mem (a.header.header+13+a.header.entries+(s*a.header.d+t)*(a.n+1)+axis.val) ≤ a.pairStride
    rw [row]
    have declared := cap (Sym2.mk x y) axis
    unfold Layout.pairStride Layout.rowSelectorBits
    omega
  · change dataCount+a.header.d.choose 2 < 2^w; omega
  · change a.records+7*(dataCount+a.header.d.choose 2) ≤ 2^w; omega
  · intro t ht s hs j hj
    have key := idx t ht s hs
    have src : j ∈ [a.ownerBase+s,a.ownerBase+t,
        a.header.header+13+a.header.entries+(s*a.header.d+t)*(a.n+1)+axis.val,frame+13] := hj
    apply Or.inl
    change j < a.records+7*dataCount
    simp only [List.mem_cons,List.not_mem_nil,or_false] at src
    change t < a.header.d at ht
    rcases src with rfl|rfl|rfl|rfl <;> omega

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterSharedArenaFields
section
/-! # Inputs of the native shared writer in the actual data writer's output RAM -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.TeamContraction
open Transmission DiagonalResidueRAM
open private public_image_word from OAI.Fused.B0382x0

/-- The scheduled team and declaration metadata survive all preceding directory
writes. The data writer publishes its real row count at frame 13 and retains the
physical record pointer at frame 12. These are precisely the shared emitter's fields. -/
theorem Layout.shared_fields (a : Layout) {w : ℕ} (pub : Arg → Word w)
    (team axis : ℕ) (owner : Fin a.header.d → ℕ) (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ)
    (m₀ m₁ m₂ : Memory w) (cells : CellBanks.Layout) (pairs : PairDirectory.Layout)
    (seed : a.ScannerWords (pub 0).val team axis owner (readings pub) (readings m₀) rows)
    (cellWords : readings m₁ = cells.written (readings m₀) cells.cells)
    (pairWords : PairDirectory.Image pairs (readings m₁) pairs.count (readings m₂))
    (frameLow : (pub 0).val+112 ≤ a.header.header)
    (cellDir : cells.dest = a.hostDirectory) (pairDir : pairs.table = a.pairDirectory) :
    let data := DataWriter.layout (readings pub) (readings m₂)
    data.output = a.records → data.count < 2^w →
      (a.sharedRows (pub 0).val axis data.count).Fields (readings (DataWriter.publish data pub m₂)) := by
  intro data output count
  let frame := (pub 0).val
  let m := DataWriter.publish data pub m₂
  have header : a.header.header+13 ≤ a.header.packetBase := by unfold CubeHeaderInstall.Inputs.packetBase; omega
  have packetHigh : a.header.packetBase ≤ a.packetEnd := Nat.le_add_right _ _
  have vert : a.vertexBase ≤ a.publicBase := Nat.le_add_right _ _
  obtain ⟨scratch,single,_,_,_,_⟩ := a.separated
  obtain ⟨power,owners,_⟩ := a.source_order
  have ownerDir : a.ownerBase+a.header.d = a.pairDirectory := rfl
  have high : a.header.header+13 ≤ a.pairDirectory := by omega
  have recs : a.pairDirectory ≤ a.records := by unfold Layout.records Layout.hostDirectory; omega
  have lower (j : ℕ) (hj : j < a.pairDirectory) (other : j ≠ frame+13) : readings m j = readings m₀ j :=
    public_image_word a (readings m₀) pub cells pairs data m₁ m₂ cellWords pairWords cellDir pairDir output j hj other
  have primary (i : ℕ) (hi : i < 112) (ne : i ≠ 13) : readings m (frame+i) = readings m₀ (frame+i) := by
    apply lower _ _ (by omega)
    change frame+112 ≤ _ at frameLow; omega
  have secondary (i : ℕ) (hi : i < 13) : readings m (a.header.header+i) = readings m₀ (a.header.header+i) := by
    change frame+112 ≤ _ at frameLow
    exact lower _ (by omega) (by omega)
  have base : readings m (frame+12) = a.records := by
    have eq : m (frame+12) = m₂ (frame+12) := by
      unfold m DataWriter.publish
      rw [Function.update_of_ne (show frame+12 ≠ frame+13 by omega)]
      apply Packing.Directory.ISA.putWords_outside
      apply Or.inl
      rw [output]; change frame+112 ≤ _ at frameLow; omega
    exact (congrArg Fin.val eq).trans output
  have num : readings m (frame+13) = data.count := by
    change (m (frame+13)).val = _
    dsimp only [m,DataWriter.publish,frame]
    rw [Function.update_self]; exact word_val _ _ count
  refine ⟨⟨base,num⟩,⟨?_,?_⟩,?_,?_,⟨?_,?_⟩,⟨?_,?_,?_⟩⟩
  · exact (primary 59 (by decide) (by decide)).trans seed.setup.d
  · exact (primary 60 (by decide) (by decide)).trans seed.setup.axes
  · exact (primary 63 (by decide) (by decide)).trans seed.setup.header
  · exact (primary 77 (by decide) (by decide)).trans seed.ownersBase
  · exact (primary 85 (by decide) (by decide)).trans seed.views
  · exact (primary 86 (by decide) (by decide)).trans seed.spacing
  · exact (secondary 1 (by decide)).trans seed.claimed
  · exact (secondary 5 (by decide)).trans seed.chosen
  · exact (secondary 6 (by decide)).trans seed.selectorCount

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end
