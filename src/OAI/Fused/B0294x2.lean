-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0294x0
import OAI.Fused.B0233x2
import OAI.Fused.B0251x0
import OAI.Fused.B0283x0
import OAI.Fused.B0284x0

-- SOURCE OAI.Computability.BorderVNP.CubeScatterTransmissionHeader
section
/-! # Recovering the unique common header from the native startup copies -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP BurstRAM Diagonal.Layout RoutingISA Routing DiagonalResidueRAM
open private exists_partner from OAI.Fused.B0281x1

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}

/-- An arbitrary return of the actual pre-scheduling header reader equates
the prefixes of every two incident physical blocks. -/
theorem incident_of_header_return (u : Fin (R+1)) (ib hb sb dst : ℕ) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w) (hw : 0 < w)
    (physical : (G.processorFields u pin ext ib hb sb).ContainsInput m)
    (frame : (G.transferFrame u L.header dst).At (readings pub) (readings m))
    (fit : (G.transferFrame u L.header dst).Fits w (pub 0).val)
    {es r' m'} (run : Runs pub mac readBroadcast r m es r' m') :
    ∀ b c : Block (R+1), Incident u b → Incident u c →
      (L.exteriorEquiv ext).broadcast b = (L.exteriorEquiv ext).broadcast c := by
  let f := G.transferFrame u L.header dst
  obtain ⟨ne,lt⟩ := f.partner_spec L.three
  let partner : Fin (R+1) := ⟨f.partner,lt⟩
  have hp : u ≠ partner := fun eq => ne (congrArg Fin.val eq.symm)
  have read (v : Fin (R+1)) (diff : u ≠ v) (i : Fin L.header) :
      readings m (f.addr v i.val) = ((L.exteriorEquiv ext).broadcast (blockOf u v diff) i).toNat :=
    G.read_message_header L u v diff pin ext ib hb sb m physical hw i
  have bits : f.ReferenceBits (readings m) := fun i hi => (read partner hp ⟨i,hi⟩).trans_lt (Bool.toNat_lt _)
  have ok := (readBroadcast_test f pub mac r m frame fit bits).sound run
  have each (v : Fin (R+1)) (diff : u ≠ v) (i : Fin L.header) :
      ((L.exteriorEquiv ext).broadcast (blockOf u v diff) i).toNat =
        ((L.exteriorEquiv ext).broadcast (blockOf u partner hp) i).toNat :=
    (read v diff i).symm.trans ((ok.1 v v.isLt (fun eq => diff (Fin.ext eq.symm)) i.val i.isLt).trans (read partner hp i))
  intro b c atB atC
  obtain ⟨v,hv,rfl⟩ := exists_partner atB
  obtain ⟨z,hz,rfl⟩ := exists_partner atC
  funext i
  exact (show Function.Injective Bool.toNat by decide) ((each v hv i).trans (each z hz i).symm)

/-- The observed header is the full physical prefix of a fixed unordered block. -/
def observed (L : WireLayout (R+1) r link) (ext : Exterior R r link → Bool) (fixed : Block (R+1)) : List Bool :=
  List.ofFn ((L.exteriorEquiv ext).broadcast fixed)

@[simp] theorem observed_length (L : WireLayout (R+1) r link) (ext : Exterior R r link → Bool) (fixed : Block (R+1)) :
    (observed L ext fixed).length = L.header := List.length_ofFn

/-- The observed list records the genuine broadcast function at the fixed block. -/
theorem observed_bits (L : WireLayout (R+1) r link) (ext : Exterior R r link → Bool) (fixed : Block (R+1)) :
    headerBits (observed L ext fixed) (observed_length ..) = (L.exteriorEquiv ext).broadcast fixed := by
  funext i
  simp only [headerBits,observed,List.getElem_ofFn]

/-- All returning native header copies store this one exact list in every team's
RAM, including the branch bit and every advertised coordinate. -/
theorem observed_of_returns (fixed : Block (R+1)) (ib hb sb dst : Fin (R+1) → ℕ)
    (pub : Fin (R+1) → Arg → Word w) (mac : Fin (R+1) → TeamOpcode.Macros w 8)
    (regs : Fin (R+1) → Bank w) (m : Fin (R+1) → Memory w) (hw : 0 < w)
    (physical : ∀ u, (G.processorFields u pin ext (ib u) (hb u) (sb u)).ContainsInput (m u))
    (frame : ∀ u, (G.transferFrame u L.header (dst u)).At (readings (pub u)) (readings (m u)))
    (fit : ∀ u, (G.transferFrame u L.header (dst u)).Fits w (pub u 0).val)
    (z : ∀ u, Evaluator.Returns readBroadcast (pub u) (mac u) (regs u) (m u)) :
    LocalBroadcast (L.exteriorEquiv ext).broadcast ∧
      ∀ u, FlatAt (z u).val.2.2 (dst u) (observed L ext fixed) := by
  have all : LocalBroadcast (L.exteriorEquiv ext).broadcast := fun u =>
    incident_of_header_return u (ib u) (hb u) (sb u) (dst u) (pub u) (mac u) (regs u) (m u) hw
      (physical u) (frame u) (fit u) (z u).property
  refine ⟨all,?_⟩
  intro u
  obtain ⟨es,bank,mem,canon,_,_,_,read⟩ := native_copy L G u pin ext (observed L ext fixed) (observed_length ..)
    (fun k => (broadcast_eq all k fixed).trans (observed_bits ..).symm)
    (ib u) (hb u) (sb u) (dst u) (pub u) (mac u) (regs u) (m u) hw (physical u) (frame u) (fit u)
  have same := (canon.unique_of_deterministic (by decide) (z u).property).2.2
  exact same ▸ flatAt_of_values hw mem (dst u) (observed L ext fixed) read

end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteExteriorBootstrap
section
/-! # Starting the public schedule before its payload widths have been computed -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open Diagonal.Layout Routing

variable {R r link : ℕ}

/-- Physical exterior containing the supplied bits on the prefix of each block and zeros on the suffix. -/
def bootstrap (bits : List Bool) (x : Exterior R r link) : Bool :=
  bits[(finProdFinEquiv x.2).val]?.getD false

/-- The preliminary layout fits from the header bound alone. Its messages have no routed bits. -/
def headerOnly (bits : List Bool) (three : 2 < R+1) (room : bits.length ≤ r*link) : WireLayout (R+1) r link :=
  ⟨three,fun _ _ => 0,bits.length,fun b => by
    have empty (u v : Fin (R+1)) : legLoad three (fun _ _ => 0) u v = 0 := by
      unfold legLoad
      apply Finset.sum_eq_zero
      intro z _
      by_cases h : u=z <;> simp [demand,pairLoad,pairBits,h]
    simpa only [empty,Nat.add_zero] using room⟩

/-- Encoding an empty payload in any later computed layout recovers exactly the initial physical bits. -/
theorem exterior_zero (L : WireLayout (R+1) r link) (bits : List Bool) (len : bits.length=L.header) :
    exterior L bits len (fun _ _ _ => false) = bootstrap bits := by
  funext ⟨block,addr⟩
  obtain ⟨slot,rfl⟩ := (L.coordinates block).surjective addr
  change L.regionValues _ block ((L.coordinates block).symm (L.coordinates block slot)) =
    bits[(finProdFinEquiv (L.coordinates block slot)).val]?.getD false
  rw [Equiv.symm_apply_apply]
  have ordinal : finProdFinEquiv (L.coordinates block slot) = L.position block slot :=
    finProdFinEquiv.apply_symm_apply _
  simp only [ordinal]
  rcases slot with j | p | p | j
  · simp only [L.position_header]
    rw [List.getElem?_eq_getElem (by have := j.isLt; omega)]
    rfl
  · simp only [L.position_low]
    rw [List.getElem?_eq_none (by omega)]
    rfl
  · simp only [L.position_high]
    rw [List.getElem?_eq_none (by omega)]
    rfl
  · simp only [L.position_padding]
    rw [List.getElem?_eq_none (by omega)]
    rfl

/-- The bootstrap and the intended exterior present the same bit list to the native header copy. -/
theorem observed_exterior (L : WireLayout (R+1) r link) (bits : List Bool) (len : bits.length=L.header)
    (payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) (block : Block (R+1)) :
    observed L (exterior L bits len payload) block = bits := by
  unfold observed
  rw [exterior_header]
  have list {H : ℕ} (h : bits.length=H) : List.ofFn (headerBits bits h)=bits := by
    subst H
    exact List.ofFn_getElem
  exact list len

/-- This startup uses only the shared header length and physical block capacity. -/
theorem bootstrap_observed (bits : List Bool) (three : 2 < R+1) (room : bits.length ≤ r*link) (block : Block (R+1)) :
    observed (headerOnly bits three room) (bootstrap bits) block = bits := by
  rw [← exterior_zero (headerOnly bits three room) bits rfl]
  exact observed_exterior _ _ _ _ _

end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionTableAllocation
section
/-! # Deterministic physical placement of the routing tables

Reserve the arrays from a chosen base after the full boot frame, input and any earlier
scratch buffers. The public bases depend on the maximum number of rows, so a dynamically
emitted row count changes the loop extent without moving any later array.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- The order of the six native arrays, allowing gaps between them. -/
structure TableLayout.Ordered (l : TableLayout) : Prop where
  /-- All 31 boot fields precede the transmission records. -/
  frame : l.frame + 31 ≤ l.records
  /-- All seven-word records precede the square width table. -/
  records : l.records + 7*l.count ≤ l.widths
  /-- The width table precedes the cubic offset table. -/
  widths : l.widths + l.teams^2 ≤ l.offsets
  /-- The offset table precedes the oriented total table. -/
  offsets : l.offsets + l.teams^3 ≤ l.used
  /-- The oriented total table precedes the ordinal table. -/
  used : l.used + l.teams^2 ≤ l.ordinals

/-- Increasing half-open array intervals give all word-fit and separation
conditions required by the scheduler. -/
theorem TableLayout.Ordered.allocated {l : TableLayout} (ordered : l.Ordered)
    {w : ℕ} (teams : 2 < l.teams) (room : l.ordinals+l.count < 2^w) : l.Allocated w := by
  obtain ⟨frame,records,widths,offsets,used⟩ := ordered
  refine ⟨teams,by omega,?_,?_⟩
  · intro a
    cases a <;> simp only [TableLayout.base,TableLayout.length] <;> omega
  · intro a b i hn ha hb
    cases a <;> cases b <;> simp_all only [TableLayout.contains,TableLayout.base,TableLayout.length,
      ne_eq,not_true_eq_false] <;> omega

/-- Place the six routing arrays in their native order. The row count can be
chosen after the public record capacity and all directory pointers are fixed. -/
def TableLayout.reserve (frame records R maxRows count : ℕ) : TableLayout :=
  let widths := records + 7*maxRows
  let offsets := widths + R^2
  let used := offsets + R^3
  let ordinals := used + R^2
  ⟨frame,R,count,records,widths,offsets,used,ordinals⟩

/-- First address available for later payload or cell-input arrays. -/
def TableLayout.reserveEnd (records R maxRows : ℕ) : ℕ :=
  records + 8*maxRows + 2*R^2 + R^3

/-- Reserving from any base after the boot frame accommodates every emitted row count
up to the prescribed capacity. -/
theorem TableLayout.reserve_ordered {frame records R maxRows count : ℕ} (frameRoom : frame+31 ≤ records)
    (rows : count ≤ maxRows) : (TableLayout.reserve frame records R maxRows count).Ordered := by
  constructor <;> dsimp [TableLayout.reserve] <;> omega

/-- The fixed allocation's upper sentinel bounds the live ordinal array. -/
theorem TableLayout.reserve_extent {frame records R maxRows count : ℕ} (rows : count ≤ maxRows) :
    let l := TableLayout.reserve frame records R maxRows count
    l.ordinals+l.count ≤ TableLayout.reserveEnd records R maxRows := by
  dsimp [TableLayout.reserve,TableLayout.reserveEnd]
  omega

/-- A single fitted upper sentinel supplies every required address bound for the
concrete scheduler allocation. -/
theorem TableLayout.reserve_allocated {w frame records R maxRows count : ℕ} (teams : 2 < R)
    (frameRoom : frame+31 ≤ records) (rows : count ≤ maxRows)
    (room : TableLayout.reserveEnd records R maxRows < 2^w) :
    (TableLayout.reserve frame records R maxRows count).Allocated w :=
  (TableLayout.reserve_ordered frameRoom rows).allocated teams
    ((TableLayout.reserve_extent rows).trans_lt room)

/-- The same quartic word range used by the packed-directory writer covers this
allocation's final sentinel when the base, team count and record capacity fit the
public bound. -/
theorem TableLayout.reserveEnd_le_wordBound {records R maxRows B : ℕ}
    (base : records ≤ B) (teams : R ≤ B) (rows : maxRows ≤ B) :
    TableLayout.reserveEnd records R maxRows ≤ Packing.Directory.ISA.wordBound B := by
  calc
    _ ≤ B + 8*B + 2*B^2 + B^3 := by unfold TableLayout.reserveEnd; gcongr
    _ ≤ _ := by unfold Packing.Directory.ISA.wordBound; nlinarith [Nat.zero_le (B^4), Nat.zero_le (B^3)]

/-- All earlier memory, including any extended frame fields before the chosen record
base, survives construction of the scheduling tables. -/
theorem TableLayout.Image.before_records {l : TableLayout} {row : ℕ → TableRow} {before mem : ℕ → ℕ}
    (image : l.Image row before mem) (ordered : l.Ordered) {a : ℕ} (ha : a < l.records) :
    mem a = before a := by
  obtain ⟨_,rec,widths,off,used⟩ := ordered
  apply image.outside <;> simp only [TableLayout.contains,TableLayout.base,TableLayout.length] <;> omega

/-- The physical processor layout in the boot frame, including the header destination
in field 25, remains available in the post-scheduler memory. -/
theorem TableLayout.Image.broadcast_of_ordered {l : TableLayout} {row : ℕ → TableRow} {before mem : ℕ → ℕ}
    (image : l.Image row before mem) (ordered : l.Ordered) {pub : Arg → ℕ} (hf : pub 0 = l.frame)
    {f : BroadcastFrame} (initial : f.At pub before) : f.At pub mem := by
  have eq (i : ℕ) (hi : i < 31) : frameField pub mem i = frameField pub before i := by
    unfold frameField
    apply image.before_records ordered
    have := ordered.frame
    omega
  simpa only [BroadcastFrame.At, eq 0 (by decide), eq 1 (by decide), eq 2 (by decide), eq 3 (by decide),
    eq 4 (by decide), eq 5 (by decide), eq 25 (by decide)] using initial

/-- A row's destinations after the scheduling allocation are disjoint from the
physical descriptor and ordinal arrays at every intervening write. -/
theorem Transmission.Range.directorySeparated_of_ordered {w : ℕ} {l : TableLayout} (ordered : l.Ordered)
    (r : Transmission.Range w) (self : Word w)
    (dest : ∀ mode, r.selected self = some (some mode) → ∀ d ∈ mode.destinations,
      l.ordinals+l.count ≤ (r.bank self d).val ∧ (r.bank self d).val+r.width.val ≤ 2^w) :
    r.directorySeparated self l := by
  obtain ⟨_,rec,widths,off,used⟩ := ordered
  intro mode sel d hd
  obtain ⟨after,room⟩ := dest mode sel d hd
  refine ⟨room,fun a ha => Or.inl ?_⟩
  rcases ha with h | h <;> simp only [TableLayout.contains,TableLayout.base,TableLayout.length] at h <;> omega

/-- Placing destinations after the ordinal table separates them from the entire schedule:
the physical frame, all cubic offsets and both orientations of the totals. -/
theorem Transmission.Range.scheduleSeparated_of_ordered {w : ℕ} {l : TableLayout}
    {row : ℕ → TableRow} {before : ℕ → ℕ} {m : Memory w}
    (image : l.Image row before (readings m)) (ordered : l.Ordered)
    (pub : Arg → Word w) (hf : (pub 0).val = l.frame) (loaded : l.frameFields before)
    (r : Transmission.Range w) (self : Word w)
    (dest : ∀ mode, r.selected self = some (some mode) → ∀ d ∈ mode.destinations,
      l.ordinals+l.count ≤ (r.bank self d).val ∧ (r.bank self d).val+r.width.val ≤ 2^w) :
    r.scheduleSeparated self pub m l.teams := by
  have field (i : ℕ) (hi : i < 31) : frameField (readings pub) (readings m) i = before (l.frame+i) := by
    change readings m ((pub 0).val+i) = before (l.frame+i)
    rw [hf]
    exact image.before_records ordered (by have := ordered.frame; omega)
  apply r.scheduleSeparated_of_above
  intro mode sel d hd
  obtain ⟨after,room⟩ := dest mode sel d hd
  refine ⟨le_trans ?_ after,room⟩
  rw [Transmission.scheduleCeiling,field 17 (by decide),field 18 (by decide),
    loaded.2.2.2.2.1,loaded.2.2.2.2.2.1]
  change max ((pub 0).val+26) (max (l.offsets+l.teams^3) (l.used+l.teams^2)) ≤ l.ordinals+l.count
  obtain ⟨frame,rec,widths,off,used⟩ := ordered
  omega

end RoutingISA

end BorderVNP
end Computability
end OAI
end
