-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0107
import OAI.Fused.W0088
import OAI.Fused.B0357
import OAI.Fused.B0326
import OAI.Fused.W0069
import OAI.Fused.W0092
import OAI.Fused.W0033
import OAI.Fused.W0079
import OAI.Fused.B0358
import OAI.Fused.B0342x1
import OAI.Fused.B0363x0
import OAI.Fused.W0075
import OAI.Fused.W0105
import OAI.Fused.W0077
import OAI.Fused.W0066
import OAI.Fused.W0049
import OAI.Fused.W0100
import OAI.Fused.W0099
import OAI.Fused.W0078
import OAI.Computability.BorderVNP.PackedBankSelectedWordRoom
import OAI.Fused.W0041
import OAI.Computability.BorderVNP.PackedFrozenHookSection
import OAI.Fused.W0064b
import OAI.Fused.W0101
import OAI.Fused.W0098
import OAI.Computability.BorderVNP.TeamProcessorLiteralScale

-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometrySignedMetadata
section
/-! # The signed packet's original pointer word on the real native placement

The emitted field uses the original entry's true retained site to select its
receive-bank address. The same absolute word is available in the placement and
receive directory, and as the pointer in the joint processor's received literal.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.SignedFields

open Crossing Packing CellAddressCircuit CellAddresses CellSparse CellSparse.Packet RoutingISA
open ParseBatchSort VPVNP.VerifierNetwork
open private count_room from OAI.Fused.W0107

variable {D J a m n C d k w A : ℕ} {P σ Orig : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
variable (F : Fields a m n C d k w σ) (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ)
variable (siteID : N.Site ↪ Fin a) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {x : σ → Bool} (physical : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x)
variable (code : ∀ c, (F.cells c).val=c.val)
variable (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
variable (boxes : Fin a → List (Source.Box Orig)) (entry : Fin J → Fin a) (host : Fin J → N.Site) (sites : ∀ i, entry i=siteID (host i))
variable (live : Fin A → P) (head origin arena stride gap desc : ℕ) (before placed mem : ℕ → ℕ) (g digits : ℕ)
local notation "place" => RoutingOutputs.privateLayout head origin m C J desc gap

include physical code fit sites in
/-- Direct equality of the emitted signed field and the subsequent pair of
native placement and receive-bank reads at frame offsets 64 and 72. -/
theorem pointer_native (geo : RoutingOutputs.Image F (siteID ∘ host) (portID ∘ live) x origin before)
    (placedImage : (place).Image before J placed) (placedFit : (place).Fits w before)
    (j : Fin J) (ptr : mem (head+64)=(place).raw)
    (row : Directory.ISA.placement mem (place).raw j=Directory.ISA.placement placed (place).raw j)
    (receive : mem (mem (head+72)+2*(cell (host j)).val+1)=arena+stride*(cell (host j)).val)
    (address : opaqueFrameSlot mem head j < 2^w) :
    value (fun b => (frame F boxes entry arena stride gap desc g digits).eval x (.inr j,b)) =
      opaqueFrameSlot mem head j := by
  simp only [pointer_bits]
  exact OpaqueSlots.fromBank_runtime F N cell aux siteID edgeID portID physical code fit entry host sites
    live head origin arena stride gap desc before placed mem boxes geo placedImage placedFit j ptr row receive address

include physical code fit sites in
/-- The actual signed field equals the address used by the transmission of
the original joint-processor literal, using the genuine exported placement
owner and supplied count before transmission begins. -/
theorem pointer_opaque (geo : RoutingOutputs.Image F (siteID ∘ host) (portID ∘ live) x origin before)
    (placedFit : (place).Fits w before) (j : Fin J)
    (address : opaquePointer (fun c => arena+c*stride) (fun c => before ((place).supplied+c))
      ((place).owner before) gap desc j < 2^w) :
    value (fun b => (frame F boxes entry arena stride gap desc g digits).eval x (.inr j,b)) =
      opaquePointer (fun c => arena+c*stride) (fun c => before ((place).supplied+c))
        ((place).owner before) gap desc j := by
  have src := geo.placed N cell aux siteID edgeID portID F physical code fit host live origin before
  have own (i : Fin J) : (place).owner before i.val=(cell (host i)).val := by
    simpa only [RoutingOutputs.privateLayout,PrivatePlacement.Layout.owner,Directory.ISA.placement,Nat.mul_comm i.val 2]
      using congrArg Prod.fst (src.1 i)
  have supply (c : Fin C) : before ((place).supplied+c.val) = suppliedSize N cell c := by
    simpa only [RoutingOutputs.privateLayout,PrivatePlacement.Layout.supplied,RoutingOutputs.bases,Nat.mul_comm 2 m]
      using src.2.1 c
  have totals (c : Fin C) : (∑ i : Fin J, if cell (host i)=c then desc else 0) < 2^w := by
    have bound := count_room place placedFit J le_rfl c.val
    simp only [PrivatePlacement.prefixCounts,← Fin.sum_univ_eq_sum_range] at bound
    simpa only [own,Fin.val_inj,show (place).desc=desc from rfl] using bound
  have hd : desc < 2^w := (Nat.le_add_left _ _).trans_lt (placedFit.values j.val j.isLt).2
  simp only [opaquePointer,own,supply,Nat.mul_comm _ stride] at address ⊢
  simp only [pointer_bits]
  exact OpaqueSlots.fromBank_live F N cell aux siteID edgeID portID physical fit boxes entry host sites
    ((place).owner before) own arena stride gap desc hd totals j address

end CellPacketGeometry.History.Native.SignedFields

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometrySignedReceipt
section
/-! # The signed descriptor reads the original body received by the native processor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Transmission RoutingISA.Pins
open CellSparse Packet CellPacketGeometry.History Packing Packing.Inherited Crossing
open CellAddresses CellAddressCircuit CellAddressPhysical CellPacketGeometry.History.Native

variable {pc reg k routines arity g R r w a d link n e : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ arity g)
variable (S : SiteData R r reg k w a) (dir : Packing.Directory.Layout) (pack : Fin (R+1) → ReferencePacket w d)
variable (boot geom : GeometryAdvice.Stripe) (bootBits geomBits : Fin (R+1) → List Bool)
variable (header cap : ℕ) (fs : Fin dir.entries → List Factor) (tally : Fin dir.entries → List Bool)
variable (fit : Fits P lib r w a R link n e) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
variable (wire : Routing.WireLayout (R+1) r link) (lp : ℕ → ℕ × ℕ) (team : ℕ → Fin (R+1))
variable (arena stride : ℕ) (H : Fin (R+1) → TeamHistory w) (ib hb sb : Fin (R+1) → ℕ)

local notation3 "strings" => fun j : Fin dir.entries => Source.siteWithTally (description := dir.description) header cap (fs j) (tally j)
local notation "start" => freeStart P lib r w n
local notation3 "wired" => wiring P lib (S.joint dir start pack boot geom bootBits geomBits strings) d link n e fit
local notation3 "PL" => fun u => Wiring.pinLayout (wired) u (ib u) (hb u) (sb u)

variable {D sites edges ports C levels ownerBits L : ℕ} {Port σ O : Type} [Fintype Port] [Fintype σ] {bits : Port → ℕ}
    (N : Network D Port bits) (cell : N.Site → Fin C) (state : N.Site → Site)
    (sid : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin edges) (portID : Port ↪ Fin ports)
    (F : Fields sites edges ports C levels ownerBits w σ) (x : σ → Bool)
    (physical : Represents N cell (fun v => (state v).size) sid edgeID portID F x)
    (codes : ∀ c, (F.cells c).val=c.val)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c<2^w)
    (boxes : Fin sites → List (Source.Box O)) (entry : Fin dir.entries → Fin sites)
    (host : Fin dir.entries → N.Site) (hosts : ∀ i, entry i=sid (host i))
    (live : Fin L → Port) (frame origin gap digits : ℕ) (before placed : ℕ → ℕ)

local notation3 "l" => RoutingOutputs.privateLayout frame origin edges C dir.entries dir.description gap
local notation3 "pp" => Packing.Directory.ISA.placement placed (l).raw

include physical codes sizeFit hosts in
/-- The original pointer pin of the shared signed frame addresses the received
private literal at the correct host team. Network geometry supplies the owning
cell and the complete preceding bank width. -/
theorem joint_signedPointer_delivered
    (geo : RoutingOutputs.Image F (sid ∘ host) (portID ∘ live) x origin before)
    (image : (l).Image before dir.entries placed) (placedFit : (l).Fits w before)
    (delivery : ReturnedDelivery (wired) pin ext wire dir (pp) lp team arena stride H PL)
    (jointRoom : JointRoom dir start a boot geom) (teams : dir.teams=R+1)
    (tail : 0 < dir.literal/2) (short : dir.description ≤ dir.literal/2)
    (volume : dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2))
    (j : Fin dir.entries) (bodyRoom : (Source.boxBody (fs j)).length ≤ cap)
    (tallyRoom : header+cap+(tally j).length ≤ dir.description)
    (address : opaquePointer (fun c => arena+c*stride) (fun c => before ((l).supplied+c))
      ((l).owner before) gap dir.description j < 2^w) :
    Source.Delivered (description := dir.description) (readings (H (team (cell (host j)).val)).history.val.2.2)
      (ParseBatchSort.value fun b => (SignedFields.frame F boxes entry arena stride gap dir.description g digits).eval
        x (.inr j,b)) header (fs j) := by
  have facts := geo.placed N cell (fun v => (state v).size) sid edgeID portID F physical codes sizeFit host live origin before
  have owns : (l).owner before j.val = (cell (host j)).val := by
    simpa only [RoutingOutputs.privateLayout,PrivatePlacement.Layout.owner,Packing.Directory.ISA.placement,
      Nat.mul_comm j.val 2] using congrArg Prod.fst (facts.1 j)
  rw [SignedFields.pointer_opaque F N cell (fun v => (state v).size) sid edgeID portID physical codes sizeFit
    boxes entry host hosts live frame origin arena stride gap dir.description before g digits geo placedFit j address]
  have sent := joint_opaquePointer_delivered P lib S dir pack boot geom bootBits geomBits header cap fs tally fit pin ext wire
    lp team arena stride H ib hb sb (l) before placed image placedFit rfl rfl delivery jointRoom teams tail short volume
    j bodyRoom tallyRoom
  rw [owns] at sent
  exact sent

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryChosenReceipt
section
/-! # The original private tape at its emitted address on the fixed interpreter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Transmission RoutingISA.Pins
open CellSparse Packet CellPacketGeometry.History Packing Packing.Inherited Crossing
open CellAddresses CellAddressCircuit CellAddressPhysical CellPacketGeometry.History.Native

section
variable {pc reg k routines R r w a d link n e : ℕ}
variable (program : UniversalMachine.Program) (P : TeamOpcode.Program pc reg k routines)
variable (S : SiteData R r reg k w a) (D : Packing.Directory.Layout) (pack : Fin (R+1) → ReferencePacket w d)
variable (boot geom : GeometryAdvice.Stripe) (bootBits geomBits : Fin (R+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool) (fit : fitsWith program reg k r w a R link n e)
variable (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
variable (wire : Routing.WireLayout (R+1) r link) (pp lp : ℕ → ℕ × ℕ)
variable (owner : ℕ → Fin (R+1)) (origin stride : ℕ) (H : Fin (R+1) → TeamHistory w)
variable (ib hb sb : Fin (R+1) → ℕ)

local notation "start" => freeStartWith program r k reg w n
local notation "sites" => S.joint D start pack boot geom bootBits geomBits strings
local notation "wired" => wiringWith program P sites d link n e fit
local notation "PL" => fun u => Wiring.pinLayout (wired) u (ib u) (hb u) (sb u)
local notation "Transfer" => ReturnedDelivery (wired) pin ext wire D pp lp owner origin stride H PL

/-- A protected private row is copied from the installed source literal on its
actual local or remote route. The unused head of that literal is unconstrained. -/
theorem joint_private_received_of_row (delivery : Transfer)
    (literal : ∀ (u : Fin (R+1)) (p : Fin r),
      ((wired).processorFields u pin ext (ib u) (hb u) (sb u)).literal p =
        List.ofFn (fun i : Fin D.literal => D.literalBit (wired).literalHead strings u p i))
    (teams : D.teams = R+1) (tail : 0 < D.literal/2) (short : D.description ≤ D.literal/2)
    (capacity : D.entries*D.description ≤ D.teams*D.processors*(D.literal/2))
    (entry : Fin D.entries) (b : Fin D.description) :
    (H (owner (pp entry).1)).history.val.2.2 (origin+(pp entry).1*stride+(pp entry).2+b.val) =
      Fin.ofNat _ (strings entry b).toNat := by
  obtain ⟨row,mem,j,hj,field,team,proc,off,hc,hs,bit⟩ :=
    D.private_literal_row pp lp (wired).literalHead strings entry b delivery.positive tail short capacity
  let u : Fin (R+1) := ⟨row.team,teams ▸ team⟩
  have count : D.processors = r := (delivery.dimensions u).1
  let p : Fin r := ⟨row.processor,count ▸ proc⟩
  let o : Fin (PL u).literal := ⟨row.offset+j,(delivery.dimensions u).2 ▸ off⟩
  have read := (delivery.receipt row mem j hj u rfl).read
  have src := (delivery.loaded u).literal p o
  change (H u).initial (row.processor*(PL u).stride+(row.offset+j)) =
    TeamTapeInputEmit.headerWord w (((wired).processorFields u pin ext (ib u) (hb u) (sb u)).literal p) (row.offset+j) at src
  have lit := literal u p
  rw [lit] at src
  have source : row.sourceBase (PL u)+j = row.processor*(PL u).stride+(row.offset+j) := by
    rw [Packing.Directory.Row.sourceBase,ite_eq_left field,Nat.add_assoc]
  rw [source] at read
  have exactBit : TeamTapeInputEmit.headerWord w
      (List.ofFn (fun x : Fin D.literal => D.literalBit (wired).literalHead strings u p x)) (row.offset+j) =
        Fin.ofNat _ (strings entry b).toNat := by
    simp [TeamTapeInputEmit.headerWord,off,u,p,bit]
  have result := read.trans (src.trans exactBit)
  rw [hc,Nat.add_assoc (origin+(pp entry).1*stride),hs,← Nat.add_assoc (origin+(pp entry).1*stride)] at result
  exact result


/-- Every bit of the installed one-copy site description, including its
tally suffix, is present at the actual receiver of this fixed processor
program. The sorter, packet prefix and literal offset belong to that same
program. -/
theorem joint_private_received_with (delivery : Transfer) (room : JointRoom D start a boot geom)
    (teams : D.teams = R+1) (tail : 0 < D.literal/2) (short : D.description ≤ D.literal/2)
    (capacity : D.entries*D.description ≤ D.teams*D.processors*(D.literal/2))
    (entry : Fin D.entries) (b : Fin D.description) :
    (H (owner (pp entry).1)).history.val.2.2 (origin+(pp entry).1*stride+(pp entry).2+b.val) =
      Fin.ofNat _ (strings entry b).toNat := by
  exact joint_private_received_of_row program P S D pack boot geom bootBits geomBits strings fit
    pin ext wire pp lp owner origin stride H ib hb sb delivery (fun u p =>
      joint_literal_with program P S D pack boot geom bootBits geomBits strings fit u pin ext (ib u) (hb u) (sb u) room p)
    teams tail short capacity entry b

end

section
variable {pc reg k routines g R r w a d link n e : ℕ}
variable (program : UniversalMachine.Program) (P : TeamOpcode.Program pc reg k routines)
variable (S : SiteData R r reg k w a) (dir : Packing.Directory.Layout) (pack : Fin (R+1) → ReferencePacket w d)
variable (boot geom : GeometryAdvice.Stripe) (bootBits geomBits : Fin (R+1) → List Bool)
variable (strings : Fin dir.entries → Fin dir.description → Bool)
variable (fit : fitsWith program reg k r w a R link n e) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
variable (wire : Routing.WireLayout (R+1) r link) (lp : ℕ → ℕ × ℕ) (team : ℕ → Fin (R+1))
variable (arena stride : ℕ) (H : Fin (R+1) → TeamHistory w) (ib hb sb : Fin (R+1) → ℕ)

local notation "start" => freeStartWith program r k reg w n
local notation3 "wired" => wiringWith program P (S.joint dir start pack boot geom bootBits geomBits strings) d link n e fit
local notation3 "PL" => fun u => Wiring.pinLayout (wired) u (ib u) (hb u) (sb u)

variable {D sites edges ports C levels ownerBits L : ℕ} {Port σ O : Type} [Fintype Port] [Fintype σ] {bits : Port → ℕ}
    (N : Network D Port bits) (cell : N.Site → Fin C) (state : N.Site → Site)
    (sid : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin edges) (portID : Port ↪ Fin ports)
    (F : Fields sites edges ports C levels ownerBits w σ) (x : σ → Bool)
    (physical : Represents N cell (fun v => (state v).size) sid edgeID portID F x)
    (codes : ∀ c, (F.cells c).val=c.val)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c<2^w)
    (boxes : Fin sites → List (Source.Box O)) (entry : Fin dir.entries → Fin sites)
    (host : Fin dir.entries → N.Site) (hosts : ∀ i, entry i=sid (host i))
    (live : Fin L → Port) (frame origin gap digits : ℕ) (before placed : ℕ → ℕ)

local notation3 "l" => RoutingOutputs.privateLayout frame origin edges C dir.entries dir.description gap
local notation3 "pp" => Packing.Directory.ISA.placement placed (l).raw

include physical codes sizeFit hosts in
/-- Every charged original bit is delivered at the address selected by the
actual public pointer circuit, on this exact receiving team. These are the
original factor bytes and report sidecar even when the ensuing private
validator has zero value. -/
theorem chosen_descriptor_bits (geo : RoutingOutputs.Image F (sid ∘ host) (portID ∘ live) x origin before)
    (image : (l).Image before dir.entries placed) (placedFit : (l).Fits w before)
    (delivery : ReturnedDelivery (wired) pin ext wire dir (pp) lp team arena stride H PL)
    (jointRoom : JointRoom dir start a boot geom) (teams : dir.teams=R+1)
    (tail : 0 < dir.literal/2) (short : dir.description ≤ dir.literal/2)
    (volume : dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2))
    (j : Fin dir.entries)
    (address : opaquePointer (fun c => arena+c*stride) (fun c => before ((l).supplied+c)) ((l).owner before)
      gap dir.description j < 2^w) (b : Fin dir.description) :
    (readings (H (team (cell (host j)).val)).history.val.2.2)
      ((ParseBatchSort.value fun t => (SignedFields.frame F boxes entry arena stride gap dir.description g digits).eval
        x (.inr j,t))+b.val) = (strings j b).toNat := by
  have facts := geo.placed N cell (fun v => (state v).size) sid edgeID portID F physical codes sizeFit host live origin before
  have owns : (l).owner before j.val = (cell (host j)).val := by
    simpa only [RoutingOutputs.privateLayout,PrivatePlacement.Layout.owner,Packing.Directory.ISA.placement,
      Nat.mul_comm j.val 2] using congrArg Prod.fst (facts.1 j)
  rw [SignedFields.pointer_opaque F N cell (fun v => (state v).size) sid edgeID portID physical codes sizeFit
    boxes entry host hosts live frame origin arena stride gap dir.description before g digits geo placedFit j address]
  have coords := opaquePlacement (l) image placedFit j
  change (pp) j = _ at coords
  have received := joint_private_received_with program P S dir pack boot geom bootBits geomBits strings fit pin ext wire
    (pp) lp team arena stride H ib hb sb delivery jointRoom teams tail short volume j b
  have stored := congrArg Fin.val received
  rw [Fin.val_ofNat,Nat.mod_eq_of_lt ((Bool.toNat_lt _).trans_le
    (Nat.one_lt_pow delivery.word.ne' (by decide : 1 < 2)))] at stored
  have owner : ((pp) j.val).1 = (cell (host j)).val := (congrArg Prod.fst coords).trans owns
  rw [owner] at stored
  simpa only [coords,owns,opaquePointer,readings,show (l).gap=gap from rfl,
    show (l).desc=dir.description from rfl,Nat.add_assoc] using stored

end
end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometrySignedPublished
section
/-! # Published signed pointers and cell-local received source metadata

The original payload appears at its emitted pointer in the particular receiving
cell identified by the actual original roster. Between delivery and the typed
task builder only the addressed header and used body of a selected original
need survive, together with the three public source intervals.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open Crossing Packing Packing.Inherited FrozenTape CellSparse CellSparse.Packet CellSparse.Packet.Source
open CellAddressCircuit SiteWords LiveWords ParseBatchSort RoutingISA RoutingISA.CellPacket VPVNP.BurstRAM

section Signed

variable {a m n C d k w entries g digits s p q dest H : ℕ} {σ I Orig : Type} [Fintype σ]
variable (F : Fields a m n C d k w σ) (boxes : Fin a → List (Source.Box Orig)) (entry : Fin entries → Fin a)
variable (arena stride gap desc : ℕ) (x : σ → Bool)
variable (T : Template (FinalReports.Spare.Field C g digits (Fin entries)) I (Fin entries) s (C+1))
variable (fields : Fin s → I → ℕ) (G : SiteWords.Directory (Fin s) (Fin entries) (C+1)) (mem : ℕ → ℕ)

local notation3 "signedArgs" => fun e => value (fun b => (SignedFields.frame F boxes entry arena stride gap desc g digits).eval x (e,b))
local notation3 "emittedSlot" => fun j : Fin entries => (signedArgs) (.inr j)
local notation3 "ptr" => fun j : Fin entries => (Sum.inl (Sum.inr j) : T.Fields)

/-- Every real cell's preserved public intervals have descriptors addressed
by the signed circuit's original pointer fields. The section bounds come from
the actual published marker columns. -/
theorem Published.signedCells (h : Published G p q dest H ptr (T.arguments signedArgs fields) mem) (fs : Fin entries → List Factor) :
    ∃ hf : (C+1)+G.words.length+(C+1)≤2^p,
    ∃ hs : (C+1)+(CellPacketGeometry.Schema.coords (G.referenceRows ptr).length).length+(C+1)≤2^q,
    ∀ c : Fin C, ∀ ext scratch burst external,
      let words := sectionRange mem dest (Markers.start hf c.castSucc) (Markers.stop hf c.castSucc)
      let table := sectionRange mem (descriptorBank dest p) (Markers.start hs c.castSucc) (Markers.stop hs c.castSucc)
      let placed := G.placed c.castSucc H emittedSlot fs words.1 table.1 ext scratch burst external
      let geom := words.1+((Supplement.prefixParts placed).flatMap Part.publicBuffer).length
      CellMemory placed geom (descriptorBank dest p+mem (descriptorBank dest p+(2^q+(Markers.stop hs c.castSucc).val))) mem := by
  obtain ⟨hf,hs,all⟩ := h.cells emittedSlot fs (fun _ => rfl)
  exact ⟨hf,hs,fun c => all c.castSucc⟩

end Signed

private theorem prefix_original {O : Type} (p : Placed O) (j : O) :
    Part.original j∈Supplement.prefixParts p ↔ j∈p.boxes.filterMap Sum.getRight? := by
  simp only [Supplement.prefixParts,List.mem_cons,reduceCtorEq,false_or,List.mem_map,List.mem_filterMap]
  constructor
  · rintro ⟨b,hb,h⟩
    rcases b with fs|i
    · exact nomatch h
    · exact ⟨.inr i,hb,congrArg some (Part.original.inj h)⟩
  · rintro ⟨b,hb,h⟩
    rcases b with fs|i
    · exact nomatch h
    · exact ⟨.inr i,hb,congrArg Part.original (Option.some.inj h)⟩

section Received

variable {a C cap d t J w description : ℕ} {R B U V E : Type}
variable (S : FrozenTape.Schema R B) (L : FrozenTape.Schema U V) (entry : Fin J ↪ Fin a) (known : Fin a → List (List Factor))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
variable (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)

local notation3 "G₀" => directory S L (originalBoxes entry known) sh lh priv rep args x y cells off box

/-- An original present in this real cell's source prefix is owned by this
same cell according to the retained physical entry map. -/
theorem originalPrefix_receiver (c : Fin C) (p : Placed (Fin J)) (hb : p.boxes=(G₀).cellBoxes c.castSucc)
    (j : Fin J) (selected : Part.original j∈Supplement.prefixParts p) : cells (entry j)=c := by
  apply (originalDelivery_mem S L entry known sh lh priv rep args x y cells off box c j).mp
  rw [←hb]
  exact (prefix_original p j).mp selected

/-- Transport the real receiving cell's literal to the memory checkpoint read
by the task builder. Only meaningful bytes of selected descriptions are read. -/
theorem delivered_at_checkpoint (c : Fin C) (p : Placed (Fin J)) (hb : p.boxes=(G₀).cellBoxes c.castSucc)
    (received : Fin C → Memory w) (m : Memory w)
    (receipt : ∀ j, Delivered (description:=description) (readings (received (cells (entry j)))) (p.slot j) p.headerWidth (p.factors j))
    (kept : ∀ j, Part.original j∈Supplement.prefixParts p → ∀ b : Fin description, b.val<(siteData p.headerWidth (p.factors j)).length →
      readings m (p.slot j+b.val)=readings (received c) (p.slot j+b.val))
    (j : Fin J) (selected : Part.original j∈Supplement.prefixParts p) :
    Delivered (description:=description) (readings m) (p.slot j) p.headerWidth (p.factors j) := by
  have h := receipt j
  rw [originalPrefix_receiver S L entry known sh lh priv rep args x y cells off box c p hb j selected] at h
  exact fun b used => (kept j selected b used).trans (h b used)

/-- Published geometry and the genuine per-owner received bytes provide the
three public source sections and private opaque chunks read from the same
post-builder memory. All preservation is restricted to those sections. -/
theorem CellMemory.metadata_received (c : Fin C) (owned : Supplement.Batch.Owned (Fin J))
    (hb : owned.placed.boxes=(G₀).cellBoxes c.castSucc) {exclusive : ℕ} {origin : ℕ → ℕ}
    (pub : CellMemory owned.placed owned.geometry exclusive origin) (received : Fin C → Memory w) (m : Memory w)
    (receipt : ∀ j, Delivered (description:=description) (readings (received (cells (entry j))))
      (owned.placed.slot j) owned.placed.headerWidth (owned.placed.factors j))
    (kept : ∀ j, Part.original j∈Supplement.prefixParts owned.placed → ∀ b : Fin description,
      b.val<(siteData owned.placed.headerWidth (owned.placed.factors j)).length →
      readings m (owned.placed.slot j+b.val)=readings (received c) (owned.placed.slot j+b.val))
    (descKept : ∀ i : Fin (descriptors (Supplement.prefixChunks owned.placed)).length,
      readings m (owned.placed.descriptorBase+i.val)=origin (owned.placed.descriptorBase+i.val))
    (pubKept : ∀ i : Fin ((Supplement.prefixParts owned.placed).flatMap Part.publicBuffer).length,
      readings m (owned.placed.publicBase+i.val)=origin (owned.placed.publicBase+i.val))
    (geomKept : ∀ i : Fin (fieldList record owned.placed.rows++fieldList vector owned.placed.reports).length,
      readings m (owned.geometry+i.val)=origin (owned.geometry+i.val))
    (room : ∀ j, owned.placed.headerWidth+(boxBody (owned.placed.factors j)).length≤description)
    (fits : ∀ j, (boxBody (owned.placed.factors j)).length<2^owned.placed.headerWidth)
    (extra : WordsAt (readings m) owned.layout.supplement (owned.extra.flatMap record)) :
    Supplement.Batch.Original owned.metadata owned.layout owned.geometry owned.extra m :=
  pub.metadata owned m descKept pubKept geomKept
    (delivered_at_checkpoint S L entry known sh lh priv rep args x y cells off box c owned.placed hb received m receipt kept)
    room fits extra

end Received
end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenSignedLiteral
section
/-! # Joint installation of the public gate packet and original signed verifier literals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open scoped Classical BigOperators

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally rw pinWidth pc a link ec axes d : ℕ}
    (reader : ChosenReader chart (R+1) r mult tally rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
local notation "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)

variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (valuation entry totals : Fin (R+1) → ℕ) (old : Fin (R+1) → Fin 81 → Word rw)
    (L : Routing.WireLayout (R+1) r link)
    {reserve o field : ℕ} (t : Table (Fin reserve ⊕ Fin 0) o field)
    (boot : Stripe) (bootBits : Fin (R+1) → List Bool) (gap : ℕ)

local notation "tiles" => GridHosts.tileCount axes d
local notation "boxCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "bodyCap" => BottomGridBank.bodyBudget boxCap
local notation "H₀" => headerFactor*logWidth r (k+1)
local notation "dB" => seedDescriptionWidth (k+1) r axes d H₀ bodyCap
local notation3 (prettyPrint := false) "arena" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local notation3 (prettyPrint := false) "fresh" => StartupArena.next arena+gap
local notation3 (prettyPrint := false) "off" => StartupArena.literal arena/4
local notation3 (prettyPrint := false) "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve t.size o field*rw) r
local notation3 (prettyPrint := false) "st" => Allocation.stripe fresh reserve t.size o field off ell
local notation3 (prettyPrint := false) "ext" u => Allocation.fields (old u) fresh reserve t.size o field off ell
local notation3 (prettyPrint := false) "place" => fun u : Fin (R+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (ext u)
local notation3 (prettyPrint := false) "geometryBits" => fun _ : Fin (R+1) =>
  GeometryAdvice.serialized (GeometryAdvice.packet (w:=rw) fresh (Allocation.packed fresh reserve t.size o field rw) t
    (fun i => StartupArena.broadcastBase arena+1+Fin.val i))
local notation3 (prettyPrint := false) "dir" => freeDirectory R r (arena).literal link tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) dB
local notation3 (prettyPrint := false) "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord) sites edges ports
  copies bundles H₀
local notation3 (prettyPrint := false) "data" => reader.startupSitesWith physical P S place fit dir boot st bootBits
  geometryBits strings L.header

/-- One array of literal fields is fixed before the public pin and external wire
assignment. Its gate stripe contains the actual serialized fixed-address table.
The remaining field carries precisely the routed verifier's own private codes. -/
noncomputable def ChosenReader.frozenSignedData : SiteData R r 64 32 rw a := data

/-- A later choice of wire layout with the same broadcast length uses
exactly the same fixed public gate and private verifier literals. -/
theorem ChosenReader.frozenSignedData_header (L' : Routing.WireLayout (R+1) r link) (same : L.header=L'.header) :
    reader.frozenSignedData physical P S fit W pos sites edges ports copies bundles headerFactor valuation entry totals
      old L t boot bootBits gap =
    reader.frozenSignedData physical P S fit W pos sites edges ports copies bundles headerFactor valuation entry totals
      old L' t boot bootBits gap := by
  unfold ChosenReader.frozenSignedData
  rw [same]

/-- The private source used to install the descriptions, with its actual signed
parameter numbers, remains the verifier of the coefficient query after this
specific joint installation. This holds simultaneously for every pin, exterior,
team and scalar specialization, including zero entries. -/
theorem ChosenReader.frozenSignedData_query {F Gadget : Type} [CommRing F]
    (values : Gadget → F) (u : Fin (R+1)) (pin : Fin indexWidth → Bool)
    (wire : Exterior R r link → Bool) :
    let installed := wiringWith physical P data indexWidth link (k+1) ec fit
    (∑ z : W.Hidden pos, (W.seedGrid pos).value
      (fun v b g => interpret values (W.seedTags pos z v b g)) (fun i _ => publicBits installed u pin wire i)) =
    MvPolynomial.map (Int.castRingHom F) (∑ inside : Wires.Edge r 64 rw ec (rw+1) → Bool,
      ∏ i, labelQuery (Fin.last k) (0 : ParseTable.State (Fin (k+1) × Bool) s) (installed.word pin wire inside u i)) := by
  exact WiredWitness.tape_seed_value (D:=D) (q:=axes) (depth:=d) (R:=R) (r:=r) (pins:=indexWidth)
    (link:=link) (k:=k) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1) (a:=tail) (order:=gridOrder)
    (s:=s) (Gadget:=Gadget) (E:=F) physical fit W pos values ((data).enrichedFree physical P (k+1) ec link) u pin wire

local notation3 (prettyPrint := false) "wired" => wiringWith physical P data indexWidth link (k+1) ec fit
local notation3 (prettyPrint := false) "base" => S.withOperands (reader.siteOperandsWith physical P S place fit L.header)
local notation3 (prettyPrint := false) "packets" => fun u : Fin (R+1) => reader.packetAt (place u)
local notation3 (prettyPrint := false) "factors" => W.seedLiteralFactors pos (ParseTable.signedLiteralCode ord) sites edges ports copies bundles

/-- Every completed authenticated route on the installed literal delivers the
original verifier body and its own report-sidecar fields at the actual assigned
receiver, irrespective of later cell checks or scalar values. -/
theorem ChosenReader.frozenSignedData_received (pin : Fin indexWidth → Bool) (wire : Exterior R r link → Bool)
    (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (origin stride : ℕ) (runs : Fin (R+1) → TeamHistory rw)
    (ib hb sb : Fin (R+1) → ℕ) (delivery : ReturnedDelivery wired pin wire L dir pp lp owner origin stride runs
      (fun u => Wiring.pinLayout wired u (ib u) (hb u) (sb u)))
    (room : JointRoom dir (freeStartWith physical r 32 64 rw (k+1)) a boot st)
    (tailPos : 0 < (dir).literal/2) (short : dB ≤ (dir).literal/2)
    (capacity : (bundles*tiles)*dB ≤ (R+1)*r*((dir).literal/2))
    (rep : (k+1+s+2)^24 ≤ r) (hf : 8 ≤ headerFactor) (small : boxCap ≤ k+1) (len : dB ≤ k+1)
    (j : Fin (bundles*tiles)) :
    let c := gridOrder (finProdFinEquiv.symm j).2
    let ps := W.seedPositions pos (ParseTable.signedLiteralCode ord) sites edges ports c
    let slot := origin+(pp j).1*stride+(pp j).2
    let mem := (runs (owner (pp j).1)).history.val.2.2
    (RoutingISA.CellPacket.Chunk.box slot H₀ (CellSparse.Packet.Source.boxBody (factors j))).Stored (fun a => (mem a).val) ∧
      DiagonalTallyBits.WordsAt mem (slot+H₀+bodyCap) (TallySidecar.words H₀ ps) ∧
      (TallySidecar.words H₀ ps).map TapeWord.value = TallySidecar.fields ps := by
  intro c ps slot mem
  have stateFit := seed_states_le (k+1) s r rep
  have hr : 1 ≤ r := (Nat.one_le_pow 24 _ (by omega)).trans rep
  have hg : Fintype.card (Fin (k+1) × Bool) + s + 1 ≤ r := by
    simpa only [ParseTable.State,Fintype.card_fin] using stateFit
  refine W.seedLiteralMatrix_decoded pos (ParseTable.signedLiteralCode ord) sites edges ports copies
    j mem slot hr hg hf small len (ParseTable.signedLiteralCode_bound ord) ?_
  intro bit
  have heard := joint_private_received_with physical P base dir packets boot st bootBits geometryBits strings fit
    pin wire L pp lp owner origin stride runs ib hb sb delivery room rfl tailPos short capacity j bit
  exact (congrArg Fin.val heard).trans (Nat.mod_eq_of_lt ((Bool.toNat_lt _).trans_le
    (Nat.one_lt_pow delivery.word.ne' (by decide : 1 < 2))))

open CellPacketGeometry.History.Native CellSparse.Packet Packing.Inherited Packing.CellAddresses
open Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.BottomReports DiagonalTallyCellReports

variable {siteCap edgeCap portCap cellCount levels keyWidth liveCount gx : ℕ} {Port X O : Type}
    [Fintype Port] [Fintype X] {pw : Port → ℕ}
    (N : Network D Port pw) (cell : N.Site → Fin cellCount) (state : N.Site → Site)
    (sid : N.Site ↪ Fin siteCap) (edgeID : N.Edge ↪ Fin edgeCap) (portID : Port ↪ Fin portCap)
    (F : Fields siteCap edgeCap portCap cellCount levels keyWidth rw X) (x : X → Bool)
    (boxes : Fin siteCap → List (Source.Box O)) (idRow : Fin (bundles*GridHosts.tileCount axes d) → Fin siteCap)
    (host : Fin (bundles*GridHosts.tileCount axes d) → N.Site) (live : Fin liveCount → Port)
    (frame dest sourceBase stride reportGap digits : ℕ) (before placed : ℕ → ℕ)
local notation3 (prettyPrint := false) "pl" => RoutingOutputs.privateLayout frame dest edgeCap cellCount
  (bundles*tiles) dB reportGap
local notation3 (prettyPrint := false) "sourceWord" j => ParseBatchSort.value (fun bit =>
  (SignedFields.frame F boxes idRow sourceBase stride reportGap dB gx digits).eval x (.inr j,bit))

/-- The actual signed pointer operand reaches every original private bit of
this report bundle at its assigned team. Its body and sidecar are authenticated
before, and independently of, all reported use choices. -/
theorem ChosenReader.frozenSignedData_reportReceipt (pin : Fin indexWidth → Bool) (wire : Exterior R r link → Bool)
    (lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (runs : Fin (R+1) → TeamHistory rw) (ib hb sb : Fin (R+1) → ℕ)
    (represented : Represents N cell (fun v => (state v).size) sid edgeID portID F x)
    (codes : ∀ c, (F.cells c).val=c.val)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c<2^rw)
    (hostRows : ∀ j, idRow j = sid (host j))
    (picture : RoutingOutputs.Image F (sid ∘ host) (portID ∘ live) x dest before)
    (placement : (pl).Image before (bundles*tiles) placed) (placeFit : (pl).Fits rw before)
    (delivery : ReturnedDelivery wired pin wire L dir (Directory.ISA.placement placed (pl).raw) lp owner sourceBase stride runs
      (fun u => Wiring.pinLayout wired u (ib u) (hb u) (sb u)))
    (room : JointRoom dir (freeStartWith physical r 32 64 rw (k+1)) a boot st)
    (tailPos : 0 < (dir).literal/2) (short : dB ≤ (dir).literal/2)
    (capacity : (bundles*tiles)*dB ≤ (R+1)*r*((dir).literal/2))
    (j : Fin (bundles*tiles))
    (address : CellPacketGeometry.History.opaquePointer (fun c => sourceBase+c*stride) (fun c => before ((pl).supplied+c))
      ((pl).owner before) reportGap dB j < 2^rw)
    (layout : ReportLayout) (headerWidth : layout.fieldWidth=H₀) (bodyWidth : layout.bodyCap=bodyCap)
    (b : ReportBundle) (siteSlot : b.header.siteSlot = sourceWord j)
    (body : b.factors = factors j)
    (sidecar : b.positions = W.seedPositions pos (ParseTable.signedLiteralCode ord) sites edges ports
      (gridOrder (finProdFinEquiv.symm j).2)) :
    b.delivered layout dB (readings (runs (owner (cell (host j)).val)).history.val.2.2) := by
  intro bit
  rw [siteSlot,body,sidecar,headerWidth,bodyWidth]
  exact chosen_descriptor_bits physical P base dir packets boot st bootBits geometryBits strings fit pin wire L lp
    owner sourceBase stride runs ib hb sb N cell state sid edgeID portID F x represented codes sizeFit boxes idRow
    host hostRows live frame dest reportGap digits before placed picture placement placeFit delivery room rfl
    tailPos short capacity j address bit

section PhysicalBoot

open RoutingISA.Evaluator JointHeader BorderVNP.Cube RoutingISA.CompactMachine

variable (task : Fin (R+1) → SignedTaskArena.Layout) (rawBase teamBase totalBase : Fin (R+1) → ℕ)
    (cubeD cubeN blocks box lanes symbols : ℕ)
local notation3 (prettyPrint := false) "signedOld" u => (task u).extension (rawBase u) (teamBase u) (totalBase u) (old u)
local notation3 (prettyPrint := false) "imageOld" => fun u : Fin (R+1) => CubeHeaderInstall.pinFields (signedOld u)
  (Allocation.stop fresh reserve (Table.size t) o field rw) cubeD (cubeN+1) (lanes*box) blocks reserve
  (Physical.declarationCap cubeN cubeD blocks box lanes symbols)
local notation3 (prettyPrint := false) "overlay₀" v => CubeHeaderInstall.jointFields v fresh reserve (Table.size t) o field
  off ell cubeD cubeN blocks box lanes symbols
local notation3 (prettyPrint := false) "signedExt" => fun u : Fin (R+1) => overlay₀ (signedOld u)
local notation3 (prettyPrint := false) "signedPlaces" => fun u : Fin (R+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (signedExt u)
local notation3 (prettyPrint := false) "signedData" => reader.frozenSignedData physical P S fit W pos sites edges ports copies
  bundles headerFactor valuation entry totals imageOld L t boot bootBits gap
local notation3 (prettyPrint := false) "adOff" => adviceOffsetWith physical r 32 64 rw (k+1)
local notation3 (prettyPrint := false) "first" => freeStartWith physical r 32 64 rw (k+1)

set_option maxHeartbeats 2100000 in
/-- The same installed private W literals, public gate table and signed-task
reader fields serve all the live pins. Every positive exterior on the actual
sewn tape has its native timed boot, full 81-word image and delivered source
fields, before any private preparation or route check. -/
theorem ChosenReader.frozenSignedBoot (fixed : Routing.Block (R+1))
    (regions : JointRoom dir first a boot st) (copyRoom : reader.packetBitCount ≤ r)
    (ceiling : (arena).next < 2^rw) (hw : 0<rw) :
    let T := signedData
    let sewn := SewnTape.wiring (regs:=64) (w:=rw) (ec:=ec) (width:=rw+1) physical fit
      (T.enrichedFree physical P (k+1) ec link) indexWidth
    let packet := fun u : Fin (R+1) => reader.packetAt (signedPlaces u)
    let args := fun u => (arena).unitAddresses adOff (packet u)
    let frame := fun u => sewn.transferFrame u (args u).header (args u).dst
    (∀ u, (args u).Fitted sewn u (packet u) (T.publicWords u) adOff ∧
      packetUnitBudget (args u).advice.count rw (frame u) (sewn.pinLayout u (args u).ibase (args u).hbase (args u).starbase) ≤ T.limit.val) →
    ∀ pin : Fin indexWidth → Bool, ∃ B : (x : {z // PositiveExterior sewn args pin rw z}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver sewn T.publicWords T.registers args pin x.val u,
    ∀ x u, let ad := args u
      let F := sewn.processorFields u pin x.val ad.ibase ad.hbase ad.starbase
      let pub := T.publicWords u
      let hdr := observed L x.val fixed
      let m := (B x u).memory
      (B x u).used ≤ T.limit.val ∧ BootHeaderState F (frame u) ad.advice (packet u) pub hdr (B x u).out m ∧
        JointImage dir first a boot st (bootBits u) (geometryBits u) strings u.val F ∧
        LocalRow.BootPins pub (frame u) (signedExt u) hdr m ∧
        ∀ j : Fin 81, m ((pub 0).val+31+j.val) = (task u).extension (rawBase u) (teamBase u) (totalBase u)
          (overlay₀ (old u)) j := by
  intro T sewn packet args frame ready pin
  obtain ⟨B,ok⟩ := reader.booted_positive_sites physical P S fit valuation entry totals signedExt L dir
    boot st bootBits geometryBits strings SparseExterior.driver fixed pin regions copyRoom ceiling hw ready
  refine ⟨B,?_⟩
  intro x u ad F pub hdr mem
  obtain ⟨cost,loaded,fields⟩ := ok x u
  obtain ⟨cube,taskWords⟩ := reader.signedStartup_boot (task u) arena (valuation u) (entry u) (totals u)
    (rawBase u) (teamBase u) (totalBase u) (old u) fresh reserve (Table.size t) o field off ell cubeD cubeN blocks
    box lanes symbols loaded
  rw [(task u).cube_extension_signed (rawBase u) (teamBase u) (totalBase u) (old u)] at cube
  exact ⟨cost,loaded,fields,cube,taskWords⟩

end PhysicalBoot

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenTaskColumns
section
/-! # The signed mode sum on the calibrated physical task and frozen verifier -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Evaluator RoutingISA.Pins RoutingISA.CompactMachine
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales ResiduePins ResidueIndex ResidueBox TeamSite
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators
set_option maxRecDepth 7000
set_option maxHeartbeats 2400000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally rw pinWidth ec axes d : ℕ} {α ξ : ℝ} {K₀ : Type} [Field K₀]
    (cube : FixedCube K₀) (reader : ChosenReader chart (R+1) r mult tally rw pinWidth)

local notation3 (prettyPrint := false) "eval" => signedBody (cube.cubeID paid)
local notation3 (prettyPrint := false) "P" => (signedProgram (cube.cubeID paid)).program
local notation "lib" => siteLibrary SparseExterior.driver
local notation "marker" => fun _ : Fin 8 => some false
local notation3 (prettyPrint := false) "physical" => cube.signedSiteProgram paid
local notation3 (prettyPrint := false) "freeLen" => freeWidth (cube.signedSiteProgram paid) α 32 64 r rw (k+1)
local notation3 (prettyPrint := false) "ell" => link ξ (R+1) (k+1)

variable (geo : Scale (cube.signedSiteProgram paid) ((withStartup (signedBody (cube.cubeID paid))).slots+1)
    64 32 α ξ r (k+1) R rw ec)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth

variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=TeamScales.link ξ (R+1) (k+1)) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+freeWidth (cube.signedSiteProgram paid) α 32 64 r rw (k+1)))
        (cube.signedSiteProgram paid) geo.fits ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=TeamScales.link ξ (R+1) (k+1)) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+freeWidth (cube.signedSiteProgram paid) α 32 64 r rw (k+1))) (cube.signedSiteProgram paid) geo.fits
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (valuation entry totals : Fin (R+1) → ℕ) (old : Fin (R+1) → Fin 81 → Word rw)
    (L : Routing.WireLayout (R+1) r (TeamScales.link ξ (R+1) (k+1)))
    {reserve o field : ℕ} (sourceTable : Table (Fin reserve ⊕ Fin 0) o field)
    (boot : Stripe) (bootBits : Fin (R+1) → List Bool) (gap : ℕ)

local notation "tiles" => GridHosts.tileCount axes d
local notation "boxCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "bodyCap" => BottomGridBank.bodyBudget boxCap
local notation "H₀" => headerFactor*logWidth r (k+1)
local notation "dB" => seedDescriptionWidth (k+1) r axes d H₀ bodyCap
local notation3 (prettyPrint := false) "arena" => reader.startupArenaWith (n:=k+1) (reg:=64) physical freeLen ell L.header
local notation3 (prettyPrint := false) "fresh" => StartupArena.next arena+gap
local notation3 (prettyPrint := false) "off" => StartupArena.literal arena/4
local notation3 (prettyPrint := false) "stripeW" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve sourceTable.size o field*rw) r
local notation3 (prettyPrint := false) "stripe" => Allocation.stripe fresh reserve sourceTable.size o field off stripeW
local notation3 (prettyPrint := false) "deviceExt" u => Allocation.fields (old u) fresh reserve sourceTable.size o field off stripeW
local notation3 (prettyPrint := false) "place" => fun u : Fin (R+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (deviceExt u)
local notation3 (prettyPrint := false) "geometryBits" => fun _ : Fin (R+1) =>
  GeometryAdvice.serialized (GeometryAdvice.packet (w:=rw) fresh (Allocation.packed fresh reserve sourceTable.size o field rw) sourceTable
    (fun i => StartupArena.broadcastBase arena+1+Fin.val i))
local notation3 (prettyPrint := false) "dir" => freeDirectory R r (arena).literal ell tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) dB
local notation3 (prettyPrint := false) "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord) sites edges ports
  copies bundles H₀
variable (task : SignedTaskArena.Layout) (origin inputs guesses gates : ℕ)
local notation3 (prettyPrint := false) "initial" => cube.signedTaskData paid geo arena task origin inputs guesses gates
local notation3 (prettyPrint := false) "adOff" => adviceOffsetWith physical r 32 64 rw (k+1)
local notation3 (prettyPrint := false) "extension" => fun u : Fin (R+1) => deviceExt u
local notation3 (prettyPrint := false) "packets" => fun u : Fin (R+1) => reader.packetAt (place u)
local notation3 (prettyPrint := false) "live" j => (boxPinCodec (pairedTableParameters (k+1) s) reader.rankFits reader.boxFits).encode j
local notation3 (prettyPrint := false) "mac" => TeamSiteEvents.macros (w:=rw) lib ((k+1)^25+1)

/-- All live columns on the actual calibrated signed-task site. The original
private verifier W and cell-source table are fixed for the full sum. The
frame time, signed branches and failed exterior checks therefore use exactly
the same cutoff and original wires as the eventual wired executions. -/
theorem ChosenReader.frozenTask_columns
    (mode : AllocatedPacketModes eval lib marker geo L.header reader.packetBitCount packets)
    (ok : AllocatedPacketReady eval lib marker geo L.header reader.packetBitCount packets)
    (bad : AllocatedPacketRejects eval lib marker geo L.header reader.packetBitCount packets) :
    let T := reader.frozenSignedData physical P initial geo.fits W pos sites edges ports copies bundles
      headerFactor valuation entry totals old L sourceTable boot bootBits gap
    let sewn := SewnTape.wiring (k:=k) (regs:=64) (w:=rw) (ec:=ec) (width:=rw+1) physical geo.fits
      (T.enrichedFree physical P (k+1) ec ell) indexWidth
    let args := fun u => (arena).unitAddresses adOff (packets u)
    (∀ u, let ad := args u
      ad.Fitted sewn u (packets u) (T.publicWords u) adOff ∧
      packetUnitBudget ad.advice.count rw (sewn.transferFrame u ad.header ad.dst)
        (sewn.pinLayout u ad.ibase ad.hbase ad.starbase) ≤ T.limit.val) ∧
    ∀ j : Index (Fin (Module.finrank (ZMod C.p) chart.E)) (Fin (pairedTableParameters (k+1) s)) (chart.pinRadius (R+1) r),
      signedContraction sewn.slot (live j) = (if (live j)=(live reader.star) then 1 else 0)+
        ∑ ext, ∏ u, positiveMaskedNativeValue sewn eval mac T.publicWords T.registers args (live j)
          T.limit.val T.burst.val ((k+1)^25) ext u ∧
      ∀ ext, ¬ PositiveExterior sewn args (live j) rw ext →
        (∏ u, positiveMaskedNativeValue sewn eval mac T.publicWords T.registers args (live j)
          T.limit.val T.burst.val ((k+1)^25) ext u)=0 := by
  exact reader.jointSiteColumns (k:=k) eval lib marker geo L valuation entry totals extension dir boot stripe bootBits
    geometryBits strings mode ok bad (fun _ => task.ordinary arena origin 0 inputs guesses gates (fun _ => 0))
    (fun _ _ => 0) (fun _ _ => false) (fun _ _ _ => false)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenStartupOperands
section
/-! # Measured operands at the chosen signed startup -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open scoped Classical BigOperators

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally rw pinWidth pc a link ec axes d : ℕ}
    (reader : ChosenReader chart (R+1) r mult tally rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
local notation "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)

variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (valuation entry totals : Fin (R+1) → ℕ) (old : Fin (R+1) → Fin 81 → Word rw)
    (L : Routing.WireLayout (R+1) r link)
    {reserve o field : ℕ} (t : Table (Fin reserve ⊕ Fin 0) o field)
    (boot : Stripe) (bootBits : Fin (R+1) → List Bool) (gap : ℕ)

local notation "tiles" => GridHosts.tileCount axes d
local notation "boxCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "bodyCap" => BottomGridBank.bodyBudget boxCap
local notation "H₀" => headerFactor*logWidth r (k+1)
local notation "dB" => seedDescriptionWidth (k+1) r axes d H₀ bodyCap
local notation3 (prettyPrint := false) "arena" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local notation3 (prettyPrint := false) "fresh" => StartupArena.next arena+gap
local notation3 (prettyPrint := false) "off" => StartupArena.literal arena/4
local notation3 (prettyPrint := false) "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve t.size o field*rw) r
local notation3 (prettyPrint := false) "st" => Allocation.stripe fresh reserve t.size o field off ell
local notation3 (prettyPrint := false) "ext" u => Allocation.fields (old u) fresh reserve t.size o field off ell
local notation3 (prettyPrint := false) "place" => fun u : Fin (R+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (ext u)
local notation3 (prettyPrint := false) "geometryBits" => fun _ : Fin (R+1) =>
  GeometryAdvice.serialized (GeometryAdvice.packet (w:=rw) fresh (Allocation.packed fresh reserve t.size o field rw) t
    (fun i => StartupArena.broadcastBase arena+1+Fin.val i))
local notation3 (prettyPrint := false) "dir" => freeDirectory R r (arena).literal link tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) dB
local notation3 (prettyPrint := false) "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord) sites edges ports
  copies bundles H₀
local notation3 (prettyPrint := false) "data" => reader.startupSitesWith physical P S place fit dir boot st bootBits
  geometryBits strings L.header

/-- The fixed gate stripe, arena decoder and original signed descriptions
that the booted geometry semantics reads are precisely the data installed at
this site. The identification holds for all initial extended-frame words. -/
theorem ChosenReader.frozenSignedData_startup :
    reader.frozenSignedData physical P S fit W pos sites edges ports copies bundles headerFactor valuation entry totals
      old L t boot bootBits gap =
      reader.startupSitesWith physical P S place fit dir boot st bootBits geometryBits strings L.header := rfl

/-- The front timing formula reads the exact packet width, tape length and
pin count of this deployed source. In particular the packet contains a full
physical word even at a zero-width private input. -/
theorem ChosenReader.frozenSignedData_frontOperands (u : Fin (R+1)) :
    let deployed := reader.frozenSignedData physical P S fit W pos sites edges ports copies bundles headerFactor
      valuation entry totals old L t boot bootBits gap
    let G := wiringWith physical P deployed indexWidth link (k+1) ec fit
    let packet := reader.packetAt (place u)
    let slot := adviceOffsetWith physical r 32 64 rw (k+1)
    let args := (arena).unitAddresses slot packet
    let op := reader.siteOperandsWith physical P S place fit L.header u
    let f := G.transferFrame u args.header args.dst
    packet.bits.length=reader.packetBitCount ∧ rw≤packet.bits.length ∧ args.header=L.header ∧
      args.dst=(arena).broadcastBase ∧ f.literal=(arena).literal ∧
      op.layout.count=f.processors*f.literal := by
  intro deployed G packet slot args op f
  have size : rw≤packet.bits.length := by
    rw [ReferencePacket.bits_length,ReferencePacket.offset]
    exact (Nat.le_mul_of_pos_right rw (by omega)).trans (Nat.le_add_right _ _)
  exact ⟨reader.packetAt_length _,size,rfl,rfl,rfl,rfl⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankOuterInnerCaps
section
/-! # A single tile budget for all attained inner nodes of the outer history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited InheritedBank PhysicalEpochs
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2200000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

namespace EnrichedOuter.Machine

universe u

variable {S} {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ} {shape : ℕ → PublicCapacity.Shape}
    {W : ℕ → Type} [∀ j, Fintype (W j)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)
    (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)
    (t : ℕ) (ht : t<T) (ord : Fin (fan S) → (packHistory bottom M.epoch t).Index)

local notation3 "children" => fun j => (packHistory bottom M.epoch t).term (ord j)
local notation3 "old" => fun j => M.historyPrivatePrograms rows number bottom base t ht.le (ord j)

/-- The complete outer horizon bounds every genuine stored node on any of its
intermediate histograms, including the original subdivisions at inner depth zero. -/
theorem partialPrivatePrograms_bankWithin_outer (ex : Bool) (B : ℕ) (hbase : SiteCap bottom.val.route base.bankFields ex B)
    (n : ℕ) (hn : n≤S.rounds) (pick : Fin (S.fanIn^n) → Fin (fan S))
    (q : (M t ht).F.FlatHist n hn (((M t ht).run children).flat ∘ pick)) :
    let E := M t ht
    let pr := E.partialPrivatePrograms (rows t ht) number children old n hn pick q
    RecordsWithin (E.F.flatPack n hn ((E.run children).flat ∘ pick) q) pr.bankFields ex (S.publicProgramFactor^T*B) := by
  intro E pr tile
  let childB := S.publicProgramFactor^t*B
  have caps (i : Fin (fan S)) : SiteCap (children i).val.route (old i).bankFields ex childB :=
    M.historyPrivatePrograms_bankCap rows number bottom base ex B hbase t ht.le (ord i)
  have actual := E.partialPrivatePrograms_bankWithin (rows t ht) number children old ex childB caps n hn pick q tile
  have pos : 0 < S.publicProgramFactor := by unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor epochRecordFactor; positivity
  apply (actual.trans (S.partialProgramFactor_le n hn childB)).trans
  change S.publicProgramFactor*(S.publicProgramFactor^t*B) ≤ S.publicProgramFactor^T*B
  rw [←Nat.mul_assoc,←pow_succ']
  exact Nat.mul_le_mul_right B (Nat.pow_le_pow_right pos (Nat.succ_le_of_lt ht))

end EnrichedOuter.Machine
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkHorizon
section
/-! # Uniform site rectangles and expanded-record word budgets for the width compiler -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows
open Packing PublicCapacity EnrichedOuter InheritedBank TeamScales
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
variable {start T w : ℕ}

/-- The site identifiers needed by the inherited-width compiler. They depend solely on
the public schedule and its allocated rectangles. -/
structure WidthRanges (S : SiteSchedule e) (start T w : ℕ) : Prop where
  initial : ∀ t, t<T → (before S start t 0).sites ≤ 2^w
  successor : ∀ t, t<T → ∀ i : Fin S.rounds, (before S start t (i.val+1)).sites ≤ 2^w

/-- The actual selected range certificate supplies the site word fits. -/
theorem WidthRanges.of_ranges {r n : ℕ} {den cut : Fin S.rounds → ℕ}
    (ranges : ∀ t, t<T → ∀ i : Fin S.rounds, Ranges S r n start t i (den i) (cut i)) :
    WidthRanges S start T (60*logWidth r n) :=
  ⟨fun t ht => (boundary_fits S (ranges t ht)).1,
   fun t ht i => (ranges t ht i).words.2.2.2.2.2.2.1⟩

/-- The selected site directory has one slot for each template birth at each actual seed.
The seed cardinality here is the cardinality of the source node's literal index type. -/
theorem width_rectangle (deep : S.floor+1+S.drop*T ≤ start) {t : ℕ} (ht : t<T) (i : Fin S.rounds) :
    (before S start t (i.val+1)).sites = siteCapacity e (S.fanIn*(before S start t i.val).sites)
      (Fintype.card (PublicDenseReceipt.Seed (S.source.pattern i).bins
        (S.source.asPath.depth S.last (S.high (offset S start t)) (i.val+1)))) := by
  change _ = siteCapacity e _ (S.source.stageSeeds S.last (S.high (offset S start t)) i)
  rw [stageSeeds_offset S deep ht i,before_next]
  rfl

/-- Expanded budget at a partial internal depth, including the initial true subdivision. -/
noncomputable def widthBudget (B j : ℕ) : ℕ :=
  (1+∑ i, loadMultiplier e*(S.source.pattern i).record*S.fanIn)^j*
    (1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*B)

/-- One positive true budget per internal depth. -/
theorem widthBudget_pos {B : ℕ} (hB : 0<B) (j : ℕ) : 0 < widthBudget S B j := by
  unfold widthBudget
  positivity

/-- The fixed budget grows by at least the measured multiplier of this one active stage. -/
theorem widthBudget_step (B : ℕ) (i : Fin S.rounds) :
    loadMultiplier e*(S.source.pattern i).record*S.fanIn*widthBudget S B i.val ≤ widthBudget S B (i.val+1) := by
  let f := fun a : Fin S.rounds => loadMultiplier e*(S.source.pattern a).record*S.fanIn
  have one : f i ≤ 1+∑ a, f a :=
    (Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_left _ _)
  apply (Nat.mul_le_mul_right (widthBudget S B i.val) one).trans_eq
  unfold widthBudget
  rw [pow_succ']
  dsimp only [f]
  ac_rfl

/-- All partial internal depths fit the same horizon-wide bound. -/
theorem widthBudget_horizon (B : ℕ) {t j : ℕ} (ht : t<T) (hj : j ≤ S.rounds) :
    widthBudget S (S.publicProgramFactor^t*B) j ≤ S.publicProgramFactor^T*B := by
  have step := S.partialProgramFactor_le j hj (S.publicProgramFactor^t*B)
  have pos : 0 < S.publicProgramFactor := by
    unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor epochRecordFactor
    positivity
  apply step.trans
  rw [←Nat.mul_assoc,←pow_succ']
  exact Nat.mul_le_mul_right B (Nat.pow_le_pow_right pos ht)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankHookWordRoom
section
/-! # Hook address room at every selected inner node

At each node the measured population constant depends on its prepared bins.
The sum of the finitely many node coefficients is fixed before the input and
processor counts. The expanded bank bound at the selected horizon controls
both the scaled hook addresses and the doubled successor extent.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Shortening Packing Packing.Inherited Packing.InheritedBank Packing.CoverScale
open Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The explicit physical hook address bound at every selected shortening node. -/
def Compiled.HookRoom (S : SiteSchedule e) (T w B : ℕ) : Prop :=
  ∀ t < T, ∀ i : Fin S.rounds,
    let b := widthBudget S (S.publicProgramFactor^t*B) i.val
    HookTape.sourceRoom e (0,false) (loadMultiplier e*(S.source.pattern i).record*S.fanIn*b)
      ((measured_population_cap (I := Cube D) (B := (S.source.pattern i).bins.Bin) e S.saving).choose*
        ((S.source.pattern i).record*S.fanIn*b)) < 2^w

private theorem sourceRoom_scaled_le (a b T : ℕ) :
    HookTape.sourceRoom e (0,false) (a*T) (b*T) ≤ HookTape.sourceRoom e (0,false) a b*(T+1) := by
  let extra := BankJoint.addressCoefficient e (0,false)*(BankCharges.bound e*a+a+T)+b
  exact (Nat.le_add_right (HookTape.sourceRoom e (0,false) (a*T) (b*T)) extra).trans_eq
    (by dsimp only [extra, HookTape.sourceRoom]; ring)

private theorem fixed_factor_word_fit {n r A M : ℕ} (hr : 1 ≤ r) (ha : A ≤ n) (hm : M ≤ n) :
    A*(M+1) < 2^(60*logWidth r n) := by
  have fits := Nat.size_le.mp (CellMacro.Generator.size_le_logWidth n r hr)
  calc
    A*(M+1) < 2^logWidth r n*(M+1) := Nat.mul_lt_mul_of_pos_right (ha.trans_lt fits) (Nat.succ_pos _)
    _ ≤ 2^logWidth r n*2^logWidth r n := Nat.mul_le_mul_left _ (hm.trans_lt fits)
    _ = 2^(logWidth r n+logWidth r n) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- The native hook source and twice the successor budget fit the selected word at
every stage of every active epoch, using the original seed multiplicity and epoch count. -/
theorem eventually_calibrated_hook_word_room {a x : ℕ} (s : EpochScales S a x) (dim : 1 ≤ a)
    (headerFactor : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n:ℝ)^ω) →
      ∀ d, d+1 = initialDepth (Fin (Fintype.card (Cube D))) r n →
      ∀ t < epochs (s.τ : ℝ) n, ∀ i : Fin S.rounds,
      let B := initialMass (D := D) n r d (width n (s.α : ℝ)) headerFactor
      let bound := widthBudget S (S.publicProgramFactor^t*B)
      let step := (S.source.pattern i).record*S.fanIn
      HookTape.sourceRoom e (0,false) (loadMultiplier e*(S.source.pattern i).record*S.fanIn*bound i.val)
          ((measured_population_cap (I := Cube D) (B := (S.source.pattern i).bins.Bin) e S.saving).choose*
            (step*bound i.val)) < 2^(60*logWidth r n) ∧
        2*bound (i.val+1) < 2^(60*logWidth r n) := by
  let V (i : Fin S.rounds) := (measured_population_cap (I := Cube D) (B := (S.source.pattern i).bins.Bin)
    e S.saving).choose
  let step (i : Fin S.rounds) := (S.source.pattern i).record*S.fanIn
  let bank (i : Fin S.rounds) := loadMultiplier e*(S.source.pattern i).record*S.fanIn
  let coefficient (i : Fin S.rounds) := HookTape.sourceRoom e (0,false) (bank i) (V i*step i)
  obtain ⟨ω, hω, caps⟩ := eventually_calibrated_bank_word_room S s dim headerFactor
  refine ⟨ω, hω, ?_⟩
  filter_upwards [caps, eventually_ge_atTop (∑ i, coefficient i), eventually_ge_atTop 1] with n room hcoeff hn
  intro r hr maxR d hd t ht i B bound
  let T := epochs (s.τ : ℝ) n
  let M := S.publicProgramFactor^T*B
  have cap : 7*M ≤ TeamScales.width n (1/5) ∧ 7*M < 2^(60*logWidth r n) := (room r hr maxR d hd).2
  have child : bound i.val ≤ M := widthBudget_horizon S B ht i.isLt.le
  have next : bound (i.val+1) ≤ M := widthBudget_horizon S B ht i.isLt
  have rounded : TeamScales.width n (1/5) ≤ n := Nat.floor_le_of_le (by
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n) (by norm_num : (1/5:ℝ) ≤ 1))
  have total : M ≤ n := (Nat.le_mul_of_pos_left _ (by decide : 0 < 7)).trans (cap.1.trans rounded)
  have coeff := (Finset.single_le_sum (f := coefficient) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hcoeff
  constructor
  · change HookTape.sourceRoom e (0,false) (bank i*bound i.val) (V i*(step i*bound i.val)) < _
    rw [← Nat.mul_assoc (V i)]
    exact (sourceRoom_scaled_le (e := e) (bank i) (V i*step i) (bound i.val)).trans_lt
      (fixed_factor_word_fit hr coeff (child.trans total))
  · exact (Nat.mul_le_mul (by decide : 2 ≤ 7) next).trans_lt cap.2

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPhysicalRoomSeed
section
/-! # Concrete original-site roster and one-copy sidecar capacity -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule RoutingISA.CubeArena _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube
open private log_width from OAI.Computability.BorderVNP.TeamProcessorLiteralScale

private theorem header_word_polynomial {n r : ℕ} (hn : 1≤n) (hr : 1≤r) :
    2^(60*logWidth r n) ≤ (4*(r*n+1))^60 := by
  have pos : 1 < 2*n*r := by
    have h := Nat.mul_le_mul_right (2*n) hr
    rw [one_mul,Nat.mul_comm r (2*n)] at h; omega
  have before := Nat.pow_pred_clog_lt_self (b:=2) (by decide) pos
  have power : 2^Nat.clog 2 (2*n*r) ≤ 4*(r*n+1) := by
    have step : Nat.clog 2 (2*n*r) = Nat.clog 2 (2*n*r)-1+1 := by
      have := Nat.clog_pos (by decide : 1<2) pos; omega
    conv_lhs => rw [step,pow_succ]
    have adjusted : (2:ℕ)^(Nat.clog 2 (2*n*r)-1)<2*n*r := before
    have right : 2*n*r = 2*(r*n) := by ring
    have raw := Nat.mul_le_mul_right 2 adjusted.le
    omega
  rw [log_width,Nat.mul_comm 60,pow_mul]
  exact Nat.pow_le_pow_left power _

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E dlog Q A B j : ℕ}

/-- The public seed's actually installed channel width has a polynomial
ceiling before any private routing choices are made. -/
theorem channel_room_of_seed {a : ℕ} (scales : EpochScales S a extra) {n r header : ℕ}
    (hn : 1≤n) (hr : 1≤r) (seed : Nonempty (SeedPlan S n r (CoverScale.initialDepth (Epoch.Cube D) r n-1)
      (epochs scales.τ n) (TeamScales.width n scales.α) header Q)) :
    DeckGrid.seedChannelWidth n r (Fintype.card (Epoch.Cube D))
        (CoverScale.initialDepth (Epoch.Cube D) r n-1) ≤ (4*(r*n+1))^60 := by
  obtain ⟨plan⟩ := seed
  have copies : 1≤width n scales.α := by
    have real : 1≤(n:ℝ) := by exact_mod_cast hn
    exact Nat.le_floor (by simpa using Real.one_le_rpow real (by exact_mod_cast scales.alpha_pos.le))
  have size := plan.small
  have channel := (Nat.le_mul_of_pos_left _ copies).trans size.le
  exact channel.trans (header_word_polynomial hn hr)

/-- The actual nonempty seed plan supplies the one-copy mark ceiling. This
polynomial estimate uses only its already fitted physical channel and holds
for every original-tile placement and every accepted history. -/
theorem mark_room_of_seed {a : ℕ} (scales : EpochScales S a extra) {n r header : ℕ}
    (hn : 1≤n) (hr : 1≤r) (seed : Nonempty (SeedPlan S n r (CoverScale.initialDepth (Epoch.Cube D) r n-1)
      (epochs scales.τ n) (TeamScales.width n scales.α) header Q)) :
    DeckGrid.seedSiteCapacity n r (Fintype.card (Epoch.Cube D))
        (CoverScale.initialDepth (Epoch.Cube D) r n-1) ≤ 2*(4*(r*n+1))^60 :=
  (DeckGrid.seed_capacity_le n r _ _).2.trans (Nat.mul_le_mul_left 2 (channel_room_of_seed scales hn hr seed))

/-- Primitive bounds for the exact selected cube and the global number of
retained original bundle rows. The geometry end is the real allocated end of
the decoder preceding the cube. -/
theorem JointSchedule.eventually_signed_source_sizes {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let W := b.physical.word n
      let X := R*exterior ((s.τ:ℝ)/5) r n
      let symbols := Cube.alphabet s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      ∀ (dir : Directory.Layout) (next profile gates outputs width : ℕ),
        let base := GeometryAdvice.Allocation.stop (next+7*dir.candidates) profile gates outputs width W
        base ≤ 2*r*n →
        (selectedSizes base symbols X cells cables dir.candidates R r n profile).Le (4*(r*n+1)^2) ∧
          (epochCopies S)^T*V ≤ r*n+1 := by
  filter_upwards [b.eventually_cube_primitives cube,eventually_compiled_dimensions S s,eventually_ge_atTop 1]
    with n primitive geometry hn
  intro r R W X symbols start V T cells cables dir next profile gates outputs width base baseFit
  have hr := stretch_one b.ρ n
  have bounds := (geometry r hr).2.2.1
  have teams := (b.sizes hn).1
  change R=TeamScales.teams s.α s.τ (S.fanIn^S.rounds) n at teams
  rw [←teams] at bounds
  change routingRows (boundary S start T) cells ((epochCopies S)^T*V) (R*V)≤r*n at bounds
  unfold routingRows CellAddressCircuit.count at bounds
  refine ⟨selectedSizes_bound hr baseFit primitive.2.1 primitive.2.2.2.2.1 (by omega)
    (by dsimp only [cables]; omega) (candidates_le_geometry_stop dir next profile gates outputs width W) primitive.2.2.1,by omega⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end
