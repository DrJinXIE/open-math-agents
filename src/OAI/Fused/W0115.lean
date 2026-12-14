-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0093
import OAI.Fused.W0018a
import OAI.Fused.W0082
import OAI.Fused.W0101
import OAI.Fused.W0046
import OAI.Fused.W0107
import OAI.Fused.W0015
import OAI.Fused.W0097
import OAI.Fused.W0080
import OAI.Fused.W0067a
import OAI.Fused.W0087
import OAI.Fused.W0068

-- SOURCE OAI.Computability.BorderVNP.DiagonalPublishedControlReadback
section
/-! # Reading the actual independently selected epoch and public writer memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank LocalRow BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

open CellMacro.Generator RoutingISA.CompactMachine PackedHistoryCircuit

variable {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits)
    (cell : N.Site → Fin task.cube.cells) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (origin gap : ℕ)
    (f : BroadcastFrame) (hdr : List Bool) (fields : Pins.ProcessorFields (a.operands u slot packet).layout)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (v : Fin g → Bool)
    (postPin : Bank w) (pinMem : Memory w) (preRegs : Bank w) (prePlace : Memory w) (usedPin profCost : ℕ)

local notation "loc" => privateLayout a.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
local notation "tabs" => bases origin task.cube.cables task.cube.cells dir.entries
set_option maxHeartbeats 1450000

/-- An original preparation may enumerate its epoch and directory independently
from the physical publication certificate. Their actual memories still carry
the same private placement, complete run's pin inputs and 81 signed fields. -/
theorem PublishedPin.actual_readback
    (sources : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields
      pub mac v postPin pinMem preRegs prePlace usedPin profCost)
    (epoch : Returns epochPlacement pub mac postPin pinMem)
    (published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2) :
    let mid := epoch.val.2.2
    let lastMem := published.val.2.2
    let pp := Directory.ISA.placement (readings mid) (loc).raw
    let lp := Directory.ISA.placement (readings mid) (tabs).livePairs
    lastMem=Directory.ISA.publish mid a.frame a.next (dir.directory pp lp) ∧
      (loc).Image (readings prePlace) dir.entries (readings mid) ∧
      ProfileRouteInputs fields f pub (Pins.extendGuess v) lastMem ∧ BootPins pub f packet.extension hdr lastMem := by
  obtain ⟨e,p,mid,lastMem,placed,atPub,firstEmpty,secondEmpty,_,written,_,image,routed,booted,_⟩ := sources
  have first := SignedPrep.return_eq_of_empty pub mac (show epochPlacement.nativeOnly=true by decide) e epoch firstEmpty
  subst epoch
  have second := SignedPrep.return_eq_of_empty pub mac (show Directory.ISA.program.nativeOnly=true by decide) p published secondEmpty
  subst published
  subst mid
  subst lastMem
  exact ⟨written,image,routed,booted⟩

/-- The separately selected site's real middle RAM carries the frozen private
placement, and its actual pre-placement geometry fits the word. -/
theorem PublishedPin.private_geometry
    (sources : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields
      pub mac v postPin pinMem preRegs prePlace usedPin profCost)
    (epoch : Returns epochPlacement pub mac postPin pinMem)
    (published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2)
    (mid : Memory w) (actual : epoch.val.2.2=mid) :
    (loc).Fits w (readings prePlace) ∧ (loc).Image (readings prePlace) dir.entries (readings mid) := by
  have readback := PublishedPin.actual_readback task dir N cell edgeID portID original live a u slot packet origin
    gap f hdr fields pub mac v postPin pinMem preRegs prePlace usedPin profCost sources epoch published
  obtain ⟨_,_,_,_,_,_,_,_,_,_,fitted,_⟩ := sources
  exact ⟨fitted,actual ▸ readback.2.1⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPublishedSlottedReadback
section
/-! # Recovering the native slotted writer on the returned directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank LocalRow BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

open CellMacro.Generator RoutingISA.CompactMachine PackedHistoryCircuit

variable {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits)
    (cell : N.Site → Fin task.cube.cells) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (origin gap : ℕ)
    (f : BroadcastFrame) (hdr : List Bool) (fields : Pins.ProcessorFields (a.operands u slot packet).layout)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (v : Fin g → Bool)
    (postPin : Bank w) (pinMem : Memory w) (preRegs : Bank w) (prePlace : Memory w) (usedPin profCost : ℕ)

local notation "loc" => privateLayout a.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
local notation "tabs" => bases origin task.cube.cables task.cube.cells dir.entries
set_option maxHeartbeats 1450000

/-- Recover the actual placement, room, and native slotted writer from a
profile's physical publication, even when the candidate stores the common
mathematical placement for its later scheduler. -/
theorem PublishedPin.actual_slotted
    (sources : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields
      pub mac v postPin pinMem preRegs prePlace usedPin profCost)
    (epoch : Returns epochPlacement pub mac postPin pinMem)
    (published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2) :
    let mid := epoch.val.2.2
    let pp := Directory.ISA.placement (readings mid) (loc).raw
    let lp := Directory.ISA.placement (readings mid) (tabs).livePairs
    published.val.2.2=Directory.ISA.publish mid a.frame a.next (dir.directory pp lp) ∧
    (loc).Fits w (readings prePlace) ∧ (loc).Image (readings prePlace) dir.entries (readings mid) ∧
    Nonempty (SlottedWriter task.cube dir pp lp (a.operands u slot packet).layout pub mid a.next
      (Sum.elim (Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells))
        (cell ∘ original))
      (numbered (reserveID (C:=task.cube.cells) (suppliedID N cell edgeID portID)))
      (Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)) (fun _ => dir.description))) := by
  obtain ⟨e,p,mid,last,placed,atPub,empty,empty₂,_,written,fit,image,_,_,_,_,⟨writer,_⟩,_⟩ := sources
  have first := SignedPrep.return_eq_of_empty pub mac (show epochPlacement.nativeOnly=true by decide) e epoch empty
  subst epoch
  have second := SignedPrep.return_eq_of_empty pub mac (show Directory.ISA.program.nativeOnly=true by decide) p published empty₂
  subst published
  subst mid
  subst last
  exact ⟨written,fit,image,⟨writer⟩⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPublishedHostCoordinates
section
/-! # Identifying the registered pin state across equal native layouts -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Packing PackedHistoryCircuit TeamContraction JointHeader ProcessorSlots
open VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator TeamSite
open CellMacro.Generator

/-- Transfer the original geometry header to the same physical memory in an equal layout. -/
theorem headerAtRegisteredMemory {w frame origin entries : ℕ} {ar br : SignedTaskArena.Layout}
    {mem seen : Memory w}
    (header : RoutingOutputs.Header frame origin ar.cube.cables ar.cube.cells entries (readings mem))
    (same : ar=br) (memory : seen=mem) :
    RoutingOutputs.Header frame origin br.cube.cables br.cube.cells entries (readings seen) := by
  cases same
  exact memory ▸ header

/-- The pin publication belongs to the same returned registers, memory and charged profile. -/
theorem pinAtRegisteredState {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {task : SignedTaskArena.Layout} {dir : Directory.Layout} {N : Network D P bits}
    {cell : N.Site → Fin task.cube.cells} {edge : N.Edge ↪ Fin task.cube.cables} {port : P ↪ Fin p}
    {original : Fin dir.entries → N.Site} {live : (Fin dir.teams × Fin dir.sites) ↪ P}
    {a : StartupArena} {u : Fin a.teams} {slot : ℕ} {packet : ReferencePacket w d} {origin gap : ℕ}
    {f : BroadcastFrame} {hdr : List Bool} {fields : Pins.ProcessorFields (a.operands u slot packet).layout}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {v : Fin g → Bool}
    {postPin regs rr : Bank w} {pinMem mem seen : Memory w} {used cost consumed charged : ℕ} {br : SignedTaskArena.Layout}
    (pin : PublishedPin task dir N cell edge port original live a u slot packet origin gap f hdr fields pub mac v
      postPin pinMem regs mem used cost)
    (same : task=br) (hr : rr=regs) (hm : seen=mem) (hp : consumed=used) (hc : charged=cost) :
    PublishedPin br dir N
      (cast (congrArg (fun ar : CubeArena.Layout => N.Site → Fin ar.cells) (congrArg SignedTaskArena.Layout.cube same)) cell)
      (cast (congrArg (fun ar : CubeArena.Layout => N.Edge ↪ Fin ar.cables) (congrArg SignedTaskArena.Layout.cube same)) edge)
      port original live a u slot packet origin gap f hdr fields pub mac v postPin pinMem rr seen consumed charged := by
  cases same
  exact hr ▸ hm ▸ hp ▸ hc ▸ pin

open Packing.RoutingOutputs RoutingISA.SignedTaskArena GeometryFrameEncoding
open VPVNP.VerifierNetwork

/-- The original placement passes certify both capacity and the actual memory at its return. -/
theorem publishedHostPlacement {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {task : SignedTaskArena.Layout} {dir : Directory.Layout} {N : Network D P bits}
    {cell : N.Site → Fin task.cube.cells} {edge : N.Edge ↪ Fin task.cube.cables} {port : P ↪ Fin p}
    {original : Fin dir.entries → N.Site} {live : (Fin dir.teams × Fin dir.sites) ↪ P}
    {a : StartupArena} {u : Fin a.teams} {slot : ℕ} {packet : ReferencePacket w d} {origin gap : ℕ}
    {f : BroadcastFrame} {hdr : List Bool} {fields : Pins.ProcessorFields (a.operands u slot packet).layout}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {v : Fin g → Bool}
    {postPin regs : Bank w} {pinMem mem seen middle : Memory w} {used cost : ℕ} {br : SignedTaskArena.Layout}
    (pin : PublishedPin task dir N cell edge port original live a u slot packet origin gap f hdr fields pub mac v
      postPin pinMem regs mem used cost)
    (layout : task=br) (epoch : Returns epochPlacement pub mac postPin pinMem)
    (publication : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2)
    (geometry : seen=mem) (middleEq : epoch.val.2.2=middle) :
    (privateLayout a.frame origin br.cube.cables br.cube.cells dir.entries dir.description gap).Fits w (readings seen) ∧
    (privateLayout a.frame origin br.cube.cables br.cube.cells dir.entries dir.description gap).Image
      (readings seen) dir.entries (readings middle) := by
  cases layout
  rw [geometry,←middleEq]
  have run := PublishedPin.actual_slotted task dir N cell edge port original live a u slot packet origin gap f hdr
    fields pub mac v postPin pinMem regs mem used cost pin epoch publication
  exact ⟨run.2.1,run.2.2.1⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPublishedCanonicalHost
section
/-! # The occupied placement keys and canonical writer on a returned calendar pin -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank LocalRow BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open Packing.RoutingOutputs.NativeDemands
open scoped Classical

open CellMacro.Generator RoutingISA.CompactMachine PackedHistoryCircuit

variable {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits)
    (cell : N.Site → Fin task.cube.cells) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (origin gap : ℕ)
    (f : BroadcastFrame) (hdr : List Bool) (fields : Pins.ProcessorFields (a.operands u slot packet).layout)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (v : Fin g → Bool)
    (postPin : Bank w) (pinMem : Memory w) (preRegs : Bank w) (prePlace : Memory w) (usedPin profCost : ℕ)

local notation "loc" => privateLayout a.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
local notation "tabs" => bases origin task.cube.cables task.cube.cells dir.entries
set_option maxHeartbeats 1450000

local notation3 (prettyPrint := false) "canonP" => NativeDemands.privatePair N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "canonL" => NativeDemands.livePair N cell edgeID portID dir original live gap

/-- The actual pin geometry and the chosen epoch/directory returns give the
semantic placement keys, the native writer using those keys, and the precise
published memory. Only occupied keys are compared. -/
theorem PublishedPin.canonicalSlottedReturn
    (pin : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields pub mac
      v postPin pinMem preRegs prePlace usedPin profCost)
    (epoch : Returns epochPlacement pub mac postPin pinMem)
    (published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2)
    {ns cb lb wb : ℕ} {σ : Type} [Fintype σ] (aux : N.Site → ℕ) (ids : N.Site ↪ Fin ns)
    (geom : Fields ns task.cube.cables p task.cube.cells cb lb wb σ) (x : σ → Bool)
    (rep : Packing.CellAddressPhysical.Represents N cell aux ids edgeID portID geom x) (cells : ∀ c,(geom.cells c).val=c.val)
    (width : ∀ j,bits (live j)=dir.block)
    (small : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^wb)
    (image : Image geom (ids ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings prePlace))
    (bounds : dir.DestinationBounds) :
    let mid := epoch.val.2.2
    let old := Directory.ISA.placement (readings mid) (loc).raw
    let resident := Directory.ISA.placement (readings mid) (tabs).livePairs
    (∀ j,dir.keyPlacement old resident j=dir.keyPlacement canonP canonL j) ∧
      published.val.2.2=Directory.ISA.publish mid a.frame a.next (dir.directory canonP canonL) ∧
      Nonempty (SlottedWriter task.cube dir canonP canonL (a.operands u slot packet).layout pub mid a.next
        (Sum.elim (Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells))
          (cell ∘ original))
        (numbered (reserveID (C:=task.cube.cells) (suppliedID N cell edgeID portID)))
        (Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)) (fun _ => dir.description))) := by
  intro mid old resident
  obtain ⟨actual,fit,placed,⟨writer⟩⟩ := PublishedPin.actual_slotted task dir N cell edgeID portID original live a u slot
    packet origin gap f hdr fields pub mac v postPin pinMem preRegs prePlace usedPin profCost pin epoch published
  have keys := NativeDemands.returned_key_placements N cell edgeID portID dir original live gap width aux ids geom x
    rep cells small a.frame origin (readings prePlace) (readings mid) image placed fit
  have same (j : dir.DestinationKey) : dir.keyPlacement old resident j=dir.keyPlacement canonP canonL j := (keys j).symm
  exact ⟨same,actual.trans (congrArg (Directory.ISA.publish mid a.frame a.next)
    (dir.directory_congr_keys old resident canonP canonL bounds same)),⟨writer.withKeyPlacements same⟩⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEnrichedHistoryTags
section
/-! # All original work predicates and birth observations on the terminal history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open Diagonal.ExternalSew Diagonal.CellEntries Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.Inherited Site.Programs PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
open private move from OAI.Computability.BorderVNP.DiagonalFactoryReplay
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

universe u

variable {D m start T exp : ℕ} [NeZero D] {K E P Team Param Gadget Hidden : Type} [Field K] [Field E] [Fintype P]
    [Fintype Team] [Fintype Param] {bits : P → ℕ} {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {good : ∀ t, State S start P bits shape W t → Prop} {deep : S.floor+1+S.drop*T ≤ start}
    {V : ℕ → ℕ → Type} [∀ j i, Fintype (V j i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ t ht, (M t ht).F.SiteRows) {cap : ℕ → ℕ}
    (ports : ∀ t, Port (fan S) P t ↪ Fin (cap t))
    (layout : ∀ t ht, (M t ht).FieldRows (rows t ht) (ports t) (ports (t+1)))
    (y : e.Entry → E) (hy : ∀ p : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry p = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y p = 0)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)


include layout in
/-- One actual machine step transports its private programs, specialized tags
and retained host map together along the very same dependent profile choice. -/
theorem stepPrivatePrograms_tagModels {n : ℕ} (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (old : ∀ j, Site.Programs (c j).val.pack.layout)
    (tags : ∀ j, @Tracked _ _ _ (Port (fan S) Team n) Param Gadget (Replay.batchFinite (fan S) Team n) inferInstance exp ((c j).val.pack.layout))
    (pred : ∀ j, (c j).val.pack.layout.Site → (ℕ → Bool) → Prop)
    (prior : ∀ j, TagModels (c j).val.pack.layout (c j).val.rows.edge (ports n) (old j) (@Tracked.tags _ _ _ (Port (fan S) Team n) Param Gadget (Replay.batchFinite (fan S) Team n) inferInstance exp _ (tags j)) num (pred j))
    (q : (M.epoch n c).Index) :
    TagModels ((M.epoch n c).term q).val.pack.layout ((M.epoch n c).term q).val.rows.edge (ports (n+1))
      (M.stepPrivatePrograms rows (num ∘ pos) hn c old q) (@Tracked.tags _ _ _ (Port (fan S) Team (n+1)) Param Gadget (Replay.batchFinite (fan S) Team (n+1)) inferInstance exp _ (EnrichedOuterReplay.advance M y hy pos n c tags q)) num
      (carryPred (enrichedStepHosts M hn c q).site (fun v => pred v.1 v.2)) := by
  let family (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) → Site.Programs (z.term j).val.pack.layout
  let hosts (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) →
    Retains (parallelPacks fun i => (c i).val.pack).layout (z.term j).val.pack.layout
  let tracks := fun z : Admissible good (n+1) => @Tracked _ _ _ (Port (fan S) Team (n+1)) Param Gadget (Replay.batchFinite (fan S) Team (n+1)) inferInstance exp (z.val.pack.layout)
  let models (z : ProfileSum (Admissible good (n+1))) (p : family z) (h : hosts z) (a : ∀ j, tracks (z.term j)) :=
    ∀ j, TagModels (z.term j).val.pack.layout (z.term j).val.rows.edge (ports (n+1)) (p j) (@Tracked.tags _ _ _ (Port (fan S) Team (n+1)) Param Gadget (Replay.batchFinite (fan S) Team (n+1)) inferInstance exp _ (a j)) num
      (carryPred (h j).site (fun v => pred v.1 v.2))
  have carry {z t : ProfileSum (Admissible good (n+1))} (e : z=t) (p : family t) (h : hosts t)
      (a : ∀ j, tracks (t.term j)) (ok : models t p h a) :
      models z ((congrArg family e).mpr p) ((congrArg hosts e).mpr h) (move (V:=tracks) e.symm a) := by
    subst t
    exact ok
  have eqn : M.epoch n c = (M n hn).choice c := dite_eq_left hn
  unfold EnrichedOuterReplay.advance
  rw [dite_eq_left hn]
  exact carry eqn ((M n hn).privatePrograms (rows n hn) c old (num ∘ pos))
    (enrichedEpochHosts ((M n hn).run c) (M n hn).saveNames) (EnrichedOuterReplay.emit (M n hn) y hy pos c tags)
    ((M n hn).privatePrograms_tagModels (rows n hn) (ports n) (ports (n+1)) (layout n hn) y hy pos num c old tags pred prior) q

variable (bottom : Admissible good 0) (progs : Site.Programs bottom.val.pack.layout)
    (base : Hidden → Tracked Team Param Gadget exp bottom.val.pack.layout)
    (condition : Hidden → bottom.val.pack.layout.Site → (ℕ → Bool) → Prop)
    (seed : ∀ h, TagModels bottom.val.pack.layout bottom.val.rows.edge (ports 0) progs (base h).tags num (condition h))

include layout seed in
/-- Every original private birth obeys exactly its own copy's predicate throughout
the complete attained public history, on the physical sparse edge and port names. -/
theorem historyPrivatePrograms_tagModels (n : ℕ) (hn : n≤T) (q : (packHistory bottom M.epoch n).Index)
    (z : Fin ((fan S)^n) → Hidden) :
    let state := ((packHistory bottom M.epoch n).term q).val
    let tag := Outer.term (fun _ (s : Admissible good _) => s.val.pack.layout) bottom M.epoch base
      (EnrichedOuterReplay.advance M y hy pos) n z q
    let names := originalNames (k:=fan S) (fun _ : Unit => bottom.val.pack) n (fun _ => ())
    let pred := fun v => condition (z (names v).1) (names v).2
    TagModels state.pack.layout state.rows.edge (ports n) (M.historyPrivatePrograms rows (num ∘ pos) bottom progs n hn q)
      (@Tracked.tags _ _ _ (Port (fan S) Team n) Param Gadget (Replay.batchFinite (fan S) Team n) inferInstance exp _ tag) num (carryPred (enrichedNestedHosts M bottom n hn q).site pred) := by
  induction n with
  | zero =>
    intro state tag names pred v
    exact (seed (z 0) v).congrPred fun g => (carryPred_old (Retains.id bottom.val.pack.layout).site pred v (extendWork g)).symm
  | succ n ih =>
    intro state tag names pred
    let h := Nat.lt_of_succ_le hn
    let H := packHistory bottom M.epoch n
    let c i := H.term (q.1 i)
    let old i := M.historyPrivatePrograms rows (num ∘ pos) bottom progs n h.le (q.1 i)
    let block (i : Fin (fan S)) (j : Fin ((fan S)^n)) := z (copyIndex (fan S) n (i,j))
    let child i := Outer.term (fun _ (s : Admissible good _) => s.val.pack.layout) bottom M.epoch base
      (EnrichedOuterReplay.advance M y hy pos) n (block i) (q.1 i)
    let orig := originalNames (k:=fan S) (fun _ : Unit => bottom.val.pack) n (fun _ => ())
    let keep i := enrichedNestedHosts M bottom n h.le (q.1 i)
    let childPred i := carryPred (keep i).site (fun v => condition (block i (orig v).1) (orig v).2)
    have next := M.stepPrivatePrograms_tagModels rows ports layout y hy pos num h c old child childPred
      (fun i => ih h.le (q.1 i) (block i)) q.2
    have lifts : carryPred (Retains.parallel keep).site pred = (fun v => childPred v.1 v.2) :=
      carryPred_parallel keep pred
    have join := (congrArg (carryPred (enrichedStepHosts M h c q.2).site) lifts.symm).trans
      (carryPred_trans (Retains.parallel keep).site (enrichedStepHosts M h c q.2).site pred)
    intro v
    exact (next v).congrPred fun g => Iff.of_eq (congrFun (congrFun join v) (extendWork g))

include layout seed in
/-- The row-major flattened terminal presents every original independent work
predicate on its actual retained physical host, and every scalar read belongs
to the specialized tag at that site's exact incidence input. -/
theorem terminalPrivatePrograms_tagModels (q : (packHistory bottom M.epoch T).Index)
    (z : Fin ((fan S)^T) → Hidden) :
    let state := ((packHistory bottom M.epoch T).term q).val
    TagModels (flattenPack T state.pack).layout state.rows.edge (Flat.portRows T (ports T))
      (M.terminalPrivatePrograms rows (num ∘ pos) bottom progs q)
      (@Tracked.tags _ _ _ (Port (fan S) Team T) Param Gadget (Replay.batchFinite (fan S) Team T) inferInstance exp _ (@Tracked.flat _ _ _ _ _ _ _ (Replay.batchFinite (fan S) Team T) inferInstance _ _ _ (EnrichedOuterReplay.terminal M y hy pos bottom base q z))) num
      (carryPred (enrichedOuterHosts M bottom q).site (fun v => condition (z v.1) v.2)) := by
  intro state
  let orig := originalNames (k:=fan S) (fun _ : Unit => bottom.val.pack) T (fun _ => ())
  let nested := enrichedNestedHosts M bottom T le_rfl q
  let pred := fun v : (parallelPacks fun _ : Fin ((fan S)^T) => bottom.val.pack).layout.Site =>
    condition (z v.1) v.2
  let tag := EnrichedOuterReplay.terminal M y hy pos bottom base q z
  let p : Pack D _ _ (Entry Param Gadget) := ⟨state.pack.layout,@Tracked.tags _ _ _ (Port (fan S) Team T) Param Gadget (Replay.batchFinite (fan S) Team T) inferInstance exp _ tag⟩
  have old := M.historyPrivatePrograms_tagModels rows ports layout y hy pos num bottom progs base condition seed T le_rfl q z
  have flat := TagModels.flatten T p state.rows.edge (ports T)
    (M.historyPrivatePrograms rows (num ∘ pos) bottom progs T le_rfl q) num (carryPred nested.site (pred ∘ orig)) old
  have same : carryPred nested.site (pred ∘ orig) = carryPred (enrichedOuterHosts M bottom q).site pred := by
    rw [←carryPred_equiv orig pred]
    exact carryPred_trans orig.symm.toEmbedding nested.site pred
  intro v
  exact (flat v).congrPred fun g => Iff.of_eq (congrFun (congrFun same v) (extendWork g))

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedPointerReportRead
section
/-! # The signed source operand after a real native report on the selected packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.SignedFields

open Crossing Packing Packing.Inherited CellSparse Packet CellAddresses CellAddressPhysical
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork RoutingISA

variable {σ Orig Port : Type} [Fintype σ] [Fintype Port]
    {s m n d k w entries D : ℕ} {bits : Port → ℕ} (a : SignedTaskArena.Layout)
    (F : Fields s m n a.cube.cells d k w σ) (boxes : Fin s → List (Source.Box Orig)) (entry : Fin entries → Fin s)
    (N : Network D Port bits) (cell : N.Site → Fin a.cube.cells) (state : N.Site → Site)
    (sites : N.Site ↪ Fin s) (edge : N.Edge ↪ Fin m) (port : Port ↪ Fin n)
    (x : σ → Bool) (physical : Represents N cell (fun v => (state v).size) sites edge port F x)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c<2^w)
    (host : Fin entries → N.Site) (hosts : ∀ i, entry i=sites (host i))
    (old : ℕ → ℕ) (owners : ∀ i, old i.val=(cell (host i)).val)

open VPVNP.BurstRAM RoutingISA.Evaluator DiagonalTallyCellReports CellSparse.Packet.Source

include physical sizeFit hosts owners in
/-- The emitted original-site operand still points to the verifier body after
a complete native signed report. The selected quadratic gap absorbs every
charged report in this cell and every other cell uses its own stride. -/
theorem returned_pointer_body {order desc gadgets digits : ℕ} (hn : 1≤order)
    (wordFit : a.cube.stop < 2^w)
    (capacity : ∀ c, suppliedSize N cell c+order^2+
      (∑ j : Fin entries, if cell (host j)=c then desc else 0) ≤ a.cube.cellStride)
    (i : Fin entries) {frameBase ctl : ℕ} {axis : Fin (a.cube.n+1)}
    {l : ReportLayout} {reports : List (ReportCell l)} {q : ReportCursor} {mount : ℕ}
    {mem : Memory w} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : RoutingISA.Bank w}
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter frameBase ctl axis) l reports q)
    (seed : PreparedReportInput pub mem reports q mount) (r : Returns prepareCellReports pub mac reg mem)
    (tails : ∀ row∈reports, row.number=(cell (host i)).val → row.supplied=suppliedSize N cell (cell (host i)) ∧
      row.supplied+row.tailWidth≤TeamScales.width order (1/4))
    (hdr : ℕ) (fs : List Factor) :
    let slot := value (fun j => (frame F boxes entry a.cube.cellBank a.cube.cellStride (order^2) desc gadgets digits).eval x (.inr i,j))
    Delivered (description:=desc) (readings mem) slot hdr fs →
      Delivered (description:=desc) (readings r.val.2.2) slot hdr fs := by
  intro slot arrived
  let c := cell (host i)
  let bank := (a.cube.cellWriter frameBase ctl axis).bank c.val
  let start := slot-bank
  have limits := pointer_report_gap a F boxes entry N cell state sites edge port x physical sizeFit host hosts old owners
    (order^2) desc gadgets digits wordFit capacity i
  have low (t : ℕ) (ht : t≤order^2) : bank+suppliedSize N cell c+t ≤ slot := by
    simpa only [bank,CellBanks.Layout.bank,CubeArena.Layout.cellWriter,Nat.mul_comm c.val a.cube.cellStride] using limits.1 t ht
  have top : slot+desc≤bank+a.cube.cellStride := by
    simpa only [bank,CellBanks.Layout.bank,CubeArena.Layout.cellWriter,Nat.mul_comm c.val a.cube.cellStride] using limits.2.1
  have baseWord := low 0 (Nat.zero_le _)
  have address : bank+start=slot := by dsimp only [start]; omega
  have quart : TeamScales.width order (1/4) ≤ order := Nat.floor_le_of_le (by
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ (order:ℝ)) (by norm_num : (1/4:ℝ)≤1))
  have budget : order≤order^2 := by nlinarith
  have reserved (row : ReportCell l) (member : row∈reports) (same : row.number=c.val) :
      row.supplied+row.tailWidth ≤ start := by
    obtain ⟨width,charge⟩ := tails row member same
    change row.supplied=suppliedSize N cell c at width
    have enough := low row.tailWidth (by omega)
    omega
  have read : Delivered (description:=desc) (readings mem) (bank+start) hdr fs := address ▸ arrived
  have save := returned_opaque alloc seed r c start hdr fs (by change start+desc≤a.cube.cellStride; omega) reserved read
  change Delivered (description:=desc) (readings r.val.2.2) (bank+start) hdr fs at save
  rwa [address] at save

end CellPacketGeometry.History.Native.SignedFields

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedOwnedAddress
section
/-! # The original signed descriptor on the actual owned and report returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator
open private detOfUnsigned from OAI.Fused.B0323x1

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

open CellSparse.Packet.Source
open private host_order from OAI.Fused.W0047

/-- Transfer a complete original verifier body from the actual routed
receiver to the returned team's owned-group memory at the emitted address. -/
theorem SharedWriters.owned_body_at (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q)
    (u : Fin (R+1)) (addr head description : ℕ) (fs : List CellSparse.Factor)
    (begins : ar.cellBank≤addr) (ends : addr+description≤ar.stop)
    (arrived : Delivered (description:=description) (readings (H u).history.val.2.2) addr head fs) :
    Delivered (description:=description) (readings (F.output u)) addr head fs := by
  intro b used
  have above : ar.publicBase≤ar.cellBank := (Nat.le_add_right ..).trans (host_order ar).2.1
  have byte := b.isLt
  have kept := writer.owned_delivery_word symbols handoff receipt u (addr+b.val) (by omega) (Or.inl (by omega))
  exact (congrArg Fin.val kept).trans (arrived b used)

end TeamContraction

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM RoutingISA.Evaluator FiniteEvaluator Packing Crossing
open CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs BorderVNP.Cube
open CellSparse.Packet.Source (Delivered)
open private host_order from OAI.Fused.W0047

variable (a : Layout) {team frame offsets control live portCount bundles b bits : ℕ}
    (owner : Fin bundles → Fin a.cube.cells) (header : Fin bundles → BottomReports.BundleHeader)
    {D s m n d k J A origin : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {width : P → ℕ}
    (N : Network D P width) (cell : N.Site → Fin a.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : Fields s m n a.cube.cells d k bits σ) {x : σ → Bool} {original : Fin J → Fin s} {ports : Fin A → Fin n}
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^bits)
    (space : ∀ c, suppliedSize N cell c ≤ a.cube.cellStride)
local notation "H" => a.openInputs team frame offsets control live portCount bundles b owner header

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {entry : Memory w}
    {geo : ℕ → ℕ} (atFrame : (pub 0).val=frame)
    (oldFrame : Header frame origin m a.cube.cells J (readings entry)) (image : Image F original ports x origin geo)
    (retained : ∀ z, origin ≤ z → z<origin+5*m → readings entry z=geo z)
    (first : frame+112 ≤ a.cube.header.header)
    (ready : OpenSuffix.Ready (a.openInputs team frame offsets control live portCount bundles b owner header)
      frame (readings entry) w)
    (placed : OpenSuffix.Placement (a.openInputs team frame offsets control live portCount bundles b owner header)
      a.cube a.before frame (readings entry))
    (opened : Returns OpenSuffix.code pub mac reg entry)

open DiagonalTallyCellReports

include rep codes fit space oldFrame image retained atFrame first ready placed in
/-- A true receiving address above this cell's supplied prefix and every
emitted report choice survives the opened host controls and signed report.
Both endpoints are actual native returns, with the same original ordinal. -/
theorem Layout.reported_body_at {axis : Fin (a.cube.n+1)} {reportDescription packet : ℕ}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    (allocation : ReportAllocation a.before a.after (a.cube.cellWriter frame control axis) l cs q)
    (seed : PreparedReportInput pub opened.val.2.2 cs q reportDescription)
    (report : Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    (c : Fin a.cube.cells) (slot head : ℕ) (fs : List CellSparse.Factor)
    (low : a.cube.cellBank+c.val*a.cube.cellStride+suppliedSize N cell c≤ slot)
    (high : slot+packet≤a.cube.cellBank+c.val*a.cube.cellStride+a.cube.cellStride)
    (tails : ∀ row∈cs, row.number=c.val → a.cube.cellBank+c.val*a.cube.cellStride+row.supplied+row.tailWidth≤ slot)
    (received : Delivered (description:=packet) (readings entry) slot head fs) :
    Delivered (description:=packet) (readings report.val.2.2) slot head fs := by
  let bank := a.cube.cellBank+c.val*a.cube.cellStride
  let start := slot-bank
  have addr : bank+start=slot := by dsimp only [bank,start]; omega
  have old : Delivered (description:=packet) (readings entry) (bank+start) head fs := addr ▸ received
  have rowBound (row : ReportCell l) (member : row∈cs) (same : row.number=c.val) : row.supplied+row.tailWidth≤ start := by
    have enough := tails row member same
    dsimp only [start,bank]
    omega
  have save := a.reported_delivered owner header N cell aux siteID edgeID portID F rep codes fit space
    atFrame oldFrame image retained first ready placed opened allocation seed report c start head fs
    (by dsimp only [start,bank]; omega) (by dsimp only [start,bank]; omega) rowBound old
  change Delivered (description:=packet) (readings report.val.2.2) (bank+start) head fs at save
  rwa [addr] at save

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedProducedSafety
section
/-! # Disjoint signed task ranges on the native owner scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM Evaluator Evaluator.ScheduleClock CellPacket CellPacket.Supplement CellSparse
open CellSparse.Packet CellSparse.Packet.Source DiagonalTallyAllocation TypedTaskBuilder SparseExterior

variable {Site : Type} {w : ℕ} (a : Layout) (team frame offsets ctl live ports : ℕ)
    (raw : ℕ → ℕ) (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record)
    (m : Memory w) (cells : ℕ → SparseExterior.Owned)

set_option quotPrecheck false
local notation "R" => a.controlRows team frame offsets ctl live ports
local notation "num" => (R).before raw (R).cells
local notation "src" => Batch.produced R raw p geom extra
local notation "sl" => batchLayout a frame ctl num
local notation "cell" => fun i => cells (globalCell (R).toLayout raw i)
local notation "task" => fun i => ((cell) i).typed sl (src i).typed

/-- The true seven-word task row, the occupied source intervals and two real
allocator strides supply all three memory-disjointness premises of the signed
argument serializer. Rows may be empty and the same cell's two private
bursts retain their original source addresses. -/
theorem Layout.produced_sparse_safety (place : a.SparsePlacement frame ctl) (room : (R).toLayout.Room raw w)
    (image : readings m=(R).toLayout.published raw)
    (span : ∀ c < (R).cells, raw ((R).sorted+(R).padded+((R).stops+c))-raw ((R).sorted+(R).padded+c)-1=
      3*((p c).parts.length+3))
    (rank : ∀ c c' : Fin (R).cells, c<c' → raw ((R).sorted+(R).padded+((R).stops+c.val)) <
      raw ((R).sorted+(R).padded+c'.val))
    (sections : MergeSections R p geom extra)
    (rows : ∀ i < num, MergeFields (src i) (R).tasks (R).four i m)
    (bounds : ∀ i < num, a.CellSections (src i))
    (globals : ∀ c < (R).cells, (R).owner raw c=(R).team → (cells c).global=c)
    (bytes : ∀ c < (R).cells, (R).owner raw c=(R).team → (cells c).field.bytes.length ≤ a.fragments.stride)
    (fits : ∀ i < num, ((task) i).cell.payload.length≤a.p.scratchStride ∧ (((task) i).cell.burst w).length≤a.p.burstStride) :
    MergeRanges src num (R).tasks (R).four ∧
    (∀ i < num, ∀ addr, TypedSources (src i).typed addr → inputRegion a num addr) ∧
    (R).toLayout.Arenas raw w task := by
  have arena := MergeArena.of_signed_layout R a team frame offsets ctl rfl place.cells place.sortedBank rfl rfl rfl rfl rfl
  have merge := MergeRanges.of_sections R raw p geom extra arena sections room span rank (fun i hi => (rows i hi).prefixEnd)
  have global (i : ℕ) (hi : i < num) : ((cell) i).global<a.fragments.cells := by
    have hc := (global_spec (R).toLayout raw hi).1
    exact (globals _ hc (global_spec (R).toLayout raw hi).2.1) ▸ hc
  have lengths (i : ℕ) (hi : i < num) := bytes _ (global_spec (R).toLayout raw hi).1 (global_spec (R).toLayout raw hi).2.1
  have rectangles := a.compressed_arenas team frame offsets ctl num w raw cell src m room image rfl
    (fun i hi => (rows i hi).task) global lengths
    (fun i hi => (bounds i hi).ranges.1) (fun i hi => (bounds i hi).ranges.2) fits
  refine ⟨merge,?_,rectangles.1⟩
  intro i hi addr touched
  let b := bounds i hi
  exact supplemental_inputRegion a num (src i) b.prefixEnd b.descriptors b.inputs b.geometry b.merged b.supplement touched

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedLaunchedCells
section
/-! # The signed argument source on the attained sparse emission and task return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

variable {w n : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f orig fit cells) {team frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
    {Site : Type} {pub : Arg → Word w} (mac : TeamOpcode.Macros w 8) (s : Bank w)

set_option quotPrecheck false
local notation "R" => a.controlRows team frame offsets ctl live ports
local notation "raw" => readings e.output
local notation "num" => (R).before raw (R).cells
local notation "idx" => globalCell (R).toLayout raw
variable (patch : SparsePatch (w:=w) Site (a.controlRows team frame offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((a.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
      SparseCell a f orig data i.val)
local notation "src" => Batch.produced R raw patch.placed patch.geometry patch.extra
local notation "field" => SparseEmission.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live)
  (ports:=ports) e row
local notation "os" => fun i => field (idx i)
local notation "sl" => batchLayout a frame ctl num
local notation "task" => fun i => ((os) i).typed sl (src i).typed
local notation "logical" => fun c => SparseExterior.logicalCell (patch.placed c) (patch.extra c) (field c).field

set_option maxHeartbeats 1400000 in
/-- The canonical sparse argument input and its submitted logical cells are
chosen on the actual post-report RAM. Every consumed row is the one assigned
to this team's compact ordinal. The same sampled report bits, immutable
geometry, private clock and physical packed words feed the native evaluator. -/
theorem SparseEmission.signed_call_input {u v k : ℕ}
    (place : a.SparsePlacement frame ctl) (geo : SparseGeometry a f offsets ctl)
    (limit : a.endAddress w u v k<2^w) (fp : (pub 0).val=frame)
    (word : readings orig (frame+30)=w) (controls : ∀ i : Fin 37, readings orig (ctl+i.val)=a.controls i.val)
    (taskFields : (R).toLayout.Fields raw)
    (ownerOrder : ∀ i, (row i).number.val=idx i.val)
    (rank : ∀ c c' : Fin (R).cells, c<c' → raw ((R).sorted+(R).padded+((R).stops+c.val)) <
      raw ((R).sorted+(R).padded+c'.val))
    (publicEnd : ∀ c < (R).cells, (patch.placed c).publicBase+((patch.placed c).parts.flatMap Part.publicBuffer).length ≤ (R).sorted)
    (geometry : ∀ c < (R).cells, patch.geometry c=(patch.placed c).publicBase+
      ((prefixParts (patch.placed c)).flatMap Part.publicBuffer).length)
    (description : ℕ)
    (originals : ∀ c < (R).cells, ∀ j, Sum.inr j ∈ (patch.placed c).boxes →
      (R).sorted+(R).padded≤(patch.placed c).slot j ∧ (patch.placed c).slot j+description≤a.fragments.external ∧
      (patch.placed c).headerWidth+(boxBody ((patch.placed c).factors j)).length≤description)
    (sup : ∀ c < (R).cells, ((patch.extra c).flatMap record).length ≤ (R).stride)
    (stored : ∀ i < num, MergeFields (src i) (R).tasks (R).four i patch.built)
    (sizes : ∀ i < num, ((task) i).cell.payload.length≤a.p.scratchStride ∧ (((task) i).cell.burst w).length≤a.p.burstStride)
    (paid : ∀ c < (R).cells, (R).owner raw c=(R).team →
      (CompactFrame.pack w (Packet.input ((logical) c).directory ((logical) c).privateWires (field c).field.bytes)).length ≤ TeamScales.width n (1/2) ∧
      ((logical) c).directory.ProfileWidths ∧ SparseExterior.clock w ((logical) c).directory ((logical) c).privateWires (field c).field ≤ n^25) :
    ∃ arg : SparseCallInput pub patch.built, ∃ decoded : SparseArgumentCells n arg,
      decoded.rows.cells=logical ∧
      decoded.rows.payload=(fun c => Packet.input ((logical) c).directory ((logical) c).privateWires (field c).field.bytes) ∧
      ProducedRoster a R raw patch.placed patch.geometry patch.extra arg ∧
      arg.count=num ∧ arg.owned=os ∧ arg.tasks=task ∧ (∀ i : Fin num, arg.owned i.val=(row i).owned (fit:=fit) (cells:=cells)) ∧
      ∀ r : Returns (.block [CellPacket.Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]) pub mac s patch.built,
        ∃ result : GeneratedCells SparseExterior.driver n pub r.val.2.2,
          result.cell=logical ∧ result.payload=decoded.rows.payload ∧
          let f := CellDispatch.Frame.ofMemory pub r.val.2.2
          f.base+3*f.count≤2^w := by
  let p := patch.placed
  let gs := patch.geometry
  let extra := patch.extra
  have bounds := e.globalCells_bounds row ownerOrder
  have receipt := e.globalCells_initial row ownerOrder patch place geo limit
  have span := patch.span
  have order := a.sparse_order place.cells
  have part : a.fragments.start ≤ a.fragments.external ∧ a.fragments.external ≤ a.fragments.limit := by
    dsimp only [FragmentArena.Layout.external,FragmentArena.Layout.cursors,FragmentArena.Layout.triples,
      FragmentArena.Layout.pairs,FragmentArena.Layout.quads,FragmentArena.Layout.limit,FragmentArena.Layout.counts]
    omega
  have addresses : (R).sorted+(R).padded ≤ a.before.merged ∧ ctl+37 ≤ a.before.merged ∧
      ctl+37 ≤ a.fragments.start ∧ frame+112 ≤ a.fragments.start := by
    have bankStart := order.1.trans order.2.1
    have bankMerged := bankStart.trans (part.1.trans (part.2.trans order.2.2.1))
    exact ⟨place.sortedBank.trans bankMerged,place.beforeBank.trans bankMerged,
      place.beforeBank.trans bankStart,place.beforeControl.trans ((Nat.le_add_right ..).trans (place.beforeBank.trans bankStart))⟩
  have high₀ : a.before.merged+a.cube.cells ≤ a.before.limit := order.2.2.2.1.trans
    ((Nat.le_add_right ..).trans order.2.2.2.2.1)
  have calls := patch.room.calls
  change a.before.limit+3*a.cube.cells<2^w at calls
  have four : a.before.four+4*a.cube.cells≤a.before.limit := by
    have cap := Nat.mul_le_mul_left 4 place.cells
    change 4*a.cube.cells ≤ 4*a.before.bound.cells at cap
    simp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six]
    omega
  have width : raw (frame+30)=w := by
    rw [e.original _ (by rw [geo.control]; have := place.beforeControl; omega) (.inl (by omega))]
    exact word
  have loaded (j : ℕ) (hj : j ∈ [11,17,31,32,34,35,36]) : raw (ctl+j)=a.controls j := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rw [e.original _ (by rw [geo.control]; omega) (.inl (by omega))]
    exact controls ⟨j,by omega⟩
  have hiSupp : a.fragments.external ≤ (R).supplemental := part.2.trans (Nat.le_add_right ..)
  have sections := MergeSections.of_public_private R p gs extra description publicEnd geometry (fun c hc j hj => by
    obtain ⟨lo,hi,body⟩ := originals c hc j hj
    exact ⟨lo,hi.trans hiSupp,body⟩) sup
  have zones (i : ℕ) (hi : i < num) := a.produced_signed_sections team frame offsets ctl live ports raw p gs extra place patch.room span
    publicEnd geometry (fun c hc j hj => by
      obtain ⟨_,hi,body⟩ := originals c hc j hj
      dsimp only [p]
      omega) sup (fun j hj => (stored j hj).prefixEnd) hi
  obtain ⟨ranges,regions,arenas⟩ := a.produced_sparse_safety team frame offsets ctl live ports raw p gs extra
    patch.built field place patch.room patch.image span rank sections stored zones (fun c hc own => (bounds c hc own).1)
    (fun c hc own => (bounds c hc own).2.1) sizes
  have cap := produced_call_cap (w:=w) (n:=n) a R raw p gs extra field (fun c hc own => (paid c hc own).1)
  have mergedLimit : a.before.merged ≤ a.before.limit := (Nat.le_add_right _ _).trans high₀
  have frameMerged := addresses.2.2.2.trans (part.1.trans (part.2.trans order.2.2.1))
  have controlCalls := addresses.2.1.trans mergedLimit
  have controlTasks : ctl+37 ≤ (R).tasks := controlCalls.trans (Nat.le_add_right ..)
  let input := SparseCallInput.ofOwned (n:=n) pub mac s patch.built a R raw p gs extra field fp taskFields patch.room
    patch.image width (show ctl+36<2^w by omega) (four.trans (by omega)) rfl rfl rfl rfl place.cells loaded span
    ⟨place.primary,frameMerged⟩ ⟨addresses.1.trans mergedLimit,high₀⟩ place.beforeControl ⟨controlCalls,controlTasks⟩ place.controller
    (.inl addresses.2.1) (addresses.2.2.2.trans part.1) stored ranges (fun c hc own => (bounds c hc own).1)
    (fun c hc own => (bounds c hc own).2.1) (fun c hc own => (bounds c hc own).2.2.1)
    (fun c hc own => (bounds c hc own).2.2.2.1) (fun c hc own => (bounds c hc own).2.2.2.2)
    receipt regions arenas cap
  let actual : SparseArgumentCells n input :=
    SparseCallInput.ofOwnedCells pub mac s patch.built a R raw p gs extra field (fun c hc own => (paid c hc own).2)
  have roster : ProducedRoster a R raw p gs extra input := SparseCallInput.ofOwned_roster a R raw p gs extra field
  refine ⟨input,actual,rfl,rfl,roster,rfl,rfl,rfl,fun i => e.globalCells_at row i,?_⟩
  intro r
  rw [input.return_memory r]
  have packed := actual.rows.packed
  have frameKept := input.typed.control.survives.1
  refine ⟨⟨actual.rows.cells,actual.rows.payload,?_⟩,rfl,rfl,?_⟩
  · rw [frameKept]
    exact packed
  · rw [frameKept]
    exact actual.extent

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedSparseVisit
section
/-! # The sparse patch on the real signed argument history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM FragmentRows SignedTaskArena CellPacket

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (a : SignedTaskArena.Layout)
local notation "head" => readings pub 0
local notation "f" => FragmentRows.Layout.fromFrame (readings pub 0) (readings m)

/-- Split a genuine returning argument trace once. The emitter and the patch
obtained from its first two returns name exactly the live memory of its last
three native producers, for all original and supplemental cell descriptors. -/
theorem signed_argument_patch {ctl u v k team offsets live ports : ℕ} (x : Returns SignedPrep.arguments pub mac s m)
    (fit : (f).Fits w (readings m)) (pointer : readings m (head+92)=ctl)
    (words : ∀ i : Fin 37, readings m (ctl+i.val)=a.controls i.val)
    (before : head+112 ≤ ctl) (start : ctl+37 ≤ a.fragments.quads)
    (cables : (f).host.count=a.cube.cables) (raw : readings m (head+9)≤a.cube.maxRows)
    (cells : readings m (head+11)=a.cube.cells) (high : a.endAddress w u v k<2^w) :
    let visits := (argumentVisitsEquiv pub mac s m).symm x
    let R := a.controlRows team head offsets ctl live ports
    ∃ e : SparseEmission a f m fit cells.symm, e.bank=visits.1.val.2.1 ∧ e.output=visits.1.val.2.2 ∧
      ∀ (Site : Type) (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record),
      R.toLayout.Fields (readings e.output) → R.toLayout.Room (readings e.output) w →
      (∀ c < R.cells, readings e.output (R.sorted+R.padded+(R.stops+c))-readings e.output (R.sorted+R.padded+c)-1 =
        3*((p c).parts.length+3)) →
      ∃ patch : SparsePatch (w:=w) Site R (readings e.output), patch.placed=p ∧ patch.geometry=geom ∧ patch.extra=extra ∧
        patch.built=visits.2.1.val.2.2 ∧ ∃ last : Returns
          (.block [CellPacket.Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]) pub mac visits.2.1.val.2.1 patch.built,
          last.val.2.2=x.val.2.2 := by
  intro visits R
  obtain ⟨e,bank,mem⟩ := emission_of_return pub mac s m a fit pointer words before start cables raw cells high visits.1.property
  refine ⟨e,bank,mem,?_⟩
  intro Site p geom extra fields room span
  have checked := TypedTaskBuilder.program_run pub mac e.bank e.output R.toLayout rfl fields room
  obtain ⟨es,t,mt,run,_,image⟩ := checked
  rw [bank,mem] at run
  have state := (visits.2.1.property.unique_of_deterministic (by decide) run).2.2
  let patch : SparsePatch (w:=w) Site R (readings e.output) :=
    ⟨visits.2.1.val.2.2,p,geom,extra,room,(congrArg readings state).trans image,span⟩
  refine ⟨patch,rfl,rfl,rfl,rfl,visits.2.2,?_⟩
  have finish := argumentVisitsEquiv_val pub mac s m visits
  rw [show argumentVisitsEquiv pub mac s m visits=x from Equiv.apply_symm_apply ..] at finish
  exact (congrArg (fun z => z.2.2) finish).symm

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedProducerMergeRows
section
/-! # The two real task headers on a returning signed report and fragment scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM FragmentRows SignedTaskArena CellPacket CellPacket.Supplement
open DiagonalTallyAllocation DiagonalTallyCellReports TypedTaskBuilder

variable {w description team frame offsets ctl live ports : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout}
    {banks : CellBanks.Layout} {rl : ReportLayout} {reports : List (ReportCell rl)} {q : ReportCursor}
    {pub : Arg → Word w} {m : Memory w} {s : Bank w} {mac : TeamOpcode.Macros w 8}
    {source : ℕ → ℕ}
local notation "R" => a.controlRows team frame offsets ctl live ports

/-- Both the four supplemental control words and the seven typed task words
are the physical rows for the same compact owned ordinal after an arbitrary
signed report, real fragment sort, and native task builder. -/
theorem signed_producer_merge_rows {Site : Type} (alloc : ReportAllocation a.before a.after banks rl reports q)
    (seed : PreparedReportInput pub m reports q description) (r : Returns prepareCellReports pub mac s m)
    {fit : f.Fits w (readings r.val.2.2)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f r.val.2.2 fit cells)
    (patch : SparsePatch (w:=w) Site (R) (readings e.output))
    (controls : (R).Room w) (image : readings m=(R).published source)
    (physical : banks.bankStart=a.cube.cellBank) (frameEq : rl.frame=frame)
    (place : a.SparsePlacement frame ctl) (geomPhysical : SparseGeometry a f offsets ctl)
    {i : ℕ} (member : i<(R).before (readings e.output) (R).cells) :
    let raw := readings e.output
    let c := globalCell (R).toLayout raw i
    let o := Batch.produced (R) raw patch.placed patch.geometry patch.extra i
    raw ((R).offsets+2*(R).cables+c)+raw ((R).tails+c)=(patch.placed c).external.length →
      o.typed.Stored patch.built (R).tasks i ∧
      WordsAt (readings patch.built) ((R).four+4*i) [o.layout.supplement,o.layout.counters,o.layout.merged,o.layout.reportWords] ∧
      o.placed.descriptorBase+(CellPacket.descriptors (prefixChunks o.placed)).length=o.layout.tail := by
  intro src c o wires
  let equiv := reportReturnEquiv seed mac s
  let tape := equiv.symm r
  have returned := (reportReturnEquiv_spec seed mac s tape).2.2
  rw [show reportReturnEquiv seed mac s tape=r from equiv.apply_symm_apply r, prepareWrites_image] at returned
  have lowRead (z : ℕ) (below : z<banks.bankStart) (away : z≠rl.frame+35) : readings r.val.2.2 z=readings m z := by
    rw [returned]
    exact (alloc.tape _ _).prepare_geometry_word _ _ below away
  have midRead (z : ℕ) (lower : a.before.merged≤z) (upper : z<a.before.limit) : readings r.val.2.2 z=readings m z := by
    rw [returned]
    apply writes_outside
    intro x hx
    rw [prepareWrites,List.mem_append] at hx
    rcases hx with yes|yes
    · rcases (alloc.tape _ _).outsideMiddle x yes with lo|hi
      · exact .inr (lo.trans lower)
      · have above : a.after.start≤a.after.packed := by
          simp only [AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]; omega
        exact .inl (upper.trans_le (alloc.preBefore.trans (above.trans hi)))
    · obtain rfl := List.mem_singleton.mp yes
      have frameLo := alloc.frameBefore
      have bank := alloc.bankBefore
      have middle : a.before.start≤a.before.merged := by
        simp only [BeforeTasks.merged,BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths]; omega
      exact .inr (by change rl.frame+35+1≤z; omega)
  have writer := a.cube.writer_order
  have order := a.sparse_order place.cells
  have base := place.beforeControl
  have below := place.beforeBank
  have above : a.cube.pairBase≤a.cube.cellBank := Nat.le_add_right ..
  have owners (j : ℕ) (hj : j<(R).cells) : (R).owner src j=(R).owner source j := by
    let addr := (R).banks+2*j
    have jlt : j<a.cube.cells := hj
    have start : addr < banks.bankStart := by dsimp only [addr]; change a.cube.hostDirectory+2*j<banks.bankStart; rw [physical]; omega
    have hi : addr < a.fragments.start := (physical ▸ start).trans_le (order.1.trans order.2.1)
    have after : a.cube.header.header ≤ addr := by dsimp only [addr]; change _ ≤ a.cube.hostDirectory+2*j; omega
    have clear : addr ≠ (f).control+29 := by
      have bound := geomPhysical.controller
      rw [geomPhysical.control]
      omega
    have beforeRow : readings m addr=source addr := by
      rw [image,CellControlRows.Layout.published]
      have away := controls.inputApart j hj addr (.inl rfl)
      rw [Function.update_of_ne (fun eq => away (.inr (.inr eq))),CellControlRows.image_outside _ _ le_rfl away]
    have earlier := geomPhysical.controller
    change src addr=source addr
    exact (e.original addr clear (Or.inl hi)).trans ((lowRead addr start (by rw [frameEq]; omega)).trans beforeRow)
  have lower : a.fragments.limit≤a.before.four := by
    have off : a.fragments.limit=a.before.tailWidths := rfl
    have bounds := a.before.ordered
    omega
  have frag : a.fragments.start≤a.fragments.limit := by rw [a.fragments.footprint]; omega
  have held (j : ℕ) (hj : j<(R).before source (R).cells) (k : ℕ) (hk : k<4) :
      src ((R).four+4*j+k)=(R).published source ((R).four+4*j+k) := by
    have jl : j<a.cube.cells := hj.trans_le ((R).before_le source (R).cells)
    have enough : a.cube.cells≤a.before.bound.cells := place.cells
    have bound := a.before.ordered.2.2.2.2.1
    let addr := (R).four+4*j+k
    have lo : a.before.four≤addr := by change _ ≤ a.before.four+4*j+k; omega
    have clear : addr ≠ (f).control+29 := by rw [geomPhysical.control]; omega
    change src addr=(R).published source addr
    rw [←image]
    exact (e.original addr clear (Or.inr (lower.trans lo))).trans (midRead addr (by have := a.before.ordered; omega) (by change a.before.four+4*j+k<a.before.limit; omega))
  have apart (j : ℕ) (hj : j<(R).before src (R).cells) (k : ℕ) (hk : k<4) : ¬(R).outputAt ((R).four+4*j+k) := by
    let addr := (R).four+4*j+k
    have jl : j<a.cube.cells := hj.trans_le ((R).before_le src (R).cells)
    have pay := a.before.ordered.2.2.2.2.1
    have num : a.cube.cells ≤ a.before.bound.cells := place.cells
    have lo : a.before.four≤addr := by change _ ≤ a.before.four+4*j+k; omega
    have high : addr < a.before.limit := by change a.before.four+4*j+k < _; omega
    change ¬(R).outputAt addr
    rintro (⟨x,_⟩|⟨idx,_,eqn⟩|eqn)
    · change a.before.limit+3*a.cube.cells ≤ addr at x
      omega
    · change addr=a.before.limit+3*idx at eqn
      omega
    · change addr=frame+90 at eqn
      omega
  have cellRange := (global_spec (R).toLayout src member).1
  have span : src ((R).sorted+(R).padded+((R).stops+c))-src ((R).sorted+(R).padded+c)-1=
      3*((patch.placed c).parts.length+3) := patch.span c cellRange
  exact Batch.producer_rows (R) source src patch.built patch.placed patch.geometry patch.extra controls patch.room
    patch.image owners held apart member (by change src ((R).sorted+(R).padded+c)<src ((R).sorted+(R).padded+((R).stops+c)); omega) span wires

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end
