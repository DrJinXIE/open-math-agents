-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0046
import OAI.Fused.W0066
import OAI.Fused.B0339
import OAI.Fused.B0299x0
import OAI.Fused.W0074
import OAI.Fused.W0061
import OAI.Fused.W0062
import OAI.Fused.W0024
import OAI.Fused.W0044
import OAI.Fused.W0063
import OAI.Fused.W0048
import OAI.Fused.B0384ba
import OAI.Computability.BorderVNP.PackedFinalCellClock
import OAI.Fused.B0275
import OAI.Fused.W0068
import OAI.Fused.B0338
import OAI.Fused.W0067a
import OAI.Fused.B0321x1
import OAI.Fused.W0069
import OAI.Fused.B0365
import OAI.Fused.W0033
import OAI.Fused.B0342x0

-- SOURCE OAI.Computability.BorderVNP.DiagonalSewnTrackedPowerRead
section
/-! # Reading the original terminal power word from its actual sewn cube path

A routed cable may expose different bits to its two endpoint sites. The pullback
therefore extends the words at the chosen host only. It reassembles the exterior
cables and the delivered grouped free fields before zero-padding unused lanes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing CellEntries BorderVNP.Cube BorderVNP.Cube.Physical
open private extendWires from OAI.Computability.BorderVNP.PackedInheritedRoundValue
open scoped Classical
set_option maxHeartbeats 1800000

section Sewing

variable {D n d blocks b h K s exp : ℕ} {A Fine Free Cable Group Cell Team Param Gadget : Type}
    [Fintype Cable] [DecidableEq Cell] [Fintype Team] [Fintype Param]
    {bits : A → ℕ} {cwidth : Cable → ℕ} (N : Network D A bits) (fine : Fine ↪ Σ a, Fin (bits a))
    (B : Bundle (FineView.layout N fine) Free Cable cwidth) (width : Group → ℕ)
    (lane : Free ↪ Σ g, Fin (width g)) (owner : Group → N.Site)
    (aligned : ∀ f, owner (lane f).1 = B.layout.attach f)
    (t : Tracked Team Param Gadget exp N) {cell : N.Site → Cell}

variable (slot : LiveBit (B.layout.packExternal width owner) cell ↪ Slot n d blocks (h*b)) (a : Physical.Path (B.layout.packExternal width owner) cell n d blocks b h K s)
    (bank : Ports width)

/-- The original incident cables and free words obtained from one actual sewn
host, including the chosen path's own half of every externally sewn cable. -/
noncomputable def sewnPathPowerInput (v : N.Site) : PowerInput N :=
  let z := extendWires (B.layout.packExternal width owner) v (pathEdges slot a v)
  let external := Network.readExternal width lane bank
  ⟨fun e => z (.inl e),FineView.extend fine (B.joined external (fun e => z (.inr e)))⟩

/-- Free grouping, exterior sewing and fine-slot extraction preserve the selected
unary bit on the specified path, even when the opposite endpoint has a different
value. Both readings take place at the tracked slot's own host. -/
theorem sewn_localUse (w : PowerSlot Team Param exp) :
    ((B.tracked (FineView.tracked N fine t)).packExternal width lane owner aligned).words.localUse (pathEdges slot a) (fun _ f => bank f.val) w.1 w.2.1 w.2.2 =
      t.powerRead w (sewnPathPowerInput N fine B width lane owner slot a bank (t.words.site w)) := by
  let v := t.words.site w
  let z := extendWires (B.layout.packExternal width owner) v (pathEdges slot a v)
  let free := Network.readExternal width lane bank
  have hz : (fun e : Packing.Inherited.Incident (B.layout.packExternal width owner) v => z e.val) = pathEdges slot a v := by
    funext e j
    simp only [z,extendWires,dite_eq_left e.property]
  have hl := congrArg (fun edges => ((B.tracked (FineView.tracked N fine t)).packExternal width lane owner aligned).words.selected v edges (fun f => bank f.val) w) hz
  exact hl.symm.trans (congrFun (B.read (FineView.tables N fine t.words.selected) z free v) w)

/-- Changing unused delivered words keeps the complete reconstructed terminal
input at each chosen host, with every asymmetric path endpoint held fixed. -/
theorem sewnPathPowerInput_congr (other : Ports width) (v : N.Site)
    (agree : ∀ f, bank (lane f).1 (lane f).2 = other (lane f).1 (lane f).2) :
    sewnPathPowerInput N fine B width lane owner slot a bank v =
      sewnPathPowerInput N fine B width lane owner slot a other v := by
  have same : Network.readExternal width lane bank = Network.readExternal width lane other := by
    funext f _
    exact agree f
  unfold sewnPathPowerInput
  rw [same]

end Sewing


section Enriched
open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r t pins link inner n copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {deep : S.floor+1+S.drop*T ≤ start} (count : (fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (GridHosts.tileCount axes gridDepth))
      (fun _ => copies*GridHosts.inputBlockWidth r n axes gridDepth) shape W j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)
    {Team Param Gadget Hidden : Type} [Fintype Team] [Fintype Param] {exp : ℕ}
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (base : Hidden → Tracked Team Param Gadget exp bottom.val.pack.layout)

/-- Enumerate the nested original team owners of the tagged terminal. -/
noncomputable local instance sewnPowerTeam {j : ℕ} : Fintype (Port (fan S) Team j) := Replay.batchFinite (fan S) Team j


set_option synthInstance.maxSize 4000
set_option maxRecDepth 6000

variable (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth) (q : (packHistory bottom M.epoch T).Index)
    (z : Fin ((fan S)^T) → Hidden) {cn cd blocks cb ch ck cs : ℕ} {Cell : Type} [DecidableEq Cell]
    {cell : (enrichedSewnLayout G axes gridDepth order position count M bottom installed q).Site → Cell}
    (slot : LiveBit (enrichedSewnLayout G axes gridDepth order position count M bottom installed q) cell ↪ Slot cn cd blocks (ch*cb))
    (a : Physical.Path (enrichedSewnLayout G axes gridDepth order position count M bottom installed q) cell cn cd blocks cb ch ck cs)
    (bank : Ports (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth))

/-- The local terminal cable and port assignments for one actually attained sewn
cube host. Its original nested external words use the inverse copy flattening. -/
noncomputable def enrichedPathPowerInput (v : ((packHistory bottom M.epoch T).term q).val.pack.layout.Site) :
    PowerInput ((packHistory bottom M.epoch T).term q).val.pack.layout :=
  let L := (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
  let h := enrichedBlockHosts G axes gridDepth order position count M bottom installed q
  let fine := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos ((fan S)^T) copies count
  let room := GridHosts.gridRoom G (show 0 < GridHosts.tileCount axes gridDepth from Fintype.card_pos)
  let old := sewnPathPowerInput L fine h.bundle (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) =>
    GridHosts.inputBlockWidth r n axes gridDepth) (freeLane hg room) h.groupOwner slot a bank v
  ⟨old.edges,nestedPorts _ (fan S) T old.ports⟩

/-- The selected bit of the genuine enriched exterior path reads the pre-sewing
terminal's unary slot on this same path's old cables and supplied free fields. -/
theorem enrichedSewn_localUse (w0 : PowerSlot (Port (fan S) Team T) Param exp) :
    let t0 := EnrichedOuterReplay.terminal M y hy pos bottom base q z
    (enrichedSewnTerm G axes gridDepth order position count M bottom installed y hy pos base hg q z).words.localUse
      (pathEdges slot a) (fun _ f => bank f.val) w0.1 w0.2.1 w0.2.2 =
      t0.powerRead w0 (enrichedPathPowerInput G axes gridDepth order position count M bottom installed hg q slot a bank
        (t0.words.site w0)) := by
  let L := (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
  let h := enrichedBlockHosts G axes gridDepth order position count M bottom installed q
  let fine := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos ((fan S)^T) copies count
  let room := GridHosts.gridRoom G (show 0 < GridHosts.tileCount axes gridDepth from Fintype.card_pos)
  let tag := EnrichedOuterReplay.terminal M y hy pos bottom base q z
  exact sewn_localUse L fine h.bundle (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) =>
    GridHosts.inputBlockWidth r n axes gridDepth) (freeLane hg room) h.groupOwner (h.groupAligned hg room)
    tag.flat slot a bank w0

omit [DecidableEq Cell] in
/-- The processor team reading the sewn unary bit is the selected owner of its
actual retained original host cell on this very cube path. -/
theorem enrichedSewn_power_owner {Owner : Type} (label : Cell → Label (cn+1) cd) (team : Fin cd → Owner)
    (w0 : PowerSlot (Port (fan S) Team T) Param exp) :
    let old := portEquiv (fan S) Team T w0.1
    pathOwner label team a (.inl ((enrichedSewnTerm G axes gridDepth order position count M bottom installed
      y hy pos base hg q z).words.site w0)) =
      team (label (cell ((enrichedOuterHosts M bottom q).site ⟨old.1,(base (z old.1)).words.site (old.2,w0.2)⟩))
        (chosen cb cs a.2.2.2.1)) := by
  exact congrArg (fun v => team (label (cell v) (chosen cb cs a.2.2.2.1)))
    (EnrichedOuterReplay.terminal_power_site y hy pos M bottom base q z w0)

/-- The actual path reconstructs the same old terminal wires and grouped words
when two supplied free buffers agree on every emitted literal and pin lane. -/
theorem enrichedPathPowerInput_congr
    (other : Ports (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth))
    (agree : ∀ f, let field := freeLane hg (GridHosts.gridRoom G Fintype.card_pos) f
      bank field.1 field.2 = other field.1 field.2)
    (v : ((packHistory bottom M.epoch T).term q).val.pack.layout.Site) :
    enrichedPathPowerInput G axes gridDepth order position count M bottom installed hg q slot a bank v =
      enrichedPathPowerInput G axes gridDepth order position count M bottom installed hg q slot a other v := by
  let L := (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
  let h := enrichedBlockHosts G axes gridDepth order position count M bottom installed q
  let fine := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos ((fan S)^T) copies count
  let room := GridHosts.gridRoom G (show 0 < GridHosts.tileCount axes gridDepth from Fintype.card_pos)
  have he := sewnPathPowerInput_congr L fine h.bundle (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) =>
    GridHosts.inputBlockWidth r n axes gridDepth) (freeLane hg room) h.groupOwner slot a bank other v agree
  exact congrArg (fun inp : PowerInput L =>
    (⟨inp.edges,nestedPorts _ (fan S) T inp.ports⟩ : PowerInput ((packHistory bottom M.epoch T).term q).val.pack.layout)) he

open RoutingISA RoutingISA.Transmission RoutingISA.Pins VPVNP.BurstRAM
variable {word entries desc origin stride : ℕ} {inputPin : Fin pins → Bool} {ext : Exterior R r link → Bool}
    {wire : Routing.WireLayout (R+1) r link} {pp lp : ℕ → ℕ × ℕ} {own : ℕ → Fin (R+1)}
    {H : Fin (R+1) → TeamHistory word} {ib hb sb : Fin (R+1) → ℕ}
    (delivery : ReturnedDelivery G inputPin ext wire
      (freeDirectory R r (G.program.length+t) link (GridHosts.tileCount axes gridDepth)
        (GridHosts.inputBlockWidth r n axes gridDepth) entries desc)
      pp lp own origin stride H (fun u => G.pinLayout u (ib u) (hb u) (sb u)))
    (pin : Fin pins → Bool)
    (subst : ∀ u, SubstitutionAt (G.pinLayout u (ib u) (hb u) (sb u)) (extendGuess pin) (H u).initial)

include delivery subst in
/-- The bit observed at this sewn path's host on the returning machine memories
is the pre-sewing terminal bit with the canonical substituted pin and literal
lanes. No equality of two distinct cable endpoint reads is required. -/
theorem enrichedSewn_received_localUse (w0 : PowerSlot (Port (fan S) Team T) Param exp) :
    let t0 := EnrichedOuterReplay.terminal M y hy pos bottom base q z
    let received := receivedBank (V := GridHosts.tileCount axes gridDepth) (g := GridHosts.inputBlockWidth r n axes gridDepth)
      lp own origin stride H
    let fixedBank := canonicalBank (G := G) hg (GridHosts.gridRoom G Fintype.card_pos) pin
    (enrichedSewnTerm G axes gridDepth order position count M bottom installed y hy pos base hg q z).words.localUse
      (pathEdges slot a) (fun _ f => received f.val) w0.1 w0.2.1 w0.2.2 =
      t0.powerRead w0 (enrichedPathPowerInput G axes gridDepth order position count M bottom installed hg q slot a fixedBank
        (t0.words.site w0)) := by
  intro t0 received fixedBank
  have read := enrichedSewn_localUse G axes gridDepth order position count M bottom installed y hy pos base hg q z slot a received w0
  have same := enrichedPathPowerInput_congr G axes gridDepth order position count M bottom installed hg q slot a received fixedBank
    (received_used hg (GridHosts.gridRoom G Fintype.card_pos) delivery pin subst) (t0.words.site w0)
  exact read.trans (congrArg (t0.powerRead w0) same)

end Enriched

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeWiredFiber
section
/-! # The live column from the accepted physical executions of the chosen signed program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing ResidueBox ResiduePins ResidueIndex TeamContraction ProcessorSlots
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CompactMachine CellMacro.Generator BorderVNP.Cube
open scoped Classical BigOperators
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {e : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField e aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally w pin exp t link inner : ℕ} (reader : ChosenReader chart (R+1) r mult tally w pin)
    {Edge : Type} {dim box lanes selectors symbols : ℕ}
    (id : TableEntry dim box lanes selectors symbols → ℕ) (gen : Fragment IO)

local notation "h" => pairedTableParameters (k+1) s
local notation "Raw" => Fin ((h+2)*pin) → Bool
local notation "Idx" => Index (Fin (Module.finrank (ZMod C.p) chart.E)) (Fin h) (chart.pinRadius (R+1) r)
local notation "codec" => boxPinCodec h reader.rankFits reader.boxFits
local notation "Counts" => Tally (Fin (R+1)) (Fin h) (e.Entry ⊕ ι) exp

variable (G : Wiring R r t ((pairedTableParameters (k+1) s+2)*pin) link inner (k+1) Edge) (args : Fin (R+1) → UnitAddresses)
    (mac : TeamOpcode.Macros w 8) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (limit burst : ℕ) (Path : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → Type) [∀ raw, Fintype (Path raw)]
    (assigned : ∀ raw, Path raw → Tally (Fin (R+1)) (Fin (pairedTableParameters (k+1) s)) (e.Entry ⊕ ι) exp)

/-- The data obtained after running the startup and the private calls for
one live pin. Each team is indexed by the same assignment of the original
exterior wires. The decoder recovers complete substituted paths from the
actual accepted native returns, including the true reader memory image. -/
structure ChosenReader.WiredPinExecution (j : Idx) where
  /-- Shared exteriors on which every team can reach the private call. -/
  supported : (Exterior R r link → Bool) → Prop
  /-- A failed pre-call preparation on an agreeing exterior contributes zero. -/
  unsupported : ∀ ext, PositiveExterior G args ((codec).encode j) w ext → ¬ supported ext →
    (∏ u, positiveMaskedNativeValue G (signedBody id) mac pub reg args ((codec).encode j)
      limit burst ((k+1)^25) ext u) = 0
  /-- Returning program for each team on the jointly prepared exteriors. -/
  model : {ext : Exterior R r link → Bool // PositiveExterior G args ((codec).encode j) w ext ∧ supported ext} →
    Fin (R+1) → PositiveTeam id gen (k+1) w
  /-- Cell preparations on the same physical private bit banks. -/
  joined : ∀ x (a : (u : Fin (R+1)) → (model x u).Prefix), JoinedCells (fun u => (model x u).pub)
    (fun u => (model x u).postMemory) (fun u => (model x u).generated) a
  /-- Value and remaining cutoff after the real exterior startup. -/
  boot : ∀ x u, positiveMaskedNativeValue G (signedBody id) mac pub reg args ((codec).encode j)
    limit burst ((k+1)^25) x.val u =
    boundedValue (signedBody id) (model x u).pub (install gen (k+1) (model x u).routines)
      (model x u).bank (model x u).memory ((model x u).limit-(model x u).used) (model x u).burst ((k+1)^25)
  /-- Bijection and reader input for the full profile and original private assignments. -/
  fiber : NativeColumnFiber reader model joined Path assigned j

variable {reader id gen G args mac pub reg limit burst Path assigned}

/-- On this pin the physically installed program has exactly the desired
column. The signed mode split, startup rejection, positive execution, and
the four numerical reader inputs refer to one shared wiring and one clock. -/
theorem ChosenReader.WiredPinExecution.column [Fintype Edge] {j : Idx}
    (run : reader.WiredPinExecution id gen G args mac pub reg limit burst Path assigned j)
    (modes : signedContraction G.slot ((codec).encode j) =
      (if (codec).encode j = (codec).encode reader.star then 1 else 0) +
        ∑ ext, ∏ u, positiveMaskedNativeValue G (signedBody id) mac pub reg args ((codec).encode j)
          limit burst ((k+1)^25) ext u)
    (reject : ∀ ext, ¬ PositiveExterior G args ((codec).encode j) w ext →
      (∏ u, positiveMaskedNativeValue G (signedBody id) mac pub reg args ((codec).encode j)
        limit burst ((k+1)^25) ext u) = 0)
    (bounds : ∀ raw a, let z := assigned raw a
      Fits (chart.pinRadius (R+1) r) (parameterShift z.exponents) ∧
      (∀ i, z.exponents i < 2^tally) ∧ (∀ g, ∑ u, z.counts u g < 2^mult) ∧ (∀ g, ∑ u, z.counts u g < 2^tally)) :
    (signedContraction G.slot ((codec).encode j) : ZMod C.p) =
      (if j = reader.star then 1 else 0) + ∑ i, ∑ a : Path ((codec).encode i),
        entryWeight C.p (Module.finBasis (ZMod C.p) chart.E) (chart.pinRadius (R+1) r) (C.p^reader.power)
          (pow_pos C.prime.pos reader.power) (signedEquations chart.E k s ord chart.advice)
          (assigned ((codec).encode i) a).exponents i j ((assigned ((codec).encode i) a).coefficient chart.gadgets) := by
  have combine := sum_accepted_exteriors G args ((codec).encode j) (signedBody id) mac pub reg limit burst
    (Nat.succ_pos k) run.model run.joined (fun ext bad => by
      by_cases agrees : PositiveExterior G args ((codec).encode j) w ext
      · exact run.unsupported ext agrees (fun ready => bad ⟨agrees,ready⟩)
      · exact reject ext agrees) run.boot
  have bits : (codec).encode j = (codec).encode reader.star ↔ j = reader.star := by
    constructor
    · intro eqn
      have a := ((codec).decode_eq_some ((codec).encode j) j).2 rfl
      have b := ((codec).decode_eq_some ((codec).encode j) reader.star).2 eqn
      exact Option.some.inj (a.symm.trans b)
    · rintro rfl
      rfl
  have weighted := NativeColumnFiber.sum reader run.model run.joined Path assigned run.fiber bounds
  rw [modes, combine, Int.cast_add]
  apply congrArg₂ (·+·)
  · by_cases same : j = reader.star
    · simp only [ite_eq_left (bits.mpr same), ite_eq_left same, Int.cast_one]
    · simp only [ite_eq_right (mt bits.mp same), ite_eq_right same, Int.cast_zero]
  · refine Eq.trans (congrArg (fun v : ℤ => (v : ZMod C.p)) ?_) weighted
    exact Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _)) fun _ _ => rfl

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEnrichedNamedRowStep
section
/-! # Original site row in a true named combining step

The public sparse row carried by the child is retained with that child's
rectangle offset. Both incoming and outgoing sorts operate on cables. The
saved physical names and the original-port attachment refer to exactly the
same surviving vertex.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.RowTrace

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Packing CellEntries
open PackedHistoryCircuit PackedHistoryCircuit.Normalized Shortening.PublicParallel
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

private theorem storedSiteName {D l V E : ℕ} {K P : Type} {bits : P → ℕ}
    (result saved : PlacedPack D P bits K (Cube D) l) (rows : Normalized.Directory result V E)
    (names : Normalized.Directory saved V E) (hs : saved = result.dense rows.cables)
    (hd : HEq names rows.dense) (v : result.pack.layout.Site) :
    let store : Storage result.pack.layout saved.pack.layout := by rw [hs]; exact Storage.dense _ rows.cables
    (names.sites (store.site v)).val = (rows.sites v).val := by
  subst saved
  cases eq_of_heq hd
  rfl

universe u
variable {D m b k : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {source : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ t, source.NamedAt last high V E w P bits k Extra t → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, source.Node last high V E w k i}
variable (r : source.NamedRun last high V E w cap keep hk nodes) (i : Fin b)
    (c : Fin k → NamedState.Admissible (source.NamedGood last high V E w cap keep) i.val)
    (hist : (r.program.stage i c).Index e)

set_option maxHeartbeats 1200000 in
/-- The saved physical row of an arbitrary retained original vertex, including
private boxes with no live attached port. -/
theorem namedSuccessor_site (j : Fin k) (v : (c j).val.placed.pack.layout.Site) :
    let a := r.program.advance i c hist
    let s := (normalizedStage e (r.program.stage i c) hist).trans
      (Retains.store (namesStorage r.program r.saveNames i c hist))
    (a.val.names.sites (s.site ⟨j,v⟩)).val = j.val * V i.val + ((c j).val.names.sites v).val := by
  let step := r.program.stage i c
  let a := r.program.advance i c hist
  calc
    _ = ((r.directory i c hist).sites (.inl ⟨j,v⟩)).val :=
      storedSiteName (step.result e hist) a.val.placed (r.directory i c hist) a.val.names
        (r.stored i c hist) (r.saved_names i c hist) (.inl ⟨j,v⟩)
    _ = _ := (SourcePath.NamedRun.retained_sites source last high V E w cap keep hk r i c hist ⟨j,v⟩).trans (by
      change ((c j).val.names.sites v).val + V i.val*j.val = _
      ac_rfl)

/-- Row-major child offset of the host of each original external port on the
same histogram and the same named state saved by the actual step. -/
theorem namedSuccessor_row (j : Fin k) (p : Port k P i.val) :
    let a := r.program.advance i c hist
    (a.val.names.sites (a.val.placed.pack.layout.attach (j,p))).val =
      j.val * V i.val + ((c j).val.names.sites ((c j).val.placed.pack.layout.attach p)).val := by
  let s := (normalizedStage e (r.program.stage i c) hist).trans (Retains.store (namesStorage r.program r.saveNames i c hist))
  exact (congrArg (fun v => ((r.program.advance i c hist).val.names.sites v).val) (s.attach (j,p))).trans
    (namedSuccessor_site r i c hist j _)

end Diagonal.ExternalSew.RowTrace

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedProfilePublication
section
/-! # The real signed profile reaches the labelled routing directory on the same pin -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank LocalRow BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

variable {D s p depth k b w d g : ℕ} {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout)
    (N : Network D P bits) (cell : N.Site → Fin task.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (F : Fields s task.cube.cables p task.cube.cells depth k b σ) (x : σ → Bool)
    (net : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x) (ids : ∀ c, (F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^b)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ j,bits (live j)=dir.block)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d)
    (other : Arg → Word w) (old : Fin 81 → Word w) (origin gap extent : ℕ)
    (raw team subtotalWidth fresh reserve gates outputs width off ell : ℕ)
    {f : BroadcastFrame} {A : AdviceLayout} {hdr : List Bool}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bank : Bank w} {initial : Memory w}
    {trace out saved} (boot : Runs pub mac JointHeader.bootHeader bank initial trace out saved)
    (stable : f.Stable (readings out)) (positive : (saved f.dst).val ≠ 0)
    (pins : (Fin g → Bool) ≃ Pins.Return pub mac (Function.update out 10 (saved f.dst)) saved)
    (pinChoices : ∀ v, (pins v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v)
    (profile : (Fin g → Bool) ≃ Returns (withStartup pinGeometry) pub mac bank initial)
    (profileChoices : ∀ v, (profile v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v)
    (v : Fin g → Bool)

local notation "B" => a.operands u slot packet
local notation "loc" => privateLayout a.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
local notation "tabs" => bases origin task.cube.cables task.cube.cells dir.entries
local notation "control" => controlsBase origin task.cube.cables task.cube.cells dir.entries (dir.teams*dir.sites)
local notation3 (prettyPrint := false) "sc" => Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells)
local notation "sw" => Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)
local notation "si" => reserveID (C := task.cube.cells) (suppliedID N cell edgeID portID)

set_option maxRecDepth 6000
set_option maxHeartbeats 2500000

include net ids wireFit liveWidth boot stable positive pinChoices profileChoices in
/-- Start at the chosen pin of an accepted full signed geometry profile. Its very
next two returns publish the original private slots, exact seven-word demand
rows, source pins, and the chooser's actual endpoint and receiver tables.
The clock includes startup, substitution, geometry, placement and publication. -/
theorem signed_profile_publication
    (pubEq : pub=(B).bank (core (withDemandBase (task.routeBank a.frame other) a.next) origin task.cube.cables task.cube.cells))
    (installed : packet.extension=signedProfileExtension task old dir origin task.cube.cables task.cube.cells
      raw team subtotalWidth fresh reserve gates outputs width off ell)
    (fits : (B).Fits w) (room : task.cube.stop<2^w) (widthOne : 1<2^w) (hk : k≤b) (hw : b≤w)
    (cells : 0<task.cube.cells) (cellsFit : task.cube.cells≤2^w)
    (span : a.next+7*dir.candidates≤origin) (rawRoom : a.next+7*dir.candidates≤task.cube.header.header)
    (dt : dir.teams=a.teams) (dp : dir.processors=a.processors) (dl : dir.literal=a.literal) (ll : dir.link=a.link)
    (fieldsPos : 0<dir.fields) (two : dir.fields≤2) (teamsPos : 0<dir.teams)
    (procs : dir.processors≤dir.sites) (entries : dir.entries≤dir.teams*dir.sites)
    (payload : dir.entries*dir.description≤dir.teams*dir.processors*(dir.literal/2))
    (bounded : dir.DestinationBounds)
    (localRoom : ∀ c, suppliedSize N cell c+gap+(∑ j,if cell (original j)=c then dir.description else 0) ≤ task.cube.cellStride)
    (globalRoom : ∀ c, suppliedSize N cell c+gap+dir.entries*dir.description≤extent)
    (ctrl : control+8<2^w) (wordRoom : Directory.ISA.wordBound (Directory.ISA.placementBound dir (loc).raw (tabs).livePairs extent)<2^w)
    (dst : f.dst=a.broadcastBase) (length : hdr.length=a.header) (fields : Pins.ProcessorFields (B).layout)
    (res : BootResidence (F:=fields) a u slot packet f A pub mac hdr initial bank v (profile v).val.2.2)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings (profile v).val.2.2))
    (gapRead : readings (profile v).val.2.2 (control+8)=gap) :
    ∃ (epoch : Returns epochPlacement pub mac (pins v).val.2.1 (pins v).val.2.2)
      (published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2)
      (mid lastMem : Memory w),
      let pp := Directory.ISA.placement (readings mid) (loc).raw
      let lp := Directory.ISA.placement (readings mid) (tabs).livePairs
      let rows := dir.directory pp lp
      let lab := LabelIndex.layout a.frame (readings lastMem)
      epoch.val.2.2=mid ∧ published.val.2.2=lastMem ∧
      epoch.val.1.flatMap TeamRAM.Event.choices=[] ∧ published.val.1.flatMap TeamRAM.Event.choices=[] ∧
      traceCost trace+2+traceCost (pins v).val.1+traceCost epoch.val.1+traceCost published.val.1 ≤
        traceCost (profile v).val.1+deliveryScanTicks dir.entries dir.teams dir.sites ∧
      lastMem=Directory.ISA.publish mid a.frame a.next rows ∧ (loc).Fits w (readings (profile v).val.2.2) ∧
      (loc).Image (readings (profile v).val.2.2) dir.entries (readings mid) ∧
      ProfileRouteInputs fields f pub (Pins.extendGuess v) lastMem ∧ BootPins pub f packet.extension hdr lastMem ∧
      fields.header.length=(pub 0).val ∧ (∀ count,TablePointers (task.cube.table a.frame count) (readings lastMem)) ∧
      (∃ writer : SlottedWriter task.cube dir pp lp (B).layout pub mid a.next (Sum.elim sc (cell ∘ original))
        (numbered si) (Sum.elim sw (fun _ => dir.description)), ∀ key,
        writer.placement.key key = key.elim Sum.inr (fun j => Sum.inl (Sum.inl (suppliedPort N cell (live j))))) ∧
      (∃ (count : lab.cells=task.cube.cells) (ep : Endpoints lab (readings lastMem))
        (edges : N.CrossingEdge cell ↪ Fin lab.cableCount) (del : Fin rows.length ≃ Fin lab.deliveryCount)
        (recv : Fin rows.length → Fin task.cube.cells), (∀ i,(recv i).val=rows[i.val].cell) ∧
        RowPlacement (networkRows N cell recv (fun i => rows[i.val].width)) (fromTables lab (readings lastMem) ep)
          (finCongr count.symm) (edges.sumMap del.toEmbedding)) ∧
      ∃ scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) pub mac (profile v).val.2.1 (profile v).val.2.2,
        scan.val.2=published.val.2 ∧ traceCost scan.val.1≤deliveryScanTicks dir.entries dir.teams dir.sites := by
  subst pub
  let params := core (withDemandBase (task.routeBank a.frame other) a.next) origin task.cube.cables task.cube.cells
  let publ := (B).bank params
  let before := (profile v).val.2.2
  have frame : (publ 0).val=a.frame := (B).frameBase_word _ fits
  have residence := res
  obtain ⟨_,_,_,_,state,retained⟩ := residence
  obtain ⟨header,pointed,shape,host⟩ := signed_publication_fields task dir a u slot packet other old
    origin raw team subtotalWidth fresh reserve gates outputs width off ell extent (Pins.extendGuess v) installed
    ctrl widthOne two room wordRoom fits state retained
  have recordFit : task.cube.records<2^w := by
    have order := task.cube.writer_order
    omega
  obtain ⟨es,fs,r₁,r₂,mid,place,privateFit,privateImage,publish,_,paid,_,writer,keyEq⟩ :=
    signed_publication task dir N cell aux siteID edgeID portID F x net ids wireFit original live liveWidth
      a u slot packet other origin gap (Pins.extendGuess v) extent mac (profile v).val.2.1 fits span recordFit host rawRoom
      dt dp dl ll fieldsPos payload bounded localRoom state retained img header shape pointed gapRead ctrl teamsPos procs entries
      globalRoom wordRoom
  obtain ⟨epoch,lastRun,epochState,lastState,epSilent,dirSilent,clock⟩ :=
    chosenPin_publication f boot stable positive pins pinChoices profile profileChoices v place publish
  have tables := BootResidence.signedPublishedInputs task a u slot packet other origin task.cube.cables task.cube.cells gap dir
    dst length room span fits fields res privateImage
  have tRoom : dir.teams≤2^w := dt ▸ (fits (B).layout.teams (by simp [PacketOperands.values])).le
  have pRoom : dir.processors≤2^w := dp ▸ (fits (B).layout.processors (by simp [PacketOperands.values])).le
  have lRoom : dir.literal<2^w := dl ▸ fits (B).layout.literal (by simp [PacketOperands.values])
  have strideRoom : task.cube.cellStride≤2^w :=
    ((Nat.le_mul_of_pos_left _ cells).trans (Nat.le_add_left _ task.cube.cellBank)).trans room.le
  have startRoom : origin<2^w := by dsimp only [controlsBase,bases] at ctrl; omega
  have labels := FiniteDiagonal.slotted_label_placement task.cube dir N cell aux siteID edgeID portID F x net ids wireFit
    hk hw cells original live liveWidth publ a.next origin gap before mid writer img
    (frame ▸ privateImage) (frame ▸ privateFit) (frame ▸ header) span startRoom tRoom pRoom (two.trans widthOne)
    lRoom cellsFit strideRoom
  let physicalLabels (head : ℕ) : Prop :=
    let placed := privateLayout head origin task.cube.cables task.cube.cells dir.entries dir.description gap
    let rows := dir.directory (Directory.ISA.placement (readings mid) placed.raw)
      (Directory.ISA.placement (readings mid) (tabs).livePairs)
    let data := readings (Directory.ISA.publish mid head a.next rows)
    let lab := LabelIndex.layout head data
    ∃ (count : lab.cells=task.cube.cells) (ep : Endpoints lab data) (edges : N.CrossingEdge cell ↪ Fin lab.cableCount)
      (del : Fin rows.length ≃ Fin lab.deliveryCount) (recv : Fin rows.length → Fin task.cube.cells),
      (∀ i,(recv i).val=rows[i.val].cell) ∧ RowPlacement (networkRows N cell recv (fun i => rows[i.val].width))
        (fromTables lab data ep) (finCongr count.symm) (edges.sumMap del.toEmbedding)
  have actual : physicalLabels (publ 0).val := labels
  have labelled : physicalLabels a.frame := (congrArg physicalLabels frame).mp actual
  have midEq : epoch.val.2.2=mid := congrArg Prod.snd epochState
  have finalEq := congrArg (fun p => p.2.2) lastState
  refine ⟨epoch,lastRun,mid,_,midEq,finalEq,epSilent,dirSilent,?_,?_⟩
  · rw [clock]
    rw [Transmission.cost_append] at paid
    omega
  · exact ⟨rfl,privateFit,privateImage,tables.1,tables.2.1,tables.2.2.1,tables.2.2.2,⟨writer,keyEq⟩,labelled,
      ⟨⟨(es++fs,r₂,_),place.seq publish⟩,(congrArg Prod.snd lastState).symm,paid⟩⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeOwnedCellInputs
section
/-! # Private sparse packet sources at the genuine owned global cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open VPVNP.BurstRAM CellDispatch TypedTaskBuilder CellPacket CellSparse
open BorderVNP.Packing BorderVNP.Packing.Inherited CompactMachine
open private record_unique from OAI.Fused.B0275

/-- Logical private input on a sparse owned row. The supplemental records extend
the original typed directory, and the private routine decodes the physical exterior. -/
def logicalCell {Site : Type} (p : Placed Site) (extra : List Record) (field : Field) : CellInput :=
  ⟨BottomReports.appendRows p.directory extra,p.privateWires,field.values⟩

/-- The exact original packet part (before the exterior delimiter) of a supplemented
task. This uses injectivity of the self-delimiting word encoder on the full payload. -/
theorem supplemented_packet {Site : Type} (p : Placed Site) (extra : List Record)
    (l : Supplement.Layout) (geom : ℕ) :
    (Supplement.task l p geom extra).packet = Packet.bits (BottomReports.appendRows p.directory extra) p.privateWires := by
  have encoded := Supplement.payload_eq l p geom extra
  exact (record_unique _ _ _ _ encoded).1

/-- Recover the real compact ordinal for an owned cell, its call row, complete
spliced directory before the exterior delimiter, and the very field read by its
private routine. The predecessor's roster is the native task builder's output. -/
theorem produced_ordinals {Site : Type} {w : ℕ} {pub : Arg → Word w} {m : Memory w}
    (l : CellControlRows.Layout) (src : ℕ → ℕ) (p : ℕ → Placed Site) (geom : ℕ → ℕ)
    (extra : ℕ → List Record) (external : ℕ → Owned)
    (table : OwnerTable pub m ⟨l.team,l.calls,l.cells⟩ (l.owner src))
    {i : ℕ} (hi : i < (Frame.ofMemory pub m).count)
    (mine : readings m ((Frame.ofMemory pub m).address i)=(Frame.ofMemory pub m).team) :
    let original := fun j => (Supplement.Batch.produced l src p geom extra j).typed
    let owned := fun j => external (globalCell l.toLayout src j)
    ∃ j < l.before src l.cells, (original j).callRow=(Frame.ofMemory pub m).address i ∧
      (original j).cell.packet=Packet.bits (logicalCell (p i) (extra i) (external i).field).directory (p i).privateWires ∧
      (owned j).field=(external i).field := by
  intro original owned
  rw [table.frame] at hi mine ⊢
  have h : l.owner src i=l.team := (table.atRow i hi).symm.trans mine
  let j := l.before src i
  have eqn := global_at l.toLayout src hi h
  refine ⟨j,l.before_strict src hi h,?_,?_,?_⟩
  · change l.call (globalCell l.toLayout src j) = i*3+l.calls
    rw [eqn]; simp [TypedTaskBuilder.Layout.call,Nat.mul_comm,Nat.add_comm]
  · change (Supplement.task _ (l.atCell src p (globalCell l.toLayout src j)) _ (extra (globalCell l.toLayout src j))).packet = _
    rw [supplemented_packet,eqn]
    rfl
  · change (external (globalCell l.toLayout src j)).field=_
    rw [eqn]

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeArgumentCells
section
/-! # Logical cells and compressed payloads on every true signed argument return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch TypedTaskBuilder CellPacket.Supplement.Batch CompactMachine CellSparse

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}

/-- On the actual native producer prefix, the sparse source's compressed memory
is precisely the last input to the typed serializer. The preceding actual row emitter,
bucket, task producer and both argument writers supply the chronology. -/
theorem beforeTyped_memory (x : Returns SignedPrep.arguments pub mac s m)
    (before : Returns SignedPrep.beforeTyped pub mac s m) :
    let parts := (argumentVisitsEquiv pub mac s m).symm x
    ∀ src : SparseCallInput pub parts.2.1.val.2.2, before.val.2.2=src.compressed := by
  intro parts src
  let prior := parts.2.1.val.2.2
  let patched := written prior src.merge src.count
  obtain ⟨es,t,merge,_,_,_⟩ := entry_run (pub:=pub) (mac:=mac) parts.2.1.val.2.1 prior src.merge src.frame src.pointer
    src.length src.base src.indirect src.taskRoom src.controlRoom src.source src.apart
  obtain ⟨bs,u,mt,pack,_,effect,_⟩ := SparseExterior.prepare_run (pub:=pub) (mac:=mac) t patched src.layout src.owned
    src.root src.loaded (src.root ▸ src.frame) src.header src.initial src.independent
  have same : mt=src.compressed := funext fun a => Fin.ext (congrFun (effect.trans src.image.symm) a)
  have tail := parts.2.1.property.seq (merge.seq pack)
  have total := (Runs.block_append_iff (a := [FragmentRows.program,FragmentBucket.program])
    (b := [TypedTaskBuilder.program,CellPacket.Supplement.Batch.entry,SparseExterior.prepare])
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)).mpr (parts.1.property.seq tail)
  exact ((before.property.unique_of_deterministic (by decide) total).2.2).trans same

/-- Genuine stored sparse arguments for one returning preparation. Every claimed
logical cell below is tied to an occupied native compact row at its owning team.
Cells assigned elsewhere can contain arbitrary non-read data in this local memory. -/
structure SparseArgumentCells (n : ℕ) (src : SparseCallInput pub m) where
  /-- Original immutable site slots appearing in the typed packet. -/
  Slot : Type
  /-- Public sorted descriptors and one-copy private box bodies. -/
  placed : ℕ → CellPacket.Placed Slot
  /-- Physically emitted original-site equality and padding records. -/
  extra : ℕ → List Record
  /-- The compacted genuine spans followed by the actual guessed report tail. -/
  field : ℕ → SparseExterior.Field
  /-- The machine's private burst budget uses this input length. -/
  length : src.n=n
  /-- Every occupied global directory row fits. -/
  extent : let f := Frame.ofMemory pub src.compressed
    f.base+3*f.count ≤ 2^w
  /-- Byte-for-byte identification of the actual physical packet named by the task. -/
  source : ∀ i < (Frame.ofMemory pub src.compressed).count,
    readings src.compressed ((Frame.ofMemory pub src.compressed).address i)=(Frame.ofMemory pub src.compressed).team →
    src.cells i = ⟨(SparseExterior.logicalCell (placed i) (extra i) (field i)).directory,
      (placed i).privateWires,(field i).bytes⟩
  /-- The private interpreter decodes these real bytes and finishes within its assigned budget. -/
  paid : ∀ i < (Frame.ofMemory pub src.compressed).count,
    readings src.compressed ((Frame.ofMemory pub src.compressed).address i)=(Frame.ofMemory pub src.compressed).team →
    let c := SparseExterior.logicalCell (placed i) (extra i) (field i)
    c.directory.ProfileWidths ∧ SparseExterior.clock w c.directory c.privateWires (field i) ≤ n^25

/-- Restore the logical cell at every global ordinal, preserving its physical compact
payload and the exact packed-row witnesses from the real native serializer. -/
noncomputable def SparseArgumentCells.rows {n : ℕ} {src : SparseCallInput pub m} (data : SparseArgumentCells n src) :
    TypedRowsAt SparseExterior.driver n pub src.compressed := by
  let D i := (SparseExterior.logicalCell (data.placed i) (data.extra i) (data.field i)).directory
  let k i := (data.placed i).privateWires
  have placed : TypedBatch.PlacedRows pub src.compressed src.tasks src.count n (fun i => ⟨D i,k i,(data.field i).bytes⟩) := by
    refine ⟨?_,data.length ▸ src.typed.placed.cap⟩
    intro i hi belongs
    have receipt := src.typed.placed.task i hi belongs
    rw [data.source i hi belongs] at receipt
    exact receipt
  exact TypedRowsAt.ofSparseRows pub src.compressed src.tasks D k data.field src.typed.frame src.typed.width
    src.typed.base src.typed.length src.typed.space src.typed.allocated src.typed.stored src.typed.room
    src.typed.control data.extent placed data.paid

/-- The real logical input and physical bytes on the actual state preceding the
last typed writer. This can be passed to the positive packet theorem on every
native prefix, including every inconsistent claimed count or reported use. -/
theorem typedRows_on_arguments {n : ℕ} (x : Returns SignedPrep.arguments pub mac s m)
    (before : Returns SignedPrep.beforeTyped pub mac s m) :
    let parts := (argumentVisitsEquiv pub mac s m).symm x
    ∀ (src : SparseCallInput pub parts.2.1.val.2.2) (data : SparseArgumentCells n src),
      ∃ rows : TypedRowsAt SparseExterior.driver n pub before.val.2.2,
        rows.cells=(fun i => SparseExterior.logicalCell (data.placed i) (data.extra i) (data.field i)) ∧
        rows.payload=(fun i => CellSparse.Packet.input
          (SparseExterior.logicalCell (data.placed i) (data.extra i) (data.field i)).directory (data.placed i).privateWires
          (data.field i).bytes) := by
  intro parts src data
  rw [beforeTyped_memory x before src]
  exact ⟨data.rows,rfl,rfl⟩

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalProducedArgumentCells
section
/-! # Private cells at the actual sparse argument producer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch CompactMachine CellSparse CellPacket TypedTaskBuilder
open CellPacket.Supplement.Batch

variable {w n : ℕ} {Site : Type} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (a : SignedTaskArena.Layout) (l : CellControlRows.Layout) (raw : ℕ → ℕ)
    (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record) (cells : ℕ → SparseExterior.Owned)

set_option maxHeartbeats 1400000

/-- The native exterior writer keeps the frame count, team, call pointer and
every global owner word. This also holds before the last seven-word publication. -/
theorem SparseCallInput.compressed_roster (src : SparseCallInput pub m) (f : Frame) (owner : ℕ → ℕ)
    (old : OwnerTable pub (written m src.merge src.count) f owner)
    (registers : ∀ i < src.layout.count, ∀ k ∈ [0,14,15], (src.owned i).Outside src.layout i (src.layout.frame+k))
    (owners : ∀ i < src.layout.count, ∀ j < f.count, (src.owned i).Outside src.layout i (f.address j)) :
    OwnerTable pub src.compressed f owner := by
  let patched := written m src.merge src.count
  have keep (x : ℕ) (clear : ∀ i < src.layout.count, (src.owned i).Outside src.layout i x) :
      src.compressed x=patched x := by
    apply Fin.ext
    change readings src.compressed x=readings patched x
    rw [src.image]
    exact SparseExterior.written_preserve src.layout src.owned (readings patched) (i:=0) (Nat.zero_le _) x
      (fun i _ hi => clear i hi)
  exact old.kept (fun k hk => keep _ (src.root ▸ fun i hi => registers i hi k hk))
    (fun i hi => keep _ (fun j hj => owners j hj i hi))

/-- The burst slot at a compact ordinal contains the supplemented logical
cell at the native global owner row. Its suffix is the physical span and
report encoding selected by that row. -/
theorem produced_call_burst (j : ℕ) :
    let i := globalCell l.toLayout raw j
    let row := produced l raw p geom extra j
    let layout := SparseExterior.batchLayout a l.frame l.control (l.before raw l.cells)
    let input := SparseExterior.logicalCell (p i) (extra i) (cells i).field
    (((cells i).typed layout row.typed).cell.burst w) =
      CompactFrame.pack w (Packet.input input.directory input.privateWires (cells i).field.bytes) := by
  intro i row layout input
  exact congrArg (fun packet => CompactFrame.pack w
    (RationalHitting.StackLanguage.codeWord packet ++ (cells i).field.bytes))
    (SparseExterior.supplemented_packet (l.atCell raw p i) (extra i) (cellLayout l raw i) (geom i))

/-- The scheduled physical word allowance on the owner rows supplies the
burst hypothesis of the native argument producer for its complete table. -/
theorem produced_call_cap
    (cap : ∀ i < l.cells, l.owner raw i=l.team →
      let input := SparseExterior.logicalCell (p i) (extra i) (cells i).field
      (CompactFrame.pack w (Packet.input input.directory input.privateWires (cells i).field.bytes)).length ≤
        TeamScales.width n (1/2)) :
    let layout := SparseExterior.batchLayout a l.frame l.control (l.before raw l.cells)
    ∀ j < l.before raw l.cells, let i := globalCell l.toLayout raw j
      (((cells i).typed layout (produced l raw p geom extra j).typed).cell.burst w).length ≤ TeamScales.width n (1/2) := by
  intro layout j hj i
  have ordinal := global_spec l.toLayout raw hj
  exact (congrArg List.length (produced_call_burst (w := w) a l raw p geom extra cells j)).le.trans
    (cap i ordinal.1 ordinal.2.1)

/-- Read the global roster in any sparse memory returned with the producer's
actual occupied row names and layout. No identity of the input witness
constructed by a prior existential choice is needed. -/
theorem ProducedRoster.compressed {src : SparseCallInput pub m} (roster : ProducedRoster a l raw p geom extra src)
    (fp : (pub 0).val=l.frame) (image : readings m=l.toLayout.published raw)
    (calls : l.calls=a.before.limit) (cellsFit : l.cells≤a.cube.cells) :
    OwnerTable pub src.compressed ⟨l.team,l.calls,l.cells⟩ (l.owner raw) := by
  let f := Frame.mk l.team l.calls l.cells
  have old : OwnerTable pub (written m src.merge src.count) f (l.owner raw) := by
    rw [roster.merge,roster.count]
    exact ownerTable_supplemented l raw p geom extra fp roster.fields roster.room image roster.span roster.frameLow roster.callsHigh
  have protectedRows := SparseExterior.frame_owners_outside a l.frame l.control src.count src.owned f
    roster.globals roster.widths roster.early calls cellsFit
  exact src.compressed_roster pub m f _ old (by
    rw [roster.layout]
    intro i hi j member
    exact protectedRows.1 i hi j (by simp only [List.mem_cons,List.not_mem_nil,or_false] at member; omega))
    (by rw [roster.layout]; exact protectedRows.2)

/-- The actual compressed memory retains the entire global owner column. -/
theorem SparseCallInput.ofOwned_compressed
    {fp fields room image word hdr fourRoom table four callBase cellCount reportCount controller span frameLow callsHigh
      controlLo controlHi ctrlSorted ctrlMerged early mergeFields ranges global extent spans tails inputs intervals region arenas cap} :
    let src := SparseCallInput.ofOwned (n:=n) pub mac s m a l raw p geom extra cells fp fields room image
      word hdr fourRoom table four callBase cellCount reportCount controller span frameLow callsHigh controlLo controlHi
      ctrlSorted ctrlMerged early mergeFields ranges global extent spans tails inputs intervals region arenas cap
    OwnerTable pub src.compressed ⟨l.team,l.calls,l.cells⟩ (l.owner raw) := by
  let src := SparseCallInput.ofOwned (n:=n) pub mac s m a l raw p geom extra cells fp fields room image word hdr
    fourRoom table four callBase cellCount reportCount controller span frameLow callsHigh controlLo controlHi ctrlSorted
    ctrlMerged early mergeFields ranges global extent spans tails inputs intervals region arenas cap
  have kept : ProducedRoster a l raw p geom extra src := SparseCallInput.ofOwned_roster a l raw p geom extra cells
  exact kept.compressed pub m a l raw p geom extra fp image callBase cellCount.le

/-- The actual owned-row producer determines the typed source, physical
compressed operand, and its logical supplemented input at the same global
cell. Only owned rows require the private time bound. -/
noncomputable def SparseCallInput.ofOwnedCells
    {fp fields room image word hdr fourRoom table four callBase cellCount reportCount controller span frameLow callsHigh
      controlLo controlHi ctrlSorted ctrlMerged early mergeFields ranges global extent spans tails inputs intervals region arenas cap}
    (paid : ∀ i < l.cells, l.owner raw i=l.team →
      let c := SparseExterior.logicalCell (p i) (extra i) (cells i).field
      c.directory.ProfileWidths ∧ SparseExterior.clock w c.directory c.privateWires (cells i).field ≤ n^25) :
    SparseArgumentCells n (SparseCallInput.ofOwned (n:=n) pub mac s m a l raw p geom extra cells fp fields room image
      word hdr fourRoom table four callBase cellCount reportCount controller span frameLow callsHigh controlLo controlHi
      ctrlSorted ctrlMerged early mergeFields ranges global extent spans tails inputs intervals region arenas cap) := by
  let src := SparseCallInput.ofOwned (n:=n) pub mac s m a l raw p geom extra cells fp fields room image word hdr
    fourRoom table four callBase cellCount reportCount controller span frameLow callsHigh controlLo controlHi ctrlSorted
    ctrlMerged early mergeFields ranges global extent spans tails inputs intervals region arenas cap
  have roster : OwnerTable pub src.compressed ⟨l.team,l.calls,l.cells⟩ (l.owner raw) :=
    SparseCallInput.ofOwned_compressed pub mac s m a l raw p geom extra cells
  refine ⟨Site,p,extra,(fun i => (cells i).field),rfl,?_,?_,?_⟩
  · rw [roster.frame]
    exact (Nat.le_of_lt room.calls)
  · intro i _ _
    rfl
  · intro i hi mine
    change i < (Frame.ofMemory pub src.compressed).count at hi
    change readings src.compressed ((Frame.ofMemory pub src.compressed).address i)=(Frame.ofMemory pub src.compressed).team at mine
    rw [roster.frame] at hi mine
    exact paid i hi ((roster.atRow i hi).symm.trans mine)

/-- The same logical cells for a producer supplied with a full array of fields. -/
noncomputable def SparseCallInput.ofProducedCells
    {fp fields room image word hdr fourRoom table four callBase cellCount reportCount controller span frameLow callsHigh
      controlLo controlHi ctrlSorted ctrlMerged early mergeFields ranges global extent spans tails inputs intervals region arenas cap}
    (paid : ∀ i < l.cells, l.owner raw i=l.team →
      let c := SparseExterior.logicalCell (p i) (extra i) (cells i).field
      c.directory.ProfileWidths ∧ SparseExterior.clock w c.directory c.privateWires (cells i).field ≤ n^25) :
    SparseArgumentCells n (SparseCallInput.ofProduced (n:=n) pub mac s m a l raw p geom extra cells fp fields room image
      word hdr fourRoom table four callBase cellCount reportCount controller span frameLow callsHigh controlLo controlHi
      ctrlSorted ctrlMerged early mergeFields ranges global extent spans tails inputs intervals region arenas cap) :=
  SparseCallInput.ofOwnedCells pub mac s m a l raw p geom extra cells paid

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalProducedArgumentWindows
section
/-! # The actual emitted task fits the physical signed argument windows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch CompactMachine CellSparse CellPacket TypedTaskBuilder
open CellPacket.Supplement.Batch

variable {w n : ℕ} {Site : Type} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (a : SignedTaskArena.Layout) (l : CellControlRows.Layout) (raw : ℕ → ℕ)
    (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record) (cells : ℕ → SparseExterior.Owned)

/-- The unpacked payload at the compact ordinal has the actual selected
private-cell directory, private width and physical compact exterior. -/
theorem produced_call_payload (j : ℕ) :
    let i := globalCell l.toLayout raw j
    let row := produced l raw p geom extra j
    let layout := SparseExterior.batchLayout a l.frame l.control (l.before raw l.cells)
    let input := SparseExterior.logicalCell (p i) (extra i) (cells i).field
    ((cells i).typed layout row.typed).cell.payload =
      Packet.input input.directory input.privateWires (cells i).field.bytes := by
  intro i row layout input
  exact congrArg (fun packet => RationalHitting.StackLanguage.codeWord packet ++ (cells i).field.bytes)
    (SparseExterior.supplemented_packet (l.atCell raw p i) (extra i) (cellLayout l raw i) (geom i))

/-- The physical compaction bound on each owned cell pays directly for the
unpacked scratch bytes and the burst words of each produced typed argument. -/
theorem produced_call_windows {n w : ℕ} (hn : 1≤n) (hw : 0<w) (hW : w≤n)
    (scratch : SignedTaskArena.scratchWindow n≤a.p.scratchStride)
    (burst : SignedTaskArena.burstWindow n≤a.p.burstStride)
    (cap : ∀ c < l.cells, l.owner raw c=l.team →
      let input := SparseExterior.logicalCell (p c) (extra c) (cells c).field
      (CompactFrame.pack w (Packet.input input.directory input.privateWires (cells c).field.bytes)).length ≤ TeamScales.width n (1/2)) :
    let layout := SparseExterior.batchLayout a l.frame l.control (l.before raw l.cells)
    ∀ j < l.before raw l.cells, let i := globalCell l.toLayout raw j
      let task := ((cells i).typed layout (produced l raw p geom extra j).typed).cell
      task.payload.length≤a.p.scratchStride ∧ (task.burst w).length≤a.p.burstStride := by
  intro layout j hj i task
  have index := global_spec l.toLayout raw hj
  have allowance := cap i index.1 index.2.1
  let input := SparseExterior.logicalCell (p i) (extra i) (cells i).field
  have rooms := SignedTaskArena.windows_of_packet input.directory (cells i).field hn hw hW allowance
  exact ⟨(congrArg List.length (produced_call_payload a l raw p geom extra cells j)).le.trans (rooms.2.1.trans scratch),
    (congrArg List.length (produced_call_burst (w:=w) a l raw p geom extra cells j)).le.trans (rooms.2.2.trans burst)⟩

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeHistoryCell
section
/-! # The complete restored private cell on the physical history and incidence tapes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open Crossing Shortening CellSparse Packet Packing Packing.Inherited FrozenTape LiveWords SiteWords
open RoutingISA RoutingISA.CompactMachine RoutingISA.SparseExterior DiagonalTallyCellReports

variable {a C cap d t : ℕ} {R B U V E Orig : Type}
variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
variable (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
local notation3 "G₀" => directory S L boxes sh lh priv rep args x y cells off box
variable {D n p : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin a) (edgeID : N.Edge ↪ Fin n) (portID : P ↪ Fin p)
variable (state : N.Site → Site)

/-- The typed original-site source, actual frozen history and binding tapes determine
the complete signed private cell on any report assignment. The reported count and
weighted-use digits come from that report itself. The record suffix is the physical
weighted-source scan's binding rows for the very same original bundles. -/
theorem logical_owned_history (c : Fin C) (places : Fin (C+1) → CellPacket.Placed Orig)
    (shape : TypedBatch.SourceShape places G₀) (fs : Orig → List Factor)
    (originalTables : (places c.castSucc).factors=fs)
    (historical : S.Image x (siteID.trans Fin.valEmbedding) state)
    (final : L.Section y (siteID.trans Fin.valEmbedding) (FinalCell.binding N cell siteID edgeID portID state))
    (table : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots siteID (fun v => (state v).boxes) i)
    (bitBase : ∀ v, off (siteID v)=CellAddresses.siteBase N cell (cell v) siteID (fun z => (state z).size) ⟨v,rfl⟩)
    (boxBase : ∀ v, box (siteID v)=FinalCell.firstBox siteID (fun j => (cells j).val) state v)
    (reportLayout : ReportLayout) (report : ReportCell reportLayout) (cursor : LocalReportCursor)
    (privateHeader : args (priv c.castSucc)=CellAddresses.externalBase N cell c.val (fun v => (state v).size))
    (countFieldsAt : (rep c.castSucc).map (List.map args) =
      countFields (FinalCell.countBase N cell state c.val) reportLayout.gadgets reportLayout.countWidth)
    (field : SparseExterior.Field) (supply : List Bool) (restored : field.values=supply++report.bits) :
    logicalCell (places c.castSucc) (bindingRows report.bundles cursor) field =
      FinalCell.withWiring
        (FinalCell.cellInput N cell siteID edgeID portID (fun i => (cells i).val) state c.val
          reportLayout.gadgets reportLayout.countWidth (supply++report.bits))
        (bindingRows report.bundles cursor) := by
  let source := places c.castSucc
  have header : source.privateWires=FinalCell.privateBits N cell state c.val :=
    (shape.privateWires c.castSucc).trans privateHeader
  have reported : (G₀).reports c.castSucc =
      countFields (FinalCell.countBase N cell state c.val) reportLayout.gadgets reportLayout.countWidth := countFieldsAt
  have sorted := placed_directory S L boxes sh lh priv rep args x y cells off box N cell siteID edgeID portID state c
    0 (fun _ => 0) fs 0 0 0 0 0 [] historical final table bitBase boxBase
  have assembled : source.directory = ((G₀).placed c.castSucc 0 (fun _ => 0) fs 0 0 0 0 0 []).directory := by
    change CellSparse.Directory.mk (source.boxes.map (Source.factors source.factors)) source.rows source.reports =
      CellSparse.Directory.mk (((G₀).cellBoxes c.castSucc).map (Source.factors fs)) ((G₀).cellRecords c.castSucc) ((G₀).reports c.castSucc)
    simp only [source,shape.boxes,shape.records,shape.reports,originalTables]
  have physical := assembled.trans sorted
  rw [reported] at physical
  change CellInput.mk (BottomReports.appendRows source.directory _) source.privateWires field.values =
    CellInput.mk (BottomReports.appendRows _ _) _ _
  rw [physical,header,restored]
  rfl

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointSparseWindow
section
/-! # Clock and sparse arguments at jointly reachable private-call boundaries -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM TeamContraction CompactMachine BorderVNP.Cube ScheduleClock
open TeamContraction.ProcessorSlots CellMacro.Generator BorderVNP.Cube.Tally
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3600

variable {R n w dim box lanes selectors symbols : ℕ}
    (id : TableEntry dim box lanes selectors symbols → ℕ) (U : Fin (R+1) → PinStart SparseExterior.driver n w)

local notation3 (prettyPrint := false) "mac(" u ")" => install SparseExterior.driver n (U u).routines
local notation "A" => signedInputs id (TeamRows.ownedGroups dim box lanes selectors symbols)
local notation "groups" => scheduleGroups dim (selectorWidth dim selectors lanes)

/-- The complete joint input before the private calls. The independent report choices
need not agree with the subtotals that will be checked later. -/
abbrev JointPrefix := (u : Fin (R+1)) → (U u).Prefix id

/-- Replay exactly the true seven stages on the original physical pin spelling. -/
noncomputable abbrev visits {u} (localRun : (U u).Prefix id) :=
  let pin := (U u).pins localRun.1
  (SignedPrep.visitsEquiv id (U u).pub mac(u) pin.val.2.1 pin.val.2.2).symm localRun.2

/-- The actual post-route argument run, retaining constant installation, owner guesses,
reports and the task publisher, at its original memory and event stream. -/
noncomputable abbrev afterRoute {u} (p : (U u).Prefix id) :=
  let v := visits id U p
  SignedPrep.inputVisitsEquiv id (U u).pub mac(u) (TeamRows.ownedGroups dim box lanes selectors symbols)
    v.routing.val.2.1 v.routing.val.2.2 ⟨v.constants,v.owned,v.controls,v.reports,v.arguments⟩

private theorem prep_ticks {u} (p : (U u).Prefix id) :
    traceCost p.2.val.1 = traceCost (visits id U p).profile.val.1 + traceCost (visits id U p).routing.val.1 +
      traceCost (afterRoute id U p).val.1 := by
  let v := visits id U p
  have h := SignedPrep.cost id (U u).pub mac(u) v
  change traceCost ((SignedPrep.visitsEquiv id (U u).pub mac(u) _ _)
    ((SignedPrep.visitsEquiv id (U u).pub mac(u) _ _).symm p.2)).val.1 = _ at h
  rw [Equiv.apply_symm_apply] at h
  refine h.trans ?_
  simp only [v,afterRoute,SignedPrep.inputVisitsEquiv_val,Transmission.cost_append,Nat.add_assoc]

private theorem prep_after {u} (p : (U u).Prefix id) : p.2.val.2 = (afterRoute id U p).val.2 := by
  have states := SignedPrep.visitsEquiv_outState id (U u).pub mac(u) (visits id U p)
  simpa only [afterRoute,SignedPrep.inputVisitsEquiv_val,visits,Equiv.apply_symm_apply] using states

/-- The memory immediately after the fragment producer and typed-task constructor,
prior to installing the supplementary descriptors and the compressed field. -/
noncomputable def sparseMemory {u} (p : (U u).Prefix id) : Memory w :=
  let v := visits id U p
  let parts := (argumentVisitsEquiv (U u).pub mac(u) v.reports.val.2.1 v.reports.val.2.2).symm v.arguments
  parts.2.1.val.2.2

/-- Logical cells and compressed payloads at the point where the real task builder
published its directory. The private driver restores the occupied spans on these
same bytes. -/
structure SparseSource {u} (p : (U u).Prefix id) where
  /-- Native published tasks, RLE pointers and compressed-cell image at this cut. -/
  source : SparseCallInput (U u).pub (sparseMemory id U p)
  /-- Logical cell and original packed-call clock attached to each occupied native row. -/
  arguments : SparseArgumentCells (pub := (U u).pub) (m := sparseMemory id U p) n source

/-- The immutable reference data for the other teams can be fixed once per exterior.
This extension always uses the given team's actual returning preparation. -/
noncomputable def reference (ok : jointSupport id U) {u} (p : (U u).Prefix id) : JointPrefix id U :=
  Function.update (fun t => (ok t).some) u p

theorem reference_self (ok : jointSupport id U) {u} (p : (U u).Prefix id) :
    reference id U ok p u = p := Function.update_self ..

/-- Reindex an observation on a joint run to a locally returning preparation
without requiring any bound, allocation or source on an unfinishable prefix. -/
noncomputable def onLocal {f : ∀ u, (U u).Prefix id → Sort*} (ok : jointSupport id U)
    (read : ∀ a : JointPrefix id U, ∀ u, f u (a u)) {u} (p : (U u).Prefix id) : f u p :=
  reference_self id U ok p ▸ read (reference id U ok p) u

local notation3 (prettyPrint := false) "logicalCells(" d ")" => fun i =>
  SparseExterior.logicalCell ((SparseSource.arguments d).placed i)
    ((SparseSource.arguments d).extra i) ((SparseSource.arguments d).field i)
local notation3 (prettyPrint := false) "packetBytes(" d ")" => fun i =>
  CellSparse.Packet.input ((logicalCells(d) i).directory) ((SparseSource.arguments d).placed i).privateWires
    ((SparseSource.arguments d).field i).bytes

variable (used : Fin (R+1) → ℕ) (c : PhaseCharges)

/-- The other teams can be kept at their own true pre-call states when a local private
return is inspected. The clock pays the receipt of the original profile, the complete
argument writer and the discovered private calls. The finishing and reader bounds
apply to all local returning suffixes, including a zero-valued residue entry. -/
structure JointClock : Prop where
  early : ∀ (a : JointPrefix id U) u, let v := visits id U (a u)
    used u+traceCost ((U u).pins (a u).1).val.1+traceCost v.profile.val.1+traceCost v.routing.val.1 ≤ c.core+c.before
  arguments : ∀ (a : JointPrefix id U) u, let input := afterRoute id U (a u)
    traceCost input.val.1+privateDirectoryTicks (U u).pub input.val.2.2 ≤ c.argumentsCalls
  finish : ∀ (a : JointPrefix id U) u, let p := (a u).2
    ∀ q : Returns callOwnedCells (U u).pub mac(u) p.val.2.1 p.val.2.2,
    ∀ z : Returns (finishExpansion signedOccurrences) (U u).pub mac(u) q.val.2.1 q.val.2.2,
      traceCost z.val.1 ≤ c.finish
  reader : ∀ (a : JointPrefix id U) u, let p := (a u).2
    ∀ q : Returns callOwnedCells (U u).pub mac(u) p.val.2.1 p.val.2.2,
    ∀ z : Returns (finishExpansion signedOccurrences) (U u).pub mac(u) q.val.2.1 q.val.2.2,
    ∀ v : Returns leadEntry (U u).pub mac(u) z.val.2.1 z.val.2.2, traceCost v.val.1 ≤ c.reader

/-- All genuine returning local continuations fit the physical residual clock on
this jointly supported exterior, including prefixes later rejected by a different team. -/
noncomputable def JointClock.window (ok : jointSupport id U) {limit : ℕ}
    (paid : c.core+c.before+c.argumentsCalls+c.finish+c.reader ≤ limit)
    (measured : JointClock id U used c) (u : Fin (R+1)) :
    SignedStageWindow id (U u).pub (U u).routines SparseExterior.driver n (U u).bank (U u).memory
      (U u).pins (used u) limit where
  tallyTicks := c.finish
  readerTicks := c.reader
  fitted b p := by
    let a : (U u).Prefix id := ⟨b,p⟩
    have front := measured.early (reference id U ok a) u
    have after := measured.arguments (reference id U ok a) u
    rw [reference_self] at front after
    dsimp only at front after
    have cp := prep_ticks id U a
    have mp := congrArg Prod.snd (prep_after id U a)
    change p.val.2.2 = (afterRoute id U a).val.2.2 at mp
    change traceCost p.val.1 = _ at cp
    change used u+traceCost ((U u).pins b).val.1+_+_ ≤ _ at front
    rw [cp,mp]
    omega
  tally b p := by
    let a : (U u).Prefix id := ⟨b,p⟩
    have cut := measured.finish (reference id U ok a) u
    rw [reference_self] at cut
    exact cut
  reader b x := by
    let e := expansionReturnEquiv (U u).pub mac(u) ((U u).pins b).val.2.1 ((U u).pins b).val.2.2
      epochPlacement groups A signedOccurrences
    obtain ⟨⟨p,q,z⟩,rfl⟩ := e.surjective x
    let a : (U u).Prefix id := ⟨b,p⟩
    have cut := measured.reader (reference id U ok a) u
    rw [reference_self] at cut
    exact cut q z

/-- A single complete public preparation at every other team suffices to identify this
team's physical compact call rows. Its positive continuation uses these actual bytes
and reconstructs their logical private cells at every returning pin and preparation. -/
theorem joint_sparse_continuation (ok : jointSupport id U) {limit : ℕ}
    (paid : c.core+c.before+c.argumentsCalls+c.finish+c.reader ≤ limit)
    (measured : JointClock id U used c)
    (source : ∀ a : JointPrefix id U, ∀ u, SparseSource id U (a u)) (u : Fin (R+1)) :
    ∃ C : PositiveContinuation id SparseExterior.driver n (U u).pub (U u).routines (U u).bank (U u).memory
      (U u).pins (used u) limit,
      ∀ b p, let data := onLocal id U ok source (u := u) ⟨b,p⟩
        (C.cells b p).cell = logicalCells(data) ∧ (C.cells b p).payload = packetBytes(data) := by
  let data (a : (U u).Prefix id) := onLocal id U ok source a
  have rows (a : (U u).Prefix id) := typedRows_on_arguments (visits id U a).arguments
    (SignedPrep.typedParts id (U u).pub mac(u) (visits id U a)).1 (data a).source (data a).arguments
  obtain ⟨C,h⟩ := exists_positive_continuation id (U u).pub (U u).routines SparseExterior.driver n
    (U u).bank (U u).memory (U u).pins (measured.window id U used c ok paid u) (fun b p => (rows ⟨b,p⟩).choose)
  exact ⟨C,fun b p => ⟨(h b p).1.trans (rows ⟨b,p⟩).choose_spec.1,(h b p).2.trans (rows ⟨b,p⟩).choose_spec.2⟩⟩

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointSparseReadback
section
/-! # Occupied signed inputs on every joint completion of the same local prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM TeamContraction CompactMachine CellDispatch BorderVNP.Cube ScheduleClock
open TeamContraction.ProcessorSlots CellMacro.Generator

variable {R n w dim box lanes selectors symbols : ℕ}
    (id : TableEntry dim box lanes selectors symbols → ℕ) (U : Fin (R+1) → PinStart SparseExterior.driver n w)

local notation3 (prettyPrint := false) "mac(" u ")" => install SparseExterior.driver n (U u).routines
variable {id U} in
/-- Signed input after expanding the actual sparse row at this global index. -/
noncomputable abbrev SparseSource.logicalAt {u} {p : (U u).Prefix id} (data : SparseSource id U p) (i : ℕ) :=
  SparseExterior.logicalCell (data.arguments.placed i) (data.arguments.extra i) (data.arguments.field i)

variable {id U} in
/-- Packed payload before expansion of the locally received sparse bank. -/
noncomputable abbrev SparseSource.bytesAt {u} {p : (U u).Prefix id} (data : SparseSource id U p) (i : ℕ) :=
  CellSparse.Packet.input (data.logicalAt i).directory (data.arguments.placed i).privateWires (data.arguments.field i).bytes

/-- Replay the actual argument and typed writers for this source all the
way to the local dispatch memory. -/
theorem SparseSource.generated {u} {p : (U u).Prefix id} (data : SparseSource id U p) :
    ∃ A : GeneratedCells SparseExterior.driver n (U u).pub p.2.val.2.2, A.cell=data.logicalAt ∧ A.payload=data.bytesAt := by
  let v := visits id U p
  let cut := SignedPrep.typedParts id (U u).pub mac(u) v
  obtain ⟨rows,read,wire⟩ := typedRows_on_arguments v.arguments cut.1 data.source data.arguments
  obtain ⟨A,ha,hp,_⟩ := signedPrep_generated id (U u).pub (U u).routines SparseExterior.driver n (U u).bank (U u).memory
    (U u).pins p.1 p.2 rows
  exact ⟨A,ha.trans read,hp.trans wire⟩

/-- Any two honest argument receipts at the same reached preparation
agree on every cell executed by its team. -/
theorem SparseSource.same_owned {u} {p : (U u).Prefix id} (d e : SparseSource id U p) (i : ℕ)
    (fit : i<(Frame.ofMemory (U u).pub p.2.val.2.2).count)
    (mine : readings p.2.val.2.2 ((Frame.ofMemory (U u).pub p.2.val.2.2).address i)=
      (Frame.ofMemory (U u).pub p.2.val.2.2).team) : d.logicalAt i=e.logicalAt i := by
  obtain ⟨A,ha,hp⟩ := d.generated id U
  obtain ⟨B,hb,hq⟩ := e.generated id U
  have eq := SparseExterior.owned_input_unique A B i fit mine (congrFun hp i) (congrFun hq i)
    (congrFun ha i) (congrFun hb i)
  exact (congrFun ha i).symm.trans (eq.trans (congrFun hb i))

variable (used : Fin (R+1) → ℕ) (c : PhaseCharges)

/-- One continuation implements the reached sparse cell on *every* joint
input, even though the scalar clock certificate for each local prefix was
obtained with one chosen completion on the other teams. -/
theorem joint_sparse_continuation_on_inputs (ok : jointSupport id U) {limit : ℕ}
    (paid : c.core+c.before+c.argumentsCalls+c.finish+c.reader ≤ limit)
    (measured : JointClock id U used c) (source : ∀ a : JointPrefix id U, ∀ u, SparseSource id U (a u))
    (u : Fin (R+1)) :
    ∃ C : PositiveContinuation id SparseExterior.driver n (U u).pub (U u).routines (U u).bank (U u).memory
      (U u).pins (used u) limit, ∀ a : JointPrefix id U, let f := Frame.ofMemory (U u).pub (a u).2.val.2.2
        ∀ i < f.count, readings (a u).2.val.2.2 (f.address i)=f.team →
          (C.cells (a u).1 (a u).2).cell i= (source a u).logicalAt i := by
  obtain ⟨C,read⟩ := joint_sparse_continuation id U used c ok paid measured source u
  refine ⟨C,?_⟩
  intro a f i hi here
  let d := onLocal id U ok source (a u)
  have native := congrFun (read (a u).1 (a u).2).1 i
  exact native.trans (SparseSource.same_owned id U d (source a u) i hi here)

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI
end
