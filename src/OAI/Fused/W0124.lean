-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0050
import OAI.Fused.B0346
import OAI.Fused.W0009
import OAI.Fused.W0112
import OAI.Fused.B0256
import OAI.Computability.BorderVNP.PackedHistorySewnTagModels
import OAI.Fused.W0066
import OAI.Fused.W0115
import OAI.Fused.W0073
import OAI.Fused.W0121
import OAI.Fused.W0091
import OAI.Fused.W0065
import OAI.Fused.W0057
import OAI.Fused.W0071
import OAI.Fused.W0080
import OAI.Fused.W0084
import OAI.Fused.W0098
import OAI.Computability.BorderVNP.PackedHistoryNormalizedGridBirth
import OAI.Fused.W0011
import OAI.Fused.W0020
import OAI.Fused.W0109p1
import OAI.Fused.W0099
import OAI.Fused.W0114
import OAI.Fused.W0106

-- SOURCE OAI.Computability.BorderVNP.FiniteCandidateSewnRows
section
/-! # Actual sparse row names and exterior lane reads of a finite candidate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch FiniteDiagonal
open Inherited
open scoped BigOperators Classical BorderVNP.Epoch.Cube

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
universe u

variable {D m start T : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r t pins link inner n copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {deep : S.floor+1+S.drop*T ≤ start} (count : (fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (GridHosts.tileCount axes gridDepth))
      (fun _ => copies*GridHosts.inputBlockWidth r n axes gridDepth) shape W j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : Admissible good 0)
    (volume : ℕ)
    (installed : bottom.val.pack.layout = (FinitePrewire.fieldGrid G axes gridDepth order position volume).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)


/-- The rectangle of four potential exterior intervals per original team and tile. -/
noncomputable abbrev fieldSewParams : FieldExport.Params :=
  ⟨R,r,G.program.length+t,link,GridHosts.inputBlockWidth r n axes gridDepth,GridHosts.tileCount axes gridDepth⟩

local notation "params" => fieldSewParams G axes gridDepth
local notation "groups" => (fan S)^T
local notation "tiles" => GridHosts.tileCount axes gridDepth
local notation "block" => GridHosts.inputBlockWidth r n axes gridDepth
local notation "state" q => Subtype.val (ProfileSum.term (packHistory bottom (Machine.epoch M) T) q)
local notation "network" q => Pack.layout (flattenPack T (EnrichedOuter.State.pack (state q)))
local notation "sewn" q => fieldSewnLayout G axes gridDepth order position count M bottom volume installed q
local notation "hosts" q => fieldBlockHosts G axes gridDepth order position count M bottom volume installed q

/-- The physical retained sites keep their names, the old cables keep their
stored IDs, and the new cables occupy exactly their live four-slot ordinals. -/
noncomputable def fieldSewnRows (hp : (params).Valid) (q : (packHistory bottom M.epoch T).Index) :
    Rows ⟨(shape T).sites,(shape T).edges+(params).slots⟩ (sewn q) :=
  ⟨(state q).rows.site,FieldExport.mergedEdges params hp (state q).rows.edge⟩

/-- Read an old local incidence lane by its exact source ordinal after
sewing. A vacant old grid lane has no source and reads zero. -/
noncomputable def fieldSewnRead (hp : (params).Valid) (q : (packHistory bottom M.epoch T).Index) (v : (network q).Site) :
    Fin (incoming (network q) v) → Option (Fin (incoming (sewn q) v)) :=
  let h := hosts q
  let room := GridHosts.gridRoom G (show 0 < tiles from Fintype.card_pos)
  let lane := GridHosts.groupedLane G tiles Fintype.card_pos groups copies count
  SewnField.sewnRead (network q) lane h.bundle (fun _ : FreeBlock R tiles => block) (freeLane hp.block room)
    h.groupOwner (h.groupAligned hp.block room) (state q).rows.edge (SelectedSchedule.fieldIncomingPorts S tiles T)
    (fieldSewnRows G axes gridDepth order position count M bottom volume installed hp q).edge finProdFinEquiv.toEmbedding v

/-- The restored old local word and the actual sewn scalar table use the
same sources at each site. All slots are interpreted in their true physical
directories, including loops, unoccupied old lanes and padded intervals. -/
theorem fieldSewnRead_table (hp : (params).Valid) (q : (packHistory bottom M.epoch T).Index) (v : (network q).Site)
    (z : ∀ a : Incident (sewn q) v, Fin ((sewn q).width a.val) → Bool)
    (x : ∀ _ : Attached (sewn q) v, Fin block → Bool) :
    let rows := fieldSewnRows G axes gridDepth order position count M bottom volume installed hp q
    let read := fieldSewnRead G axes gridDepth order position count M bottom volume installed hp q v
    ∃ (oldZ : ∀ a : Incident (network q) v, Fin ((network q).width a.val) → Bool)
      (oldX : ∀ _ : Attached (network q) v, Fin (copies*block) → Bool),
      (∀ k, (read k).elim false (inputWords (sewn q) rows.edge finProdFinEquiv.toEmbedding v z x) =
        inputWords (network q) (state q).rows.edge (SelectedSchedule.fieldIncomingPorts S tiles T) v oldZ oldX k) ∧
      sewnFieldTable G axes gridDepth order position count M bottom volume installed hp.block q v z x =
        (flattenPack T (state q).pack).table v oldZ oldX := by
  let h := hosts q
  let room := GridHosts.gridRoom G (show 0 < tiles from Fintype.card_pos)
  let lane := GridHosts.groupedLane G tiles Fintype.card_pos groups copies count
  let rows := fieldSewnRows G axes gridDepth order position count M bottom volume installed hp q
  have same := SewnField.sewnRead_table (network q) lane h.bundle (fun _ : FreeBlock R tiles => block)
    (freeLane hp.block room) h.groupOwner (h.groupAligned hp.block room) (state q).rows.edge
    (SelectedSchedule.fieldIncomingPorts S tiles T) rows.edge finProdFinEquiv.toEmbedding (flattenPack T (state q).pack).table v z x
  exact ⟨_,_,same⟩

/-- Reinterpreting the finite candidate's real input lanes and partner
intervals preserves each scalar occurrence bound at its original vertex. -/
theorem fieldSewn_payloadBound {Owner Param Gadget : Type} [Fintype Owner] [Fintype Param] {exp : ℕ}
    (q : (packHistory bottom M.epoch T).Index) (hg : 0 < block)
    (tag : Tracked Owner Param Gadget exp (network q)) (payload : (network q).Site → ℕ)
    (old : PayloadBound tag.tags payload) :
    let lane := GridHosts.groupedLane G tiles Fintype.card_pos groups copies count
    PayloadBound ((hosts q).grouped hg (GridHosts.gridRoom G Fintype.card_pos)
      (FineView.tracked (network q) lane tag)).tags payload :=
  fun v _ _ g => old v _ _ g

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEnrichedSewnTagModels
section
/-! # The actual signed private programs at the exterior-sewn grid

The old edge names occupy the first directory segment. Each new partner
interval uses its four-slot ordinal, and each grouped literal or pin lane
uses the team-major free-port order. The complete signed tags at each
retained host are read from its birth program on the restored old input.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch Inherited
open scoped BigOperators Classical BorderVNP.Epoch.Cube

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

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

local notation "tiles" => GridHosts.tileCount axes gridDepth
local notation "block" => GridHosts.inputBlockWidth r n axes gridDepth
local notation "params" => fieldSewParams G axes gridDepth
local notation "state" q => Subtype.val (ProfileSum.term (packHistory bottom (Machine.epoch M) T) q)
local notation "network" q => Pack.layout (flattenPack T (EnrichedOuter.State.pack (state q)))
local notation "hosts" q => enrichedBlockHosts G axes gridDepth order position count M bottom installed q
local notation "sewn" q => enrichedSewnLayout G axes gridDepth order position count M bottom installed q

variable {np : ℕ} (oldPort : (Fin ((fan S)^T) × Fin (GridHosts.tileCount axes gridDepth)) ↪ Fin np)
variable (hp : (fieldSewParams G axes gridDepth).Valid) (q : (packHistory bottom M.epoch T).Index)
variable (progs : Site.Programs (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout)

/-- The retained program on each actual sewn host. Its last stage uses the
native old-edge, new-wire and grouped free-port directories. -/
noncomputable def enrichedSewnPrograms : Site.Programs (sewn q) :=
  let h := hosts q
  let room := GridHosts.gridRoom G (show 0 < tiles from Fintype.card_pos)
  let lane := GridHosts.groupedLane G tiles Fintype.card_pos ((fan S)^T) copies count
  SewnField.sewnPrograms (network q) lane h.bundle (fun _ : FreeBlock R tiles => block)
    (freeLane hp.block room) h.groupOwner (h.groupAligned hp.block room) (state q).rows.edge oldPort
    (FieldExport.mergedEdges params hp (state q).rows.edge) finProdFinEquiv.toEmbedding progs

variable {Team Param Gadget Hidden : Type} [Fintype Team] [Fintype Param] {exp : ℕ}
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (base : Hidden → Tracked Team Param Gadget exp bottom.val.pack.layout)

/-- Enumerate the nested original team owners of the tagged terminal. -/
noncomputable local instance teamFinite {j : ℕ} : Fintype (Port (fan S) Team j) := Replay.batchFinite (fan S) Team j

/-- For every local assignment of a sewn site, including assignments on cut
cables, the tagged entry has its true ordered observation fiber and scalar
counts at that site's unchanged birth predicate. -/
theorem enrichedSewnTagModels (z : Fin ((fan S)^T) → Hidden) (number : Gadget ↪ ℕ)
    (pred : (network q).Site → (ℕ → Bool) → Prop)
    (model : Site.Programs.TagModels (network q) (state q).rows.edge oldPort progs
      (EnrichedOuterReplay.terminal M y hy pos bottom base q z).flat.tags number pred) :
    Site.Programs.TagModels (sewn q) (FieldExport.mergedEdges params hp (state q).rows.edge)
      finProdFinEquiv.toEmbedding
      (enrichedSewnPrograms G axes gridDepth order position count M bottom installed oldPort hp q progs)
      (enrichedSewnTerm G axes gridDepth order position count M bottom installed y hy pos base hp.block q z).tags
      number pred := by
  let h := hosts q
  let room := GridHosts.gridRoom G (show 0 < tiles from Fintype.card_pos)
  let lane := GridHosts.groupedLane G tiles Fintype.card_pos ((fan S)^T) copies count
  exact SewnField.sewnTagModels (network q) lane h.bundle (fun _ : FreeBlock R tiles => block)
    (freeLane hp.block room) h.groupOwner (h.groupAligned hp.block room) (state q).rows.edge oldPort
    (FieldExport.mergedEdges params hp (state q).rows.edge) finProdFinEquiv.toEmbedding progs _ number pred model

/-- Each unary power position keeps its owner. At every independent local
assignment the old and sewn host read the same full entry and the same
selected powers, on the incidence vector reconstructed in native row order. -/
theorem enrichedSewn_hostReads (z : Fin ((fan S)^T) → Hidden) :
    let old := (EnrichedOuterReplay.terminal M y hy pos bottom base q z).flat
    let final := enrichedSewnTerm G axes gridDepth order position count M bottom installed y hy pos base hp.block q z
    let h := hosts q
    let room := GridHosts.gridRoom G (show 0 < tiles from Fintype.card_pos)
    let lane := GridHosts.groupedLane G tiles Fintype.card_pos ((fan S)^T) copies count
    let edge := FieldExport.mergedEdges params hp (state q).rows.edge
    let read := SewnField.sewnRead (network q) lane h.bundle (fun _ : FreeBlock R tiles => block)
      (freeLane hp.block room) h.groupOwner (h.groupAligned hp.block room) (state q).rows.edge oldPort
      edge finProdFinEquiv.toEmbedding
    final.words.site = old.words.site ∧ ∀ v wire port, ∃ oldWire oldInput,
      (∀ k, (read v k).elim false (inputWords (sewn q) edge finProdFinEquiv.toEmbedding v wire port) =
        inputWords (network q) (state q).rows.edge oldPort v oldWire oldInput k) ∧
      final.tags v wire port = old.tags v oldWire oldInput ∧
      final.words.selected v wire port = old.words.selected v oldWire oldInput := by
  intro old final h room lane edge read
  refine ⟨rfl,fun v wire port => ?_⟩
  obtain ⟨inputs,tags⟩ := SewnField.sewnRead_table (network q) lane h.bundle (fun _ : FreeBlock R tiles => block)
    (freeLane hp.block room) h.groupOwner (h.groupAligned hp.block room) (state q).rows.edge oldPort
    edge finProdFinEquiv.toEmbedding old.tags v wire port
  exact ⟨_,_,inputs,tags,rfl⟩

attribute [-instance] teamFinite
attribute [local instance] BorderVNP.Epoch.Round.portFintype

/-- From the birth programs on the original grid, the entire attained
history and the exterior sewing preserve their independently chosen work
at the real physical host of each leaf. -/
theorem terminalSewnTagModels (rows : ∀ j hj, (M j hj).F.SiteRows) {capacity : ℕ → ℕ}
    (ports : ∀ j, Port (fan S) (Fin tiles) j ↪ Fin (capacity j))
    (layout : ∀ j hj, (M j hj).FieldRows (rows j hj) (ports j) (ports (j+1)))
    (number : Gadget ↪ ℕ) (seedPrograms : Site.Programs bottom.val.pack.layout)
    (condition : Hidden → bottom.val.pack.layout.Site → (ℕ → Bool) → Prop)
    (seed : ∀ h, Site.Programs.TagModels bottom.val.pack.layout bottom.val.rows.edge (ports 0)
      seedPrograms (base h).tags number (condition h)) (z : Fin ((fan S)^T) → Hidden) :
    Site.Programs.TagModels (sewn q) (FieldExport.mergedEdges params hp (state q).rows.edge)
      finProdFinEquiv.toEmbedding
      (enrichedSewnPrograms G axes gridDepth order position count M bottom installed (Flat.portRows T (ports T)) hp q
        (M.terminalPrivatePrograms rows (number ∘ pos) bottom seedPrograms q))
      (@Tracked.tags _ _ _ (Port (fan S) Team T) Param Gadget (Replay.batchFinite (fan S) Team T) inferInstance exp _
        (enrichedSewnTerm G axes gridDepth order position count M bottom installed y hy pos base hp.block q z))
      number (Site.Programs.carryPred (enrichedOuterHosts M bottom q).site (fun v => condition (z v.1) v.2)) := by
  apply enrichedSewnTagModels
  exact M.terminalPrivatePrograms_tagModels rows ports layout y hy pos number bottom seedPrograms base condition seed q z

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedSewnGuards
section
/-! # Private guard invariants on the physically initialized signed grid -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Cover Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Packing Packing.DeckGrid Packing.PhysicalEpochs
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction GridPlacement Shortening.PreparedBins
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar Inherited BottomGridBank BottomReports DeckGrid.WiredWitness
open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 2400000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {R r t pins link inner n g d : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {key : Fin g}
    {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np) (copies : ℕ)

/-- Use the routed grid's equality instance in the signed seed incidence directory. -/
noncomputable local instance guardFieldDeckEq {q l : ℕ} : DecidableEq (Fin q → Deck (l+2)) := Classical.decEq _

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local notation "degree" => Fintype.card (Direction axes)
local notation "K₀" => seedBoxCapacity n r axes d degree
local notation "channels" => Shortening.PublicCapacity.Rows.edge (groupedGridRows G axes d order position copies)
local notation "groups" => Equiv.toEmbedding (Equiv.refl (Fin tiles))
local notation "L₀" => seedBundle G axes d order position copies

variable {w : ℕ} (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (words : Pins S (d+1) (SelectedSchedule.boundary S (d+1)) w 0 → Bool)
local notation "state₀" => seedState S G d order position copies table words

/-- The actual private verifier banks meet the guard hypotheses at every bottom
site in the selected machine's finite enumeration. -/
theorem wiredSeedStatePrograms_guards (U : ℕ) (v : (state₀).pack.layout.Site) :
    let src := wiredSeedStatePrograms S W position tag siteID edgeID portID copies table words v
    src.birth.Local ∧ src.birth.RelativeBoxes ∧
      src.program.CompilerFields e (max (tableLimit e) (max 8 K₀)) U ∧ src.program.SignFree := by
  intro src
  have bottom := W.seedBorn_guard position tag siteID edgeID portID channels groups v copies
  exact ⟨bottom.1,bottom.2,
    W.seedBorn_compilerFields position tag siteID edgeID portID channels groups v e copies _ U
      ((le_max_left ..).trans (le_max_right ..)) ((le_max_right ..).trans (le_max_right ..)),
    W.seedBorn_signFree position tag siteID edgeID portID channels groups v copies⟩

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.ExternalSew
open TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter Boundary GridHosts
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r t pins link inner n g d copies T w : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {key : Fin g}
    {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (pos : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order pos copies).Tables K)
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ d+1}
    (C : Compiled (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) =>
      copies*inputBlockWidth r n (Fintype.card (Cube D)) d) deep budget cap w)
    (words : Pins S (d+1) (boundary S (d+1)) w 0 → Bool)
    (good : Good budget 0 (seedState S G d order pos copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    {nc : ℕ} (ids : Fin (tileCount (Fintype.card (Cube D)) d) ↪ Fin nc)
    (number : e.Entry → ℕ)
    (real : Wiring R r t pins link inner n Edge)
    (count : (fan S)^T*copies = R+1)
    (hp : (fieldSewParams real (Fintype.card (Cube D)) d).Valid)
local notation "axes" => Fintype.card (Cube D)
local notation "adm" => Good (S := S) (start := d+1) (P := Fin (tileCount axes d))
  (bits := fun _ => copies*inputBlockWidth r n axes d) (shape := boundary S (d+1)) (w := w) budget
local notation "leaf" => (Subtype.mk (seedState S G d order pos copies table words) good : Admissible adm 0)
local notation "src" => wiredSeedStatePrograms S W pos tag sites edges ports copies table words
local notation "dir" => C.privateSiteRows ids seeds
local notation "lastPorts" => Flat.portRows T (privatePorts S ids T)

variable (placed : (seedState S G d order pos copies table words).pack.layout =
      (wiredGrid real (Fintype.card (Cube D)) d order pos).groupedRepeat
        (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) => inputBlockWidth r n (Fintype.card (Cube D)) d) order copies)

/-- Every field of the true stored-program compiler has its original relative
address and global scalar bounds after exterior sewing. The same scalar bound
can be used for all teams and all vertices of the public execution. -/
theorem signedSewn_compilerFields (U : ℕ) (fits : ∀ z, number z ≤ U)
    (q : (packHistory (Subtype.mk (seedState S G d order pos copies table words) good) C.machine.epoch T).Index) (v : (enrichedSewnLayout real axes d order pos count C.machine leaf placed q).Site) :
    let L := enrichedSewnPrograms real axes d order pos count C.machine leaf placed lastPorts hp q
      (C.machine.terminalPrivatePrograms dir number leaf src q) v
    L.program.CompilerFields e
      (max (tableLimit e) (max 8 (seedBoxCapacity n r axes d (Fintype.card (Direction axes))))) U := by
  have initial := wiredSeedStatePrograms_guards S W pos tag sites edges ports copies table words U
  have bound := C.machine.historyPrivatePrograms_compilerFields dir number leaf src (le_max_left ..) fits
    (fun u => (initial u).2.2.1) T le_rfl q v
  exact SewnField.stage_compilerFields e _ _ _ _ _ bound

/-- At each genuine sewn vertex the native guard reads its finite bank with
the original relative box addresses. Copy/zero wiring preserves the positive
sign and the stored private width and row format. -/
theorem signedSewn_wellFormed (q : (packHistory (Subtype.mk (seedState S G d order pos copies table words) good) C.machine.epoch T).Index)
    (v : (enrichedSewnLayout real axes d order pos count C.machine leaf placed q).Site) :
    let L := enrichedSewnPrograms real axes d order pos count C.machine leaf placed lastPorts hp q
      (C.machine.terminalPrivatePrograms dir number leaf src q) v
    L.birth.Local ∧ L.program.Schema ∧ L.program.RelativeBoxes ∧ L.program.SignFree := by
  let U := Finset.univ.sup number
  have fits (z) : number z ≤ U := Finset.le_sup (Finset.mem_univ z)
  let site := C.machine.terminal_sewn_guard dir number leaf src q (le_max_left ..) fits
    (wiredSeedStatePrograms_guards S W pos tag sites edges ports copies table words U) v
  exact site _ _

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedSewnMarkedWords
section
/-! # Marked numeric operands in the signed private program arriving at each cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew Diagonal.CellEntries
open scoped Classical

variable {D ae ap be bp : ℕ} {A P U Free Cable : Type}
    [Fintype A] [Fintype P] [Fintype U] [Fintype Cable]
    {width : A → ℕ} (N : Network D A width) (lane : P ↪ Σ a, Fin (width a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = B.layout.attach f)
    (oldEdge : N.Edge ↪ Fin ae) (oldPort : A ↪ Fin ap)
    (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp) (progs : Site.Programs N)

local notation "out" => Network.packExternal (Bundle.layout B) gw owner
local notation "read₀" => sewnRead N lane B gw freeLane owner aligned oldEdge oldPort edge port

/-- Old numeric operands keep their values. Each added interval refers to
an address bounded by the new physical site's extent. -/
theorem sewnPrograms_marked (v : N.Site) (bound : ℕ) (old : (progs v).program.ScalarBound bound) :
    let pr := sewnPrograms N lane B gw freeLane owner aligned oldEdge oldPort edge port progs v
    pr.program.ScalarBound (max bound (max 1 pr.program.size)) := by
  let read := read₀ v ∘ Fin.cast (progs v).size
  exact stage_scalarBound (progs v).program old (intervals read) read (intervals_cover read)

end Packing.SewnField

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.ExternalSew
open TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter Boundary GridHosts
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r t pins link inner n g d copies T w : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {key : Fin g}
    {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (pos : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order pos copies).Tables K)
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ d+1}
    (C : Compiled (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) =>
      copies*inputBlockWidth r n (Fintype.card (Cube D)) d) deep budget cap w)
    (words : Pins S (d+1) (boundary S (d+1)) w 0 → Bool)
    (good : Good budget 0 (seedState S G d order pos copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    {nc : ℕ} (ids : Fin (tileCount (Fintype.card (Cube D)) d) ↪ Fin nc)
    (number : e.Entry → ℕ)
    (real : Wiring R r t pins link inner n Edge)
    (count : (fan S)^T*copies = R+1)
    (hp : (fieldSewParams real (Fintype.card (Cube D)) d).Valid)
local notation "axes" => Fintype.card (Cube D)
local notation "adm" => Good (S := S) (start := d+1) (P := Fin (tileCount axes d))
  (bits := fun _ => copies*inputBlockWidth r n axes d) (shape := boundary S (d+1)) (w := w) budget
local notation "leaf" => (Subtype.mk (seedState S G d order pos copies table words) good : Admissible adm 0)
local notation "src" => wiredSeedStatePrograms S W pos tag sites edges ports copies table words
local notation "dir" => C.privateSiteRows ids seeds
local notation "lastPorts" => Flat.portRows T (privatePorts S ids T)

variable (placed : (seedState S G d order pos copies table words).pack.layout =
      (wiredGrid real (Fintype.card (Cube D)) d order pos).groupedRepeat
        (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) => inputBlockWidth r n (Fintype.card (Cube D)) d) order copies)

/-- The marked coordinates of every actual staged descriptor are bounded by the
propagated bank mass and the local sewn extent. The original fields are those
of the same physical seed replayed by the fixed selected machine. -/
theorem signedSewn_markedWords (hm : 0 < m) (mass : ℕ) (seed : SiteCap (seedState S G d order pos copies table words).route (wiredSeedStatePrograms S W pos tag sites edges ports copies table words).bankFields true mass)
    (q : (packHistory (Subtype.mk (seedState S G d order pos copies table words) good) C.machine.epoch T).Index) (v : ((packHistory leaf C.machine.epoch T).term q).val.pack.layout.Site) :
    let degree := Fintype.card (Direction axes)
    let cap₀ := seedBoxCapacity n r axes d degree
    let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    let bound := max (max 2 (max copies cap₀)) (coeff*(S.publicProgramFactor^T*mass+1))
    let pr := enrichedSewnPrograms real axes d order pos count C.machine leaf placed lastPorts hp q
      (C.machine.terminalPrivatePrograms dir number leaf src q) v
    pr.program.ScalarBound (max bound (max 1 pr.program.size)) := by
  intro degree cap₀ coeff bound pr
  have start := (wiredSeedStatePrograms_bounds S W pos tag sites edges ports copies table words 0).2.2
  have old := C.terminalPrivatePrograms_localScalars_of_extent ids seeds number leaf src hm mass (max 2 (max copies cap₀))
    seed start q v
  let state := ((packHistory leaf C.machine.epoch T).term q).val
  let network := (flattenPack T state.pack).layout
  let h := enrichedBlockHosts real axes d order pos count C.machine leaf placed q
  let tiles := tileCount axes d
  let block := inputBlockWidth r n axes d
  let room := gridRoom real (show 0<tiles from Fintype.card_pos)
  let lane := groupedLane real tiles Fintype.card_pos ((fan S)^T) copies count
  exact SewnField.sewnPrograms_marked network lane h.bundle (fun _ : FreeBlock R tiles => block)
    (freeLane hp.block room) h.groupOwner (h.groupAligned hp.block room) state.rows.edge lastPorts
    (FieldExport.mergedEdges (fieldSewParams real axes d) hp state.rows.edge) finProdFinEquiv.toEmbedding
    (C.machine.terminalPrivatePrograms dir number leaf src q) v bound old

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedSewnRetainedBirths
section
/-! # The original wired seed births retained by the selected sewn report program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.ExternalSew
open TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter Boundary GridHosts
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r t pins link inner n g d copies T w : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {key : Fin g}
    {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (pos : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order pos copies).Tables K)
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ d+1}
    (C : Compiled (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) =>
      copies*inputBlockWidth r n (Fintype.card (Cube D)) d) deep budget cap w)
    (words : Pins S (d+1) (boundary S (d+1)) w 0 → Bool)
    (good : Good budget 0 (seedState S G d order pos copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    {nc : ℕ} (ids : Fin (tileCount (Fintype.card (Cube D)) d) ↪ Fin nc)
    (number : e.Entry → ℕ)
    (real : Wiring R r t pins link inner n Edge)
    (count : (fan S)^T*copies = R+1)
    (hp : (fieldSewParams real (Fintype.card (Cube D)) d).Valid)
local notation "axes" => Fintype.card (Cube D)
local notation "adm" => Good (S := S) (start := d+1) (P := Fin (tileCount axes d))
  (bits := fun _ => copies*inputBlockWidth r n axes d) (shape := boundary S (d+1)) (w := w) budget
local notation "leaf" => (Subtype.mk (seedState S G d order pos copies table words) good : Admissible adm 0)
local notation "src" => wiredSeedStatePrograms S W pos tag sites edges ports copies table words
local notation "dir" => C.privateSiteRows ids seeds
local notation "lastPorts" => Flat.portRows T (privatePorts S ids T)

variable (placed : (seedState S G d order pos copies table words).pack.layout =
      (wiredGrid real (Fintype.card (Cube D)) d order pos).groupedRepeat
        (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) => inputBlockWidth r n (Fintype.card (Cube D)) d) order copies)

open Packing.BottomReports Packing.CellAddresses Diagonal.ExternalSew.RowTrace

variable (q : (packHistory (Subtype.mk (seedState S G d order pos copies table words) good) C.machine.epoch T).Index)
local notation3 (prettyPrint := false) "net" => enrichedSewnLayout real axes d order pos count C.machine leaf placed q
local notation3 (prettyPrint := false) "st" => enrichedSewnPrograms real axes d order pos count C.machine leaf placed lastPorts hp q
  (C.machine.terminalPrivatePrograms dir number leaf src q)
local notation3 (prettyPrint := false) "chan" => (groupedGridRows G axes d order pos copies).edge
local notation3 (prettyPrint := false) "grp" => (Equiv.refl (Fin (tileCount axes d))).toEmbedding
local notation3 (prettyPrint := false) "original" => ((Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2))).symm.toEmbedding.trans
  (enrichedOuterHosts C.machine leaf q).site)
variable {J : Type} (index : J ↪ Fin ((fan S)^T) × (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (cell : ((packHistory (Subtype.mk (seedState S G d order pos copies table words) good) C.machine.epoch T).term q).val.pack.layout.Site → ℕ)
    {ns₁ : ℕ} (siteID : ((packHistory (Subtype.mk (seedState S G d order pos copies table words) good) C.machine.epoch T).term q).val.pack.layout.Site ↪ Fin ns₁)
    (slot base : J → ℕ)
local notation3 (prettyPrint := false) "roster" => index.trans original
local notation3 (prettyPrint := false) "bodies" => fun j =>
  W.seedCoreBundle pos tag sites edges ports (index j).2 (slot j) (base j) copies

/-- Each row in the source roster is the retained actual verifier birth at
its selected sewn host. The supplied offset is its public site-base read
from the very same program bank. -/
theorem signedSewn_retainedBirths
    (address : ∀ j, base j=siteBase net cell (cell (roster j)) siteID (fun v => (st v).program.size) ⟨roster j,rfl⟩) :
    RetainedBirths net cell (fun v => (st v).program) siteID roster bodies := by
  intro j
  let target := st (roster j)
  let tile := (index j).2
  have saved : target.birth = (src tile).birth :=
    C.machine.terminalPrivatePrograms_birth dir number leaf src q (index j).1 tile
  let born := W.seedBorn pos tag sites edges ports chan grp tile copies
  have start : (src tile).birth = born := rfl
  have trueBirth := DeckGrid.WiredWitness.seedCoreBundle_birth (R:=R) (r:=r) (t:=t) (pins:=pins) (link:=link) (inner:=inner)
    (n:=n) (g:=g) (Edge:=Edge) (G:=G) (d:=len) (D:=D) (q:=axes) (depth:=d) (order:=order) (state:=key)
    W pos tag sites edges ports chan grp tile (slot j) (base j) copies
  refine ⟨address j,born,trueBirth,?_⟩
  exact ⟨(saved.trans start) ▸ target.retention⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSewnBirthInputs
section
/-! # The old native checker input on one exterior-sewn routed host

The last private stage forces every old incidence lane to its new cable or
free position, or to zero. Its ordered physical birth vector agrees with
the same reconstructed terminal input used to evaluate the original power slot.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Packing Inherited Diagonal.CellEntries BorderVNP.Cube BorderVNP.Cube.Physical
open private extendWires from OAI.Computability.BorderVNP.PackedInheritedRoundValue
open scoped Classical

variable {D n d blocks b h K s : ℕ} {A Cell : Type} [DecidableEq Cell] {bits : A → ℕ}
    (N : Network D A bits) {cell : N.Site → Cell} (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (a : Physical.Path N cell n d blocks b h K s) (bank : Ports bits) (v : N.Site)

/-- Keep this site's actual routed cable endpoints and the complete supplied
free bank. All extensions away from the site are immaterial to its checker. -/
noncomputable def atPathHost : PowerInput N :=
  ⟨extendWires N v (pathEdges slot a v),bank⟩

/-- Restricting the path-host input to its incidence cables recovers each original
path half-edge bit, including at loops. -/
theorem atPathHost_edges (e : Incident N v) :
    (atPathHost N slot a bank v).edges e.val = pathEdges slot a v e := by
  funext j
  simp only [atPathHost,extendWires,dite_eq_left e.property]

end Diagonal.ExternalSew

namespace Packing.SewnField

open Crossing Inherited Inherited.Site.Lineage Inherited.Site.Programs
open Diagonal.ExternalSew Diagonal.CellEntries BorderVNP.Cube BorderVNP.Cube.Physical
open scoped Classical
set_option maxHeartbeats 1800000

variable {D ae ap be bp n d blocks b h K s : ℕ} {A P U Free Cable Cell : Type}
    [Fintype A] [Fintype P] [Fintype U] [Fintype Cable] [DecidableEq Cell]
    {bits : A → ℕ} (N : Network D A bits) (lane : P ↪ Σ a, Fin (bits a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = B.layout.attach f)
    (oldEdge : N.Edge ↪ Fin ae) (oldPort : A ↪ Fin ap)
    (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp) (progs : Site.Programs N)
    {cell : N.Site → Cell}

local notation "out" => Network.packExternal (Bundle.layout B) gw owner

/-- The actual zero/copy interval stage restores the original native birth
word, even on a cube path whose two halves of a cut cable disagree. -/
theorem sewnPath_birthInput (slot : LiveBit out cell ↪ Slot n d blocks (h*b))
    (a : Physical.Path out cell n d blocks b h K s) (bank : Ports gw) (v : N.Site) :
    birthInput out edge port v (sewnPrograms N lane B gw freeLane owner aligned oldEdge oldPort edge port progs v)
      (atPathHost out slot a bank v) =
      birthInput N oldEdge oldPort v (progs v) (sewnPathPowerInput N lane B gw freeLane owner slot a bank v) := by
  let w := atPathHost out slot a bank v
  let field : N.Tables (ℕ → Bool) := fun u z x =>
    extendWork ((progs u).retention.readInput (inputWords N oldEdge oldPort u z x ∘ Fin.cast (progs u).size))
  obtain ⟨physical,table⟩ := sewnRead_table N lane B gw freeLane owner aligned oldEdge oldPort edge port field v
    (fun i => w.edges i.val) (fun p => bank p.val)
  have old := B.read (FineView.tables N lane field) w.edges (Network.readExternal gw freeLane bank) v
  exact (congrArg (fun bits => extendWork ((progs v).retention.readInput bits))
    (funext fun j => physical (Fin.cast (progs v).size j))).trans (table.symm.trans old)

end Packing.SewnField

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch Inherited
open scoped BigOperators Classical BorderVNP.Epoch.Cube

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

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


open BorderVNP.Cube BorderVNP.Cube.Physical Inherited.Site.Lineage Epoch.Round
attribute [local instance] portFintype

variable (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)
    (seed : Site.Programs bottom.val.pack.layout) {np : ℕ}
    (ports : Port (fan S) (Fin (GridHosts.tileCount axes gridDepth)) T ↪ Fin np)
    (hp : (fieldSewParams G axes gridDepth).Valid) (q : (packHistory bottom M.epoch T).Index)
    {cn cd blocks cb ch ck cs : ℕ} {Cell : Type} [DecidableEq Cell]
    {cell : (enrichedSewnLayout G axes gridDepth order position count M bottom installed q).Site → Cell}
    (slot : LiveBit (enrichedSewnLayout G axes gridDepth order position count M bottom installed q) cell ↪ Slot cn cd blocks (ch*cb))
    (a : Physical.Path (enrichedSewnLayout G axes gridDepth order position count M bottom installed q) cell cn cd blocks cb ch ck cs)
    (bank : Ports (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth))

/-- The actual sewn private program reads the same original birth input as the
chosen enriched history on its reconstructed terminal words, in the same ordered
edge and port rows used to evaluate the terminal power slot. -/
theorem enrichedSewn_path_birthInput (v : ((packHistory bottom M.epoch T).term q).val.pack.layout.Site) :
    let state := ((packHistory bottom M.epoch T).term q).val
    let sewn := enrichedSewnLayout G axes gridDepth order position count M bottom installed q
    let last := M.terminalPrivatePrograms rows number bottom seed q
    let progs := enrichedSewnPrograms G axes gridDepth order position count M bottom installed (Flat.portRows T ports) hp q last
    birthInput sewn (FieldExport.mergedEdges (fieldSewParams G axes gridDepth) hp state.rows.edge) finProdFinEquiv.toEmbedding
      v (progs v) (atPathHost sewn slot a bank v) =
      birthInput state.pack.layout state.rows.edge ports v (M.historyPrivatePrograms rows number bottom seed T le_rfl q v)
        (enrichedPathPowerInput G axes gridDepth order position count M bottom installed hp.block q slot a bank v) := by
  intro state sewn last progs
  let L := (flattenPack T state.pack).layout
  let h := enrichedBlockHosts G axes gridDepth order position count M bottom installed q
  let fine := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos ((fan S)^T) copies count
  let room := GridHosts.gridRoom G (show 0 < GridHosts.tileCount axes gridDepth from Fintype.card_pos)
  have direct := SewnField.sewnPath_birthInput L fine h.bundle (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) =>
    GridHosts.inputBlockWidth r n axes gridDepth) (freeLane hp.block room) h.groupOwner (h.groupAligned hp.block room)
    state.rows.edge (Flat.portRows T ports) (FieldExport.mergedEdges (fieldSewParams G axes gridDepth) hp state.rows.edge)
    finProdFinEquiv.toEmbedding last slot a bank v
  exact direct.trans (birthInput_flat T state.pack state.rows.edge ports v
    (M.historyPrivatePrograms rows number bottom seed T le_rfl q v) _)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedDemandPacket
section
/-! # A single signed packet family on the public evaluator histories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing PhysicalEpochs DeckGrid
open Diagonal Diagonal.CellEntries Diagonal.ExternalSew TeamContraction TeamScales Filter EnrichedOuter
open ParseBatch ParseBatchVerifier Prewire VPVNP RoutingOutputs
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {n r d T copies header work R ell : ℕ}
    (plan : SeedPlan S n r d T copies header work)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "block" => GridHosts.inputBlockWidth r n axes d
local notation "mass" => initialMass (D := D) n r d copies header
local notation "admit" => Boundary.Good (S:=S) (start:=d+1)
  (bits:= fun _ : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) => copies*GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d)
  (shape:=boundaryShape S (d+1)) (w:=60*logWidth r n) (boundaryBudget S mass)
local notation "cap" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local notation "desc" => seedDescriptionWidth n r axes d (header*logWidth r n) (BottomGridBank.bodyBudget cap)

/-- For each native profile, the physical row table determines the label
scan input and the width of every individual charged row before any pin bits. -/
def SignedLabelRows (count : (fan S)^T*copies = R+1) (ell a : ℕ) (α ξ : ℝ) : Prop :=
  ∀ {t pins inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r t pins ell inner n Edge),
  G.program.length+t = literal α n →
  ∀ (order : Fin tiles ≃ (Fin axes → Deck (d+2)))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {g : ℕ} {len : Fin n} {st : Fin g} (W : WiredWitness G len D axes d order st)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G axes d order pos copies).Tables K)
    (words : Boundary.Pins S (d+1) (boundaryShape S (d+1)) (60*logWidth r n) 0 → Bool)
    (ready : admit 0 (Boundary.seedState S G d order pos copies table words)),
    let dir := freeDirectory R r (G.program.length+t) ell tiles block ((fan S)^T*tiles) desc
    ∃ bounds : dir.DestinationBounds,
    let bottom : Admissible admit 0 := ⟨_,ready⟩
    let M := plan.compiled.machine
    ∀ (q : (packHistory bottom M.epoch T).Index) {cells : ℕ}
      (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells),
      let state := ((packHistory bottom M.epoch T).term q).val
      let N := enrichedSewnLayout G axes d order pos count M bottom rfl q
      let cell (v : N.Site) := number (reduceMove (depth S (d+1) T) (state.route.origin v))
      let old := originalDescriptionRows M bottom q dir rfl order
      let live := (Equiv.refl (FreeBlock R tiles)).toEmbedding
      ∀ {ce cp : ℕ} (edge : N.Edge ↪ Fin ce) (port : FreeBlock R tiles ↪ Fin cp) (gap : ℕ),
        let list := NativeDemands.rows N cell edge port dir old live gap
        let recv := NativeDemands.receiver N cell edge port dir old live gap bounds
        BorderVNP.Cube.Physical.PackedLabelBudget N cell recv (fun i : Fin list.length => list[i.val].width)
          ((R+1)*exterior ξ r n : ℕ) (TeamScales.width n (1/4)) (BorderVNP.Cube.labelCount α a n)


variable (count : (fan S)^T*copies = R+1)
    {time pins inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r time pins ell inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (pos : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {g : ℕ} {len : Fin n} {st : Fin g} (W : WiredWitness G len D (Fintype.card (Cube D)) d order st)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order pos copies).Tables K)
    (words : Boundary.Pins S (d+1) (boundaryShape S (d+1)) (60*logWidth r n) 0 → Bool)
local notation "initialState" => Boundary.seedState S G d order pos copies table words
variable (ready : Boundary.Good (S:=S) (start:=d+1)
    (bits:=fun _ : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) =>
      copies*GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d)
    (shape:=boundaryShape S (d+1)) (w:=60*logWidth r n)
    (boundaryBudget S (initialMass (D:=D) n r d copies header)) 0
    (Boundary.seedState S G d order pos copies table words))
local notation "bottom" => (Subtype.mk initialState ready : Admissible admit 0)
local notation "M" => plan.compiled.machine
local notation "dir" => freeDirectory R r (G.program.length+time) ell tiles block ((fan S)^T*tiles) desc

variable {F : Type} [Field F] (cube : FixedCube F) (α ξ : ℝ)
    (calibrated : plan.SignedLabelRows count ell (cube.pred+1) α ξ) (lit : G.program.length+time = literal α n)
    (hd : 0 < BorderVNP.Cube.alphabet α n)
    (hp : (fieldSewParams G (Fintype.card (Cube D)) d).Valid)
    {cells : ℕ} (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells) (gap : ℕ)
local notation3 (prettyPrint := false) "validRows" => calibrated G lit order pos W tag sites edges ports table words ready
local notation3 (prettyPrint := false) "net" q => enrichedSewnLayout G axes d order pos count M bottom rfl q

/-- The one packet family indexed only by the native public history. On
each history the real geometry assigns the final cells, sorted sparse cable
addresses, immutable description receivers, and native first-minimum teams. -/
noncomputable def signedPackets (q : (packHistory bottom (M).epoch T).Index) :
    PacketPlacement (Port (fan S) (Fin copies × Unit) T) cube.pred (BorderVNP.Cube.alphabet α n)
      cube.b cube.h cube.copies (net q) := by
  let a := ((packHistory bottom (M).epoch T).term q).val
  let cell := fun v : (net q).Site => number (reduceMove (depth S (d+1) T) (a.route.origin v))
  let edge := FieldExport.mergedEdges (fieldSewParams G axes d) hp a.rows.edge
  let port : FreeBlock R tiles ↪ Fin ((R+1)*tiles) := finProdFinEquiv.toEmbedding
  let old := originalDescriptionRows M bottom q dir rfl order
  let live := (Equiv.refl (FreeBlock R tiles)).toEmbedding
  let bounds := (validRows).choose
  have bud := (validRows).choose_spec q number edge port gap
  exact RoutingOutputs.NativeDemands.packet (net q) cell edge port dir old live gap bounds cube
    (SewnTape.teamNumber (fan S) T copies R count).symm hd bud

/-- The common packet count on every signed history uses exactly the fixed
team exterior volume, including when an individual selector has zero weight. -/
theorem signedPackets_blocks (q : (packHistory bottom (M).epoch T).Index) :
    (plan.signedPackets count G order pos W tag sites edges ports table words ready cube α ξ calibrated lit
      hd hp number gap q).blocks =
      BorderVNP.Cube.Physical.blocksFor ((R+1)*exterior ξ r n : ℕ) (cube.h*cube.b)
        ((BorderVNP.Cube.alphabet α n)^(cube.pred+1)) := rfl

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkSignedSewnRoom
section
/-! # Final address space of the signed sewn site programs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch Inherited Inherited.WorkWords PhysicalEpochs CellAddresses
open BorderVNP.Epoch.Round
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000

universe u

variable {D m start T : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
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
    {np : ℕ} (oldPort : (Fin ((fan S)^T) × Fin (GridHosts.tileCount axes gridDepth)) ↪ Fin np)
    (hp : (fieldSewParams G axes gridDepth).Valid) (q : (packHistory bottom M.epoch T).Index)

local notation "state" => Subtype.val (ProfileSum.term (packHistory bottom (Machine.epoch M) T) q)
local notation "network" => Pack.layout (flattenPack T (EnrichedOuter.State.pack state))
local notation "sewn" => enrichedSewnLayout G axes gridDepth order position count M bottom installed q
local notation "adapt" => enrichedSewnPrograms G axes gridDepth order position count M bottom installed oldPort hp q

/-- The signed adaptation stages the whole old program before the new cable and port bits. -/
theorem enrichedSewn_bank_size (old : Site.Programs network) (v : (sewn).Site) :
    (adapt old v).program.size = (old v).program.size + incoming sewn v := rfl

/-- The canonical wires, staged programs and supplied port bits in any region are
bounded by fifteen copies of the expanded records in the same pre-sewing region. -/
theorem enrichedSewn_region_capacity {C : Type} (old : Site.Programs network) (cell : (network).Site → C) (c : C) :
    guessedSize sewn cell c + siteSize sewn cell c (fun v => (adapt old v).program.size) + suppliedSize sewn cell c ≤
      15 * localRecords network true old.bankFields.prior old.bankFields.payload (fun v => cell v = c) := by
  let data : RecordData (state).pack.layout := ⟨old.bankFields.prior, old.bankFields.payload⟩
  let test := fun v => cell v = c
  have stage := staged_sewn_le sewn data.prior data.payload cell c (fun v => (old v).program.size)
  have retained := program_sizes_le network old test
  have grouped := enrichedSewn_records G axes gridDepth order position count M bottom installed hp.block hp.small q true data test
  change localRecords sewn true data.prior data.payload test ≤ 7 * localRecords network true data.prior data.payload test at grouped
  change testedWidth (fun v => (old v).program.size) test ≤ localRecords network true data.prior data.payload test at retained
  exact stage.trans ((Nat.add_le_add retained (Nat.mul_le_mul_left 2 grouped)).trans_eq (by ring))

variable (rows : ∀ j hj, (M j hj).F.SiteRows) (number : e.Entry → ℕ) (base : Site.Programs bottom.val.pack.layout)
local notation3 (prettyPrint := false) "prior" => M.terminalPrivatePrograms rows number bottom base q
local notation3 (prettyPrint := false) "result" => adapt prior

/-- Every coded terminal tile holds at most fifteen times the propagated bottom
budget, and this also bounds each adapted signed site's complete extent. -/
theorem enrichedSewn_address_capacity {C : Type} (code : (Epoch.Cube D → Deck (depth S start T+1)) ≃ C)
    (B : ℕ) (baseCap : SiteCap bottom.val.route base.bankFields true B) :
    let cell := fun v => code (reduceMove (depth S start T) ((state).route.origin v))
    let cap := 15 * (S.publicProgramFactor^T * B)
    (∀ c, guessedSize sewn cell c + siteSize sewn cell c (fun v => (result v).program.size) +
      suppliedSize sewn cell c ≤ cap) ∧ ∀ v, (result v).program.size ≤ cap := by
  intro cell cap
  have raw := M.terminalPrivatePrograms_bankCap rows number bottom base true B baseCap q
  have cellCap (c : C) : localRecords network true (prior).bankFields.prior (prior).bankFields.payload
      (fun v => cell v = c) ≤ S.publicProgramFactor^T * B := by
    have eq : (fun v : (network).Site => cell v = c) =
        (fun v => reduceMove (depth S start T) ((state).route.origin v) = code.symm c) := by
      funext v
      exact propext code.eq_symm_apply.symm
    have charge := congrArg (localRecords network true (prior).bankFields.prior (prior).bankFields.payload) eq
    exact charge.le.trans ((Nat.le_add_left _ 1).trans (raw (code.symm c)))
  have cells (c : C) := (enrichedSewn_region_capacity G axes gridDepth order position count M bottom installed oldPort hp q
    (prior) cell c).trans (Nat.mul_le_mul_left 15 (cellCap c))
  exact ⟨cells, fun v => (size_le_owner sewn cell (fun u => (result u).program.size) v).trans (cells (cell v))⟩

/-- At a word width accommodating the propagated bound, every signed bank and
every individual staging extent has a representable address. -/
theorem enrichedSewn_address_room {C : Type} (code : (Epoch.Cube D → Deck (depth S start T+1)) ≃ C)
    (B w₀ : ℕ) (baseCap : SiteCap bottom.val.route base.bankFields true B)
    (fits : 15 * (S.publicProgramFactor^T * B) < 2^w₀) :
    let cell := fun v => code (reduceMove (depth S start T) ((state).route.origin v))
    (∀ c, guessedSize sewn cell c + siteSize sewn cell c (fun v => (result v).program.size) +
      suppliedSize sewn cell c < 2^w₀) ∧ ∀ v, (result v).program.size < 2^w₀ := by
  intro cell
  have cap := enrichedSewn_address_capacity G axes gridDepth order position count M bottom installed oldPort hp q
    rows number base code B baseCap
  exact ⟨fun c => (cap.1 c).trans_lt fits, fun v => (cap.2 v).trans_lt fits⟩

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeSeedBirthSuffix
section
/-! # The immutable seed-checker suffix on the actual sewn computation path

The same selected machine supplies every intermediate sparse row. At a chosen
tracked power occurrence, the input part of its immutable birth bank contains
precisely the original grouped grid words reconstructed from that path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Lineage

open Crossing Diagonal.CellEntries

/-- The stored birth input sees the occupied numerical port ordinals of
the native cover even when its capacity is stated as the original tile count. -/
theorem birthInput_portRows {D ne np nq : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (edge : N.Edge ↪ Fin ne) (old : P ↪ Fin np)
    (next : P ↪ Fin nq) (cap : nq=np) (same : ∀ i,(next i).val=(old i).val)
    (v : N.Site) (pr : Lineage (Inherited.incoming N v)) (a : PowerInput N) :
    birthInput N edge next v pr a=birthInput N edge old v pr a := by
  subst nq
  obtain rfl : next=old := DFunLike.ext _ _ fun z => Fin.ext (same z)
  rfl

end Packing.Inherited.Site.Lineage

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover Shortening Shortening.Adaptive BorderVNP.Epoch BorderVNP.Epoch.Round
open Packing Packing.Inherited Packing.DeckGrid Diagonal Diagonal.ExternalSew Diagonal.CellEntries
open TeamContraction GridHosts ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar Site.Lineage
open Diagonal.ExternalSew.RowTrace
open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {R r t pins link inner n g d copies w : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {key : Fin g}
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => tileCount (Fintype.card (Cube D)) d
variable {order : Fin (tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K)
    (words : Pins S (d+1) (SelectedSchedule.boundary S (d+1)) w 0 → Bool)
local notation "state₀" => seedState S G d order position copies table words
local notation "grid₀" => seedBundle G (Fintype.card (Cube D)) d order position copies
local notation "group₀" => Equiv.toEmbedding (Equiv.refl (Fin (tileCount (Fintype.card (Cube D)) d)))
local notation "chan₀" => Shortening.PublicCapacity.Rows.edge (groupedGridRows G (Fintype.card (Cube D)) d order position copies)
local notation "prog₀" => wiredSeedStatePrograms S W position code siteID edgeID portID copies table words

/-- Put the verified initialized grid state into the selected machine's state
type at level zero. -/
noncomputable abbrev seedMember {budget : ℕ → ℕ} (good : Good budget 0 (state₀)) :
    Admissible (Good (S := S) (start := d+1) (P := Fin tiles) (bits := fun _ => copies*inputBlockWidth r n axes d)
      (shape := SelectedSchedule.boundary S (d+1)) (w := w) budget) 0 :=
  ⟨state₀,good⟩

/-- At the selected seed the native birth input is the physical grouped-grid
incidence vector, including the true sparse cable numbering. -/
theorem wiredSeedState_birthInput (c : (grid₀).Site) (x : PowerInput grid₀) (j : Fin (incoming grid₀ c)) :
    birthInput (state₀).pack.layout (state₀).rows.edge group₀ c (prog₀ c) x j.val =
      inputWords grid₀ chan₀ group₀ c (fun u => x.edges u.val) (fun u => x.ports u.val) j := by
  let outer := portFintype (k := fan S) (P := Fin tiles) (b := 0)
  let old := wiredSeedPrograms W position code siteID edgeID portID copies
  have changed := birthInput_instance (Fin.fintype tiles) outer grid₀ chan₀ group₀ old c x
  have sparse := birthInput_numbered (state₀).pack.layout chan₀ group₀ c (prog₀ c)
    (state₀).rows.edge (congrArg Shortening.PublicCapacity.Shape.edges (gridShape_zero S d))
    (seedState_rows S G d order position copies table words).2 x
  exact (congrFun (sparse.trans changed) j.val).trans (dite_eq_left j.isLt)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Shortening Shortening.Adaptive BorderVNP.Epoch BorderVNP.Epoch.Round
open Packing Packing.Inherited Packing.DeckGrid Diagonal Diagonal.ExternalSew Diagonal.CellEntries
open TeamContraction GridHosts ParseBatch ParseBatchVerifier Prewire VPVNP Site.Lineage
open Diagonal.ExternalSew.RowTrace EnrichedOuter EnrichedOuter.Boundary BorderVNP.Cube BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

variable {D m : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : SiteSchedule e} {R r pins link k d a regs rw ec width s copies T w : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => tileCount (Fintype.card (Cube D)) d
local notation "G₀" => tapeTemplate p fit pins
variable {order : Fin (tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : (Fin r × Fin (publicWidth (tapeTemplate p fit pins))) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ d+1}
    (C : Compiled (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) => copies*inputBlockWidth r (k+1) (Fintype.card (Cube D)) d) deep budget cap w)
    (words : Pins S (d+1) (boundary S (d+1)) w 0 → Bool)
    (good : Good budget 0 (seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)
local notation3 (prettyPrint := false) "ok₀" => EnrichedOuter.Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*inputBlockWidth r (k+1) axes d) (shape := boundary S (d+1)) (w := w) budget
local notation "leaf₀" => seedMember (G := G₀) (order := order) (copies := copies) (budget := budget) S position table words good
local notation "group₀" => Equiv.toEmbedding (Equiv.refl (Fin (tileCount (Fintype.card (Cube D)) d)))
local notation "chan₀" => Shortening.PublicCapacity.Rows.edge (groupedGridRows G₀ axes d order position copies)
local notation "grid₀" => seedBundle G₀ axes d order position copies
local notation "prog₀" => wiredSeedStatePrograms S W position code siteID edgeID portID copies table words
local notation "key₀" => Equiv.toEmbedding (finCongr (seedPortCount (D := D) d))
local notation "dir₀" => C.privateSiteRows key₀ seeds
local notation "port₀" => privatePorts S key₀
local notation "G₁" => SewnTape.wiring p fit free pins
local notation "src₀" => EnrichedTape.base (Gadget := Gadget) p fit W position leaf₀ rfl
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (seedState S (tapeTemplate p fit pins) d order position copies table words) good) C.machine.epoch T).Index) (z : Fin ((fan S)^T) → Fin copies → W.Hidden position)
local notation3 (prettyPrint := false) "state₀" => ((packHistory (Pack := Admissible ok₀) (K := fan S) leaf₀ C.machine.epoch T).term q).val
local notation "last₀" => C.machine.terminalPrivatePrograms dir₀ number leaf₀ prog₀ q
local notation "net₀" => EnrichedTape.network p fit position free count C.machine leaf₀ rfl q
local notation "prog₁" => enrichedSewnPrograms G₁ axes d order position count C.machine leaf₀ rfl
  (Flat.portRows T (port₀ T)) hp q last₀
/-- Use the row-major nested team enumeration of the terminal tagged replay. -/
noncomputable local instance seedPowerTeams {j : ℕ} : Fintype (Port (fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (fan S) (Fin copies × Unit) j

local notation "terminal₀" => EnrichedOuterReplay.terminal C.machine y hy pos leaf₀ src₀ q z
local notation3 (prettyPrint := false) "edges₁" => FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp (state₀).rows.edge
local notation "ports₁" => finProdFinEquiv.toEmbedding

variable {cn cd blocks cb ch ck cs : ℕ} {Cell : Type} [DecidableEq Cell] {cell : (EnrichedTape.network p fit position free count C.machine (seedMember (G := tapeTemplate p fit pins) (order := order) (copies := copies) (budget := budget) S position table words good) rfl q).Site → Cell}
    (slot : LiveBit (EnrichedTape.network p fit position free count C.machine (seedMember (G := tapeTemplate p fit pins) (order := order) (copies := copies) (budget := budget) S position table words good) rfl q) cell ↪ BorderVNP.Cube.Physical.Slot cn cd blocks (ch*cb))
    (path : Physical.Path (EnrichedTape.network p fit position free count C.machine (seedMember (G := tapeTemplate p fit pins) (order := order) (copies := copies) (budget := budget) S position table words good) rfl q) cell cn cd blocks cb ch ck cs)
    (bank : Ports (fun _ : FreeBlock R (tileCount (Fintype.card (Cube D)) d) => inputBlockWidth r (k+1) (Fintype.card (Cube D)) d))
    (w0 : PowerSlot (Port (fan S) (Fin copies × Unit) T) (PairedParameters k s) (Nat.clog 2 (r*(2*k+1)+1)))

/-- The immutable work length and input extent at the attained tracked owner
are the full repeated work and incidence widths of its original grid tile. -/
theorem Compiled.wiredSeed_path_birthShape :
    let idx := portEquiv (fan S) (Fin copies × Unit) T w0.1
    let c := (src₀ (z idx.1)).words.site (idx.2,w0.2)
    let pr := prog₁ ((terminal₀).words.site w0)
    pr.birth.work = copies*(W.seedSlab position code siteID edgeID portID c).stride ∧
      pr.birth.incoming = incoming grid₀ c := by
  intro idx c pr
  have host := EnrichedOuterReplay.terminal_power_site y hy pos C.machine leaf₀ src₀ q z w0
  have saved : pr.birth = (prog₀ c).birth := (congrArg (fun u => (last₀ u).birth) host).trans
    (C.machine.terminalPrivatePrograms_birth dir₀ number leaf₀ prog₀ q idx.1 c)
  have hw : pr.birth.work = copies*(W.seedSlab position code siteID edgeID portID c).stride :=
    congrArg Site.work saved
  have hi : pr.birth.incoming = incoming grid₀ c := congrArg Site.incoming saved
  exact ⟨hw,hi⟩

/-- Every suffix lane of the authentic retained seed checker reads the original
grouped input of this selected power occurrence on the very same sewn path. -/
theorem Compiled.wiredSeed_path_birthSuffix :
    let idx := portEquiv (fan S) (Fin copies × Unit) T w0.1
    let c := (src₀ (z idx.1)).words.site (idx.2,w0.2)
    let v := (terminal₀).words.site w0
    let pr := prog₁ v
    let x := atPathHost net₀ slot path bank v
    let current := inputWords net₀ edges₁ ports₁ v (fun u => x.edges u.val) (fun u => x.ports u.val) ∘ Fin.cast pr.size
    let original := EnrichedTape.pathBundleInput p fit W position free count C.machine leaf₀ rfl y hy pos hp.block q z slot path bank w0
    ∀ (work : Fin pr.birth.work → Bool) (birthBank : ℕ → Bool),
      (∀ u : Fin pr.birth.incoming, birthBank (pr.birth.work+u.val) =
        bits work (pr.retention.readInput current) (pr.birth.work+u.val)) →
      ∀ j : Fin (incoming grid₀ c), birthBank (copies*(W.seedSlab position code siteID edgeID portID c).stride+j.val) =
      inputWords grid₀ chan₀ group₀ c (fun u => original.edges u.val) (fun u => original.ports u.val) j := by
  intro idx c v pr x current original work birthBank authentic j
  let terminalInput := enrichedPathPowerInput G₁ axes d order position count C.machine leaf₀ rfl hp.block q slot path bank v
  have first := enrichedSewn_path_birthInput G₁ axes d order position count C.machine leaf₀ rfl dir₀ number prog₀
    (port₀ T) hp q slot path bank v
  have later := C.machine.historyPrivatePrograms_birthInput y hy pos dir₀ port₀ (C.privateFieldRows key₀ seeds)
    number leaf₀ prog₀ src₀ T le_rfl z q w0 terminalInput
  have old := wiredSeedState_birthInput S W position code siteID edgeID portID table words c original j
  have numeric := birthInput_portRows (leaf₀).val.pack.layout (leaf₀).val.rows.edge group₀ key₀
    (seedPortCount (D := D) d).symm (fun _ => rfl) c (prog₀ c) original
  obtain ⟨hw,hi⟩ := C.wiredSeed_path_birthShape p fit W position code siteID edgeID portID table words good
    seeds number free count y hy pos hp q z w0
  have read := birthBank_input net₀ edges₁ ports₁ v pr x work (Fin.cast hi.symm j)
  rw [←hw]
  exact (authentic (Fin.cast hi.symm j)).trans (read.trans ((congrFun (first.trans (later.trans numeric)) j.val).trans old))

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end
