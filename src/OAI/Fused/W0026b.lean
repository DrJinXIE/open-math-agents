-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.BorderVNP.PackedInheritedFlatOrder
import OAI.Fused.B0342x0
import OAI.Fused.B0338
import OAI.Fused.W0007
import OAI.Computability.BorderVNP.PackedBankInheritedSiteCharges
import OAI.Fused.B0342x1
import OAI.Fused.B0376x0
import OAI.Fused.B0098x0
import OAI.Fused.B0375x0
import OAI.Fused.B0316

-- SOURCE OAI.Computability.BorderVNP.PackedInheritedFlatValue
section
/-! # Retaining the final site programs at flat copy-and-port labels -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Adaptive

variable {k D M np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {R : Type*} (b : ℕ)
    [Fintype (Port k P b)] (p : Pack D (Port k P b) (width bits k b) R) (rows : p.layout.Edge ↪ Fin M)
    (portID : Port k P b ↪ Fin np) (v : p.layout.Site)

private abbrev L := (flattenPack b p).layout

private theorem flatWireOrd (c : Incident p.layout v) (j : Fin (p.layout.width c.val)) :
    sourceOrder (L b p) rows (Flat.portRows b portID) v (.inl ⟨c,j⟩) =
      Fin.cast (Flat.incoming_eq b p v).symm (sourceOrder p.layout rows portID v (.inl ⟨c,j⟩)) := by
  apply Fin.ext
  exact (wireOrdinal (L b p) _ _ _ c j).trans
    ((congrArg (·+j.val) (Flat.wireStart_eq b p rows portID v c)).trans (wireOrdinal p.layout _ _ _ c j).symm)

private theorem flatPortOrd (u : Attached p.layout v) (j : Fin (width bits k b u.val)) :
    sourceOrder (L b p) rows (Flat.portRows b portID) v (.inr ⟨Flat.attached b p v u,Fin.cast (width_portEquiv bits k b u.val) j⟩) =
      Fin.cast (Flat.incoming_eq b p v).symm (sourceOrder p.layout rows portID v (.inr ⟨u,j⟩)) := by
  apply Fin.ext
  exact (portOrdinal (L b p) _ _ _ (Flat.attached b p v u) _).trans
    ((congrArg (·+j.val) (Flat.portStart_eq b p rows portID v u)).trans (portOrdinal p.layout _ _ _ u j).symm)

/-- The final port relabeling reads the full nested input vector, including every exterior lane. -/
theorem flat_inputWords (z : ∀ c : Incident p.layout v, Fin (p.layout.width c.val) → Bool)
    (x : ∀ u : Attached (L b p) v, Fin (bits u.val.2) → Bool) (j : Fin (incoming p.layout v)) :
    inputWords (L b p) rows (Flat.portRows b portID) v z x (Fin.cast (Flat.incoming_eq b p v).symm j) =
      inputWords p.layout rows portID v z (fun u t => x (Flat.attached b p v u) (Fin.cast (width_portEquiv bits k b u.val) t)) j := by
  obtain ⟨t,rfl⟩ := (sourceOrder p.layout rows portID v).surjective j
  rcases t with ⟨c,j⟩ | ⟨u,j⟩
  · rw [←flatWireOrd]
    exact (inputWords_wire (L b p) _ _ _ z x c j).trans (inputWords_wire p.layout rows portID v z _ c j).symm
  · rw [←flatPortOrd]
    exact (inputWords_port (L b p) _ _ _ z x _ _).trans (inputWords_port p.layout rows portID v z
      (fun u t => x (Flat.attached b p v u) (Fin.cast (width_portEquiv bits k b u.val) t)) u j).symm

/-- The last epoch's program realizes its table on the actual flat copy ports. -/
theorem Site.Models.flattenPack [AddCommMonoid R] (s : Site) (hsize : s.incoming = Inherited.incoming p.layout v)
    (weight : List (Bool × Option ℕ) → R) (models : s.Models p.layout rows portID v hsize weight p.table) :
    let flat := Adaptive.flattenPack b p
    s.Models flat.layout rows (Flat.portRows b portID) v
      (hsize.trans (Flat.incoming_eq b p v).symm) weight flat.table := by
  dsimp only
  intro z x
  have hbits (j : Fin s.incoming) := flat_inputWords b p rows portID v z x (Fin.cast hsize j)
  exact (congrArg (s.value weight) (funext hbits)).trans (models _ _)

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridSeedTape
section
/-! # Exact fixed-length literal tapes for the actual prewired seed-grid boxes -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option maxHeartbeats 2000000

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited InheritedBank Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped BigOperators Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- Use the same equality instance as the actual conditioned deck-grid table. -/
noncomputable local instance seedTapeDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "V₀" => GridHosts.tileCount q depth
local notation "width₀" => fun _ : Fin V₀ => GridHosts.inputBlockWidth r n q depth
local notation "lane₀" => GridHosts.wiredLane G V₀ Fintype.card_pos
local notation "pack₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "S₀" => seedSiteCapacity n r q depth
local notation "H₀" => seedChannelWidth n r q depth
local notation "K₀" => seedBoxCapacity n r q depth (Fintype.card (Direction q))
local notation "body₀" => bodyBudget K₀

/-- Each true grouped external lane belongs to the same cell as the physically
routed original attached leaf. -/
theorem seedLane_aligned (p : Fin r × Fin (publicWidth G)) :
    order (lane₀ p).1 = cell position W.route ((W.routedFine position).attach p) := by
  exact ((wiredFine G d D W.trees).slotPlace_attach finProdFinEquiv (wiredLayout G d W.trees).distinct_input_leaves order (r*n) _ p).symm

/-- The true public one-copy grid seen by the sparse-bank initializer, with one
common-width external word at each tile. -/
noncomputable abbrev seedGrouped :=
  grouped (H := H₀) (src := fun e : (Fin q → Deck (depth+2)) × Direction q => e.1)
    (dst := fun e => e.1 * step q (depth+2) e.2) (W.routedFine position) (cell position W.route) position width₀ order

/-- A public group contributes exactly one input word, and the wire bits come
from at most two cable endpoints per Cayley direction. -/
theorem seedIncoming_le (c : Fin q → Deck (depth+2)) :
    incoming (W.seedGrouped position) c ≤ 2*Fintype.card (Direction q)*H₀ + GridHosts.inputBlockWidth r n q depth := by
  rw [incoming_eq_widths]
  have hi : incidentWidth (W.seedGrouped position) c ≤ 2*Fintype.card (Direction q)*H₀ := by
    change (∑ _ : {e : (Fin q → Deck (depth+2)) × Direction q // e.1 = c ∨ e.1*step q (depth+2) e.2 = c}, H₀) ≤ _
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ (GridPadding.cayley_ends (step q (depth+2)) c)
  have hp : portWidth (W.seedGrouped position) c = GridHosts.inputBlockWidth r n q depth := by
    change (∑ _ : {i : Fin V₀ // order i = c}, GridHosts.inputBlockWidth r n q depth) = _
    have ht : Fintype.card {i : Fin V₀ // order i = c} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨order.symm c,order.apply_symm_apply _⟩,fun j => Subtype.ext (order.injective (j.property.trans (order.apply_symm_apply c).symm))⟩
    simp [ht]
  rw [hp]
  exact Nat.add_le_add_right hi _

variable (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))

/-- The complete private factor tape, including the staged source rows, actual
public-boundary ties, every zero constraint, and report suffix padding. -/
noncomputable abbrev seedStored : List Factor :=
  BottomGridBank.stored (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀ (W.seedLane_aligned position)
    siteID edgeID portID channelID groupID c (fun v => W.routedRules position (sidecarReport code) v.val) (3*S₀) S₀

/-- The initial physical site record repeats the same complete stored box in
each copy and ties its live external words to the one grouped tile input. -/
noncomputable abbrev seedBorn (copies : ℕ) : Inherited.Site :=
  BottomGridBank.born (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀
    (W.seedLane_aligned position) siteID edgeID portID channelID groupID c
    (fun v => W.routedRules position (sidecarReport code) v.val) copies (3*S₀) S₀

/-- The actual compact report suffix, immediately after the true fine and public
incoming banks of one copy. -/
noncomputable abbrev seedPositions :=
  W.sidecarPositions position code siteID edgeID portID c (3*S₀+incoming (W.seedGrouped position) c)

private theorem seedDegree (v : (W.routedFine position).Site) : Fintype.card (CellBox.Lane (W.routedFine position) v) ≤ 3 :=
  let tri := (wiredFine G d D W.trees).trivalent_subdivide
    (BooleanLayout.trivalent (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d)) (wireRoutes position W.route)
  ((W.routedFine position).lane_count_le tri.1 v).trans (tri.2 v)

/-- Cardinality of the true immutable report positions fits the published common cap. -/
theorem seedPositions_length :
    (W.seedPositions position code siteID edgeID portID c).length ≤ S₀ := by
  rw [seedPositions,sidecarPositions,positions_length]
  apply (count_le_length _).trans
  simpa only [factors,List.length_map,siteList_length] using W.seed_sites_le position c

/-- Number of true fine-site records and full staged one-copy bank fit the published uniform capacity. -/
theorem seedBorn_room :
    Fintype.card {v : (W.routedFine position).Site // cell position W.route v = c} +
      bottomStride (3*S₀+incoming (W.seedGrouped position) c) S₀ ≤ K₀ := by
  have hs : Fintype.card {v : (W.routedFine position).Site // cell position W.route v = c} ≤ S₀ := W.seed_sites_le position c
  have hi := W.seedIncoming_le position c
  unfold bottomStride seedBoxCapacity
  omega

/-- Byte-for-byte encoded body of the actual box fits the reserved body region,
uniformly in the routes, field data and chosen physical row names. -/
theorem seedBody_room :
    (Packet.Source.boxBody (W.seedStored position code siteID edgeID portID channelID groupID c)).length ≤ body₀ := by
  apply stored_body_bits (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀
    (W.seedLane_aligned position) siteID edgeID portID channelID groupID c
    (fun v => W.routedRules position (sidecarReport code) v.val) (3*S₀) S₀ (W.seed_stride_le position c)
    _ (W.seedDegree position) K₀ (W.seedBorn_room position c)
  simpa only [seedPositions,sidecarPositions,positions_length] using W.seedPositions_length position code siteID edgeID portID c

/-- A private literal of exactly the common published length, containing the
entire staged original box and its actual fixed-width report-position fields. -/
noncomputable def seedTape (header : ℕ) : Fin (seedDescriptionWidth n r q depth header body₀) → Bool :=
  Packet.Source.siteWithTally header body₀ (W.seedStored position code siteID edgeID portID channelID groupID c)
    (TallySidecar.bits header (W.seedPositions position code siteID edgeID portID c))

/-- Once the fixed literal is delivered, the opaque reader sees the full private
factor body and the tally reader sees the exact position words in its separate suffix. -/
theorem seedTape_delivered {w : ℕ} (mem : BurstRAM.Memory w) (header slot : ℕ)
    (received : ∀ j : Fin (seedDescriptionWidth n r q depth header body₀), (mem (slot+j.val)).val =
      (W.seedTape position code siteID edgeID portID channelID groupID c header j).toNat) :
    Packet.Source.Delivered (description := seedDescriptionWidth n r q depth header body₀)
        (fun a => (mem a).val) slot header (W.seedStored position code siteID edgeID portID channelID groupID c) ∧
      DiagonalTallyBits.WordsAt mem (slot+header+body₀) (TallySidecar.words header (W.seedPositions position code siteID edgeID portID c)) := by
  have hb := W.seedBody_room position code siteID edgeID portID channelID groupID c
  have hs := sidecar_room header body₀ _ (W.seedPositions_length position code siteID edgeID portID c)
  exact ⟨(Packet.Source.siteWithTally_read (fun a => (mem a).val) slot header body₀ _ _ hb hs received).1,
    TallySidecar.delivered_words mem slot header body₀ _ _ hb hs received⟩

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridSeedNativeNames
section
/-! # The real prewired seed's named bits in the native report bank

The immutable body and positions come from the routed witness. Each emitted
row reads its own selected wire on the chosen hidden assignment. The report
function that makes the seed tensor survive is therefore the same function
read by the private checker at the real cell's use cursor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew DiagonalTallyCellReports ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))
/-- Equality on the real deck cells used in the hidden grid assignment. -/
noncomputable local instance nativeNamesDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "S₀" => seedSiteCapacity n r q depth
local notation "orig₀" => 3*S₀+incoming (W.seedGrouped position) c
local notation "rows₀" => W.nativeFactors position code siteID edgeID portID c
local notation "body₀" => W.seedStored position code siteID edgeID portID channelID groupID c
local notation "rules₀" => W.routedRules position (sidecarReport code)
local notation "pack₀" => routedPacking position W.route (fun _ => le_rfl)

/-- The scanner's six public fields for this real initial grid box. -/
noncomputable def seedUseHeader (slot base copies : ℕ) : BundleHeader :=
  ⟨slot,copies,base,bottomStride orig₀ S₀,S₀,orig₀⟩

variable (slot base copies : ℕ)
local notation "h₀" => W.seedUseHeader position c slot base copies

/-- The typed bundle whose body and source positions are precisely the
complete one-copy packet transmitted for the original routed witness. -/
noncomputable abbrev seedUseBundle (bank : ℕ → Bool) : ReportBundle :=
  physicalBundle h₀ body₀ rows₀ bank

local notation "b₀" => W.seedUseBundle position code siteID edgeID portID channelID groupID c slot base copies

/-- Typed native use count of this witness equals the actual sidecar count
times the true local bundle multiplicity. -/
theorem seedUseBundle_count (bank : ℕ → Bool) :
    (b₀ bank).useCount = count rows₀*copies := by
  change (positions orig₀ rows₀).length*copies = _
  rw [positions_length]

private theorem unique_report :
    ∀ u v p, ruleTag ((rules₀) u) = some p → ruleTag ((rules₀) v) = some p → u = v := by
  intro u v p hu hv
  obtain ⟨j,hj,hpj⟩ := (W.routed_ruleTag_iff position (sidecarReport code) u p).mp hu
  obtain ⟨k,hk,hpk⟩ := (W.routed_ruleTag_iff position (sidecarReport code) v p).mp hv
  have hjk := sidecarReport_injective code (hpj.trans hpk.symm)
  exact hj.symm.trans ((congrArg (W.routedPowerSite position) hjk).trans hk)

set_option maxHeartbeats 1000000 in
/-- A true typed operand reads the actual selected fine wire of the uniquely
decoded parameter and exponent, even if that bit is false. -/
theorem seedUseBundle_at (z : W.Hidden position) (a x) (bank : ℕ → Bool) (i : Fin copies)
    (r : Fin (W.seedPositions position code siteID edgeID portID c).length)
    (aligned : ∀ k, bank (base+i.val*(h₀).stride+k.val) = physicalBits (cell position W.route) position z
      pack₀ edgeID portID c a x k) :
    (b₀ bank).uses (finProdFinEquiv (r,i)) = trueReports rules₀ (cell position W.route) position z
      pack₀ c a x (sidecarReport code (W.sidecarEquiv position code siteID edgeID portID c orig₀ r).val) := by
  let rank : Fin (sidecar orig₀ rows₀).length := ⟨r.val,by simpa [seedPositions,sidecarPositions,positions] using r.isLt⟩
  have read := physicalBundle_trueReport rules₀ (cell position W.route) position z pack₀ siteID edgeID portID
    c (unique_report W position code) h₀ body₀ bank i rank a x aligned
  apply read.trans
  exact congrArg _ (W.sidecar_tag_at position code siteID edgeID portID c orig₀ rank)

set_option maxHeartbeats 1000000 in
/-- The emitted native tally operand increments precisely its decoded parameter
by the correct exponent-place value on selection, and by zero otherwise. -/
theorem seedUseBundle_operand_pair (z : W.Hidden position) (a x) (bank : ℕ → Bool) (i : Fin copies)
    (r : Fin (W.seedPositions position code siteID edgeID portID c).length) (cursor : ReportCursor) (external : ℕ)
    (aligned : ∀ k, bank (base+i.val*(h₀).stride+k.val) = physicalBits (cell position W.route) position z
      pack₀ edgeID portID c a x k) :
    let j := (W.sidecarEquiv position code siteID edgeID portID c orig₀ r).val
    ((b₀ bank).operand cursor external (finProdFinEquiv (r,i))).pair =
      (code j.1, if trueReports rules₀ (cell position W.route) position z pack₀ c a x (sidecarReport code j)
        then 2^j.2.val else 0) := by
  intro j
  have fields := W.sidecarEquiv_fields position code siteID edgeID portID c orig₀ r
  have source := physicalBundle_source h₀ body₀ rows₀ bank r i
  have hp : ((b₀ bank).source (finProdFinEquiv (r,i))).parameter = code j.1 :=
    (congrArg TallySidecar.Position.parameter source).trans fields.1
  have he : ((b₀ bank).source (finProdFinEquiv (r,i))).place = j.2.val :=
    (congrArg TallySidecar.Position.place source).trans fields.2.1
  have pair (b : ReportBundle) (k : Fin b.useCount) : (b.operand cursor external k).pair =
      ((b.source k).parameter, if b.uses k then 2^(b.source k).place else 0) :=
    DiagonalTallyMaterialize.unaryOperand_pair _ _ _ _ _ _ _
  apply (pair (b₀ bank) (finProdFinEquiv (r,i))).trans
  rw [hp,he,W.seedUseBundle_at position code siteID edgeID portID channelID groupID c slot base copies z a x bank i r aligned]

set_option maxHeartbeats 1000000 in
/-- The W-specific true report function satisfies the private checker's
recursive name condition on the actual cell tape, following the count words
and all earlier bundles. -/
theorem seedUseBundle_namedAt (z : W.Hidden position) (a x) (bank : ℕ → Bool) (i : Fin copies)
    (aligned : ∀ k, bank (base+i.val*(h₀).stride+k.val) = physicalBits (cell position W.route) position z
      pack₀ edgeID portID c a x k) {l : ReportLayout} (out : ReportCell l) (before after : List ReportBundle)
    (bundleOrder : out.bundles = before++(b₀ bank)::after)
    (tailAt : ∀ k < out.bits.length, bank (out.privateWires+out.supplied+k) = (out.bits[k]?).getD false) :
    NamedAt bank (trueReports rules₀ (cell position W.route) position z pack₀ c a x)
      copies i.val (out.privateWires+out.supplied+l.gadgets*l.countWidth+(before.map ReportBundle.useCount).sum)
      (sidecar orig₀ rows₀) := by
  have unique := W.sidecar_tags_nodup position code siteID edgeID portID c orig₀
  have bound := namedAt_report_tape out before after h₀ body₀ rows₀ bank bundleOrder unique i tailAt
  apply (namedAt_iff ..).mpr
  intro j
  have hb := (namedAt_iff ..).mp bound j
  apply hb.trans
  apply (bundleUse_row h₀ body₀ rows₀ bank i unique j).trans
  exact physicalBundle_trueReport rules₀ (cell position W.route) position z pack₀ siteID edgeID portID
    c (unique_report W position code) h₀ body₀ bank i j a x aligned

set_option maxHeartbeats 1000000 in
/-- The tag of a real prewired seed term survives exactly when its physical
padding and every fine check pass with the actual native selected-wire uses. -/
theorem seed_alive_native {Gadget : Type} (z : W.Hidden position) (a x) (bank : ℕ → Bool) (i : Fin copies)
    (aligned : ∀ k, bank (base+i.val*(h₀).stride+k.val) = physicalBits (cell position W.route) position z
      pack₀ edgeID portID c a x k) :
    W.seedTags (Gadget := Gadget) position z c a x ≠ 0 ↔ padOK pack₀ c a x ∧
      ∀ u,cellRead (cell position W.route) position z pack₀ (guard rules₀ (bundleUse h₀ body₀ rows₀ bank i)) c u a x = true := by
  have uses := bundleUse_trueReports rules₀ (cell position W.route) position z pack₀ siteID edgeID portID
    c (unique_report W position code) h₀ body₀ bank i
    (W.sidecar_tags_nodup position code siteID edgeID portID c orig₀) a x aligned
  rw [uses]
  exact W.seed_alive_trueReports position (sidecarReport code) (sidecarReport_injective code) z c a x

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridSeedWordsFit
section
/-! # Exact integer decoding of the prewired seed's padded body and sidecar -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open VPVNP VPVNP.ParseGrammar TeamScales
open scoped Classical

/-- The finite parameter number actually written to a canonical seed sidecar. -/
noncomputable def seedLabelCode (n g : ℕ) : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ :=
  (Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding

/-- The canonical enumeration takes values strictly inside its public parameter count. -/
theorem seedLabelCode_lt (n g : ℕ) (p : GrammarLabel (Fin n × Bool) (Fin g) n) :
    seedLabelCode n g p < Fintype.card (GrammarLabel (Fin n × Bool) (Fin g) n) :=
  (Fintype.equivFin _ p).isLt

/-- The actual state count of the parse circuit fits the parameter header estimate
under the processor hypothesis used to construct the prewired witness. -/
theorem seed_states_le (n s r : ℕ) (hr : (n+s+2)^24 ≤ r) :
    Fintype.card (ParseTable.State (Fin n × Bool) s) ≤ r := by
  simp only [ParseTable.State,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool]
  apply le_trans (b := (n+s+2)^2) (by nlinarith)
  exact (Nat.pow_le_pow_right (by omega : 0 < n+s+2) (by decide : 2 ≤ 24)).trans hr

/-- Grammar labels and exponent places fit in the common fixed binary header.
The parameter numbering can be any enumeration of the actual finite labels. -/
theorem label_header_room {n g r factor : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hg : g ≤ r) (hf : 8 ≤ factor) :
    Fintype.card (GrammarLabel (Fin n × Bool) (Fin g) n) ≤ 2^(factor*logWidth r n) := by
  let B := 2*n*r
  have hnB : n ≤ B := by dsimp [B]; nlinarith
  have hrB : r ≤ B := by dsimp [B]; nlinarith
  have hB : 2 ≤ B := by dsimp [B]; nlinarith
  have ht : g*(n*2) ≤ B := by dsimp [B]; nlinarith [Nat.mul_le_mul_right (2*n) hg]
  have hq : n^2*g^3 ≤ B^5 := by
    calc
      _ ≤ B^2*B^3 := Nat.mul_le_mul (Nat.pow_le_pow_left hnB _) (Nat.pow_le_pow_left (hg.trans hrB) _)
      _ = _ := by ring
  have hcount : Fintype.card (GrammarLabel (Fin n × Bool) (Fin g) n) ≤ g*(n*2)+n^2*g^3 := by
    simpa using card_grammarLabel_le (Fin n × Bool) (Fin g) n
  have hB5 : B ≤ B^5 := by simpa using Nat.pow_le_pow_right (by omega : 0 < B) (by decide : 1 ≤ 5)
  have hpower : B ≤ 2^(logWidth r n) := by
    rw [Shortening.PublicCapacity.public_logWidth]
    exact Nat.le_pow_clog (by decide) _
  calc
    _ ≤ B+B^5 := hcount.trans (Nat.add_le_add ht hq)
    _ ≤ B*B^5 := by nlinarith [Nat.mul_le_mul_right (B^5) hB]
    _ = B^6 := by ring
    _ ≤ (2^(logWidth r n))^6 := Nat.pow_le_pow_left hpower _
    _ = 2^(6*logWidth r n) := by rw [Nat.mul_comm 6,pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))

end Packing.DeckGrid

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar TeamScales
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))
local notation "K₀" => seedBoxCapacity n r q depth (Fintype.card (Direction q))
local notation "body₀" => bodyBudget K₀
local notation "ps₀" => W.seedPositions position code siteID edgeID portID c
local notation "orig₀" => 3*seedSiteCapacity n r q depth + incoming (W.seedGrouped position) c

private theorem n_header {factor : ℕ} (hr : 1 ≤ r) (hf : 8 ≤ factor) : n < 2^(factor*logWidth r n) := by
  apply (Nat.size_le.mp (CellMacro.Generator.size_le_logWidth n r hr)).trans_le
  apply Nat.pow_le_pow_right (by decide)
  simpa only [Nat.one_mul] using Nat.mul_le_mul_right (logWidth r n) (show 1 ≤ factor by omega)

/-- The true source tape's count, parameter, bit place and staged relative address
all fit before encoding in the fixed header words. -/
theorem seedPositions_fit {factor : ℕ} (hr : 1 ≤ r) (hg : g ≤ r) (hf : 8 ≤ factor) (room : K₀ ≤ n)
    (bounded : ∀ p, code p < Fintype.card (GrammarLabel (Fin n × Bool) (Fin g) n)) :
    TallySidecar.Fits (factor*logWidth r n) ps₀ := by
  have hn : 1 ≤ n := by have := d.isLt; omega
  have capS : seedSiteCapacity n r q depth ≤ K₀ := by unfold seedBoxCapacity; omega
  have hnH := n_header (n := n) hr hf
  have len := W.seedPositions_length position code siteID edgeID portID c
  have capRoom := W.seedBorn_room position c
  intro k hk
  rcases List.mem_cons.mp hk with he | hk
  · exact he ▸ (len.trans (capS.trans room)).trans_lt hnH
  obtain ⟨p,hp,hk⟩ := List.mem_flatMap.mp hk
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
  let j := W.sidecarEquiv position code siteID edgeID portID c orig₀ i
  have h := W.sidecarEquiv_fields position code siteID edgeID portID c orig₀ i
  change _ = code j.val.1 ∧ _ = j.val.2.val ∧ _ = orig₀+i.val at h
  rcases List.mem_cons.mp hk with h₁ | hk
  · exact h₁ ▸ h.1.symm ▸ (bounded j.val.1).trans_le (label_header_room hn hr hg hf)
  rcases List.mem_cons.mp hk with h₂ | hk
  · rw [h₂,h.2.1]
    have hArg : r*(2*d.val+1)+1 ≤ 2*n*r := by
      have hd : 2*d.val+2 ≤ 2*n := by have := d.isLt; omega
      nlinarith [Nat.mul_le_mul_left r hd]
    have hL : Nat.clog 2 (r*(2*d.val+1)+1) ≤ logWidth r n := by
      rw [Shortening.PublicCapacity.public_logWidth]
      exact Nat.clog_mono_right _ hArg
    apply (j.val.2.isLt.trans_le hL).trans_le (Nat.lt_two_pow_self.le.trans _)
    exact Nat.pow_le_pow_right (by decide) (by simpa using Nat.mul_le_mul_right (logWidth r n) (show 1 ≤ factor by omega))
  have he : k = _ := List.mem_singleton.mp hk
  rw [he,h.2.2]
  have hi := i.isLt.trans_le len
  unfold bottomStride at capRoom
  exact (show orig₀+i.val ≤ K₀ by omega).trans_lt (room.trans_lt hnH)

/-- Any received seed tape satisfying the paper's public common-size bounds
supplies the actual opaque body length and every named metadata integer exactly. -/
theorem seedTape_decoded {w factor : ℕ} (mem : BurstRAM.Memory w) (slot : ℕ)
    (hr : 1 ≤ r) (hg : g ≤ r) (hf : 8 ≤ factor) (room : K₀ ≤ n)
    (lengthRoom : seedDescriptionWidth n r q depth (factor*logWidth r n) body₀ ≤ n)
    (bounded : ∀ p, code p < Fintype.card (GrammarLabel (Fin n × Bool) (Fin g) n))
    (received : ∀ j : Fin (seedDescriptionWidth n r q depth (factor*logWidth r n) body₀), (mem (slot+j.val)).val =
      (W.seedTape position code siteID edgeID portID channelID groupID c (factor*logWidth r n) j).toNat) :
    let H := factor*logWidth r n
    let fs := W.seedStored position code siteID edgeID portID channelID groupID c
    (RoutingISA.CellPacket.Chunk.box slot H (Packet.Source.boxBody fs)).Stored (fun a => (mem a).val) ∧
      DiagonalTallyBits.WordsAt mem (slot+H+body₀) (TallySidecar.words H ps₀) ∧
      (TallySidecar.words H ps₀).map TapeWord.value = TallySidecar.fields ps₀ := by
  intro H fs
  have sent := W.seedTape_delivered position code siteID edgeID portID channelID groupID c mem H slot received
  have hb := W.seedBody_room position code siteID edgeID portID channelID groupID c
  have hs := sidecar_room H body₀ _ (W.seedPositions_length position code siteID edgeID portID c)
  have hlen : H + (Packet.Source.boxBody fs).length ≤ seedDescriptionWidth n r q depth H body₀ :=
    (Nat.add_le_add_left hb H).trans (Nat.le_add_right _ _)
  exact ⟨Packet.Source.box_stored _ slot H fs sent.1 hlen ((Nat.le_add_left _ _).trans hlen |>.trans_lt (lengthRoom.trans_lt (n_header hr hf))),
    sent.2,TallySidecar.words_values H _ (W.seedPositions_fit position code siteID edgeID portID c hr hg hf room bounded)⟩

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomWiredSite
section
/-! # The real weighted query seed's pass condition on the padded work slab

This joins the sparse original box interpreter to the prewired verifier's
tagged seed tables. The chosen internal fine wires are the free variables.
Every padding, cable and use slot satisfies the complete reconstruction
equations. The named uses in the physical bit stream are the ones decoded
by the original source sidecar.
-/

namespace OAI
namespace Computability
namespace BorderVNP

set_option maxHeartbeats 2000000

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse CellAddresses BottomGridBank BottomReports Inherited GridBoxes
open GridPlacement Cover TeamContraction ParseBatch ParseBatchVerifier Prewire
open VPVNP VPVNP.ParseGrammar Diagonal.CellEntries Diagonal.ExternalSew
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)

local notation "Tile₀" => (Fin q → Deck (depth+2))
local notation "cardV" => GridHosts.tileCount q depth
local notation "net₀" => W.routedFine position
local notation "owner₀" => GridPlacement.cell position W.route
local notation "packing₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "liveLane" => GridHosts.wiredLane G cardV Fintype.card_pos
local notation "width₀" => (fun _ : Fin cardV => GridHosts.inputBlockWidth r n q depth)
local notation "cap₀" => seedSiteCapacity n r q depth
local notation "h₀" => seedChannelWidth n r q depth
local notation "rule₀" => W.routedRules position (sidecarReport code)
local notation "pack₀" => W.seedGrouped position
local notation "at₀" => W.seedLane_aligned position

/-- Equality used in the true conditioned prewire tables at each public tile. -/
noncomputable local instance checkedSeedDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _

variable {ns ne np qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))

/-- The actual fine guesses, grouped incidence bits and weighted slots of the
prewired verifier at this cell, with the certified common public capacities. -/
noncomputable def seedSlab : Slab :=
  BottomGridBank.slab (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a) (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a))
    net₀ owner₀ position width₀ order siteID edgeID portID c (fun u => W.routedRules position (sidecarReport code) u.val)
    (3*cap₀) cap₀ (W.seed_stride_le position c) (W.seed_sites_le position c)

local notation "s₀" => W.seedSlab position code siteID edgeID portID c
local notation "fs" => W.nativeFactors position code siteID edgeID portID c
local notation "pr" => W.seedBorn position code siteID edgeID portID channels groups c
local notation "index₀" => publicIndex net₀ owner₀ position packing₀ width₀ order liveLane at₀ edgeID portID channels groups c
local notation "slice₀" => copyInput (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a)
  (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a)) net₀ owner₀ position width₀ order channels groups c
local notation "wire₀" => channelRead (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a)
  (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a)) net₀ owner₀ position width₀ order channels groups c
local notation "port₀" => argumentRead (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a)
  (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a)) net₀ owner₀ position width₀ order liveLane at₀ channels groups c

/-- In the native supplemented box every non-free lane is forced and every copy
has a nonzero tagged seed entry at its true fine assignment. Conversely these
conditions make all original private and public checks pass. -/
theorem seed_checked_iff {Gadget : Type} (copies cursor : ℕ) (bank : ℕ → Bool) (boxes : List (List Factor))
    (z : Fin copies → W.Hidden position) :
    let input := slice₀ copies (s₀).stride bank
    let wires := fun i => wire₀ (input i)
    let args := fun i => port₀ (input i)
    let uses := fun i => trueReports rule₀ owner₀ position (z i) packing₀ c (wires i) (args i)
    let forced := ∀ i : Fin copies, (s₀).Checks (fun k => bank (i.val*(s₀).stride+k))
      (fun k => input i (index₀ k)) (input i) (fun k => bank (cursor+k.val*copies+i.val))
    (∀ (i : Fin copies) (k : Fin (s₀).guessed), bank (i.val*(s₀).stride+k.val) =
      ((guessedWords net₀ owner₀ c edgeID).symm (z i c)) k) →
    (∀ i : Fin copies, NamedAt bank (uses i) copies i.val cursor (sidecar (s₀).orig fs)) →
    (((pr copies).observe bank).isSome = true ∧
      (∀ row ∈ reportRows 0 (s₀).orig cap₀ copies cursor fs, row.Valid boxes bank) ↔
      forced ∧ ∀ i : Fin copies, W.seedTags (Gadget := Gadget) position (z i) c (wires i) (args i) ≠ 0) := by
  intro input wires args uses forced guess names
  have ok := complete_acceptance net₀ owner₀ position packing₀ width₀ order liveLane at₀ siteID edgeID portID
    channels groups c (fun v => W.routedRules position (sidecarReport code) v.val) copies (3*cap₀) cap₀ cursor
    (W.seed_stride_le position c) (W.seed_sites_le position c) bank boxes uses names
  apply ok.trans
  apply and_congr_right
  intro hforced
  have physical (i : Fin copies) : ∀ k : Fin (GridBoxes.stride net₀ owner₀ c),
      bank (i.val*(s₀).stride+k.val) = physicalBits owner₀ position (z i) packing₀ edgeID portID c (wires i) (args i) k :=
    prefix_physical net₀ owner₀ position packing₀ width₀ order liveLane at₀ edgeID portID channels groups c
      (input i) (z i) bank (i.val*(s₀).stride) (guess i) (hforced i).1
  have guardRead (i : Fin copies) (v : {w : (W.routedFine position).Site // owner₀ w = c}) :
      (rule₀ v.val).passes (fun l => bank (i.val*(s₀).stride+(GridBoxes.lane net₀ owner₀ c edgeID portID v l).val)) (uses i) =
        cellRead owner₀ position (z i) packing₀ (guard rule₀ (uses i)) c v (wires i) (args i) :=
    named_guard_read net₀ owner₀ position packing₀ width₀ order liveLane at₀ edgeID portID channels groups c
      rule₀ (uses i) v (input i) (z i) bank (i.val*(s₀).stride) (physical i)
  have alive (i : Fin copies) := W.seed_alive_trueReports (Gadget := Gadget) position (sidecarReport code)
    (sidecarReport_injective code) (z i) c (wires i) (args i)
  constructor
  · rintro ⟨pad,guards⟩ i
    exact (alive i).mpr ⟨pad i,fun v => (guardRead i v).symm.trans (guards i v)⟩
  · intro h
    exact ⟨fun i => ((alive i).mp (h i)).1,fun i v => (guardRead i v).trans (((alive i).mp (h i)).2 v)⟩

open DiagonalTallyCellReports

/-- The true native report tape closes the named-report premise. The birth
view reads its own incidence suffix, while the retained private prefix and
the final count-following report suffix are read at their physical addresses. -/
theorem seed_physical_iff {Gadget : Type} (slot base copies cursor : ℕ)
    (birthBank physicalBank : ℕ → Bool) (boxes : List (List Factor))
    {l : ReportLayout} (out : ReportCell l) (before after : List ReportBundle)
    (z : Fin copies → W.Hidden position) :
    let realCursor := out.privateWires+out.supplied+l.gadgets*l.countWidth+(before.map ReportBundle.useCount).sum
    let bundle := W.seedUseBundle position code siteID edgeID portID channels groups c slot base copies physicalBank
    let input := slice₀ copies (s₀).stride birthBank
    let wires := fun i => wire₀ (input i)
    let args := fun i => port₀ (input i)
    let forced := ∀ i : Fin copies, (s₀).Checks (fun k => birthBank (i.val*(s₀).stride+k))
      (fun k => input i (index₀ k)) (input i) (fun k => birthBank (cursor+k.val*copies+i.val))
    out.bundles = before++bundle::after →
    (∀ k < out.bits.length, physicalBank (out.privateWires+out.supplied+k) = (out.bits[k]?).getD false) →
    (∀ (i : Fin copies) (k : Fin (s₀).stride), physicalBank (base+i.val*(s₀).stride+k.val) =
      birthBank (i.val*(s₀).stride+k.val)) →
    (∀ (i : Fin copies) (rank : Fin (count fs)), birthBank (cursor+rank.val*copies+i.val) =
      physicalBank (realCursor+rank.val*copies+i.val)) →
    (∀ (i : Fin copies) (k : Fin (s₀).guessed), birthBank (i.val*(s₀).stride+k.val) =
      ((guessedWords net₀ owner₀ c edgeID).symm (z i c)) k) →
    (((pr copies).observe birthBank).isSome = true ∧
      (∀ row ∈ reportRows base (s₀).orig cap₀ copies realCursor fs, row.Valid boxes physicalBank) ↔
      forced ∧ ∀ i : Fin copies, W.seedTags (Gadget := Gadget) position (z i) c (wires i) (args i) ≠ 0) := by
  intro realCursor bundle input wires args forced sequence tape workAt use guess
  have rows := reportRows_rebase_iff birthBank physicalBank boxes base (s₀).orig cap₀ copies cursor
    realCursor fs (s₀).reportFits workAt use
  rw [← rows]
  have iffOf (checked : forced) : (((pr copies).observe birthBank).isSome = true ∧
        (∀ row ∈ reportRows 0 (s₀).orig cap₀ copies cursor fs, row.Valid boxes birthBank)) ↔
      forced ∧ ∀ i : Fin copies, W.seedTags (Gadget := Gadget) position (z i) c (wires i) (args i) ≠ 0 := by
    apply W.seed_checked_iff (Gadget := Gadget) position code siteID edgeID portID channels groups c copies cursor
      birthBank boxes z guess
    intro i
    have small : GridBoxes.stride net₀ owner₀ c ≤ (s₀).stride :=
      (W.seed_stride_le position c).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    have physical := prefix_physical net₀ owner₀ position packing₀ width₀ order liveLane at₀ edgeID portID channels groups c
      (input i) (z i) birthBank (i.val*(s₀).stride) (guess i) (checked i).1
    have aligned (k : Fin (GridBoxes.stride net₀ owner₀ c)) :
        physicalBank (base+i.val*(s₀).stride+k.val) =
          physicalBits owner₀ position (z i) packing₀ edgeID portID c (wires i) (args i) k :=
      (workAt i ⟨k.val,k.isLt.trans_le small⟩).trans (physical k)
    have names := W.seedUseBundle_namedAt position code siteID edgeID portID channels groups c slot base copies
      (z i) (wires i) (args i) physicalBank i aligned out before after sequence tape
    apply (namedAt_iff ..).mpr
    intro j
    exact (use i ⟨j.val,by simpa using j.isLt⟩).trans ((namedAt_iff ..).mp names j)
  constructor
  · intro hp
    have checked (i : Fin copies) := accepted_checks net₀ owner₀ position packing₀ width₀ order liveLane at₀
      siteID edgeID portID channels groups c (fun v => W.routedRules position (sidecarReport code) v.val)
      copies (3*cap₀) cap₀ cursor (W.seed_stride_le position c) (W.seed_sites_le position c) birthBank boxes i hp.1 hp.2
    exact (iffOf checked).mp hp
  · intro hp
    exact (iffOf hp.1).mpr hp

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end
