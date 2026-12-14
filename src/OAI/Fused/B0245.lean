-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0227

-- SOURCE OAI.Computability.BorderVNP.PackedGridPublic
section
/-! # A public width and topology independent of the batch network

The public input ordinal fixes each external leaf's tile. A vertex budget suffices
to select a common capacity for all neighbor cables and all batch realizations
of this size, including networks with different private vertex counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open Crossing Finset
open scoped Classical
variable {D : ℕ} {P : Type} {bits : P → ℕ} {G J : Type} [Group G] [Fintype G] [Fintype J]
variable (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) (step : J → G)
variable {n : ℕ} (input : P ≃ Fin n) (order : Fin (Fintype.card G) ≃ G)

/-- Public endpoint-multiplicity budget depending only on the number of slots, the
host size and a common upper bound on the number of fine vertices. -/
def endpointBudget (n s V : ℕ) := 3 * (blockWidth n V + blockWidth s V)

/-- The public grid and external port directory are reconstructed without a fine
network, a choice of private routes, or any of its table entries. -/
def publicGrid (bits : P → ℕ) (s h : ℕ) : Network D P bits where
  Site := G
  Edge := G × J
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src q := q.1
  dst q := q.1 * step q.2
  width _ := cableWidth G (endpointBudget n s (Fintype.card G)) h
  attach p := order (leafSlot (Fintype.card_pos (α := G)) n (input p)).1
  position g := (position g).val
  in_ball g := (position g).property

variable (N : Network D P bits) (inject : Function.Injective N.attach)

/-- The upper bound on the number of fine sites covers the actual number of internal
sites, including when some public blocks are empty. -/
theorem initialLoad_le {s : ℕ} (hv : Fintype.card N.Site ≤ s) :
    N.initialLoad input G ≤ endpointBudget n s (Fintype.card G) := by
  have ht := (Fintype.card_le_of_injective (fun x : N.OtherSite => x.val) Subtype.val_injective).trans hv
  have hh := (gc_mul_ceilDiv (Fintype.card_pos (α := G))).monotone_l ht
  exact Nat.mul_le_mul_left 3 (Nat.add_le_add_left hh _)

omit [Fintype J] in
/-- The private routing certifies the prescribed public cap even when its fine network
uses fewer sites than allowed by the public vertex budget. -/
theorem routed_public (invStep : ∀ j, ∃ k, step k = (step j)⁻¹) {s h : ℕ}
    (hv : Fintype.card N.Site ≤ s)
    (degree : ∀ v, (univ.filter fun e => N.src e = v).card + (univ.filter fun e => N.dst e = v).card ≤ 3)
    (short : ∀ u : G, ∃ w : List J, w.length ≤ h ∧ (w.map step).prod = u) :
    Nonempty (Routed N (N.initialPlace input inject order) step invStep
      (endpointBudget n s (Fintype.card G)) h) := by
  obtain ⟨r⟩ := N.routed_initial step invStep input inject order degree short
  refine ⟨r.walk,fun g => (r.visits g).trans ?_⟩
  have hh := initialLoad_le (G := G) input N hv
  unfold cableWidth
  gcongr

/-- Exposing just the canonical neighbor and leaf names gives exactly this public
layout. Only the private site tables depend on the actual fine circuit. -/
theorem grid_eq_public (s h : ℕ) :
    N.cayleyGrid (N.initialPlace input inject order) position step
      (cableWidth G (endpointBudget n s (Fintype.card G)) h) =
        publicGrid position step input order bits s h := by
  unfold Network.cayleyGrid Network.uniformGrid publicGrid
  congr 1
  funext p
  exact N.initialPlace_attach input inject order p

include inject in
/-- Any bounded-volume degree-three bit network is realized on the common public grid.
One local table per cell works simultaneously for every external input. -/
theorem public_tables {R : Type*} [CommSemiring R] (invStep : ∀ j, ∃ k, step k = (step j)⁻¹)
    {s h : ℕ} (hv : Fintype.card N.Site ≤ s) (unit : ∀ e, N.width e ≤ 1)
    (degree : ∀ v, (univ.filter fun e => N.src e = v).card + (univ.filter fun e => N.dst e = v).card ≤ 3)
    (short : ∀ u : G, ∃ w : List J, w.length ≤ h ∧ (w.map step).prod = u) (table : N.Tables R) :
    ∃ t : (publicGrid position step input order bits s h).Tables R, ∀ x,
      (publicGrid position step input order bits s h).value t x = N.value table x := by
  obtain ⟨r⟩ := routed_public step input order N inject invStep hv degree short
  rw [← grid_eq_public position step input order N inject]
  exact exists_tables position r unit table

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridLocalBounds
section
/-! # Expanded private items per initial grid cell

The original box and its bounded-degree ends cost a constant per fine vertex apart
from its supplied private table description. Each additional routing visit contributes
at most five more expanded items. The public topology charges one descriptor per
directed cable end regardless of the private use of that channel.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open Crossing Shortening Finset
open scoped Classical
variable {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)

private theorem testedWidth_const {E : Type*} [Fintype E] (w : ℕ) (test : E → Prop) :
    testedWidth (fun _ : E => w) test = (univ.filter test).card * w := by
  unfold testedWidth
  rw [← sum_filter, sum_const,nsmul_eq_mul]
  rfl

private theorem testedWidth_le {E : Type*} [Fintype E] (w : E → ℕ) (test : E → Prop) (cap : ℕ)
    (hw : ∀ e, w e ≤ cap) :
    testedWidth w test ≤ (univ.filter test).card * cap := by
  rw [← testedWidth_const]
  apply sum_le_sum
  intro e _
  by_cases hh : test e <;> simp [hh,hw]

/-- A single fine site has at most three wire ends and one external bit port. Its
own box and the payload of its table are charged in the expanded count. -/
theorem fine_site_records [Fintype P] (degree : ∀ v, (univ.filter fun e => N.src e = v).card +
    (univ.filter fun e => N.dst e = v).card ≤ 3) (unit : ∀ e, N.width e ≤ 1)
    (external : ∀ p, bits p ≤ 1) (distinct : Function.Injective N.attach)
    (expanded : Bool) (payload : N.Site → ℕ) (v : N.Site) :
    localRecords N expanded (fun _ => 0) payload (· = v) ≤ 9 + payload v := by
  unfold localRecords
  have hcost {w : ℕ} (hw : w ≤ 1) : recordCost expanded w ≤ 2 := by
    cases expanded with
    | false => simp [recordCost]
    | true => simp [recordCost]; omega
  have hs := testedWidth_le (fun e => recordCost expanded (N.width e)) (fun e => N.src e = v) 2
    (fun e => hcost (unit e))
  have hd := testedWidth_le (fun e => recordCost expanded (N.width e)) (fun e => N.dst e = v) 2
    (fun e => hcost (unit e))
  have hp := testedWidth_le (fun p => recordCost expanded (bits p)) (fun p => N.attach p = v) 2
    (fun p => hcost (external p))
  have h1 : (univ.filter fun p => N.attach p = v).card ≤ 1 :=
    card_le_one.mpr fun _ ha _ hb => distinct ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have hb : testedWidth (fun i => boxCost expanded 0 (payload i)) (· = v) ≤ 1+payload v := by
    simp [testedWidth,boxCost,recordCost]
    cases expanded <;> simp
  apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hb hs) hd) hp).trans
  have hv := degree v
  omega

/-- The leaf block and the evenly distributed internal sites bound the number of
actual original fine vertices in a cell. -/
theorem occupancy_initial {G : Type} [Group G] [Fintype G] {n : ℕ} (input : P ≃ Fin n)
    (distinct : Function.Injective N.attach) (order : Fin (Fintype.card G) ≃ G) (g : G) :
    (univ.filter fun v => N.initialPlace input distinct order v = g).card ≤
      blockWidth n (Fintype.card G) + blockWidth (Fintype.card N.OtherSite) (Fintype.card G) := by
  let ix := N.siteOrder input distinct
  let addr := initialAddress (Fintype.card_pos (α := G)) n (Fintype.card N.OtherSite)
  have he : (univ.filter fun v => N.initialPlace input distinct order v = g).card =
      (univ.filter fun v => (addr v).1 = order.symm g).card := by
    simp only [card_eq_sum_ones,sum_filter]
    rw [← ix.sum_comp (fun a => if (addr a).1 = order.symm g then (1:ℕ) else 0)]
    apply sum_congr rfl
    intro v _
    simp [Network.initialPlace,addr,ix,← Equiv.eq_symm_apply]
  exact he.trans_le (initial_occupancy (Fintype.card_pos (α := G)) n (Fintype.card N.OtherSite) _)

/-- With private table payloads of size at most `w`, the original records cost at most
`9+w` per fine site in the two blocks that were allocated to the cell. -/
theorem original_cell_records [Fintype P] {G : Type} [Group G] [Fintype G] {n : ℕ} (input : P ≃ Fin n)
    (distinct : Function.Injective N.attach) (order : Fin (Fintype.card G) ≃ G) (g : G)
    (degree : ∀ v, (univ.filter fun e => N.src e = v).card + (univ.filter fun e => N.dst e = v).card ≤ 3)
    (unit : ∀ e, N.width e ≤ 1) (external : ∀ p, bits p ≤ 1)
    (expanded : Bool) (payload : N.Site → ℕ) {w : ℕ} (hw : ∀ v, payload v ≤ w) :
    localRecords N expanded (fun _ => 0) payload (fun v => N.initialPlace input distinct order v = g) ≤
      (blockWidth n (Fintype.card G) + blockWidth (Fintype.card N.OtherSite) (Fintype.card G))*(9+w) := by
  let S := univ.filter fun v => N.initialPlace input distinct order v = g
  have he : (fun v => N.initialPlace input distinct order v = g) = (fun v => id v ∈ S) := by
    funext v; simp [S]
  rw [he,localRecords_near]
  calc
    _ ≤ ∑ _v ∈ S, (9+w) := by
      apply sum_le_sum
      intro v _
      exact (fine_site_records N degree unit external distinct expanded payload v).trans
        (Nat.add_le_add_left (hw v) _)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply Nat.mul_le_mul_right
      convert! occupancy_initial N input distinct order g using 2
      congr 2
      exact Subsingleton.elim _ _

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridSlots
section
/-! # The paper's padded block width for the live external slots

The prewired tensor exposes only literal, exterior-link and pin positions. Nevertheless
the block width is computed from the full processor-slot budget `r*n`. Embedding the
live ordinals as an initial segment leaves the unused positions empty. In particular
it introduces neither new graph vertices nor artificial external ports.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open BorderVNP.Packing
open scoped Classical
variable {D n : ℕ} {P G : Type} {bits : P → ℕ} [Group G] [Fintype G]
variable (N : Network D P bits) (input : P ≃ Fin n) (inject : Function.Injective N.attach)
variable (order : Fin (Fintype.card G) ≃ G) (slots : ℕ) (fit : n ≤ slots)

/-- Live leaves occupy the first `n` positions of the public slot space. The remaining
vertices retain their private internal numbering. -/
noncomputable def slotIndex : N.Site ↪ Fin slots ⊕ Fin (Fintype.card N.OtherSite) :=
  (N.siteOrder input inject).toEmbedding.trans
    ((Fin.castLEEmb fit).sumMap (Function.Embedding.refl _))

/-- Actual cell of each fine site using the paper's prescribed number of slots. -/
noncomputable def slotPlace (v : N.Site) : G :=
  order ((initialAddress (Fintype.card_pos (α := G)) slots (Fintype.card N.OtherSite)
    (N.slotIndex input inject slots fit v)).1)

/-- For every live port, the public slot address uses the full block width
`ceil(slots / card G)` and the original live ordinal. -/
theorem slotPlace_attach (p : P) :
    N.slotPlace input inject order slots fit (N.attach p) =
      order (leafSlot (Fintype.card_pos (α := G)) slots ((input p).castLE fit)).1 := by
  unfold slotPlace slotIndex
  simp only [Function.Embedding.trans_apply,Equiv.toEmbedding_apply,siteOrder_attach]
  rfl

end Crossing.Network

namespace Packing.GridPlacement

open Crossing Finset
open scoped Classical
variable {D n : ℕ} {P G J : Type} {bits : P → ℕ} [Group G] [Fintype G]
variable (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) (step : J → G)
variable (input : P ≃ Fin n) (order : Fin (Fintype.card G) ≃ G)

/-- Public host with the exact paper block width, including empty positions at its end. -/
def publicGridSlots [Fintype J] (bits : P → ℕ) (slots : ℕ) (fit : n ≤ slots) (s h : ℕ) :
    Network D P bits where
  Site := G
  Edge := G × J
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src q := q.1
  dst q := q.1 * step q.2
  width _ := cableWidth G (endpointBudget slots s (Fintype.card G)) h
  attach p := order (leafSlot (Fintype.card_pos (α := G)) slots ((input p).castLE fit)).1
  position g := (position g).val
  in_ball g := (position g).property

variable (N : Network D P bits) (inject : Function.Injective N.attach) (slots : ℕ) (fit : n ≤ slots)

/-- A sparse initial segment of live leaves has exactly the same route guarantee as
the full initial slot layout. The vertex budget also bounds all nonleaf blocks. -/
theorem routed_public_slots (invStep : ∀ j, ∃ k, step k = (step j)⁻¹) {s h : ℕ}
    (hv : Fintype.card N.Site ≤ s)
    (degree : ∀ v, (univ.filter fun e => N.src e = v).card + (univ.filter fun e => N.dst e = v).card ≤ 3)
    (short : ∀ u : G, ∃ w : List J, w.length ≤ h ∧ (w.map step).prod = u) :
    Nonempty (Routed N (N.slotPlace input inject order slots fit) step invStep
      (endpointBudget slots s (Fintype.card G)) h) := by
  obtain ⟨p,hp⟩ := CayleyPaths.simple_paths step invStep h short
  let idx := N.slotIndex input inject slots fit
  have hd (v) : (univ.filter fun e => idx (N.src e) = v).card +
      (univ.filter fun e => idx (N.dst e) = v).card ≤ 3 := by
    by_cases used : v ∈ Set.range idx
    · obtain ⟨w,rfl⟩ := used
      simpa only [idx.injective.eq_iff] using degree w
    · have missing (w : N.Site) : idx w ≠ v := fun eq => used ⟨w,eq⟩
      simp [missing]
  have hs (u : G) : (CayleyPaths.sites step invStep p u).card ≤ h+1 := by
    rw [CayleyPaths.sites,List.toFinset_card_of_nodup (p u).nodup_support,(p u).val.length_support]
    exact Nat.succ_le_succ (hp u)
  obtain ⟨mid,hm⟩ := exists_initial_routing order (CayleyPaths.sites step invStep p)
    (fun e => idx (N.src e)) (fun e => idx (N.dst e)) hd hs
  let cell := N.slotPlace input inject order slots fit
  let left := cell ∘ N.src
  let right := cell ∘ N.dst
  refine ⟨fun e => CayleyPaths.route step invStep p (left e) (right e) (mid e),fun g => ?_⟩
  have hOther := (Fintype.card_le_of_injective (fun v : N.OtherSite => v.val) Subtype.val_injective).trans hv
  have hcap : 3*(blockWidth slots (Fintype.card G) + blockWidth (Fintype.card N.OtherSite) (Fintype.card G)) ≤
      endpointBudget slots s (Fintype.card G) := Nat.mul_le_mul_left _ (Nat.add_le_add_left
        ((gc_mul_ceilDiv (Fintype.card_pos (α := G))).monotone_l hOther) _)
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_sum]
  apply (Finset.sum_le_sum fun e _ => Nat.cast_le.mpr (CayleyPaths.count_route step invStep p left right e (mid e) g)).trans
  apply (hm g).trans
  apply le_trans _ (real_bound_le_cableWidth G (endpointBudget slots s (Fintype.card G)) h)
  simp only [Nat.cast_add,Nat.cast_one]
  gcongr

/-- The final geometry, port directory and neighbor widths have precisely their
publicly prescribed values after all the choices of private paths. -/
theorem grid_eq_public_slots [Fintype J] (s h : ℕ) :
    N.cayleyGrid (N.slotPlace input inject order slots fit) position step
      (cableWidth G (endpointBudget slots s (Fintype.card G)) h) =
        publicGridSlots position step input order bits slots fit s h := by
  unfold Network.cayleyGrid Network.uniformGrid publicGridSlots
  congr 1
  funext p
  exact N.slotPlace_attach input inject order slots fit p

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridSlotBounds
section
/-! # Counting the sites retained in the paper's padded initial slots

A live input occupies just one slot in its public block, and each internal site has a
different position in its internal block. A route adds one fine site per ordered visit.
The one-copy directory therefore has at most the two block capacities plus the public
congestion width many fine factors, independently of how the private routes were chosen.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open Crossing Finset
open scoped Classical
variable {D n : ℕ} {P G : Type} {bits : P → ℕ} [Group G] [Fintype G]
variable (N : Network D P bits) (input : P ≃ Fin n) (inject : Function.Injective N.attach)
variable (order : Fin (Fintype.card G) ≃ G) (slots : ℕ) (fit : n ≤ slots)

/-- The public upper vertex budget and the slot budget bound the actual number of old
sites in every padded block. -/
theorem occupancy_slots {s : ℕ} (hv : Fintype.card N.Site ≤ s) (g : G) :
    (univ.filter fun v => N.slotPlace input inject order slots fit v = g).card ≤
      blockWidth slots (Fintype.card G) + blockWidth s (Fintype.card G) := by
  let addr := (N.slotIndex input inject slots fit).trans
    (initialAddress (Fintype.card_pos (α := G)) slots (Fintype.card N.OtherSite))
  let offset (v : {v : N.Site // N.slotPlace input inject order slots fit v = g}) := (addr v.val).2
  have hi : Function.Injective offset := by
    intro a b he
    exact Subtype.ext (addr.injective (Prod.ext (order.injective (a.property.trans b.property.symm)) he))
  have hcard := Fintype.card_le_of_injective offset hi
  have hOther := (Fintype.card_le_of_injective (fun v : N.OtherSite => v.val) Subtype.val_injective).trans hv
  apply le_trans _ (Nat.add_le_add_left ((gc_mul_ceilDiv (Fintype.card_pos (α := G))).monotone_l hOther) _)
  simp only [Fintype.card_subtype,Fintype.card_sum,Fintype.card_fin] at hcard
  convert! hcard using 2
  simp only [blockWidth,Network.OtherSite,Fintype.card_subtype]


variable {G J : Type} [Group G] [Fintype G] {step : J → G} {invStep : ∀ j, ∃ k, step k = (step j)⁻¹}
variable {place : N.Site → G} {k h : ℕ} (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable (r : Routed N place step invStep k h)

/-- The number of fine factors stored in a routed cell is the number of original sites
there plus the exact number of added equality sites along all the ordered walks. -/
theorem routed_site_count (g : G) :
    Fintype.card {v : (N.subdivide (wireRoutes position r)).Site // cell position r v = g} =
      (univ.filter fun v => place v = g).card + ∑ e, (r.walk e).support.count g := by
  rw [Fintype.card_subtype]
  simp only [card_eq_sum_ones,sum_filter]
  erw [Fintype.sum_sum_type]
  congr 1
  erw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro e _
  exact WalkLayout.sum_vertex_hits _ (r.walk e) g

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI
end
