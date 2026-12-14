-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0026b
import OAI.Fused.W0028
import OAI.Fused.B0358
import OAI.Fused.B0360
import OAI.Computability.BorderVNP.PackedBankTerminalScalarBound
import OAI.Computability.BorderVNP.PackedBankPaidScalarBound
import OAI.Fused.W0018a
import OAI.Computability.BorderVNP.ShortenDenseMeasurements
import OAI.Fused.B0242
import OAI.Fused.B0349x0
import OAI.Computability.BorderVNP.PackedBankRoundSchema
import OAI.Computability.BorderVNP.PackedInheritedMergeRows
import OAI.Fused.B0197x1
import OAI.Fused.B0390x1
import OAI.Fused.B0365
import OAI.Fused.B0267
import OAI.Fused.B0322x3

-- SOURCE OAI.Computability.BorderVNP.PackedGridSeedValue
section
/-! # Seed-term survival on the exact native repeated grouped input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank CellAddresses Inherited Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped BigOperators Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {Gadget : Type} (report : WeightSites n g r d → Port)
    {m p qe qa : ℕ} (edgeID : (W.routedFine position).Edge ↪ Fin m) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p)
    (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe) (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa)
    (c : Fin q → Deck (depth+2)) (copies : ℕ)

/-- Use the same equality instance as the actual conditioned deck-grid table. -/
noncomputable local instance seedValueDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "width₀" => fun _ : Fin (GridHosts.tileCount q depth) => GridHosts.inputBlockWidth r n q depth
local notation "lane₀" => GridHosts.wiredLane G (GridHosts.tileCount q depth) Fintype.card_pos
local notation "pack₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "G₀" => W.seedGrouped position
local notation "N₀" => W.routedFine position
local notation "cell₀" => cell position W.route
local notation "H₀" => seedChannelWidth n r q depth
local notation "input₀" => inputWords (BottomRepeat.wide G₀ copies) channelID groupID c

/-- For each copy, the actual native padding/Boolean tests agree with the true
formal seed tag on the wide cable lanes and the grouped processor word supplied
to this physical site. -/
theorem seed_alive_compact (z : W.Hidden position) (i : Fin copies)
    (a : Incident (BottomRepeat.wide G₀ copies) c → Fin (copies*H₀) → Bool)
    (x : ∀ p : Attached (BottomRepeat.wide G₀ copies) c, Fin (copies*width₀ p.val) → Bool) :
    W.seedTags (Gadget := Gadget) position z c (fun e k => a e (finProdFinEquiv (i,k)))
      (argumentWords N₀ cell₀ width₀ order lane₀ (W.seedLane_aligned position) c (fun p k => x p (finProdFinEquiv (i,k)))) ≠ 0 ↔
      publicPad N₀ cell₀ position pack₀ width₀ order channelID groupID c
        (scalarSlice (H := H₀) (src := fun e : (Fin q → Deck (depth+2)) × Direction q => e.1)
          (dst := fun e => e.1*step q (depth+2) e.2) N₀ cell₀ position width₀ order channelID groupID c copies (input₀ a x) i) ∧
      finePass N₀ cell₀ edgeID portID c (fun v => W.routedRules position report v.val) ((guessedWords N₀ cell₀ c edgeID).symm (z c))
        (scalarFine N₀ cell₀ position pack₀ width₀ order lane₀ (W.seedLane_aligned position) edgeID portID channelID groupID c copies (input₀ a x) i) := by
  apply (W.seed_alive (Gadget := Gadget) position report z c _ _).trans
  apply and_congr
  · exact (copy_publicPad N₀ cell₀ position pack₀ width₀ order lane₀ (W.seedLane_aligned position) channelID groupID c copies i a x).symm
  · have hu := copy_supplied_pull N₀ cell₀ position pack₀ width₀ order lane₀ (W.seedLane_aligned position) edgeID portID
      channelID groupID c copies i a x
    have hf := finePass_cellRead N₀ cell₀ position pack₀ z edgeID portID c (W.routedRules position report)
      (fun e k => a e (finProdFinEquiv (i,k))) (argumentWords N₀ cell₀ width₀ order lane₀ (W.seedLane_aligned position) c
        (fun p k => x p (finProdFinEquiv (i,k))))
    exact hf.symm.trans (Iff.of_eq (congrArg (finePass N₀ cell₀ edgeID portID c (fun v => W.routedRules position report v.val)
      ((guessedWords N₀ cell₀ c edgeID).symm (z c))) hu.symm))

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBottomBundleAlive
section
/-! # Survival of the original physically grouped tile on its independent copies -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Tracked

open Crossing Packing.Inherited

/-- Transport of a local table when just the external attachment map is rewritten. -/
theorem cast_attach_read {D exp : ℕ} {Team Param Gadget P : Type} [Fintype Team] [Fintype Param]
    {bits : P → ℕ} (N : Network D P bits) (f : P → N.Site) (eq : N.attach=f)
    (t : Tracked Team Param Gadget exp N) (v : N.Site)
    (a : ∀ e : Incident N v, Fin (N.width e.val) → Bool)
    (x : ∀ p : {p : P // f p=v}, Fin (bits p.val) → Bool) :
    (t.castLayout (M:={N with attach:=f}) (by subst f; rfl)).tags v a x =
      t.tags v a (fun p => x ⟨p.val,(congrFun eq p.val).symm.trans p.property⟩) := by
  subst f
  rfl

end Diagonal.CellEntries.Tracked

namespace Packing.DeckGrid.WiredWitness

open Crossing Inherited GridBoxes GridPlacement BottomGridBank CellAddresses Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew ParseBatch.Prewire
open scoped BigOperators Classical

set_option maxHeartbeats 1800000
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {Gadget : Type} (c : Fin q → Deck (depth+2)) {copies : ℕ}

/-- Use the finite-site equality of the actual routed seed table. -/
noncomputable local instance seedDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "width₀" => fun _ : Fin (GridHosts.tileCount q depth) => GridHosts.inputBlockWidth r n q depth
local notation "lane₀" => GridHosts.wiredLane G (GridHosts.tileCount q depth) Fintype.card_pos
local notation "G₀" => W.seedGrouped position
local notation "N₀" => W.routedFine position
local notation "cell₀" => cell position W.route
local notation "H₀" => seedChannelWidth n r q depth

/-- A genuine bundled table is nonzero exactly when every copy passes on
its original private fine wires and the addressed slices of the actual supplied word. -/
theorem bundle_alive_compact (z : Fin copies → W.Hidden position)
    (a : Incident (BottomRepeat.wide G₀ copies) c → Fin (copies*H₀) → Bool)
    (x : ∀ p : Attached (BottomRepeat.wide G₀ copies) c, Fin (copies*width₀ p.val) → Bool) :
    (W.bundle (Gadget := Gadget) position copies z).tags c a x ≠ 0 ↔
      ∀ i : Fin copies, W.seedTags (Gadget := Gadget) position (z i) c (fun e k => a e (finProdFinEquiv (i,k)))
        (argumentWords N₀ cell₀ width₀ order lane₀ (W.seedLane_aligned position) c (fun p k => x p (finProdFinEquiv (i,k)))) ≠ 0 := by
  let attached := (wiredGrid G q depth order position).attach
  have attach_eq : (W.seedGrid position).attach=attached :=
    funext fun p => (W.seedLane_aligned position p).symm
  let part := fun i : Fin copies => (W.seed (Gadget := Gadget) position (z i)).tags c
    (fun e k => a e (finProdFinEquiv (i,k)))
    (fun p _ => x ⟨(lane₀ p.val).1,(GridHosts.wired_aligned G q depth order position p.val).trans p.property⟩
      (finProdFinEquiv (i,(lane₀ p.val).2)))
  change (∏ i, part i) ≠ 0 ↔ _
  simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const]
  apply forall_congr' fun i => ?_
  apply Iff.of_eq
  apply congrArg (· ≠ 0)
  exact Tracked.cast_attach_read (W.seedGrid position) attached attach_eq
    ⟨W.seedTags (Gadget := Gadget) position (z i),W.seedWords position (z i)⟩ c _ _

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSeedSignFree
section
/-! # The initial physical verifier batch stores only positive factors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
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

/-- All private factors emitted by the prewired original seed bank at a genuine
Cayley cell, for any copy count, have a positive local observation. -/
theorem seedBorn_signFree (copies : ℕ) :
    (W.seedBorn position code siteID edgeID portID channelID groupID c copies).SignFree := by
  apply born_signFree

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankFreshScalarBound
section
/-! # A common numerical word bound at every actual birth in a crossing round -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep Shortening.SeedIntervals Shortening.StaticRows InheritedProfile
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The fixed identity determines the coefficient, and the numerical birth
bound grows linearly in the expanded tile load and the old bin population. -/
theorem birthScalarLimit_le (M B : ℕ) :
    birthScalarLimit e M B ≤ (birthWordCoefficient e + 8)*(BankCharges.bound e+1)*(M+B+1) := by
  unfold birthScalarLimit birthCapacity
  ring_nf
  omega

/-- The count of any old bin fits the public old edge count times its largest
width, including all the live old cables when empty rows are retained. -/
theorem population_le_edge_budget {P : Type*} {S : Type} {bits : P → ℕ} (N : Network D P bits)
    (bin : N.Edge → Option S) (a : S) {E W : ℕ}
    (he : Fintype.card N.Edge ≤ E) (hw : ∀ i, N.width i ≤ W) : count N bin a ≤ E*W := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (f := N.width) (g := fun _ => W) (fun i _ => hw i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  exact (population_le_total N bin a).trans (hs.trans (Nat.mul_le_mul_right W he))

variable [NeZero D] {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    {T : Type*} (tile : (output e p bin perm positive first q).layout.Site → T) (prior payload : p.layout.Site → ℕ)
    (M : ℕ) (cap : BirthTileCap e p bin perm positive first q tile prior payload M) (hm : 0 < m)
    (a : S) {ns ne np : ℕ} (siteID : (output e p bin perm positive first q).layout.Site ↪ Fin ns)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (binName : S → ℕ) (position : e.Entry → ℕ) (B : ℕ) (pool : ∀ s, count p.layout bin s ≤ B)

include cap hm pool in
/-- The concrete replay can use a single uniform scalar bound on the origin,
every terminal and every paid site actually inserted by the round. -/
theorem roundSites_fresh_scalarBound (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)
    (v : TemplateSite e) :
    (roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts (.inr ⟨a,v⟩)).ScalarBound
      (birthScalarLimit e M B) := by
  rcases v with _ | t | ⟨i,v⟩
  · exact origin_scalarBound e p bin perm positive first q tile prior payload M cap hm a siteID edgeID portID B
  · exact terminal_scalarBound e p bin perm positive first q tile prior payload M cap a siteID edgeID portID binName B pool hm t
  · exact paid_scalarBound e p bin perm positive first q tile prior payload M cap hm a i v edgeID portID position B

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankLocalPopulation
section
/-! # Local old-bin populations from the true output tile capacities

Each assigned old cable is counted at its source. The sewn layout retains
the full width there, distributed over the actual bands and hooks. The
measured old midpoint places every such source in a bounded neighborhood
of the bin's tile. This also bounds the old ordinal of an empty hook row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.SeedIntervals Shortening.CombiningStep Epoch InheritedBank
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
local notation3 "G" => (output e p bin perm positive first q).layout

/-- Every bit of the original bin is present at one of its retained source
incidences in the chosen region, including loops and cables split across bands. -/
theorem population_le_sewn_region (prior payload : (G).Site → ℕ) (test : (G).Site → Prop) (a : S)
    (hsrc : ∀ z, bin z = some a → test (.inl (p.layout.src z))) :
    count p.layout bin a ≤ localRecords G true prior payload test := by
  classical
  let sourceMass (v : p.layout.Site) := ∑ z, if bin z = some a ∧ p.layout.src z = v then p.layout.width z else 0
  have partition : (∑ v, sourceMass v) = count p.layout bin a := by
    rw [count_eq_sum]
    unfold sourceMass
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    by_cases h : bin z = some a <;> simp [h]
  let charge (v : (G).Site) := localRecords G true prior payload (· = v)
  have hsource (v : p.layout.Site) : sourceMass v ≤ if test (.inl v) then charge (.inl v) else 0 := by
    by_cases ht : test (.inl v)
    · rw [ite_eq_left ht]
      have hinc : sourceMass v ≤ incidentWidth p.layout v := by
        unfold sourceMass incidentWidth
        rw [←Finset.sum_subtype (s := Finset.univ.filter (fun z : p.layout.Edge =>
          p.layout.src z = v ∨ p.layout.dst z = v)) (p := fun z => p.layout.src z = v ∨ p.layout.dst z = v)
          (fun z => by simp) p.layout.width, Finset.sum_filter]
        apply Finset.sum_le_sum
        intro z _
        split_ifs <;> simp_all
      apply hinc.trans ((output_incidentWidth_le e p bin perm positive first q v).trans _)
      have hi := payload_incoming_le G prior payload (.inl v) (· = .inl v) rfl
      exact ((Nat.le_add_right _ _).trans_eq (incoming_eq_widths G (.inl v)).symm).trans
        ((Nat.le_add_left _ _).trans hi)
    · rw [ite_eq_right ht]
      apply Nat.le_zero.mpr
      apply Finset.sum_eq_zero
      intro z _
      split
      · next hz => exact False.elim (ht (hz.2 ▸ hsrc z hz.1))
      · rfl
  let region := Finset.univ.filter test
  have repr : (fun z => id z ∈ region) = test := by funext z; simp [region]
  have hr := localRecords_near G true prior payload id region
  rw [repr] at hr
  calc count p.layout bin a = ∑ v, sourceMass v := partition.symm
       _ ≤ ∑ v, if test (.inl v) then charge (.inl v) else 0 := Finset.sum_le_sum (fun v _ => hsource v)
       _ ≤ ∑ z : (G).Site, if test z then charge z else 0 :=
         Finset.sum_le_sum_of_injOn (fun v : p.layout.Site => (Sum.inl v : (G).Site)) Sum.inl_injective.injOn
           (fun _ _ => Finset.mem_univ _) (fun _ _ => le_rfl) (fun _ _ _ => Nat.zero_le _)
       _ = ∑ z ∈ region, localRecords G true prior payload (fun w => id w = z) := by simp only [region,Finset.sum_filter,charge,id_eq]
       _ = localRecords G true prior payload test := hr.symm

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Shortening Shortening.CombiningStep Shortening.SeedIntervals Shortening.StaticRows
  Epoch Packing Packing.Inherited Packing.InheritedProfile
open private nearby_tiles from OAI.Fused.B0242
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {I B : Type} [Fintype I] [Fintype B]

/-- The neighbor count is fixed before all depths and all measured stages.
The conclusion bounds the original, pre-clipping bin population by the
*output* tile's physical expanded cap. -/
theorem measured_population_cap (h : ℝ) : ∃ V : ℕ, ∀ {k d d' : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (hk : 0 < k) (child : Fin k → PlacedPack D P bits K I d) (s : Stage m B d' child)
    {ν u v : ℝ} (_measure : s.Measurements hk h ν u v) (q : s.Index e)
    (prior payload : s.input.layout.Site → ℕ) (M : ℕ),
    BirthTileCap e s.input s.label s.perm s.orient (0,false) q
      (fun z => productTileName d' ((s.result e q).site z)) prior payload M →
    ∀ a, count s.input.layout s.label a ≤ V*M := by
  obtain ⟨V,hV⟩ := nearby_tiles (I := I) (ρ := h)
  refine ⟨V,?_⟩
  intro k d d' P _ bits hk child s ν u v measure q prior payload M cap a
  obtain ⟨near,hcard,hnear⟩ := hV d'
  let G := (s.result e q).pack.layout
  let tile (z : G.Site) := productTileName d' ((s.result e q).site z)
  let old : G.Site → ℕ := Sum.elim prior (fun _ => 0)
  let pay : G.Site → ℕ := Sum.elim payload (fun z => bankUses e (blocks s.input.layout s.label s.perm m z.1) (q z.1).val z.2)
  have sources (c : s.input.layout.Edge) (hc : s.label c = some a) : tile (.inl (s.input.layout.src c)) ∈ near a.1 := by
    obtain ⟨_,ht,hd⟩ := measure.midpoint c a hc
    have hlen := s.placed.bin_length c a hc
    have fit := (measure.fits.1 a).2
    have close : dist (s.placed.old (s.input.layout.src c)) (measure.oldMid c) ≤ h := by
      rw [dist_comm]
      linarith only [hd,hlen,fit]
    exact ht ▸ hnear _ _ close
  have hr := population_le_sewn_region e s.input s.label s.perm s.orient (0,false) q old pay (fun z => tile z ∈ near a.1) a sources
  apply (hr.trans_eq (localRecords_near G true old pay tile (near a.1))).trans
  have bound := Finset.sum_le_sum (s := near a.1) (fun t _ => cap t)
  exact bound.trans (by simpa using Nat.mul_le_mul_right M (hcard a.1))

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedPlacementBoxes
section
/-! # Relative one-copy factors in all physically generated site programs

Bottom staging replaces weighted unary tests by relative truth tables and
explicit incidence checks. Paid births use a gadget table, and selector
births have an empty one-copy list. Retention adds only compressed equalities.
These constructors justify leaving all private table bytes in place when
the actual site programs are relocated into the merged cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse Crossing Shortening Shortening.StaticRows Shortening.CombiningStep

/-- Every table in this persistent site uses only factor-relative addresses. -/
def Site.RelativeBoxes (s : Site) : Prop :=
  ∀ fs ∈ s.boxes, ∀ f ∈ fs, ∀ off, f.shift off = f

/-- Relative stored factors supply the relocation law for every visited copy and local entry. -/
theorem Site.RelativeBoxes.reachable {s : Site} (h : s.RelativeBoxes) (off : ℕ) :
    ∀ o ∈ s.directory.occurrences, o.factor.shift off = o.factor := by
  intro o ho
  obtain ⟨r,_,hread⟩ := List.mem_flatMap.mp ho
  cases r with
  | box id base copies stride =>
    change o ∈ (List.range copies).flatMap (fun i => (s.boxes.getD id []).map
      (fun f => (⟨f,base+i*stride,i⟩ : Occurrence))) at hread
    obtain ⟨_,_,hin⟩ := List.mem_flatMap.mp hread
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hin
    by_cases hi : id < s.boxes.length
    · rw [List.getD_eq_getElem s.boxes [] hi] at hf
      exact h _ (List.getElem_mem hi) f hf off
    · rw [List.getD_eq_default s.boxes [] (Nat.le_of_not_gt hi)] at hf
      cases hf
  | _ => cases hread

/-- Moving an existing site through another cut layer reuses its original relative factors. -/
theorem Site.RelativeBoxes.retain {s : Site} (h : s.RelativeBoxes) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).RelativeBoxes := h

/-- The sparse birth constructors preserve the relative-address property across each selected round. -/
theorem roundSites_relative {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool)
    (first : Fin D × Bool) (q : Counts e p bin perm) (binName : S → ℕ) (position : e.Entry → ℕ)
    {ns ne np : ℕ} (siteID : (output e p bin perm positive first q).layout.Site ↪ Fin ns)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice) (rel : ∀ v, (old v).RelativeBoxes)
    (v : (output e p bin perm positive first q).layout.Site) :
    (roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts v).RelativeBoxes := by
  change SiteShape e p S at v
  rcases v with v|⟨a,(_|t|⟨i,v⟩)⟩
  · exact rel v
  · intro fs hf; cases hf
  · intro fs hf; cases hf
  · intro fs hf f hmem off
    change fs ∈ [[PaidBox.tableFactor e position i v]] at hf
    obtain rfl := List.mem_singleton.mp hf
    obtain rfl := List.mem_singleton.mp hmem
    rfl

end Packing.Inherited

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes Inherited
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)

/-- Every bottom birth uses only relative factor tables after staging all weighted sources. -/
theorem born_relative (copies capFine capReport : ℕ) :
    (born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
      copies capFine capReport).RelativeBoxes := by
  intro fs hfs f hf off
  obtain rfl := List.mem_singleton.mp hfs
  exact stored_shift N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v
    rules capFine capReport off f hf

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedMergedPacket
section
/-! # Field read of the fully merged site packet at its actual physical assignment

Sites are sorted by sparse public site ID. Their one-copy lists are concatenated
in that order; each site's first box is exactly the length of the preceding
lists. The packet contains the physical records and compressed incidence ties.
A finite-field power scan against its genuine reported bits therefore reads the
product of the true local field factors for this assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Placement

open CellSparse CellAddresses Crossing
open scoped Classical

variable {D M np ns : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
    {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin M)
    (portID : P ↪ Fin np) (state : N.Site → Site)

private abbrev Owned := {v : N.Site // cell v = c}

/-- Owned fine sites in ascending sparse row-ID order. -/
noncomputable def orderedSites : List (Owned N cell c) :=
  let id : Owned N cell c ↪ Fin ns := (Function.Embedding.subtype _).trans siteID
  let _ := LinearOrder.lift' id id.injective
  Finset.univ.sort

private theorem allSites (v : Owned N cell c) : v ∈ orderedSites N cell c siteID := by
  simp [orderedSites]

/-- The box table actually stored for this cell. -/
noncomputable def cellBoxes := (orderedSites N cell c siteID).flatMap (fun u => (state u.val).boxes)

/-- First box ordinal of a fine site in the merged cell. -/
noncomputable def boxBase (v : N.Site) : ℕ :=
  let sites := orderedSites N cell c siteID
  if h : cell v = c then ((sites.take (sites.idxOf ⟨v,h⟩)).flatMap (fun u => (state u.val).boxes)).length else 0

private theorem boxes_split (v : Owned N cell c) :
    ∃ pre post : List (List Factor), pre.length = boxBase N cell c siteID state v.val ∧
      cellBoxes N cell c siteID state = pre ++ (state v.val).boxes ++ post := by
  let vs := orderedSites N cell c siteID
  let j := vs.idxOf v
  have hj : j < vs.length := List.idxOf_lt_length_iff.mpr (allSites N cell c siteID v)
  let fs := fun u : Owned N cell c => (state u.val).boxes
  refine ⟨(vs.take j).flatMap fs,(vs.drop (j+1)).flatMap fs,?_,?_⟩
  · rw [boxBase,dite_eq_left v.property]
  · have eq := List.take_append_drop j vs
    rw [List.drop_eq_getElem_cons hj,show vs[j] = v from List.getElem_idxOf hj] at eq
    change vs.flatMap fs = (vs.take j).flatMap fs ++ fs v ++ (vs.drop (j+1)).flatMap fs
    simpa only [List.flatMap_append,List.flatMap_cons,List.append_assoc] using (congrArg (List.flatMap fs) eq.symm)

/-- Every locally stored box ordinal lies inside the physical cell table. -/
theorem boxBase_fits (v : Owned N cell c) :
    boxBase N cell c siteID state v.val + (state v.val).boxes.length ≤ (cellBoxes N cell c siteID state).length := by
  obtain ⟨pre,post,h,eq⟩ := boxes_split N cell c siteID state v
  rw [←h,eq,List.length_append,List.length_append]
  omega

/-- Reading an actual rebased ordinal retrieves its original private table bytes. -/
theorem boxBase_read (v : Owned N cell c) (j : ℕ) (hj : j < (state v.val).boxes.length) :
    (cellBoxes N cell c siteID state).getD (boxBase N cell c siteID state v.val+j) [] = (state v.val).boxes.getD j [] := by
  obtain ⟨pre,post,h,eq⟩ := boxes_split N cell c siteID state v
  rw [←h,eq,List.append_assoc,List.getD_append_right _ _ _ _ (Nat.le_add_right ..),Nat.add_sub_cancel_left,
    List.getD_append _ _ _ _ hj]

variable [Fintype P]

/-- The concrete per-cell directory containing all live site rows, one-copy boxes and report addresses. -/
noncomputable def packet (reports : List (List ℕ)) : Directory :=
  Directory.mergeSites (orderedSites N cell c siteID) (fun v => (state v.val).boxes)
    (siteRows N cell c siteID edgeID portID state (boxBase N cell c siteID state)) reports

variable (hs : ∀ v, (state v).incoming = incoming N v) (loc : ∀ v, (state v).Local)
    (schema : ∀ v, (state v).Schema) (relative : ∀ v, (state v).RelativeBoxes)
    {K : Type*} [Field K] [Fintype K]
    (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c (fun v => (state v).size)) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool)

private noncomputable abbrev full (tail : List Bool) := lookup (bank N cell c (fun v => (state v).size) g a x ++ tail)

include hs loc schema relative in
/-- The emitted packet, with arbitrary trailing report operands, reads the true product
of physical site contributions exactly when the aggregate count bits match. -/
theorem checked_packet (reports : List (List ℕ)) (values : Fin reports.length → K) (tail : List Bool) :
    let D := packet N cell c siteID edgeID portID state reports
    let b := full N cell c state g a x tail
    MergeField.checked D b values = if MergeField.Matches D b then
      ∏ v : Owned N cell c, siteFactor N cell c siteID edgeID portID state (fun _ => fieldWeight (FieldPowers.entry values))
        (cellBoxes N cell c siteID state) (boxBase N cell c siteID state) g x v a else 0 := by
  dsimp only
  let sites := orderedSites N cell c siteID
  let base := boxBase N cell c siteID state
  let merged := cellBoxes N cell c siteID state
  let val := FieldPowers.entry values
  let fac := fun v : Owned N cell c => siteFactor N cell c siteID edgeID portID state (fun _ => fieldWeight val) merged base g x v a
  have eq := MergeField.checked_merge sites (fun v => (state v.val).boxes)
    (siteRows N cell c siteID edgeID portID state base) reports (full N cell c state g a x tail) values
  refine eq.trans (if_congr Iff.rfl ?_ rfl)
  have parts : (sites.map (fun v => MergeField.guarded val
        ⟨merged,siteRows N cell c siteID edgeID portID state base v,[]⟩ (full N cell c state g a x tail))).prod =
      (sites.map fac).prod := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro v _
    exact guarded_siteRows N cell c siteID edgeID portID state hs g a x val merged base loc
      (fun u r hr => (schema u r hr).1) (boxBase_fits N cell c siteID state) (boxBase_read N cell c siteID state)
      (fun u => (relative u.val).reachable _) v tail
  refine parts.trans ?_
  have nodup : sites.Nodup := by apply Finset.sort_nodup
  have whole : sites.toFinset = Finset.univ := by apply Finset.sort_toFinset
  exact (List.prod_toFinset fac nodup).symm.trans (congrArg (Finset.prod · fac) whole)

include hs loc schema relative in
/-- At the uniquely installed physical staging tape, the actual packet reads all earlier
private choices, preserving each rejection, sign and paid-entry value in the merged product. -/
theorem checked_install (reports : List (List ℕ)) (values : Fin reports.length → K) (tail : List Bool)
    (work : Work N cell c state) :
    let D := packet N cell c siteID edgeID portID state reports
    let a := install N cell c siteID edgeID portID state hs g x work
    let b := full N cell c state g a x tail
    MergeField.checked D b values = if MergeField.Matches D b then
      ∏ v : Owned N cell c, ((state v.val).observe (Inherited.bits (work v)
        (canonical N cell c edgeID portID v g x ∘ Fin.cast (hs v.val)))).elim 0 (fieldWeight (FieldPowers.entry values))
      else 0 := by
  dsimp only
  let a := install N cell c siteID edgeID portID state hs g x work
  let val := FieldPowers.entry values
  refine (checked_packet N cell c siteID edgeID portID state hs loc schema relative g a x reports values tail).trans
    (if_congr Iff.rfl (Finset.prod_congr rfl (fun v _ => ?_)) rfl)
  exact siteFactor_install N cell c siteID edgeID portID state hs g x (fun _ => fieldWeight val)
    (cellBoxes N cell c siteID state) (boxBase N cell c siteID state) loc (fun u r hr => (schema u r hr).1)
    (boxBase_fits N cell c siteID state) (boxBase_read N cell c siteID state)
    (fun u => (relative u.val).reachable _) work v

include hs loc schema relative in
/-- Every full slab tape outside the unique installed image contributes zero, for
arbitrary declared count words and even when its private factor reads succeed. -/
theorem checked_uninstalled (reports : List (List ℕ)) (values : Fin reports.length → K) (tail : List Bool)
    (bad : install N cell c siteID edgeID portID state hs g x (extract N cell c siteID state a) ≠ a) :
    MergeField.checked (packet N cell c siteID edgeID portID state reports) (full N cell c state g a x tail) values = 0 := by
  have missing := mt (install_iff N cell c siteID edgeID portID state hs g x (cellBoxes N cell c siteID state) a).mp bad
  obtain ⟨v,hv⟩ := not_forall.mp missing
  rw [checked_packet N cell c siteID edgeID portID state hs loc schema relative g a x reports values tail]
  split
  · apply Finset.prod_eq_zero (Finset.mem_univ v)
    unfold siteFactor
    rw [ite_eq_right hv]
  · rfl

end Packing.Inherited.Placement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedMergedEnds
section
/-! # Merged cell readback on the independently opened cube endpoints

The external vector orders the source end, destination end and exterior
port lanes of this cell. Combining it with the true raw work choice gives
the sparse private contribution on the original network, even when the two
opened packet ends differ. The installed physical tape uses the forced
incidence words, and the checker reads its count operands on that tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Placement

open CellSparse CellAddresses Crossing Cube.Physical Cube.Physical.NativeAssignments
open scoped Classical

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {C : Type} [DecidableEq C] (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns)
    (edgeID : N.Edge ↪ Fin M) (portID : P ↪ Fin np) (state : N.Site → Site)

variable (ports : Ports bits) (ends : Bool → LiveBit N cell → Bool)

private noncomputable def delivered (u : Supplied N cell c) : Fin (suppliedWidth N cell c u) → Bool :=
  match u with
  | .inl e => fun j => ends (decide (cell (N.src e.val.val) ≠ c)) ⟨e.val,j⟩
  | .inr p => ports p.val

/-- Flatten all independently delivered cable endpoints and external ports into the cell's supplied order. -/
noncomputable def endSupply : Fin (suppliedSize N cell c) → Bool :=
  (suppliedWords N cell c edgeID portID).symm (delivered N cell c ports ends)

/-- The per-cell raw vector comprises the original internal cables and only the prior site work bits. -/
abbrev RawWork := ∀ c, Fin (externalBase N cell c (fun u => (state u).work)) → Bool

variable (raw : RawWork N cell state)

private noncomputable abbrev wires (v : C) := privateWires N cell (fun u => (state u).work) v (raw v)

/-- The original shared internal cable values extracted at the exact finite cell addresses. -/
noncomputable def insideOfRaw (v : C) : N.InsideAssignment cell v := guessedWords N cell v edgeID (wires N cell state raw v)

/-- All original per-site choices from the raw work part of this cell. -/
noncomputable def workOfRaw : Work N cell c state :=
  siteWords N cell c siteID (fun u => (state u).work)
    (privateStaging N cell (fun u => (state u).work) c (raw c))

private theorem supplied_at (u : Supplied N cell c) (j : Fin (suppliedWidth N cell c u)) :
    endSupply N cell c edgeID portID ports ends (suppliedOrdinal N cell c edgeID portID u j) =
      delivered N cell c ports ends u j :=
  congrFun (congrFun ((suppliedWords N cell c edgeID portID).apply_symm_apply (delivered N cell c ports ends)) u) j

private theorem wire_ends (v : {v : N.Site // cell v = c}) (e : Incident N v.val) (j : Fin (N.width e.val)) :
    (wire N cell c edgeID portID v e j).elim (wires N cell state raw c) (endSupply N cell c edgeID portID ports ends) =
      siteWord N cell v.val e (insideOfRaw N cell edgeID state raw) ends j := by
  by_cases hc : cell (N.src e.val) = cell (N.dst e.val)
  · have hsrc : cell (N.src e.val) = c := by
      rcases e.property with h|h
      · exact (congrArg cell h).trans v.property
      · exact hc.trans ((congrArg cell h).trans v.property)
    have transport (f : N.Edge) (c' : C) (h : cell (N.src f) = c') (same : cell (N.src f) = cell (N.dst f)) (k : Fin (N.width f)) :
        insideOfRaw N cell edgeID state raw c' ⟨f,h,same.symm.trans h⟩ k =
        insideOfRaw N cell edgeID state raw (cell (N.src f)) ⟨f,rfl,same.symm⟩ k := by subst c'; rfl
    simp only [wire,siteWord,dite_eq_left hc]
    exact transport e.val c hsrc hc j
  · have dir : cell (N.src e.val) ≠ c ↔ N.src e.val ≠ v.val := by
      constructor
      · intro h he; exact h ((congrArg cell he).trans v.property)
      · intro h he
        rcases e.property with hit|hit
        · exact h hit
        · exact hc (he.trans ((congrArg cell hit).trans v.property).symm)
    simp only [wire,siteWord,dite_eq_right hc,Sum.elim_inr]
    have hr := supplied_at N cell c edgeID portID ports ends (.inl ⟨⟨e.val,hc⟩,
      e.property.imp (fun h => (congrArg cell h).trans v.property) (fun h => (congrArg cell h).trans v.property)⟩) j
    exact hr.trans (congrArg (fun b => ends b ⟨⟨e.val,hc⟩,j⟩) (Bool.decide_congr dir))

/-- The true packed local input vector agrees with the original site's independent
source/destination read at every incidence ordinal. -/
theorem canonical_ends (v : {v : N.Site // cell v = c}) :
    canonical N cell c edgeID portID v (wires N cell state raw c) (endSupply N cell c edgeID portID ports ends) =
    inputWords N edgeID portID v.val (fun e => siteWord N cell v.val e (insideOfRaw N cell edgeID state raw) ends)
      (fun p => ports p.val) := by
  unfold canonical
  congr 1
  · funext e j
    exact wire_ends N cell c edgeID portID state ports ends raw v e j
  · funext p j
    exact supplied_at N cell c edgeID portID ports ends (.inr ⟨p.val,(congrArg cell p.property).trans v.property⟩) j

variable {K : Type*} [Field K] [Fintype K] (hs : ∀ v, (state v).incoming = incoming N v)
    (loc : ∀ v, (state v).Local) (schema : ∀ v, (state v).Schema) (relative : ∀ v, (state v).RelativeBoxes)

include loc schema relative in
/-- Full signed packet/scanner result on the installed version of every actual raw work
tape, with independently routed cube ends and the real supplied exterior port bits. -/
theorem checked_raw (reports : List (List ℕ)) (values : Fin reports.length → K) (tail : List Bool) :
    let g := wires N cell state raw c
    let x := endSupply N cell c edgeID portID ports ends
    let work := workOfRaw N cell c siteID state raw
    let a := install N cell c siteID edgeID portID state hs g x work
    let b := lookup (bank N cell c (fun v => (state v).size) g a x ++ tail)
    let D := packet N cell c siteID edgeID portID state reports
    MergeField.checked D b values = if MergeField.Matches D b then
      ∏ v : {v : N.Site // cell v = c},
        ((state v.val).observe (Inherited.bits (work v) (fun j => inputWords N edgeID portID v.val
          (fun e => siteWord N cell v.val e (insideOfRaw N cell edgeID state raw) ends)
          (fun p => ports p.val) (Fin.cast (hs v.val) j)))).elim 0 (fieldWeight (FieldPowers.entry values))
      else 0 := by
  intro g x work a b D
  have eq := checked_install N cell c siteID edgeID portID state hs loc schema relative g x reports values tail work
  refine eq.trans (if_congr Iff.rfl (Finset.prod_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun v _ => ?_)) rfl)
  have h := canonical_ends N cell c edgeID portID state ports ends raw v
  exact congrArg (fun f : Fin (incoming N v.val) → Bool =>
    ((state v.val).observe (Inherited.bits (work v) (f ∘ Fin.cast (hs v.val)))).elim 0 (fieldWeight (FieldPowers.entry values))) h

end Packing.Inherited.Placement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalOwnedCellProduct
section
/-! # The true raw field weight as the product over the owned private cells

Once the checked shared and local packet payloads are fixed, each host cell
uses only its own flat private vector. Its incoming lanes read its own end
of each delivered crossing, together with its actual supplied public ports.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldSiteDirectory

open Crossing Packing Packing.Inherited Packing.CellAddresses BorderVNP.Cube
open Cube.Physical Cube.Physical.NativeAssignments Cube.Scatter.Assignment
open scoped BigOperators Classical

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

variable {D m teams : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] {T : N.Tables F} (S : FieldSiteDirectory N T) (L : FieldPacketPlan N F)
  (siteID : N.Site ↪ Fin m)
  (owners : (Packet L.dimension L.alphabet L.blocks → Selector L.dimension L.alternatives L.copies) →
    Fin L.alphabet → Fin teams)

private abbrev Route := Routed (b := L.bitWidth) (s := L.supply) owners

/-- The independently routed bits, which have the same values for every
choice of private inside wires and sparse work tapes. -/
def cubeInputs (q : Route L owners) :
    CubeTerm (Packet L.dimension L.alphabet L.blocks) (SingleSlot L.dimension L.alphabet L.blocks (L.copies*L.bitWidth))
      L.dimension L.bitWidth L.copies L.alternatives L.supply D :=
  let u := q.1
  let z := (payloadEquiv (D := D) (b := L.bitWidth) (s := L.supply) u).symm
    (lookup q.2)
  (z.1,z.2.1,⟨u,z.2.2⟩)

/-- Source and destination end values read by the true incidence serializer. -/
def routedEnds (q : Route L owners) (side : Bool) (bit : LiveBit N L.cell) : Bool :=
  let z := cubeInputs L owners q
  readEnd z.1 z.2.1 side (L.slot bit)

/-- A true raw assignment identifies its original sparse work words and
originally shared local wires without reconstructing any other cell. -/
theorem routed_read (q : Route L owners) (raw : S.FlatWork L) :
    S.routedRawEquiv L siteID owners (q,raw) =
      (S.workOfFlat L siteID raw,
        (Placement.insideOfRaw N L.cell S.edgeID S.site raw,cubeInputs L owners q)) := rfl

/-- The factor of one physical host cell at its flat vector and delivered ends. -/
noncomputable def rawCell (x : Ports bits) (q : Route L owners) (c : L.Cell)
    (g : Fin (externalBase N L.cell c S.workWidth) → Bool) : F :=
  let inner := privateWires N L.cell S.workWidth c g
  let incoming := Placement.endSupply N L.cell c S.edgeID S.portID x (routedEnds L owners q)
  let works := siteWords N L.cell c siteID S.workWidth (privateStaging N L.cell S.workWidth c g)
  ∏ v : {v : N.Site // L.cell v = c},
    ((S.site v.val).observe (Inherited.bits (works v)
      ((Placement.canonical N L.cell c S.edgeID S.portID v inner incoming) ∘ Fin.cast (S.incoming v.val)))).elim 0
        (fieldWeight S.values)

/-- Unused slot ends are checked exactly in the locations opened by the
selected packet layout. -/
def pinsPass (q : Route L owners) : Prop :=
  let z := cubeInputs L owners q
  ∀ a ∉ Set.range L.slot, readEnd z.1 z.2.1 false a = false ∧ readEnd z.1 z.2.1 true a = false

/-- At a fixed public packet and private routing choice, the full sparse
host factorizes into independent physical owned-cell operands and the cube scalars. -/
theorem pathValue_eq_cells (x : Ports bits) (q : Route L owners) (raw : S.FlatWork L) :
    let a := S.routedRawEquiv L siteID owners (q,raw)
    S.pathValue L x a.2 a.1 =
      (if pinsPass L owners q then ∏ c, S.rawCell L siteID owners x q c (raw c) else 0) *
        cubeTermWeight L.table (fun _ _ => 1) (cubeInputs L owners q) := by
  intro a
  dsimp only [a]
  rw [S.routed_read L siteID owners q raw]
  unfold pathValue hostValue
  congr 1
  dsimp only
  unfold pinsPass
  split_ifs with ok
  · rw [← Fintype.prod_fiberwise L.cell (fun v => S.siteValue L x
      (Placement.insideOfRaw N L.cell S.edgeID S.site raw,cubeInputs L owners q) v (S.workOfFlat L siteID raw v))]
    apply Finset.prod_congr rfl
    intro c _
    unfold rawCell
    apply Finset.prod_congr (Finset.ext fun _ => by simp)
    intro v _
    have word := Placement.canonical_ends N L.cell c S.edgeID S.portID S.site x (routedEnds L owners q) raw v
    have work := S.workOfFlat_cell L siteID raw c v
    unfold siteValue input
    rw [work]
    exact congrArg (fun f => ((S.site v.val).observe (Inherited.bits
      (siteWords N L.cell c siteID S.workWidth (privateStaging N L.cell S.workWidth c (raw c)) v)
      (f ∘ Fin.cast (S.incoming v.val)))).elim 0 (fieldWeight S.values)) word.symm
  · rfl

/-- The cells' native private computations can sum independently once
their received payloads have been fixed. -/
theorem sum_flat_cells (x : Ports bits) (q : Route L owners) :
    (∑ raw : S.FlatWork L, let a := S.routedRawEquiv L siteID owners (q,raw)
      S.pathValue L x a.2 a.1) =
      (if pinsPass L owners q then ∏ c, ∑ g, S.rawCell L siteID owners x q c g else 0) *
        cubeTermWeight L.table (fun _ _ => 1) (cubeInputs L owners q) := by
  simp_rw [S.pathValue_eq_cells L siteID owners x q]
  rw [← Finset.sum_mul]
  by_cases ok : pinsPass L owners q
  · simp only [ite_eq_left ok]
    rw [Fintype.prod_sum]
  · simp only [ite_eq_right ok,Finset.sum_const_zero]

end FiniteDiagonal.FieldSiteDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorMergedSite
section
/-! # The actual merged finite cell packet and its bit-major field reports -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Merged

open VPVNP Crossing Packing Packing.CellAddresses Packing.Inherited CellSparse
open FiniteDiagonal.CellTrace RoutingISA RoutingISA.CompactMachine
open scoped BigOperators Classical

variable {D M np ns : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns)
  (edgeID : N.Edge ↪ Fin M) (portID : P ↪ Fin np) (state : N.Site → Site)

/-- The actual physical owned-cell table treated as one inherited site. Its
private extent contains the real within-cell wires and all fully staged
work slabs, and its external extent contains just the delivered endpoints. -/
noncomputable def site : Site :=
  let D := Placement.packet N cell c siteID edgeID portID state []
  ⟨externalBase N cell c (fun v => (state v).size),suppliedSize N cell c,D.boxes,[D.records]⟩

/-- The synthetic site's directory is exactly the real rebased and merged
geometry packet before supplying its finite scalar-report addresses. -/
theorem directory_eq :
    (site N cell c siteID edgeID portID state).directory =
      Placement.packet N cell c siteID edgeID portID state [] := by
  simp [site,Site.directory,Site.rows,Placement.packet,Directory.mergeSites]

/-- Attaching the chronological bit-major report metadata does not change
any inherited box byte or private wire interval. -/
theorem report_directory (scalars digits : ℕ) :
    PackedSite.directory (site N cell c siteID edgeID portID state) scalars digits =
      Placement.packet N cell c siteID edgeID portID state
        (Reports.fields (site N cell c siteID edgeID portID state).size scalars digits) := by
  unfold PackedSite.directory
  rw [directory_eq]
  rfl

section
variable {F : Type*} [Field F] [Fintype F] (s : Site) (digits : ℕ)

/-- The actual compact native validator inputs, including the chronological
bit-major scalar report after the original delivered fields. -/
noncomputable def validator (x : Fin s.incoming → Bool) (report : Fin (Fintype.card F) → Fin digits → Bool) : CellInput :=
  ⟨PackedSite.directory s (Fintype.card F) digits,s.work,PackedSite.external s x report⟩

/-- The actual field product read by the fixed scalar routine from this
particular matrix of count bits. -/
noncomputable def reportScalar (report : Fin (Fintype.card F) → Fin digits → Bool) : F :=
  ∏ v, (Fintype.equivFin F).symm v ^ FieldPowers.digits (List.ofFn (report v))

/-- Summing the signed validator times the real scalar-return value over
all physical reports restores exactly the original site's full value. -/
theorem sum_validator (locality : s.Local) (x : Fin s.incoming → Bool)
    (range : ∀ (g : Fin s.work → Bool) obs, s.observe (Inherited.bits g x) = some obs → ∀ j ∈ obs.filterMap Prod.snd, j < Fintype.card F)
    (fit : ∀ (g : Fin s.work → Bool) obs, s.observe (Inherited.bits g x) = some obs → (obs.filterMap Prod.snd).length < 2^digits) :
    (∑ report : Fin (Fintype.card F) → Fin digits → Bool,
      ((validator s digits x report).weight : F) * reportScalar digits report) =
      s.value (fieldWeight (FieldPowers.entry (Fintype.equivFin F).symm)) x := by
  change (∑ report : Fin (Fintype.card F) → Fin digits → Bool,
    ((∑ g : Fin s.work → Bool, (PackedSite.directory s (Fintype.card F) digits).weight
      (lookup (List.ofFn g ++ PackedSite.external s x report)) : ℤ) : F) * reportScalar digits report) = _
  simp only [Int.cast_sum,Finset.sum_mul,reportScalar]
  rw [Finset.sum_comm]
  have eq := PackedSite.site_field (F := F) s (digits := digits) locality x range fit
  simpa only [Compact.assignmentTails_sum] using eq

end
end FiniteEvaluator.Merged

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalPublicTerms
section
/-! # Contracting the independent private work in each received public term

Once the epoch, selector words and the delivered and co-located payloads
are fixed, the finite-field validator and scalar calls can sum each cell's
private work independently. The selected scalar table entries at cube
vertices are then read in the actual team visit order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube Cube.Physical Cube.Scatter.Assignment Physical.NativeAssignments
open FiniteEvaluator.CubeVisits
open scoped BigOperators Classical

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S)

/-- The checked words at the interface between routed data preparation
and the independent owned-cell private computations. -/
abbrev Public (R : ℕ) :=
  {z : Routed.Words L.dimension L.alphabet (Fin (R+1)) // Routed.Accepts L.bitWidth L.supply (V.owners R) z}

/-- Recovered selected packets and physically routed bits for a public word. -/
noncomputable def readPublic (R : ℕ) (z : V.Public R) := (Routed.wordsEquiv (V.owners R) L.bitWidth L.supply).symm z

/-- The assigned public factor after summing all genuine private cell work. -/
noncomputable def publicValue (R : ℕ) (x : Ports bits) (z : V.Public R) : F :=
  let q := V.readPublic R z
  (if FieldSiteDirectory.pinsPass L (V.owners R) q then
    ∏ c, ∑ g, S.rawCell L V.siteID (V.owners R) x q c g else 0) *
      cubeTermWeight L.table (fun _ _ => 1) (FieldSiteDirectory.cubeInputs L (V.owners R) q)

/-- Full scalar contraction over only the public and delivered choices,
with all signed and field-valued local work summed in its own physical cell. -/
theorem value_eq_public (R : ℕ) (x : Ports bits) :
    let e := Routed.wordsEquiv (V.owners R) L.bitWidth L.supply
    letI := Fintype.ofEquiv _ e
    N.value T x = ∑ z : V.Public R, V.publicValue R x z := by
  intro e
  let : Fintype (V.Public R) := Fintype.ofEquiv _ e
  rw [S.value_eq_raw_sum L V.siteID (V.owners R) x,Fintype.sum_prod_type]
  refine Eq.trans ?_ (e.symm.sum_comp (fun q =>
    (if FieldSiteDirectory.pinsPass L (V.owners R) q then
      ∏ c, ∑ g, S.rawCell L V.siteID (V.owners R) x q c g else 0) *
        cubeTermWeight L.table (fun _ _ => 1) (FieldSiteDirectory.cubeInputs L (V.owners R) q))).symm
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro q _
  exact S.sum_flat_cells L V.siteID (V.owners R) x q

/-- The true owner of a host cell at the physically chosen coordinate. -/
noncomputable def cellOwner (R : ℕ) (z : V.Public R) (c : L.Cell) : Fin (R+1) :=
  let q := V.readPublic R z
  V.owners R q.1 (L.label c (chosen L.bitWidth L.supply q.1))

/-- Product of the contracted host cells and all cube scalar visits of one
team, in the actual owned-vertex enumeration. -/
noncomputable def ownedPublicValue (R : ℕ) (entry : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
    (x : Ports bits) (z : V.Public R) (u : Fin (R+1)) : F :=
  let q := V.readPublic R z
  let a := FieldSiteDirectory.cubeInputs L (V.owners R) q
  let visits := teamList (chosen L.bitWidth L.supply q.1) L.blocks (V.owners R q.1) u
  (∏ c : {c : L.Cell // V.cellOwner R z c = u}, ∑ g, S.rawCell L V.siteID (V.owners R) x q c.val g) *
    ∏ j : Fin visits.length, selected entry a visits[j]

/-- Every physical team contributes its host cells and cube vertices once
at the selected public word. Any failing unused-bit test contributes zero. -/
theorem public_eq_owned (R : ℕ) (entry : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
    (same : ∀ p, L.table p = entry) (x : Ports bits) (z : V.Public R) :
    V.publicValue R x z =
      if FieldSiteDirectory.pinsPass L (V.owners R) (V.readPublic R z) then
        ∏ u, V.ownedPublicValue R entry x z u else 0 := by
  let q := V.readPublic R z
  let a := FieldSiteDirectory.cubeInputs L (V.owners R) q
  unfold publicValue
  dsimp only
  split_ifs with hp
  · simp only [ownedPublicValue,Finset.prod_mul_distrib]
    apply congrArg₂ (· * ·)
    · exact (Fintype.prod_fiberwise (V.cellOwner R z) (fun c => ∑ g, S.rawCell L V.siteID (V.owners R) x q c g)).symm
    · have ht : L.table = fun _ => entry := funext same
      rw [ht]
      exact (cube_product (chosen L.bitWidth L.supply q.1) (V.owners R q.1) entry a).symm
  · exact zero_mul _

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI
end
