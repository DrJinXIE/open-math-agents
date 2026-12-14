-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0100
import OAI.Fused.W0001b
import OAI.Fused.W0057
import OAI.Fused.W0091
import OAI.Fused.W0099

-- SOURCE OAI.Computability.BorderVNP.PackedBankWiredSeedState
section
/-! # The actual signed verifier birth programs on the named bottom state -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Cover Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Packing Packing.DeckGrid Packing.PhysicalEpochs
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction GridPlacement Shortening.PreparedBins
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar Inherited BottomGridBank BottomReports DeckGrid.WiredWitness
open private siteCap_instance from OAI.Fused.W0100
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
noncomputable local instance wiredSeedDeckEq {q l : ℕ} : DecidableEq (Fin q → Deck (l+2)) := Classical.decEq _

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local notation "bw" => fun _ : Fin tiles => GridHosts.inputBlockWidth r n axes d
local notation "lane" => GridHosts.wiredLane G tiles Fintype.card_pos
local notation "pk" => routedPacking position W.route (fun _ => le_rfl)
local notation "degree" => Fintype.card (Direction axes)
local notation "H₀" => seedChannelWidth n r axes d
local notation "K₀" => seedBoxCapacity n r axes d degree
local notation "S₀" => seedSiteCapacity n r axes d
local notation "channels" => Shortening.PublicCapacity.Rows.edge (groupedGridRows G axes d order position copies)
local notation "groups" => Equiv.toEmbedding (Equiv.refl (Fin tiles))
local notation "L₀" => seedBundle G axes d order position copies
local notation3 (prettyPrint := false) "born" v => W.seedBorn position tag siteID edgeID portID channels groups v copies

/-- The signed fine program stores its staged verifier rules and native grammar
report suffix at the very beginning of each routed lineage. -/
noncomputable def wiredSeedPrograms : Site.Programs L₀ := fun v => Site.Lineage.start (born v) rfl

local notation "pr" => wiredSeedPrograms W position tag siteID edgeID portID copies

variable {w : ℕ} (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (words : Pins S (d+1) (SelectedSchedule.boundary S (d+1)) w 0 → Bool)
local notation "state₀" => seedState S G d order position copies table words

/-- Present the signed verifier's native lineages in the saved seed state's
layer-zero port enumeration. -/
noncomputable abbrev wiredSeedStatePrograms :
    Site.Programs (seedState S G d order position copies table words).pack.layout :=
  changePrivateInstance _ (wiredSeedPrograms W position tag siteID edgeID portID copies)

/-- Public and full compiler tile budgets and the scalar invariant for the
true signed seed, including its grammar sidecar and copied verifier work. -/
theorem wiredSeedStatePrograms_bounds (dB : ℕ) :
    let programs := wiredSeedStatePrograms S W position tag siteID edgeID portID copies table words
    SiteCap (state₀).route programs.bankFields false (seedPublicBase degree) ∧
    SiteCap (state₀).route programs.fullFields true (baseMass degree K₀ H₀ copies dB) ∧
    ∀ v, (programs v).program.ScalarBound (max (max 2 (max copies K₀)) (max 1 (programs v).program.size)) := by
  intro programs
  let route := seedRoutes S G d order position copies table
  let coord := GridShape.coordinate (d := d+1) (factorEnum D).symm
  let fields := W.seedFields position tag siteID edgeID portID channels groups copies dB
  obtain ⟨oldPub,oldFull⟩ := W.seedFields_siteCap position tag siteID edgeID portID channels groups copies dB table route coord
    (seed_origin S G d order position copies table)
  let outer := portFintype (P := Fin tiles) (k := fan S) (b := 0)
  refine ⟨?_,?_,?_⟩
  · apply siteCap_instance (f := Fin.fintype tiles) (g := outer) route pr false false (seedPublicBase degree)
    intro tile
    have fit := publicRecords_le L₀ pr (fields false) (fun _ => le_rfl) (fun v => reduceMove (d+1) (route.origin v) = tile)
    exact (Nat.add_le_add_left fit 1).trans (oldPub tile)
  · apply siteCap_instance (f := Fin.fintype tiles) (g := outer) route pr true true (baseMass degree K₀ H₀ copies dB)
    intro tile
    have fit := fullRecords_le L₀ pr (fields true) true (fun _ => ⟨le_rfl,Nat.le_add_right ..⟩)
      (fun v => reduceMove (d+1) (route.origin v) = tile)
    exact (Nat.add_le_add_left fit 1).trans (oldFull tile)
  · intro v
    let fine := W.routedFine position
    let N := W.seedGrouped position
    let rules := fun u : {u : fine.Site // cell position W.route u = v} => W.routedRules position (sidecarReport tag) u.val
    let stride := bottomStride (3*S₀+incoming N v) S₀
    have h : (born v).ScalarBound (max 2 (max copies (max stride (born v).size))) := born_scalarBound fine (cell position W.route) position pk bw order lane (W.seedLane_aligned position)
      siteID edgeID portID channels groups v rules copies (3*S₀) S₀
    have room := W.seedBorn_room position v
    have bound : stride ≤ K₀ := (Nat.le_add_left _ _).trans room
    intro a ha
    change a ∈ (born v).markedWords at ha
    have z := h a ha
    change a.2 ≤ max (max 2 (max copies K₀)) (max 1 (born v).size)
    omega

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedWiredSeedTagModels
section
/-! # The initial grouped seed models every tagged term in the selected history

The finite-port enumeration changes at the initial epoch. The same native
work predicate and tagged observations are read at the actual returned edge
rows and the original tile ordinals.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Cover Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Packing Packing.DeckGrid Packing.PhysicalEpochs
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction GridPlacement Shortening.PreparedBins
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar Inherited BottomGridBank BottomReports DeckGrid.WiredWitness
open Diagonal.CellEntries Inherited.Site.Programs
open scoped Classical
set_option maxHeartbeats 2200000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {R r t pins link inner n g d : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {key : Fin g}
    {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np) (copies : ℕ)

/-- Use the same deck-site equality as the original sparse seed checker. -/
noncomputable local instance tagModelsDeckEq {q l : ℕ} : DecidableEq (Fin q → Deck (l+2)) := Classical.decEq _

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local notation "channels" => Shortening.PublicCapacity.Rows.edge (groupedGridRows G axes d order position copies)
local notation "groups" => Equiv.toEmbedding (Equiv.refl (Fin tiles))
local notation "L₀" => seedBundle G axes d order position copies

variable {Gadget : Type} (number : Gadget ↪ ℕ) (z : Fin copies → W.Hidden position)
local notation3 "tags" => (W.bundle (Gadget := Gadget) position copies z).tags
local notation3 "pred" => fun c => W.seedBirthPredicate position tag siteID edgeID portID c z

omit [NeZero D] in
/-- All the sparse programs installed on the grouped source grid model the
true bundled tags on the original row-major cable and port order. -/
theorem wiredSeedPrograms_tagModels :
    TagModels L₀ channels groups (wiredSeedPrograms W position tag siteID edgeID portID copies)
      tags number pred := by
  intro c a x
  exact ⟨W.seedTagRead position tag siteID edgeID portID channels groups c number z a x⟩

open BorderVNP.Epoch.Round
attribute [local instance] portFintype

variable {w : ℕ} (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K)
    (words : Pins S (d+1) (SelectedSchedule.boundary S (d+1)) w 0 → Bool)

local notation3 (prettyPrint := false) "a₀" => seedState S G d order position copies table words
local notation3 "states" => wiredSeedStatePrograms S W position tag siteID edgeID portID copies table words

/-- The saved initial machine, including its actual returned row names and
layer-zero finite-port enumeration, reads every hidden tuple correctly. -/
theorem wiredSeedStatePrograms_tagModels :
    TagModels (a₀).pack.layout (a₀).rows.edge groups states tags number pred := by
  let outer := portFintype (k := fan S) (b := 0) (P := Fin tiles)
  have actual := wiredSeedPrograms_tagModels W position tag siteID edgeID portID copies number z
  have changed := TagModels.changePrivate (Fin.fintype tiles) outer L₀ channels groups
    (wiredSeedPrograms W position tag siteID edgeID portID copies) tags number pred actual
  exact @TagModels.renumber _ _ _ _ outer _ _ _ L₀ channels groups states tags number pred _ _ changed (a₀).rows.edge groups
    (congrArg Shortening.PublicCapacity.Shape.edges (gridShape_zero S d)) rfl
    (seedState_rows S G d order position copies table words).2 (fun _ => rfl)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankFullHistory
section
/-! # The full stored compiler load on actual enriched terminal sites -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Packing
open scoped Classical

private theorem tested_le {A : Type*} [Fintype A] {f g : A → ℕ} (h : ∀ v, f v ≤ g v) (test : A → Prop) :
    testedWidth f test ≤ testedWidth g test := by
  apply Finset.sum_le_sum
  intro v _
  by_cases hv : test v
  · simpa only [hv,ite_true] using h v
  · simp [hv]

/-- The expanded local compiler load bounds either mode on the identical stored fields. -/
theorem localRecords_le_true {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (ex : Bool) (prior payload : N.Site → ℕ) (test : N.Site → Prop) :
    localRecords N ex prior payload test ≤ localRecords N true prior payload test := by
  have c (n : ℕ) : recordCost ex n ≤ recordCost true n := by cases ex <;> simp [recordCost]
  unfold localRecords
  apply Nat.add_le_add _ (tested_le (fun v => c (bits v)) _)
  apply Nat.add_le_add _ (tested_le (fun v => c (N.width v)) _)
  exact Nat.add_le_add (tested_le (fun v => Nat.add_le_add_left (c (payload v)) (prior v)) _)
    (tested_le (fun v => c (N.width v)) _)

end Shortening

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited PhysicalEpochs
open scoped Classical BorderVNP.Epoch.Cube
open private cap_reindex from OAI.Computability.BorderVNP.PackedSiteRecords
attribute [local instance] portFintype
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

namespace EnrichedOuter

universe u

variable {S} {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ} {shape : ℕ → PublicCapacity.Shape}
    {W : ℕ → Type} [∀ j, Fintype (W j)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start}

namespace Epoch

variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows) (number : e.Entry → ℕ)
    (c : Fin (fan S) → Admissible good t) (old : ∀ j, Site.Programs (c j).val.pack.layout)

/-- The genuine terminal programs charge every one-copy factor table and resolved sweep
to the larger bottom budget, through subdivision, both cable sorts and the final route. -/
theorem privatePrograms_fullCap (ex : Bool) (B : ℕ) (hchild : ∀ j, SiteCap (c j).val.route (old j).fullFields ex B)
    (q : E.F.Hist (E.run c).flat) :
    SiteCap (E.term c q).val.route (E.privatePrograms rows c old number q).fullFields ex (S.publicProgramFactor*B) := by
  let run := E.run c
  let leaf := E.installedPrivatePrograms rows c old
  let data := fun i => (leaf i).fullFields
  let init := 1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*B
  have hfan : 0 < fan S := pow_pos S.positiveFanIn _
  have hb : 0 < B := (Nat.add_pos_left (by decide : 0 < 1) _).trans_le (hchild ⟨0,hfan⟩ 1)
  have start := E.installedPrivatePrograms_full_within rows c old ex B hchild
  have raw := E.F.flatPrivatePrograms_fullRecords E.saveNames rows number (fun i => (S.source.pattern i).record)
    E.records ex init (by dsimp [init]; positivity) run.flat data leaf (fun _ _ => ⟨le_rfl,le_rfl⟩) start q (run.output.out q)
  let pr := E.privatePrograms rows c old number q
  let fields : RecordData (E.term c q).val.pack.layout := pr.fullFields
  let tested (f : Fintype (Port (fan S) P (t+1))) := @SiteCap D K _ _ f _ _ _ _ (E.term c q).val.pack
    (E.term c q).val.route fields ex (S.publicProgramFactor*B)
  apply (congrArg tested (Subsingleton.elim (portFintype (P := P) (k := fan S) (b := t+1))
    (instFintypeProd (Fin (fan S)) (Port (fan S) P t)))).mpr
  apply (cap_reindex (run.output.out q).routes.flatten (levels S deep ht).2.1 _ ex _).mpr
  intro tile
  exact (raw tile).trans_eq (by unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor epochRecordFactor; dsimp only [init]; ring)

end Epoch

namespace Machine

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)

variable (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)

private theorem stepCap (ex : Bool) : M.StepCapacity rows number Site.staticNodes S.publicProgramFactor ex :=
  fun n hn c old B cap => (M n hn).privatePrograms_fullCap (rows n hn) number c old ex B cap

/-- Each attained history fits the full stored bottom budget with the fixed complete
epoch multiplier, including every retained one-copy factor table. -/
theorem historyPrivatePrograms_fullCap (ex : Bool) (B : ℕ) (hbase : SiteCap bottom.val.route base.fullFields ex B)
    (n : ℕ) (hn : n≤T) (q : (packHistory bottom M.epoch n).Index) :
    SiteCap ((packHistory bottom M.epoch n).term q).val.route
      (M.historyPrivatePrograms rows number bottom base n hn q).fullFields ex (S.publicProgramFactor^n*B) :=
  M.historyPrivatePrograms_weightedCap rows number Site.staticNodes S.publicProgramFactor ex bottom base
    (M.stepCap rows number ex) B hbase n hn q

/-- Full stored and expanded data remain on the same physical site after flattening. -/
theorem terminalPrivatePrograms_fullCap (ex : Bool) (B : ℕ) (hbase : SiteCap bottom.val.route base.fullFields ex B)
    (q : (packHistory bottom M.epoch T).Index) :
    let state := ((packHistory bottom M.epoch T).term q).val
    let pr := M.terminalPrivatePrograms rows number bottom base q
    SiteCap state.route.flatten pr.fullFields ex (S.publicProgramFactor^T*B) :=
  M.terminalPrivatePrograms_weightedCap rows number Site.staticNodes S.publicProgramFactor ex bottom base
    (M.stepCap rows number ex) B hbase q

/-- The actual static and expanded compiler loads at any final coded tile, including
vacant tiles. The single starting budget is for the complete expanded bottom data. -/
theorem terminalPrivatePrograms_fullLoad (B : ℕ) (hbase : SiteCap bottom.val.route base.fullFields true B)
    (q : (packHistory bottom M.epoch T).Index) (code : (Cube D → Deck (depth S start T+1)) ↪ ℕ) (c : ℕ) (ex : Bool) :
    let state := ((packHistory bottom M.epoch T).term q).val
    let N := (flattenPack T state.pack).layout
    let pr := M.terminalPrivatePrograms rows number bottom base q
    let tile := fun v => reduceMove (depth S start T) (state.route.origin v)
    1+localRecords N ex (fun v => (pr v).program.staticNodes) (fun v => (pr v).program.expandedLoad)
      (fun v => code (tile v) = c) ≤ S.publicProgramFactor^T*B := by
  intro state N pr tile
  have bound := M.terminalPrivatePrograms_fullCap rows number bottom base true B hbase q
  have hx := localRecords_le_true N ex pr.fullFields.prior pr.fullFields.payload (fun v => code (tile v) = c)
  apply (Nat.add_le_add_left hx 1).trans
  by_cases h : ∃ t, code t = c
  · obtain ⟨t,rfl⟩ := h
    simp only [Function.Embedding.apply_eq_iff_eq]
    exact bound t
  · have empty (v : N.Site) : code (tile v) ≠ c := fun eq => h ⟨_,eq⟩
    simp only [localRecords,testedWidth,empty,ite_false,Finset.sum_const_zero,Nat.add_zero]
    exact (Nat.le_add_right 1 _).trans (bound 1)

end Machine
end EnrichedOuter
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end
