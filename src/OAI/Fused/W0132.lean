-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0123
import OAI.Computability.BorderVNP.PackedHistoryNormalizedGridBirth
import OAI.Fused.W0082
import OAI.Fused.W0098
import OAI.Fused.W0112
import OAI.Fused.W0113
import OAI.Fused.B0357
import OAI.Fused.W0020
import OAI.Fused.W0079
import OAI.Fused.W0121
import OAI.Fused.W0104b
import OAI.Fused.B0360
import OAI.Fused.W0094
import OAI.Fused.B0339

-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkBottomPrepSeed
section
/-! # Width words of the true routed verifier at the grouped seed -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.WorkWords Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open Shortening.PreparedBins TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar SelectedSchedule
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
open private endPin seedFit from OAI.Fused.W0123
set_option maxHeartbeats 500000
set_option maxRecDepth 3000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} {G : Wiring teams r time pins link inner n Edge}

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "w" => 60*TeamScales.logWidth r n
local notation "B" => boundary S (d+1)
local notation "O" => Pins S (d+1) B w 0
local notation "size₀" => seedSiteCapacity n r axes d
local notation "cap" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local notation "extent" => copies*GridHosts.inputBlockWidth r n axes d
local notation "data₀" => AddressCircuit.ProductSlots axes (depth S (d+1) 0+1)
local notation "header" => WorkWords.grouped tiles extent

variable {σ : Type} [Fintype σ] (base : Frame σ (Pins S (d+1) (boundary S (d+1)) (60*TeamScales.logWidth r n) 0))

variable (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    [Fintype Edge] {g : ℕ} {len : Fin n} {state : Fin g} (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np) (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K)
local notation3 (prettyPrint := false) "channels" => (groupedGridRows G axes d order position copies).edge
local notation "groups" => Equiv.toEmbedding (Equiv.refl (Fin tiles))
local notation3 (prettyPrint := false) "birth" v => W.seedBorn position tag sites edges ports channels groups v copies

/-- The actual private program at each grouped original row, presented in the finite port
enumeration of the outer machine at its initial epoch. -/
noncomputable def seedBirthPrograms (words : O → Bool) :
    Site.Programs (seedState S G d order position copies table words).pack.layout :=
  fun v => Site.Lineage.start (birth v) (incoming_instances (seedBundle G axes d order position copies) v
    (f := Fin.fintype tiles) (g := portFintype (k := fan S) (b := 0) (P := Fin tiles)))

/-- The actual one-copy stride and incidence area are both paid by the seed's box capacity. -/
theorem seedBirthPrograms_fit (words : O → Bool) (room : copies*(2*cap) < 2^w) (v : Fin axes → Deck (d+2)) :
    ((seedBirthPrograms S order position W tag sites edges ports table words v).program).size < 2^w := by
  let N := W.seedGrouped position
  let stride := BottomReports.bottomStride (3*size₀+incoming N v) size₀
  have cap₀ : stride ≤ cap := (Nat.le_add_left _ _).trans (W.seedBorn_room position v)
  have hi : incoming N v ≤ stride := by unfold stride BottomReports.bottomStride; omega
  change copies*stride + incoming (BottomRepeat.wide N copies) v < _
  rw [incoming_wide,← Nat.mul_add]
  exact (Nat.mul_le_mul_left copies (show stride + incoming N v ≤ 2*cap by omega)).trans_lt room

/-- Starting at a ready geometric seed, the augmented frame reads its real routed birth
programs and the grouped exterior header simultaneously, on every private input. -/
theorem seedWidthFrame_reads (x : σ → Bool) (budget : ℕ → ℕ)
    (good : Good (S := S) (start := d+1) (shape := B) («w» := w) (bits := fun _ : Fin tiles => extent) budget 0
      (seedState S G d order position copies table (base.eval x)))
    (room : copies*(2*cap) < 2^w) :
    let a := seedState S G d order position copies table (base.eval x)
    WidthReads (S := S) (start := d+1) (shape := B) («w» := w) (t := 0) (bits := fun _ : Fin tiles => extent) a
      (seedBirthPrograms S order position W tag sites edges ports table (base.eval x))
        ((seedWidthFrame S plan base).eval x) ∧
      (header).Reads a.pack.layout a.rows.site (Function.Embedding.refl _) := by
  intro a
  let N := W.seedGrouped position
  let boxes := fun v => W.seedStored position tag sites edges ports channels groups v
  have hp := seed_header_reads (d := d) (copies := copies) S G order position table (base.eval x)
  have wf := (seed_widths S plan).fit
  have full (j : Fin (B 0).sites) : j ∈ Set.range a.rows.site := by
    let u := Fin.cast (congrArg Shape.sites (gridShape_zero S d)) j
    exact ⟨a.pack.layout.attach u, Fin.ext ((seedState_rows S G d order position copies table (base.eval x)).1 u)⟩
  have geo := BottomPrep.frame_geometry (Geo := O) (Data := data₀) (V := (B 0).sites) (E := (B 0).edges)
    («w» := w) (n := tiles) base (endPin (n := n) (r := r) (d := d) S) header (seedFit S plan)
    (fun _ => true) copies (3*size₀) size₀ x
  refine ⟨⟨geo,fun b => ?_⟩,hp⟩
  let stride (v : N.Site) := BottomReports.bottomStride (3*size₀+incoming N v) size₀
  let amount (v : N.Site) := if b then copies*stride v+incoming (BottomRepeat.wide N copies) v else copies*stride v
  have fitted (v : N.Site) : copies*stride v + incoming (BottomRepeat.wide N copies) v < 2^w :=
    seedBirthPrograms_fit S order position W tag sites edges ports table (base.eval x) room v
  have h := BottomPrep.frame_covers (Geo := O) (Data := data₀) (V := (B 0).sites) (E := (B 0).edges)
    («w» := w) (n := tiles) base (endPin (n := n) (r := r) (d := d) S) header (seedFit S plan)
    (fun _ => true) copies (3*size₀) size₀
    N a.rows.site a.rows.edge a.dummy (Function.Embedding.refl _) boxes x good.ready.names hp wf
    (fun j => iff_of_true rfl (full j))
    fitted b
  change Covers a.rows.site amount (assignedColumn b) ((seedWidthFrame S plan base).eval x) at h ⊢
  exact h

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkBottomPrepPlan
section
/-! # A public width initializer shared by all private wired witnesses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.PhysicalEpochs Packing.Inherited Packing.Inherited.WorkWords Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport
open Shortening.PreparedBins TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar SelectedSchedule
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1200000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring teams r time pins link inner n Edge}

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "w" => 60*TeamScales.logWidth r n
local notation "B" => boundary S (d+1)
local notation "O" => Pins S (d+1) B w 0
local notation "cap" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local notation "mass" => initialMass (D:=D) n r d copies headerFactor
local notation "dB" => seedDescriptionWidth n r axes d (headerFactor*TeamScales.logWidth r n) (BottomGridBank.bodyBudget cap)
local notation "extent" => copies*GridHosts.inputBlockWidth r n axes d
local notation "header" => WorkWords.grouped tiles extent

variable {σ : Type} [Fintype σ] (base : Frame σ (Pins S (d+1) (boundary S (d+1)) (60*TeamScales.logWidth r n) 0))

/-- Pre-evaluate the actual joint public seed circuit on its fixed all-zero input. Every
published output wire selects one of two constants. Only the public frame is used to choose
these wires, before the private factor lists and field tables are supplied. -/
noncomputable def staticSeedWidthFrame : Frame σ (OuterWidthPins S (d+1) B w 0) :=
  (constants σ).select (Sum.inr ∘ (seedWidthFrame S plan base).eval (fun _ => false))

theorem staticSeedWidthFrame_size : (staticSeedWidthFrame S plan base).size ≤ 2 := by
  simpa only [staticSeedWidthFrame,Frame.select_size] using constants_size σ

/-- Every literal is the corresponding output bit of the public width computation. -/
theorem staticSeedWidthFrame_eval (x : σ → Bool) : (staticSeedWidthFrame S plan base).eval x =
    (seedWidthFrame S plan base).eval (fun _ => false) := by
  funext j
  simp [staticSeedWidthFrame,constants_eval]

omit [NeZero D] in
/-- The actual total record budget for the seed pays both its work and incidence slab. -/
theorem seedBirth_room_of_mass (room : mass < 2^w) : copies*(2*cap) < 2^w := by
  apply lt_of_le_of_lt _ room
  change copies*(2*cap) ≤ baseMass _ cap _ copies dB
  unfold baseMass
  exact (Nat.mul_le_mul_left copies (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))).trans
    (Nat.le_add_left _ _)

variable (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- Choose the shared physical seed before the private witnesses. For each private verifier
the original computed geometry is admissible, the two width words match its native birth
lineages, and the grouped port rows read the correct attachment and width. -/
theorem exists_seedWidth_frame (σ : Type) [Fintype σ] (room : mass < 2^w) :
    ∃ base : Frame σ O, base.size ≤ 2 ∧
    ∀ {g : ℕ} {len : Fin n} {state : Fin g} (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
      (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
      (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
      (ports : Fin r × Fin (publicWidth G) ↪ Fin np) (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K)
      (x : σ → Bool), let a := seedState S G d order position copies table (base.eval x)
      Good (boundaryBudget S mass) 0 a ∧
      WidthReads a (seedBirthPrograms S order position W tag sites edges ports table (base.eval x))
        ((seedWidthFrame S plan base).eval x) ∧ (header).Reads a.pack.layout a.rows.site (Function.Embedding.refl _) ∧
      let fields := seedBirthFields W position tag sites edges ports copies dB
      SiteCap a.route (fields false) false (seedPublicBase (Fintype.card (DeckGrid.Direction axes))) ∧
        SiteCap a.route (fields true) true mass := by
  have cap₀ : mass ≤ 1+boundaryBudget S mass 0 := by rw [boundary_zero]; omega
  obtain ⟨f,hf,h⟩ := exists_seed_birth_frame (d := d) (G := G) (order := order) («w» := w)
    S position copies dB σ plan.fits plan.small (boundaryBudget S mass) cap₀
  refine ⟨f,hf,?_⟩
  intro g len state W tag ns ne np sites edges ports table x a
  have good := (h W tag sites edges ports table x).1
  have read := seedWidthFrame_reads S plan f order position W tag sites edges ports table x (boundaryBudget S mass)
    good (seedBirth_room_of_mass (D := D) room)
  exact ⟨good,read.1,read.2,(h W tag sites edges ports table x).2⟩

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkSeedBank
section
/-! # Charging the physical work compiler's actual wired-verifier birth programs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.PhysicalEpochs Packing.Inherited.WorkWords
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire
open VPVNP VPVNP.ParseGrammar SelectedSchedule Shortening.PreparedBins
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {n r d copies : ℕ} {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring teams r time pins link inner n Edge}
variable (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {g : ℕ} {len : Fin n} {state : Fin g} (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np) (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K)
variable (words : Pins S (d+1) (boundary S (d+1)) (60*TeamScales.logWidth r n) 0 → Bool)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "degree" => Fintype.card (Direction axes)
local notation "a" => seedState S G d order position copies table words
local notation "pr" => seedBirthPrograms S order position W tag sites edges ports table words

/-- The actual persistent birth programs fit their expanded field account. A public
descriptor uses at most the full stored syntax and its private work uses at most
the expanded payload of the very same routed seed. -/
theorem seedBirthPrograms_bankCap (dB : ℕ)
    (hcap : SiteCap (a).route (seedBirthFields W position tag sites edges ports copies dB true) true
      (baseMass degree (seedBoxCapacity n r axes d degree) (seedChannelWidth n r axes d) copies dB)) :
    SiteCap (a).route (pr).bankFields true
      (baseMass degree (seedBoxCapacity n r axes d degree) (seedChannelWidth n r axes d) copies dB) := by
  let fields := seedBirthFields W position tag sites edges ports copies dB
  intro tile
  have physical := bankRecords_le (a).pack.layout pr (fields true) true
    (fun v => ⟨(pr v).program.publicNodes_le_staticNodes,Nat.le_add_right _ _⟩)
    (fun v => reduceMove (depth S (d+1) 0) ((a).route.origin v) = tile)
  exact (Nat.add_le_add_left physical 1).trans (hcap tile)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenSeedFrame
section
/-! # Readback of the augmented initial public frame on the private grouped grid -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar SelectedSchedule TeamScales
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2600000
set_option maxRecDepth 7500

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "w" => 60*logWidth r n
local notation "B" => boundary S (d+1)
local notation "O" => Pins S (d+1) B w 0
local notation "cap" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local notation3 "channels" => (groupedGridRows G axes d order position copies).edge
local notation3 "groups" => (Equiv.refl (Fin tiles)).toEmbedding
local notation3 "rs₀" => FrozenTape.Seed.rows n r order position channels groups copies
local notation3 "key₀" => order.symm.toEmbedding.trans (Fin.castLEEmb plan.fits)

variable {σ : Type} [Fintype σ] (base : Frame σ (Pins S (d+1) (boundary S (d+1)) (60*logWidth r n) 0))
local notation3 "fmt" => seedFormat G order position copies

variable [Fintype Edge] {g : ℕ} {len : Fin n} {state : Fin g} (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np) (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K)

/-- On one and the same true initial state, the two work-width columns and
the entire opaque-box reference directory are exactly the installed private
programs' widths and chronological records. -/
theorem seedTapeFrame_reads (x : σ → Bool) (budget : ℕ → ℕ)
    (good : Good budget 0 (seedState S G d order position copies table (base.eval x)))
    (room : copies*(2*cap) < 2^w) (scalar : FrozenTape.Seed.scalarCap n r axes d copies < 2^w) :
    let a := seedState S G d order position copies table (base.eval x)
    let programs := seedBirthPrograms S order position W tag sites edges ports table (base.eval x)
    let publicBits := (seedTapeFrame S plan G order position base).eval x
    WidthReads a programs (publicBits ∘ Sum.inl) ∧
      (fmt).schema.Image (publicBits ∘ Sum.inr) (a.rows.site.trans Fin.valEmbedding)
        (fun v => (programs v).program) := by
  intro a programs publicBits
  have reads := seedWidthFrame_reads S plan base order position W tag sites edges ports table x budget good room
  have geom : publicBits ∘ Sum.inl = (seedWidthFrame S plan base).eval x := by
    funext j
    exact parallelFrame_eval_inl ..
  have tape : publicBits ∘ Sum.inr = (Bottom.frame rs₀ 0 w key₀).eval x := by
    funext j
    exact parallelFrame_eval_inr ..
  refine ⟨(congrArg (WidthReads a programs) geom).mpr reads.1,?_⟩
  have ids : a.rows.site.trans Fin.valEmbedding = (key₀).trans Fin.valEmbedding := by
    apply DFunLike.ext
    intro v
    have idAt := (seedState_rows S G d order position copies table (base.eval x)).1 (order.symm v)
    change (a.rows.site (order (order.symm v))).val = (order.symm v).val at idAt
    change (a.rows.site v).val = (order.symm v).val
    exact (congrArg (fun u => (a.rows.site u).val) (order.apply_symm_apply v)).symm.trans idAt
  have exactTape := W.seedBorn_frozen_image_at_width position tag sites edges ports channels groups copies key₀ 0 x scalar
  let sitesAt := fun v => (programs v).program
  exact (congrArg (fun z => (fmt).schema.Image z (a.rows.site.trans Fin.valEmbedding) sitesAt) tape).mpr
    ((congrArg (fun id => (fmt).schema.Image ((Bottom.frame rs₀ 0 w key₀).eval x) id sitesAt) ids).mpr exactTape)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenSeedExecute
section
/-! # The augmented initializer of the actual accepted grouped-grid execution -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Diagonal.ExternalSew
open TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar EnrichedOuter TeamScales
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2400000
set_option maxRecDepth 7500

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (σ : Type) [Fintype σ]

local notation "axes" => Fintype.card (Cube D)
local notation "w" => 60*logWidth r n
local notation "B" => boundary S (d+1)
local notation "mass" => initialMass (D:=D) n r d copies headerFactor
local notation "cap" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local notation "dB" => seedDescriptionWidth n r axes d (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
local notation3 "fmt" => Boundary.seedFormat G order position copies
local notation3 (prettyPrint := false) "geometric" => (plan.execute G order position σ).choose

omit [NeZero D] in
/-- Every scalar printed in the literal seed rows fits the same initial mass
used by the actual execution, including copies when a work range is empty. -/
theorem seedScalar_le_mass :
    FrozenTape.Seed.scalarCap n r axes d copies ≤ mass := by
  have body : 0 < BottomGridBank.bodyBudget cap := by unfold BottomGridBank.bodyBudget; positivity
  have desc : 0 < dB := by unfold seedDescriptionWidth; omega
  let H := seedChannelWidth n r axes d
  let degree := Fintype.card (Direction axes)
  have one : 1 ≤ 2*cap+dB+(2*degree+1)*H := by omega
  have b := Nat.mul_le_mul_left copies one
  rw [Nat.mul_one] at b
  have twos := Nat.mul_le_mul_left copies (show 2*cap ≤ 2*cap+dB+(2*degree+1)*H by omega)
  unfold FrozenTape.Seed.scalarCap initialMass baseMass
  change max 2 (max copies (max cap (2*copies*cap))) ≤
    seedPublicBase degree+12+810487*cap+copies*(2*cap+dB+(2*degree+1)*H)
  rw [show 2*copies*cap = copies*(2*cap) by ring]
  omega

/-- One public augmented leaf, selected from the same geometry witness used
by the accepted history machine and shared by all private factor tables. -/
noncomputable def frozenStart : Frame σ (ProgramSchemas.outerPins S (d+1) w fmt 0) :=
  Boundary.seedTapeFrame S plan G order position geometric

/-- Its gate charge includes the initial true work, extent and row records. -/
theorem frozenStart_cost (edgeFit : (B 0).edges ≤ 2^w) (hL : 1 ≤ logWidth r n) :
    (plan.frozenStart G order position σ).size+1 ≤ rowWork (5+64000*66^3) (CoverScale.sites (Cube D) (d+1))
      (logWidth r n) 3 (bottom (D:=D) (d+1)) :=
  Boundary.seedTapeFrame_rowWork S plan G order position geometric
    (plan.execute G order position σ).choose_spec.1 edgeFit hL

/-- Simultaneous readback for every private verifier on this single public
leaf. The seed budget already pays for every scalar and every work bit. -/
theorem frozenStart_reads (room : mass < 2^w) {g : ℕ} {len : Fin n} {state : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state) (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np) (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K)
    (x : σ → Bool) :
    let a := Boundary.seedState S G d order position copies table ((geometric).eval x)
    let programs := Boundary.seedBirthPrograms S order position W tag sites edges ports table ((geometric).eval x)
    let words := (plan.frozenStart G order position σ).eval x
    Boundary.Good (boundaryBudget S mass) 0 a ∧ Boundary.WidthReads a programs (words ∘ Sum.inl) ∧
      (fmt).schema.Image (words ∘ Sum.inr) (a.rows.site.trans Fin.valEmbedding) (fun v => (programs v).program) := by
  intro a programs words
  obtain ⟨good,_⟩ := (plan.execute G order position σ).choose_spec.2.2 W tag sites edges ports table x
  refine ⟨good,?_⟩
  exact Boundary.seedTapeFrame_reads S plan G order position geometric W tag sites edges ports table x
    (boundaryBudget S mass) good (Boundary.seedBirth_room_of_mass room) ((seedScalar_le_mass (D:=D)).trans_lt room)

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenSeedInputs
section
/-! # True terminal geometry, widths and immutable rows from the signed seed -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {state : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "w" => 60*logWidth r n
local notation "mass" => initialMass (D:=D) n r d copies headerFactor
local notation "V" => CoverScale.sites (Cube D) (d+1)
local notation "extent" => copies*GridHosts.inputBlockWidth r n axes d
local notation "header" => WorkWords.grouped V extent
local notation "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation "cap" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local notation "dB" => seedDescriptionWidth n r axes d (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
local notation3 (prettyPrint := false) "geom" => (plan.execute G order position σ).choose.eval x
local notation3 (prettyPrint := false) "a₀" => Boundary.seedState S G d order position copies table geom
local notation3 (prettyPrint := false) "old₀" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geom
local notation3 "fmt" => Boundary.seedFormat G order position copies
local notation3 "source" => plan.frozenStart G order position σ

/-- The same admissible physical leaf chosen by the geometry execution.
The new public record and width wires use precisely its geometry inputs. -/
noncomputable def frozenLeaf :
    Admissible (Boundary.Good (S:=S) (start:=d+1) («w»:=w) (shape:=boundaryShape S (d+1))
      (bits:=fun _ : Fin tiles => extent) (boundaryBudget S mass)) 0 :=
  ⟨a₀,((plan.execute G order position σ).choose_spec.2.2 W tag sites edges ports table x).choose⟩

local notation3 (prettyPrint := false) "seed₀" => plan.frozenLeaf G order position W tag sites edges ports table x

/-- Full expanded cap of the genuine seeded programs bounds the public-history
width loads, including all true copy slabs at the original tile. -/
theorem frozenLeaf_bankCap : SiteCap (a₀).route (old₀).bankFields true mass := by
  have expanded := ((plan.execute G order position σ).choose_spec.2.2 W tag sites edges ports table x).choose_spec.2.1
  exact Boundary.seedBirthPrograms_bankCap S order position W tag sites edges ports table geom dB expanded

/-- The schedule's actual grouped port rectangle uses the same tile numbers
as the physical seed, even when its cardinality proof casts the finite type. -/
theorem frozenLeaf_ports : (PortTable.mk _ key header).Widths (fun _ : Fin tiles => extent) w ∧
    (header).Reads (a₀).pack.layout (a₀).rows.site key := by
  have allKeys : ∀ i : Fin V, i ∈ Set.range key := fun i => (finCongr (seedPortCount (D:=D) d)).surjective i
  have reads := WorkWords.seed_header_reads S G order position table geom
  have fits := WorkWords.seed_widths S plan
  exact ⟨⟨fun _ => rfl,fun i hi => (hi (allKeys i)).elim,fun i => fits.fit ((finCongr (seedPortCount (D:=D) d)).symm i)⟩,
    ⟨fun a => reads.attach a,fun _ => rfl,fun i hi => (hi (allKeys i)).elim⟩⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenSignedBoxResolution
section
/-! # Resolution of original signed verification boxes in the frozen packet

The static slot ownership uses the row numbers of the selected seed before
the profile is known. The single protected box at each such original slot
is exactly the ordered factor list printed in that seed's private tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.PhysicalEpochs Diagonal Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar EnrichedOuter TeamScales
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies header Q : ℕ} (plan : SeedPlan S n r d T copies header Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {key : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation3 (prettyPrint := false) "leaf" => plan.frozenLeaf G order position W tag sites edges ports table x
local notation3 (prettyPrint := false) "geometry" => (plan.execute G order position σ).choose.eval x
local notation3 (prettyPrint := false) "seed" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geometry
local notation3 (prettyPrint := false) "channels" => (groupedGridRows G axes d order position copies).edge
local notation "groups" => Equiv.toEmbedding (Equiv.refl (Fin tiles))
local notation3 (prettyPrint := false) "original" v => W.seedStored position tag sites edges ports channels groups v

/-- Every scheduled paid entry and every original pointer, including pointers
with the same bytes on different leaves, resolves to its own ordered boxes
on a genuine public history. All unused destination rows resolve to empty. -/
theorem frozen_signed_boxes_resolved
    (rows : ∀ t ht, (plan.compiled.machine t ht).F.SiteRows) (number : e.Entry → ℕ)
    (q : (packHistory leaf plan.compiled.machine.epoch T).Index) (dir : Directory.Layout)
    (room : 0 < (boundaryShape S (d+1) T).sites) (i : Fin (boundaryShape S (d+1) T).sites) :
    let publicDir := { dir with sites := tiles, entries := (fan S)^T * tiles }
    let bodies := fun j : Fin ((fan S)^T * tiles) => original (order (finProdFinEquiv.symm j).2)
    let final := ((packHistory leaf plan.compiled.machine.epoch T).term q).val
    (scheduledBoxes publicDir rfl number room i).map (CellSparse.Packet.Source.factors bodies) =
      FinalCell.slots final.rows.site (fun v => (plan.compiled.machine.terminalPrivatePrograms rows number leaf seed q v).program.boxes) i := by
  intro publicDir bodies final
  let fine := fun v => (seed v).program.boxes
  let initial := FinalCell.slots (leaf).val.rows.site fine
  have real : BoxRoster.Realizes (leaf).val.rows.site fine initial := by
    constructor
    · intro v
      simp only [initial,FinalCell.slots,Function.partialInv_left (leaf).val.rows.site.injective,Option.elim_some]
    · intro i hole
      have none : Function.partialInv (leaf).val.rows.site i = none := by
        cases h : Function.partialInv (leaf).val.rows.site i with
        | none => rfl
        | some v => exact (hole ⟨v,((leaf).val.rows.site.injective.isPartialInv v i).mp h⟩).elim
      simp only [initial,FinalCell.slots,none,Option.elim_none]
  have named : ∀ j, ((leaf).val.rows.site (order j)).val = j.val := fun j =>
    (Boundary.seedState_rows S G d order position copies table geometry).1 j
  exact scheduledBoxes_resolved publicDir plan.compiled leaf rfl order (fun _ => rfl) named q rows number room seed initial real
    bodies (fun _ => rfl) i

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenRoutingNames
section
/-! # The actual original and grouped source addresses of the signed profile return

The static slot ownership uses the row numbers of the selected seed before
the profile is known. The single protected box at each such original slot
is exactly the ordered factor list printed in that seed's private tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.PhysicalEpochs Diagonal Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar EnrichedOuter TeamScales
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies header Q : ℕ} (plan : SeedPlan S n r d T copies header Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {key : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation3 (prettyPrint := false) "leaf" => plan.frozenLeaf G order position W tag sites edges ports table x
local notation3 (prettyPrint := false) "geometry" => (plan.execute G order position σ).choose.eval x
local notation3 (prettyPrint := false) "seed" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geometry
local notation3 (prettyPrint := false) "channels" => (groupedGridRows G axes d order position copies).edge
local notation "groups" => Equiv.toEmbedding (Equiv.refl (Fin tiles))
local notation3 (prettyPrint := false) "original" v => W.seedStored position tag sites edges ports channels groups v

variable (q : (packHistory (plan.frozenLeaf G order position W tag sites edges ports table x) plan.compiled.machine.epoch T).Index)
    (dir : Directory.Layout) (sitePos : 0 < (boundaryShape S (d+1) T).sites)
local notation3 (prettyPrint := false) "publicDir" => {dir with sites := tiles, entries := (fan S)^T*tiles}
local notation3 (prettyPrint := false) "state" => ((packHistory leaf plan.compiled.machine.epoch T).term q).val
local notation "offs" => flatOffset (compiledOffset S (d+1)) T
local notation3 (prettyPrint := false) "hosts" => originalDescriptionRows plan.compiled.machine leaf q publicDir rfl order

/-- The static old-row table used by the emitter is exactly the array of
physical rows of the original sites retained by this attained history. -/
theorem frozen_original_pins :
    (@TerminalCells.originalPins ((fan S)^T) tiles (boundaryShape S (d+1) T).sites sitePos offs) =
      (state).rows.site ∘ hosts := by
  funext j
  exact TerminalCells.originalDescription_selector publicDir plan.compiled leaf rfl order (fun _ => rfl)
    ((Boundary.seedState_rows S G d order position copies table geometry).1) q sitePos j

variable {R m₂ C d₂ k₂ w₂ : ℕ} {Z : Type} [Fintype Z] (F : Packing.CellAddressCircuit.Fields (boundaryShape S (d+1) T).sites m₂
    ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) C d₂ k₂ w₂ Z)
    (z : Z → Bool) (origin : ℕ) (mem : ℕ → ℕ)

local notation "port" => (finProdFinEquiv : FreeBlock R tiles ≃ Fin ((R+1)*tiles)).toEmbedding

/-- The runtime writer receives the real old sites and all actual grouped
ports from the same native output; coordinates of the live source are the
row-major pair of the team and its original grid tile. -/
theorem frozen_routing_image
    (source : RoutingOutputs.Image F (@TerminalCells.originalPins ((fan S)^T) tiles _ sitePos offs) id z origin mem) :
    let live := Function.Embedding.refl (Fin (R+1) × Fin tiles)
    RoutingOutputs.Image F ((state).rows.site ∘ hosts) (port ∘ live ∘ finProdFinEquiv.symm) z origin mem := by
  intro live
  rw [←plan.frozen_original_pins G order position W tag sites edges ports table x q dir sitePos]
  have same : (port ∘ live ∘ finProdFinEquiv.symm) = id := by funext a; exact finProdFinEquiv.apply_symm_apply a
  rwa [same]

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenTapedInstallation
section
/-! # The installed original grid on the concrete native tape wiring -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {state : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d

/-- All public seed words select exactly the grouped grid at the original tape wiring. -/
theorem frozen_leaf_installed :
    (plan.frozenLeaf G order position W tag sites edges ports table x).val.pack.layout =
      (wiredGrid G axes d order position).groupedRepeat
        (fun _ : Fin tiles => GridHosts.inputBlockWidth r n axes d) order copies := rfl

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan


namespace Diagonal.CellEntries.SewnTape

open Crossing Cover Packing Packing.DeckGrid Diagonal.ExternalSew GridHosts TeamContraction
open VPVNP ParseBatch ParseBatchVerifier Prewire
open scoped Classical

variable {D R r pins link k d a regs rw ec width copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {axes : ℕ} (order : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2)))
    (position : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- Installing the actual literal leaves the original grouped grid on exactly the
same slots, for every filled assignment in the chosen native processor program. -/
theorem template_grid_installed (free : Fin (R+1) → Fin r → Fin a → Bool) :
    (wiredGrid (tapeTemplate p fit pins) axes d order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes d) => GridHosts.inputBlockWidth r (k+1) axes d) order copies =
    (wiredGrid (wiring p fit free pins) axes d order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes d) => GridHosts.inputBlockWidth r (k+1) axes d) order copies := rfl

open TeamContraction.ProcessorSlots

/-- Directly at the real RAM wiring, including the interpreter prefix, startup
addresses and pin-dependent payload, the installed original layout is the zero seed's grid. -/
theorem native_grid_installed {pc op routines tail : ℕ} (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc regs op routines) (data : SiteData R r regs op rw tail)
    (fits : fitsWith physical regs op r rw tail R link (k+1) ec) :
    (wiredGrid (tapeTemplate (regs:=regs) (w:=rw) (e:=ec) (width:=rw+1)
      (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r op regs rw (k+1)+1+tail)) physical fits pins)
      axes d order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes d) => GridHosts.inputBlockWidth r (k+1) axes d) order copies =
    (wiredGrid (wiringWith physical P data pins link (k+1) ec fits) axes d order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes d) => GridHosts.inputBlockWidth r (k+1) axes d) order copies := by
  rw [wiringWith_enriched]
  exact template_grid_installed physical fits order position (data.enrichedFree physical P (k+1) ec link)

end Diagonal.CellEntries.SewnTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSeedBirthTagModels
section
/-! # The physical original-digit predicate on the actual initial seed state

The slot/copy/tile choices extracted from raw physical banks are the very
same independent digits that the original tagged seed reads. After the
private choices are transposed into leaf tuples the predicate has no extra
passing, staging or global wire consistency hypothesis.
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

/-- Use the deck-site equality of the routed fine assignments. -/
noncomputable local instance birthChoicesDeckEq {q l : ℕ} : DecidableEq (Fin q → Deck (l+2)) := Classical.decEq _

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local notation "groups" => Equiv.toEmbedding (Equiv.refl (Fin tiles))

variable {Gadget : Type} (number : Gadget ↪ ℕ)

open BorderVNP.Cube.Physical.NativeAssignments
open BorderVNP.Epoch.Round
attribute [local instance] portFintype

variable {leaves : ℕ}
local notation3 "slabs" => fun j : Fin leaves × (Fin axes → Deck (d+2)) =>
  W.seedSlab position tag siteID edgeID portID j.2
local notation3 "hidden" z => W.bottomChoicesEquiv position edgeID slabs (fun _ => rfl) z

omit [NeZero D] in
/-- At each original host the named fine-wire predicate equals the physical
offset-zero work predicate extracted before any row or guard was evaluated. -/
theorem seedBirthPredicate_bottomChoices (z : BottomChoices slabs (fun _ => copies))
    (leaf : Fin leaves) (c : Fin axes → Deck (d+2)) (work : ℕ → Bool) :
    W.seedBirthPredicate position tag siteID edgeID portID c ((hidden z) leaf) work ↔
      birthPredicate slabs (fun _ => copies) z (leaf,c) work := by
  unfold DeckGrid.WiredWitness.seedBirthPredicate birthPredicate
  apply forall_congr' fun i => forall_congr' fun k => ?_
  rw [W.bottomChoicesEquiv_read position edgeID slabs (fun _ => rfl) z leaf i c, Equiv.symm_apply_apply]
  rfl

variable (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K)
    (words : Pins S (d+1) (SelectedSchedule.boundary S (d+1)) (60*TeamScales.logWidth r n) 0 → Bool)

local notation3 (prettyPrint := false) "a₀" => seedState S G d order position copies table words

/-- On the actual measured initial program and the true returned incidence
directory, every original leaf models its genuine extracted work choices. -/
theorem seedBirthPrograms_tagModels (z : BottomChoices slabs (fun _ => copies)) (leaf : Fin leaves) :
    TagModels (a₀).pack.layout (a₀).rows.edge groups
      (seedBirthPrograms S order position W tag siteID edgeID portID table words)
      ((W.bundle (Gadget := Gadget) position copies ((hidden z) leaf)).tags) number
      (fun c work => birthPredicate slabs (fun _ => copies) z (leaf,c) work) := by
  have model := wiredSeedStatePrograms_tagModels S W position tag siteID edgeID portID copies number
    ((hidden z) leaf) table words
  have pred : (fun c => W.seedBirthPredicate position tag siteID edgeID portID c ((hidden z) leaf)) =
      fun c work => birthPredicate slabs (fun _ => copies) z (leaf,c) work := by
    funext c work
    exact propext (seedBirthPredicate_bottomChoices W position tag siteID edgeID portID copies z leaf c work)
  exact pred ▸ model

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenReaderBounds
section
/-! # Reader widths on the selected frozen seed and its actual packet volume -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Branch Crossing Cover Shortening Shortening.Adaptive Packing PhysicalEpochs Packing.DeckGrid
open Diagonal Diagonal.CellEntries Diagonal.ExternalSew GridHosts TeamContraction TeamScales EnrichedOuter
open ParseBatch ParseBatchVerifier Prewire VPVNP BorderVNP.Epoch BorderVNP.Epoch.Round
open ResidueIndex ResidueBox
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K E K₀ Gadget : Type} [Field K] [Field E] [Field K₀]
    {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r k pins link a regs w ec width s copies T d header Q : ℕ} (plan : SeedPlan S (k+1) r d T copies header Q)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs w ec width ≤ k+1)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => tileCount (Fintype.card (Cube D)) d
local notation "G₀" => tapeTemplate p fit pins
variable {order : Fin (tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
    {σ : Type} [Fintype σ] (x : σ → Bool)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies=R+1)
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) (Fintype.card (Cube D)) d)
local notation "G₁" => SewnTape.wiring p fit free pins
local notation "M" => plan.compiled.machine
local notation "leaf" => plan.frozenLeaf G₀ order position W code siteID edgeID portID table x
local notation "bank" => canonicalBank (G := G₁) hg (gridRoom G₁ (Fintype.card_pos : 0 < tiles))

variable (cube : FixedCube K₀) {extra E₀ deg Q₀ A B j cut : ℕ} (scales : EpochScales S (cube.pred+1) extra)
    (b : JointSchedule.{0} scales (E₀+1) deg Q₀ A B j)
    (length : LengthBudget b cut (k+1)) (room : ReaderTallyInputsAt cube b (k+1))
    (batch : r = stretch b.ρ (k+1)) (candidate : s = stretch b.σ (k+1)) (groups : R = b.physical.teamsPred (k+1))
    (depthEq : d+1 = CoverScale.initialDepth (Cube D) r (k+1)) (time : T = epochs scales.τ (k+1))
    (small : 1+initialMass (D := D) (k+1) r d copies header ≤ TeamScales.width (k+1) (1/2:ℝ))

/-- The row-major finite enumeration used in the assigned packet expansion. -/
noncomputable local instance readerTeamFinite {j : ℕ} : Fintype (Port (fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (fan S) (Fin copies × Unit) j

variable (packet : ∀ q, PacketPlacement (Port (fan S) (Fin copies × Unit) T)
      cube.pred (BorderVNP.Cube.alphabet scales.α (k+1)) cube.b cube.h cube.copies (EnrichedTape.network p fit position free count plan.compiled.machine
        (plan.frozenLeaf (tapeTemplate p fit pins) order position W code siteID edgeID portID table x) rfl q))
    (cubePos : BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width → Gadget)
local notation "volume" => ((R+1)*exterior ((scales.τ:ℝ)/5) r (k+1) : ℕ)
local notation "alphabet" => BorderVNP.Cube.alphabet scales.α (k+1)
local notation "Paths" => EnrichedTape.assignedPath p fit W position free count M leaf rfl y hy pos hg packet cubePos bank
local notation "terms" => EnrichedTape.assigned p fit W position free count M leaf rfl y hy pos hg packet cubePos bank

include length room batch candidate groups depthEq time small in
/-- Every original assigned path satisfies the four numerical reader tests, using the
actual initial program's expanded bank fields and the common exterior reservation.
The packet equality is the block count of the selected finite cube labeling. -/
theorem frozen_assigned_reader_bounds
    (packed : ∀ q, (packet q).blocks = BorderVNP.Cube.Physical.blocksFor volume (cube.h*cube.b) (alphabet^(cube.pred+1)))
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (raw : Fin pins → Bool) (u : Paths raw) (degree : ℕ) :
    let z := terms ord raw u
    Fits (radius (batchDegree (R+1) (pairedTableParameters (k+1) s) r k) degree) (parameterShift z.exponents) ∧
    (∀ l, z.exponents l < 2^b.physical.tally (k+1)) ∧
    (∀ g, (∑ team, z.counts team g) < 2^b.physical.multBits (k+1)) ∧
    (∀ g, (∑ team, z.counts team g) < 2^b.physical.tally (k+1)) := by
  have cover : (CoverScale.sites (Cube D) (d+1):ℝ) ≤ r*((k+1:ℕ):ℝ)^(9/10:ℝ) := by
    rw [depthEq,batch]
    exact length.cover.2.2.2.1
  have expanded := plan.frozenLeaf_bankCap G₀ order position W code siteID edgeID portID table x
  exact EnrichedTape.assigned_reader_bounds (D := D) (m := m) (k := k) (s := s) (r := r) (R := R)
    («axes» := Fintype.card (Cube D)) (gridDepth := d) (start := d+1) (copies := copies) (T := T)
    (regs := regs) (rw := w) (ec := ec) (width := width) (a := a) (order := order) (pins := pins) (link := link)
    (Gadget := Gadget) (E := E) (K := K) (cs := cube.width) p fit W position free count M leaf rfl y hy pos hg packet cubePos bank
    cube scales b room batch candidate groups rfl rfl _ cover small expanded time.le ord raw u volume le_rfl (packed u.1) degree

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end
