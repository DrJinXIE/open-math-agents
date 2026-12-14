-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0046
import OAI.Fused.W0041
import OAI.Fused.W0026b
import OAI.Fused.B0376x0
import OAI.Fused.B0326
import OAI.Fused.W0037
import OAI.Fused.W0049
import OAI.Fused.B0332
import OAI.Fused.B0316
import OAI.Fused.B0350ba
import OAI.Fused.B0257x0
import OAI.Fused.B0199
import OAI.Fused.B0338
import OAI.Fused.B0341
import Mathlib.Data.Nat.Choose.Bounds

-- SOURCE OAI.Computability.BorderVNP.DiagonalBottomSeedLaneRead
section
/-! # Recovering original fine input bits from the actual retained public input

The supplied region at a bottom site reads copy-major cable slices and the
grouped lane of every attached fine port. The transport from the canonical
public grid to the routed verifier preserves these individual coordinates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.PowerInput

open Crossing

/-- Transport of a full input along an equality of layouts preserves the
assignment and the exterior values, up to their induced type equalities. -/
theorem cast_coordinates {D : ℕ} {P : Type} {bits : P → ℕ} {N M : Network D P bits}
    (h : N=M) (a : PowerInput M) :
    HEq (Eq.mpr (congrArg PowerInput h) a).edges a.edges ∧
      (Eq.mpr (congrArg PowerInput h) a).ports = a.ports := by
  subst M
  exact ⟨HEq.rfl,rfl⟩

end Diagonal.CellEntries.PowerInput

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse CellAddresses BottomGridBank BottomReports Inherited GridBoxes
open GridPlacement Cover TeamContraction ParseBatch ParseBatchVerifier Prewire
open VPVNP VPVNP.ParseGrammar Diagonal.CellEntries Diagonal.ExternalSew
open scoped Classical
set_option maxHeartbeats 1800000

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- The equality used by the routed seed's actual deck-grid table. -/
noncomputable local instance birthGridEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "Tile₀" => (Fin q → Deck (depth+2))
local notation "tiles" => GridHosts.tileCount q depth
local notation "lane₀" => GridHosts.wiredLane G tiles Fintype.card_pos
local notation "width₀" => (fun _ : Fin tiles => GridHosts.inputBlockWidth r n q depth)
local notation "net₀" => W.routedFine position
local notation "owner₀" => cell position W.route
local notation "packing₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "grouped₀" => W.seedGrouped position
local notation "wired₀" => wiredGrid G q depth order position

variable {copies : ℕ} (a : PowerInput ((wiredGrid G q depth order position).groupedRepeat
      (fun _ : Fin (Fintype.card (Fin q → Deck (depth+2))) => GridHosts.inputBlockWidth r n q depth) order copies)) (i : Fin copies)

/-- The true bottom-copy pullback gives the indicated slice of every old grid cable. -/
theorem seedCopyInput_edge (e : (W.seedGrid position).Edge) (j : Fin ((W.seedGrid position).width e)) :
    (W.seedCopyInput position a i).edges e j = a.edges e (finProdFinEquiv (i,j)) := by
  let old := PowerInput.groupedCopy (N := wired₀) width₀ lane₀ order i a
  have he : (W.seedCopyInput position a i).edges = old.edges :=
    eq_of_heq (PowerInput.cast_coordinates (W.seedGrid_eq position) old).1
  exact congrFun (congrFun he e) j

/-- The old fine exterior port recovers its numbered bit in the original
processor's grouped word, inside the selected copy. -/
theorem seedCopyInput_port (p : Fin r × Fin (publicWidth G)) (j : Fin 1) :
    (W.seedCopyInput position a i).ports p j =
      a.ports (lane₀ p).1 (finProdFinEquiv (i,(lane₀ p).2)) := by
  let old := PowerInput.groupedCopy (N := wired₀) width₀ lane₀ order i a
  exact congrFun (congrFun (PowerInput.cast_coordinates (W.seedGrid_eq position) old).2 p) j

variable {ne np qe qa : ℕ} (edges : (W.routedFine position).Edge ↪ Fin ne) (ports : (Fin r × Fin (publicWidth G)) ↪ Fin np)
    (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe) (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))

/-- The native compact fine-supply vector, read from its original repeated
public site input, equals all of the true fine verifier's exposed wires and ports. -/
theorem seedCopyInput_fine :
    scalarFine net₀ owner₀ position packing₀ width₀ order lane₀ (W.seedLane_aligned position)
      edges ports channels groups c copies
      (inputWords (BottomRepeat.wide grouped₀ copies) channels groups c (fun e => a.edges e.val) (fun p => a.ports p.val)) i =
    (suppliedWords net₀ owner₀ c edges ports).symm (publicWords owner₀ position packing₀ c
      (fun e => (W.seedCopyInput position a i).edges e.val) (fun p => (W.seedCopyInput position a i).ports p.val)) := by
  have h := copy_supplied_pull net₀ owner₀ position packing₀ width₀ order lane₀ (W.seedLane_aligned position)
    edges ports channels groups c copies i (fun e => a.edges e.val) (fun p => a.ports p.val)
  refine h.trans (congrArg (suppliedWords net₀ owner₀ c edges ports).symm ?_)
  apply congrArg₂ (publicWords owner₀ position packing₀ c)
  · funext e j
    exact (W.seedCopyInput_edge position a i e.val j).symm
  · funext p j
    exact (W.seedCopyInput_port position a i p.val j).symm

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBottomSeedCheckedWords
section
/-! # True supplied cable and exterior words of the original passing site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse CellAddresses BottomGridBank BottomReports Inherited GridBoxes
open GridPlacement Cover TeamContraction ParseBatch ParseBatchVerifier Prewire
open VPVNP VPVNP.ParseGrammar Diagonal.CellEntries Diagonal.ExternalSew
open private slice_words from OAI.Fused.W0010
open scoped Classical
set_option maxHeartbeats 1600000

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)

/-- Equality of deck tiles in the original supplied-word checker. -/
noncomputable local instance checkedWordDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "Tile₀" => (Fin q → Deck (depth+2))
local notation "tiles" => GridHosts.tileCount q depth
local notation "lane₀" => GridHosts.wiredLane G tiles Fintype.card_pos
local notation "width₀" => (fun _ : Fin tiles => GridHosts.inputBlockWidth r n q depth)
local notation "net₀" => W.routedFine position
local notation "owner₀" => cell position W.route
local notation "packing₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "grouped₀" => W.seedGrouped position
local notation "wired₀" => wiredGrid G q depth order position
local notation "h₀" => seedChannelWidth n r q depth
variable {ns ne np qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin np) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2)) {copies : ℕ} (a : PowerInput ((wiredGrid G q depth order position).groupedRepeat
      (fun _ : Fin (Fintype.card (Fin q → Deck (depth+2))) => GridHosts.inputBlockWidth r n q depth) order copies))
    (birthBank : ℕ → Bool) (i : Fin copies)
local notation "slab" => W.seedSlab position code sites edges ports c
local notation "wide₀" => BottomRepeat.wide grouped₀ copies
local notation "slice₀" => copyInput (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a)
  (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a)) net₀ owner₀ position width₀ order channels groups c
local notation "input₀" => inputWords wide₀ channels groups c (fun e => PowerInput.edges a (Subtype.val e)) (fun p => PowerInput.ports a (Subtype.val p))

local notation "wire₀" => channelRead (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a)
  (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a)) net₀ owner₀ position width₀ order channels groups c
local notation "port₀" => argumentRead (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a)
  (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a)) net₀ owner₀ position width₀ order lane₀
    (W.seedLane_aligned position) channels groups c

/-- The channel and argument words used by the physical original-box test
are exactly the mathematical seed's cable and exterior bits for this copy. -/
theorem seedCopyInput_checkerWords
    (suffix : ∀ j : Fin (incoming wide₀ c), birthBank (copies*(slab).stride+j.val) = input₀ j) :
    wire₀ (slice₀ copies (slab).stride birthBank i) = (fun e => (W.seedCopyInput position a i).edges e.val) ∧
    port₀ (slice₀ copies (slab).stride birthBank i) = (fun p => (W.seedCopyInput position a i).ports p.val) := by
  let narrow := scalarSlice (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a)
    (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a)) net₀ owner₀ position width₀ order channels groups c copies input₀ i
  have eqn : slice₀ copies (slab).stride birthBank i = narrow := funext fun k => suffix _
  have words := slice_words (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a)
    (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a)) net₀ owner₀ position width₀ order channels groups c
    copies (fun e => a.edges e.val) (fun p => a.ports p.val) i
  rw [eqn]
  let cables := fun e : Incident grouped₀ c => fun j => a.edges e.val (finProdFinEquiv (i,j))
  let arguments := fun p : Attached grouped₀ c => fun j => a.ports p.val (finProdFinEquiv (i,j))
  constructor
  · funext e j
    exact (congrFun words _).trans ((inputWords_wire grouped₀ channels groups c cables arguments e j).trans
      (W.seedCopyInput_edge position a i e.val j).symm)
  · funext p j
    let u : Attached grouped₀ c := ⟨(lane₀ p.val).1,(W.seedLane_aligned position p.val).trans p.property⟩
    exact (congrFun words _).trans ((inputWords_port grouped₀ channels groups c cables arguments u (lane₀ p.val).2).trans
      (W.seedCopyInput_port position a i p.val j).symm)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBottomReportHost
section
/-! # The actual retained bottom host of a numbered unary occurrence -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Tracked

open Crossing

/-- A genuine equality of physical layouts transports each power-slot host
by the equality induced on site types. -/
theorem castLayout_power_site {D exp : ℕ} {P Team Param Gadget : Type} [Fintype Team] [Fintype Param]
    {bits : P → ℕ} {N M : Network D P bits} (h : N = M)
    (t : Tracked Team Param Gadget exp N) (w : PowerSlot Team Param exp) :
    (t.castLayout h).words.site w = Eq.mp (congrArg Network.Site h) (t.words.site w) := by
  subst M
  rfl

end Diagonal.CellEntries.Tracked

namespace Packing.DeckGrid.WiredWitness

open Crossing Diagonal.CellEntries Cover TeamContraction ParseBatch ParseBatchVerifier
open GridPlacement Prewire Diagonal.ExternalSew.GridHosts VPVNP VPVNP.ParseGrammar
open scoped Classical
set_option maxHeartbeats 1200000

variable {R r pins link n D q depth t inner g : ℕ} {Edge Gadget : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {state : Fin g}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- The grouped and repeated seed puts the chosen slot at its genuine original
routed fine cell, independently of the hidden wires, leaf and bundle copy. -/
theorem bundle_power_site {copies : ℕ} (z : Fin copies → W.Hidden position) (i : Fin copies)
    (u : WeightSites n g r d) :
    (W.bundle (Gadget := Gadget) position copies z).words.site ((i,()),u) = cell position W.route (W.routedPowerSite position u) := by
  let original := W.seedGrid_eq position
  let t : Tracked Unit _ Gadget _ (W.seedGrid position) := ⟨W.seedTags position (z i),W.seedWords position (z i)⟩
  exact (Tracked.castLayout_power_site original t ((),u)).trans rfl

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointSchedule
section
/-! # A simultaneous physical schedule for the border diagonal

The shortening and cube fix the rational scales. The common processor
exponent is reduced to meet all fixed-program bounds. The replication
and candidate-circuit exponents are chosen strictly inside that range.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Packing PackedHistoryCircuit.Normalized Cover Epoch TeamScales

universe u v

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}

theorem EpochScales.copy_rate {S : SiteSchedule e} {a extra : ℕ} (s : EpochScales S a extra) :
    (s.τ : ℝ)*Real.logb 2 (epochCopies S) ≤ (s.α : ℝ) := by
  have h := s.rate (epochCopies_pos S) (epochGrowth_bounds S extra).2.1
  have pos : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  linarith

/-- Exponents and uniform runtime estimates for the same normalized epoch
and fixed machine-size choices. The fourth and fifth integer parameters
bound the packet translator, independent of the later field chart. -/
structure JointSchedule {S : SiteSchedule e} {a extra : ℕ} (s : EpochScales S a extra)
    (E d Q A B j : ℕ) where
  /-- Largest admitted batch exponent. -/
  ω : ℝ
  /-- Exponent of the actual batch size. -/
  ρ : ℝ
  /-- Exponent of the candidate circuit size. -/
  σ : ℝ
  sigma_pos : 0 < σ
  sigma_rho : σ < ρ
  rho_omega : ρ < ω
  parse_gap : 3*ρ < (s.τ:ℝ)/20
  publicWork : WorkBudget s d Q ω
  geometry : GeometryBudget E d (epochCopies S) s.α s.τ ω
  program : ProgramBudget s.α s.τ E d ω
  machine : MachineBudget.{u} s.α s.τ E d A B j ω

/-- Choose the processor exponent after the fixed machine and history bounds
are known. Any additional fixed-program cutoff can be included in the same
choice. Neither stretched-exponential parameter has yet been selected. -/
theorem exists_jointSchedule {S : SiteSchedule e} {a extra : ℕ} (s : EpochScales S a extra)
    (ha : 1 ≤ a) (E d Q A B j : ℕ) {limit : ℝ} (hlimit : 0 < limit) :
    ∃ b : JointSchedule.{u} s E d Q A B j, b.ω ≤ limit := by
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  obtain ⟨wm,hm,machine⟩ := exists_machineBudget.{u} α0 s.alpha_small τ0 s.tau_small E d A B j
  obtain ⟨wg,hg,geometry⟩ := exists_geometryBudget α0 s.alpha_small τ0 s.tau_small E d (epochCopies S)
  obtain ⟨wp,hp,work⟩ := exists_workBudget s ha d Q
  obtain ⟨wt,ht,program⟩ := exists_programBudget α0 s.alpha_small τ0 s.tau_small E d
  let ω := min limit (min wt (min wp (min wg wm)))
  have hω : 0 < ω := lt_min hlimit (lt_min ht (lt_min hp (lt_min hg hm)))
  let ρ := min ω ((s.τ:ℝ)/60)/2
  have hρ : 0 < ρ := by dsimp [ρ]; exact div_pos (lt_min hω (by positivity)) (by norm_num)
  have hρw : ρ < ω := by
    have h := min_le_left ω ((s.τ:ℝ)/60)
    dsimp [ρ]; linarith
  have gap : 3*ρ < (s.τ:ℝ)/20 := by
    have h := min_le_right ω ((s.τ:ℝ)/60)
    dsimp [ρ]; linarith
  have hus : ω ≤ min wt (min wp (min wg wm)) := min_le_right ..
  have hu := hus.trans (min_le_right ..)
  have hgm := hu.trans (min_le_right ..)
  exact ⟨⟨ω,ρ,ρ/2,by positivity,by linarith,hρw,gap,
    work.shrink (hu.trans (min_le_left ..)), geometry.shrink (hgm.trans (min_le_left ..)),
    program.shrink (hus.trans (min_le_left ..)),machine.shrink (hgm.trans (min_le_right ..))⟩,min_le_left ..⟩

variable {S : SiteSchedule e} {a extra : ℕ} {s : EpochScales S a extra} {E d Q A B j : ℕ}

/-- Use the actual evaluator's 64-register sorter edge type. The subtotal
and occurrence words share the chosen RAM word capacity. -/
noncomputable def JointSchedule.physical (b : JointSchedule.{u} s E d Q A B j) : StretchSchedule :=
  physicalSchedule b.sigma_pos b.sigma_rho (epochCopies S) (epochCopies_pos S)
    (by exact_mod_cast s.tau_pos.le) s.copy_rate (by linarith [s.alpha_small]) 64 (E+1) (E+1) (E+1)

/-- The source multiplicity and all machine widths agree on every positive input. -/
theorem JointSchedule.sizes (b : JointSchedule.{u} s E d Q A B j) {n : ℕ} (hn : 1 ≤ n) :
    let R := teams s.α s.τ (epochCopies S) n
    let w := logWidth (stretch b.ρ n) n^(E+1)
    b.physical.teamsPred n+1 = R ∧ b.physical.link n = link ((s.τ:ℝ)/5) R n ∧
    b.physical.word n = w ∧ b.physical.tally n = w ∧ b.physical.multBits n = w := by
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  apply physicalSchedule_teams
  · exact_mod_cast s.alpha_pos.le
  · exact hn

/-- Calibration precedes all hardware and length choices. The returned
normalized epoch runs on enriched public states, including complete-pin programs. -/
theorem exists_calibrated_scales (K : Type*) [Field K] (e : PaidIdentity F D m)
    (hm : 0 < m) (minimum extra : ℕ) :
    ∃ cube : FixedCube K, minimum ≤ cube.h*cube.b ∧
      ∃ S : SiteSchedule e, (∀ t ≥ S.floor, S.FitsLevels t ∧ S.HasLeaves t ∧ S.RunsEnriched.{v} t) ∧
        Nonempty (EpochScales S (cube.pred+1) extra) := by
  obtain ⟨cube,hc⟩ := exists_fixedCube K minimum
  obtain ⟨S,run⟩ := exists_enriched_executions.{v} e hm
  exact ⟨cube,hc,S,run,exists_epochScales S (cube.pred+1) extra (by omega)⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointLength
section
/-! # Simultaneous room on the actual stretched sequence of lengths

The rounded output offset is one below the terminal site depth. This
identifies each program's input cover with the preceding epoch's output.
The chart is selected only after the processor length and ground field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Epoch Packing PackedHistoryCircuit.Normalized TeamScales
open VPVNP MvPolynomial Branch

universe u v

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
variable {S : SiteSchedule e} {a extra : ℕ} {s : EpochScales S a extra} {E d Q A B j : ℕ}

/-- The parse network fits at the largest admitted candidate size. The
geometric estimates use the exact rounded initial and terminal covers. -/
structure LengthBudget (b : JointSchedule.{u} s E d Q A B j) (cut n : ℕ) : Prop where
  replication : (n + stretch b.σ n + 2)^24 ≤ stretch b.ρ n
  parse : ((180000000*(n*stretch b.ρ n)*(Nat.clog 2 (2*n*stretch b.ρ n)+3)^3 : ℕ):ℝ) ≤
    volume s.τ (stretch b.ρ n) n
  teams : 3 ≤ b.physical.teamsPred n+1 ∧ (b.physical.teamsPred n+1:ℕ) ≤ (n:ℝ)^(2*(s.α:ℝ))
  cover : let r := stretch b.ρ n
    let start := CoverScale.initialDepth (Cube D) r n
    let finish := start-S.drop*epochs s.τ n
    S.floor+1 ≤ finish ∧ finish+S.drop*epochs s.τ n = start ∧
    (r:ℝ)*(n:ℝ)^(9/10:ℝ)/CoverScale.factor (Cube D) < CoverScale.sites (Cube D) start ∧
    (CoverScale.sites (Cube D) start:ℝ) ≤ (r:ℝ)*(n:ℝ)^(9/10:ℝ) ∧
    (r:ℝ)*(n:ℝ)^(9/10-(s.α:ℝ)/10)/CoverScale.factor (Cube D) < CoverScale.sites (Cube D) finish
  offsets : let start := CoverScale.initialDepth (Cube D) (stretch b.ρ n) n
    ∀ t < epochs s.τ n, ∃ low ≥ S.floor,
      low+1 = start-S.drop*(t+1) ∧ S.high low = start-S.drop*t
  levels : let start := CoverScale.initialDepth (Cube D) (stretch b.ρ n) n
    let word := fun i => (S.source.pattern i).word
    (∀ t i, Shortening.PublicCapacity.seedDepth word S.last start t i ≤ start+1) ∧
    ∀ t < epochs s.τ n, ∀ i, ∃ z : ℕ, 1 ≤ z ∧
      z+2*word i = Shortening.PublicCapacity.seedDepth word S.last start t i ∧
      cut ≤ z+2*word i+2*word i ∧
      z+2*word i+2*word i =
        Shortening.Adaptive.Levels.level word (Shortening.PublicCapacity.terminalDepth word S.last start t) S.last i.val+1
  localCall : PacketBudgetAt A B j n (stretch b.ρ n)
  logs : (logWidth (stretch b.ρ n) n:ℝ)^d ≤ (n:ℝ)^((s.τ:ℝ)/2000)

theorem JointSchedule.eventually_lengths (b : JointSchedule.{u} s E d Q A B j) (cut : ℕ) :
    ∀ᶠ n : ℕ in atTop, LengthBudget b cut n := by
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have cov := s.rate (epochCoverLoss_pos S) (epochGrowth_bounds S extra).2.2.1
  have he : (s.τ:ℝ)*Real.logb 2 ((CoverScale.factor (Cube D):ℝ)^S.drop) ≤ (s.α:ℝ)/10 := by
    simpa only [epochCoverLoss,Nat.cast_pow] using cov
  have small : (s.α:ℝ)/10 < 9/10 := by linarith [s.alpha_small]
  have cover := CoverScale.eventually_depths (Cube D) S.drop S.floor τ0.le he small
  have seeds := Shortening.PublicCapacity.eventually_schedule_levels (fun i => (S.source.pattern i).word) S.last
    (Cube D) cut τ0.le he small
  filter_upwards [ParseBatchVerifier.eventually_replication b.sigma_pos b.sigma_rho,
    ParseBatchVerifier.eventually_parse_volume (b.sigma_pos.trans b.sigma_rho) b.parse_gap,
    eventually_many_teams α0 (s.τ:ℝ) (epochCopies_pos S) 3,cover,seeds,
    b.machine.packet.stretched b.rho_omega.le,b.machine.log.stretched b.rho_omega.le,
    eventually_ge_atTop 1] with n rep parse many sites ranges packet logs hn
  let r := stretch b.ρ n
  let start := CoverScale.initialDepth (Cube D) r n
  have hc := sites r (stretch_one ..)
  refine ⟨rep,parse,?_,hc,?_,ranges r (stretch_one ..),packet,logs⟩
  · rw [(b.sizes hn).1]
    exact ⟨many,teams_le (epochCopies_pos S) hn τ0.le s.copy_rate⟩
  · change ∀ t < epochs s.τ n, ∃ low ≥ S.floor,
      low+1 = start-S.drop*(t+1) ∧ S.high low = start-S.drop*t
    intro t ht
    let T := epochs s.τ n
    have cap : S.drop*T ≤ start := by
      have q : start-S.drop*T+S.drop*T=start := hc.2.1
      omega
    have ht' : t+1 ≤ T := ht
    have used := Nat.mul_le_mul_left S.drop ht'
    have floor : S.floor+1 ≤ start-S.drop*T := hc.1
    have hi : S.drop*(t+1) = S.drop*t+S.drop := Nat.mul_succ ..
    have hu : S.drop*t+S.drop ≤ start := hi ▸ used.trans cap
    have back : start-S.drop*(t+1)-1+1 = start-S.drop*(t+1) := by omega
    refine ⟨start-S.drop*(t+1)-1,by omega,by omega,?_⟩
    change (start-S.drop*(t+1)-1+1)+S.drop = start-S.drop*t
    rw [back,hi]
    omega

/-- Every rounded execution in this common range has its genuine calibrated
enriched state program, leaves and terminal bounds at the required absolute level. -/
theorem LengthBudget.epochs {b : JointSchedule.{u} s E d Q A B j} {cut n : ℕ}
    (h : LengthBudget b cut n)
    (run : ∀ z ≥ S.floor, S.FitsLevels z ∧ S.HasLeaves z ∧ S.RunsEnriched.{v} z) :
    let start := CoverScale.initialDepth (Cube D) (stretch b.ρ n) n
    ∀ t < TeamScales.epochs s.τ n, ∃ z, S.high z = start-S.drop*t ∧
      z+1 = start-S.drop*(t+1) ∧ S.FitsLevels z ∧ S.HasLeaves z ∧ S.RunsEnriched.{v} z := by
  intro start t ht
  obtain ⟨z,good,finish,initial⟩ := h.offsets t ht
  exact ⟨z,initial,finish,run z good⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointWords
section
/-! # Word capacities on the stretched schedule

All counts of polynomial size in the full batch and length, including the
public tallies and private entry multiplicities, fit the selected word power.
The actual sorter-port estimate bounds that word by the processor length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing PackedHistoryCircuit.Normalized

universe u

/-- A squared logarithmic word transports all fixed polynomials in the
combined input and batch size, with one threshold for every positive batch. -/
theorem eventually_polynomial_words (C d E : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      C*(r*n+1)^d < 2^((logWidth r n)^(E+2)) := by
  filter_upwards [eventually_ge_atTop (2^(C+d+2)),eventually_ge_atTop 1] with n threshold hn
  intro r hr
  let L := logWidth r n
  have logEq : L = Nat.clog 2 (2*n*r) := Shortening.PublicCapacity.public_logWidth n r
  have wide : 2^(C+d+2) ≤ 2*n*r :=
    threshold.trans ((show n ≤ 2*n by omega).trans (Nat.le_mul_of_pos_right _ hr))
  have lower : C+d+2 ≤ L := by
    rw [logEq,← Nat.clog_pow 2 (C+d+2) (by decide)]
    exact Nat.clog_mono_right 2 wide
  have rn : r*n+1 ≤ 2*n*r := by
    rw [Nat.mul_comm r n]
    nlinarith only [Nat.mul_pos hn hr]
  have field : r*n+1 ≤ 2^L := rn.trans (logEq ▸ Nat.le_pow_clog (by decide) _)
  have widen : d*L+2*L ≤ L^2 := by
    have h := Nat.mul_le_mul_right L (show d+2 ≤ L by omega)
    simpa only [Nat.add_mul,pow_two] using h
  have square : C+L*d < L^2 := by rw [Nat.mul_comm L d]; omega
  have width : L^2 ≤ L^(E+2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc
    C*(r*n+1)^d ≤ 2^C*(2^L)^d :=
      Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left field _)
    _ = 2^(C+L*d) := by rw [pow_add,pow_mul]
    _ < 2^(L^(E+2)) := Nat.pow_lt_pow_right (by decide) (square.trans_le width)

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
variable {S : SiteSchedule e} {a extra : ℕ} {s : EpochScales S a extra} {E d Q A B j : ℕ}

/-- The machine, tally, and private-multiplicity words fit their fields and
the true processor ceiling simultaneously. -/
theorem JointSchedule.eventually_word_capacity (b : JointSchedule.{u} s (E+1) d Q A B j) (C k : ℕ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let value := C*(r*n+1)^k
      logWidth r n ≤ b.physical.word n ∧ b.physical.word n ≤ n ∧
        value < 2^b.physical.word n ∧ value < 2^b.physical.tally n ∧
        value < 2^b.physical.multBits n := by
  filter_upwards [eventually_polynomial_words C k E,(b.machine.ports 1).stretched b.rho_omega.le,
    eventually_ge_atTop 1] with n words ports hn
  let r := stretch b.ρ n
  let L := logWidth r n
  have hr := stretch_one b.ρ n
  have hl : 1 ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from Shortening.PublicCapacity.public_logWidth n r]
    exact (show 1 ≤ Nat.clog 2 2 by decide).trans
      (Nat.clog_mono_right _ (by nlinarith only [Nat.mul_le_mul hn hr] : 2 ≤ 2*n*r))
  have cap : L^(E+2) ≤ n := by
    change 1*TeamContraction.Wires.innerWidth r 64 (L^(E+2)) _ (L^(E+2)+1) ≤ n at ports
    unfold TeamContraction.Wires.innerWidth at ports
    omega
  have fit := words r hr
  exact ⟨Nat.le_self_pow (by omega) _,cap,fit,fit,fit⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointPlacement
section
/-! # Simultaneous cell, cube-group and exterior budgets -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing PackedHistoryCircuit.Normalized TeamScales Packing Epoch
open VPVNP BurstRAM TeamContraction

universe u

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {G : PaidIdentity F D m}
variable {S : SiteSchedule G} {a extra : ℕ} {s : EpochScales S a extra} {E d Q A B j : ℕ}

/-- The same rational parameters meet the slack and traffic conditions used
for native label selection and cube-group enumeration. -/
theorem EpochScales.label_slack (s : EpochScales S a extra) :
    (s.τ:ℝ)/5 < (s.α:ℝ)/3 ∧
    24*(s.α:ℝ)*a+1/4 < 1-(s.τ:ℝ)/5 ∧ 8*(s.α:ℝ)*a < 1-(s.τ:ℝ)/5 := by
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have bounds := s.alpha_cube
  have hτ := s.tau_small
  have hs := s.alpha_small
  refine ⟨?_,?_,?_⟩ <;> nlinarith only [α0,bounds,hτ,hs]

/-- Word blocks at the exact input-cover volume fit the literal and exterior
links. Packet padding and loads fit for the actual cube block size. -/
theorem JointSchedule.eventually_placement {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s E d Q A B j) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let V := CoverScale.sites (Cube D) (CoverScale.initialDepth (Cube D) r n)
      let ξ := (s.τ:ℝ)/5
      let l := Cube.alphabet s.α n
      let X := exterior ξ r n*R
      (∀ slots : ℕ, 0 < slots → slots ≤ r*n → let g := Packing.blockWidth slots V
        0 < g ∧ slots ≤ V*g ∧ g ≤ literal s.α n ∧ g ≤ b.physical.link n) ∧
      ((cube.pred+1:ℕ):ℝ)/l ≤ 1/10^6 ∧ 1024*(10*(M+1)+4)*R ≤ l ∧
      Cube.Physical.blocksFor X (cube.h*cube.b) (l^(cube.pred+1)) *
        (cube.h*cube.b)*(l^(cube.pred+1))^2 ≤ 5*X ∧
      ∀ z : ℕ, z ≤ 3*R*r*literal s.α n → 4096*z ≤ X := by
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have cap := ExternalSew.eventually_block_fields (Cube D) α0 s.alpha_small τ0.le s.tau_small
    (epochCopies_pos S) s.copy_rate
  have cub := Cube.Physical.eventually_group_charge_room α0 s.label_slack.1 (cube.pred+1)
    (cube.h*cube.b) M cube.block_pos s.label_slack.2.2
  filter_upwards [cap,cub,b.eventually_lengths 0,eventually_ge_atTop 1] with n hb hc fits hn
  let r := stretch b.ρ n
  have hr := stretch_one b.ρ n
  have gr := hc r _ hr (by have := fits.teams.1; omega) fits.teams.2
  exact ⟨hb r hr,gr⟩

/-- A trusted timed or field-valued processor has the correct sorter geometry
and complete literal stream, while the final nonlocal width fits the budget.
All three conclusions refer to the same processor and team parameters. -/
theorem JointSchedule.eventually_program (b : JointSchedule.{u} s E d Q A B j)
    {pc μ g : ℕ} {Qstate Γ : Type} [Fintype Qstate]
    (P : TeamOpcode.Program pc 64 32 8) (lib : Fin 8 → TeamSite.Macro Qstate Γ μ g)
    (physical : UniversalMachine.Program) (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      FieldProcessor.Scale physical pc 64 32 s.α ((s.τ:ℝ)/5) r n (b.physical.teamsPred n)
        (b.physical.word n) (Wires.sortExponent (block ((s.τ:ℝ)/5) n)) ∧
      programStreamAt physical E d s.α C n r ∧
      nonlocalWidthAt s.τ d C S.error ε n r := by
  filter_upwards [(b.program.table P lib physical).stretched b.rho_omega.le,
    (b.program.stream C hC physical).stretched b.rho_omega.le,
    (b.program.nonlocalWidth C S.error ε hC S.error_pos.le hε).stretched b.rho_omega.le]
    with n geom stream nonlocalWidth
  exact ⟨geom _,stream,nonlocalWidth⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPhysicalSchedule
section
/-! # The fixed cube, calibrated epochs and physical program on one stretch schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing PackedHistoryCircuit.Normalized TeamScales VPVNP.BurstRAM

universe u v

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}

/-- Fix the prime-field cube, calibrated shortening and rational exponents.
The later integer overheads may depend on that calibration. All processor and
circuit exponents are fixed before any length, finite branch field or program
input is supplied. The selected schedule uses word power at least two. -/
theorem exists_physical_schedule (K : Type*) [Field K] (e : PaidIdentity F D m)
    (hm : 0 < m) (minimum : ℕ) :
    ∃ cube : FixedCube K, minimum ≤ cube.h*cube.b ∧
    ∃ S : SiteSchedule e, (∀ z ≥ S.floor, S.FitsLevels z ∧ S.HasLeaves z ∧ S.RunsEnriched.{v} z) ∧
    ∀ extra : ℕ, ∃ s : EpochScales S (cube.pred+1) extra,
    ∀ E d Q A T B j H R k : ℕ, ∀ limit : ℝ, 0 < limit →
    ∃ b : JointSchedule.{u} s (E+1) d Q A B j, b.ω ≤ limit ∧
      AdmissibleRange b.ω (PrivateCellBudgetAt A T B j H R k) ∧
      ∀ cut : ℕ, ∀ᶠ n : ℕ in atTop,
        LengthBudget b cut n ∧ PrivateCellBudgetAt A T B j H R k n (stretch b.ρ n) := by
  obtain ⟨cube,hc⟩ := exists_fixedCube K minimum
  obtain ⟨S,run⟩ := exists_enriched_executions.{v} e hm
  refine ⟨cube,hc,S,run,?_⟩
  intro extra
  obtain ⟨s⟩ := exists_epochScales S (cube.pred+1) extra (by omega)
  refine ⟨s,?_⟩
  intro E d Q A T B j H R k limit hlimit
  obtain ⟨v,hv,_,cell⟩ := exists_machineBudget_with_private.{u}
    (by exact_mod_cast s.alpha_pos) s.alpha_small (by exact_mod_cast s.tau_pos) s.tau_small
    (E+1) d A T B j H R k
  obtain ⟨b,hb⟩ := exists_jointSchedule.{u} s (by omega) (E+1) d Q A B j (lt_min hlimit hv)
  have fit := cell.shrink (hb.trans (min_le_right ..))
  exact ⟨b,hb.trans (min_le_left ..),fit,fun cut => (b.eventually_lengths cut).and (fit.stretched b.rho_omega.le)⟩

variable {S : SiteSchedule e} {a extra : ℕ} {s : EpochScales S a extra} {E d Q A B j : ℕ}

/-- The actual frame, record caps, program's complete routing clock, serialized
geometry, sorter lanes and validator fit at one length. The program and costs
precede the common threshold. The tested descriptor, private input and the
counts of its execution may vary afterward. -/
theorem JointSchedule.eventually_runs (b : JointSchedule.{u} s E d Q A B j) (cut c : ℕ)
    (P₁ P₂ : ℝ) (h₁ : 0 ≤ P₁) (h₂ : 0 ≤ P₂)
    {pc μ g : ℕ} {Qstate Γ : Type} [Fintype Qstate]
    (P : TeamOpcode.Program pc 64 32 8) (lib : Fin 8 → TeamSite.Macro Qstate Γ μ g) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let w := b.physical.word n
      LengthBudget b cut n ∧
      historyWorkAt S.fanIn S.rounds d Q s.α s.τ (epochGrowth S extra) P₁ n r ∧
      sewnWorkAt s.α s.τ (epochGrowth S extra) P₁ d n r ∧
      evaluatorWorkAt a d (epochCopies S) s.α s.τ P₁ P₂ n r ∧
      jointGeometryAt P lib E d (epochCopies S) s.α s.τ P₁ P₂ n r ∧
      c*TeamContraction.Wires.innerWidth r 64 w
        (TeamContraction.Wires.sortExponent (block ((s.τ:ℝ)/5) n)) (w+1) ≤ n :=
  (b.eventually_lengths cut).and (((b.publicWork.history P₁ h₁).stretched b.rho_omega.le).and
    (((b.publicWork.sewn P₁ h₁).stretched b.rho_omega.le).and
      (((b.publicWork.evaluator P₁ P₂ h₁ h₂).stretched b.rho_omega.le).and
        (((b.geometry P₁ P₂ h₁ h₂ P lib).stretched b.rho_omega.le).and
          ((b.machine.ports c).stretched b.rho_omega.le)))))

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenGridProcessors
section
/-! # One initial physical tile for every processor in the selected batch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Packing Filter TeamScales Epoch PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {F : Type} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
    {a extra E degree Q A B j : ℕ} {s : EpochScales S a extra}

/-- The initial cover grows faster than its fixed single-level loss, so
after one common threshold the physical tile list covers the whole batch. -/
theorem JointSchedule.eventually_frozen_grid_processors (b : JointSchedule s E degree Q A B j) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      r ≤ ExternalSew.GridHosts.tileCount (Fintype.card (Cube D)) (CoverScale.initialDepth (Cube D) r n-1) := by
  filter_upwards [b.eventually_lengths 0,eventually_rpow_gap (by norm_num : (0:ℝ)<9/10) (CoverScale.factor (Cube D))]
    with n measured floor
  let r := stretch b.ρ n
  let start := CoverScale.initialDepth (Cube D) r n
  have positive : 0 < start := Nat.succ_pos _
  have tile : ExternalSew.GridHosts.tileCount (Fintype.card (Cube D)) (start-1) = CoverScale.sites (Cube D) start := by
    have h : start-1+2=start+1 := by omega
    simp only [ExternalSew.GridHosts.tileCount,CoverScale.sites,h,Fintype.card_fun,Fintype.card_fin]
  rw [Real.rpow_zero,mul_one] at floor
  have factorPos : (0:ℝ) < CoverScale.factor (Cube D) := by exact_mod_cast zero_lt_one.trans (CoverScale.one_lt_factor _)
  have lower : (r:ℝ) ≤ (CoverScale.sites (Cube D) start : ℝ) :=
    ((le_div_iff₀ factorPos).mpr (mul_le_mul_of_nonneg_left floor (by positivity))).trans measured.cover.2.2.1.le
  change r ≤ ExternalSew.GridHosts.tileCount _ (start-1)
  rw [tile]
  exact_mod_cast lower

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACubeArenaRate
section
/-! # Word width for the length-only cube and routing allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube BorderVNP.Cube.Tally Filter

variable {ι : Type*} {scale : ι → ℕ}

/-- A single exponent bounds the scalar on every length in the specified family. -/
def Poly (scale f : ι → ℕ) := ∃ e : ℕ, ∀ i, f i ≤ (scale i+2)^e

/-- Domination preserves a uniform polynomial bound. -/
theorem Poly.mono {f g : ι → ℕ} (h : Poly scale g) (hg : ∀ i, f i ≤ g i) : Poly scale f := by
  obtain ⟨e,he⟩ := h
  exact ⟨e,fun i ↦ (hg i).trans (he i)⟩

/-- Fixed integers are uniformly representable. -/
theorem Poly.const (k : ℕ) : Poly scale (fun _ ↦ k) :=
  ⟨k,fun i ↦ (Nat.lt_two_pow_self (n:=k)).le.trans (Nat.pow_le_pow_left (by omega) _)⟩

/-- Adding two address spans gives another uniformly polynomial span. -/
theorem Poly.add {f g : ι → ℕ} (hf : Poly scale f) (hg : Poly scale g) : Poly scale (fun i ↦ f i+g i) := by
  obtain ⟨e,he⟩ := hf
  obtain ⟨d,hd⟩ := hg
  refine ⟨max e d+1,fun i ↦ ?_⟩
  let B := scale i+2
  have bp : 0 < B := by dsimp [B]; omega
  have a : f i ≤ B^(max e d) := (he i).trans (Nat.pow_le_pow_right bp (le_max_left _ _))
  have b : g i ≤ B^(max e d) := (hd i).trans (Nat.pow_le_pow_right bp (le_max_right _ _))
  change _ ≤ B^(max e d+1)
  rw [pow_succ]
  calc _ ≤ B^(max e d)+B^(max e d) := Nat.add_le_add a b
       _ = B^(max e d)*2 := by omega
       _ ≤ _ := Nat.mul_le_mul_left _ (by dsimp [B]; omega)

/-- Array grids and fixed-width strides preserve uniform polynomial growth. -/
theorem Poly.mul {f g : ι → ℕ} (hf : Poly scale f) (hg : Poly scale g) : Poly scale (fun i ↦ f i*g i) := by
  obtain ⟨e,he⟩ := hf
  obtain ⟨d,hd⟩ := hg
  exact ⟨e+d,fun i ↦ (Nat.mul_le_mul (he i) (hd i)).trans_eq (pow_add ..).symm⟩

/-- The cube dimension is fixed before the length threshold. -/
theorem Poly.pow {f : ι → ℕ} (hf : Poly scale f) (k : ℕ) : Poly scale (fun i ↦ (f i)^k) := by
  obtain ⟨e,he⟩ := hf
  exact ⟨e*k,fun i ↦ (Nat.pow_le_pow_left (he i) k).trans_eq (pow_mul ..).symm⟩

/-- Scalar bounds on the public input sizes. The packet, singleton, pair-view,
owner, address, and receiving-cell allocations are computed from these. -/
structure LengthBounds (scale : ι → ℕ) (H : ι → CubeHeaderInstall.Inputs)
    (cells cables maxRows teams stride : ι → ℕ) : Prop where
  /-- High-water address of the preceding geometry computation. -/
  address : Poly scale (fun i ↦ (H i).header)
  /-- Coordinate alphabet size. -/
  symbols : Poly scale (fun i ↦ (H i).d)
  /-- Number of coordinate rows. -/
  axes : Poly scale (fun i ↦ (H i).a)
  /-- Padded block count. -/
  blocks : Poly scale (fun i ↦ (H i).blocks)
  /-- Maximum declared row word. -/
  cap : Poly scale (fun i ↦ (H i).cap)
  /-- Allocated final cell rows. -/
  cellCount : Poly scale cells
  /-- Public geometric cable capacity. -/
  cableCount : Poly scale cables
  /-- Capacity of the native transmission directory. -/
  rowCount : Poly scale maxRows
  /-- Number of teams. -/
  teamCount : Poly scale teams
  /-- Length-only upper bound on one receiving-cell address range. -/
  cellWidth : Poly scale stride

/-- Every one of the native arrays fits a single polynomial in the original
input and batch sizes, with exponent independent of the individual lengths. -/
theorem LengthBounds.arena (H : ι → CubeHeaderInstall.Inputs) (cells cables maxRows teams stride : ι → ℕ)
    (hbound : LengthBounds scale H cells cables maxRows teams stride) (n b h K s : ℕ) :
    Poly scale (fun i ↦ (⟨H i,n,b,h,K,s,cells i,cables i,maxRows i,teams i,stride i⟩ : Layout).stop) := by
  have choose : Poly scale (fun i ↦ (H i).d.choose 2) := (hbound.symbols.pow 2).mono (fun i ↦ Nat.choose_le_pow _ _)
  dsimp only [Layout.stop,Layout.cellBank,Layout.pairBase,TableLayout.reserveEnd,Layout.records,
    Layout.hostDirectory,Layout.pairDirectory,Layout.ownerBase,Layout.teamTotals,Layout.groupWeights,
    Layout.powerBase,Layout.ordinalBase,Layout.widthBase,Layout.dataMean,Layout.cableMean,Layout.demands,
    Layout.nodes,Layout.heads,Layout.publicBase,Layout.vertexBase,Layout.singleBank,Layout.packetEnd,
    CubeHeaderInstall.bankStop,CubeHeaderInstall.Inputs.packetBase,CubeHeaderInstall.Inputs.entries,
    Layout.vertexCap,Layout.alphabet,Physical.Owned.packetTrials,Layout.pairStride,CubeHeaderInstall.Inputs.volume]
  repeat' first
    | exact hbound.address | exact hbound.symbols | exact hbound.axes | exact hbound.blocks
    | exact hbound.cap | exact hbound.cellCount | exact hbound.cableCount | exact hbound.rowCount
    | exact hbound.teamCount | exact hbound.cellWidth | exact choose | exact Poly.const _
    | apply Poly.add | apply Poly.mul | apply Poly.pow

/-- A polynomially sized joint arena fits the paper's chosen logarithmic
hardware word, uniformly over all positive batch lengths. -/
theorem eventually_arena_word {L : ℕ × ℕ → Layout} (E : ℕ)
    (poly : Poly (fun p : ℕ × ℕ ↦ p.2*p.1) (fun p ↦ (L p).stop)) :
    ∀ᶠ t : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (L (t,r)).stop < 2^((TeamScales.logWidth r t)^(E+2)) := by
  obtain ⟨e,he⟩ := poly
  filter_upwards [Diagonal.eventually_polynomial_words (2^e) e E] with t word
  intro r hr
  have addr : (L (t,r)).stop ≤ (r*t+2)^e := he (t,r)
  have span : r*t+2 ≤ 2*(r*t+1) := by omega
  have bound := Nat.pow_le_pow_left span e
  rw [mul_pow] at bound
  exact (addr.trans bound).trans_lt (word r hr)

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACubeArenaGeometryRate
section
/-! # Polynomial word bounds for the actual cube header following geometry

The source scalars determine the secondary address and the declaration cap.
Bounding these derived quantities uses the geometry allocation and the actual
partition of padded bits into full packet incidences and singleton slots.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube BorderVNP.Cube.Physical CubeHeaderInstall

variable {ι : Type*} {scale : ι → ℕ}

/-- Both summands of the declaration cap are bounded by the ordered product
label pairs and their public padding widths. -/
theorem declarationCap_le (n d blocks b h s : ℕ) :
    declarationCap n d blocks b h s ≤
      (blocks*(d^(n+1))^2)*(h*s)+(d^(n+1))^2*(blocks*(h*b)) := by
  have packets := packet_count n d blocks 1
  simp only [padded,Nat.mul_one] at packets
  have packetBound := (Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0 < 2) n)).trans packets
  have slots := Fintype.card_congr (splitSlot n d blocks (h*b))
  rw [Fintype.card_sum] at slots
  have singles : Fintype.card (SingleSlot n d blocks (h*b)) ≤ (d^(n+1))^2*(blocks*(h*b)) := calc
    _ ≤ Fintype.card (Slot n d blocks (h*b)) := (Nat.le_add_left _ _).trans_eq slots.symm
    _ = _ := by simp [Slot,Label,pow_two]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ packetBound) singles

/-- With the template fixed, the complete declaration cap grows polynomially
in the alphabet and the number of padded blocks. -/
theorem declarationCap_poly {d blocks : ι → ℕ} (n b h s : ℕ)
    (symbols : Poly scale d) (padding : Poly scale blocks) :
    Poly scale (fun i => declarationCap n (d i) (blocks i) b h s) := by
  have z := (symbols.pow (n+1)).pow 2
  exact (((padding.mul z).mul (Poly.const (h*s))).add
    (z.mul (padding.mul (Poly.const (h*b))))).mono (fun _ => declarationCap_le ..)

/-- The native arena size for the header actually installed at the geometry
sentinel is bounded by polynomials in the public length parameters. -/
theorem geometryArena_poly (n b h K s : ℕ)
    (fresh profile gates outputs width word d blocks cells cables rows teams stride : ι → ℕ)
    (hf : Poly scale fresh) (hp : Poly scale profile) (hg : Poly scale gates)
    (ho : Poly scale outputs) (hw : Poly scale width) (hword : Poly scale word)
    (hd : Poly scale d) (hb : Poly scale blocks) (hc : Poly scale cells)
    (hwire : Poly scale cables) (hr : Poly scale rows) (ht : Poly scale teams)
    (hs : Poly scale stride) :
    Poly scale (fun i =>
      (⟨geometryInputs (fresh i) (profile i) (gates i) (outputs i) (width i) (word i)
          (d i) n (blocks i) b h s,n,b,h,K,s,cells i,cables i,rows i,teams i,stride i⟩ : Layout).stop) := by
  apply LengthBounds.arena
  refine ⟨?_,hd,Poly.const (n+1),hb,declarationCap_poly n b h s hd hb,hc,hwire,hr,ht,hs⟩
  have base := ((Poly.const 8).add ((Poly.const 4).mul hg)).add ((Poly.const 2).mul hp)
  have output := ho.mul (hw.add (Poly.const 1))
  have workspace := (base.add output).mul (hword.add (Poly.const 2))
  exact (hf.add workspace).mono (fun _ => GeometryAdvice.Allocation.stop_le ..)

/-- The hardware word occurring in the geometry allocation is itself a
polynomially bounded scalar for every fixed logarithmic power. -/
theorem scheduleWord_poly (order batch : ι → ℕ) (E : ℕ) :
    Poly (fun i => batch i*order i) (fun i => (TeamScales.logWidth (batch i) (order i))^E) := by
  apply Poly.pow
  refine ⟨2,fun i => ?_⟩
  change TeamScales.logWidth (batch i) (order i) ≤ (batch i*order i+2)^2
  rw [Shortening.PublicCapacity.public_logWidth]
  have le : Nat.clog 2 (2*order i*batch i) ≤ 2*order i*batch i :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  calc
    _ ≤ 2*order i*batch i := le
    _ = 2*(batch i*order i) := by ring
    _ ≤ (batch i*order i+2)^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)

/-- Polynomially bounded words fit the selected logarithmic-power machine
simultaneously for every admissible instance of a sufficiently large length. -/
theorem Poly.eventually_word (order batch value : ι → ℕ) (E : ℕ)
    (space : Poly (fun i => batch i*order i) value) :
    ∃ N : ℕ, ∀ i, N ≤ order i → 1 ≤ batch i →
      value i < 2^((TeamScales.logWidth (batch i) (order i))^(E+2)) := by
  obtain ⟨e,he⟩ := space
  obtain ⟨N,word⟩ := Filter.eventually_atTop.mp (Diagonal.eventually_polynomial_words (2^e) e E)
  refine ⟨N,fun i orderLarge batchPos => ?_⟩
  have bound := Nat.pow_le_pow_left (show batch i*order i+2 ≤ 2*(batch i*order i+1) by omega) e
  rw [mul_pow] at bound
  exact ((he i).trans bound).trans_lt (word _ orderLarge _ batchPos)

/-- A single threshold works for every admissible geometric arena, including
multiple choices of geometry or batch at the same input length. -/
theorem eventually_geometry_word (order batch : ι → ℕ) (L : ι → Layout) (E : ℕ)
    (space : Poly (fun i => batch i*order i) (fun i => (L i).stop)) :
    ∃ N : ℕ, ∀ i, N ≤ order i → 1 ≤ batch i →
      (L i).stop < 2^((TeamScales.logWidth (batch i) (order i))^(E+2)) :=
  space.eventually_word order batch _ E

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end
