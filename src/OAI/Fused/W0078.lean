-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0007
import OAI.Computability.BorderVNP.PackedTerminalRoutingCapacity
import OAI.Fused.W0024
import OAI.Computability.BorderVNP.PackedTerminalProgramRate
import OAI.Fused.W0072a
import OAI.Fused.W0066
import OAI.Fused.W0051
import OAI.Fused.W0058
import OAI.Computability.BorderVNP.PackedSewnPhysicalOperands
import OAI.Computability.BorderVNP.PackedHistorySewnTagModels
import OAI.Computability.BorderVNP.PackedFinalCellFields
import OAI.Fused.W0065
import OAI.Fused.W0034b
import OAI.Fused.W0025a
import OAI.Fused.W0062
import OAI.Fused.W0050
import OAI.Fused.W0049
import OAI.Computability.BorderVNP.PackedSubdivisionBoxRoster
import OAI.Fused.W0071
import OAI.Fused.W0056

-- SOURCE OAI.Computability.BorderVNP.PackedTerminalShape
section
/-! # Length-only dimensions of the terminal native geometry

The allocated arrays include the entire final product cover and every
reserved old cable and sewn exterior slot. Their dimensions depend only
on the calibrated schedule and the processor count.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Cover.AddressCircuit BorderVNP.Epoch Packing Shortening Shortening.PublicCapacity Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {a x : ℕ} (scale : EpochScales S a x)

/-- All circuit sizes and numeric widths passed to the full routed-cell
word emitter on the actual final cover. Padding and empty cells are charged
for every branch before any count profile is read. -/
theorem eventually_compiled_dimensions :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let V := CoverScale.sites (Cube D) start
      let T := epochs scale.τ n
      let d := EnrichedOuter.depth S start T
      let C := CoverScale.sites (Cube D) d
      let A := teams scale.α scale.τ (S.fanIn^S.rounds) n*V
      let J := (S.fanIn^S.rounds)^T*V
      let old := boundary S start T
      let M := old.edges+4*A
      let R := routingRows old C J A
      let W := (360*Fintype.card (Cube D)+60)*logWidth r n
      C≤V ∧ (R:ℝ) ≤ r*(n:ℝ)^(91/100:ℝ) ∧ R≤r*n ∧
        keyWidth (Fintype.card (Cube D)) (d+1)≤W ∧ 60*logWidth r n≤W ∧ Nat.clog 2 R≤W ∧
        ∀ controls extra, 3*M+(RoutingOutputs.count M C J A+((C+(J+C))+(controls+extra))) ≤ 3*R+controls+extra := by
  filter_upwards [eventually_routing_rows S scale,eventually_ge_atTop 1] with n bound hn
  intro r hr start V T d C A J old M R W
  have smaller : d+1 ≤ start+1 := by dsimp only [d,EnrichedOuter.depth]; omega
  have cells : C≤V := tiles_mono (Cube D) smaller
  have rows : (R:ℝ) ≤ r*(n:ℝ)^(91/100:ℝ) := bound r hr C cells
  have small : R≤r*n := by
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_mul,← Real.rpow_one (n:ℝ)]
    exact rows.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1≤(n:ℝ)) (by norm_num)) (Nat.cast_nonneg r))
  have allocated : 1+CellAddressCircuit.count old.sites M A C+J+A ≤ R := le_rfl
  have inRows : C≤R := by unfold CellAddressCircuit.count at allocated; omega
  have words := TerminalCells.sorting_width (Cube D) hr hn (d:=d) inRows small
  exact ⟨cells,rows,small,words.1,words.2.1,words.2.2,fun _ _ => TerminalCells.output_count allocated⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalPacketRate
section
/-! # Physical time of the shared terminal packet and routing emitter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Cover.AddressCircuit BorderVNP.Epoch Packing Shortening Shortening.PublicCapacity Diagonal TeamScales Filter
open VPVNP.VerifierNetwork GeometryAdviceRate CellPacketGeometry CellPacketGeometry.LiveWords
open TerminalCells Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport
open scoped Classical BorderVNP.Epoch.Cube

/-- A sparse scalar volume bounded per routing rectangle converts the complete
one-table terminal emitter's cubic cost into a single power of the physical
logarithmic word width. -/
theorem packet_cost_polynomial {R volume controls L h A K d : ℕ}
    (positive : 1≤h) (width : L ≤ K*h) (shape : volume+controls ≤ A*R*h^d) :
    (20000*R+250050*volume+controls)*(L+1)^3 ≤
      ((20000+250050*A)*(K+1)^3)*R*h^(d+3) := by
  have power : 1≤h^d := Nat.succ_le_of_lt (pow_pos positive d)
  have hr : R ≤ R*h^d := Nat.le_mul_of_pos_right _ power
  have linear : 20000*R+250050*volume+controls ≤ (20000+250050*A)*R*h^d := by
    calc
      _ ≤ 20000*(R*h^d)+250050*(volume+controls) := by
        have bound := Nat.mul_le_mul_left 20000 hr
        omega
      _ ≤ 20000*(R*h^d)+250050*(A*R*h^d) := Nat.add_le_add_left (Nat.mul_le_mul_left _ shape) _
      _ = _ := by ring
  have len : L+1 ≤ (K+1)*h := by rw [Nat.add_mul]; omega
  exact (Nat.mul_le_mul linear (Nat.pow_le_pow_left len 3)).trans_eq (by rw [pow_add]; ring)

/-- The three sort depths and the input-owner histogram fit the same physical
word once the actual public scalar volume fits. -/
theorem packet_depths {EPin IPin Orig : Type} [Fintype EPin] {s C L : ℕ}
    (T : Template EPin IPin Orig s C) (room : 4*T.publicVolume ≤ 2^L) :
    T.publicDepth≤L ∧ T.chunkDepth≤L ∧ T.recordDepth≤L ∧ Nat.clog 2 (s+C)≤L := by
  dsimp only [Template.publicDepth,Template.chunkDepth,Template.recordDepth]
  dsimp only [Template.publicVolume] at room
  exact ⟨Nat.clog_le_of_le_pow (by omega),Nat.clog_le_of_le_pow (by omega),
    Nat.clog_le_of_le_pow (by omega),Nat.clog_le_of_le_pow (by omega)⟩

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
  (S : SiteSchedule e) {alpha xx : ℕ} (scale : EpochScales S alpha xx)

/-- The native geometry clock and its entire serialized table at the true
terminal grid shape. The remaining numerical inputs are the source-pin DAG
charge and the sparse packet scalar volume; the joint emitter's size, all row
references and the number of output bits are derived from the constructed frame. -/
theorem eventually_terminal_packet_program (degree : ℕ) :
    ∃ ω : ℝ, 0<ω ∧ ∀ H : ℝ, 0≤H → ∀ A : ℕ,
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
    let start := CoverScale.initialDepth (Cube D) r n
    let tiles := CoverScale.sites (Cube D) start
    let epochsN := epochs scale.τ n
    let depth := EnrichedOuter.depth S start epochsN
    let shape := boundary S start epochsN
    let cells := CoverScale.sites (Cube D) depth
    let live := teams scale.α scale.τ (S.fanIn^S.rounds) n*tiles
    let originals := (S.fanIn^S.rounds)^epochsN*tiles
    let rows := routingRows shape cells originals live
    let L := (360*Fintype.card (Cube D)+60)*logWidth r n
    ∀ {X G Y Move EPin IPin Orig HistoryPins : Type} [Fintype HistoryPins] [Fintype X] [Fintype G] [Fintype Y] [Fintype Move] [Fintype EPin] [Fintype IPin]
      {reserve active b w ports v s k a pcells : ℕ}
      (hist : Frame (X ⊕ G) (Y ⊕ Unit)) (ord : G ≃ Fin active) (fits : active≤reserve) (input : X → Bool)
      (enum : Fin (Fintype.card (Cube D)) ≃ Cube D) (number : (Cube D → Deck (depth+1)) ≃ Fin cells)
      (cf : cells≤2^b) (p : Params) (_liveEq : (p.R+1)*p.sites = live) (vf : shape.sites≤2^w) (host width : Fin ports → ℕ)
      (name : ℕ → ℕ → ℕ) (hb : b≤w) (old : Fin originals → Fin shape.sites)
      (aux : Frame ((X ⊕ Fin reserve) ⊕ Y) (Fin shape.sites × Fin w))
      (read : RouteRows.Pins Move (Fintype.card (Cube D)) (depth+1) shape.sites shape.edges w → Y)
      (controls : Fin v → Fin (2^w)) (keep : Frame ((X ⊕ Fin reserve) ⊕ Y) HistoryPins) (T : Template EPin IPin Orig s pcells)
      (up : Frame ((Wires Move (Fintype.card (Cube D)) depth shape.sites shape.edges w b ⊕ Bool) ⊕ HistoryPins) (Base s k w EPin IPin))
      (anchors : Frame ((Wires Move (Fintype.card (Cube D)) depth shape.sites shape.edges w b ⊕ Bool) ⊕ HistoryPins) (Fin s × Fin a))
      (owner : Fin s → Fin pcells) (pin : Orig → T.Fields) (pad : s<2^a) (dest head : ℕ),
      1≤w → w≤60*logWidth r n → k≤L → a≤L →
      T.publicVolume+v ≤ A*rows*(logWidth r n)^degree →
      let shared := aux.size+keep.size+up.size+anchors.size
      ((hist.size+3*(reserve-active)+3+reserve+shared:ℕ):ℝ) ≤ H*r*(n:ℝ)^(92/100:ℝ) →
      let em := packetEmitter enum number cf p vf host width name hb old aux read controls keep T up anchors owner pin pad dest head
      let table := geometryTable hist ord fits em input
      let o := (shape.edges+p.slots)*3+
        (Packing.RoutingOutputs.count (shape.edges+p.slots) cells originals live+
          ((cells+(originals+cells))+(v+Total T.publicDepth T.chunkDepth)))
      ((ticks table.size reserve o w (60*logWidth r n)+GeometryAdviceRate.packetWords table.size reserve o w*(60*logWidth r n):ℕ):ℝ) <
        r*(n:ℝ)^(93/100:ℝ) := by
  let coeff := 360*Fintype.card (Cube D)+60
  obtain ⟨ω₁,hω₁,rate⟩ := eventually_terminal_program S scale (degree+3) 1
  obtain ⟨ω₂,hω₂,logSmall⟩ := exists_polylog_budget degree (by norm_num : (0:ℝ)<1)
  refine ⟨min ω₁ ω₂,lt_min hω₁ hω₂,fun H hH A => ?_⟩
  let B := (20000+250050*A)*(coeff+1)^3
  filter_upwards [rate H (B:ℝ) 60 hH (Nat.cast_nonneg _) (by norm_num),eventually_compiled_dimensions S scale,
    logSmall,eventually_ge_atTop 1,eventually_ge_atTop (4*A)] with n clock dims logs hn coefficient
  intro r hr bound start tiles epochsN depth shape cells live originals rows L X G Y Move EPin IPin Orig HistoryPins _ _ _ _ _ _ _
    reserve active b w ports v s k a pcells hist ord fits input enum number cf p liveEq vf host width name hb old aux read controls keep
    T up anchors owner pin pad dest head positive words wk wa mass shared sharedBound em table o
  obtain ⟨cfit,_,rowCap,key,sixty,logR,_⟩ := dims r hr
  have narrow (v : ℝ) (hv : min ω₁ ω₂ ≤ v) : (r:ℝ) ≤ 2^((n:ℝ)^v) :=
    bound.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hv))
  have logN : (logWidth r n)^degree ≤ n := by
    have logR := logs r hr (narrow ω₂ (min_le_right ..))
    rw [Real.rpow_one] at logR
    exact_mod_cast logR
  have nle : n≤r*n := Nat.le_mul_of_pos_left _ hr
  have polynomial := Nat.mul_le_mul (Nat.mul_le_mul (coefficient.trans nle) rowCap) (logN.trans nle)
  have limit : 4*T.publicVolume ≤ (r*n)^3 := by
    calc
      _ ≤ 4*(A*rows*(logWidth r n)^degree) := Nat.mul_le_mul_left _ ((Nat.le_add_right _ _).trans mass)
      _ = ((4*A)*rows)*(logWidth r n)^degree := by ring
      _ ≤ (r*n)*(r*n)*(r*n) := polynomial
      _ = _ := by ring
  have baseRoom : r*n≤2^(logWidth r n) := by
    rw [public_logWidth]
    exact (show r*n≤2*n*r by nlinarith only [Nat.zero_le (n*r)]).trans (Nat.le_pow_clog (by decide) _)
  have paddedRoom : 4*T.publicVolume ≤ 2^L := by
    have h₃ : (2^(logWidth r n))^3 = 2^(3*logWidth r n) := by rw [← pow_mul,Nat.mul_comm]
    exact limit.trans ((Nat.pow_le_pow_left baseRoom 3).trans (h₃.le.trans
      (Nat.pow_le_pow_right (by decide) (show 3*logWidth r n ≤ L by omega))))
  obtain ⟨wp,wd,wb,wh⟩ := packet_depths T paddedRoom
  have wr : w≤L := words.trans sixty
  have allocation : 1+Packing.CellAddressCircuit.count shape.sites (shape.edges+p.slots) ((p.R+1)*p.sites) cells+
      originals+(p.R+1)*p.sites ≤ rows := by
    have slot : p.slots = 4*live := by unfold Params.slots; rw [←liveEq]; ring
    rw [slot,liveEq]; rfl
  have actual := packetEmitter_size enum number cf p vf host width name hb old aux read controls keep T up anchors owner pin
    pad dest head allocation key ⟨hb.trans wr,wr,logR⟩ wk wa wp wd wb wh
  have charge := packet_cost_polynomial (GeometryAdviceRate.indexWidths hr hn).1
    (le_rfl : L≤coeff*logWidth r n) mass
  have total := actual.trans (Nat.add_le_add_left charge _)
  have boundEm : ((em.size+o*w:ℕ):ℝ) ≤ shared+(B:ℝ)*rows*(logWidth r n:ℝ)^(degree+3) := by
    have numerals : em.size+o*w ≤ shared+B*rows*(logWidth r n)^(degree+3) := by
      dsimp only [o]
      rw [←liveEq]
      exact total
    exact_mod_cast numerals
  have program := clock r hr (narrow ω₁ (min_le_left ..)) cells cfit (60*logWidth r n) shared hist ord fits em input positive
    (by norm_num) sharedBound
  specialize program (by
    simpa only [o,liveEq] using boundEm)
  simpa only [o,liveEq] using program

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalInnerTagModels
section
/-! # All pointwise sparse observations on the selected normalized inner history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Programs

open Crossing Diagonal.ExternalSew

/-- In a parallel disjoint union, retaining an original private predicate reads only
the matching child, even when different copies have equal public descriptions. -/
theorem carryPred_parallel {D k : ℕ} {P : Type} {bits : P → ℕ}
    {N M : Fin k → Network D P bits} (r : ∀ j, Retains (N j) (M j))
    (pred : ((j : Fin k) × (N j).Site) → (ℕ → Bool) → Prop) :
    @carryPred ((j : Fin k) × (N j).Site) ((j : Fin k) × (M j).Site) (Retains.parallel r).site pred =
      fun (v : (j : Fin k) × (M j).Site) b => @carryPred (N v.1).Site (M v.1).Site
        (r v.1).site (fun u => pred ⟨v.1,u⟩) v.2 b := by
  funext v b
  obtain ⟨j,v⟩ := v
  apply propext
  constructor
  · intro h u eq
    exact h ⟨j,u⟩ (congrArg (Sigma.mk j) eq)
  · rintro h ⟨i,u⟩ eq
    change (⟨i,(r i).site u⟩ : (a : Fin k) × (M a).Site) = ⟨j,v⟩ at eq
    obtain rfl : i = j := congrArg Sigma.fst eq
    exact h u (eq_of_heq (Sigma.mk.inj eq).2)

end Packing.Inherited.Site.Programs

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Adaptive Packing Packing.Inherited Epoch.Round
open Diagonal.CellEntries Diagonal.ExternalSew Site.Programs
open scoped Classical
attribute [local instance] portFintype

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

variable {D m k b exp : ℕ} [NeZero D] {K I P E Team Param Gadget : Type}
    [Field K] [Field E] [Fintype I] [Fintype P] [Fintype Team] [Fintype Param]
    {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e : PaidIdentity K D m} (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows)
    (layout : F.SiteModelRows store rows) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)

local notation3 "leaf₀" => (fun a => (view 0 a).pack)
local notation3 "net₀" => (fun n a => (view n a).pack.layout)
local notation3 "move₀" => DenseReplay.move (Team := Team) (Param := Param) (exp := exp) F y hy pos (namesStorage F store)

/-- Replaying any height of the real public histogram tree preserves the sparse
observation fiber for every locally assigned input and every original private choice. -/
theorem joined_replay_tagModels (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
    (initial : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (input : ∀ i, Tracked Team Param Gadget exp (view 0 (flat i)).pack.layout)
    (pred : ∀ i, (view 0 (flat i)).pack.layout.Site → (ℕ → Bool) → Prop)
    (models : ∀ i, TagModels (view 0 (flat i)).pack.layout (layout.edges 0 (flat i)) (rows.ports 0)
      (initial i) (input i).tags num (pred i))
    (q : (F.system.histories n hn (leavesEquiv k _ n flat)).Index) :
    let a := leavesEquiv k _ n flat
    let state := RowTrace.state F.system n hn a q
    let tracked := Replay.publicReplay F.system net₀ move₀ n hn a (Replay.flatInputs (net₀ 0) n flat input) q
    TagModels (view n state).pack.layout (layout.edges n state) (rows.ports n)
      (F.replayPrivatePrograms store rows (num ∘ pos) n hn a (nestedPrivatePrograms leaf₀ n flat initial) q)
      (@Tracked.tags _ _ _ _ _ _ (Replay.batchFinite k Team n) _ _ _ tracked) num
      (carryPred (normalizedAncestry F (namesStorage F store) n hn a q).site
        (fun v => let u := originalNames leaf₀ n flat v; pred u.1 u.2)) := by
  induction n with
  | zero =>
    intro a state tracked v
    apply (models 0 v).congrPred
    intro g
    exact (carryPred_old (Function.Embedding.refl _) (pred 0) v (extendWork g)).symm
  | succ n ih =>
    intro a state tracked
    let hj := Nat.lt_of_succ_le hn
    let index : Fin b := ⟨n,hj⟩
    let sub (j : Fin k) (l : Fin (k^n)) := flat (copyIndex k n (j,l))
    let c (j : Fin k) := RowTrace.state F.system n hj.le (a j) (q.1 j)
    let childTags (j : Fin k) := Replay.publicReplay F.system net₀ move₀ n hj.le (a j)
      (Replay.flatInputs (net₀ 0) n (sub j) (fun l => input (copyIndex k n (j,l)))) (q.1 j)
    let bank := nestedPrivatePrograms leaf₀ (n+1) flat initial
    let old (j : Fin k) := F.replayPrivatePrograms store rows (num ∘ pos) n hj.le (a j)
      (subInitial (view := view) n a bank j) (q.1 j)
    let host (j : Fin k) := normalizedAncestry F (namesStorage F store) n hj.le (a j) (q.1 j)
    let choices (v : (parallelLeaves leaf₀ (n+1) a).layout.Site) :=
      let u := originalNames leaf₀ (n+1) flat v
      pred u.1 u.2
    let tests (j : Fin k) := carryPred (host j).site (fun u => choices ⟨j,u⟩)
    have each (j : Fin k) : TagModels (view n (c j)).pack.layout (layout.edges n (c j)) (rows.ports n)
        (old j) (@Tracked.tags _ _ _ _ _ _ (Replay.batchFinite k Team n) _ _ _ (childTags j)) num (tests j) := by
      dsimp only [old]
      rw [subInitial_nested]
      exact ih hj.le (sub j) (fun l => initial (copyIndex k n (j,l))) (fun l => input (copyIndex k n (j,l)))
        (fun l => pred (copyIndex k n (j,l))) (fun l => models (copyIndex k n (j,l))) (q.1 j)
    have step := F.savePrivatePrograms_tagModels store rows layout y hy pos num index c q.2 childTags old tests each
    have lifted : (fun v : (raw (fun j => view n (c j))).layout.Site => tests v.1 v.2) =
        carryPred (Retains.parallel host).site choices := (carryPred_parallel host choices).symm
    let nextHost := ((normalizedStage e (F.stage index c) q.2).trans
      (Retains.store (namesStorage F store index c q.2))).site
    have composed := (congrArg (carryPred nextHost) lifted).trans
      (carryPred_trans (Retains.parallel host).site nextHost choices)
    intro v
    exact (step v).congrPred fun g => Iff.of_eq (congrFun (congrFun composed v) (extendWork g))

/-- All normalized inner updates, followed by the actual flattening of copy and port
rows, preserve the prescribed work at every original site and the pre-specialization
scalar counts of each realized sparse report. -/
theorem flatPrivatePrograms_tagModels (flat : Fin (k^b) → A 0)
    (initial : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (input : ∀ i, Tracked Team Param Gadget exp (view 0 (flat i)).pack.layout)
    (pred : ∀ i, (view 0 (flat i)).pack.layout.Site → (ℕ → Bool) → Prop)
    (models : ∀ i, TagModels (view 0 (flat i)).pack.layout (layout.edges 0 (flat i)) (rows.ports 0)
      (initial i) (input i).tags num (pred i)) (q : F.Hist flat) :
    let state := RowTrace.state F.system b le_rfl (leavesEquiv k _ b flat) q
    let tracked := Replay.publicFlat F.system net₀ move₀ b le_rfl flat input q
    TagModels (flattenPack b (F.terminal flat q).pack).layout (layout.edges b state) (Flat.portRows b (rows.ports b))
      (F.flatPrivatePrograms store rows (num ∘ pos) flat initial q) tracked.tags num
      (carryPred (normalizedHosts F (namesStorage F store) flat q).site (fun v => pred v.1 v.2)) := by
  intro state tracked
  let a := leavesEquiv k _ b flat
  let prior := F.replayPrivatePrograms store rows (num ∘ pos) b le_rfl a
    (nestedPrivatePrograms leaf₀ b flat initial) q
  let tags := Replay.publicReplay F.system net₀ move₀ b le_rfl a (Replay.flatInputs (net₀ 0) b flat input) q
  let p : Pack D (Port k P b) (width bits k b) (Entry Param Gadget) :=
    ⟨(view b state).pack.layout,@Tracked.tags _ _ _ _ _ _ (Replay.batchFinite k Team b) _ _ _ tags⟩
  let choices := fun v : (parallelPacks fun i => leaf₀ (flat i)).layout.Site => pred v.1 v.2
  have model := F.joined_replay_tagModels store rows layout y hy pos num b le_rfl flat initial input pred models q
  have h := TagModels.flatten b p (layout.edges b state) (rows.ports b) prior num
    (carryPred (normalizedAncestry F (namesStorage F store) b le_rfl a q).site
      (choices ∘ originalNames leaf₀ b flat)) model
  have eq := carryPred_normalizedHosts F (namesStorage F store) flat q choices
  intro v
  exact (h v).congrPred fun g => Iff.of_eq (congrFun (congrFun eq v) (extendWork g))

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnTerminalHistory
section
/-! # Sewing the final site tapes on the shared routed and saved history inputs

The current public endpoint fields and the saved selected-program output
occupy separate input banks. The old width columns and chronological rows
come directly from that saved output. No history replay is used by this stage.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open SewnField ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
set_option quotPrecheck false

variable {Z Geo : Type} [Fintype Z] [Fintype Geo] {s n w : ℕ} (S : Format)
    (code : Fin s ↪ Fin (2^w)) (raw : Frame Z (Fragment.Pin n w))

private abbrev Joined (Z Geo : Type) (s w : ℕ) (S : Format) := Z ⊕ S.Output Geo s w w

private noncomputable def rawFrame : Frame (Joined Z Geo s w S) (Fragment.Pin n w) :=
  raw.subst (Frame.initial Sum.inl)

private def oldAmount (z : Amounts s w) : Joined Z Geo s w S := .inr (.inl (.inr z))

private noncomputable def earlier : Frame (Joined Z Geo s w S) (Pins S.Rows S.Payload w) :=
  Frame.initial fun z => .inr (.inr z)

/-- Append the sewn record bytes at the native terminal on its shared current and saved banks. -/
noncomputable def terminalHistory : Frame (Z ⊕ S.Output Geo s w w) (Pins (S.Rows ⊕ Row n) (S.Payload ⊕ Payload n w) w) :=
  complete code (rawFrame S raw) (oldAmount S) (earlier S)

private theorem raw_eval (z : Z → Bool) (y : S.Output Geo s w w → Bool) :
    (rawFrame S raw).eval (Sum.elim z y) = raw.eval z := by
  funext i
  rw [rawFrame,Frame.subst_eval]
  congr 1
  funext j
  simp

/-- The saved width bits and earlier rows introduce no gates. The real raw operand
emitter, sorting, two owner lookups and local record arithmetic are charged once. -/
theorem terminalHistory_size :
    (terminalHistory (Geo:=Geo) S code raw).size ≤ raw.size + 3000*(n+1)*(w+Nat.clog 2 n+1)^3 +
      2*lookupCost s n w w + (2*n*(1+w)+9*n*w)*(16*w+22) := by
  simp only [terminalHistory,complete_size,earlier,Frame.initial_size,zero_add]
  simpa only [rawFrame,Frame.subst_size,Frame.initial_size,zero_add] using
    tape_size code (rawFrame (Geo:=Geo) S raw) (oldAmount S)

variable {V : Type} (site : V ↪ Fin s) (prior : V → Site) (size : V → ℕ)
    (source : ∀ v, Fin (prior v).incoming → Option (Fin (size v)))
local notation "key" => (site.trans code).trans Fin.valEmbedding

/-- The shared terminal input computes the full post-sewing tape on the very same
native history used for the old geometry, work widths and extent words. -/
theorem terminalHistory_image (z : Z → Bool) (y : S.Output Geo s w w → Bool)
    (before : S.schema.Image (fun b => y (.inr b)) key prior)
    (owned : ∀ p ∈ Fragment.list (raw.eval z), ∃ v : V, p.site=(code (site v)).val)
    (cover : ∀ v, SewnField.Covers (Fragment.siteRuns (code (site v)).val (Fragment.list (raw.eval z))) (source v))
    (unique : ∀ v, Fragment.UniqueCover (prior v).incoming (Fragment.siteRuns (code (site v)).val (Fragment.list (raw.eval z))))
    (amounts : ∀ v b, value (fun j => y (.inl (.inr (site v,b,j)))) = if b then (prior v).size else (prior v).work)
    (fit : ∀ v, (prior v).size+size v < 2^w) (one : 1 < 2^w) :
    (S.schema.append (schema n w)).Image ((terminalHistory S code raw).eval (Sum.elim z y)) key
      (fun v => stage (prior v) (size v) (intervals (source v))) := by
  have e := raw_eval S raw z y
  have old : (earlier S).eval (Sum.elim z y) = (fun b => y (.inr b)) := by funext b; simp [earlier]
  exact complete_image code (rawFrame S raw) (oldAmount S) (Sum.elim z y) site prior size source
    (by rw [e]; exact owned) (by rw [e]; exact cover) (by rw [e]; exact unique)
    amounts fit one S.schema (earlier S) (old.symm ▸ before)

end Packing.Inherited.FrozenTape.Sewn

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnGridTerminal
section
/-! # The public terminal tape of the genuinely sewn grid

Both physical operand passes, sorting and coalescing, work/extent lookups,
and the saved chronological tape are evaluated on the two actual terminal
banks. The old evaluator may index its grouped ports by an equivalent finite
capacity. Numeric port names determine exactly the same lane order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited FrozenTape TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

variable {D R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies=R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
local notation "g" => blockWidth (r*n) V
local notation "lane" => groupedLane G V hV groups copies count
local notation "params" => (⟨R,r,G.program.length+t,link,g,V⟩ : FieldExport.Params)
local notation "room" => gridRoom G hV
local notation "out" => FieldExport.finalLayout params h
local notation "rowPort" => (finProdFinEquiv : Fin groups × Fin V ≃ Fin (groups*V)).toEmbedding
local notation "port" => (finProdFinEquiv : FreeBlock R V ≃ Fin ((R+1)*V)).toEmbedding

variable {σ Geo : Type} [Fintype σ] [Fintype Geo] {s C k w : ℕ}
    (F : Fields s old (groups*V) C w k w σ) (name : ℕ → ℕ → ℕ) (present : Fin old → σ)
    (S : Format) (siteID : N.Site ↪ Fin s) (oldEdge : N.Edge ↪ Fin old)
    {a : ℕ} (oldPort : (Fin groups × Fin V) ↪ Fin a) (progs : Site.Programs N)
local notation "edge" => FieldExport.mergedEdges params (⟨hg,small,room⟩ : (params).Valid) oldEdge
local notation "B" => FieldExport.fields F params name
local notation "raw" => physicalOperands G hV count hg small F name present
local notation "key" => (siteID.trans F.sites).trans Fin.valEmbedding
local notation "restored" => sewnPrograms N lane h.bundle (fun _ : FreeBlock R V => g) (freeLane hg room)
    h.groupOwner (h.groupAligned hg room) oldEdge oldPort edge port progs

/-- The physically compiled chronological history on the exact field names and the
actual private old input order, after restoration of all closed, live and padding lanes. -/
theorem terminal_joint_image (x : σ ⊕ Bool → Bool) (y : S.Output Geo s w w → Bool)
    (zero : x (.inr false)=false) (capacity : groups*V=a) (same : ∀ p, (finProdFinEquiv p).val=(oldPort p).val)
    (previous : Views.EndpointData N F siteID oldEdge rowPort (x ∘ Sum.inl))
    (post : Views.EndpointData out B siteID edge port x)
    (occupied : ∀ i, x (.inl (present i)) = true ↔ i ∈ Set.range oldEdge)
    (history : S.schema.Image (fun z => y (.inr z)) key (fun v => (progs v).program))
    (widths : ∀ v b, value (fun j => y (.inl (.inr (siteID v,b,j)))) =
      if b then (progs v).program.size else (progs v).program.work)
    (fit : ∀ v, (progs v).program.size + incoming out v < 2^w) (one : 1 < 2^w) :
    (S.schema.append (Sewn.schema (2*old+6*(R+1)*V) w)).Image
      ((Sewn.terminalHistory S F.sites raw).eval (Sum.elim x y)) key (fun v => ((restored) v).program) := by
  have oldFit (v) : incoming N v < 2^w := by
    have b := fit v
    change (progs v).program.work + (progs v).program.incoming + incoming out v < 2^w at b
    rw [(progs v).size] at b
    omega
  have newFit (v) : incoming out v < 2^w := (Nat.le_add_left _ _).trans_lt (fit v)
  have real := physicalOperands_image G hV count N h hg small oldEdge rowPort F name present siteID x zero
    (fun _ => rfl) previous post occupied oldFit newFit
  let source := sewnRead N lane h.bundle (fun _ : FreeBlock R V => g) (freeLane hg room) h.groupOwner
    (h.groupAligned hg room) oldEdge oldPort edge port
  have castRead (v) := sewnRead_ports N lane h.bundle (fun _ : FreeBlock R V => g) (freeLane hg room) h.groupOwner
    (h.groupAligned hg room) oldEdge rowPort oldPort edge port capacity same v
  let readOld := fun v => source v ∘ Fin.cast (progs v).size
  apply Sewn.terminalHistory_image S F.sites raw siteID (fun v => (progs v).program) (incoming out)
    readOld x y history real.1 _ _ widths fit one
  · intro v
    have cov := (real.2 v).1
    rw [castRead v] at cov
    let actual := Fragment.siteRuns ((F.sites (siteID v)).val) (Fragment.list ((raw).eval x))
    have lift {a b : ℕ} (h : a=b) (f : Fin b → Option (Fin (incoming out v))) (ok : Covers actual f) :
        Covers actual (f ∘ Fin.cast h) := by subst b; exact ok
    exact lift (progs v).size (source v) cov
  · intro v
    rw [(progs v).size]
    exact (real.2 v).2

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalRecordWordFits
section
/-! # Operand bounds of the actual signed sewn and relocated records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew
open scoped Classical

variable {D ae ap be bp : ℕ} {A P U Free Cable : Type}
    [Fintype A] [Fintype P] [Fintype U] [Fintype Cable]
    {width : A → ℕ} (N : Network D A width) (lane : P ↪ Σ a, Fin (width a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = B.layout.attach f)
    (oldEdge : N.Edge ↪ Fin ae) (oldPort : A ↪ Fin ap)
    (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp) (old : Site.Programs N)

local notation3 (prettyPrint := false) "live" => sewnPrograms N lane B gw freeLane owner aligned oldEdge oldPort edge port old
local notation3 (prettyPrint := false) "read" => sewnRead N lane B gw freeLane owner aligned oldEdge oldPort edge port

/-- Public scalar magnitudes of a signed clipped or copied interval are
bounded by the actual staged extent and the predecessor's operands. -/
theorem sewnPrograms_scalarBound (v : N.Site) {bound : ℕ} (prior : (old v).program.ScalarBound bound) :
    (live v).program.ScalarBound (max bound (max 1 (live v).program.size)) := by
  let f := read v ∘ Fin.cast (old v).size
  exact stage_scalarBound (old v).program prior (intervals f) f (intervals_cover f)

end Packing.SewnField

namespace Packing.Inherited.FinalCell

open Crossing CellSparse CellAddresses InheritedBank BankBoxOrdinal
open private off from OAI.Fused.W0038
open scoped Classical

variable {D s n p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin n)
  (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site)

/-- A field bound valid for every record of the final sparse directory. Its
three terms are the actual assignment stack, the global number of boxes
and a bound on the unrelocated local scalars. Arbitrary reported counts do
not affect the set of records. -/
theorem packet_recordFields (ho : ∀ v, owner (siteID v) = cell v)
    (incoming_eq : ∀ v, (state v).incoming = incoming N v)
    {scalar boxes : ℕ} (localFields : ∀ v, (state v).ScalarBound scalar)
    (boxBound : (∑ i, (slots siteID (fun v => (state v).boxes) i).length) ≤ boxes)
    (c : ℕ) (reports : List (List ℕ)) :
    ∀ r ∈ (directory owner N cell siteID edgeID portID state c reports).records,
      Packet.RecordFields r (max (countBase N cell state c) boxes+scalar+1) := by
  intro r hr
  obtain ⟨v,hv,placed⟩ := List.mem_flatMap.mp hr
  have atCell : cell v = c := (ho v).symm.trans (site_owner siteID owner hv)
  rcases List.mem_append.mp placed with hr | ht
  · have start := siteBase_fits N cell (cell v) siteID (fun u => (state u).size) ⟨v,rfl⟩
    have bit : off N cell siteID state v ≤ countBase N cell state c := by
      change off N cell siteID state v+(state v).size ≤ privateBits N cell state (cell v) at start
      change off N cell siteID state v ≤ privateBits N cell state c+_
      rw [atCell] at start
      omega
    have box : firstBox siteID owner state v ≤ boxes := by
      apply le_trans _ boxBound
      unfold firstBox base
      exact Finset.sum_le_sum (fun i _ => by split <;> simp)
    exact ((state v).placed_recordFields (localFields v) _ _ _ hr).mono
      ((Nat.add_le_add_right (max_le_max bit box) scalar).trans (Nat.le_succ _))
  · have wire := Placement.ties_recordFields N cell (cell v) siteID edgeID portID state ⟨v,rfl⟩
      (incoming_eq v) r ht
    change Packet.RecordFields r (countBase N cell state (cell v)+1) at wire
    rw [atCell] at wire
    exact wire.mono (Nat.succ_le_succ ((le_max_left ..).trans (Nat.le_add_right _ _)))

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryNormalizedSubdivision
section
/-! # The actual subdivision frame at an outer epoch boundary -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Cover.AddressCircuit Shortening Packing Catalog Adaptive
open Shortening.PublicCapacity Shortening.PublicSegments Shortening.PublicRelative Shortening.PreparedBins NamedKernel
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {start T t : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape}

/-- A named leaf of the physical shortening program installed above the given outer children. -/
noncomputable abbrev Inner (S : SiteSchedule e) (start t : ℕ) (V E cap : ℕ → ℕ) (w : ℕ)
    (P : Type) [Fintype P] (bits : P → ℕ) (j : ℕ) :=
  NamedState.Admissible (S.source.NamedGood (P := Port (fan S) P t) (bits := width bits (fan S) t)
    (k := S.fanIn) (Extra := fun _ => Unit) S.last (S.high (offset S start t)) V E w cap (fun _ _ => True)) j

/-- The native leaves, their actual input routes, and every word written by the shared frame. -/
structure Inputs (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T) (budget V E cap : ℕ → ℕ) (w : ℕ)
    (pre : Frame (Fin (fan S) × Pins S start shape w t)
      (Fin (fan S) × S.source.StatePins S.last (S.high (offset S start t)) V E w 0))
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t) where
  siteWidth : V 0 = ((shape t).subdivide ⌈S.budget/S.radius⌉₊).sites
  edgeWidth : E 0 = ((shape t).subdivide ⌈S.budget/S.radius⌉₊).edges
  /-- The admissible round-zero states produced by subdividing the outer children. -/
  flat : Fin (fan S) → Inner S start t V E cap w P bits 0
  /-- The original packs and routes whose subdivisions give the placed round-zero states. -/
  initialSites : ∀ i, InitialSites (flat i).val.placed S.budget S.radius_pos
  originalPack : ∀ i, (initialSites i).pack = (c i).val.pack
  originalRoutes : ∀ i, HEq (initialSites i).routes (routes deep ht c i)
  originalPotential : ∀ i, (initialSites i).routes.potential S.weight = (routes deep ht c i).potential S.weight
  names : ∀ i, HEq (flat i).val.names (RouteRows.initialDirectory (c i).val.pack (routes deep ht c i)
    (c i).val.rows (c i).val.dummy S.radius_pos)
  initialWords : ∀ i, (fun j => pre.eval (childWords c) (i,j)) = (flat i).val.words

private theorem attachRow_heq {D V E V' E' a b : ℕ} {K : Type*} {P : Type} {bits : P → ℕ}
    {p : PlacedPack D P bits K (Cube D) a} {p' : PlacedPack D P bits K (Cube D) b}
    {dir : Directory p V E} {dir' : Directory p' V' E'}
    (hl : a=b) (hv : V=V') (he : E=E') (hp : HEq p p') (hd : HEq dir dir') (z : P) :
    (dir.sites (p.pack.layout.attach z)).val = (dir'.sites (p'.pack.layout.attach z)).val := by
  cases hl; cases hv; cases he
  cases eq_of_heq hp
  cases eq_of_heq hd
  rfl

/-- An attached port keeps the exact public site number of its original outer child. -/
theorem Inputs.originalSiteRow {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {budget V E cap : ℕ → ℕ}
    {w : ℕ} {pre} {c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits)
      (shape := shape) (w := w) budget) t} (input : Inputs deep ht budget V E cap w pre c)
    (i : Fin (fan S)) (p : Port (fan S) P t) :
    ((input.flat i).val.names.sites ((input.flat i).val.placed.pack.layout.attach p)).val =
      ((c i).val.rows.site ((c i).val.pack.layout.attach p)).val := by
  let lev := S.start_level (offset S start t)
  have original := RouteRows.actual_initial S.radius_pos (input.flat i).val.placed (input.initialSites i)
    (c i).val.pack (routes deep ht c i) lev (input.originalPack i) (input.originalRoutes i)
  exact attachRow_heq lev input.siteWidth input.edgeWidth original (input.names i) p

private def routePin {M : Type} {q V E w a b : ℕ} (h : a=b) :
    RouteRows.Pins M q (b+1) V E w → RouteRows.Pins M q (a+1) V E w := by cases h; exact id

private theorem readyAt {D a b q w : ℕ} {P : Type} {K : Type*} {bits : P → ℕ}
    {L : ℝ} {enum : Fin q ≃ Cube D} {p : Pack D P bits K} {r : SiteRoutes p (Cube D) a L}
    {s : Shape} {rows : Rows s p.layout} {dummy : Fin s.edges → p.layout.Site} {x}
    (h : a=b) (ready : RouteRows.Ready enum p r rows dummy (w := w) x) :
    RouteRows.Ready enum p (reindexRoutes h r) rows dummy (x ∘ routePin h) := by
  cases h
  exact ready

private theorem directoryAt_heq {D V E V' E' lev : ℕ} {K : Type*} {P : Type} {bits : P → ℕ}
    {p : PlacedPack D P bits K (Cube D) lev} (hv : V'=V) (he : E'=E) (dir : Directory p V E) :
    HEq (directoryAt hv he dir) dir := by cases hv; cases he; rfl

private theorem directoryAt_reads_initial {D V E V' E' lev l w : ℕ} {K : Type*} {P : Type} {bits : P → ℕ}
    {S S' : Finset (HyperbolicHost (Cube D))} {p : PlacedPack D P bits K (Cube D) lev}
    (hl : lev+1=l) (hs : S'=S) (hv : V'=V) (he : E'=E) (dir : Directory p V E)
    (y : NamedKernel.Pins S l V E w → Bool) (reads : dir.Reads S (segmentField (factorEnum D) S hl) y) :
    (directoryAt hv he dir).Reads S' (segmentField (factorEnum D) S' rfl) (y ∘ outputPin hl hs hv he) := by
  cases hl; cases hs; cases hv; cases he
  exact reads

set_option maxHeartbeats 2400000 in
/-- One pair of subdivision constants works at all outer levels. The frame transports its
inputs and outputs along the prescribed depth and rectangle equalities. At every admissible
child tuple the computed row assignment is stored verbatim on the geometric subdivision. -/
theorem subdivision_inputs (S : SiteSchedule e) :
    ∃ C exponent : ℕ, ∀ {start T t : ℕ} (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T),
      let d := offset S start t
      ∀ (_level : S.FitsLevels d) (_leaves : S.HasLeaves d) (shape : ℕ → Shape)
        (budget V E cap : ℕ → ℕ) (w : ℕ),
      let s := shape t
      let next := s.subdivide ⌈S.budget/S.radius⌉₊
      V 0 = next.sites → E 0 = next.edges → next.sites ≤ 2^w →
      (1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*
        (1+budget t) ≤ cap 0 →
      ∃ pre : Frame (Fin (fan S) × Pins S start shape w t)
        (Fin (fan S) × S.source.StatePins S.last (S.high d) V E w 0),
      pre.size ≤ 1 + fan S*(300*(s.sites+2*s.edges+1)*
        (Nat.clog 2 (s.sites+2*s.edges)+w+Fintype.card (ProductSlots (Fintype.card (Cube D)) (S.high d+1))+1)^3 +
        1 + next.sites*C*(S.high d+2)^exponent + next.edges*(2+3*w)*8) ∧
      ∀ {P : Type} [Fintype P] {bits : P → ℕ}
        (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t),
        Nonempty (Inputs deep ht budget V E cap w pre c) := by
  obtain ⟨C,exponent,batch⟩ := RouteRows.subdivision_batch (L := S.budget) (factorEnum D) S.radius_pos
  refine ⟨C,exponent,?_⟩
  intro start T t deep ht d level leaves shape budget V E cap w s next hv he fit initialCap
  obtain ⟨batchFrame,gateBound,read⟩ := batch (S.high d) (fan S) s w fit
  let ha : depth S start t = S.high d := (levels S deep ht).2.2.symm
  let hl := congrArg (·+1) level.1
  let incoming := Prod.map (id : Fin (fan S) → _) (routePin (M := allowedMoves (Cube D) S.budget)
    (q := Fintype.card (Cube D)) (V := s.sites) (E := s.edges) (w := w) ha)
  let out := outputPin (D := D) (w := w) hl S.initial_catalog hv he
  let pre := (batchFrame.subst (Frame.initial incoming)).select (Prod.map (id : Fin (fan S) → _) out)
  have size : pre.size = batchFrame.size := (Frame.select_size _ _).trans
    ((Frame.subst_size _ _).trans (Nat.zero_add _))
  refine ⟨pre,size.le.trans gateBound,?_⟩
  intro P inst bits c
  let words := childWords (S := S) (start := start) (W := Pins S start shape w) (t := t) c
  let x := words ∘ incoming
  have assigned : (Frame.initial incoming).eval words = x := funext fun j => Frame.initial_eval incoming words j
  let y (i : Fin (fan S)) := fun j => batchFrame.eval x (i,j)
  have reads := fun i => read i (c i).val.pack (routes deep ht c i) (c i).val.rows (c i).val.dummy x
    (readyAt ha (c i).property.ready)
  obtain ⟨named,init,original⟩ := S.named_leaves (factorEnum D) level leaves (fun i => (c i).val.pack)
    (routes deep ht c) (fun i => (c i).val.rows) (fun i => (c i).val.dummy) (fun _ => ()) y reads
  let namedAt (i : Fin (fan S)) : S.source.NamedAt S.last (S.high d) V E w (Port (fan S) P t)
      (width bits (fan S) t) S.fanIn (fun _ => Unit) 0 :=
    ⟨(named i).placed,directoryAt hv he (named i).names,y i ∘ out,()⟩
  obtain ⟨fields,within⟩ := inputFields deep ht c
  have good (i : Fin (fan S)) : S.source.NamedGood S.last (S.high d) V E w cap (fun _ _ => True) 0 (namedAt i) := by
    obtain ⟨hp,_,hr,_,_,placed,_,hreads⟩ := original i
    refine ⟨placed,directoryAt_reads_initial hl S.initial_catalog hv he (named i).names (y i) hreads,?_,trivial⟩
    let data := cast (congrArg (fun z : Pack D (Port (fan S) P t) (width bits (fan S) t) K => RecordData z.layout)
      hp.symm) (fields i)
    have transported := RecordData.transfer_site_cap level.1 hp hr (fields i) true (budget t) (within i)
    have installed := (init i).installedData_within data true (budget t) transported
    refine ⟨(init i).installedData data,fun tile => ?_⟩
    have hi : (portFintype (P := Port (fan S) P t) (k := S.fanIn) (b := 0) : Fintype (Port (fan S) P t)) =
        portFintype (P := P) (k := fan S) (b := t) := Subsingleton.elim _ _
    change 1 + @localRecords D _ (portFintype (P := Port (fan S) P t) (k := S.fanIn) (b := 0)) _
      (named i).placed.pack.layout true _ _ _ ≤ _
    rw [hi]
    exact (installed tile).trans initialCap
  refine ⟨⟨hv,he,fun i => ⟨namedAt i,good i⟩,init,fun i => (original i).1,fun i => (original i).2.2.1,
    fun i => (original i).2.1,fun i => (directoryAt_heq hv he (named i).names).trans
      (original i).2.2.2.2.2.2.1,?_⟩⟩
  intro i
  funext j
  exact (Frame.select_eval (batchFrame.subst (Frame.initial incoming))
    (Prod.map (id : Fin (fan S) → _) out) words (i,j)).trans
    ((Frame.subst_eval batchFrame (Frame.initial incoming) words (i,out j)).trans
      (congrArg (fun z => batchFrame.eval z (i,out j)) assigned))

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryNormalizedCompilation
section
/-! # Compiling the actual enriched epoch on its routed input rows

The named source program uses the measured node receipts. The subdivision
and final placement circuits operate on the same sparse names and assigned
words. The compilation keeps those names available for tracing every
original host through the physical histories.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Catalog Adaptive PublicCapacity
open Shortening.PreparedBins Shortening.PublicRelative Shortening.PublicSegments
open VPVNP.VerifierNetwork (Frame)
open scoped Classical
attribute [local instance] portFintype

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {start T t : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape}
    (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T) (budget V E cap : ℕ → ℕ) (w : ℕ)
    (endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩)

local notation "high" => S.high (offset S start t)
local notation "stagePins" => S.source.StatePins S.last high V E w
local notation "admitted" => Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget)
local notation "named" => Inner S start t V E cap w P bits

set_option maxHeartbeats 650000 in
set_option genInjectivity false in
/-- One physical compilation. Its source program and its installed input and
output directories remain available alongside the Boolean frames. -/
structure Compilation (nodes : ∀ i : Fin S.rounds, S.source.Node S.last high V E w S.fanIn i) where
  /-- The actual measured normalized stages selected by these physical node frames. -/
  program : S.source.NamedRun (P := Port (fan S) P t) (bits := width bits (fan S) t) (Extra := fun _ => Unit)
    S.last high V E w cap (fun _ _ => True) S.positiveFanIn nodes
  /-- The batched true subdivision circuit. -/
  pre : Frame (Fin (fan S) × Pins S start shape w t) (Fin (fan S) × stagePins 0)
  /-- Both the one-hot selected motion and the physical route columns on each terminal input. -/
  terminal : TerminalCircuit S (Cover.AddressCircuit.ProductSlots (Fintype.card (Cube D))
    (S.level (offset S start t) S.rounds+1) ⊕ ↥(S.source.catalog S.rounds))
    (offset S start t) (V S.rounds) (E S.rounds) w
  /-- The compiled terminal site selection with its publicly returned route columns. -/
  post : Frame ((Fin (fan S) × Pins S start shape w t) ⊕ stagePins S.rounds) (Pins S start shape w (t+1))
  post_size : post.size = terminal.size
  /-- The actual input pack, original routes, and installed directory for each child tuple. -/
  input : ∀ c : Fin (fan S) → admitted t, Inputs deep ht budget V E cap w pre c
  /-- All attained terminal histories retain their true sparse directory after the public return. -/
  returned : ∀ c, Returned (F := program.program) deep ht c (input c).flat
    (fun a : named S.rounds => a.val.words) post (fun a => a.val.names) endShape
  selected : ∀ c q τ, terminal.eval (((returned c).run.root q).val.words) (.inl τ) = decide (τ = (returned c).run.selected q)

variable {deep ht budget V E cap w endShape}

open scoped BorderVNP.Epoch.Cube in
set_option maxHeartbeats 800000 in
/-- The enriched outer node generated by this compilation, acting on every
admissible tuple and retaining the complete assigned post-frame output. -/
noncomputable def Compilation.epoch
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes) :
    Epoch deep ht (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) stagePins (fun _ => w) where
  Inner := named
  view := fun _ a => a.val.placed
  F := A.program.program
  saveNames := A.program.saveNames
  records i c := (A.program.installed i c).records
  room := A.program.fits
  pins := fun _ a => a.val.words
  pre := A.pre
  step := S.source.namedKernels S.last high V E w nodes
  post := A.post
  checked := A.program.correct
  run c := (A.returned c).run
  initial c i := (A.input c).initialWords i |>.trans (congrArg (fun f : Fin (fan S) → named 0 => (f i).val.words)
    (A.returned c).leaves.symm)
  rows c := (A.returned c).rows
  dummy c := (A.returned c).dummy
  closed c := (A.returned c).closed

open scoped BorderVNP.Epoch.Cube in
set_option maxHeartbeats 800000 in
/-- Scheduling the inner histogram coordinates retains the actual node gate count. -/
theorem Compilation.step_size
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes) (i : Fin S.rounds) : (A.epoch.step i.val i.isLt).size = (nodes i).size :=
  S.source.namedKernels_size S.last high V E w nodes i

private theorem count_le {X : Type} {f g : Fintype X} {n m : ℕ}
    (h : @Fintype.card X f * n ≤ m) : @Fintype.card X g * n ≤ m :=
  (Subsingleton.elim f g) ▸ h

set_option maxHeartbeats 1200000 in
/-- A calibrated schedule and measured physical node family yield an actual
outer site epoch on all admissible child rows. Both boundary costs and the
full source receipts refer to the literal compiled frames. -/
theorem epoch_of_nodes (S : SiteSchedule e) :
    ∃ A a B b : ℕ, ∀ {start T t : ℕ} (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T),
      let d := offset S start t
      S.FitsLevels d → S.HasLeaves d → S.RunsEnriched.{max 1 u,u} d →
      ∀ (shape : ℕ → Shape) (budget V E cap : ℕ → ℕ) (w : ℕ)
        (endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩),
        let initial := (shape t).subdivide ⌈S.budget/S.radius⌉₊
        V 0 = initial.sites → E 0 = initial.edges → initial.sites ≤ 2^w → V S.rounds ≤ 2^w →
        (1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*
          (1+budget t) ≤ cap 0 →
        S.recordFactor*(1+budget t) ≤ 1+budget (t+1) →
        ∀ (P : Type) [Fintype P] (bits : P → ℕ)
          (nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high d) V E w S.fanIn i)
          (widthCap : Fin S.rounds → ℕ),
          (∀ i : Fin S.rounds, SourceTemplate.NodeRun.{u,0} (P := Port S.fanIn (Port (fan S) P t) i.val)
            (bits := width (width bits (fan S) t) S.fanIn i.val) (S.source.pattern i)
            (S.source.stepDepth S.last (S.high d) i) S.positiveFanIn (S.source.catalog (i.val+1)) (widthCap i) (nodes i)) →
          (∀ i : Fin S.rounds, Fintype.card (Cube D → Deck (S.level d i.val+1))*cap i.val ≤ widthCap i) →
          (∀ i : Fin S.rounds, (S.source.pattern i).record*S.fanIn*cap i.val ≤ cap (i.val+1)) →
          ∃ C : Compilation (bits := bits) deep ht budget V E cap w endShape nodes,
            C.pre.size ≤ startCost (Fintype.card (Cube D)) ⌈S.budget/S.radius⌉₊ A a (fan S) (S.high d) w (shape t) ∧
            C.post.size ≤ finishCost B b d w (shape (t+1)) := by
  obtain ⟨A,a,subdivide⟩ := subdivision_inputs S
  obtain ⟨B,b,terminal⟩ := S.terminal_frames (factorEnum D)
  refine ⟨A,a,B,b,?_⟩
  intro start T t deep ht d level leaves runs shape budget V E cap w endShape initial hv he fit0 fitb
    cap0 capb P fp bits nodes widthCap nodeRun widths growth
  obtain ⟨pre,preCost,prepare⟩ := subdivide deep ht level leaves shape budget V E cap w hv he fit0 cap0
  let inputs (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape)
      (w := w) budget) t) := (prepare c).some
  obtain ⟨r⟩ := S.source.namedRun_of_nodes (P := Port (fan S) P t) (bits := width bits (fan S) t)
    (Extra := fun _ => Unit) S.last (S.high d) V E w cap (fun _ _ => True) S.positiveFanIn nodes widthCap
    nodeRun (fun i => count_le (X := Cube D → Deck (S.level d i.val+1)) (widths i)) growth (S.source.retains_unit S.last (S.high d) V E w cap S.positiveFanIn)
  let field := segmentField (factorEnum D) (S.source.catalog S.rounds) (lev := S.level d S.rounds) rfl
  obtain ⟨f,cert,postCost⟩ := terminal d (V S.rounds) (E S.rounds) w field fitb
  let returns (c) := (returned_execution (F := r.program) deep ht c (inputs c).flat
    (fun a => a.val.words) endShape f runs cert (fun a => a.property.placed)
    (fun i child => (r.installed i child).measure) r.saveNames (fun i child => (r.installed i child).records)
    (fun a => a.val.names) (fun a => a.property.reads) (inputs c).initialSites (inputs c).originalPack
    (inputs c).originalRoutes (inputs c).originalPotential capb)
  let C : Compilation (bits := bits) deep ht budget V E cap w endShape nodes :=
    ⟨r,pre,f,_,terminalPost_size _ endShape f,inputs,fun c => (returns c).choose,fun c => (returns c).choose_spec⟩
  refine ⟨C,preCost,?_⟩
  rw [C.post_size,endShape]
  exact postCost

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryNormalizedProcessor
section
/-! # All enriched epochs on the chosen processor rectangles

A fixed schedule determines every inner and outer row range. The compiled
node families for those very ranges retain the selected physical histories,
their assigned pin vectors and the measured costs at each boundary.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Adaptive Packing PublicCapacity
open Diagonal TeamScales Filter EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The actual allocated rectangle at every outer boundary of this schedule. -/
noncomputable abbrev boundaryShape (start : ℕ) := epochRows e S.fanIn S.rounds (interiors S)
  (seedCount S start) (bottom (D := D) start)

/-- The two boundary rectangles both fit the chosen processor word width.
The first and last actual inner stages witness these two inequalities. -/
theorem boundary_fits {r n start t : ℕ} {den cut : Fin S.rounds → ℕ}
    (range : ∀ i : Fin S.rounds, Ranges S r n start t i (den i) (cut i)) :
    ((boundaryShape S start t).subdivide (interiors S)).sites ≤ 2^(60*logWidth r n) ∧
      (boundaryShape S start (t+1)).sites ≤ 2^(60*logWidth r n) := by
  let first : Fin S.rounds := ⟨0,S.rounds_pos⟩
  let last : Fin S.rounds := ⟨S.rounds-1,by have := S.rounds_pos; omega⟩
  have hfirst := (range first).words.2.2.2.1
  have hlast := (range last).words.2.2.2.2.2.2.1
  constructor
  · exact (Nat.le_mul_of_pos_left _ S.positiveFanIn).trans hfirst
  · have h : last.val+1 = S.rounds := by change S.rounds-1+1 = S.rounds; have := S.rounds_pos; omega
    change (before S start t (last.val+1)).sites ≤ _ at hlast
    rw [h] at hlast
    exact hlast

variable {S} {P : Type} [Fintype P] (bits : P → ℕ) {start T : ℕ}
    (deep : S.floor+1+S.drop*T ≤ start) (budget : ℕ → ℕ) (cap : ℕ → ℕ → ℕ) (w : ℕ)

local notation "height" => fun t => S.high (offset S start t)
local notation "siteSlots" => fun t j => Shape.sites (before S start t j)
local notation "edgeSlots" => fun t j => Shape.edges (before S start t j)
local notation "outerRows" => boundaryShape S start

/-- Source compilation data for all active epochs on the allocated processor.
Each node retains its own literal gate lists, native inner history and physical
input/output row receipts. -/
structure Compiled where
  /-- Canonical nodes for each depth and each internal shortening stage. -/
  nodes : ∀ t, t<T → ∀ i : Fin S.rounds, S.source.Node S.last (height t) (siteSlots t) (edgeSlots t) w S.fanIn i
  /-- Batched subdivision, installed measured nodes, and the minimizing terminal frame. -/
  atLevel : ∀ t ht, Boundary.Compilation (bits := bits) deep ht budget (siteSlots t) (edgeSlots t) (cap t) w
    (show outerRows (t+1) = ⟨siteSlots t S.rounds,edgeSlots t S.rounds⟩ from rfl) (nodes t ht)

variable {bits deep budget cap w} (C : Compiled bits deep budget cap w)

/-- The actual machine on the selected schedule at all active outer levels. -/
noncomputable def Compiled.machine : Machine deep (Boundary.Good (bits := bits) (shape := outerRows) (w := w) budget)
    (fun t => S.source.StatePins S.last (height t) (siteSlots t) (edgeSlots t) w) (fun _ _ => w) :=
  fun t ht => (C.atLevel t ht).epoch

/-- The inner guard and pin allocation of the actual selected outer machine
use exactly the gates of the measured native source node. -/
theorem Compiled.node_size (t : ℕ) (ht : t<T) (i : Fin S.rounds) :
    ((C.machine t ht).step i.val i.isLt).size = (C.nodes t ht i).size :=
  (C.atLevel t ht).step_size i

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCompiledInputBoxRoster
section
/-! # Box rosters at the named inputs of a compiled outer epoch

The first inner histogram sees the extended child roster in the exact site
directory returned by the physical subdivision frame.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

open Diagonal.ExternalSew Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.Inherited Shortening.PublicCapacity CellSparse
open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

private theorem subdivision_at_names {D d j V E np : ℕ} {P K : Type} [Field K]
    {bits : P → ℕ} (fin outFin : Fintype P) {L δ : ℝ} {hδ : 0 < δ} {s : Shape}
    (z : PlacedPack D P bits K (Cube D) j) (init : InitialSites z L hδ)
    (p : Pack D P bits K) (r : SiteRoutes p (Cube D) d L) (hl : j = d)
    (hp : init.pack = p) (hr : HEq init.routes r) (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site)
    (dir : Directory z V E) (hv : V = (s.subdivide ⌈L/δ⌉₊).sites) (he : E = (s.subdivide ⌈L/δ⌉₊).edges)
    (hd : HEq dir (RouteRows.initialDirectory p r row dummy hδ))
    (old : @Site.Programs D P fin bits p.layout) (port : P ↪ Fin np)
    (known : Fin s.sites → List (List Factor))
    (hprev : BoxRoster.Realizes row.site (fun v => (old v).program.boxes) known) :
    let orig := congrArg Pack.layout hp.symm
    let saved := congrArg (fun q => q.pack.layout) init.realizes.symm
    let raw := RowTrace.sameRows orig row
    let new := raw.siteRoutes init.routes δ
    let prior := @samePrivatePrograms D P fin bits _ _ orig old
    let sub := @Subdivision.subdividePrivatePrograms D _ _ np P outFin bits init.pack.layout
      (init.routes.routes δ) raw.edge new.edge port (changePrivateInstance _ prior)
    let actual := @samePrivatePrograms D P outFin bits _ _ saved sub
    BoxRoster.Realizes dir.sites (fun v => (actual v).program.boxes)
      (BoxRoster.subdivided ⌈L/δ⌉₊ known ∘ finCongr hv) := by
  obtain rfl : outFin = fin := Subsingleton.elim _ _
  subst d; subst p; subst V; subst E
  obtain rfl := eq_of_heq hr
  rcases init with ⟨p,r,rfl⟩
  obtain rfl := eq_of_heq hd
  exact @BoxRoster.subdividePrivatePrograms_roster D np P outFin bits p.layout s row (r.routes δ)
    ⌈L/δ⌉₊ (Rows.route_interior_le r δ) port (changePrivateInstance p.layout old) known hprev

variable {D m start T t w : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {budget V E cap : ℕ → ℕ}
    {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)

/-- At the actual named input the child's padded roster is extended with empty
relay slots and reindexed by the input frame's recorded site capacity. -/
theorem installedBoxRoster (rows : A.epoch.F.SiteRows)
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout) (i : Fin (fan S))
    (known : Fin (shape t).sites → List (List Factor))
    (hprev : BoxRoster.Realizes (c i).val.rows.site (fun v => (old i v).program.boxes) known) :
    BoxRoster.Realizes (((A.epoch.run c).flat i).val.names.sites)
      (fun v => (A.epoch.installedPrivatePrograms rows c old i v).program.boxes)
      (BoxRoster.subdivided ⌈S.budget/S.radius⌉₊ known ∘ finCongr (A.input c).siteWidth) := by
  let run := (A.returned c).run
  let dir := (run.flat i).val.names
  let raw := RouteRows.initialDirectory (c i).val.pack (routes deep ht c i) (c i).val.rows
    (c i).val.dummy S.radius_pos
  have names : HEq dir raw := by
    dsimp only [dir,run]
    rw [(A.returned c).leaves]
    exact (A.input c).names i
  exact subdivision_at_names (portFintype (P := P) (k := fan S) (b := t))
    (portFintype (P := Port (fan S) P t) (k := S.fanIn) (b := 0)) (run.flat i).val.placed
    (run.initialSites i) (c i).val.pack (routes deep ht c i) (S.start_level (offset S start t))
    (run.originalPack i) (run.originalRoutes i) (c i).val.rows (c i).val.dummy dir (A.input c).siteWidth
    (A.input c).edgeWidth names (old i) (rows.ports 0) known hprev

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkCompilationReturn
section
/-! # Returning the private program widths of the actual compiled site epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.WorkWords
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {start T t w : ℕ} {budget V E cap : ℕ → ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)

local notation "stagePins" => S.source.StatePins S.last (S.high (offset S start t)) V E w
local notation "outer" => Pins S start shape w
local notation "child" => WithWidths (outer t) (Shape.sites (shape t)) w
local notation "rootPins" => WithWidths (stagePins S.rounds) (V S.rounds) w

/-- The actual geometric post-frame with the two root width columns retained. -/
noncomputable def widthPost : Frame ((Fin (fan S) × child) ⊕ rootPins)
    (WithWidths (outer (t+1)) (shape (t+1)).sites w) := returnFrame A.post (congrArg Shape.sites endShape)

theorem widthPost_size : A.widthPost.size = A.post.size := returnFrame_size ..

/-- Geometric outputs of the width-augmented post-frame are the original assigned outputs. -/
theorem widthPost_geo (x : Fin (fan S) × child → Bool) (y : rootPins → Bool) (j : outer (t+1)) :
    A.widthPost.eval (Sum.elim x y) (.inl j) = A.post.eval (Sum.elim (fun a => x (a.1,.inl a.2)) (y ∘ Sum.inl)) j :=
  returnFrame_geom ..

variable (rows : A.epoch.F.SiteRows)
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout) (number : e.Entry → ℕ) (q : A.epoch.F.Hist (A.epoch.run c).flat)

/-- The precise last-stage programs before relabelling the ports and returning the site routes. -/
noncomputable def rootPrivate :=
  let F := A.epoch.F
  let flat := (A.epoch.run c).flat
  let nested := nestedPrivatePrograms (fun z => (A.epoch.view 0 z).pack) S.rounds flat
    (A.epoch.installedPrivatePrograms rows c old)
  F.replayPrivatePrograms A.epoch.saveNames rows number S.rounds le_rfl (leavesEquiv S.fanIn _ S.rounds flat) nested q

/-- Relabelling the external ports and changing the finite port enumeration preserve the
whole executable program at every physical site of this same histogram. -/
theorem widthPost_program (v : (A.epoch.term c q).val.pack.layout.Site) :
    (A.epoch.privatePrograms rows c old number q v).program = (A.rootPrivate rows c old number q v).program := rfl

/-- On the complete augmented root assignment, each occupied output word reads the work
or extent of the actual flattened program. Every vacant row retains its zero word. -/
theorem widthPost_covers (x : Fin (fan S) × child → Bool) (y : rootPins → Bool) (b : Bool)
    (read : WorkWords.Covers (((A.returned c).run.root q).val.names.sites)
      (fun v => let program := (A.rootPrivate rows c old number q v).program
                if b then program.size else program.work) (assignedColumn b) y) :
    WorkWords.Covers (A.epoch.term c q).val.rows.site
      (fun v => let program := (A.epoch.privatePrograms rows c old number q v).program
                if b then program.size else program.work) (assignedColumn b)
      (A.widthPost.eval (Sum.elim x y)) := by
  let p := flattenPack S.rounds (A.epoch.F.terminal (A.epoch.run c).flat q).pack
  let dir := ((A.returned c).run.root q).val.names
  let nativeRows : Rows ⟨V S.rounds,E S.rounds⟩ p.layout := (Terminal.boundaryRows dir).flatten
  let amount (v : p.layout.Site) := if b then (A.rootPrivate rows c old number q v).program.size
    else (A.rootPrivate rows c old number q v).program.work
  have h := returnFrame_covers (p := p) A.post x y endShape nativeRows amount b read
  change WorkWords.Covers ((A.returned c).rows q).site amount (assignedColumn b) (A.widthPost.eval (Sum.elim x y))
  rw [(A.returned c).rows_eq q]
  exact h

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

end BorderVNP
end Computability
end OAI
end
