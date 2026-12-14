-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0109p1
import OAI.Fused.W0129
import OAI.Fused.W0122
import OAI.Fused.W0133
import OAI.Fused.W0132
import OAI.Fused.W0078
import OAI.Fused.W0113
import OAI.Fused.W0112
import OAI.Fused.W0121
import OAI.Fused.W0124
import OAI.Fused.W0126
import OAI.Fused.W0079
import OAI.Fused.W0094
import OAI.Fused.W0075
import OAI.Fused.W0033
import OAI.Fused.W0057

-- SOURCE OAI.Computability.BorderVNP.PackedFrozenPrepBudget
section
/-! # Cost of the actual batched input to each augmented epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover Cover.AddressCircuit BorderVNP.Epoch Shortening Shortening.PublicCapacity Packing
open Inherited FrozenTape ProgramSchemas WorkWords EnrichedOuter Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

private theorem log_for_subdivision {n r np V L : ℕ} (s : Shape) (extra : ℕ)
    (ports : np ≤ s.sites) (volume : s.volume V≤r*n) (hL : 1≤L) (hlog : L=logWidth r n) :
    Nat.clog 2 (8*(extra+1)*(s.sites+s.edges+np+1)) ≤ (60+Nat.clog 2 (8*(extra+1))+1)*L := by
  let c := 8*(extra+1)
  have size : s.sites+s.edges+np+1 ≤ 2*n*r := by dsimp only [Shape.volume] at volume; nlinarith only [ports,volume]
  have hU : 2*n*r ≤ 2^L := by rw [hlog,public_logWidth]; exact Nat.le_pow_clog (by decide) _
  have cfit : c ≤ 2^(Nat.clog 2 c) := Nat.le_pow_clog (by decide) _
  have logfit := Nat.le_mul_of_pos_right (Nat.clog 2 c) hL
  apply Nat.clog_le_of_le_pow
  apply (Nat.mul_le_mul cfit (size.trans hU)).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by change _ ≤ (60+Nat.clog 2 c+1)*L; rw [Nat.add_mul,Nat.add_mul]; omega)

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

set_option maxHeartbeats 1400000 in
/-- All true child tapes, endpoint scans and newly installed records fit a fixed
quartic logarithm per old rectangle. The original geometric subdivision is
charged once for the entire batch. -/
theorem eventually_tape_pre {a x : ℕ} (scales : EpochScales S a x) (C₀ : ℕ) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let T := epochs scales.τ n
      let V := CoverScale.sites (Cube D) start
      let w := 60*logWidth r n
      ∀ (base : Format), Fintype.card base.Rows ≤ C₀*physicalRows (bottom (D:=D) start) →
      ∀ (deep : S.floor+1+S.drop*T ≤ start) {P : Type} [Fintype P] {bits : P → ℕ}
        {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} (R : Compiled bits deep budget cap w)
        (t : ℕ) (ht : t<T) (ports : WorkWords.Ports (portSlots S start t 0))
        (fit : (before S start t 0).sites ≤ 2^w),
        (R.tapePre base t ht ports fit).size ≤ (R.machine t ht).pre.size+
          rowWork C V (logWidth r n) 4 (boundaryShape S start t) := by
  let ext := interiors S
  let Y := 60+Nat.clog 2 (8*(ext+1))+1
  let J := 15000*(8*(ext+1))*2*(Y+1)^3
  let G := 32000*(2*ext+1)*66^3
  obtain ⟨B,carry⟩ := eventually_subdivision_carry S scales C₀
  refine ⟨4+fan S*G+B+fan S*J,?_⟩
  filter_upwards [carry,eventually_boundaries S scales,eventually_ranges S scales (fun _ => 0) (fun _ => 0),
    eventually_ge_atTop 1] with n old rooms ranges hn
  intro r hr start T V w base small deep P fp bits budget cap R t ht ports fit
  let L := logWidth r n
  let s := boundaryShape S start t
  let next := before S start t 0
  let np := portSlots S start t 0
  let fmt := epoch S start w base t
  let leafB := ProductSlots (Fintype.card (Cube D)) (S.level (offset S start t) 0+1) ⊕ ↥(S.source.catalog 0)
  let fee := fun i : Fin (fan S) => PrepBatch.leafCharge (B:=leafB) (s:=s) (extra:=ext) fmt
    (priorEndpoints (S:=S) (start:=start) (w:=w) t) ports fit i
  let paid := s.volume V*L^4
  have hL : 1≤L := by
    change 1 ≤ logWidth r n
    rw [public_logWidth]
    exact (Nat.clog_mono_right 2 (by nlinarith only [Nat.mul_le_mul hn hr] : 2≤2*n*r)).trans' (by decide)
  have hnp : np ≤ s.sites := by
    simpa only [np,portSlots,pow_zero,one_mul] using (ports_fit S start).1 t
  have hnp' := (ports_fit S start).2 t 0
  have first := (ranges r hr).2 t ht (⟨0,S.rounds_pos⟩ : Fin S.rounds)
  have he : next.edges ≤ 2^w := (Nat.le_mul_of_pos_left _ S.positiveFanIn).trans first.words.2.2.2.2.1
  have width := widthCharge_cubic next.edges hnp' fit he rfl hL
  have hrows : next.sites+next.edges+1 ≤ (2*ext+1)*s.volume V := by
    apply le_trans (b:=next.volume V)
    · dsimp only [Shape.volume]; omega
    · exact s.subdivide_volume ext V
  have pow : L^3 ≤ L^4 := Nat.pow_le_pow_right hL (by decide : 3≤4)
  have wg : Prep.charge next.sites next.edges np w ≤ G*paid := by
    apply width.trans
    calc
      _ ≤ 32000*((2*ext+1)*s.volume V)*66^3*L^4 :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hrows)) pow
      _ = _ := by dsimp only [G,paid]; ring
  let W := Y*L
  have wW : w≤W := by change 60*L ≤ Y*L; exact Nat.mul_le_mul_right _ (by dsimp [Y]; omega)
  have logW := log_for_subdivision (L:=L) s ext hnp ((rooms r hr).1 t ht.le) hL rfl
  have scan (i : Fin (fan S)) := PrepBatch.leafCharge_cubic (s:=s) (extra:=ext) (B:=leafB) fmt
    (priorEndpoints (S:=S) (start:=start) (w:=w) t) ports fit i W wW logW
  have localRows : s.sites+s.edges+np+1 ≤ 2*s.volume V := by dsimp only [Shape.volume]; omega
  have plus : W+1 ≤ (Y+1)*L := by change Y*L+1 ≤ (Y+1)*L; rw [Nat.add_mul Y 1 L,one_mul]; exact Nat.add_le_add_left hL _
  have fresh : 15000*(8*(ext+1)*(s.sites+s.edges+np+1))*(W+1)^3 ≤ J*paid := by
    calc
      _ ≤ 15000*(8*(ext+1)*(2*s.volume V))*((Y+1)*L)^3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ localRows)) (Nat.pow_le_pow_left plus _)
      _ ≤ J*paid := by
        rw [mul_pow]
        apply le_trans (b:=J*s.volume V*L^3)
        · exact (by dsimp only [J]; ring : _ = _).le
        · simpa only [paid,Nat.mul_assoc] using Nat.mul_le_mul_left (J*s.volume V) pow
  let lookup := lookupCost s.sites (Fintype.card fmt.Rows) w w
  have each (i : Fin (fan S)) : fee i ≤ lookup+J*paid := (scan i).trans (Nat.add_le_add_left fresh _)
  have summed : (∑ i, fee i) ≤ fan S*(lookup+J*paid) := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using
      Finset.sum_le_sum (s:=Finset.univ) (fun i _ => each i)
  have hlookup : fan S*lookup ≤ B*paid := by
    simpa only [paid,rowWork,Nat.mul_assoc] using old r hr base small deep t ht
  have p0 : 1≤paid := Nat.mul_pos (by dsimp [Shape.volume]; omega) (Nat.pow_pos hL)
  have measured := R.tapePre_size base t ht ports fit
  change (R.tapePre base t ht ports fit).size ≤ (R.machine t ht).pre.size+4+
    fan S*Prep.charge next.sites next.edges np w + ∑ i, fee i at measured
  apply measured.trans
  have cost := Nat.add_le_add (Nat.mul_le_mul_left (fan S) wg) summed
  rw [Nat.mul_add] at cost
  have four := Nat.le_mul_of_pos_right 4 p0
  change _ ≤ (R.machine t ht).pre.size+(4+fan S*G+B+fan S*J)*s.volume V*L^4
  rw [Nat.mul_assoc _ (s.volume V) (L^4)]
  change _ ≤ (R.machine t ht).pre.size+(4+fan S*G+B+fan S*J)*paid
  nlinarith only [cost,hlookup,four]

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenSignedOperandBounds
section
/-! # Actual record operands of every attained signed cell, including its final incidence bindings -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.PhysicalEpochs Diagonal Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar EnrichedOuter TeamScales
open Inherited InheritedBank CellAddresses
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

local notation3 (prettyPrint := false) "M" => plan.compiled.machine
local notation "K₀" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local notation "B₀" => initialMass (D:=D) n r d copies header
local notation "key₀" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation "scale₀" => S.publicProgramFactor^T * B₀
local notation "coeff" => (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
local notation "cap₀" => 15*scale₀
local notation "scalar₀" => max (max (max 2 (max copies K₀)) (coeff*(scale₀+1))) (max 1 cap₀)
local notation "B" => boundaryShape S (d+1) T

variable (seeds : ∀ h, ∀ i : Fin S.rounds,
    ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ) {ap C : ℕ} (oldPort : (Fin ((fan S)^T) × Fin (GridHosts.tileCount (Fintype.card (Cube D)) d)) ↪ Fin ap)
    {R t₁ pins₁ ell inner₁ : ℕ} {Wire : Type}
    (G₁ : Wiring R r t₁ pins₁ ell inner₁ n Wire)
    (count : (fan S)^T*copies=R+1)
    (hp : (fieldSewParams G₁ (Fintype.card (Cube D)) d).Valid)
    (code : (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin C)
    (hm : 0 < m)

local notation3 (prettyPrint := false) "rows" => plan.compiled.privateSiteRows key₀ seeds
local notation3 (prettyPrint := false) "old" q => (M).terminalPrivatePrograms rows number leaf seed q

include hm in
/-- Every local numeric operand in each original attainable branch's installed
records fits the scalar bound, even on teams where the final route revisits a
cell. The term in padded sites charges the greatest relocated box ordinal. -/
theorem frozen_signed_packet_fields
    (installed : (leaf).val.pack.layout = (wiredGrid G₁ axes d order position).groupedRepeat
      (fun _ : Fin tiles => GridHosts.inputBlockWidth r n axes d) order copies)
    (q : (packHistory leaf (M).epoch T).Index) (dir : Directory.Layout) (room : 0<(B).sites) :
    let actual := ((packHistory leaf (M).epoch T).term q).val
    let net := enrichedSewnLayout G₁ axes d order position count M leaf installed q
    let final := enrichedSewnPrograms G₁ axes d order position count M leaf installed oldPort hp q (old q)
    let loc := fun v => code (reduceMove (EnrichedOuter.depth S (d+1) T) (actual.route.origin v))
    let phys := fun v => (final v).program
    let edge := FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp actual.rows.edge
    (∀ c, guessedSize net loc c+siteSize net loc c (fun v => (phys v).size)+suppliedSize net loc c ≤ cap₀) ∧
      ∀ (owner : Fin (B).sites → ℕ), (∀ v, owner (actual.rows.site v)=(loc v).val) →
        ∀ (c : Fin C) reports, ∀ rec ∈ (FinalCell.directory owner net (fun v => (loc v).val) actual.rows.site
          edge finProdFinEquiv.toEmbedding phys c.val reports).records,
          CellSparse.Packet.RecordFields rec (max cap₀ (B).sites+scalar₀+1) := by
  intro actual net final loc phys edge
  have bank := plan.frozenLeaf_bankCap G order position W tag sites edges ports table x
  have capacity := enrichedSewn_address_capacity G₁ axes d order position count M leaf installed oldPort hp q
    rows number seed code B₀ bank
  have born := (EnrichedOuter.Boundary.wiredSeedStatePrograms_bounds S W position tag sites edges ports copies table geometry 0).2.2
  have scalars (v : net.Site) := plan.compiled.terminalPrivatePrograms_localScalars_of_extent key₀ seeds number leaf
    seed hm B₀ (max 2 (max copies K₀)) bank born q v
  have staged (v : net.Site) : (phys v).ScalarBound scalar₀ := by
    have here : (phys v).ScalarBound (max (max (max 2 (max copies K₀)) (coeff*(scale₀+1)))
        (max 1 (phys v).size)) :=
      SewnField.sewnPrograms_scalarBound _ _ _ _ _ _ _ _ _ _ _ (old q) v (scalars v)
    intro a ha
    exact (here a ha).trans (max_le_max le_rfl (max_le_max le_rfl (capacity.2 v)))
  refine ⟨capacity.1,?_⟩
  intro owner owners c reports rec occurrence
  let publicDir := {dir with sites := tiles, entries := (fan S)^T*tiles}
  have cnt := scheduledBoxes_count publicDir (S:=S) (start:=d+1) (T:=T) rfl number room
  have boxes : (∑ i, (FinalCell.slots actual.rows.site (fun v => (phys v).boxes) i).length) ≤ (B).sites := by
    apply le_trans _ cnt
    apply Finset.sum_le_sum
    intro i _
    have slot := plan.frozen_signed_boxes_resolved G order position W tag sites edges ports table x rows number q dir room i
    exact le_of_eq ((congrArg List.length slot).symm.trans (List.length_map ..))
  have out := FinalCell.packet_recordFields net (fun v => (loc v).val) actual.rows.site edge finProdFinEquiv.toEmbedding
    owner phys owners (fun v => (final v).size) staged boxes c.val reports rec occurrence
  have stack : FinalCell.countBase net (fun v => (loc v).val) phys c.val ≤ cap₀ := by
    let previous := (flattenPack T actual.pack).layout
    let prior := old q
    let test := fun v : previous.Site => (loc v).val = c.val
    have same : test = (fun v : previous.Site => reduceMove (EnrichedOuter.depth S (d+1) T) (actual.route.origin v) = code.symm c) := by
      funext v
      exact propext (Fin.val_inj.trans code.eq_symm_apply.symm)
    have raw := (M).terminalPrivatePrograms_bankCap rows number leaf seed true B₀ bank q
    have mass : localRecords previous true prior.bankFields.prior prior.bankFields.payload test ≤ scale₀ := by
      rw [same]
      exact (Nat.le_add_left _ 1).trans (raw (code.symm c))
    exact (enrichedSewn_region_capacity G₁ axes d order position count M leaf installed oldPort hp q prior
      (fun v => (loc v).val) c.val).trans (Nat.mul_le_mul_left 15 mass)
  exact out.mono (Nat.add_le_add_right (Nat.add_le_add_right (max_le_max stack le_rfl) _) 1)

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenRawLabelEnvelope
section
/-! # The chosen signed seed pays the native label scanner on its actual public history -/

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

variable {D m : ℕ} [NeZero D] {K : Type} [Field K]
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
local notation "M" => plan.compiled.machine
local notation "leaf" => plan.frozenLeaf G₀ order position W code siteID edgeID portID table x

local notation3 (prettyPrint := false) "geom" => (plan.execute G₀ order position σ).choose.eval x

variable {X c : ℕ} (widths : plan.SewnWidths count link X (1/2))
    (q : (packHistory (plan.frozenLeaf (tapeTemplate p fit pins) order position W code siteID edgeID portID table x)
      plan.compiled.machine.epoch T).Index)
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin c)
local notation3 (prettyPrint := false) "net" => EnrichedTape.network (pins:=pins) p fit position free count M leaf rfl q
local notation3 (prettyPrint := false) "state" => ((packHistory leaf (M).epoch T).term q).val
local notation3 (prettyPrint := false) "cell" => fun v : (net).Site => number (reduceMove (depth S (d+1) T) ((state).route.origin v))

include widths in
/-- Integral width of the real numbered-cell network, after installing any late private
literals on the signed template and selecting any path back to the frozen initial state. -/
theorem frozen_signed_intercell_width : intercellWidth net cell ≤ (R+1)*X := by
  let tile (v : (net).Site) := reduceMove (depth S (d+1) T) ((state).route.origin v)
  have ren : intercellWidth net cell = intercellWidth net tile := by
    unfold intercellWidth
    congr 1
    funext edge
    exact propext (not_congr number.injective.eq_iff)
  rw [ren]
  exact (widths G₀ order position table geom (leaf).property q).2.2 le_rfl

include widths in
/-- All intermediate arithmetic of the candidate label program is in range
when fed the actual numbered sewn network used by the terminal writer. -/
theorem frozen_signed_label_envelope {ar : RoutingISA.CubeArena.Layout} {dir : Directory.Layout}
    {w₀ next profile gates outs field : ℕ}
    (room : SelectedRawWriterRoom ar dir w₀ X next profile gates outs field) (teams : dir.teams = R+1) :
    BorderVNP.Cube.LabelIndex.wordEnvelope ar.alphabet
      (intercellWidth net cell+dir.teams*((dir.fields+1)*(dir.processors*dir.literal))) < 2^w₀ := by
  apply room.labels
  rw [teams]
  have cap := plan.frozen_signed_intercell_width p fit W position code siteID edgeID portID table x free
    count widths q number
  exact cap.trans (Nat.mul_le_mul_right X (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenSiteRealization
section
/-! # The charged reader on one physical site table and one initialized signed seed -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Branch Crossing Cover Shortening Shortening.Adaptive Packing Packing.DeckGrid Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew GridHosts TeamContraction ProcessorSlots TeamScales EnrichedOuter
open ParseBatch ParseBatchVerifier Prewire VPVNP BorderVNP.Epoch BorderVNP.Epoch.Round
open RoutingISA RoutingISA.Evaluator CompactMachine CellMacro.Generator ResiduePins ResidueIndex ResidueBox
open VPVNP.BurstRAM
open scoped Classical BigOperators
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K K₀ : Type} [Field K] [Field K₀] {paid : PaidIdentity K D m}
    {schedule : SiteSchedule paid} (cube : FixedCube K₀) (φ : K₀ →+* K)
    {extra E deg Q₀ A B j cut : ℕ} (scales : EpochScales schedule (cube.pred+1) extra)
    (b : JointSchedule.{0} scales (E+1) deg Q₀ A B j)
    {R r k link rw ec a s copies T d header Q pinWidth pc char : ℕ}
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) {common : CommonField paid (φ ∘ cube.table) char k s ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (R+1) r (b.physical.multBits (k+1)) (b.physical.tally (k+1)) rw pinWidth)
    (plan : SeedPlan schedule (k+1) r d T copies header Q)
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc 64 32 8)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
    (data : SiteData R r 64 32 rw a)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => tileCount (Fintype.card (Cube D)) d
local notation "h" => pairedTableParameters (k+1) s
local notation "pins" => (h+2)*pinWidth
local notation "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)
local notation3 (prettyPrint := false) "G₀" => tapeTemplate (r:=r) (R:=R) (link:=link) (regs:=64) (w:=rw)
  (e:=ec) (width:=rw+1) (k:=k) (a:=tail) physical fit pins
local notation3 (prettyPrint := false) "free" => data.enrichedFree physical P (k+1) ec link
local notation3 (prettyPrint := false) "G₁" => wiringWith physical P data pins link (k+1) ec fit

variable {order : Fin (tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (r:=r) (R:=R) (link:=link) (regs:=64) (w:=rw)
      (e:=ec) (width:=rw+1) (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
      physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (r:=r) (R:=R) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1) (k:=k)
      (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (table : (seedBundle (tapeTemplate (r:=r) (R:=R) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1) (k:=k)
      (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fintype.card (Cube D)) d order position copies).Tables K) {σ : Type} [Fintype σ] (x : σ → Bool)
    (count : (fan schedule)^T*copies=R+1) (hg : 0 < inputBlockWidth r (k+1) (Fintype.card (Cube D)) d)

local notation3 (prettyPrint := false) "leaf" => plan.frozenLeaf G₀ order position W code sites edges ports table x
local notation3 (prettyPrint := false) "net" => EnrichedTape.network physical fit position free count plan.compiled.machine leaf rfl
local notation3 (prettyPrint := false) "bank" => canonicalBank (G:=G₁) hg (gridRoom G₁ (Fintype.card_pos : 0<tiles))
local notation3 (prettyPrint := false) "codec" => boxPinCodec h reader.rankFits reader.boxFits
local notation "Idx" => Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin h) (chart.pinRadius (R+1) r)
local notation "alphabet" => BorderVNP.Cube.alphabet scales.α (k+1)
local notation "volume" => ((R+1)*exterior ((scales.τ:ℝ)/5) r (k+1) : ℕ)
local notation3 (prettyPrint := false) "Y" => chart.gadgets ∘ Sum.inl
/-- Team numbering of the original algebraic expansion. -/
noncomputable local instance runTeams {j : ℕ} : Fintype (Port (fan schedule) (Fin copies × Unit) j) :=
  Replay.batchFinite (fan schedule) (Fin copies × Unit) j

/-- The expansion uses the chosen frozen verifier, the actual RAM literal and
the canonical substituted bank. On this same site, the two startup modes and
the weighted physical run give the complete residue column. All four numeric
reader conditions follow from the selected seed and the cube packet count. -/
noncomputable def realizationOfDeployedSite
    (length : LengthBudget b cut (k+1)) (room : ReaderTallyInputsAt cube b (k+1))
    (batch : r = stretch b.ρ (k+1)) (candidate : s = stretch b.σ (k+1)) (groups : R = b.physical.teamsPred (k+1))
    (depthEq : d+1 = CoverScale.initialDepth (Cube D) r (k+1)) (time : T = epochs scales.τ (k+1))
    (small : 1+initialMass (D:=D) (k+1) r d copies header ≤ TeamScales.width (k+1) (1/2:ℝ))
    (packet : ∀ q, PacketPlacement (Port (fan schedule) (Fin copies × Unit) T)
      cube.pred alphabet cube.b cube.h cube.copies (net q))
    (packed : ∀ q, (packet q).blocks = BorderVNP.Cube.Physical.blocksFor volume (cube.h*cube.b) (alphabet^(cube.pred+1)))
    (args : Fin (R+1) → UnitAddresses) (mac : TeamOpcode.Macros rw 8)
    (modes : ∀ j : Idx, signedContraction (G₁).slot ((codec).encode j) =
      (if (codec).encode j = (codec).encode reader.star then 1 else 0) +
        ∑ ext, ∏ u, positiveMaskedNativeValue G₁ (signedBody (cube.cubeID paid)) mac data.publicWords data.registers args
          ((codec).encode j) data.limit.val data.burst.val ((k+1)^25) ext u)
    (reject : ∀ (j : Idx) ext, ¬ PositiveExterior G₁ args ((codec).encode j) rw ext →
      (∏ u, positiveMaskedNativeValue G₁ (signedBody (cube.cubeID paid)) mac data.publicWords data.registers args
        ((codec).encode j) data.limit.val data.burst.val ((k+1)^25) ext u)=0)
    (runs : ∀ j : Idx, reader.WiredPinExecution (cube.cubeID paid) SparseExterior.driver G₁ args mac
      data.publicWords data.registers data.limit.val data.burst.val
      (EnrichedTape.assignedPath (cs:=cube.width) physical fit W position free count plan.compiled.machine leaf rfl Y
        chart.preserves_paid Sum.inl hg packet Sum.inr bank)
      (EnrichedTape.assigned (cs:=cube.width) physical fit W position free count plan.compiled.machine leaf rfl Y
        chart.preserves_paid Sum.inl hg packet Sum.inr bank ord) j) :
    reader.Realization (TeamContraction.cutWidth (k+1)+tail) link (Wires.innerWidth r 64 rw ec (rw+1))
      (Wires.Edge r 64 rw ec (rw+1)) := by
  apply EnrichedTape.realizationOfWiredRuns cube φ ord chart reader physical fit W position free count
    plan.compiled.machine leaf rfl hg packet bank (canonical_read (G:=G₁) hg (gridRoom G₁ Fintype.card_pos))
    (cube.cubeID paid) SparseExterior.driver args mac data.publicWords data.registers data.limit.val data.burst.val modes reject runs
  intro raw u
  exact plan.frozen_assigned_reader_bounds physical fit W position code sites edges ports table x free count
    Y chart.preserves_paid Sum.inl hg cube scales b length room batch candidate groups depthEq time small packet
    Sum.inr packed ord raw u chart.degreeSum

local notation3 (prettyPrint := false) "frozenWords" => (plan.execute G₀ order position σ).choose.eval x

/-- The mean packet is the actual selected directory on the prewired rows.
Every later installed literal reads that same row network. The joint history,
substituted pin bank, source ownership and block count are shared. -/
noncomputable def realizationOfFrozenPacketRuns
    (length : LengthBudget b cut (k+1)) (room : ReaderTallyInputsAt cube b (k+1))
    (batch : r = stretch b.ρ (k+1)) (candidate : s = stretch b.σ (k+1)) (groups : R = b.physical.teamsPred (k+1))
    (depthEq : d+1 = CoverScale.initialDepth (Cube D) r (k+1)) (time : T = epochs scales.τ (k+1))
    (small : 1+initialMass (D:=D) (k+1) r d copies header ≤ TeamScales.width (k+1) (1/2:ℝ))
    (calibrated : plan.SignedLabelRows count link (cube.pred+1) scales.α ((scales.τ:ℝ)/5))
    (lit : (G₀).program.length+(TeamContraction.cutWidth (k+1)+tail) = literal scales.α (k+1))
    (hd : 0 < alphabet) (hp : (fieldSewParams G₀ axes d).Valid)
    {cells : ℕ} (number : (Cube D → Deck (depth schedule (d+1) T+1)) ≃ Fin cells) (gap : ℕ)
    (args : Fin (R+1) → UnitAddresses) (mac : TeamOpcode.Macros rw 8) :=
  let physicalPackets := plan.signedPackets count G₀ order position W code sites edges ports table frozenWords (leaf).property
    cube scales.α ((scales.τ:ℝ)/5) calibrated lit hd hp number gap
  plan.realizationOfDeployedSite cube φ scales b ord chart reader physical P fit data W position code sites edges ports
    table x count hp.block length room batch candidate groups depthEq time small (fun q => physicalPackets q)
    (fun q => plan.signedPackets_blocks count G₀ order position W code sites edges ports table frozenWords (leaf).property
      cube scales.α ((scales.τ:ℝ)/5) calibrated lit hd hp number gap q) args mac

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenSignedModels
section
/-! # The signed private program on the same frozen grid as the public compiler -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP
open VPVNP.ParseGrammar EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pins link k d a regs rw ec width s copies T w : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local notation "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ d+1}
    (C : Compiled (fun _ : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) =>
      copies*GridHosts.inputBlockWidth r (k+1) (Fintype.card (Cube D)) d) deep budget cap w)
    (words : Boundary.Pins S (d+1) (boundary S (d+1)) w 0 → Bool)
    (good : Boundary.Good budget 0 (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local notation "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := w) budget
local notation "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation "baseProg" => Boundary.wiredSeedStatePrograms S W position code sites edges ports copies table words
local notation "source" => EnrichedTape.base (Gadget := Gadget) p fit W position leaf rfl
local notation "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation "M" => C.machine
local notation "rows" => C.privateSiteRows key seeds
local notation "oldPorts" => privatePorts S key
local notation "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      C.machine.epoch T).Index)
local notation3 (prettyPrint := false) "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local notation3 (prettyPrint := false) "net" => EnrichedTape.network p fit position free count M leaf rfl q
local notation3 (prettyPrint := false) "host" => ((Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2))).symm.toEmbedding.trans
  (enrichedOuterHosts M leaf q).site)
local notation3 (prettyPrint := false) "lastProgs" => C.machine.terminalPrivatePrograms rows (num ∘ pos) leaf baseProg q
local notation3 (prettyPrint := false) "programs" => enrichedSewnPrograms G₁ axes d order position count M leaf rfl (Flat.portRows T (oldPorts T))
  hp q lastProgs
local notation3 (prettyPrint := false) "slabs" => fun j : Fin ((fan S)^T) × (Fin axes → Deck (d+2)) => W.seedSlab position code sites edges ports j.2
local notation3 (prettyPrint := false) "hidden" => W.bottomChoicesEquiv position edges slabs (fun _ => rfl)

/-- Every original verifier's private work range is present at its physical
host, with exactly the copy multiplicity and stride used to extract it. -/
theorem frozenSigned_birthWidth (j : Fin ((fan S)^T) × (Fin axes → Deck (d+2))) :
    (programs (host j)).birth.work = copies*(slabs j).stride := by
  exact congrArg Site.work (C.machine.terminalPrivatePrograms_birth rows (num ∘ pos) leaf baseProg q j.1 j.2)

/-- The private programs produced from this frozen public initializer model
the exact signed tag at every sewn site and every local input. The predicate
on the retained work bank is the tuple of original verifier choices decoded
from its own physical copy slots. -/
theorem frozenSigned_tagModels (z : BottomChoices slabs (fun _ => copies)) :
    Site.Programs.TagModels net (FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp (lastState).rows.edge)
      finProdFinEquiv.toEmbedding programs
      (@Tracked.tags _ _ _ (Port (fan S) (Fin copies × Unit) T) (PairedParameters k s) Gadget
        (Replay.batchFinite (fan S) (Fin copies × Unit) T) inferInstance _ _ (EnrichedTape.tags p fit W position free count M leaf rfl y hy pos hp.block q (hidden z)))
      num (Site.Programs.carryPred host (birthPredicate slabs (fun _ => copies) z)) := by
  let cond := fun (h : Fin copies → W.Hidden position) c => W.seedBirthPredicate position code sites edges ports c h
  have seed (h : Fin copies → W.Hidden position) :
      Site.Programs.TagModels (leaf).val.pack.layout (leaf).val.rows.edge (oldPorts 0) baseProg (source h).tags num (cond h) := by
    let original := (Equiv.refl (Fin tiles)).toEmbedding
    have model := Boundary.wiredSeedStatePrograms_tagModels S W position code sites edges ports copies num h table words
    let outer := portFintype (k := fan S) (P := Fin tiles) (b := 0)
    exact @Site.Programs.TagModels.renumber _ _ _ _ outer _ _ _ (leaf).val.pack.layout
      (leaf).val.rows.edge original baseProg (source h).tags num (cond h) _ _ model _ (oldPorts 0) rfl
      (seedPortCount (D := D) d).symm (fun _ => rfl) (fun _ => rfl)
  have model := terminalSewnTagModels G₁ axes d order position count M leaf rfl hp q y hy pos source rows oldPorts
    (C.privateFieldRows key seeds) num baseProg cond seed (hidden z)
  intro v
  apply (model v).congrPred
  intro g
  constructor
  · intro h j hj
    exact (Boundary.seedBirthPredicate_bottomChoices W position code sites edges ports copies z j.1 j.2 _).mp
      (h ⟨j.1,j.2⟩ hj)
  · intro h j hj
    exact (Boundary.seedBirthPredicate_bottomChoices W position code sites edges ports copies z j.1 j.2 _).mpr
      (h (j.1,j.2) hj)

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenReportSiteRoom
section
/-! # Absolute word range for the original report on a selected signed terminal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP
open VPVNP.ParseGrammar EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pins link k d a regs rw ec width s copies T w : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local notation "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ d+1}
    (C : Compiled (fun _ : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) =>
      copies*GridHosts.inputBlockWidth r (k+1) (Fintype.card (Cube D)) d) deep budget cap w)
    (words : Boundary.Pins S (d+1) (boundary S (d+1)) w 0 → Bool)
    (good : Boundary.Good budget 0 (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local notation "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := w) budget
local notation "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation "baseProg" => Boundary.wiredSeedStatePrograms S W position code sites edges ports copies table words
local notation "source" => EnrichedTape.base (Gadget := Gadget) p fit W position leaf rfl
local notation "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation "M" => C.machine
local notation "rows" => C.privateSiteRows key seeds
local notation "oldPorts" => privatePorts S key
local notation "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      C.machine.epoch T).Index)
local notation3 (prettyPrint := false) "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local notation3 (prettyPrint := false) "net" => EnrichedTape.network p fit position free count M leaf rfl q
local notation3 (prettyPrint := false) "host" => ((Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2))).symm.toEmbedding.trans
  (enrichedOuterHosts M leaf q).site)
local notation3 (prettyPrint := false) "lastProgs" => C.machine.terminalPrivatePrograms rows (num ∘ pos) leaf baseProg q
local notation3 (prettyPrint := false) "programs" => enrichedSewnPrograms G₁ axes d order position count M leaf rfl (Flat.portRows T (oldPorts T))
  hp q lastProgs
local notation3 (prettyPrint := false) "slabs" => fun j : Fin ((fan S)^T) × (Fin axes → Deck (d+2)) => W.seedSlab position code sites edges ports j.2
local notation3 (prettyPrint := false) "hidden" => W.bottomChoicesEquiv position edges slabs (fun _ => rfl)

open CellAddresses BottomReports DiagonalTallyCellReports

local notation "innerCap₀" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "bodyCap₀" => BottomGridBank.bodyBudget innerCap₀
local notation "groups₀" => Equiv.toEmbedding (Equiv.refl (Fin tiles))
local notation3 (prettyPrint := false) "chan₀" => (groupedGridRows G₀ axes d order position copies).edge
local notation3 (prettyPrint := false) "sizes" => fun v : (net).Site => (programs v).program.size

set_option maxHeartbeats 2400000 in
/-- At the actual terminal host the private report fits even after translation
to its final word address. The one-copy slab is paid by this host's real
retained program, and the physical site allocation pays its absolute end. -/
theorem frozenSigned_reportSiteRoom {cells hw factor : ℕ} (cell : (net).Site → Fin cells)
    (addressFit : ∀ c, guessedSize net cell c+siteSize net cell c sizes+suppliedSize net cell c < 2^hw)
    (copyPos : 0<copies) (rep : (k+1+s+2)^24 ≤ r) (headerFactor : 8 ≤ factor) (small : innerCap₀ ≤ k+1)
    (bounded : ∀ z, code z < Fintype.card (PairedParameters k s))
    (j : Fin ((fan S)^T*tiles)) (slot : ℕ) (bank : ℕ → Bool) (layout : ReportLayout)
    (headerWidth : layout.fieldWidth=factor*logWidth r (k+1)) (bodyWidth : layout.bodyCap=bodyCap₀) :
    let idx := finProdFinEquiv.symm j
    let c := order idx.2
    let v := host (idx.1,c)
    let base := siteBase net cell (cell v) (lastState).rows.site sizes ⟨v,rfl⟩
    (W.seedUseBundle position code sites edges ports chan₀ groups₀ c slot base copies bank).SiteRoom layout hw
      (seedDescriptionWidth (k+1) r axes d (factor*logWidth r (k+1)) bodyCap₀) := by
  intro idx c v base
  let b := W.seedUseBundle position code sites edges ports chan₀ groups₀ c slot base copies bank
  have hr : 1 ≤ r := (Nat.one_le_pow 24 _ (by omega)).trans rep
  have hcard := seed_states_le (k+1) s r rep
  have hg : Fintype.card (Fin (k+1) × Bool)+s+1 ≤ r := by
    simpa only [ParseTable.State,Fintype.card_fin] using hcard
  refine W.seedLiteralReport_siteRoom position code sites edges ports copies j b layout hr hg headerFactor small
    bounded headerWidth bodyWidth rfl rfl le_rfl rfl ?_
  have hw₀ := frozenSigned_birthWidth p fit W position code sites edges ports table C words good seeds free count
    pos num hp q (idx.1,c)
  let slab := W.seedSlab position code sites edges ports c
  have bankSize : copies*slab.stride ≤ sizes v := by
    change copies*slab.stride ≤ (programs v).program.size
    exact hw₀.ge.trans ((programs v).retention.work_le.trans (Nat.le_add_right _ _))
  have span : slab.stride ≤ sizes v := (Nat.le_mul_of_pos_left _ copyPos).trans bankSize
  have endAddr := siteBase_fits net cell (cell v) (lastState).rows.site sizes ⟨v,rfl⟩
  have limit := addressFit (cell v)
  change base+slab.stride < 2^hw
  exact ((Nat.add_le_add_left span base).trans endAddr).trans_lt ((Nat.le_add_right _ _).trans_lt limit)

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end
