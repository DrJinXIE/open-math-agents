-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0082
import OAI.Fused.W0049
import OAI.Fused.W0071
import OAI.Computability.BorderVNP.PackedSiteRecords
import OAI.Fused.W0020
import OAI.Fused.W0033
import OAI.Fused.W0065
import OAI.Fused.W0040
import OAI.Fused.W0001b
import OAI.Fused.W0064b
import OAI.Fused.W0034b
import OAI.Computability.BorderVNP.PackedHistoryNormalizedGrid
import OAI.Fused.W0089b
import OAI.Fused.W0058
import OAI.Fused.W0086
import OAI.Fused.W0083
import OAI.Fused.B0378x0
import OAI.Fused.B0390x0
import OAI.Fused.W0052a
import OAI.Fused.W0072a
import OAI.Fused.W0038
import OAI.Fused.W0085

-- SOURCE OAI.Computability.BorderVNP.PackedBankFullProgramFields
section
/-! # Full stored program size on the original normalized history

The full prior charges each one-copy table and its resolved sweeps. Its tile
budget starts from the stored bottom programs and is independent of the smaller
budget for public row words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening
open scoped Classical

/-- Full stored one-copy program and the separately charged expanded work at
each physical site. -/
def Site.Programs.fullFields {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    (pr : Site.Programs N) : Epoch.Round.RecordData N :=
  ⟨fun v => (pr v).program.staticNodes,fun v => (pr v).program.expandedLoad⟩

/-- Stored one-copy table and separately charged expanded work fit the corresponding record fields
on every tested region, in either mode. -/
theorem fullRecords_le {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (pr : Site.Programs N) (data : Epoch.Round.RecordData N) (ex : Bool)
    (hold : ∀ v, (pr v).program.staticNodes ≤ data.prior v ∧ (pr v).program.expandedLoad ≤ data.payload v)
    (test : N.Site → Prop) :
    localRecords N ex pr.fullFields.prior pr.fullFields.payload test ≤ localRecords N ex data.prior data.payload test := by
  unfold localRecords
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Finset.sum_le_sum
  intro v _
  by_cases h : test v
  · have hv := hold v
    cases ex <;> simp only [h,ite_true,boxCost,recordCost,Bool.false_eq_true,ite_false,Nat.add_zero,
      Site.Programs.fullFields] <;> omega
  · simp [h]

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized.Stage

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Epoch.Round
open scoped Classical

variable {D m k d d' : ℕ} [NeZero D] {I P K Bin : Type} [Fintype P] [Fintype I] [Fintype Bin] [Field K]
    {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d} (s : Stage m Bin d' child) (e : PaidIdentity K D m)
    (q : s.Index e) (old : ∀ j, Site.Programs (child j).pack.layout) (data : ∀ j, RecordData (child j).pack.layout)
    {ns ne np : ℕ} (sites : (s.result e q).pack.layout.Site ↪ Fin ns) (edges : (s.result e q).pack.layout.Edge ↪ Fin ne)
    (ports : Fin k × P ↪ Fin np) (seeds : ((I → Deck (d'+1)) × Bin) → ℕ) (number : e.Entry → ℕ)

/-- All stored factor rows, emitted guard records and one-copy sweep entries of
an attained stage fit its full prior. -/
theorem privatePrograms_static_le (hold : ∀ j v, (old j v).program.staticNodes ≤ (data j).prior v)
    (v : (s.result e q).pack.layout.Site) :
    (s.privatePrograms e q old sites edges ports seeds number v).program.staticNodes ≤ (s.bankRecordData e q data).prior v := by
  let previous := fun u : s.input.layout.Site => (old u.1 u.2).program
  let oldID := CutCircuit.denseRows (raw child).layout s.slot
  let cuts := fun u => Layer.orderedCuts s.input oldID ports u e s.label s.perm seeds s.orient (0,false) q edges
  have h := roundSites_charged e s.input s.label s.perm s.orient (0,false) q seeds number sites edges ports previous cuts
    (fun u => (data u.1).prior u.2) (fun u => (previous u).expandedLoad)
    (fun u => (old u.1 u.2).size.trans (s.input_incoming u.1 u.2).symm) (fun u => ⟨hold u.1 u.2,le_rfl⟩)
    (cuts_length_of_perm e s.input s.label s.perm s.orient (0,false) q seeds edges ports cuts oldID
      (fun u => Layer.ordered_perm s.input oldID ports u e s.label s.perm seeds s.orient (0,false) q edges)) v
  rcases v with oldV | fresh <;> exact h.1

end PackedHistoryCircuit.Normalized.Stage

namespace PackedHistoryCircuit.Normalized.Program

open private nested_bankRelation from OAI.Fused.W0064b

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited InheritedBank Epoch.Round
open scoped Classical
attribute [local instance] portFintype

variable {D m k rounds : ℕ} [NeZero D] {I P K : Type} [Fintype P] [Fintype I] [Field K] {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin rounds → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

/-- Full stored programs at retained and fresh sites are dominated pointwise by the
full one-copy prior on the original selected normalized histogram. -/
theorem replayPrivatePrograms_static_le (n : ℕ) (hn : n ≤ rounds) (flat : Fin (k^n) → A 0)
    (data : ∀ i, RecordData (view 0 (flat i)).pack.layout) (pr : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (base : ∀ i v, (pr i v).program.staticNodes ≤ (data i).prior v) (q : F.FlatHist n hn flat) :
    let start := nestedPrivatePrograms (fun x => (view 0 x).pack) n flat pr
    let current := F.replayPrivatePrograms store rows number n hn (leavesEquiv k _ n flat) start q
    let fields := F.replayBankRecords store n hn flat data q
    ∀ v, (current v).program.staticNodes ≤ fields.prior v := by
  let R := fun (_ : ℕ) (s : Site) (p _ : ℕ) => s.staticNodes ≤ p
  exact F.replayPrivatePrograms_bankRelation store rows number R
    (fun i c q old fields h => (F.stage i c).privatePrograms_static_le e q old fields (rows.sites i c q)
      (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number h) n hn flat data _
    (nested_bankRelation (view := view) (R 0) n flat data pr base) q

/-- The same flattened private program satisfies the descriptor and expanded budgets
on its genuine final route, from its full stored program and its separate expanded load. -/
theorem flatPrivatePrograms_fullRecords {dst : ℕ} {L W X : ℝ} {H : ℕ} (C : Fin rounds → ℕ)
    (cert : ∀ i c, (F.stage i c).RecordFactor e (C i)) (ex : Bool) (T : ℕ) (hT : 0 < T)
    (flat : Fin (k^rounds) → A 0) (data : ∀ i, RecordData (view 0 (flat i)).pack.layout)
    (pr : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (base : ∀ i v, (pr i v).program.staticNodes ≤ (data i).prior v ∧ (pr i v).program.expandedLoad ≤ (data i).payload v)
    (old : ∀ i, RecordsWithin (view 0 (flat i)) (data i) ex T) (q : F.Hist flat)
    (out : SiteOutput (F.terminal flat q) dst L W X H) (tile) :
    let N := (flattenPack rounds (F.terminal flat q).pack).layout
    let current := F.flatPrivatePrograms store rows number flat pr q
    1+localRecords N ex current.fullFields.prior current.fullFields.payload
      (fun v => reduceMove dst (out.routes.flatten.origin v) = tile) ≤ (1+H)*(1+∑ i, loadMultiplier e*C i*k)^rounds*T := by
  let current := F.flatPrivatePrograms store rows number flat pr q
  let p := F.terminal flat q
  let N := (flattenPack rounds p.pack).layout
  let fields := F.replayBankRecords store rounds le_rfl flat data q
  let test (v : N.Site) := reduceMove dst (out.routes.flatten.origin v) = tile
  have fit : ∀ v, (current v).program.staticNodes ≤ fields.prior v :=
    F.replayPrivatePrograms_static_le store rows number rounds le_rfl flat data pr (fun i v => (base i v).1) q
  have expanded : ∀ v, (current v).program.expandedLoad ≤ fields.payload v :=
    F.replayPrivatePrograms_expanded_le store rows number rounds le_rfl flat data pr (fun i v => (base i v).2) q
  let flatFields : RecordData N := ⟨fields.prior,fields.payload⟩
  have pub := fullRecords_le N current flatFields ex (fun v => ⟨fit v,expanded v⟩) test
  have history := F.replayBankRecords_bound store C cert ex T hT rounds le_rfl flat data old q
  have rounded := flat_output_record_bound p out fields ex (Nat.mul_pos (pow_pos (Nat.add_pos_left (by decide) _) _) hT) history tile
  exact (Nat.add_le_add_left pub 1).trans (rounded.trans_eq (by ring))


end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankFullSubdivisionEpoch
section
/-! # Stored one-copy program charge of the actual epoch subdivision -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

open Cover Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Subdivision PhysicalEpochs Diagonal.ExternalSew PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

private theorem full_subdivision_within {D d a m n np : ℕ} {P I K : Type} [fin : Fintype P] (outFin : Fintype P) [Fintype I] [Field K]
    {bits : P → ℕ} {L δ : ℝ} {hδ : 0 < δ} {leaf : PlacedPack D P bits K I d} (s : InitialSites leaf L hδ)
    {input : Pack D P bits K} (route : SiteRoutes input I a L)
    (hd : d = a) (hp : s.pack = input) (hr : HEq s.routes route)
    (old : @Site.Programs D P fin bits input.layout) (oldID : s.pack.layout.Edge ↪ Fin m)
    (newID : (s.pack.layout.subdivide (s.routes.routes δ)).Edge ↪ Fin n) (portID : P ↪ Fin np)
    (ex : Bool) (B : ℕ) (hc : @SiteCap D K P I fin _ bits a L input route (@Site.Programs.fullFields D P fin bits _ old) ex B) :
    let prior := @samePrivatePrograms D P fin bits _ _ (congrArg Pack.layout hp.symm) old
    let next := @subdividePrivatePrograms D m n np P outFin bits s.pack.layout (s.routes.routes δ) oldID newID portID
      (changePrivateInstance s.pack.layout (fin := fin) (fin' := outFin) prior)
    let actual := @samePrivatePrograms D P outFin bits _ _ (congrArg (fun q => q.pack.layout) s.realizes.symm) next
    @RecordsWithin D d P I outFin _ bits K leaf (@Site.Programs.fullFields D P outFin bits _ actual) ex
      (1040*(1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*B) := by
  obtain rfl : outFin = fin := Subsingleton.elim _ _
  subst a
  subst input
  obtain rfl := eq_of_heq hr
  rcases s with ⟨input,r,rfl⟩
  have pos := hc 1
  have shift : 1+(B-1) = B := by omega
  intro prior next actual tile
  let data := Site.Programs.fullFields old
  have geom := (r.initial_tensor_records (h := δ) data.prior data.payload).2 ex (B-1)
    (fun t => Nat.le_sub_of_add_le (by simpa only [Nat.add_comm] using hc t)) tile
  have load := privatePrograms_load_le input.layout (r.routes δ) oldID newID portID old data.prior data.payload
    (fun _ => ⟨le_rfl,le_rfl⟩) ex (fun v => productAddress d (r.physical δ v) = tile)
  rw [shift] at geom
  have scale (k : ℕ) : 1040+1040*k = 1040*(1+k) := by omega
  exact (Nat.add_le_add (by decide : 1 ≤ 1040) load).trans
    ((scale _).le.trans ((Nat.mul_le_mul_left 1040 geom).trans_eq (Nat.mul_assoc ..).symm))

universe u

variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} {t : ℕ} {ht : t<T}
    {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows)
    (c : Fin (fan S) → Admissible good t) (old : ∀ i, Site.Programs (c i).val.pack.layout)

set_option maxHeartbeats 1400000 in
/-- Each tile of the installed subdivision satisfies the full one-copy and expanded bank
cap, measured on this child's actual integral routes and native saved leaf. -/
theorem installedPrivatePrograms_full_within (ex : Bool) (B : ℕ)
    (cap : ∀ i, SiteCap (c i).val.route (old i).fullFields ex B) (i : Fin (fan S)) :
    RecordsWithin (E.view 0 ((E.run c).flat i)) (E.installedPrivatePrograms rows c old i).fullFields ex
      (1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*B) := by
  let run := E.run c
  let s := run.initialSites i
  let raw := RowTrace.sameRows (congrArg Pack.layout (run.originalPack i).symm) (c i).val.rows
  let new := raw.siteRoutes s.routes S.radius
  have hd := (S.start_level (offset S start t)).trans (levels S deep ht).2.2
  have hr := (run.originalRoutes i).trans (reindexRoutes_heq (levels S deep ht).2.2.symm (c i).val.route)
  exact full_subdivision_within (P := Port (fan S) P t) (fin := portFintype (P := P) (k := fan S) (b := t))
    (portFintype (P := Port (fan S) P t) (k := S.fanIn) (b := 0)) s (c i).val.route hd (run.originalPack i) hr (old i)
    raw.edge new.edge (rows.ports 0) ex B (cap i)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankPublicBottom
section
/-! # Bank and scalar bounds of the routed finite-field seed

The physical field directory stores one scalar gadget per fine site, followed by
the actual fine ties and padding checks. Its single box reference and grouped
equalities give the public charge independently of the field table entries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FiniteBottom

open Crossing Inherited BottomGridBank BottomReports CellAddresses GridBoxes CellSparse
open scoped Classical
open private channelVolume bound_sum from OAI.Fused.B0375x0

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable {F : Type*} [Field F] [Fintype F] (table : N.Tables F) (copies capFine cap : ℕ)
local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "inc" => incoming G v

omit [Field F] in
private theorem finiteBody_length (fit : GridBoxes.stride N cell v ≤ capFine)
    (room : Fintype.card {u : N.Site // cell u = v} + (capFine+inc) ≤ cap) :
    (scalarFactors N cell v siteID edgeID portID table ++
      wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine).length ≤ cap := by
  have padding := (GridPadding.factors_length_le pack v
    (channelAddress (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v capFine)).trans
    (channelVolume N cell position width owner channelID groupID v)
  simp only [wiring,scalarFactors,List.length_append,List.length_map,siteList_length,
    fineTies,List.length_ofFn,fineZeros,List.length_range]
  unfold GridBoxes.stride at fit ⊢
  omega

omit [Field F] in
/-- Resource bounds for an arbitrary finite-field fine table in its true birth program.
The scalar bound includes the published copy stride even when there are zero copies. -/
theorem finiteBorn_bankBounds (fit : GridBoxes.stride N cell v ≤ capFine)
    (room : Fintype.card {u : N.Site // cell u = v} + (capFine+inc) ≤ cap) :
    let s := finiteBorn N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v
      table copies capFine fit
    s.publicNodes ≤ 1036*(1+Fintype.card (BottomRepeat.Row G v)) ∧ s.expandedLoad ≤ copies*(2*cap) ∧
      s.ScalarBound (max (max 2 (max copies cap)) (max 1 s.size)) := by
  intro s
  let box := scalarFactors N cell v siteID edgeID portID table ++
    wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine
  have length := finiteBody_length N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v
    table capFine cap fit room
  have slab : capFine+inc ≤ cap := (Nat.le_add_left ..).trans room
  refine ⟨BottomRepeat.bornWith_publicNodes G channelID groupID v copies capFine (capFine+inc) box,
    BottomRepeat.bornWith_expandedLoad G channelID groupID v copies capFine (capFine+inc) box cap slab length,?_⟩
  intro a ha
  have h := BottomRepeat.bornWith_scalarBound G channelID groupID v copies capFine (capFine+inc) box le_rfl a ha
  change a.2 ≤ max 2 (max copies (max (capFine+inc) s.size)) at h
  omega

omit [Field F] in
/-- Full one-copy cost of the trivalent finite-field seed, including the stored comparison
matrix for each gadget and the resolved factor sweep of the private box. -/
theorem finiteBorn_staticNodes (fit : GridBoxes.stride N cell v ≤ capFine)
    (room : Fintype.card {u : N.Site // cell u = v} + (capFine+inc) ≤ cap)
    (degree : ∀ u, Fintype.card (FieldDirectory.Lane N u) ≤ 3) :
    (finiteBorn N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v
      table copies capFine fit).staticNodes ≤ 1036*(1+Fintype.card (BottomRepeat.Row G v))+12+810487*cap := by
  let box := scalarFactors N cell v siteID edgeID portID table ++
    wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine
  have length : box.length ≤ cap := finiteBody_length N cell position pack width owner lane aligned siteID edgeID
    portID channelID groupID v table capFine cap fit room
  have mass (f : Factor) (mem : f ∈ box) : f.staticMass ≤ 81 := by
    rcases List.mem_append.mp mem with h | h
    · obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
      simp only [scalarFactor,Factor.staticMass,scalarAddresses,FieldDirectory.rowIds,List.length_ofFn]
      have w := degree u.val
      have size := Nat.pow_le_pow_right (by decide : 0 < 2) w
      exact (Nat.mul_le_mul (Nat.succ_le_succ w) (Nat.succ_le_succ size)).trans (by decide)
    · simp only [wiring,List.mem_append,fineTies,List.mem_ofFn,fineZeros,List.mem_map,GridPadding.factors] at h
      rcases h with ((⟨k,rfl⟩|⟨k,_,rfl⟩)|⟨k,_,rfl⟩) <;> simp [compareUse,GridPadding.zeroFactor,Factor.staticMass]
  have static := (bound_sum box Factor.staticMass 81 mass).trans (Nat.mul_le_mul_left _ length)
  have sweep := (bound_sum box (fun f => 10000*f.staticMass) 810000
    (fun f h => Nat.mul_le_mul_left _ (mass f h))).trans (Nat.mul_le_mul_left _ length)
  apply BottomRepeat.bornWith_static_charge G channelID groupID v copies capFine (capFine+inc) box cap
  · rw [BottomRepeat.bornWith_storedMass]
    omega
  · rw [BottomRepeat.bornWith_boxMass]
    omega

end Packing.FiniteBottom

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Cover Crossing BorderVNP.Epoch Shortening Packing Packing.DeckGrid Packing.PhysicalEpochs
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction GridPlacement Shortening.PreparedBins
open ParseBatch ParseBatchVerifier Prewire VPVNP Inherited BottomGridBank BottomReports
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] [Fintype K] {e : PaidIdentity K D m}
    (S : SiteSchedule e) {R r t pins link inner n g d : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {len : Fin n} {state : Fin g}
    {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ns ne np : ℕ} (siteID : (W.routedFine position).Site ↪ Fin ns)
    (edgeID : (W.routedFine position).Edge ↪ Fin ne) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np)
    (table : (W.routedFine position).Tables K) (copies : ℕ)

/-- Use the routed grid's equality instance in the public incidence directories. -/
noncomputable local instance finiteSeedDeckEq {q l : ℕ} : DecidableEq (Fin q → Deck (l+2)) := Classical.decEq _

local notation "axes" => Fintype.card (Cube D)
local notation "V₀" => GridHosts.tileCount axes d
local notation "width₀" => fun _ : Fin V₀ => GridHosts.inputBlockWidth r n axes d
local notation "lane₀" => GridHosts.wiredLane G V₀ Fintype.card_pos
local notation "pack₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "degree" => Fintype.card (Direction axes)
local notation "H₀" => seedChannelWidth n r axes d
local notation "cap₀" => seedBoxCapacity n r axes d degree
local notation "fineCap" => 3*seedSiteCapacity n r axes d
local notation "channels" => Shortening.PublicCapacity.Rows.edge (groupedGridRows G axes d order position copies)
local notation "groups" => Equiv.toEmbedding (Equiv.refl (Fin V₀))

/-- The finite-field seed table on the schedule's published repeated grid. -/
noncomputable abbrev finiteSeedPack :=
  FiniteBottom.bottomPack K (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀
    (W.seedLane_aligned position) table copies

/-- Actual finite-field bottom lineages with the seed frame's channel and group row names. -/
noncomputable abbrev finiteSeedPrograms :=
  FiniteBottom.bottomPrograms K (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀
    (W.seedLane_aligned position) siteID edgeID portID channels groups table copies fineCap (W.seed_stride_le position)

local notation "pr" => finiteSeedPrograms W position siteID edgeID portID table copies
local notation "bottom" => finiteSeedPack W position table copies

set_option maxHeartbeats 1200000 in
/-- Both tile caps and the scalar invariant at the actual finite-field bottom. Each
physical tile uses the full cell's width and exactly the visits of its own repeated box. -/
theorem finiteSeedPrograms_bounds :
    let route := seedRoutes S G d order position copies (Pack.table bottom)
    SiteCap route (Site.Programs.bankFields pr) false (seedPublicBase degree) ∧
    SiteCap route (Site.Programs.bankFields pr) true
      (seedPublicBase degree + copies*(2*cap₀+(2*degree+1)*H₀)) ∧
    ∀ v, (pr v).program.ScalarBound (max (max 2 (max copies cap₀)) (max 1 (pr v).program.size)) := by
  intro route
  have metric (v) := FiniteBottom.finiteBorn_bankBounds (W.routedFine position) (cell position W.route) position pack₀
    width₀ order lane₀ (W.seedLane_aligned position) siteID edgeID portID channels groups v table copies fineCap cap₀
    (W.seed_stride_le position v) (show _ ≤ cap₀ from by
      change Fintype.card {u : (W.routedFine position).Site // cell position W.route u = v} +
        (fineCap + incoming (W.seedGrouped position) v) ≤ cap₀
      have h := W.seedBorn_room position v
      unfold bottomStride at h
      omega)
  let coord := GridShape.coordinate (d := d+1) (factorEnum D).symm
  have test (tile) : (fun v => reduceMove (d+1) (route.origin v) = tile) = (fun v => v = coord.symm tile) := by
    funext v
    have origin : reduceMove (d+1) (route.origin v) = coord v :=
      seed_origin S G d order position copies (Pack.table bottom) v
    exact (congrArg (· = tile) origin).trans (propext coord.eq_symm_apply.symm)
  have cells (v) :
      (pr v).program.publicNodes ≤ 1036*(2*degree+2) ∧ (pr v).program.expandedLoad ≤ copies*(2*cap₀) := by
    have card : Fintype.card (BottomRepeat.Row (W.seedGrouped position) v) ≤ 2*degree+1 :=
      seed_row_count G axes d order position copies v
    have row : 1+Fintype.card (BottomRepeat.Row (W.seedGrouped position) v) ≤ 2*degree+2 := by omega
    exact ⟨(metric v).1.trans (Nat.mul_le_mul_left _ row),(metric v).2.1⟩
  refine ⟨?_,?_,fun v => (metric v).2.2⟩
  · intro tile
    rw [test tile]
    change 1 + localRecords (seedBundle G axes d order position copies) false
      (Site.Programs.bankFields pr).prior (Site.Programs.bankFields pr).payload (fun v => v = coord.symm tile) ≤ _
    refine (congrArg (1+·) (seed_localRecords G axes d order position copies false
      (Site.Programs.bankFields pr).prior (Site.Programs.bankFields pr).payload (coord.symm tile))).le.trans ?_
    have pub := (cells (coord.symm tile)).1
    simp only [Site.Programs.bankFields,Subdivision.publicProgramData,boxCost,recordCost,Bool.false_eq_true,ite_false,seedPublicBase]
    omega
  · intro tile
    rw [test tile]
    change 1 + localRecords (seedBundle G axes d order position copies) true
      (Site.Programs.bankFields pr).prior (Site.Programs.bankFields pr).payload (fun v => v = coord.symm tile) ≤ _
    refine (congrArg (1+·) (seed_localRecords G axes d order position copies true
      (Site.Programs.bankFields pr).prior (Site.Programs.bankFields pr).payload (coord.symm tile))).le.trans ?_
    obtain ⟨pub,work⟩ := cells (coord.symm tile)
    have input := Nat.mul_le_mul_left copies (seed_capacity_le n r axes d).1
    simp only [Site.Programs.bankFields,Subdivision.publicProgramData,boxCost,recordCost,ite_true,seedPublicBase]
    nlinarith only [pub,work,input]

open private seedDegree from OAI.Fused.W0026b

set_option maxHeartbeats 1200000 in
/-- The complete one-copy directory and all private repeated visits fit the published expanded
base budget on the same native finite-field grid, for either choice of record mode. -/
theorem finiteSeedPrograms_full_within (ex : Bool) (dB : ℕ) :
    let route := seedRoutes S G d order position copies (Pack.table bottom)
    SiteCap route (Site.Programs.fullFields pr) ex (baseMass degree cap₀ H₀ copies dB) := by
  intro route tile
  let coord := GridShape.coordinate (d := d+1) (factorEnum D).symm
  let v := coord.symm tile
  have address (u) : reduceMove (d+1) (route.origin u) = coord u :=
    seed_origin S G d order position copies (Pack.table bottom) u
  have test : (fun u => reduceMove (d+1) (route.origin u) = tile) = (fun u => u = v) := by
    funext u
    exact (congrArg (· = tile) (address u)).trans (propext coord.eq_symm_apply.symm)
  have room : Fintype.card {u : (W.routedFine position).Site // cell position W.route u = v} +
      (fineCap + incoming (W.seedGrouped position) v) ≤ cap₀ := by
    have h := W.seedBorn_room position v
    unfold bottomStride at h
    omega
  have h := FiniteBottom.finiteBorn_staticNodes (W.routedFine position) (cell position W.route) position pack₀
    width₀ order lane₀ (W.seedLane_aligned position) siteID edgeID portID channels groups v table copies fineCap cap₀
    (W.seed_stride_le position v) room (seedDegree W position)
  have card : Fintype.card (BottomRepeat.Row (W.seedGrouped position) v) ≤ 2*degree+1 :=
    seed_row_count G axes d order position copies v
  have static : (pr v).program.staticNodes ≤ 1036*(2*degree+2)+12+810487*cap₀ :=
    h.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 1036
      (show 1+Fintype.card (BottomRepeat.Row (W.seedGrouped position) v) ≤ 2*degree+2 by omega)) 12) _)
  have work : (pr v).program.expandedLoad ≤ copies*(2*cap₀) :=
    (FiniteBottom.finiteBorn_bankBounds (W.routedFine position) (cell position W.route) position pack₀
      width₀ order lane₀ (W.seedLane_aligned position) siteID edgeID portID channels groups v table copies fineCap cap₀
      (W.seed_stride_le position v) room).2.1
  rw [test]
  refine (congrArg (1+·) (seed_localRecords G axes d order position copies ex
    (Site.Programs.fullFields pr).prior (Site.Programs.fullFields pr).payload v)).le.trans ?_
  have input := Nat.mul_le_mul_left copies (seed_capacity_le n r axes d).1
  cases ex with
  | false =>
    simp only [Site.Programs.fullFields,boxCost,recordCost,Bool.false_eq_true,ite_false,Nat.add_zero,baseMass,seedPublicBase]
    omega
  | true =>
    simp only [Site.Programs.fullFields,boxCost,recordCost,ite_true,baseMass,seedPublicBase]
    nlinarith only [static,work,input]

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankFiniteSeedState
section
/-! # Initial bank caps on the saved seed state of the outer program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Cover Crossing BorderVNP.Epoch Shortening Packing Packing.DeckGrid Packing.PhysicalEpochs
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction GridPlacement Shortening.PreparedBins
open ParseBatch ParseBatchVerifier Prewire VPVNP Inherited BottomGridBank BottomReports
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] [Fintype K] {e : PaidIdentity K D m}
    (S : SiteSchedule e) {R r t pins link inner n g d : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {len : Fin n} {state : Fin g}
    {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ns ne np : ℕ} (siteID : (W.routedFine position).Site ↪ Fin ns)
    (edgeID : (W.routedFine position).Edge ↪ Fin ne) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np)
    (table : (W.routedFine position).Tables K) (copies : ℕ)

local notation "axes" => Fintype.card (Cube D)
local notation "V₀" => GridHosts.tileCount axes d
local notation "degree" => Fintype.card (Direction axes)
local notation "H₀" => seedChannelWidth n r axes d
local notation "cap₀" => seedBoxCapacity n r axes d degree
local notation "pr" => finiteSeedPrograms W position siteID edgeID portID table copies
local notation "bottom" => finiteSeedPack W position table copies

open BorderVNP.Epoch.Round
attribute [local instance] portFintype

variable {w : ℕ} (words : Pins S (d+1) (SelectedSchedule.boundary S (d+1)) w 0 → Bool)
local notation "state₀" => seedState S G d order position copies (Pack.table bottom) words

/-- Present the finite-field bottom programs on the actual normalized seed state,
whose layer-zero port enumeration is the one consumed by the outer machine. -/
noncomputable abbrev finiteSeedStatePrograms : Site.Programs ((state₀).pack.layout) :=
  changePrivateInstance _ pr

private theorem siteCap_instance {D lev : ℕ} {P I K : Type} [Fintype I]
    {bits : P → ℕ} {L : ℝ} {p : Pack D P bits K} (r : SiteRoutes p I lev L)
    {f g : Fintype P} (old : @Site.Programs D P f bits p.layout) (full ex : Bool) (B : ℕ)
    (h : @SiteCap D K P I f _ bits lev L p r
      (if full then @Site.Programs.fullFields D P f bits _ old else @Site.Programs.bankFields D P f bits _ old) ex B) :
    let next := changePrivateInstance (fin := f) (fin' := g) p.layout old
    @SiteCap D K P I g _ bits lev L p r
      (if full then @Site.Programs.fullFields D P g bits _ next else @Site.Programs.bankFields D P g bits _ next) ex B := by
  obtain rfl : f = g := Subsingleton.elim _ _
  cases full <;> exact h

set_option maxHeartbeats 1200000 in
/-- The public count, the full stored-and-expanded count and the scalar bound of the actual
seed lineage hold in the port enumeration consumed by the outer program at level zero. -/
theorem finiteSeedStatePrograms_bounds (dB : ℕ) :
    let programs := finiteSeedStatePrograms S W position siteID edgeID portID table copies words
    SiteCap (state₀).route programs.bankFields false (seedPublicBase degree) ∧
    (∀ ex, SiteCap (state₀).route programs.fullFields ex (baseMass degree cap₀ H₀ copies dB)) ∧
    ∀ v, (programs v).program.ScalarBound (max (max 2 (max copies cap₀)) (max 1 (programs v).program.size)) := by
  intro programs
  let route := seedRoutes S G d order position copies (Pack.table bottom)
  let outer := portFintype (P := Fin V₀) (k := fan S) (b := 0)
  obtain ⟨pub,_,scalar⟩ := finiteSeedPrograms_bounds S W position siteID edgeID portID table copies
  refine ⟨?_,?_,scalar⟩
  · have cap := siteCap_instance (f := Fin.fintype V₀) (g := outer) route pr false false (seedPublicBase degree) pub
    exact cap
  · intro ex
    have cap := siteCap_instance (f := Fin.fintype V₀) (g := outer) route pr true ex (baseMass degree cap₀ H₀ copies dB)
      (finiteSeedPrograms_full_within S W position siteID edgeID portID table copies ex dB)
    exact cap

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankInnerPublicCaps
section
/-! # Actual private programs and both tile budgets at each selected inner stage -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited InheritedBank Epoch.Round
open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 1500000

variable {D m k b : ℕ} [NeZero D] {I P K : Type} [Fintype P] [Fintype I] [Field K] {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

/-- Both numerical caps hold for the actual stored programs at each inner depth
and on the original selected summand. -/
theorem replayPrivatePrograms_bankWithin (C : Fin b → ℕ) (cert : ∀ i c, (F.stage i c).RecordFactor e (C i))
    (ex : Bool) (T : ℕ) (hT : 0<T) (n : ℕ) (hn : n≤b) (flat : Fin (k^n) → A 0)
    (pr : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (old : ∀ i, RecordsWithin (view 0 (flat i)) (pr i).bankFields ex T) (q : F.FlatHist n hn flat) :
    let nested := nestedPrivatePrograms (fun x => (view 0 x).pack) n flat pr
    let current := F.replayPrivatePrograms store rows number n hn (leavesEquiv k _ n flat) nested q
    RecordsWithin (F.flatPack n hn flat q) current.bankFields ex ((1+∑ i, loadMultiplier e*C i*k)^n*T) := by
  intro nested current tile
  let data := fun i => (pr i).bankFields
  let saved := F.flatPack n hn flat q
  let fields := F.replayBankRecords store n hn flat data q
  have pub := F.replayPrivatePrograms_public_le store rows number n hn flat data pr (fun _ _ => le_rfl) q
  have pay := F.replayPrivatePrograms_expanded_le store rows number n hn flat data pr (fun _ _ => le_rfl) q
  have loaded := bankRecords_le saved.pack.layout current fields ex (fun v => ⟨pub v,pay v⟩)
    (fun v => Epoch.productTileName (depth n) (saved.site v) = tile)
  exact (Nat.add_le_add_left loaded 1).trans (F.replayBankRecords_bound store C cert ex T hT n hn flat data old q tile)

end PackedHistoryCircuit.Normalized.Program

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
  InheritedBank PhysicalEpochs
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000

universe u

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ} {e : PaidIdentity K D m}
    {S : SiteSchedule e} {start T : ℕ} {shape : ℕ → PublicCapacity.Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {good : ∀ t, State S start P bits shape W t → Prop} {deep : S.floor+1+S.drop*T ≤ start}
    {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ i, Fintype (V i)] {w : ℕ → ℕ} (E : Epoch.{u} deep ht good V w)
    (rows : E.F.SiteRows) (number : e.Entry → ℕ) (c : Fin (fan S) → Admissible good t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout)

/-- Actual private banks on an inner subhistory whose leaf occurrences are the
given original subdivided inputs of the outer epoch. -/
noncomputable def partialPrivatePrograms (n : ℕ) (hn : n≤S.rounds) (pick : Fin (S.fanIn^n) → Fin (fan S))
    (q : E.F.FlatHist n hn ((E.run c).flat ∘ pick)) :
    Site.Programs (E.F.flatPack n hn ((E.run c).flat ∘ pick) q).pack.layout :=
  let flat := (E.run c).flat ∘ pick
  let leaf := fun i => E.installedPrivatePrograms rows c old (pick i)
  let nested := nestedPrivatePrograms (fun x => (E.view 0 x).pack) n flat leaf
  E.F.replayPrivatePrograms E.saveNames rows number n hn (leavesEquiv S.fanIn _ n flat) nested q

/-- The attained intermediate programs fit the original child tile cap, times
the actual initial subdivision and one fixed bank factor per selected inner stage. -/
theorem partialPrivatePrograms_bankWithin (ex : Bool) (B : ℕ)
    (cap : ∀ i, SiteCap (c i).val.route (old i).bankFields ex B)
    (n : ℕ) (hn : n≤S.rounds) (pick : Fin (S.fanIn^n) → Fin (fan S)) (q : E.F.FlatHist n hn ((E.run c).flat ∘ pick)) :
    RecordsWithin (E.F.flatPack n hn ((E.run c).flat ∘ pick) q) (E.partialPrivatePrograms rows number c old n hn pick q).bankFields ex
      ((1+∑ i, loadMultiplier e*(S.source.pattern i).record*S.fanIn)^n*
        (1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*B)) := by
  have fanPos : 0 < fan S := pow_pos S.positiveFanIn _
  have hb : 0 < B := (Nat.add_pos_left (by decide : 0<1) _).trans_le (cap ⟨0,fanPos⟩ 1)
  exact E.F.replayPrivatePrograms_bankWithin E.saveNames rows number (fun i => (S.source.pattern i).record) E.records
    ex _ (by positivity) n hn ((E.run c).flat ∘ pick) (fun i => E.installedPrivatePrograms rows c old (pick i))
    (fun i => E.installedPrivatePrograms_bank_within rows c old ex B cap (pick i)) q

end PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFinalTieFrozen
section
/-! # Complete final binding sections on the actual sparse site IDs

The final binding rectangle includes every true cable or port row, including width
zero. A batched key lookup translates the physical site's directory code to its
stable site ID. The fields already use the final owning cell's absolute addresses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical Shortening.PublicCapacity
open FrozenTape Subdivision VPVNP.VerifierNetwork ParseBatchSort
open scoped Classical

variable {s : Shape} {np C d k w : ℕ} {σ : Type*} [Fintype σ]
variable (F : CellAddressCircuit.Fields s.sites s.edges np C d k w σ) (work : Fin s.sites → Fin w → σ)
variable (occupied : Fin s.edges → σ) (portUsed : Fin np → Bool) (one : 1 < 2^w)

/-- The same stable rectangular row order used in the final native geometry template. -/
def tieSchema (m np w : ℕ) := NineWords.schema (staticRows m np) w

/-- The uniform numeric emitter of absolute binding records. -/
noncomputable def numeric :=
  Classical.choose (Layer.emit d w (inputs F work occupied portUsed))

local notation3 "f" => numeric F work occupied portUsed

/-- Wiring all numeric outputs into an immutable nine-field tape. -/
noncomputable def codeTape := NineWords.adapt (f)

/-- The ordinal site code fits the width already allocated for the injective public codebook. -/
def ordinalCode : Fin s.sites ↪ Fin (2^d) :=
  Fin.castLEEmb (by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ F.sites.injective)

/-- Restore the actual sparse site ID in every active row, including IDs with leading zeros. -/
noncomputable def indexTape :=
  (FrozenTape.rekey F.sites (ordinalCode F)).subst (codeTape F work occupied portUsed)

private theorem numeric_flag (x : σ → Bool) (r : Row s.edges np) :
    (f).eval x (r,.inl ()) = true ↔ enabled F occupied portUsed x r = true := by
  rw [numeric,(Classical.choose_spec (Layer.emit d w (inputs F work occupied portUsed))).2.1 x r,input_flag]
  rcases r with ⟨i,side⟩ | p <;> simp [enabled]

private theorem numeric_owner (x : σ → Bool) (r : Row s.edges np) :
    value (fun j => (f).eval x (r,.inr (.inl j))) = FinalTies.owner F x r := by
  simp only [numeric,(Classical.choose_spec (Layer.emit d w (inputs F work occupied portUsed))).2.2.1]
  exact input_owner F work occupied portUsed x r

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (rows : Rows s N) (ports : P ↪ Fin np) (cell : N.Site → Fin C) (state : N.Site → Site)
variable {x : σ → Bool} (rep : Represents N cell (fun u => (state u).size) rows.site rows.edge ports F x)
variable (fit : ∀ c, guessedSize N cell c+siteSize N cell c (fun u => (state u).size)+suppliedSize N cell c < 2^w)
variable (size : ∀ v, (state v).incoming = incoming N v)
variable (hw : ∀ v, value (x ∘ work (rows.site v)) = (state v).work)
variable (used : ∀ i, x (occupied i) = true ↔ i ∈ Set.range rows.edge)
variable (live : ∀ i, portUsed i = true ↔ i ∈ Set.range ports)
local notation3 "ties" => fun v => Placement.ties N cell (cell v) rows.site rows.edge ports state ⟨v,rfl⟩

include one rep fit size hw used live in
/-- Physical key fields and nine numeric words realize all of the true final bindings,
in stable cable-then-port order. Every enabled row names an attained real site. -/
theorem codeTape_section :
    (tieSchema s.edges np w).Section ((codeTape F work occupied portUsed).eval x)
      ((rows.site.trans F.sites).trans Fin.valEmbedding) ties := by
  let key := fun v => (F.sites (rows.site v)).val
  have data := Views.EndpointData.of_rep N F rows.site rows.edge ports rep
  constructor
  · intro t _ alive
    simp only [codeTape,NineWords.adapt,Frame.select_eval,NineWords.pin] at alive
    obtain ⟨v,r,rfl⟩ := (enabled_iff F occupied portUsed rows ports data used live t).mp
      ((numeric_flag F work occupied portUsed x t).mp alive)
    refine ⟨v,?_⟩
    simp only [FrozenTape.owner,codeTape,NineWords.adapt,Frame.select_eval,NineWords.pin,numeric_owner]
    exact incidence_owner F rows ports data v r
  · intro v
    rw [tieSchema,codeTape,NineWords.atSite]
    let keep := fun r => (f).eval x (r,.inl ()) && decide
      (value (fun j => (f).eval x (r,.inr (.inl j))) = key v)
    have correct (r) : keep r = true ↔ ∃ a, Gates.nameOld rows ports v a = r := by
      simp only [keep,Bool.and_eq_true,decide_eq_true_eq,numeric_flag,numeric_owner]
      simpa only [atKey,Bool.and_eq_true,decide_eq_true_eq,key] using atKey_iff F occupied portUsed rows ports data used live v r
    change ((staticRows s.edges np).filter keep).map _ = _
    rw [selected_names rows ports v keep correct]
    simp only [Placement.ties,List.map_map]
    apply List.map_congr_left
    intro r _
    have room := address_room rows ports cell state F work occupied portUsed rep fit size hw v r
    have cmd := command_eq rows ports cell state F work occupied portUsed rep fit size hw v r
    exact ((Classical.choose_spec (Layer.emit d w (inputs F work occupied portUsed))).2.2.2
      x (Gates.nameOld rows ports v r) one room.1 room.2).trans (congrArg marked cmd)


include one rep fit size hw used live in
/-- The final template can read the complete owner and absolute-binding image directly
by the site's ordinary sparse ID, independently of its source codebook. -/
theorem indexTape_section :
    (tieSchema s.edges np w).Section ((indexTape F work occupied portUsed).eval x)
      (rows.site.trans Fin.valEmbedding) ties := by
  let S := tieSchema s.edges np w
  let old := codeTape F work occupied portUsed
  have physical := codeTape_section F work occupied portUsed one N rows ports cell state rep fit size hw used live
  have prior : S.Block (old.eval x) (fun v => (F.sites (rows.site v)).val) (fun v => (ties v).map marked) := physical
  have transferred := prior.rekey S F.sites (ordinalCode F)
  let tr := FrozenTape.rekey (R:=Row s.edges np) (B:=Row s.edges np × Fin 9 × Fin w) F.sites (ordinalCode F)
  have ev : (tr.subst old).eval x = tr.eval (old.eval x) := funext fun i => Frame.subst_eval _ _ _ _
  change S.Section ((tr.subst old).eval x) _ _
  rw [ev]
  exact transferred

/-- The complete index tape charges only the physical tie encoder and one batched
lookup of the sparse original site IDs. -/
theorem indexTape_size :
    (indexTape F work occupied portUsed).size ≤
      (inputs F work occupied portUsed).size + 1 + (2*s.edges+np)*(4500*(w+1)^2) +
        FrozenTape.lookupCost s.sites (Fintype.card (Row s.edges np)) d d := by
  have emitCost := (Classical.choose_spec (Layer.emit d w (inputs F work occupied portUsed))).1
  have lookup := FrozenTape.rekey_size (R:=Row s.edges np) (B:=Row s.edges np × Fin 9 × Fin w) F.sites (ordinalCode F)
  simp only [indexTape,Frame.subst_size,codeTape,NineWords.adapt_size,numeric]
  exact Nat.add_le_add (by simpa only [Row,Gates.Old,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,Nat.mul_comm s.edges 2] using emitCost) lookup

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenSchemaLeaves
section
/-! # Enumerated rows and tagged scalar arities of the actual public schemas -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing CellSparse Shortening.StaticRows BankJoint
open private columns from OAI.Fused.W0023
open private siteList siteRows from OAI.Fused.B0378x0
open scoped Classical

/-- The count of stored rows in a complete site-major rectangle agrees with its dependent
sum of actual row counts, independently of the enumeration of sites. -/
private theorem flatLength {V R : Type*} [Fintype V] (f : V → List R) :
    ((List.ofFn (Fintype.equivFin V).symm).flatMap f).length = ∑ v, (f v).length := by
  simp only [List.length_flatMap,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  exact (Fintype.equivFin V).symm.sum_comp (fun v => (f v).length)

variable {V : Type} [Fintype V] (rs : V → List Record) (holes w : ℕ)

/-- The bottom tape enumerates all true birth rows and all reserved holes exactly once. -/
theorem bottom_length : (Bottom.schema rs holes w).rows.length = Fintype.card (Bottom.Row rs holes) := by
  rw [Bottom.card_rows]
  simp only [Bottom.schema,List.length_append,List.length_map,List.length_finRange,siteList]
  rw [flatLength]
  change (∑ v, ((List.finRange (rs v).length).map fun i => (Sum.inl ⟨v,i⟩ : Bottom.Row rs holes)).length)+holes = _
  simp only [List.length_map,List.length_finRange]

/-- A hole has no fields. On true bottom rows the tag arity equals the marked record arity. -/
theorem bottom_tags (cap : ℕ) (bound : ∀ v, ∀ r ∈ rs v, (marked r).length ≤ cap) :
    ∀ r, ((Bottom.schema rs holes w).tags r).length ≤ cap := by
  rintro (⟨v,i⟩|i)
  · simpa only [Bottom.schema,Bottom.fields,List.length_map] using bound v _ (List.getElem_mem i.isLt)
  · simp [Bottom.schema,Bottom.fields]

private theorem flatSum {V R : Type*} (L : List V) (rows : V → List R) (weight : R → ℕ) :
    ((L.flatMap rows).map weight).sum = (L.map fun v => ((rows v).map weight).sum).sum := by
  induction L with
  | nil => rfl
  | cons v L ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

/-- The counted bottom tags are exactly the scalar fields of the true and reserved rows.
Consequently multiplying this count by the stored word width gives the payload bit count. -/
theorem bottom_tagWords :
    CellPacketGeometry.History.tagWords (Bottom.schema rs holes w) =
      ∑ r : Bottom.Row rs holes, (Bottom.fields rs holes r).length := by
  let weight (r : Bottom.Row rs holes) := (Bottom.fields rs holes r).length
  have one (v : V) : ((siteRows rs holes v).map weight).sum =
      ∑ i : Fin (rs v).length, weight (.inl ⟨v,i⟩) := by
    change (((List.finRange (rs v).length).map fun i => (Sum.inl ⟨v,i⟩ : Bottom.Row rs holes)).map weight).sum = _
    rw [←List.ofFn_eq_map,List.map_ofFn,List.sum_ofFn]
    rfl
  change ((((siteList (V := V)).flatMap (siteRows rs holes) ++ (List.finRange holes).map Sum.inr).map
    (fun r => ((Bottom.fields rs holes r).map Prod.fst).length)).sum) = _
  simp only [List.length_map,List.map_append,List.sum_append,Fintype.sum_sum_type,Fintype.sum_sigma]
  change (((siteList (V := V)).flatMap (siteRows rs holes)).map weight).sum +
    (((List.finRange holes).map Sum.inr).map weight).sum = _
  rw [flatSum,siteList,List.map_ofFn,List.sum_ofFn,List.map_map,←List.ofFn_eq_map,List.sum_ofFn]
  apply congrArg₂ Nat.add
  · simp only [Function.comp_def,one]
    exact (Fintype.equivFin V).symm.sum_comp (fun v => ∑ i : Fin (rs v).length, weight (.inl ⟨v,i⟩))
  · rfl

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)

/-- The fixed template bounds every tagged seed row, even when scalar data depend on the profile. -/
noncomputable def birthTagBound := ∑ v : TemplateSite e, ∑ i : Fin (rows e first v).length,
  (markedCode (rows e first v)[i]).length

/-- Birth row count is linear in the number of seeds, including zero multiplicities. -/
theorem birth_length (S : Type*) [Fintype S] :
    (Birth.schema e first S w).rows.length = Fintype.card (Birth.Row e first S) := by
  simp only [Birth.schema,Birth.rowList,flatLength,List.length_ofFn,Birth.Row,Fintype.card_sigma,Fintype.card_fin]

/-- Every immutable birth row has at most the fixed seed-template tag bound. -/
theorem birth_tags (S : Type*) [Fintype S] (r : Birth.Row e first S) :
    ((Birth.schema e first S w).tags r).length ≤ birthTagBound e first := by
  let cost (v : TemplateSite e) (i : Fin (rows e first v).length) := (markedCode (rows e first v)[i]).length
  change ((markedCode (Birth.code e first S r)).map Prod.fst).length ≤ _
  rw [List.length_map]
  exact (Finset.single_le_sum (f := cost r.1.2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r.2)).trans
    (Finset.single_le_sum (f := fun v => ∑ i, cost v i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r.1.2))

/-- The whole immutable seed schema stores at most one tag per emitted main-packet word.
The packet also reserves one count word at each seed site. -/
theorem birth_tagWords_le (S : Type) [Fintype S] :
    CellPacketGeometry.History.tagWords (Birth.schema e first S w) ≤ Fintype.card S*Fintype.card (Output e first) := by
  let words (z : S × TemplateSite e) := (BankPacket.tape (rows e first z.2)).length
  let weight (r : Birth.Row e first S) := (Birth.fieldTags e first S r).length
  let part (z : S × TemplateSite e) := List.ofFn (fun i : Fin (rows e first z.2).length => (⟨z,i⟩ : Birth.Row e first S))
  have localBound (z) : ((part z).map weight).sum ≤ words z := by
    simp only [part,List.map_ofFn,List.sum_ofFn,Function.comp_def,weight,columns,Birth.code]
    simp only [words,BankPacket.tape,List.length_cons,List.length_flatMap]
    rw [←List.ofFn_getElem_eq_map, List.sum_ofFn]
    exact Nat.le_succ _
  change (((List.ofFn (Fintype.equivFin (S × TemplateSite e)).symm).flatMap part).map weight).sum ≤ _
  rw [flatSum,List.map_ofFn,List.sum_ofFn]
  apply (Finset.sum_le_sum (fun i _ => localBound ((Fintype.equivFin (S × TemplateSite e)).symm i))).trans_eq
  rw [(Fintype.equivFin (S × TemplateSite e)).symm.sum_comp words]
  simp only [words,Output,Fintype.card_sigma,Fintype.card_fin,Fintype.sum_prod_type,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,Nat.cast_id]

/-- All fixed endpoint, port and relay slots of the subdivision contribute one nine-field row. -/
theorem subdivision_length (m np extra : ℕ) :
    (Subdivision.Gates.tapeSchema m np extra w).rows.length = Fintype.card (Subdivision.Gates.Row m np extra) := by
  simp [Subdivision.Gates.tapeSchema,NineWords.schema,Subdivision.Gates.Row,Subdivision.Gates.Old]

/-- All old cable-band and port candidates occur in the retained-row writer. -/
theorem layer_length (m D np : ℕ) :
    (LayerRows.schema m D np w).rows.length = Fintype.card (Layer.Row m D np) := by
  simp [LayerRows.schema,NineWords.schema,LayerRows.rectangle]

/-- The terminal writer's source list enumerates all cable-direction-orientation slots. -/
theorem hook_length (m D : ℕ) :
    (HookTape.schema m D w).rows.length = Fintype.card (InheritedHook.Row m D) := by
  simp [HookTape.schema,HookTape.rows,InheritedHook.Row]

/-- The final binding tape reserves both cable ends and one row per exterior port. -/
theorem final_length (m np : ℕ) :
    (FinalTies.tieSchema m np w).rows.length = 2*m+np := by
  simp [FinalTies.tieSchema,NineWords.schema,FinalTies.staticRows,Nat.mul_comm]

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenSchemaLocalCost
section
/-! # Local roster, scalar-tag and payload capacities of each concrete immutable block -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing CellSparse CellPacketGeometry.History Shortening.PublicCapacity Shortening.StaticRows
open PackedHistoryCircuit.Normalized
open scoped Classical

private theorem constant_sum {A : Type*} (L : List A) (c : ℕ) :
    (L.map fun _ => c).sum = L.length*c := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.add_mul,Nat.one_mul]; omega

private theorem nine_words {R : Type} (rs : List R) (w : ℕ) :
    tagWords (NineWords.schema rs w) = rs.length*9 := by
  simp only [tagWords,NineWords.schema,List.length_ofFn,constant_sum]

private theorem hook_words (old D w : ℕ) :
    tagWords (HookTape.schema old D w) = Fintype.card (InheritedHook.Row old D)*9 := by
  change ((HookTape.rows old D).map fun _ => 9).sum = _
  rw [constant_sum]
  exact congrArg (· * 9) (hook_length w old D)

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- For each measurement, the actual retained, seed-main and hook block has linear
sparse volume. Only its bit-level payload introduces a factor equal to the word width. -/
theorem fresh_measure_le (M : Measure) (old : Shape) (np n w : ℕ) (A : Type) [Fintype A]
    (ports : np ≤ old.sites) (arity : Fintype.card A = n) :
    M.count (freshFormat e A old.edges np w) ≤
      roundSlots e (0,false)*physicalRows (old.sew e n)*(w+1) := by
  let cap := roundSlots e (0,false)*physicalRows (old.sew e n)
  have hr := (round_cards e (0,false) old np w n A ports arity).1
  have ht := (round_cards e (0,false) old np 1 n A ports arity).2
  have hb := (round_cards e (0,false) old np w n A ports arity).2
  have upper : cap ≤ cap*(w+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  change _ ≤ cap*(w+1)
  cases M with
  | slots =>
    exact hr.trans upper
  | payload =>
    exact hb.trans (Nat.mul_le_mul_left cap (Nat.le_succ w))
  | rows =>
    change (((LayerRows.schema old.edges D np w).append
      ((Birth.schema e (0,false) A w).append (HookTape.schema old.edges D w))).rows.length) ≤ _
    rw [Schema.append_length,Schema.append_length,layer_length,birth_length,hook_length]
    apply le_trans _ upper
    simpa only [RoundRows,Fintype.card_sum] using hr
  | words =>
    change tagWords ((LayerRows.schema old.edges D np w).append
      ((Birth.schema e (0,false) A w).append (HookTape.schema old.edges D w))) ≤ _
    rw [Schema.append_words,Schema.append_words,hook_words]
    have oldWords : tagWords (LayerRows.schema old.edges D np w) = Fintype.card (Layer.Row old.edges D np)*9 :=
      (nine_words _ w).trans (congrArg (· * 9) (layer_length w old.edges D np))
    rw [oldWords]
    apply (Nat.add_le_add_left (Nat.add_le_add_right (birth_tagWords_le w e (0,false) A) _) _).trans
    apply le_trans _ upper
    simpa only [RoundData,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Nat.mul_one,cap] using ht

/-- The actual subdivision emits nine tagged words per reserved endpoint, port or relay.
All four measurements are bounded by the resulting physical site and edge count. -/
theorem subdivision_measure_le (M : Measure) (s : Shape) (np extra w : ℕ) (ports : np ≤ s.sites) :
    M.count (Format.subdivision s.edges np extra w) ≤ 18*physicalRows (s.subdivide extra)*(w+1) := by
  let r := Fintype.card (Subdivision.Gates.Row s.edges np extra)
  let cap := physicalRows (s.subdivide extra)
  have h : r ≤ 2*cap := subdivision_card s np extra ports
  have words : r*9 ≤ 18*cap := (Nat.mul_le_mul_right 9 h).trans_eq (by ring)
  have upper : 18*cap ≤ 18*cap*(w+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  change _ ≤ 18*cap*(w+1)
  cases M with
  | slots => exact h.trans ((by omega : 2*cap ≤ 18*cap).trans upper)
  | rows => exact (subdivision_length w s.edges np extra).le.trans (h.trans ((by omega : 2*cap ≤ 18*cap).trans upper))
  | words =>
    have H : tagWords (Subdivision.Gates.tapeSchema s.edges np extra w) = r*9 :=
      (nine_words _ w).trans (congrArg (· * 9) (subdivision_length w s.edges np extra))
    exact H.le.trans (words.trans upper)
  | payload =>
    change Fintype.card (Subdivision.Gates.Row s.edges np extra × Fin 9 × Fin w) ≤ _
    simp only [Fintype.card_prod,Fintype.card_fin,←Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ words).trans (Nat.mul_le_mul_left _ (Nat.le_succ w))

namespace Seed

open Cover DeckGrid Diagonal.ExternalSew

variable {q depth qe qa : ℕ} (n r : ℕ)
variable (order : Fin (GridHosts.tileCount q depth) ≃ (Fin q → Deck (depth+2)))
variable (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe) (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa)
variable (copies holes w H : ℕ)
local notation3 "rs" => Seed.rows n r order position channels groups copies
local notation3 "V" => GridHosts.tileCount q depth
local notation3 "rate" => 2+2*Fintype.card (Direction q)

omit [NeZero D] in
/-- Each of the four base measurements comes from the actual routed seed tape. Only the
explicitly reserved holes add to the row count; they contain no scalar payload. -/
theorem bottom_measure_le (M : Measure) (vacant : holes ≤ H*V) :
    M.count (Format.bottom rs holes w) ≤ (9*(rate)+H)*(w+1)*V := by
  have row := row_slots n r order position channels groups copies holes
  have bits := payload_slots n r order position channels groups copies holes w
  have scalars := payload_slots n r order position channels groups copies holes 1
  have capacity : V*(rate)+holes ≤ (9*(rate)+H)*V := by
    nlinarith only [vacant,Nat.zero_le (V*(rate))]
  have full : (9*(rate)+H)*V ≤ (9*(rate)+H)*(w+1)*V :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  cases M with
  | slots => exact row.trans (capacity.trans full)
  | rows => exact (bottom_length rs holes w).le.trans (row.trans (capacity.trans full))
  | words =>
    change tagWords (Bottom.schema rs holes w) ≤ _
    rw [bottom_tagWords]
    rw [Bottom.card_payload,Nat.mul_one] at scalars
    apply scalars.trans
    nlinarith only [full,Nat.zero_le (H*V)]
  | payload =>
    apply bits.trans
    nlinarith only [Nat.zero_le (H*V),Nat.zero_le (H*w*V),Nat.zero_le ((rate)*V)]

end Seed

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFinalTieTerminal
section
/-! # Uniform final binding tape on the original terminal output pins

The shared field frame supplies the complete final site and cable geometry,
including work extents. Recovery and all sparse commands run before the
specific accepted history is chosen. On the terminal ordinal codebook the
native frozen rows already carry the sparse site IDs expected by the packet
template.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening.PublicCapacity CellAddresses CellAddressCircuit CellAddressPhysical
open ParseBatchSort VPVNP.VerifierNetwork FrozenTape

variable {s : Shape} {np C d k w : ℕ} {σ : Type*} [Fintype σ]
    (F : Fields s.sites s.edges np C d k w σ)
    (occupied : Fin s.edges → σ) (portUsed : Fin np → Bool)

/-- Work is recovered directly from the already exported full staging extent. -/
noncomputable def workFrame := Classical.choose (recover F)

/-- The newly exposed endpoint work words lie immediately alongside the original geometry. -/
def recoveredPins (i : Fin s.sites) (j : Fin w) : σ ⊕ (Fin s.sites × Fin w) := .inr (i,j)

/-- Uniform final sparse binding tape computed from the actual terminal geometry. -/
noncomputable def terminalTape :=
  (codeTape (retained F) recoveredPins (Sum.inl ∘ occupied) portUsed).subst (workFrame F).withInput

/-- Work recovery, shared allocation scans, and the one sparse equality per incident word. -/
theorem terminalTape_size : (terminalTape F occupied portUsed).size ≤
    (Views.frame F).size + 1 + s.sites*3*(100*(w+1)^2) +
    ((inputs (retained F) recoveredPins (Sum.inl ∘ occupied) portUsed).size + 1 +
      (2*s.edges+np)*(4500*(w+1)^2)) := by
  have emitCost := (Classical.choose_spec (Layer.emit d w
    (inputs (retained F) recoveredPins (Sum.inl ∘ occupied) portUsed))).1
  rw [terminalTape,Frame.subst_size,Frame.withInput_size,codeTape,NineWords.adapt_size,numeric]
  apply Nat.add_le_add (Classical.choose_spec (recover F)).1
  simpa only [Row,Subdivision.Gates.Old,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,Nat.mul_comm s.edges 2] using emitCost

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (rows : Rows s N) (ports : P ↪ Fin np) (cell : N.Site → Fin C) (state : N.Site → Site)
    (x : σ → Bool) (rep : Represents N cell (fun u => (state u).size) rows.site rows.edge ports F x)
    (fit : ∀ c, guessedSize N cell c + siteSize N cell c (fun u => (state u).size) + suppliedSize N cell c < 2^w)
    (hin : ∀ v, (state v).incoming = incoming N v) (one : 1 < 2^w)
    (live : ∀ i, x (occupied i) = true ↔ i ∈ Set.range rows.edge)
    (used : ∀ i, portUsed i = true ↔ i ∈ Set.range ports)

include rep fit hin one live used in
/-- Exact native row sequence of absolute final ties at every site, including all
true zero-width incidences, using only the geometry output and true occupancy. -/
theorem terminal_section :
    (tieSchema s.edges np w).Section ((terminalTape F occupied portUsed).eval x)
      ((rows.site.trans F.sites).trans Fin.valEmbedding)
      (fun v => Placement.ties N cell (cell v) rows.site rows.edge ports state ⟨v,rfl⟩) := by
  let wf := workFrame F
  let y := wf.withInput.eval x
  have cover := recover_value F N cell state rows.site rows.edge ports rep hin wf
    ((Classical.choose_spec (recover F)).2 x)
  have workRead (v : N.Site) : value (y ∘ recoveredPins (σ := σ) (rows.site v)) = (state v).work := by
    simpa only [y,recoveredPins,Function.comp_def,Frame.withInput_eval_inr] using cover.live v
  have present (i : Fin s.edges) : y ((Sum.inl ∘ occupied) i) = true ↔ i ∈ Set.range rows.edge := by
    simpa only [y,Function.comp_apply,Frame.withInput_eval_inl] using live i
  have image := codeTape_section (retained F) recoveredPins (Sum.inl ∘ occupied) portUsed one
    N rows ports cell state (retained_rep F N cell (fun u => (state u).size) rows.site rows.edge ports wf x rep)
    fit hin workRead present used
  have eqn : (terminalTape F occupied portUsed).eval x =
      (codeTape (retained F) recoveredPins (Sum.inl ∘ occupied) portUsed).eval y :=
    funext fun j => Frame.subst_eval _ _ _ _
  rw [eqn]; exact image

include rep fit hin one live used in
/-- With the terminal routing codebook, these true owner keys are exactly the ordinary row IDs. -/
theorem terminal_id_section (ordinal : ∀ i, (F.sites i).val = i.val) :
    (tieSchema s.edges np w).Section ((terminalTape F occupied portUsed).eval x)
      (rows.site.trans Fin.valEmbedding)
      (fun v => Placement.ties N cell (cell v) rows.site rows.edge ports state ⟨v,rfl⟩) := by
  have eqn : ((rows.site.trans F.sites).trans Fin.valEmbedding) = (rows.site.trans Fin.valEmbedding) :=
    Function.Embedding.ext (fun v => ordinal (rows.site v))
  exact eqn ▸ terminal_section F occupied portUsed N rows ports cell state x rep fit hin one live used

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFinalTieBinding
section
/-! # Absolute binding words consumed by the final sparse-cell template -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening.PublicCapacity CellAddresses CellAddressCircuit CellAddressPhysical
open ParseBatchSort VPVNP.VerifierNetwork FrozenTape

variable {s : Shape} {np C d k w : ℕ} {σ : Type*} [Fintype σ]
    (F : Fields s.sites s.edges np C d k w σ) (occupied : Fin s.edges → σ) (portUsed : Fin np → Bool)
variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (rows : Rows s N) (ports : P ↪ Fin np) (cell : N.Site → Fin C) (state : N.Site → Site)
    (x : σ → Bool) (rep : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F x)
    (fit : ∀ c, guessedSize N cell c + siteSize N cell c (fun v => (state v).size) + suppliedSize N cell c < 2^w)
    (inc : ∀ v, (state v).incoming = incoming N v) (one : 1 < 2^w)
    (live : ∀ i, x (occupied i) = true ↔ i ∈ Set.range rows.edge)
    (used : ∀ i, portUsed i = true ↔ i ∈ Set.range ports)

include rep fit inc one live used in
/-- The ordinary terminal-site codebook and its recovered work fields yield exactly
the natural-cell directory's binding rows for every real host. The records already
contain absolute cell-local starts, so their native fields are read with offset zero. -/
theorem terminal_bindings (ordinal : ∀ i, (F.sites i).val = i.val) :
    (tieSchema s.edges np w).Section ((terminalTape F occupied portUsed).eval x)
      (rows.site.trans Fin.valEmbedding)
      (FinalCell.binding N (fun v => (cell v).val) rows.site rows.edge ports state) := by
  have h := terminal_id_section F occupied portUsed N rows ports cell state x rep fit inc one live used ordinal
  exact ⟨h.owners,fun v => (h.atSite v).trans (congrArg (List.map marked)
    (binding_nat N cell rows.site rows.edge ports state v).symm)⟩

include rep fit inc one live used in
/-- An arbitrary injective physical site codebook can also feed the same natural-cell
template. The public key translation restores the raw site ID before extraction. -/
theorem index_bindings (work : Fin s.sites → Fin w → σ)
    (workRead : ∀ v, value (x ∘ work (rows.site v)) = (state v).work) :
    (tieSchema s.edges np w).Section ((indexTape F work occupied portUsed).eval x)
      (rows.site.trans Fin.valEmbedding)
      (FinalCell.binding N (fun v => (cell v).val) rows.site rows.edge ports state) := by
  have h := indexTape_section F work occupied portUsed one N rows ports cell state rep fit inc workRead live used
  exact ⟨h.owners,fun v => (h.atSite v).trans (congrArg (List.map marked)
    (binding_nat N cell rows.site rows.edge ports state v).symm)⟩

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFinalTieCost
section
/-! # Sparse cost of the final physical binding tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening.PublicCapacity CellAddressCircuit PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open FrozenTape
open private view_cubic prefix_size from OAI.Fused.W0085

variable {s m np C d k w R W : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m np C d k w σ)

private theorem sitePrefixes_size :
    (sitePrefixes F).size ≤ lookupCost s (m+m+np) d w := by
  let payload := fun (v : Fin s) (j : Fin w) =>
    (BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.input
      (.inr (.inr (.inl (.inr (.inl v),j)))) : Expr (Front σ s m np C w))
  let request := fun (u : End m np) (j : Fin d) =>
    (BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.input
      (.inl (F.ptr u j)) : Expr (Front σ s m np C w))
  have h := queries_size (layout (Fin s) (End m np)) (fun i => fixed (σ := Front σ s m np C w) (F.sites i))
    payload request 1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simpa only [sitePrefixes,PackedLookup.lookup,lookupCost,End,Fintype.card_sum,Fintype.card_fin,Nat.mul_one,
    payload,request] using h

private theorem keyBudget (rows : 1+CellAddressCircuit.count s m np C+CellAddressCircuit.count s m np s ≤ R)
    (index : Nat.clog 2 R ≤ W) {u v : ℕ} (hu : u ≤ W) (hv : v ≤ W) :
    lookupCost s (m+m+np) u v ≤ 1000*R*(W+1)^3 := by
  have h : s+(m+m+np)+1 ≤ R := by unfold CellAddressCircuit.count at rows; omega
  apply (lookupCost_cubic _ _ _ _ W ((Nat.clog_mono_right 2 (by omega : s+(m+m+np) ≤ R)).trans index) hu hv).trans
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1000 h)

/-- Both allocation scans, the two batched site reads and all physical endpoint selectors
fit a cubic word bound per sparse row. No individual cable lanes are enumerated. -/
theorem inputs_cubic (work : Fin s → Fin w → σ) (occupied : Fin m → σ) (ports : Fin np → Bool)
    (rows : 1+CellAddressCircuit.count s m np C+CellAddressCircuit.count s m np s ≤ R)
    (widths : d ≤ W ∧ k ≤ W ∧ w ≤ W ∧ Nat.clog 2 R ≤ W) :
    (inputs F work occupied ports).size ≤ 9000*R*(W+1)^3 := by
  obtain ⟨hd,hk,hw,hl⟩ := widths
  have ha := view_cubic F (by omega : 1+CellAddressCircuit.count s m np s ≤ R) ⟨hd,hw,hl⟩
  have hb := LayerRows.cellView_cubic F (by omega : 1+CellAddressCircuit.count s m np C ≤ R) ⟨hd,hk,hw,hl⟩
  have hc := (prefix_size F work).trans (keyBudget rows hl hd hw)
  have he := (sitePrefixes_size F).trans (keyBudget rows hl hd hw)
  have n : 2*m+np ≤ R := by unfold CellAddressCircuit.count at rows; omega
  have per : (1+d+6*w)*(30*d+8) ≤ 500*(W+1)^3 := by
    calc _ ≤ (1+W+6*W)*(30*W+8) := by gcongr
         _ ≤ _ := by nlinarith only [Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
  have cost := Nat.mul_le_mul n per
  rw [show R*(500*(W+1)^3) = 500*(R*(W+1)^3) by ring] at cost
  have h := inputs_size F work occupied ports
  rw [Nat.mul_assoc (2*m+np)] at h
  simp only [Nat.mul_assoc 3200 R,Nat.mul_assoc 1000 R,Nat.mul_assoc 9000 R] at *
  omega

variable {shape : Shape} (F' : Fields shape.sites shape.edges np C d k w σ)
variable (occupied : Fin shape.edges → σ) (ports : Fin np → Bool)
local notation3 "S" => shape.sites
local notation3 "M" => shape.edges

/-- The full terminal encoder and optional translation to ordinal site keys fit the same
sparse rectangle times a cubic polynomial in word width and sorting depth. -/
theorem terminal_budget_cubic
    (rows : 1+CellAddressCircuit.count S M np C+CellAddressCircuit.count S M np S ≤ R)
    (widths : d ≤ W ∧ k ≤ W ∧ w ≤ W ∧ Nat.clog 2 R ≤ W) :
    (Views.frame F').size + 1 + S*3*(100*(w+1)^2) +
      ((inputs (retained F') recoveredPins (Sum.inl ∘ occupied) ports).size + 1 + (2*M+np)*(4500*(w+1)^2)) +
      lookupCost S (Fintype.card (Row M np)) d d ≤ 18500*R*(W+1)^3 := by
  obtain ⟨hd,hk,hw,hl⟩ := widths
  have source := inputs_cubic (retained F') recoveredPins (Sum.inl ∘ occupied) ports rows ⟨hd,hk,hw,hl⟩
  have view := view_cubic F' (by omega : 1+CellAddressCircuit.count S M np S ≤ R) ⟨hd,hw,hl⟩
  have lookup := keyBudget rows hl hd hd
  have card : Fintype.card (Row M np) = M+M+np := by
    simp only [Row,Subdivision.Gates.Old,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    omega
  rw [card]
  have site : S ≤ R := by unfold CellAddressCircuit.count at rows; omega
  have edge : 2*M+np ≤ R := by unfold CellAddressCircuit.count at rows; omega
  have scale : (w+1)^2 ≤ (W+1)^3 :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by positivity) (by decide : 2 ≤ 3))
  have recovery := Nat.mul_le_mul site scale
  have ties := Nat.mul_le_mul edge scale
  have one : 0 < R*(W+1)^3 := Nat.mul_pos (by omega) (by positivity)
  simp only [Nat.mul_assoc 9000 R,Nat.mul_assoc 3200 R,Nat.mul_assoc 1000 R,Nat.mul_assoc 18500 R] at *
  rw [show S*3*(100*(w+1)^2) = 300*(S*(w+1)^2) by ring,
    show (2*M+np)*(4500*(w+1)^2) = 4500*((2*M+np)*(w+1)^2) by ring]
  omega

/-- Gate count of the actual source-key terminal tape. -/
theorem terminalTape_cubic
    (rows : 1+CellAddressCircuit.count S M np C+CellAddressCircuit.count S M np S ≤ R)
    (widths : d ≤ W ∧ k ≤ W ∧ w ≤ W ∧ Nat.clog 2 R ≤ W) :
    (terminalTape F' occupied ports).size ≤ 18500*R*(W+1)^3 :=
  (terminalTape_size F' occupied ports).trans ((Nat.le_add_right _ _).trans (terminal_budget_cubic F' occupied ports rows widths))

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI
end
