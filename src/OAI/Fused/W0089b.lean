-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.BorderVNP.PackedFrozenMeasuredNode
import OAI.Computability.BorderVNP.PackedTerminalEndpointFields
import OAI.Fused.W0071
import OAI.Fused.W0053
import OAI.Fused.W0056
import OAI.Fused.W0050
import OAI.Fused.W0064b
import OAI.Computability.BorderVNP.PackedSiteRecords
import OAI.Fused.W0020
import OAI.Computability.BorderVNP.PackedBankInheritedScalarBounds

-- SOURCE OAI.Computability.BorderVNP.PackedFrozenOldFields
section
/-! # The measured old-endpoint fields on occupied and vacant cable rows

The selected pre-stage gives genuine widths at occupied rows. A single
bitwise mask supplies the zero widths on holes required by the incidence
prefix scan. The grouped ports use the fixed attachment and width headers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.OldFields

open Crossing Shortening DirectoryCircuit ParseBatchSort CellAddressCircuit VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open private zero_value from OAI.Fused.B0330x0
open scoped Classical

variable {D m rows sites np b w : ℕ} {σ : Type*} [Fintype σ]
    (pop : PublicPopulation.Pins (Fin rows) σ b w) (col : Columns σ rows D w)

/-- Source pins followed by the masked old width fields and the two shared literal values. -/
abbrev Pin (σ : Type*) (rows w : ℕ) := σ ⊕ ((Fin rows × Fin w) ⊕ Bool)

private def expr : ((Fin rows × Fin w) ⊕ Bool) → StatementCircuit.Expr σ
  | .inl (i,j) => .and (.input (col.occupied i)) (.input (pop.width i j))
  | .inr b => .const b

/-- All live old widths and the two shared literal wires on the same original assignment. -/
noncomputable def frame : Frame σ (Pin σ rows w) :=
  ((Frame.initial id).step (expr pop col)).withInput

/-- Each old cable-width bit uses one conjunction and two wire references. -/
theorem frame_size : (frame pop col).size ≤ (rows*w+2)*3 := by
  have h := Frame.step_size_le (Frame.initial (id : σ → σ)) (expr pop col) 3 (fun z => by
    rcases z with ⟨_,_⟩ | b
    · exact le_rfl
    · exact (by decide : 1 ≤ 3))
  simpa only [frame,Frame.withInput_size,Frame.initial_size,zero_add,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool] using h

/-- The original selected fields keep their wire identities. -/
theorem original (x : σ → Bool) (v : σ) : (frame pop col).eval x (.inl v) = x v := by simp [frame]

/-- Both constant values are shared by the old and the new virtual fields. -/
theorem literal (x : σ → Bool) (b : Bool) : (frame pop col).eval x (.inr (.inr b)) = b := by
  simp [frame,expr,StatementCircuit.Expr.eval]

/-- The width of a vacant row is always zero, and an occupied row reads the selected population field. -/
theorem masked (x : σ → Bool) (r : Fin rows) (j : Fin w) :
    (frame pop col).eval x (.inr (.inl (r,j))) = (x (col.occupied r) && x (pop.width r j)) := by
  simp [frame,expr,StatementCircuit.Expr.eval]

variable (fit : sites ≤ 2^w) (host width : Fin np → ℕ)

/-- Endpoint pointers are the actual selected parallel positions. The masked
widths and the grouped external headers use the same common pins. -/
noncomputable def fields : Fields sites rows np 1 w 0 w (Pin σ rows w) where
  sites := Fin.castLEEmb fit
  cells := Fin.castLEEmb (by decide)
  owner _ _ := .inr (.inr false)
  ptr
    | .inl (.inl r),j => .inl (col.endpoint r true j)
    | .inl (.inr r),j => .inl (col.endpoint r false j)
    | .inr r,j => .inr (.inr ((host r).testBit (w-1-j.val)))
  edgeWidth r j := .inr (.inl (r,j))
  auxWidth _ _ := .inr (.inr false)
  portWidth r j := .inr (.inr ((width r).testBit (w-1-j.val)))

variable [NeZero D] {K P A : Type} [Field K] [Fintype P] [Fintype A] {bits : P → ℕ} {n : ℕ}
    (e : PaidIdentity K D m) (p : Pack D P bits K) (bin : p.layout.Edge → Option A)
    (positive : p.layout.Edge → Bool) (code : A ↪ Fin (2^b)) (seed : A ≃ Fin n)
    (site : p.layout.Site ↪ Fin sites) (slot : p.layout.Edge ↪ Fin rows) (port : P ↪ Fin np)
    (dummy : Fin (StaticRows.edgeCapacity e rows n) → StaticRows.SiteShape e (densePack p slot) A)

omit [NeZero D] [Fintype P] [Fintype A] in
/-- Every real endpoint, including every original grouped port, and every
unused physical width are represented in the old virtual incidence frame. -/
theorem represented (x : σ → Bool) (ready : Ready e pop col code seed p bin positive site slot dummy x)
    (attach : ∀ a,host (port a) = (site (p.layout.attach a)).val) (sizes : ∀ a,width (port a) = bits a)
    (fits : ∀ i,width i < 2^w) (holes : ∀ i,i ∉ Set.range port → width i = 0) :
    Views.EndpointData p.layout (fields col fit host width) site slot port ((frame pop col).eval x) := by
  constructor
  · intro z
    simpa only [fields,Function.comp_def,original,Fin.castLEEmb_apply,Fin.val_castLE] using (ready.endpoints z).1
  · intro z
    simpa only [fields,Function.comp_def,original,Fin.castLEEmb_apply,Fin.val_castLE] using (ready.endpoints z).2
  · intro a
    simp only [fields,Function.comp_def,literal,ParseRecords.bigValue_testBit,Fin.castLEEmb_apply,Fin.val_castLE]
    rw [attach,Nat.mod_eq_of_lt ((site (p.layout.attach a)).isLt.trans_le fit)]
  · intro z
    have live := (ready.occupied (slot z)).2 ⟨z,rfl⟩
    simpa only [fields,Function.comp_def,masked,live,Bool.true_and] using ready.widths z
  · intro a
    simp only [fields,Function.comp_def,literal,ParseRecords.bigValue_testBit]
    rw [Nat.mod_eq_of_lt (fits _),sizes]
  · intro i hi
    have gone : x (col.occupied i) = false := Bool.eq_false_iff.mpr fun on => hi ((ready.occupied i).1 on)
    simp only [fields,Function.comp_def,masked,gone,Bool.false_and]
    exact zero_value w
  · intro i hi
    simp only [fields,Function.comp_def,literal,ParseRecords.bigValue_testBit]
    rw [Nat.mod_eq_of_lt (fits _),holes i hi]

end Packing.Inherited.FrozenTape.OldFields

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenMeasuredFixed
section
/-! # Running the same selected shortening-node frame at its fixed public row capacity -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Stage

open Cover Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Packing Packing.Inherited Packing.InheritedHook Packing.InheritedBank Packing.DirectoryCircuit
open Epoch Epoch.Round CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m k d d' sites n np C pbits kbits bbits C₀ db₀ kb₀ w : ℕ} [NeZero D]
variable {I P K Bin : Type} [Fintype I] [Fintype P] [Fintype Bin] [Field K] {bits : P → ℕ}
variable {child : Fin k → PlacedPack D P bits K I d} (s : Stage m Bin d' child) (e : PaidIdentity K D m)
variable (q : s.Index e) (data : ∀ i, RecordData (child i).pack.layout)
variable {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] (S : FrozenTape.Schema R B)
private abbrev NamedSeed (I Bin : Type) (d' : ℕ) := (I → Deck (d'+1)) × Bin
variable {rows : ℕ} (cap : s.rowCount = rows)
local notation3 "orig" => s.slot.trans (finCongr cap).toEmbedding
variable (pop : PublicPopulation.Pins (Fin rows) σ bbits w) (col : Columns σ rows D w)
variable (code : NamedSeed I Bin d' ↪ Fin (2^bbits)) (seed : NamedSeed I Bin d' ≃ Fin n)
variable (oldSite : (raw child).layout.Site ↪ Fin sites) (portID : Fin k × P ↪ Fin np)
variable (dummy : Fin (edgeCapacity e rows n) → SiteShape e (densePack (raw child) (s.slot.trans (finCongr cap).toEmbedding)) (NamedSeed I Bin d'))
variable (oldF : Fields sites rows np C₀ db₀ kb₀ w σ)
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e rows n) np C pbits kbits w σ)
variable (literal : Bool → σ) (counts : Frame σ (NamedSeed I Bin d' × Option (Fin e.count) × Fin w))
variable (cut : Frame σ ((Fin rows × Band D) × CutCircuit.Result × Fin w))
variable (carried : Frame σ (FrozenTape.Pins R B pbits)) (work extent : Fin sites → Fin w → σ)
variable (ports : Fin np → Bool) (occupied : Fin (edgeCapacity e rows n) → σ)
variable (states : (raw child).layout.Site → Site) (name : NamedSeed I Bin d' → ℕ) (position : e.Entry → ℕ)
local notation3 "sID" => siteRows e s.input oldSite seed.toEmbedding
local notation3 (prettyPrint := false) "eID" => (outputRows e s.input s.label s.perm s.orient (0,false) q
  (CutCircuit.denseRows (raw child).layout s.slot) seed.toEmbedding).trans
    (finCongr (congrArg (fun t => edgeCapacity e t n) cap)).toEmbedding
local notation3 "L" => (s.result e q).pack.layout
local notation3 "key" => (sID).trans (F.sites.trans Fin.valEmbedding)
local notation3 (prettyPrint := false) "slices" => (fun v => Layer.orderedCuts s.input (CutCircuit.denseRows (raw child).layout s.slot)
  portID v e s.label s.perm name s.orient (0,false) q eID)

set_option maxHeartbeats 2100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The full immutable tape image is obtained from the selected ready table, the
old and saved endpoint pins, and the independently verified child records.
The geometric measurement bounds each population and the row-count pass bounds
every physical tile, including unused ordinal slots. -/
theorem frozen_node_fixed (hm : 0 < m) (radius : ℝ) (hk : 0 < k) {ν u v : ℝ} (measure : s.Measurements hk radius ν u v)
    (x : σ → Bool) (lit : ∀ b,x (literal b) = b)
    (ready : Ready e pop col code seed (raw child) s.bin s.positive oldSite orig dummy x)
    (cuts : ComputesCuts (m := m) pop code s.perm cut)
    (oldEnds : Views.EndpointData (raw child).layout oldF oldSite orig portID x)
    (ends : Views.EndpointData L F sID eID portID x) (enabled : ∀ r,x (occupied r) = true ↔ r ∈ Set.range eID)
    (hist : ∀ a i,value (fun j => counts.eval x (a,i,j)) = i.elim (s.matched a) (q a).val)
    (previous : S.Section (carried.eval x) key (FrozenTape.carriedRows e s.input states))
    (hw : ∀ v,value (x ∘ work (oldSite v)) = (states v).work)
    (he : ∀ v,value (x ∘ extent (oldSite v)) = (states v).size)
    (hin : ∀ v,(states v).incoming = incoming (raw child).layout v)
    (paid : ∀ v,(states v).work ≤ (data v.1).payload v.2) (hp : ∀ r,ports r = true ↔ r ∈ Set.range portID)
    {factor T M U : ℕ} (cert : s.RecordFactor e factor) (hT : 0 < T)
    (childCap : ∀ i,RecordsWithin (child i) (data i) true T)
    (recordsFit : loadMultiplier e*factor*k*T ≤ M)
    (binsFit : (measured_population_cap (I := I) (B := Bin) e radius).choose*(factor*k*T) ≤ U)
    (room : HookTape.sourceRoom e (0,false) M U < 2^w) :
    (FrozenTape.Node.schema e (0,false) (A := NamedSeed I Bin d') S rows np w).Image
      ((FrozenTape.Node.frame e (0,false) hm seed.toEmbedding carried oldF (Views.literalFields F literal) cut counts
        work extent col.occupied ports occupied).eval x) key
      (roundSites e s.input s.label s.perm s.orient (0,false) q name position sID eID portID states slices) := by
  cases cap
  exact s.frozen_node e q data S pop col code seed oldSite portID dummy oldF F literal counts cut carried work
    extent ports occupied states name position hm radius hk measure x lit ready cuts oldEnds ends enabled hist
    previous hw he hin paid hp cert hT childCap recordsFit binsFit room

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedOuterBoxRoster
section
/-! # A fixed public box directory throughout the enriched outer history

The whole epoch's physical serializer realizes the same reserved body list at
each attained profile, including unoccupied row numbers. Recursing over the
actual histogram tuple then realizes the same list on each complete history.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Diagonal.ExternalSew Diagonal.CellEntries PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1400000
universe u

variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)
    (known : ∀ n, Fin (shape n).sites → List (List CellSparse.Factor))

/-- Carry the branch-independent physical site roster through the true outer profile
index and its returned directory, preserving both occupied rows and holes. -/
theorem stepPrivatePrograms_roster {n : ℕ} (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (old : ∀ j, Site.Programs (c j).val.pack.layout)
    (step : ∀ q, BoxRoster.Realizes (((M n hn).term c q).val.rows.site)
      (fun v => ((M n hn).privatePrograms (rows n hn) c old number q v).program.boxes) (known (n+1)))
    (q : (M.epoch n c).Index) :
    BoxRoster.Realizes ((M.epoch n c).term q).val.rows.site
      (fun v => (M.stepPrivatePrograms rows number hn c old q v).program.boxes) (known (n+1)) := by
  let family (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) → Site.Programs (z.term j).val.pack.layout
  have carry {z y : ProfileSum (Admissible good (n+1))} (he : z=y) (f : family y)
      (h : ∀ j : y.Index, BoxRoster.Realizes (y.term j).val.rows.site (fun v => (f j v).program.boxes) (known (n+1))) :
      ∀ j : z.Index, BoxRoster.Realizes (z.term j).val.rows.site
        (fun v => ((Eq.mpr (congrArg family he) f) j v).program.boxes) (known (n+1)) := by
    subst y
    exact h
  have he : M.epoch n c = (M n hn).choice c := dite_eq_left hn
  exact carry he ((M n hn).privatePrograms (rows n hn) c old number) step q

variable (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)

/-- A roster chosen independently of the outer histogram is realized at every actual
stored row, following the incoming child tuple of that very profile. -/
theorem historyPrivatePrograms_roster
    (initial : BoxRoster.Realizes bottom.val.rows.site (fun v => (base v).program.boxes) (known 0))
    (step : ∀ (n : ℕ) (hn : n<T) (c : Fin (fan S) → Admissible good n)
      (old : ∀ j, Site.Programs (c j).val.pack.layout),
      (∀ j, BoxRoster.Realizes (c j).val.rows.site (fun v => (old j v).program.boxes) (known n)) →
      ∀ q, BoxRoster.Realizes (((M n hn).term c q).val.rows.site)
        (fun v => ((M n hn).privatePrograms (rows n hn) c old number q v).program.boxes) (known (n+1)))
    (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom M.epoch n).Index) :
    BoxRoster.Realizes ((packHistory bottom M.epoch n).term q).val.rows.site
      (fun v => (M.historyPrivatePrograms rows number bottom base n hn q v).program.boxes) (known n) := by
  induction n with
  | zero => exact initial
  | succ n ih =>
    let hl := Nat.lt_of_succ_le hn
    let c := fun j : Fin (fan S) => (packHistory bottom M.epoch n).term (q.1 j)
    let old := fun j : Fin (fan S) => M.historyPrivatePrograms rows number bottom base n hl.le (q.1 j)
    exact M.stepPrivatePrograms_roster rows number known hl c old (step n hl c old (fun j => ih hl.le (q.1 j))) q.2

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedOriginalBoxResolution
section
/-! # Resolving opaque original boxes at their retained terminal sites -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited

/-- Resolving the original transmission at each retained site and keeping the public
table elsewhere gives the exact padded site array, including empty slots. -/
theorem originalBoxes_resolved {X : Type} {s n : ℕ} (old : Fin n ↪ X) (siteID : X ↪ Fin s)
    (known full : Fin s → List (List Factor)) (body : X → List (List Factor))
    (fs : Fin n → List Factor) (realizes : BoxRoster.Realizes siteID body full)
    (outside : ∀ i, i ∉ Set.range (old.trans siteID) → known i = full i)
    (singleton : ∀ j, body (old j) = [fs j]) (i : Fin s) :
    (originalBoxes (old.trans siteID) known i).map (Source.factors fs) =
      FinalCell.slots siteID body i := by
  rw [realizes.slots_eq]
  cases hi : Function.partialInv (old.trans siteID) i with
  | none =>
    have absent : i ∉ Set.range (old.trans siteID) := by
      rintro ⟨j,rfl⟩
      rw [Function.partialInv_left (old.trans siteID).injective] at hi
      contradiction
    rw [originalBoxes,hi,Option.elim_none,List.map_map]
    change (known i).map id = full i
    simpa only [List.map_id_fun,id_eq] using outside i absent
  | some j =>
    obtain rfl := ((old.trans siteID).injective.isPartialInv j i).mp hi
    rw [originalBoxes_at,show (old.trans siteID) j = siteID (old j) from rfl,realizes.live,singleton]
    rfl

end CellPacketGeometry.History

namespace Diagonal.ExternalSew

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Adaptive PublicCapacity
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open CellSparse Packet CellPacketGeometry.History Inherited
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)]
    {w : ℕ → ℕ → ℕ} {good : ∀ t, EnrichedOuter.State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} (M : EnrichedOuter.Machine.{0,u} deep good V w)
    (rows : ∀ t ht, (M t ht).F.SiteRows) (number : e.Entry → ℕ) (bottom : Admissible good 0)
    (base : Site.Programs bottom.val.pack.layout) (q : (packHistory bottom M.epoch T).Index)
    (dir : Directory.Layout) (count : dir.entries = (fan S)^T*dir.sites)
    (order : Fin dir.sites ≃ bottom.val.pack.layout.Site)

local notation3 "leaf(" j ")" => descriptionOrder bottom.val.pack ((fan S)^T) dir.sites dir.entries count order j
local notation "old" => originalDescriptionRows M bottom q dir count order
local notation3 "siteID" => ((packHistory bottom M.epoch T).term q).val.rows.site
local notation "program" => M.terminalPrivatePrograms rows number bottom base q

/-- A terminal site's original transmission row contains exactly the one-copy
factor tables of the corresponding bottom program. -/
theorem originalDescription_boxes (j : Fin dir.entries) :
    ((program) ((old) j)).program.boxes = (base (leaf(j)).2).program.boxes := by
  rw [Site.Lineage.boxes_eq_birth,Site.Lineage.boxes_eq_birth]
  exact congrArg Site.boxes (M.terminalPrivatePrograms_birth rows number bottom base q (leaf(j)).1 (leaf(j)).2)

/-- In a selected outer history the opaque entries resolve to their original bottom
boxes. The remaining physical rows contain the public factor tables of that history. -/
theorem originalDescription_resolved
    (known full : Fin (shape T).sites → List (List Factor)) (fs : Fin dir.entries → List Factor)
    (realizes : BoxRoster.Realizes (siteID) (fun v => ((program) v).program.boxes) full)
    (outside : ∀ i, i ∉ Set.range ((old).trans (siteID)) → known i = full i)
    (single : ∀ j, (base (leaf(j)).2).program.boxes = [fs j]) (i : Fin (shape T).sites) :
    (originalBoxes ((old).trans (siteID)) known i).map (Source.factors fs) =
      FinalCell.slots (siteID) (fun v => ((program) v).program.boxes) i :=
  originalBoxes_resolved (old) (siteID) known full _ fs realizes outside
    (fun j => (originalDescription_boxes M rows number bottom base q dir count order j).trans (single j)) i

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankPublicSubdivisionEpoch
section
/-! # Public record cap at the actual inputs of an enriched epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

open Cover Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Subdivision PhysicalEpochs Diagonal.ExternalSew PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

private theorem subdivision_within {D d a m n np : ℕ} {P I K : Type} [fin : Fintype P] (outFin : Fintype P) [Fintype I] [Field K]
    {bits : P → ℕ} {L δ : ℝ} {hδ : 0 < δ} {leaf : PlacedPack D P bits K I d} (s : InitialSites leaf L hδ)
    {input : Pack D P bits K} (route : SiteRoutes input I a L)
    (hd : d = a) (hp : s.pack = input) (hr : HEq s.routes route)
    (old : @Site.Programs D P fin bits input.layout) (oldID : s.pack.layout.Edge ↪ Fin m)
    (newID : (s.pack.layout.subdivide (s.routes.routes δ)).Edge ↪ Fin n) (portID : P ↪ Fin np)
    (ex : Bool) (B : ℕ) (hc : @SiteCap D K P I fin _ bits a L input route (@publicProgramData D P fin bits _ old) ex B) :
    let prior := @samePrivatePrograms D P fin bits _ _ (congrArg Pack.layout hp.symm) old
    let next := @subdividePrivatePrograms D m n np P outFin bits s.pack.layout (s.routes.routes δ) oldID newID portID
      (changePrivateInstance s.pack.layout (fin := fin) (fin' := outFin) prior)
    let actual := @samePrivatePrograms D P outFin bits _ _ (congrArg (fun q => q.pack.layout) s.realizes.symm) next
    @RecordsWithin D d P I outFin _ bits K leaf (@publicProgramData D P outFin bits _ actual) ex
      (1040*(1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*B) := by
  obtain rfl : outFin = fin := Subsingleton.elim _ _
  subst a
  subst input
  obtain rfl := eq_of_heq hr
  rcases s with ⟨input,r,rfl⟩
  let init : InitialSites (r.initialPlacedPack hδ) L hδ := ⟨input,r,rfl⟩
  have pos := hc 1
  have shift : 1+(B-1) = B := by omega
  have bound := init.installedBankPrograms_within oldID newID portID old (publicProgramData old)
    (fun _ => le_rfl) ex (fun _ _ => le_rfl) (B-1) (fun t => Nat.le_sub_of_add_le (by simpa only [Nat.add_comm] using hc t))
  rw [shift,←Nat.mul_assoc] at bound
  exact bound

universe u

variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} {t : ℕ} {ht : t<T}
    {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows)
    (c : Fin (fan S) → Admissible good t) (old : ∀ i, Site.Programs (c i).val.pack.layout)

set_option maxHeartbeats 1400000 in
/-- Record cap in either mode of the native subdivision on this child, using its own physical cable
numbering, its routed insertion sites, and the saved layout of the epoch's actual leaf. -/
theorem installedPrivatePrograms_bank_within (ex : Bool) (B : ℕ)
    (cap : ∀ i, SiteCap (c i).val.route (publicProgramData (old i)) ex B) (i : Fin (fan S)) :
    RecordsWithin (E.view 0 ((E.run c).flat i)) (publicProgramData (E.installedPrivatePrograms rows c old i)) ex
      (1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*B) := by
  let run := E.run c
  let s := run.initialSites i
  let raw := RowTrace.sameRows (congrArg Pack.layout (run.originalPack i).symm) (c i).val.rows
  let new := raw.siteRoutes s.routes S.radius
  have hd := (S.start_level (offset S start t)).trans (levels S deep ht).2.2
  have hr := (run.originalRoutes i).trans (reindexRoutes_heq (levels S deep ht).2.2.symm (c i).val.route)
  exact subdivision_within (P := Port (fan S) P t) (fin := portFintype (P := P) (k := fan S) (b := t))
    (portFintype (P := Port (fan S) P t) (k := S.fanIn) (b := 0)) s (c i).val.route hd (run.originalPack i) hr (old i)
    raw.edge new.edge (rows.ports 0) ex B (cap i)

/-- Public tile cap of the native subdivision on this child, using its own physical cable
numbering, its routed insertion sites, and the saved layout of the epoch's actual leaf. -/
theorem installedPrivatePrograms_public_within (B : ℕ)
    (cap : ∀ i, SiteCap (c i).val.route (publicProgramData (old i)) false B) (i : Fin (fan S)) :
    RecordsWithin (E.view 0 ((E.run c).flat i)) (publicProgramData (E.installedPrivatePrograms rows c old i)) false
      (1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*B) :=
  E.installedPrivatePrograms_bank_within rows c old false B cap i

end PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankPrivateSubdivisionScalars
section
/-! # Scalar words in the installed subdivision programs

The new endpoint fields address intervals in the extended site bank.
A relay stores the two intrinsic hop addresses and their common width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing CellSparse
open scoped Classical

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (routes : N.WireRoutes) (oldID : N.Edge ↪ Fin m)
    (newID : (N.subdivide routes).Edge ↪ Fin n) (portID : P ↪ Fin np)
local notation "G" => N.subdivide routes

private theorem relay_scalarBound (j : (e : N.Edge) × Fin (routes.interior e)) :
    (relaySite N routes newID portID j).ScalarBound (max 1 (relaySite N routes newID portID j).size) := by
  intro a ha
  obtain ⟨r,hr,ha⟩ := List.mem_flatMap.mp ha
  have eqn : r = relayRecord N routes newID portID j := by simpa [relaySite,Site.rows] using hr
  subst r
  let left := wireStart G newID portID (.inr j) (leftHop N routes j)
  let right := wireStart G newID portID (.inr j) (rightHop N routes j)
  let inc := incoming G (.inr j)
  have hl : left + N.width j.1 ≤ inc := wireEnd_le G newID portID (.inr j) (leftHop N routes j)
  have hr : right + N.width j.1 ≤ inc := wireEnd_le G newID portID (.inr j) (rightHop N routes j)
  change a ∈ [(Kind.plain,1),(.plain,1),(.plain,N.width j.1),(.bitAddress,left),
    (.plain,0),(.plain,1),(.bitAddress,right),(.plain,0),(.plain,1)] at ha
  change a.2 ≤ max 1 (0+inc)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

/-- Retention bounds each new scalar by the extended size. At a relay the width and both
hop bases fit in its current incidence bank, also for zero-width words. -/
theorem subdividePrivatePrograms_scalarBound (old : Site.Programs N) (U : ℕ)
    (bound : ∀ v, (old v).program.ScalarBound (max U (max 1 (old v).program.size))) (z : (G).Site) :
    let s := (subdividePrivatePrograms N routes oldID newID portID old z).program
    s.ScalarBound (max U (max 1 s.size)) := by
  dsimp only
  cases z with
  | inl v =>
    let s := (old v).program
    let inc := incoming G (.inl v)
    let fits := covers N routes v oldID newID portID
    have h := s.scalarBound_retain (n := inc) (bound v)
      (fun p hp => (fits.oldFit p hp).trans (old v).size.symm.le) fits.newFit
    intro a ha
    have val := h a ha
    change a.2 ≤ max (max U (max 1 s.size)) (max 1 (s.size+inc)) at val
    change a.2 ≤ max U (max 1 (s.size+inc))
    omega
  | inr j =>
    intro a ha
    exact (relay_scalarBound N routes newID portID j a ha).trans (le_max_right ..)

end Packing.Inherited.Subdivision

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

open Cover Crossing BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Subdivision Diagonal.ExternalSew PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

private theorem same_scalarBound {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N M : Network D P bits}
    (eqn : N = M) (old : Site.Programs N) (U : ℕ)
    (bound : ∀ v, (old v).program.ScalarBound (max U (max 1 (old v).program.size))) (v : M.Site) :
    let s := (samePrivatePrograms eqn old v).program
    s.ScalarBound (max U (max 1 s.size)) := by
  subst M
  exact bound v

universe u
variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} {t : ℕ} {ht : t<T}
    {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows)
    (c : Fin (fan S) → Admissible good t) (old : ∀ i, Site.Programs (c i).val.pack.layout)

set_option maxHeartbeats 1600000 in
/-- The scalar invariant follows the actual child rows, subdivision and saved network of
this enriched epoch, with the full current site extent at each installed leaf program. -/
theorem installedPrivatePrograms_scalarBound (U : ℕ)
    (bound : ∀ i v, (old i v).program.ScalarBound (max U (max 1 (old i v).program.size)))
    (i : Fin (fan S)) (v : (E.view 0 ((E.run c).flat i)).pack.layout.Site) :
    let s := (E.installedPrivatePrograms rows c old i v).program
    s.ScalarBound (max U (max 1 s.size)) := by
  let run := E.run c
  let a := run.initialSites i
  let orig := congrArg Pack.layout (run.originalPack i).symm
  let saved := congrArg (fun p => p.pack.layout) a.realizes.symm
  let raw := RowTrace.sameRows orig (c i).val.rows
  let new := raw.siteRoutes a.routes S.radius
  let prior := samePrivatePrograms orig (old i)
  let changed := changePrivateInstance (fin' := portFintype (P := Port (fan S) P t) (k := S.fanIn) (b := 0))
    a.pack.layout prior
  have cap (u) : (changed u).program.ScalarBound (max U (max 1 (changed u).program.size)) :=
    same_scalarBound orig (old i) U (bound i) u
  let installed := subdividePrivatePrograms a.pack.layout (a.routes.routes S.radius)
    raw.edge new.edge (rows.ports 0) changed
  exact same_scalarBound saved installed U
    (subdividePrivatePrograms_scalarBound a.pack.layout (a.routes.routes S.radius)
      raw.edge new.edge (rows.ports 0) changed U cap) v

end PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

end BorderVNP
end Computability
end OAI
end
