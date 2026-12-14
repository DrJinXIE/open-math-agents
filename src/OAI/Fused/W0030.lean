-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0376x1
import OAI.Fused.W0015
import OAI.Fused.W0023
import OAI.Computability.BorderVNP.PackedSiteRecords
import OAI.Fused.W0002
import OAI.Fused.W0020
import OAI.Fused.W0018a
import OAI.Computability.BorderVNP.PackedInheritedDenseOrder
import OAI.Computability.BorderVNP.PackedInheritedParallelOrder
import OAI.Fused.W0004
import OAI.Fused.B0107x0
import OAI.Fused.B0290

-- SOURCE OAI.Computability.BorderVNP.PackedBundleHeaderAxis
section
/-! # Independence of the published bundle addresses from the declared axis -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open RoutingISA VPVNP.VerifierNetwork

/-- Equality of the physical receiving addresses is sufficient even if the
two bank records differ in scratch area, team frame or declared axis. -/
theorem bankConfig_eq_of_addresses {σ : Type} [Fintype σ] {w : ℕ}
    (a b : CellBanks.Layout) (cells gap : ℕ) (valid : Frame σ Unit)
    (same : ∀ c : Fin cells, a.bank c.val=b.bank c.val) :
    bankConfig (w:=w) {a with cells := cells} gap valid =
      bankConfig {b with cells := cells} gap valid := by
  unfold bankConfig
  congr 1
  funext i
  rcases i with ⟨c,k⟩ | i
  · change PackedHistogram.fixed (Fin.ofNat (2^w) (a.bank c.val+gap)) k =
      PackedHistogram.fixed (Fin.ofNat (2^w) (b.bank c.val+gap)) k
    rw [same c]
  · rfl

/-- The header table stores a fixed receiving address for each cell. The
declared axis only enters the later loop that computes owners. -/
theorem bankConfig_cellWriter_axis {σ : Type} [Fintype σ] {w : ℕ}
    (a : CubeArena.Layout) (frame control cells gap : ℕ) (u v : Fin (a.n+1)) (valid : Frame σ Unit) :
    bankConfig (w:=w) {a.cellWriter frame control u with cells := cells} gap valid =
      bankConfig {a.cellWriter frame control v with cells := cells} gap valid := by
  exact bankConfig_eq_of_addresses _ _ cells gap valid (fun _ => rfl)

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenBirthOwner
section
/-! # Live and owner pins of the frozen main birth rows

Each native seed slot has a constant true enable and its actual stable physical
owner number. The payload side reuses the public packet word frame without
duplicating its gates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Birth

open Shortening.StaticRows Crossing ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork BankJoint
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)
    {S σ : Type*} [Fintype S] [Fintype σ] {n d w : ℕ} (seed : S ↪ Fin n) (old : ℕ)
    (packet : Frame σ (S × Output e first × Fin w))

/-- Integer owner in the physical rectangular site directory. -/
noncomputable def slot (z : S × TemplateSite e) : Fin (siteCapacity e old n) := siteSlot e old (seed z.1) z.2

/-- The fixed owner key and its shared always-live flag. -/
private noncomputable def literal (r : Row e first S) : Unit ⊕ Fin d → Bool
  | .inl _ => true
  | .inr b => (numberWords d).symm ⟨(slot e seed old r.1).val % 2^d,Nat.mod_lt _ (Nat.two_pow_pos _)⟩ b

/-- Compiled immutable owner words and the original public packet bits. -/
noncomputable def frame : Frame σ (Pins (Row e first S) (S × Output e first × Fin w) d) :=
  let keys := (Frame.initial (id : σ → σ)).step fun r : Row e first S × (Unit ⊕ Fin d) =>
    .const (literal e first seed old r.1 r.2)
  parallelFrame keys packet

/-- Owner pins cost one constant gate per flag and per key bit. -/
theorem frame_size : (frame (d := d) e first seed old packet).size ≤
    Fintype.card (Row e first S)*(1+d)+packet.size := by
  have h := Frame.step_size_le (Frame.initial (id : σ → σ))
    (fun r : Row e first S × (Unit ⊕ Fin d) => StatementCircuit.Expr.const (literal e first seed old r.1 r.2))
    1 (fun _ => le_rfl)
  simp only [Frame.initial_size,zero_add,Fintype.card_prod,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin,mul_one] at h
  unfold frame
  rw [parallelFrame_size]
  exact Nat.add_le_add_right h _

/-- Every represented main row is enabled, including repeated zero-copy boxes. -/
theorem active (x : σ → Bool) (r : Row e first S) :
    (frame (d := d) e first seed old packet).eval x (.inl (r,.inl ())) = true := by
  simp [frame,literal,StatementCircuit.Expr.eval]

/-- The owner circuit names the exact public site, with no truncation at the chosen key width. -/
theorem owner_value (fit : siteCapacity e old n ≤ 2^d) (x : σ → Bool) (r : Row e first S) :
    owner ((frame (d := d) e first seed old packet).eval x) r = (slot e seed old r.1).val := by
  have h := (slot e seed old r.1).isLt.trans_le fit
  simp [owner,frame,literal,StatementCircuit.Expr.eval,Nat.mod_eq_of_lt h]
  exact value_encode ⟨(slot e seed old r.1).val,h⟩

/-- The public packet's scalar bits are forwarded directly to the immutable tape. -/
theorem payload (x : σ → Bool) (z : S × Output e first × Fin w) :
    (frame (d := d) e first seed old packet).eval x (.inr z) = packet.eval x z :=
  parallelFrame_eval_inr ..

end Packing.Inherited.FrozenTape.Birth

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenBirthTape
section
/-! # Exact main birth tape at every physical public owner

The frozen schema is stable across all histograms. Every occupied record of
one seed template is selected, in its original packet order. Every retained
old site is outside the new rectangle and receives no main birth records.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Birth

open Shortening Shortening.StaticRows Crossing BankPacket BankJoint CellSparse ParseBatchSort VPVNP.VerifierNetwork
open private flat_single from OAI.Fused.B0365
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)
    {S : Type} {σ : Type*} [Fintype S] [Fintype σ] {n d w : ℕ} (seed : S ↪ Fin n) (old : ℕ)
    (packet : Frame σ (S × Output e first × Fin w)) (fit : siteCapacity e old n ≤ 2^d) (x : σ → Bool)
    (raw : S → Raw e → ℕ)
    (words : ∀ a z, value (fun j => packet.eval x (a,z,j)) =
      (Packet.fieldList Packet.record (emitted e first (raw a) z.1))[z.2.val]?.getD 0)

local notation3 "out₀" => (frame (d := d) e first seed old packet).eval x
local notation3 "schema₀" => schema e first S w

omit [Fintype S] in
private theorem slot_injective : Function.Injective (fun sv : S × TemplateSite e => (slot e seed old sv).val) := by
  rintro ⟨a,v⟩ ⟨b,t⟩ h
  have hh := Fin.ext h
  change finSumFinEquiv (.inr (finProdFinEquiv (seed a,Fintype.equivFin _ v))) =
    finSumFinEquiv (.inr (finProdFinEquiv (seed b,Fintype.equivFin _ t))) at hh
  have he := finProdFinEquiv.injective (Sum.inr.inj (finSumFinEquiv.injective hh))
  exact Prod.ext (seed.injective (congrArg Prod.fst he)) ((Fintype.equivFin _).injective (congrArg Prod.snd he))

include fit words in
private theorem piece (key : ℕ) (z : S × TemplateSite e) :
    (List.ofFn fun i : Fin (rows e first z.2).length => (⟨z,i⟩ : Row e first S)).filterMap
      (fun r => if out₀ (.inl (r,.inl ())) ∧ owner out₀ r = key then some ((schema₀).read out₀ r) else none) =
      if (slot e seed old z).val = key then (emitted e first (raw z.1) z.2).map marked else [] := by
  let R := rows e first z.2
  let select (i : Fin R.length) : Row e first S := ⟨z,i⟩
  let emit := fun r : RecordCode (Operands e z.2) => marked (r.read (fun i => word e (raw z.1) (pin e z.2 i)))
  have hr (i : Fin R.length) : (schema₀).read out₀ (select i) = emit R[i] :=
    read e first S out₀ raw (fun a t => by simpa only [payload] using words a t) (select i)
  rw [show (List.ofFn select) = (List.finRange R.length).map select from List.ofFn_eq_map,List.filterMap_map]
  by_cases h : (slot e seed old z).val = key
  · rw [ite_eq_left h]
    have hm : (fun i : Fin R.length => if out₀ (.inl (select i,.inl ())) ∧ owner out₀ (select i) = key
        then some ((schema₀).read out₀ (select i)) else none) = fun i => some (emit R[i]) := by
      funext i
      rw [active,owner_value e first seed old packet fit,hr]
      simp [select,h]
    simp only [Function.comp_def]
    rw [hm]
    change (List.finRange R.length).filterMap (some ∘ (fun i => emit R[i])) = _
    rw [List.filterMap_eq_map]
    simp only [List.finRange,List.map_ofFn,Function.comp_def,emitted,List.map_map,emit,R]
    exact List.ofFn_getElem_eq_map R emit
  · rw [ite_eq_right h,List.filterMap_eq_nil_iff]
    intro i _
    simp only [Function.comp_apply,active,owner_value e first seed old packet fit,true_and,select,ite_eq_right h]

include fit words in
/-- Every intrinsic main record appears at its genuine public seed owner, in the exact frozen template order. -/
theorem at_seed (a : S) (v : TemplateSite e) :
    (schema₀).atSite out₀ (siteSlot e old (seed a) v).val = (emitted e first (raw a) v).map marked := by
  let enum := (Fintype.equivFin (S × TemplateSite e)).symm
  let sites := List.ofFn enum
  have hd : sites.Nodup := List.nodup_ofFn.mpr enum.injective
  have hm : (a,v) ∈ sites := List.mem_ofFn.mpr ⟨enum.symm (a,v),enum.apply_symm_apply _⟩
  rw [Schema.atSite]
  change (sites.flatMap _).filterMap _ = _
  rw [List.filterMap_flatMap]
  simp_rw [piece e first seed old packet fit x raw words]
  change (sites.flatMap fun z => if (slot e seed old z).val = (slot e seed old (a,v)).val then
    (emitted e first (raw z.1) z.2).map marked else []) = _
  simp_rw [(slot_injective e seed old).eq_iff]
  simpa only [ite_eq_left hm] using flat_single sites (a,v) (fun z => (emitted e first (raw z.1) z.2).map marked) hd

include fit in
/-- A retained old site receives no rows from the main birth rectangle. -/
theorem at_old {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) (oldSite : p.layout.Site ↪ Fin old)
    (v : p.layout.Site) :
    (schema₀).atSite out₀ (siteRows e p oldSite seed (.inl v)).val = [] := by
  rw [Schema.atSite,List.filterMap_eq_nil_iff]
  intro r _
  have hn : (slot e seed old r.1).val ≠ (siteRows e p oldSite seed (.inl v)).val := by
    intro h
    have he : siteRows e p oldSite seed (.inr ⟨r.1.1,r.1.2⟩) = siteRows e p oldSite seed (.inl v) := Fin.ext h
    have hc := (siteRows e p oldSite seed).injective he
    cases hc
  simp [active,owner_value e first seed old packet fit,hn]

end Packing.Inherited.FrozenTape.Birth

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenBirthCompile
section
/-! # Compiling the main birth records in one public frame

The same finite circuit serves every physical input and attained profile. It
computes the packet words once, emits the enable and public owner at every
frozen row, and selects the complete ordered main tape of each seed. The
scalar width is justified by the physical expanded tile bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Birth

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep
open InheritedProfile BankSite BankJoint ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    (first : Fin D × Bool) {S : Type} [Fintype S] {n s k u C d h w b : ℕ}
    (seed : S ↪ Fin n) {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e s n) (edgeCapacity e k n) u C d h w σ)
    (counts : Frame σ (S × Option (Fin e.count) × Fin w))

/-- A uniform circuit with the actual marked main records at each newly
installed site. Its retained old sites receive the empty main birth tape. -/
theorem exists_mainFrame (hm : 0 < m) (fit : siteCapacity e s n ≤ 2^b) :
    ∃ f : Frame σ (Pins (Row e first S) (S × Output e first × Fin w) b),
      f.size ≤ Fintype.card (Row e first S)*(1+b) + (counts.size+(Views.frame F).size+6+Fintype.card S *
        ((adjustNodes e + BankCircuit.headerNodes D e.count m + PaidBox.nodeBound e + nodes e first) * (100*(w+1)^2))) ∧
      (∀ (x : σ → Bool) (r : Row e first S),
        f.eval x (.inl (r,.inl ())) = true ∧ owner (f.eval x) r = (slot e seed s r.1).val) ∧
      ∀ {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
        (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (q : Counts e p bin perm)
        (oldSite : p.layout.Site ↪ Fin s) (oldEdge : p.layout.Edge ↪ Fin k) (portID : P ↪ Fin u),
        let G := (output e p bin perm positive first q).layout
        let site := siteRows e p oldSite seed
        let edge := outputRows e p bin perm positive first q oldEdge seed
        ∀ (cell : G.Site → Fin C) (aux : G.Site → ℕ) (x : σ → Bool), Represents G cell aux site edge portID F x →
          (∀ a i, value (fun j => counts.eval x (a,i,j)) = i.elim (blocks p.layout bin perm m a) (q a).val) →
          ∀ (prior payload : p.layout.Site → ℕ) (M : ℕ),
          (∀ c, localRecords G true (Sum.elim prior (fun _ => 0))
            (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2))
            (fun v => cell v = c) ≤ M) →
          addressCoefficient e first * (BankCharges.bound e * M + M + 1) < 2^w →
          (∀ a v, (schema e first S w).atSite (f.eval x) (site (.inr ⟨a,v⟩)).val =
            (emitted e first (relativeRaw e p bin perm positive first q a edge portID) v).map marked) ∧
          (∀ v, (schema e first S w).atSite (f.eval x) (site (.inl v)).val = []) := by
  obtain ⟨packets,hsize,hword⟩ := exists_seedPackets e first hm seed F counts
  refine ⟨frame (d := b) e first seed s packets,
    (frame_size e first seed s packets).trans (Nat.add_le_add_left hsize _),?_,?_⟩
  · exact fun x r => ⟨active e first seed s packets x r,owner_value e first seed s packets fit x r⟩
  · intro P _ bits p bin perm positive q oldSite oldEdge portID G site edge cell aux x rep hist prior payload M cap room
    let raw := fun a => relativeRaw e p bin perm positive first q a edge portID
    have words := hword p bin perm positive q oldSite oldEdge portID cell aux x rep hist prior payload M cap room
    exact ⟨at_seed e first seed s packets fit x raw words,at_old e first seed s packets fit x p oldSite⟩

end Packing.Inherited.FrozenTape.Birth

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDenseEpochRecords
section
/-! # Retained metadata of the public sorted outer history

Every selected physical tuple uses the specific normalized machine, before
and after cable orders, and terminal motion saved by the factory. Its actual
record fields satisfy the local resource bound across all outer epochs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PhysicalEpochs.ExecutedRecords

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive
open scoped Classical
open private cap_reindex from OAI.Computability.BorderVNP.PackedSiteRecords
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
variable (U : Factory.Dense.Programs S) {start T : ℕ}
variable (deep : S.floor+1+S.drop*T ≤ start)

set_option maxHeartbeats 1000000 in
/-- Retained input metadata, new histogram boxes, and final motion are those
of this exact site execution with its two public row orderings. -/
noncomputable def denseRecordStep (t : ℕ)
    (child : Fin (S.fanIn^S.rounds) → (Factory.ofDenseSchedule U).State bits start t)
    (data : ∀ i, RecordData (child i).pack.layout) :
    (Factory.ofDenseSchedule U).RecordStep child data ((Factory.ofDenseSchedule U).epoch deep t child) S.recordFactor := by
  let F := Factory.ofDenseSchedule U
  change F.RecordStep child data (F.epoch deep t child) S.recordFactor
  by_cases ht : t < T
  · let input := fun i => (child i).pack
    let route := fun i => reindexRoutes (F.levels deep ht).2.2.symm (child i).route
    let actual := U.run _ (F.levels deep ht).1 _ _ input route
    let H := actual.expansion
    let Z : ProfileSum (F.State bits start (t+1)) :=
      ⟨Fin H.terms,inferInstance,fun j => ⟨H.pack j,reindexRoutes (F.levels deep ht).2.1 (H.routes j)⟩⟩
    rw [show F.epoch deep t child = Z from dite_eq_left ht]
    refine ⟨actual.expansionRecords data,?_⟩
    intro ex B hc j
    have hchild (i) := (cap_reindex (child i).route (F.levels deep ht).2.2.symm (data i) ex B).mpr (hc i)
    have hfan : 0 < F.fan := pow_pos S.positiveFanIn _
    have hpos := hchild ⟨0,hfan⟩ 1
    have hB : 1+(B-1) = B := by omega
    let tested (f : Fintype (Port F.fan P (t+1))) := @SiteCap D K _ _ f _ _ _ _
      (Z.term j).pack (Z.term j).route (actual.expansionRecords data j) ex (S.recordFactor*B)
    apply (congrArg tested (Subsingleton.elim (portFintype (P := P) (k := F.fan) (b := t+1))
      (instFintypeProd (Fin F.fan) (Port F.fan P t)))).mpr
    apply (cap_reindex (H.routes j) (F.levels deep ht).2.1 _ ex _).mpr
    intro tile
    have bound := actual.expansionRecords_bound data ex (B-1) (fun i x => by
      apply Nat.le_sub_of_add_le
      rw [Nat.add_comm]
      exact hchild i x) j tile
    rwa [hB] at bound
  · let Z : ProfileSum (F.State bits start (t+1)) := ⟨Empty,inferInstance,Empty.elim⟩
    rw [show F.epoch deep t child = Z from dite_eq_right ht]
    exact ⟨fun j => Empty.elim j,fun _ _ _ j => Empty.elim j⟩

/-- Both modes on the actual original metadata retained by each final
sorted history are bounded by the fixed normalized record factor per epoch. -/
theorem denseHistoryRecords_bound (bottom : (Factory.ofDenseSchedule U).State bits start 0)
    (base : RecordData bottom.pack.layout) (ex : Bool) (B : ℕ) (hbase : SiteCap bottom.route base ex B)
    (t : ℕ) (j : ((Factory.ofDenseSchedule U).histories deep bottom t).Index) :
    SiteCap (((Factory.ofDenseSchedule U).histories deep bottom t).term j).route
      ((Factory.ofDenseSchedule U).historyRecords deep (denseRecordStep U deep) bottom base t j) ex (S.recordFactor^t*B) :=
  (Factory.ofDenseSchedule U).historyRecords_bound deep (denseRecordStep U deep) bottom base ex B hbase t j

end Packing.PhysicalEpochs.ExecutedRecords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankInheritedDenseCharges
section
/-! # Cumulative bank charges on the stable public cable order

The normalized stage sorts the disjoint input cables before allocating bands.
Its record test is the sum of the constituent tests, and each input site retains
its own child's incident widths. The chosen histogram pays for the cumulative
bank fields and the actual installed programs with the dense geometric factor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedBank

open Crossing Inherited
open scoped Classical

variable {D E : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits) (slot : N.Edge ↪ Fin E) (v : N.Site)

/-- Stable compaction preserves the sum of the distinct incident cable widths at a site. -/
theorem dense_incidentWidth : incidentWidth (Names.denseLayout N slot) v = incidentWidth N v :=
  (Fintype.sum_equiv (denseIncident N slot v) _ _ fun c => (dense_width N slot c.val).symm).symm

/-- External port widths and their attachment sites survive stable compaction. -/
theorem dense_portWidth [Fintype P] : portWidth (Names.denseLayout N slot) v = portWidth N v := rfl

end Packing.InheritedBank

namespace PackedHistoryCircuit.Normalized.Stage

open Crossing Cover Epoch Epoch.Round Packing Packing.Inherited Packing.InheritedBank Shortening
open scoped Classical

variable {D m k d d' : ℕ} [NeZero D] {K : Type*} [Field K] {I B P : Type}
    [Fintype I] [Fintype B] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (s : Stage m B d' child) (j : Fin k) (v : (child j).pack.layout.Site)

omit [Field K] in
/-- The sorted input site's incident cables have exactly the widths of its child's cables. -/
theorem input_incidentWidth : incidentWidth s.input.layout ⟨j,v⟩ = incidentWidth (child j).pack.layout v := by
  refine (dense_incidentWidth (raw child).layout s.slot ⟨j,v⟩).trans ?_
  exact (Fintype.sum_equiv (Inherited.Parallel.incident (fun i => (child i).pack.layout) j v) _ _ fun _ => rfl).symm

variable [Fintype P]

omit [Field K] in
/-- The sorted input site's external ports belong to its child with all original widths. -/
theorem input_portWidth : portWidth s.input.layout ⟨j,v⟩ = portWidth (child j).pack.layout v := by
  refine (dense_portWidth (raw child).layout s.slot ⟨j,v⟩).trans ?_
  exact (Fintype.sum_equiv (Inherited.Parallel.attached (fun i => (child i).pack.layout) j v) _ _ fun _ => rfl).symm

omit [Field K] in
/-- A stored child's program has the same incoming capacity on the normalized input. -/
theorem input_incoming : incoming s.input.layout ⟨j,v⟩ = incoming (child j).pack.layout v :=
  (dense_incoming (raw child).layout s.slot ⟨j,v⟩).trans
    (Inherited.Parallel.incoming_eq (fun i => (child i).pack.layout) j v)

variable (data : ∀ i, RecordData (child i).pack.layout)

omit [Field K] in
/-- Any tested region on the normalized input has exactly the sum of the constituent child loads. -/
theorem input_localRecords (ex : Bool) (test : s.input.layout.Site → Prop) :
    localRecords s.input.layout ex (fun v => (data v.1).prior v.2) (fun v => (data v.1).payload v.2) test =
      ∑ i, localRecords (child i).pack.layout ex (data i).prior (data i).payload (fun v => test ⟨i,v⟩) :=
  (Names.localRecords_denseLayout (raw child).layout s.slot ex _ _ test).trans
    (parallel_localRecords (fun i => (child i).pack) ex (fun i => (data i).prior) (fun i => (data i).payload)
      (fun i v => test ⟨i,v⟩))

omit [Field K] in
/-- The largest constituent load bounds the complete input test with the actual fan-in. -/
theorem input_localRecords_le_max (ex : Bool) (test : s.input.layout.Site → Prop) :
    localRecords s.input.layout ex (fun v => (data v.1).prior v.2) (fun v => (data v.1).payload v.2) test ≤
      k * Finset.univ.sup (fun i => localRecords (child i).pack.layout ex (data i).prior (data i).payload
        (fun v => test ⟨i,v⟩)) := by
  rw [s.input_localRecords data ex test]
  let count := fun i => localRecords (child i).pack.layout ex (data i).prior (data i).payload (fun v => test ⟨i,v⟩)
  exact (Finset.sum_le_sum (fun i _ => Finset.le_sup (s := Finset.univ) (f := count) (Finset.mem_univ i))).trans_eq
    (by simp [count])

variable (e : PaidIdentity K D m) (q : s.Index e)

/-- The cumulative site fields on the actual stable-order output of this selected histogram. -/
noncomputable def bankRecordData (data : ∀ i, RecordData (child i).pack.layout) : RecordData (s.result e q).pack.layout :=
  ⟨nextPrior e s.input s.label s.perm s.orient (0,false) q (fun v => (data v.1).prior v.2),
   nextPayload e s.input s.label s.perm s.orient (0,false) q (fun v => (data v.1).payload v.2)⟩

private theorem within_of_result_load (result : RecordData (s.result e q).pack.layout) {C : ℕ}
    (cert : s.RecordFactor e C) (ex : Bool) (T : ℕ) (hT : 0 < T)
    (old : ∀ i, RecordsWithin (child i) (data i) ex T)
    (load : ∀ t, localRecords (s.result e q).pack.layout ex result.prior result.payload
      (fun v => productTileName d' ((s.result e q).site v) = t) ≤
      loadMultiplier e * s.resultLocalRecords e q ex (fun i => (data i).prior) (fun i => (data i).payload) t) :
    RecordsWithin (s.result e q) result ex (loadMultiplier e*C*k*T) := by
  let prior := fun i => (data i).prior
  let payload := fun i => (data i).payload
  have cap := cert q ex prior payload (T-1) (fun i t => by
    apply Nat.le_sub_of_add_le
    rw [Nat.add_comm]
    exact old i t)
  rw [show 1+(T-1) = T by omega] at cap
  have unit : 1 ≤ loadMultiplier e := by unfold loadMultiplier; omega
  intro t
  calc
    _ ≤ loadMultiplier e + loadMultiplier e * s.resultLocalRecords e q ex prior payload t := Nat.add_le_add unit (load t)
    _ = loadMultiplier e * (1+s.resultLocalRecords e q ex prior payload t) := by rw [Nat.mul_add,Nat.mul_one]
    _ ≤ loadMultiplier e * (C*k*T) := Nat.mul_le_mul_left _ (cap t)
    _ = _ := by simp only [Nat.mul_assoc]

/-- The prepared dense geometric certificate bounds every tile of the cumulative result. -/
theorem bankRecordData_within (data : ∀ i, RecordData (child i).pack.layout) {C : ℕ}
    (cert : s.RecordFactor e C) (ex : Bool) (T : ℕ) (hT : 0 < T) (old : ∀ i, RecordsWithin (child i) (data i) ex T) :
    RecordsWithin (s.result e q) (s.bankRecordData e q data) ex (loadMultiplier e*C*k*T) := by
  apply within_of_result_load s data e q _ cert ex T hT old
  intro t
  exact output_load_le e s.input s.label s.perm s.orient (0,false) q ex
    (fun v => (data v.1).prior v.2) (fun v => (data v.1).payload v.2) _

variable {ns ne np : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns)
    (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne) (portID : Fin k × P ↪ Fin np)
    (binName : ((I → Deck (d'+1)) × B) → ℕ) (position : e.Entry → ℕ)
    (programs : ∀ i, (child i).pack.layout.Site → Site) (cuts : s.input.layout.Site → List Slice)

/-- The concrete programs installed in public cut order fit the geometric step's per-tile
cap when their child programs fit their own incoming sizes and resource fields. -/
theorem roundSites_within {C : ℕ} (cert : s.RecordFactor e C) (ex : Bool) (T : ℕ) (hT : 0 < T)
    (old : ∀ i, RecordsWithin (child i) (data i) ex T)
    (incomingChild : ∀ i v, (programs i v).incoming = incoming (child i).pack.layout v)
    (fields : ∀ i v, (programs i v).staticNodes ≤ (data i).prior v ∧ (programs i v).expandedLoad ≤ (data i).payload v)
    (sorted : ∀ v, (cuts v).Perm (layerCuts e s.input s.label s.perm binName s.orient (0,false) q v
      (CutCircuit.denseRows (raw child).layout s.slot) edgeID portID)) :
    let installed := roundSites e s.input s.label s.perm s.orient (0,false) q binName position siteID edgeID portID
      (fun v => programs v.1 v.2) cuts
    RecordsWithin (s.result e q) ⟨fun v => (installed v).staticNodes,fun v => (installed v).expandedLoad⟩ ex
      (loadMultiplier e*C*k*T) := by
  intro installed
  apply within_of_result_load s data e q _ cert ex T hT old
  intro t
  exact roundSites_load_le e s.input s.label s.perm s.orient (0,false) q binName position siteID edgeID portID
    (fun v => programs v.1 v.2) cuts ex (fun v => (data v.1).prior v.2) (fun v => (data v.1).payload v.2)
    (fun v => (incomingChild v.1 v.2).trans (s.input_incoming v.1 v.2).symm) (fun v => fields v.1 v.2)
    (cuts_length_of_perm e s.input s.label s.perm s.orient (0,false) q binName edgeID portID cuts _ sorted) _

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankInheritedDenseReplay
section
/-! # Cumulative bank records on normalized physical histories

Each saved histogram carries the bank fields from its selected dense sewing step.
The destination cable ordering preserves their tile counts. Replaying the child
ordinals of a flat history thus gives bounds for the public and expanded records
on its actual stored pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round BorderVNP.Packing
open BorderVNP.Shortening BorderVNP.Shortening.Adaptive InheritedBank Finset
open scoped Classical

attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] [Fintype P] {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ j, A j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
    (F : Program (B := B) e view)

/-- Store the selected histogram's cumulative bank fields under its second dense row ordering. -/
noncomputable def saveBankData (S : F.SaveNames) (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (data : ∀ j, RecordData (view i.val (c j)).pack.layout) :
    RecordData (view (i.val+1) (F.advance i c q)).pack.layout :=
  let sewn := (F.stage i c).bankRecordData e q data
  transferData (S.stored i c q).symm ⟨sewn.prior, sewn.payload⟩

set_option maxHeartbeats 2000000 in
/-- The destination cable ordering preserves the cumulative bound on every tile. -/
theorem savedBankData_within (S : F.SaveNames) (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (data : ∀ j, RecordData (view i.val (c j)).pack.layout) (ex : Bool) {T C : ℕ}
    (hT : 0 < T) (cert : (F.stage i c).RecordFactor e C)
    (old : ∀ j, RecordsWithin (view i.val (c j)) (data j) ex T) :
    RecordsWithin (view (i.val+1) (F.advance i c q)) (F.saveBankData S i c q data) ex (loadMultiplier e*C*k*T) := by
  let result := (F.stage i c).result e q
  let sewn := (F.stage i c).bankRecordData e q data
  have cap := (F.stage i c).bankRecordData_within e q data cert ex T hT old
  let tested (f : Fintype (Fin k × Port k P i.val)) :=
    @RecordsWithin D _ _ _ f _ _ _ result sewn ex (loadMultiplier e*C*k*T)
  have raw := (congrArg tested (Subsingleton.elim (portFintype (P := P) (k := k) (b := i.val+1))
    (instFintypeProd (Fin k) (Port k P i.val)))).mpr cap
  apply (recordsWithin_transfer _ _ _ _).mpr
  intro t
  have sorted := @Names.localRecords_denseLayout D (S.capacity i c q) (Port k P (i.val+1)) (width bits k (i.val+1))
    result.pack.layout (S.number i c q) portFintype ex sewn.prior sewn.payload
    (fun v => productAddress (depth (i.val+1)) (result.site v) = t)
  exact (congrArg (1+·) sorted).le.trans (raw t)

set_option maxHeartbeats 2000000 in
/-- Follow the original child ordinals, sew their bank fields, and save at the selected destination rows. -/
noncomputable def replayBankRecords (S : F.SaveNames) :
    ∀ (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
      (_fields : ∀ i, RecordData (view 0 (flat i)).pack.layout) (q : F.FlatHist n hn flat),
      RecordData (F.flatPack n hn flat q).pack.layout
  | 0, _, _, fields, _ => fields 0
  | n+1, hn, flat, fields, q => by
    let i : Fin b := ⟨n, by omega⟩
    let sub (j : Fin k) (x : Fin (k^n)) := flat (copyIndex k n (j,x))
    let c (j : Fin k) := (F.system.layer n).state
      ((F.system.histories n (by omega) (leavesEquiv k _ n (sub j))).term (q.1 j))
    let data (j : Fin k) := replayBankRecords S n (by omega) (sub j)
      (fun x => fields (copyIndex k n (j,x))) (q.1 j)
    exact F.saveBankData S i c q.2 data

set_option maxHeartbeats 2000000 in
/-- Per-tile cap for the cumulative bank fields of every attained dense histogram. -/
theorem replayBankRecords_bound (S : F.SaveNames) (C : Fin b → ℕ)
    (cert : ∀ i c, (F.stage i c).RecordFactor e (C i)) (ex : Bool) (T : ℕ) (hT : 0 < T)
    (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0) (fields : ∀ i, RecordData (view 0 (flat i)).pack.layout)
    (old : ∀ i, RecordsWithin (view 0 (flat i)) (fields i) ex T) (q : F.FlatHist n hn flat) :
    RecordsWithin (F.flatPack n hn flat q) (F.replayBankRecords S n hn flat fields q) ex
      ((1+∑ i, loadMultiplier e*C i*k)^n*T) := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul, replayBankRecords]
    exact old 0
  | succ n ih =>
    let i : Fin b := ⟨n, by omega⟩
    let sub (j : Fin k) (x : Fin (k^n)) := flat (copyIndex k n (j,x))
    let c (j : Fin k) := (F.system.layer n).state
      ((F.system.histories n (by omega) (leavesEquiv k _ n (sub j))).term (q.1 j))
    let data (j : Fin k) := F.replayBankRecords S n (by omega) (sub j)
      (fun x => fields (copyIndex k n (j,x))) (q.1 j)
    let factor := 1+∑ i, loadMultiplier e*C i*k
    have child (j : Fin k) : RecordsWithin (view n (c j)) (data j) ex (factor^n*T) :=
      ih (by omega) (sub j) (fun x => fields (copyIndex k n (j,x))) (fun x => old _) (q.1 j)
    have pos : 0 < factor^n*T := Nat.mul_pos (pow_pos (Nat.add_pos_left (by decide : 0 < 1) _) _) hT
    have saved := F.savedBankData_within S i c q.2 data ex pos (cert i c) child
    have stage_le : loadMultiplier e*C i*k ≤ factor :=
      (single_le_sum (f := fun j => loadMultiplier e*C j*k) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
        (Nat.le_add_left _ _)
    intro t
    apply (saved t).trans
    exact (Nat.mul_le_mul_right (factor^n*T) stage_le).trans_eq (by dsimp only [factor]; ring)

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryPrivateSites
section
/-! # Private site tapes on the selected normalized history

Parallel composition and cable sorting keep each site's private work in place.
Sewing appends the sorted physical intervals at each old site and installs the
origin, terminal and paid programs at the newly created sites. Following the
actual child indices therefore keeps a complete observation fiber from each
site's birth to its saved terminal tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

/-- A current site program, its intrinsic program at birth and its installed interval history. -/
structure Site.Lineage (inc : ℕ) where
  /-- Intrinsic bottom, origin, terminal or paid program. -/
  birth : Site
  /-- Current executable private program. -/
  program : Site
  /-- True successive interval installs from birth to this state. -/
  retention : birth.Retention program
  /-- All physical incidence words have their actual current extent. -/
  size : program.incoming = inc

/-- Start at the site's intrinsic program with its independent private choices. -/
def Site.Lineage.start (s : Site) {inc : ℕ} (h : s.incoming = inc) : Site.Lineage inc := ⟨s,s,.refl s,h⟩

/-- Reindex the incidence width while leaving the full private program and its history in place. -/
def Site.Lineage.castWidth {m n : ℕ} (s : Site.Lineage m) (h : m = n) : Site.Lineage n :=
  ⟨s.birth,s.program,s.retention,s.size.trans h⟩

open Crossing

/-- Actual installed private programs at every host of a network. -/
noncomputable abbrev Site.Programs {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits) :=
  (v : N.Site) → Site.Lineage (Inherited.incoming N v)

/-- Reindex the synthesized finite-port instance at a recursive boundary. -/
theorem incoming_instances {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits) (v : N.Site)
    {f g : Fintype P} : @Inherited.incoming D P f bits N v = @Inherited.incoming D P g bits N v :=
  congrArg (fun i => @Inherited.incoming D P i bits N v) (Subsingleton.elim f g)

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Shortening.CombiningStep
open Diagonal.ExternalSew Diagonal.CellEntries Epoch.Round
open scoped Classical

attribute [local instance] portFintype
set_option maxHeartbeats 1600000

variable {D m k d d' : ℕ} [NeZero D] {P I K B : Type} [Fintype P] [Fintype I] [Fintype B] [Field K]
    {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (e : PaidIdentity K D m) (s : Stage m B d' child) (q : s.Index e)
    (old : ∀ j, Site.Programs (child j).pack.layout)
    {ns ne np : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns)
    (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne) (portID : (Fin k × P) ↪ Fin np)
    (seedName : ((I → Deck (d'+1)) × B) → ℕ) (position : e.Entry → ℕ)

namespace Stage

private noncomputable abbrev oldEdge := CutCircuit.denseRows (raw child).layout s.slot
private noncomputable abbrev cuts (v : s.input.layout.Site) :=
  Layer.orderedCuts s.input (oldEdge s) portID v e s.label s.perm seedName s.orient (0,false) q edgeID

/-- The complete bank installed at all actual retained and newly born sites on this histogram. -/
noncomputable def privatePrograms : Site.Programs (s.result e q).pack.layout := by
  let previous : s.input.layout.Site → Site := fun v => (old v.1 v.2).program
  let actual := roundSites e s.input s.label s.perm s.orient (0,false) q seedName position
    siteID edgeID portID previous (cuts e s q edgeID portID seedName)
  intro v
  rcases v with v | fresh
  · let prior := old v.1 v.2
    have size := prior.size.trans (s.input_incoming v.1 v.2).symm
    exact ⟨prior.birth,actual (.inl v),
      orderedRetention e s.input s.label s.perm seedName s.orient (0,false) q v (oldEdge s) edgeID portID prior.retention size,rfl⟩
  · exact Site.Lineage.start (actual (.inr fresh))
      (roundSites_incoming e s.input s.label s.perm s.orient (0,false) q seedName position
        siteID edgeID portID previous _ (.inr fresh))

/-- Old work and the original program follow the genuine retained host of the public stage. -/
theorem privatePrograms_birth (v : (raw child).layout.Site) :
    (s.privatePrograms e q old siteID edgeID portID seedName position
      ((normalizedStage e s q).site v)).birth = (old v.1 v.2).birth := rfl

end Stage

section Storage

variable {E : ℕ} {Q : Type} {widths : Q → ℕ} (p saved : PlacedPack D Q widths K I d)
    (edges : p.pack.layout.Edge ↪ Fin E) (stored : saved = p.dense edges)

/-- The actual second cable sort and the equality transporting it to the saved state. -/
noncomputable def privateStorage : Storage p.pack.layout saved.pack.layout := by
  rw [stored]
  exact Storage.dense _ edges

/-- Transport all installed programs through the second cable sort. Finiteness instances
for the same nested ports may be synthesized differently on the two sides. -/
noncomputable def carryPrivatePrograms {fin fin' : Fintype Q}
    (old : @Site.Programs D Q fin widths p.pack.layout) : @Site.Programs D Q fin' widths saved.pack.layout := by
  subst saved
  letI := fin
  exact fun v => (old v).castWidth ((dense_incoming p.pack.layout edges v).symm.trans (incoming_instances _ _))

omit [NeZero D] [Field K] in
/-- The site's birth program is carried by the very same saved host as the exterior ancestry. -/
theorem carryPrivatePrograms_birth {fin fin' : Fintype Q}
    (old : @Site.Programs D Q fin widths p.pack.layout) (v : p.pack.layout.Site) :
    (carryPrivatePrograms p saved edges stored (fin' := fin') old
      ((privateStorage p saved edges stored).site v)).birth = (old v).birth := by
  subst saved
  rfl

end Storage

namespace Program

variable {rounds : ℕ} {A : ℕ → Type*} {Bin : Fin rounds → Type} [∀ i, Fintype (Bin i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e} (F : Program (B := Bin) e view) (store : F.SaveNames)

/-- The site, port and seed rows of the actual public serializer on each selected output.
Its cable directory comes from the very same dense save as the state transition. -/
structure SiteRows where
  /-- Number of public site rows on this output. -/
  nSite : ∀ i (c : Fin k → A i.val), (F.stage i c).Index e → ℕ
  /-- Site injection emitted on that histogram. -/
  sites : ∀ i c (q : (F.stage i c).Index e), ((F.stage i c).result e q).pack.layout.Site ↪ Fin (nSite i c q)
  /-- Width of the current nested port directory. -/
  nPort : ℕ → ℕ
  /-- Rows of the actual current ports. -/
  ports : ∀ i, Port k P i ↪ Fin (nPort i)
  /-- Seed names used in this round's stable interval row order. -/
  seeds : ∀ i : Fin rounds, ((I → Deck (depth (i.val+1)+1)) × Bin i) → ℕ

variable (rows : F.SiteRows) (number : e.Entry → ℕ)

/-- Carry the entire selected sewn site program through the actual dense cable save. -/
noncomputable def savePrivatePrograms (i : Fin rounds) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout) :
    Site.Programs (view (i.val+1) (F.advance i c q)).pack.layout := by
  let st := F.stage i c
  let next := st.privatePrograms e q old (rows.sites i c q) (store.number i c q)
    (rows.ports (i.val+1)) (rows.seeds i) number
  exact carryPrivatePrograms (st.result e q) _ (store.number i c q) (store.stored i c q) next

/-- Host transport at the second dense save in the attained history. -/
noncomputable def siteStorage : DenseReplay.Saved F := fun i c q =>
  privateStorage ((F.stage i c).result e q) _ (store.number i c q) (store.stored i c q)

/-- The private birth program and exterior port lineage follow the same concrete saved host. -/
theorem savePrivatePrograms_birth (i : Fin rounds) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout) (v : (raw (fun j => view i.val (c j))).layout.Site) :
    (F.savePrivatePrograms store rows number i c q old
      ((F.siteStorage store i c q).site ((normalizedStage e (F.stage i c) q).site v))).birth =
      (old v.1 v.2).birth :=
  (carryPrivatePrograms_birth _ _ _ _ _ _).trans
    ((F.stage i c).privatePrograms_birth e q old _ _ _ _ _ v)

/-- Full private programs, including all earlier work tapes, on every attained saved histogram. -/
noncomputable def replayPrivatePrograms :
    (n : ℕ) → (hn : n ≤ rounds) → (a : Leaves k (A 0) n) →
    (initial : ∀ v : (parallelLeaves (fun x => (view 0 x).pack) n a).layout.Site, Site.Lineage
      (incoming (parallelLeaves (fun x => (view 0 x).pack) n a).layout v)) →
    (q : (F.system.histories n hn a).Index) →
    Site.Programs (view n (RowTrace.state F.system n hn a q)).pack.layout
  | 0, _, _, initial, _ => fun v => (initial v).castWidth (incoming_instances _ _)
  | n+1, hn, a, initial, q => by
    let hl := Nat.lt_of_succ_le hn
    let i : Fin rounds := ⟨n,hl⟩
    let c := fun j : Fin k => RowTrace.state F.system n hl.le (a j) (q.1 j)
    let children := fun j : Fin k => (parallelLeaves (fun x => (view 0 x).pack) n (a j)).layout
    let old (j : Fin k) := replayPrivatePrograms n hl.le (a j) (fun v =>
      (initial ⟨j,v⟩).castWidth ((incoming_instances _ _).trans (Inherited.Parallel.incoming_eq children j v))) (q.1 j)
    exact F.savePrivatePrograms store rows number i c q.2 old

/-- Every original private bank has exactly its original birth program at the actual
saved host of this full selected histogram. Newly inserted sites do not disturb its prefix. -/
theorem replayPrivatePrograms_birth (n : ℕ) (hn : n ≤ rounds) (a : Leaves k (A 0) n)
    (initial : Site.Programs (parallelLeaves (fun x => (view 0 x).pack) n a).layout)
    (q : (F.system.histories n hn a).Index)
    (v : (parallelLeaves (fun x => (view 0 x).pack) n a).layout.Site) :
    (F.replayPrivatePrograms store rows number n hn a initial q
      ((normalizedAncestry F (F.siteStorage store) n hn a q).site v)).birth = (initial v).birth := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let hl := Nat.lt_of_succ_le hn
    let i : Fin rounds := ⟨n,hl⟩
    let c := fun j : Fin k => RowTrace.state F.system n hl.le (a j) (q.1 j)
    let children := fun j : Fin k => (parallelLeaves (fun x => (view 0 x).pack) n (a j)).layout
    let src (j : Fin k) (w : (children j).Site) := (initial ⟨j,w⟩).castWidth
      ((incoming_instances _ _).trans (Inherited.Parallel.incoming_eq children j w))
    let old := fun j : Fin k => F.replayPrivatePrograms store rows number n hl.le (a j) (src j) (q.1 j)
    let here := (normalizedAncestry F (F.siteStorage store) n hl.le (a v.1) (q.1 v.1)).site v.2
    exact (F.savePrivatePrograms_birth store rows number i c q.2 old ⟨v.1,here⟩).trans
      (ih hl.le (a v.1) (src v.1) (q.1 v.1) v.2)

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankCoupledReplay
section
/-! # Coupled replay of site programs and their numerical record fields

Each physical program and its bank record use the same child tuple, public
histogram ordinal and destination cable ordering. A relation on the program
and its own two scalar fields therefore propagates at every physical host.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Epoch.Round Diagonal.ExternalSew
open scoped Classical
attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {I P K : Type} [Fintype I] [Fintype P] [Field K]
  {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
  (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

/-- Put each flat input occurrence's two fields at its own sites in the parallel leaf network. -/
noncomputable def parallelLeafData (view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)) :
    ∀ (n : ℕ) (flat : Fin (k^n) → A 0) (_data : ∀ j, RecordData (view 0 (flat j)).pack.layout),
    RecordData (parallelLeaves (fun a => (view 0 a).pack) n (leavesEquiv k _ n flat)).layout
  | 0, _, data => data 0
  | n+1, flat, data =>
    let sub (j : Fin k) := parallelLeafData view n (fun x => flat (copyIndex k n (j,x))) (fun x => data (copyIndex k n (j,x)))
    ⟨fun v => (sub v.1).prior v.2,fun v => (sub v.1).payload v.2⟩

omit [NeZero D] [Field K] in
private theorem carry_related {Q : Type} {widths : Q → ℕ} {d E : ℕ} {fin fin' : Fintype Q}
    (p saved : PlacedPack D Q widths K I d) (edge : p.pack.layout.Edge ↪ Fin E) (h : saved = p.dense edge)
    (old : @Site.Programs D Q fin widths p.pack.layout) (data : RecordData p.pack.layout)
    (R : Site → ℕ → ℕ → Prop) (good : ∀ v, R (old v).program (data.prior v) (data.payload v)) :
    let pr := carryPrivatePrograms p saved edge h (fin' := fin') old
    let fields := transferData h.symm ⟨data.prior,data.payload⟩
    ∀ v, R (pr v).program (fields.prior v) (fields.payload v) := by subst saved; exact good

variable (R : ℕ → Site → ℕ → ℕ → Prop)

/-- A relation between the newly installed program and the fields on that same site
survives the program's actual second dense save. -/
theorem savePrivatePrograms_bankRelation (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout)
    (data : ∀ j, RecordData (view i.val (c j)).pack.layout)
    (good : ∀ v, let s := F.stage i c
      let pr := s.privatePrograms e q old (rows.sites i c q) (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number
      let fields := s.bankRecordData e q data
      R (i.val+1) (pr v).program (fields.prior v) (fields.payload v)) :
    let pr := F.savePrivatePrograms store rows number i c q old
    let fields := F.saveBankData store i c q data
    ∀ v, R (i.val+1) (pr v).program (fields.prior v) (fields.payload v) := by
  exact carry_related _ _ _ (store.stored i c q) _ _ _ good

set_option maxHeartbeats 2000000 in
/-- Follow the literal program and numerical record recursions on the original flat
history ordinal. The relation may depend on both scalar fields of each physical site. -/
theorem replayPrivatePrograms_bankRelation
    (step : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
      (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout)
      (data : ∀ j, RecordData (view i.val (c j)).pack.layout),
      (∀ j v, R i.val (old j v).program ((data j).prior v) ((data j).payload v)) →
      ∀ v, let s := F.stage i c
           let pr := s.privatePrograms e q old (rows.sites i c q) (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number
           let fields := s.bankRecordData e q data
           R (i.val+1) (pr v).program (fields.prior v) (fields.payload v))
    (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
    (data : ∀ j, RecordData (view 0 (flat j)).pack.layout)
    (initial : Site.Programs (parallelLeaves (fun a => (view 0 a).pack) n (leavesEquiv k _ n flat)).layout)
    (base : ∀ v, let fields := parallelLeafData view n flat data
      R 0 (initial v).program (fields.prior v) (fields.payload v)) (q : F.FlatHist n hn flat) :
    let pr := F.replayPrivatePrograms store rows number n hn (leavesEquiv k _ n flat) initial q
    let fields := F.replayBankRecords store n hn flat data q
    ∀ v, R n (pr v).program (fields.prior v) (fields.payload v) := by
  induction n with
  | zero =>
    intro pr fields v
    change R 0 (initial v).program ((data 0).prior v) ((data 0).payload v)
    exact base v
  | succ n ih =>
    let i : Fin b := ⟨n,Nat.lt_of_succ_le hn⟩
    let sub (j : Fin k) (x : Fin (k^n)) := flat (copyIndex k n (j,x))
    let a (j : Fin k) := leavesEquiv k _ n (sub j)
    let c (j : Fin k) := RowTrace.state F.system n (by omega) (a j) (q.1 j)
    let networks := fun j : Fin k => (parallelLeaves (fun a => (view 0 a).pack) n (a j)).layout
    let src (j : Fin k) (v : (networks j).Site) := (initial ⟨j,v⟩).castWidth
      ((incoming_instances _ _).trans (Inherited.Parallel.incoming_eq networks j v))
    let subData (j : Fin k) (x : Fin (k^n)) := data (copyIndex k n (j,x))
    let old (j : Fin k) := F.replayPrivatePrograms store rows number n (by omega) (a j) (src j) (q.1 j)
    let fields (j : Fin k) := F.replayBankRecords store n (by omega) (sub j) (subData j) (q.1 j)
    have good (j : Fin k) (v) : R n (old j v).program ((fields j).prior v) ((fields j).payload v) :=
      ih (by omega) (sub j) (subData j) (src j) (fun u => base ⟨j,u⟩) (q.1 j) v
    exact F.savePrivatePrograms_bankRelation store rows number R i c q.2 old fields (step i c q.2 old fields good)

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistorySiteModelRows
section
/-! # Cable and port names carried by the private-program replay

Each state has the physical row names read by its successor. The child's
rectangular cable index is the one sorted by the public stage, and the
attained successor carries the sparse row IDs of the stage's second save.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Packing Epoch.Round
open scoped Classical
attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {I P K : Type} [Fintype I] [Fintype P] [Field K]
  {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
  (F : Program (B := B) e view) (store : F.SaveNames) (directory : F.SiteRows)

/-- Actual capacity and sparse row witnesses of a coherent private-site traversal. -/
structure SiteModelRows where
  /-- Rectangular cable capacity at each level of the saved program. -/
  capacity : ℕ → ℕ
  /-- Cable identifiers actually used in each attained state. -/
  edges : ∀ n (x : A n), (view n x).pack.layout.Edge ↪ Fin (capacity n)
  /-- The parallel rectangle has one block for every selected child. -/
  inputCap : ∀ i c, (F.stage i c).rowCount = k*capacity i.val
  /-- Public cable slots are the same parallel block-and-row indices as in the child models. -/
  inputRows : ∀ i c z, ((F.stage i c).slot z).val = (parallelName (fun j => edges i.val (c j)) z).val
  /-- The destination's rectangular capacity agrees with the dense-save receipt. -/
  savedCap : ∀ i c q, capacity (i.val+1) = store.capacity i c q
  /-- Public IDs on the saved state are the actual occupied sparse result cable IDs. -/
  savedRows : ∀ i c q, HEq (edges (i.val+1) (F.advance i c q))
    (CutCircuit.denseRows ((F.stage i c).result e q).pack.layout (store.number i c q))
  /-- Exterior port rows have the parallel copy-block capacity. -/
  portCap : ∀ i : Fin b, directory.nPort (i.val+1) = k*directory.nPort i.val
  /-- Each copy has its original exterior ports at the actual offset assigned to that copy. -/
  portRows : ∀ (i : Fin b) u, (directory.ports (i.val+1) u).val =
    (Inherited.Parallel.portRows k (directory.ports i.val) u).val

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkReplay
section
/-! # Propagating the installed private programs along the actual encoded tree

The induction follows the canonical histogram guess for each node. The
child program arrays are those of the true geometric replay, including
the change of external port indexing at a parallel boundary. The output
is the evaluated Boolean circuit on that guess.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Diagonal.ExternalSew Diagonal.CellEntries
open Epoch.Round VPVNP.VerifierNetwork
open scoped Classical
attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {K I P : Type} [Field K] [Fintype I] [Fintype P] {bits : P → ℕ}
variable {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ} {e : PaidIdentity K D m}
variable {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
variable (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)
variable {W G : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
variable (codec : Codec F.system G) (step : Steps k b W G)

/-- A property of both the physical output words and the complete private
program family installed at this particular state. -/
abbrev PrivateOutput (view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n))
    (W : ℕ → Type) := ∀ n (a : A n), Site.Programs (view n a).pack.layout → (W n → Bool) → Prop

variable (read : PrivateOutput view W)

/-- Restrict the installed initial bank to one child of the current parallel
leaf collection, keeping the exact width transport used by the private replay. -/
noncomputable def privateChild {n : ℕ} (a : Leaves k (A 0) (n+1))
    (initial : Site.Programs (parallelLeaves (fun t => (view 0 t).pack) (n+1) a).layout) (j : Fin k) :
    Site.Programs (parallelLeaves (fun t => (view 0 t).pack) n (a j)).layout :=
  let children := fun i : Fin k => (parallelLeaves (fun t => (view 0 t).pack) n (a i)).layout
  fun v => (initial ⟨j,v⟩).castWidth ((incoming_instances _ _).trans (Inherited.Parallel.incoming_eq children j v))

variable {σ : Type} [Fintype σ] (x : σ → Bool)

/-- Leaf widths are supplied by the actual initial-bank circuits. -/
def PrivateLeaves : (n : ℕ) → (a : Leaves k (A 0) n) →
    Site.Programs (parallelLeaves (fun t => (view 0 t).pack) n a).layout →
    Leaves k (Frame σ (W 0)) n → Prop
  | 0, a, initial, f => read 0 a (fun v => (initial v).castWidth (incoming_instances _ _)) (f.eval x)
  | n+1, a, initial, fs => ∀ j, PrivateLeaves n (a j) (privateChild a initial j) (fs j)

/-- Apply the verified successor readback on each real node in order. Its
predecessor banks are exactly those of the recursively installed programs.
Every earlier rectangle is a shared subcircuit of the result. -/
theorem private_output
    (next : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
      (programs : ∀ j, Site.Programs (view i.val (c j)).pack.layout) (y : Fin k → W i.val → Bool),
      (∀ j, read i.val (c j) (programs j) (y j)) →
      read (i.val+1) (F.advance i c q) (F.savePrivatePrograms store rows number i c q programs)
        (fun z => (step i.val i.isLt).eval (Sum.elim (fun t => y t.1 t.2) (codec.word i.val i.isLt c q)) (.inl z)))
    (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n)
    (initial : Site.Programs (parallelLeaves (fun t => (view 0 t).pack) n a).layout)
    (fs : Leaves k (Frame σ (W 0)) n) (h : PrivateLeaves read x n a initial fs)
    (q : (F.system.histories n hn a).Index) :
    read n (RowTrace.state F.system n hn a q) (F.replayPrivatePrograms store rows number n hn a initial q)
      (output step n hn fs x (encode codec n hn a q)) := by
  induction n with
  | zero =>
    rw [show output step 0 hn fs x (encode codec 0 hn a q) = fs.eval x from output_zero step fs x _]
    exact h
  | succ n ih =>
    let i : Fin b := ⟨n,Nat.lt_of_succ_le hn⟩
    let c (j : Fin k) := RowTrace.state F.system n i.isLt.le (a j) (q.1 j)
    let old (j : Fin k) := F.replayPrivatePrograms store rows number n i.isLt.le (a j)
      (privateChild a initial j) (q.1 j)
    let y (j : Fin k) := output step n i.isLt.le (fs j) x (encode codec n i.isLt.le (a j) (q.1 j))
    have ok (j : Fin k) : read n (c j) (old j) (y j) := ih i.isLt.le (a j) _ (fs j) (h j) (q.1 j)
    have hout : output step (n+1) hn fs x (encode codec (n+1) hn a q) =
        fun z => (step n i.isLt).eval (Sum.elim (fun t => y t.1 t.2) (codec.word n i.isLt c q.2)) (.inl z) :=
      funext (output_succ step n hn fs x (encode codec (n+1) hn a q))
    rw [hout]
    exact next i c q.2 old y ok

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI
end
