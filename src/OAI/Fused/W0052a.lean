-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0030
import OAI.Fused.W0040
import OAI.Computability.BorderVNP.PackedFrozenLayerSaved
import OAI.Fused.W0001b
import OAI.Computability.BorderVNP.PackedFrozenHookSection
import OAI.Computability.BorderVNP.PackedFrozenVirtualSource
import OAI.Fused.B0379
import OAI.Fused.W0035
import OAI.Fused.W0004

-- SOURCE OAI.Computability.BorderVNP.PackedFrozenBirthSection
section
/-! # Main birth section at the actual coded directory keys

The directory's static injection can assign an arbitrary binary key to each
physical row. The owner circuit emits that key directly, and the same field
pins still give the true main birth section in source order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Birth

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep
open InheritedProfile BankSite BankJoint ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open CellSparse ParseBatchCounts
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)
    {S : Type} [Fintype S] {n s d w : ℕ} (seed : S ↪ Fin n) (code : Fin (siteCapacity e s n) ↪ Fin (2^d))
    {σ : Type*} [Fintype σ] (packet : Frame σ (S × Output e first × Fin w))

private noncomputable def codedLiteral (r : Row e first S) : Unit ⊕ Fin d → Bool
  | .inl _ => true
  | .inr b => (numberWords d).symm (code (slot e seed s r.1)) b

/-- Constant directory keys and direct wiring of the already compiled seed
packet words. The source packet frame is shared by all the output rows. -/
noncomputable def codedFrame : Frame σ (Pins (Row e first S) (S × Output e first × Fin w) d) :=
  let keys := (Frame.initial (id : σ → σ)).step fun r : Row e first S × (Unit ⊕ Fin d) =>
    .const (codedLiteral e first seed code r.1 r.2)
  parallelFrame keys packet

/-- A constant flag and fixed-width key for each native row. -/
theorem codedFrame_size : (codedFrame e first seed code packet).size ≤
    Fintype.card (Row e first S)*(1+d)+packet.size := by
  have h := Frame.step_size_le (Frame.initial (id : σ → σ))
    (fun r : Row e first S × (Unit ⊕ Fin d) => StatementCircuit.Expr.const (codedLiteral e first seed code r.1 r.2))
    1 (fun _ => le_rfl)
  simp only [Frame.initial_size,zero_add,Fintype.card_prod,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin,mul_one] at h
  unfold codedFrame
  rw [parallelFrame_size]
  exact Nat.add_le_add_right h _

private theorem coded_active (x : σ → Bool) (r : Row e first S) :
    (codedFrame e first seed code packet).eval x (.inl (r,.inl ())) = true := by
  simp [codedFrame,codedLiteral,StatementCircuit.Expr.eval]

/-- This row's enable and owner name are the actual ones in the physical directory. -/
theorem coded_owner (x : σ → Bool) (r : Row e first S) :
    owner ((codedFrame e first seed code packet).eval x) r = (code (slot e seed s r.1)).val := by
  simp [owner,codedFrame,codedLiteral,StatementCircuit.Expr.eval,value_encode]

private theorem coded_at (x : σ → Bool) (key : Fin (siteCapacity e s n)) :
    (schema e first S w).atSite ((codedFrame e first seed code packet).eval x) (code key).val =
      (schema e first S w).atSite ((frame (d := d) e first seed s packet).eval x) key.val := by
  have fit : siteCapacity e s n ≤ 2^d := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective code code.injective
  rw [Schema.atSite,Schema.atSite]
  apply List.filterMap_congr
  intro r _
  have h : (schema e first S w).read ((codedFrame e first seed code packet).eval x) r =
      (schema e first S w).read ((frame (d := d) e first seed s packet).eval x) r := by
    simp only [Schema.read,codedFrame,frame,parallelFrame_eval_inr]
  simp only [coded_active,active,coded_owner,owner_value e first seed s packet fit,true_and,Fin.val_inj,
    code.injective.eq_iff,h]

variable [NeZero D] {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool)
    (q : Counts e p bin perm) (oldSite : p.layout.Site ↪ Fin s) {ne np : ℕ}
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)

/-- The immutable seed packets form the exact main section on all real sewn
sites, with no live owner outside the directory's physical image. -/
theorem successor_section (x : σ → Bool)
    (words : ∀ a (z : Output e first), value (fun j => packet.eval x (a,z,j)) =
      (Packet.fieldList Packet.record (emitted e first (relativeRaw e p bin perm positive first q a edgeID portID)
        z.1))[z.2.val]?.getD 0) :
    (schema e first S w).Section ((codedFrame e first seed code packet).eval x)
      ((siteRows e p oldSite seed).trans (code.trans Fin.valEmbedding))
      (birthRows e p bin perm positive first q edgeID portID) := by
  have fit : siteCapacity e s n ≤ 2^d := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective code code.injective
  constructor
  · intro r _ _
    exact ⟨.inr ⟨r.1.1,r.1.2⟩,coded_owner e first seed code packet x r⟩
  · rintro (v|⟨a,v⟩)
    · exact (coded_at e first seed code packet x _).trans (at_old e first seed s packet fit x p oldSite v)
    · exact (coded_at e first seed code packet x _).trans
        (at_seed e first seed s packet fit x _ words a v)

section Compile

variable {k u C h : ℕ} (F : Fields (siteCapacity e s n) (edgeCapacity e k n) u C d h w σ)
    (counts : Frame σ (S × Option (Fin e.count) × Fin w))

/-- A single finite circuit, chosen before the geometry and histogram, realizes
the complete main section at the keys stored in the actual public field frame. -/
theorem exists_mainSection (hm : 0 < m) :
    ∃ f : Frame σ (Pins (Row e first S) (S × Output e first × Fin w) d),
      f.size ≤ Fintype.card (Row e first S)*(1+d) + (counts.size+(Views.frame F).size+6+Fintype.card S *
        ((adjustNodes e + BankCircuit.headerNodes D e.count m + PaidBox.nodeBound e + nodes e first) * (100*(w+1)^2))) ∧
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
          (schema e first S w).Section (f.eval x) (site.trans (F.sites.trans Fin.valEmbedding))
            (birthRows e p bin perm positive first q edge portID) := by
  obtain ⟨packets,hsize,hword⟩ := exists_seedPackets e first hm seed F counts
  refine ⟨codedFrame e first seed F.sites packets,
    (codedFrame_size e first seed F.sites packets).trans (Nat.add_le_add_left hsize _),?_⟩
  intro P _ bits p bin perm positive q oldSite oldEdge portID G site edge cell aux x rep hist prior payload M cap room
  exact successor_section e first seed F.sites packets p bin perm positive q oldSite edge portID x
    (hword p bin perm positive q oldSite oldEdge portID cell aux x rep hist prior payload M cap room)

end Compile

end Packing.Inherited.FrozenTape.Birth

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNodeProgram
section
/-! # Shared-input record emitter of one selected shortening node

The predecessor array, clipped band fields, current count array and next cable
directory all occur as fixed wire names. The new layer, seed checks and hook
suffix are generated by their actual gate lists on that same assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Node

open CellSparse Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open DirectoryCircuit InheritedBank CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m n s old np C C' d d' k k' w binBits : ℕ} [NeZero D] {K : Type*} [Field K]
variable (e : PaidIdentity K D m) (first : Fin D × Bool) (hm : 0 < m)
variable {A : Type} [Fintype A] (seed : A ↪ Fin n)
variable {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] (S : Schema R B)
variable (carried : Frame σ (Pins R B d'))
variable (oldF : Fields s old np C d k w σ)
variable (newF : Fields (siteCapacity e s n) (edgeCapacity e old n) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))
variable (counts : Frame σ (A × Option (Fin e.count) × Fin w))
variable (work extent : Fin s → Fin w → σ) (occupied : Fin old → σ) (ports : Fin np → Bool)
variable (successor : Fin (edgeCapacity e old n) → σ)

private noncomputable def layer := (LayerRows.exists_successor_layer.{_,_,0} e oldF newF cut work extent occupied ports successor).choose
private noncomputable def birth := (Birth.exists_mainSection e first seed newF counts hm).choose
private noncomputable def hook := HookTape.asTape (InheritedHook.native e seed newF counts cut successor)

local notation3 "lf" => layer e oldF newF cut work extent occupied ports successor
local notation3 "bf" => birth e first hm seed newF counts
local notation3 "hf" => hook e seed newF cut counts successor

/-- The actual four-way chronological node frame, with the selected three physical
writers fixed before any represented input network or histogram is specified. -/
noncomputable def frame := nodeFrame carried lf bf hf

/-- The carried and the three newly emitted public row rectangles. -/
noncomputable def schema (old np w : ℕ) := nodeSchema S (LayerRows.schema old D np w) (Birth.schema e first A w)
  (HookTape.schema old D w)

/-- Complete size bound of the uniform node emitter, charging every actual gate list. -/
theorem frame_size : (frame e first hm seed carried oldF newF cut counts work extent occupied ports successor).size ≤
    carried.size +
      ((LayerRows.budget e oldF newF cut work extent + lookupCost s (Fintype.card (Layer.Row old D np)) d d') +
      ((Fintype.card (Birth.Row e first A)*(1+d') + (counts.size+(Views.frame newF).size+6+
          Fintype.card A*((InheritedProfile.adjustNodes e + BankCircuit.headerNodes D e.count m + PaidBox.nodeBound e +
            BankJoint.nodes e first)*(100*(w+1)^2)))) +
        (counts.size+PackedDeckScore.queryCost (PackedDeckScore.batchBits (A × (Fin D × Bool)) (InheritedHook.Row old D)) d' w+
         cut.size+(Views.frame newF).size+1+Fintype.card (InheritedHook.Row old D)*(InheritedHook.nodes e*(100*(w+1)^2))))) := by
  simp only [frame,nodeFrame_size]
  have hl := (LayerRows.exists_successor_layer.{_,_,0} e oldF newF cut work extent occupied ports successor).choose_spec.1
  have hb := (Birth.exists_mainSection e first seed newF counts hm).choose_spec.1
  have hh := InheritedHook.native_size e seed newF counts cut successor
  rw [show (hf).size = (InheritedHook.native e seed newF counts cut successor).size from rfl]
  exact Nat.add_le_add_left (Nat.add_le_add hl (Nat.add_le_add hb hh)) _

variable (pop : PublicPopulation.Pins (Fin old) σ binBits w) (code : A ↪ Fin (2^binBits))
variable (perm : Fin D → Equiv.Perm A) (cuts : InheritedHook.ComputesCuts (m := m) pop code perm cut)
variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin old)
variable (bin : p.layout.Edge → Option A) (positive : p.layout.Edge → Bool)
variable (q : Counts e (densePack p slot) (CutCircuit.denseBin p.layout slot bin) perm)
variable (siteID : p.layout.Site ↪ Fin s) (portID : P ↪ Fin np) (states : p.layout.Site → Site)
variable (prior payload : p.layout.Site → ℕ) (position : e.Entry → ℕ)

private noncomputable abbrev packed := densePack p slot
private noncomputable abbrev labels := CutCircuit.denseBin p.layout slot bin
private noncomputable abbrev orient := positive ∘ (Names.denseSlot p.layout slot).symm
private noncomputable abbrev G := (output e (packed p slot) (labels p slot bin) perm (orient p slot positive) first q).layout
variable (cell : (G e first perm p slot bin positive q).Site → Fin C') (aux : (G e first perm p slot bin positive q).Site → ℕ)
local notation3 "p₀" => packed p slot
local notation3 "bin₀" => labels p slot bin
local notation3 "or₀" => orient p slot positive
local notation3 "oldID" => CutCircuit.denseRows p.layout slot
local notation3 "sID" => siteRows e p₀ siteID seed
local notation3 "eID" => outputRows e p₀ bin₀ perm or₀ first q oldID seed
local notation3 "name₀" => (fun a => (code a).val)
local notation3 "key" => (sID).trans (newF.sites.trans Fin.valEmbedding)
local notation3 "pieces" name => (fun v => Layer.orderedCuts p₀ oldID portID v e bin₀ perm name or₀ first q eID)

include cuts in
set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The exact ordered tape installed by this frame at every physical site of the selected
successor. The three fresh sections follow from true geometry, old populations, accepted
counts and measured cell loads. -/
theorem image (x : σ → Bool) (M U : ℕ)
    (h : HookTape.SourceData pop code perm e seed newF counts successor p slot bin positive first q siteID portID cell aux
      x prior payload M U)
    (hc : S.Section (carried.eval x) key (carriedRows e p₀ states))
    (previous : Views.EndpointData p.layout oldF siteID slot portID x)
    (hw : ∀ v, value (x ∘ work (siteID v)) = (states v).work)
    (he : ∀ v, value (x ∘ extent (siteID v)) = (states v).size)
    (hin : ∀ v, (states v).incoming = incoming p.layout v)
    (payloads : ∀ v, (states v).work ≤ payload v)
    (tileCap : ∀ t, localRecords (G e first perm p slot bin positive q) true
      (nextPrior e p₀ bin₀ perm or₀ first q prior) (nextPayload e p₀ bin₀ perm or₀ first q payload)
      (fun v => cell v = t) < 2^w)
    (used : ∀ i,x (occupied i) = true ↔ i ∈ Set.range oldID) (hp : ∀ i,ports i = true ↔ i ∈ Set.range portID)
    (name : A → ℕ := name₀) :
    (schema e first (A := A) S old np w).Image
      ((frame e first hm seed carried oldF newF cut counts work extent occupied ports successor).eval x) key
      (roundSites e p₀ bin₀ perm or₀ first q name position sID eID portID states (pieces name)) := by
  have hU : U < 2^w := (Nat.le_add_left _ _).trans_lt h.room
  have hr := LayerRows.saved_inputs e oldF newF cut work extent successor p slot bin perm positive first q siteID portID
    seed states prior payload pop code cuts name x h.population (fun a => (h.bins a).trans_lt hU) h.widths previous
    (Views.EndpointData.of_rep _ _ _ _ _ h.geometry) hw he h.enabled hin payloads cell tileCap
  have hl := (LayerRows.exists_successor_layer.{_,_,0} e oldF newF cut work extent occupied ports successor).choose_spec.2
    p₀ bin₀ perm name or₀ first q siteID oldID portID seed states prior payload x hr used hp
  have layerOk := LayerRows.successor_section e newF p₀ siteID seed ((lf).eval x)
    (fun v => ((pieces name) v).map (Slice.record (states v))) (by simpa only [layer,List.map_map,Function.comp_def] using hl)
  have birthOk := (Birth.exists_mainSection e first seed newF counts hm).choose_spec.2
    p₀ bin₀ perm or₀ q siteID oldID portID cell aux x h.geometry h.histogram prior payload M h.capacity
    (HookTape.sourceRoom_fits e first M U h.room).1
  have hookOk := HookTape.successor_section pop code perm cut e seed newF counts successor p slot bin positive first q
    siteID portID cell aux cuts x prior payload M U h
  have records : HookTape.records code perm e seed p slot bin positive first q siteID portID =
      terminalRows e p₀ bin₀ perm or₀ first q name sID eID portID := by
    funext v
    change SiteShape e p₀ A at v
    rcases v with v | ⟨a,(_ | t | ⟨i,v⟩)⟩ <;> rfl
  rw [records] at hookOk
  exact node_image_key e p₀ bin₀ perm or₀ first q name position sID eID portID states (pieces name) S
    (LayerRows.schema old D np w) (Birth.schema e first A w) (HookTape.schema old D w)
    carried lf bf hf key x hc layerOk birthOk hookOk

end Packing.Inherited.FrozenTape.Node

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNodeEnumeration
section
/-! # Changing the enumeration used by the physical frozen writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Node

open Crossing Shortening Shortening.SeedIntervals StaticRows DirectoryCircuit CellAddressCircuit VPVNP.VerifierNetwork
open scoped Classical

variable {D m n s old np C C' d d' k k' w : ℕ} [NeZero D] {K : Type*} [Field K]
    {e : PaidIdentity K D m} {first : Fin D × Bool} {hm : 0 < m}
    {A : Type} {left right : Fintype A} {seed : A ↪ Fin n}
    {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] {S : Schema R B}
    {carried : Frame σ (Pins R B d')} {oldF : Fields s old np C d k w σ}
    {newF : Fields (siteCapacity e s n) (edgeCapacity e old n) np C' d' k' w σ}
    {cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w)}
    {work extent : Fin s → Fin w → σ} {before : Fin old → σ} {used : Fin np → Bool}
    {after : Fin (edgeCapacity e old n) → σ} {x : σ → Bool} {V : Type*} {key : V ↪ ℕ} {states : V → Site}

/-- A count frame at the specified seed enumeration. Its wires keep their original names. -/
abbrev CountFrame {A σ : Type*} [Fintype σ] (f : Fintype A) (j w : ℕ) : Type _ := by
  letI := f
  exact Frame σ (A × Option (Fin j) × Fin w)

/-- The numerical rows and chronological order of the native node agree
when the same count gates are viewed with either seed enumeration. -/
theorem image_enumeration {l : CountFrame (σ := σ) left e.count w} {r : CountFrame (σ := σ) right e.count w}
    (counts : HEq l r)
    (image : letI := left
      (schema e first (A := A) S old np w).Image
        ((frame e first hm seed carried oldF newF cut l work extent before used after).eval x) key states) :
    letI := right
    (schema e first (A := A) S old np w).Image
      ((frame e first hm seed carried oldF newF cut r work extent before used after).eval x) key states := by
  have same : left = right := Subsingleton.elim _ _
  subst right
  cases counts
  exact image

end Packing.Inherited.FrozenTape.Node

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenVirtualStage
section
/-! # Real normalized-stage record and public endpoint inputs for the virtual source

Each selected normalized combining stage obtains its expanded singleton cap from
the children's true geometric record-factor certificate. Its public predecessor
receipt supplies the old bins and widths, and its successor endpoint directory
supplies the actual fixed virtual-site pointers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Stage

open Cover Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Packing Packing.Inherited Packing.InheritedHook Packing.InheritedBank Packing.DirectoryCircuit
open CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork Epoch Epoch.Round
open scoped Classical

variable {D m k d d' sites n np C pbits kbits bbits w : ℕ} [NeZero D]
variable {I P K Bin : Type} [Fintype I] [Fintype P] [Fintype Bin] [Field K] {bits : P → ℕ}
variable {child : Fin k → PlacedPack D P bits K I d} (s : Stage m Bin d' child) (e : PaidIdentity K D m)
variable (q : s.Index e) (data : ∀ i, RecordData (child i).pack.layout)
private abbrev Seed (I Bin : Type) (d' : ℕ) := (I → Deck (d'+1)) × Bin
variable {σ : Type*} [Fintype σ]
variable (pop : PublicPopulation.Pins (Fin s.rowCount) σ bbits w) (col : Columns σ s.rowCount D w)
variable (code : Seed I Bin d' ↪ Fin (2^bbits)) (seed : Seed I Bin d' ≃ Fin n)
variable (oldSite : (raw child).layout.Site ↪ Fin sites) (portID : Fin k × P ↪ Fin np)
variable (dummy : Fin (edgeCapacity e s.rowCount n) → SiteShape e s.input (Seed I Bin d'))
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e s.rowCount n) np C pbits kbits w σ)
variable (literal : Bool → σ) (counts : Frame σ (Seed I Bin d' × Option (Fin e.count) × Fin w))
variable (occupied : Fin (edgeCapacity e s.rowCount n) → σ)
local notation3 "sID" => siteRows e s.input oldSite seed.toEmbedding
local notation3 "eID" => outputRows e s.input s.label s.perm s.orient (0,false) q
  (CutCircuit.denseRows (raw child).layout s.slot) seed.toEmbedding
local notation3 "G₀" => (s.result e q).pack.layout

/-- The true per-stage certificate and old child bounds give the whole singleton-cell
source receipt. All current owner and auxiliary-width fields use only two literal pins. -/
theorem frozenVirtualSourceData (x : σ → Bool) (lit : ∀ b,x (literal b) = b)
    (old : Ready e pop col code seed (raw child) s.bin s.positive oldSite s.slot dummy x)
    (ends : Views.EndpointData G₀ F sID eID portID x) (enabled : ∀ r,x (occupied r) = true ↔ r ∈ Set.range eID)
    (hist : ∀ a i,value (fun j => counts.eval x (a,i,j)) = i.elim (s.matched a) (q a).val)
    {factor T B : ℕ} (cert : s.RecordFactor e factor) (hT : 0 < T)
    (childCap : ∀ i,RecordsWithin (child i) (data i) true T)
    (pool : ∀ a,count s.input.layout s.label a ≤ B)
    (room : HookTape.sourceRoom e (0,false) (loadMultiplier e*factor*k*T) B < 2^w) :
    HookTape.SourceData pop code s.perm e seed.toEmbedding (Views.literalFields F literal) counts occupied
      (raw child) s.slot s.bin s.positive (0,false) q oldSite portID sID (fun _ => 0) x
      (fun v => (data v.1).prior v.2) (fun v => (data v.1).payload v.2) (loadMultiplier e*factor*k*T) B := by
  have cap := s.bankRecordData_within e q data cert true T hT childCap
  refine HookTape.virtualSourceData pop code s.perm e seed.toEmbedding F literal counts occupied
    (raw child) s.slot s.bin s.positive (0,false) q oldSite portID
    (fun v => productAddress d' ((s.result e q).site v)) x lit _ _ _ B old.population old.widths ?_
    ends enabled hist ?_ room
  · intro a
    exact (CutCircuit.dense_count (raw child).layout s.slot s.bin a).symm.le.trans (pool a)
  · intro t
    exact (Nat.le_add_left _ 1).trans (cap t)

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSelectedNodeCost
section
/-!
# Size of a selected combining node

The selector, the dense successor directory, the conjunction of child flags,
and every physical histogram input fit one linear row-count factor times a
polynomial in the address length. The coefficients depend on the prepared
stage and on the permitted polynomial payload width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SelectedNodeCost

open Cover Cover.Frame Cover.AddressCircuit Hecke Crossing Epoch Shortening Catalog StaticRows
open PreparedBins Framed PublicSegments PublicRelative PublicPopulation PublicParallel
open Packing DirectoryCircuit PublicDirectory BankCircuit VPVNP.VerifierNetwork PublicDenseReceipt
open BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

/-- The exact post-selection summand in the gate bound of `selectedReceipt_frames`. -/
def backend (bins bank q n C p F s k V E seeds d l : ℕ) : ℕ :=
  (1 + k*E*(C*(d+1)^p) + k*E*Nat.clog 2 bins*(2*bins+1) + 1) +
    seeds*(bank + 90*q*(d+2*n+1)) + (k*V+k*E+seeds+1)*F*l^s

private theorem lane {r R L p e x b : ℕ} (c : ℕ) (hr : r ≤ R) (hL : 1 ≤ L)
    (hx : x ≤ b*L) (hp : p ≤ e) :
    r*c*x^p ≤ (R*L^e)*(c*b^p) := by
  calc
    _ ≤ R*c*(b*L)^p := Nat.mul_le_mul (Nat.mul_le_mul_right _ hr) (Nat.pow_le_pow_left hx _)
    _ = (R*L^p)*(c*b^p) := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL hp))

/-- The front-end bound and the actual directory callback yield one joint
budget, including the tree conjunction cost and the exact number of guessed
histogram bits. The selected backend word bound is large enough for both its
address key and its paid-count key. -/
theorem bound_le (a : FrontCosts) (kinds bins bank terms q n G g C p F s : ℕ) :
    ∃ A e : ℕ, ∀ (k V E w data lev d vol T seeds : ℕ),
      k*V ≤ T → k*E ≤ T → w ≤ Nat.clog 2 (T+1) → lev+1 ≤ Nat.clog 2 vol+2 →
      lev+1 = d+2*n → data ≤ G*(lev+1+2*n+1)^g → seeds = vol*bins →
      ∃ l : ℕ, d+1 ≤ l ∧
        Nat.clog 2 (seeds+k*E)+(Nat.clog 2 bins+keyWidth q (d+2*n))+w+1 ≤ l ∧
        w+Nat.clog 2 (terms+1)+1 ≤ l ∧
        a.bound k V E w data kinds q (lev+1) n vol T +
          backend bins bank q n C p F s k V E seeds d l + (2*k+4) + seeds*terms*w ≤
          (k*V+2*(k*E)+k*(vol+1)+seeds+1)*A*(Nat.clog 2 (T+vol+2)+1)^e := by
  obtain ⟨A₀,e₀,front⟩ := a.bound_le kinds q n G g
  let B := Nat.clog 2 (bins+1) + Nat.clog 2 bins + Nat.clog 2 (terms+1) + 360*q + 10
  let e := max e₀ (max p (max s 1))
  let A := A₀ + C*4^p + Nat.clog 2 bins*(2*bins+1) + bank+360*q + F*B^s + terms + 8
  refine ⟨A,e,?_⟩
  intro k V E w data lev d vol T seeds hv hr hw hdepth hlevel hdata hs
  let L := Nat.clog 2 (T+vol+2)+1
  let R := k*V+2*(k*E)+k*(vol+1)+seeds+1
  let U := R*L^e
  have hL : 1 ≤ L := Nat.le_add_left _ _
  have h1 : 1 ≤ e := by dsimp [e]; omega
  have hp : p ≤ e := by dsimp [e]; omega
  have hs' : s ≤ e := by dsimp [e]; omega
  have hfront := front k V E w data (lev+1) vol T hv hr hw hdepth hdata
  have hR : 1 ≤ R := Nat.le_add_left _ _
  have hRU : R ≤ U := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hL)
  have hrows : k*E ≤ R := by dsimp [R]; omega
  have hseeds : seeds ≤ R := by dsimp [R]; omega
  have hk : k ≤ R := by dsimp [R]; rw [Nat.mul_add, Nat.mul_one]; omega
  have hfront' : a.bound k V E w data kinds q (lev+1) n vol T ≤ U*A₀ := by
    have hx : k*V+2*(k*E)+k*(vol+1)+1 ≤ R := by dsimp [R]; omega
    have hy := Nat.mul_le_mul_right A₀ (Nat.mul_le_mul hx
      (Nat.pow_le_pow_right hL (le_max_left e₀ (max p (max s 1)))))
    apply hfront.trans
    simpa only [U,e,L,Nat.mul_right_comm _ A₀] using hy
  have hbits : w ≤ L := hw.trans ((Nat.clog_mono_right 2 (by omega : T+1 ≤ T+vol+2)).trans (Nat.le_succ _))
  have hlogvol := Nat.clog_mono_right 2 (by omega : vol ≤ T+vol+2)
  have hdeep : d+2*n+1 ≤ 4*L := by dsimp [L]; omega
  have hd : d+1 ≤ 4*L := by omega
  have hkey : keyWidth q (d+2*n) ≤ 360*q*L := by
    change q*(30*(d+2*n+1)*3) ≤ _
    calc
      _ = 90*q*(d+2*n+1) := by ring
      _ ≤ 90*q*(4*L) := Nat.mul_le_mul_left _ hdeep
      _ = _ := by ring
  have hsort : Nat.clog 2 (seeds+k*E) ≤ Nat.clog 2 (bins+1)+L := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    have hcap : seeds+k*E ≤ (bins+1)*(T+vol+2) := by rw [hs]; nlinarith only [hr]
    exact hcap.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) ((Nat.le_pow_clog (by decide) _).trans
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_succ _))))
  have hbank := Nat.le_mul_of_pos_right (Nat.clog 2 bins) hL
  have hterms := Nat.le_mul_of_pos_right (Nat.clog 2 (terms+1)) hL
  have hsort' := Nat.le_mul_of_pos_right (Nat.clog 2 (bins+1)) hL
  let l := B*L
  have hbackend :
      d+1 ≤ l ∧ Nat.clog 2 (seeds+k*E)+(Nat.clog 2 bins+keyWidth q (d+2*n))+w+1 ≤ l ∧
        w+Nat.clog 2 (terms+1)+1 ≤ l := by
    simp only [l,B,Nat.add_mul]
    omega
  refine ⟨l,hbackend.1,hbackend.2.1,hbackend.2.2,?_⟩
  have hreader := lane C hrows hL hd hp
  have hbin := Nat.mul_le_mul_right (Nat.clog 2 bins*(2*bins+1)) (hrows.trans hRU)
  have hseed := Nat.mul_le_mul_right bank (hseeds.trans hRU)
  have hcoord := lane (90*q) hseeds hL hdeep h1
  have hbe : k*V+k*E+seeds+1 ≤ R := by dsimp [R]; omega
  have htable := lane F hbe hL (show l ≤ B*L from le_rfl) hs'
  have hwords := lane terms hseeds hL (show w ≤ 1*L by simpa using hbits) h1
  simp only [pow_one, Nat.mul_one] at hcoord hwords
  change _ ≤ U*_ at hreader hcoord htable hwords
  have hflags := hk.trans hRU
  have hunit := hR.trans hRU
  calc
    _ ≤ U*A := by
      unfold backend
      dsimp only [A]
      nlinarith only [hfront',hreader,hbin,hseed,hcoord,htable,hwords,hflags,hunit]
    _ = _ := by dsimp only [U,R,L]; ring

universe u

variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)

set_option maxHeartbeats 2100000 in
/-- An actual selected frame with its gate, validity-flag and count-input
budget. Its full receipt for the physical successor is retained. The choice
of the frame precedes the expanded bound `T`, so one can use any such bound,
including an exponential of the word length. -/
theorem selectedReceipt_envelope (hm : 0 < m) (G g : ℕ) :
    ∃ P₀ cut A p : ℕ, 0 < P₀ ∧
      ∀ {P : Type} {bits : P → ℕ} (lev d k : ℕ) (_ : src.floor ≤ lev) (_ : 1 ≤ d)
        (level : lev+1 = d+2*src.word) (hk : 0 < k) (_ : cut ≤ lev+1+2*src.word)
        {Data : Type} [Fintype Data] (V E seeds W w : ℕ)
        (field : FieldBit (↥S) (Cube D) (lev+2*src.word+1) → Data)
        (seed : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds),
        let vol := Fintype.card (Cube D → Deck (lev+1))
        P₀ < 2^w → W < 2^w → packRunWidth vol P₀ k W ≤ w →
        k*V ≤ 2^w → seeds ≤ 2^w → siteCapacity e (k*V) seeds ≤ 2^w →
        edgeCapacity e (k*E) seeds ≤ 2^w → Nat.clog 2 (widthMultiplier e*(k*W)+1) ≤ w →
        ∃ f : Frame ((Fin k × (Fin E ⊕ Raw Data V E w w)) ⊕ Words (Seed src.bins lev) e.count w)
          (Result src.bins e d src.word k V E seeds w),
          (∀ T : ℕ, k*V ≤ T → k*E ≤ T → w ≤ Nat.clog 2 (T+1) →
            Fintype.card Data ≤ G*(lev+1+2*src.word+1)^g →
            f.size + (2*k+4) + Fintype.card (Words (Seed src.bins lev) e.count w) ≤
              (k*V+2*(k*E)+k*(vol+1)+seeds+1)*A*(Nat.clog 2 (T+vol+2)+1)^p) ∧
          ∀ (child : Fin k → PlacedPack D P bits K (Cube D) (lev+2*src.word))
            (site : ∀ i, (child i).pack.layout.Site ↪ Fin V) (row : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
            (dummy : ∀ i, Fin E → (child i).pack.layout.Site)
            (x : Fin k × (Fin E ⊕ Raw Data V E w w) → Bool),
            (∀ i, Catalog.PlacedAt S h (child i)) →
            (∀ i j, x (i,.inl j) = true ↔ j ∈ Set.range (row i)) →
            (∀ i, SegmentReady S (child i).pack.layout (site i) (row i) (dummy i) (child i).site field
              (child i).charged (fun j => x (i,.inr j))) →
            (∀ i, (∑ c, (child i).pack.layout.width c) ≤ W) →
            NodeReads src level hk seed child site row dummy x f := by
  obtain ⟨P₀,cut,a,C,b,F,s,hP,build⟩ := selectedReceipt_frames src hm
  let q := Fintype.card (Cube D)
  let bins := Fintype.card src.bins.Bin
  let bank := (sitePattern (n := src.word) src.bins).bins
  obtain ⟨A,p,cost⟩ := bound_le a (Fintype.card src.bins.types) bins bank e.count q src.word G g C b F s
  refine ⟨P₀,cut,A,p,hP,?_⟩
  intro P bits lev d k hd hpos level hk hcut Data instData V E seeds W w field seed vol den fits run hv hn hs he hw
  obtain ⟨f,gate,read⟩ := build (P := P) (bits := bits) lev d k hd hpos level hk hcut V E seeds W w
    field seed den fits run hv hn hs he hw
  refine ⟨f,?_,read⟩
  intro T hV hE width data
  have hdepth := depth_le_clog_tiles (Cube D) (lev+1)
  have hseed : Fintype.card (Seed src.bins lev) = seeds := by
    simpa only [Fintype.card_fin] using Fintype.card_congr ((seedLevel level).trans seed)
  have hvol : seeds = vol*bins := by simpa only [Seed,Fintype.card_prod] using hseed.symm
  have words : Fintype.card (Words (Seed src.bins lev) e.count w) = seeds*e.count*w := by
    simp only [Words,Fintype.card_prod,Fintype.card_fin,hseed,Nat.mul_assoc]
  obtain ⟨l,hd',hkey,hterms,ineq⟩ := cost k V E w (Fintype.card Data) lev d vol T seeds hV hE width
    hdepth level data hvol
  have hg := gate T l hE width hd' hkey hterms
  rw [words]
  exact (Nat.add_le_add_right (Nat.add_le_add_right hg (2*k+4)) _).trans ineq

end Packing.SelectedNodeCost

end BorderVNP
end Computability
end OAI
end
