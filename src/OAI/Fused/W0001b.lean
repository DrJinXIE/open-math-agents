-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.BorderVNP.PackedInheritedLayerPhysical
import OAI.Computability.BorderVNP.PackedInheritedLayerCuts
import OAI.Computability.BorderVNP.PackedBankInheritedScalarBounds
import OAI.Fused.B0365
import OAI.Fused.B0375x0
import OAI.Fused.B0378x0
import OAI.Computability.BorderVNP.PackedInheritedLayerActive
import OAI.Fused.B0360
import OAI.Fused.B0284x2
import OAI.Fused.B0366a
import OAI.Fused.B0194x2
import OAI.Computability.BorderVNP.PackedInheritedRoundValue

-- SOURCE OAI.Computability.BorderVNP.PackedInheritedLayerFreeze
section
/-! # Fixed circuit freezing every retained interval on a physical branch

Old interval spans and offsets come from the public cut circuit. The complete
emitted nine-word row reads the real old and successor singleton-cell starts.
A bound on the actual expanded load discharges every numerical field guard.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open InheritedBank CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

/-- Public output of one fixed-slot inherited row. -/
abbrev Output (d w : ℕ) := Unit ⊕ (Fin d ⊕ (Fin 9 × Fin w))

variable {D m s old np seeds C C' d d' k k' w : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {σ : Type*} [Fintype σ]
variable (oldF : CellAddressCircuit.Fields s old np C d k w σ)
variable (newF : CellAddressCircuit.Fields (siteCapacity e s seeds) (edgeCapacity e old seeds) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))
variable (work extent : Fin s → Fin w → σ)
variable (occupied : Fin old → σ) (portUsed : Fin np → Bool) (successor : Fin (edgeCapacity e old seeds) → σ)
local notation3 "src₀" => inputs e oldF newF cut work extent occupied portUsed successor

/-- The structural source assumptions name only upstream physical fields and local
size bounds. Site tables and branch profiles remain universally quantified. -/
structure RealInputs {P : Type*} {A : Type} [Fintype P] {bits : P → ℕ} [Fintype A] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (binName : A → ℕ)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (siteID : p.layout.Site ↪ Fin s) (oldID : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np) (seed : A ↪ Fin seeds)
    (states : p.layout.Site → Site) (prior payload : p.layout.Site → ℕ) (x : σ → Bool) : Prop where
  /-- The old endpoint and width pins correspond to this sparse physical presentation. -/
  previous : Views.EndpointData p.layout oldF siteID oldID portID x
  /-- The successor endpoint and width pins name the actual chosen sewn branch. -/
  current : Views.EndpointData (output e p bin perm positive first q).layout newF (siteRows e p siteID seed)
    (outputRows e p bin perm positive first q oldID seed) portID x
  /-- No virtual old-site incidence array overflows the word field. -/
  oldFits : ∀ v, incoming p.layout v < 2^w
  /-- No virtual successor incidence array overflows the field. -/
  newFits : ∀ v, incoming (output e p bin perm positive first q).layout v < 2^w
  /-- The site-work directory stores the full persistent old work. -/
  workRead : ∀ v, value (x ∘ work (siteID v)) = (states v).work
  /-- The extent column stores the old site's work and current incidence. -/
  extentRead : ∀ v, value (x ∘ extent (siteID v)) = (states v).size
  /-- Values furnished by the actual clipped interval pass. -/
  cuts : ∀ z b a, value (fun j => cut.eval x ((oldID z,b),a,j)) =
    a.read (priorDescriptor (m := m) p bin perm binName z b)
  /-- Occupancy of the complete successor edge directory. -/
  success : ∀ i, x (successor i) = true ↔ i ∈ Set.range (outputRows e p bin perm positive first q oldID seed)
  /-- The old intrinsic program has the canonical incoming extent. -/
  incomingSize : ∀ v, (states v).incoming = incoming p.layout v
  /-- Cumulative payload accounts for the old work. -/
  oldWork : ∀ v, (states v).work ≤ payload v
  /-- Every retained site belongs to a true expanded tile within the word field. -/
  room : ∀ v : p.layout.Site, ∃ test : (output e p bin perm positive first q).layout.Site → Prop,
    test (.inl v) ∧ localRecords (output e p bin perm positive first q).layout true
      (nextPrior e p bin perm positive first q prior) (nextPayload e p bin perm positive first q payload) test < 2^w

/-- One gate list freezes all old interval commands for every accepted geometric
branch. The evaluator receives only current physical registers and the two
site-prefix lookups. Each active slot emits exactly nine tagged packet fields. -/
theorem exists_frozen :
    ∃ f : Frame σ (Row old D np × Output d w),
      f.size ≤ (table e oldF newF cut work extent).size +
        Fintype.card (Row old D np)*(1+d+6*w)*(30*d+16) + 1 +
        Fintype.card (Row old D np)*(4500*(w+1)^2) ∧
      (∀ x r, f.eval x (r,.inl ()) = (src₀).eval x (r,.inl ())) ∧
      (∀ x r j, f.eval x (r,.inr (.inl j)) = (src₀).eval x (r,.inr (.inl j))) ∧
      ∀ {P : Type*} [Fintype P] {bits : P → ℕ} {A : Type} [Fintype A] (p : Pack D P bits K)
        (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (binName : A → ℕ)
        (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
        (siteID : p.layout.Site ↪ Fin s) (oldID : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np) (seed : A ↪ Fin seeds)
        (states : p.layout.Site → Site) (prior payload : p.layout.Site → ℕ) (x : σ → Bool),
        RealInputs e oldF newF cut work extent successor p bin perm binName positive first q
          siteID oldID portID seed states prior payload x →
        ∀ (v : p.layout.Site) (r : LayerRow p v),
          let row := name p oldID portID v r
          let newID := outputRows e p bin perm positive first q oldID seed
          let slice := layerSlice e p bin perm binName positive first q v oldID newID portID r
          List.ofFn (fun i => (kind i,value (fun j => f.eval x (row,.inr (.inr (i,j)))))) =
            marked (slice.record (states v)) := by
  obtain ⟨f,hf,hactive,howner,fields⟩ := emit d w (src₀)
  refine ⟨f,?_,hactive,howner,?_⟩
  · have hs := inputs_size e oldF newF cut work extent occupied portUsed successor
    omega
  · intro P _ bits A _ p bin perm binName positive first q siteID oldID portID seed states prior payload x h v r row newID slice
    have hr := input_command e oldF newF cut work extent occupied portUsed successor p bin perm binName positive first q
      siteID oldID portID seed h.previous h.current h.oldFits h.newFits states h.workRead h.extentRead h.cuts h.success v r
    obtain ⟨test,hv,cap⟩ := h.room v
    have fits := command_room e p bin perm binName positive first q v oldID newID portID r (states v)
      prior payload (h.incomingSize v) (h.oldWork v) test hv cap _ hr
    exact (fields x row fits.1 fits.2.1 fits.2.2).trans (congrArg marked hr)

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNineWords
section
/-! # Nine-word interval commands as frozen site records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.NineWords

open VPVNP.VerifierNetwork ParseBatchSort

variable {R σ : Type*} {d w : ℕ}

/-- The public source order and the nine static relocation roles of interval commands. -/
def schema (rows : List R) (w : ℕ) : Schema R (R × Fin 9 × Fin w) where
  rows := rows
  tags _ := List.ofFn Layer.kind
  width _ := w
  pin r i j := (r,i,j)

/-- Coordinate wiring from a frozen tape pin to its scalar, flag, or owner in the interval frame. -/
def pin : Pins R (R × Fin 9 × Fin w) d → R × Layer.Output d w
  | .inl (r,.inl ()) => (r,.inl ())
  | .inl (r,.inr j) => (r,.inr (.inl j))
  | .inr (r,i,j) => (r,.inr (.inr (i,j)))

variable [Fintype σ] [Fintype R] (f : Frame σ (R × Layer.Output d w))

/-- Present the nine-word emitter as a frozen tape without copying any gate. -/
noncomputable def adapt : Frame σ (Pins R (R × Fin 9 × Fin w) d) := f.select pin

/-- Relabeling the output pins adds no gates. -/
@[simp] theorem adapt_size : (adapt f).size = f.size := by simp [adapt]

/-- The frozen schema reads the nine emitted fields with their actual relocation roles. -/
theorem read (rows : List R) (x : σ → Bool) (r : R) :
    (schema rows w).read ((adapt f).eval x) r =
      List.ofFn (fun i => (Layer.kind i,value (fun j => f.eval x (r,.inr (.inr (i,j)))))) := by
  apply List.ext_getElem
  · simp only [Schema.read,schema,List.length_ofFn]
  · intro i _ _
    simp only [Schema.read,schema,List.getElem_ofFn,adapt,Frame.select_eval,pin]
    apply Prod.ext
    · change (List.ofFn Layer.kind)[i]'_ = _
      rw [List.getElem_ofFn]
    · rfl

private theorem filterRead {A B : Type*} (rows : List A) (en : A → Bool) (get : A → B) :
    (rows.filterMap fun r => if en r then some (get r) else none) = (rows.filter en).map get := by
  induction rows with
  | nil => rfl
  | cons r rows ih => cases h : en r <;> simp [h,ih]

/-- Filter the actual owner and enable pins and read every scalar of each resulting row.
The outer list retains all command boundaries. -/
theorem atSite (rows : List R) (x : σ → Bool) (key : ℕ) :
    (schema rows w).atSite ((adapt f).eval x) key =
      (rows.filter (fun r => f.eval x (r,.inl ()) &&
        decide (value (fun j => f.eval x (r,.inr (.inl j))) = key))).map
        (fun r => List.ofFn fun i => (Layer.kind i,value fun j => f.eval x (r,.inr (.inr (i,j))))) := by
  rw [← filterRead,Schema.atSite]
  apply List.filterMap_congr
  intro r _
  simp only [owner,adapt,Frame.select_eval,pin,Bool.and_eq_true,decide_eq_true_eq]
  congr 2
  exact read f rows x r

end Packing.Inherited.FrozenTape.NineWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomBoxScalars
section
/-! # Frozen public scalar fields at the original repeated grid

The public reference carries its real stride even for zero copies. Each
equality carries the full original word width even when its repeated word is
empty. Inclusive ends, together with the copy capacity, bound these fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomRepeat

open Crossing Inherited CellSparse
open scoped Classical
open private rowEnd wideEnd from OAI.Fused.B0375x0

variable {D qe qa : ℕ} {A : Type} [Fintype A] {width : A → ℕ}
variable (N : Network D A width) (edges : N.Edge ↪ Fin qe) (ports : A ↪ Fin qa) (v : N.Site)
variable (copies capFine stride : ℕ) (box : List Factor)
local notation "s₀" => bornWith N edges ports v copies capFine stride box

/-- Every native frozen integer is controlled by the total bank size, the
one-copy stride, the number of copies and the fixed box opcode tag. -/
theorem bornWith_scalarBound (fits : capFine+incoming N v ≤ stride) :
    (s₀).ScalarBound (max 2 (max copies (max stride (s₀).size))) := by
  intro a ha
  obtain ⟨r,hr,ha⟩ := List.mem_flatMap.mp ha
  simp only [Site.rows,bornWith,List.reverse_singleton,List.flatten_cons,List.flatten_nil,List.append_nil,
    List.singleton_append,List.mem_cons] at hr
  change a.2 ≤ max 2 (max copies (max stride (copies*stride+incoming (wide N copies) v)))
  rcases hr with rfl | hr
  · change a ∈ [(.plain,2),(.boxID,0),(.bitAddress,0),(.plain,copies),(.plain,stride)] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> omega
  · obtain ⟨z,_,rfl⟩ := List.mem_map.mp hr
    have he := rowEnd N edges ports v z
    have hw := wideEnd N edges ports v copies z
    change a ∈ [(.plain,1),(.plain,copies),(.plain,rowWidth N v z),
      (.bitAddress,capFine+oneStart N edges ports v z),(.plain,stride),(.plain,1),
      (.bitAddress,copies*stride+wideStart N edges ports v copies z),(.plain,rowWidth N v z),(.plain,1)] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> omega

end Packing.BottomRepeat

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenLayerTape
section
/-! # Complete immutable tie records on a physical shortening branch

The source rectangle covers cable bands at their incident sites, including loop bands exactly
once, and attached ports. The emitter computes the nine scalars from the physical old and
successor addresses. The final site lookup names every surviving row in the successor directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.LayerRows

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open InheritedBank CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m s old np seeds C C' d d' k k' w : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {σ : Type*} [Fintype σ]
variable (oldF : CellAddressCircuit.Fields s old np C d k w σ)
variable (newF : CellAddressCircuit.Fields (siteCapacity e s seeds) (edgeCapacity e old seeds) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))
variable (work extent : Fin s → Fin w → σ)
variable (occupied : Fin old → σ) (portUsed : Fin np → Bool) (successor : Fin (edgeCapacity e old seeds) → σ)
local notation3 "rows" => Layer.Row old D np
local notation3 "src" => Layer.inputs e oldF newF cut work extent occupied portUsed successor

/-- All reserved endpoint-band and port slots, in the public rectangle order. -/
noncomputable def rectangle (old D np : ℕ) : List (Layer.Row old D np) :=
  (List.finRange (Fintype.card (Layer.Row old D np))).map Layer.order.symm

/-- The immutable schema of the new tie block, before splicing in previous layers. -/
noncomputable def schema (old D np w : ℕ) := NineWords.schema (rectangle old D np) w

private theorem active_owner {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
    (siteID : p.layout.Site ↪ Fin s) (oldID : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np) (x : σ → Bool)
    (h : Views.EndpointData p.layout oldF siteID oldID portID x)
    (used : ∀ i, x (occupied i) = true ↔ i ∈ Set.range oldID)
    (ports : ∀ i, portUsed i = true ↔ i ∈ Set.range portID) (r : rows) (on : (src).eval x (r,.inl ()) = true) :
    ∃ v, value (fun j => (src).eval x (r,.inr (.inl j))) = (oldF.sites (siteID v)).val := by
  have ho : value (fun j => (src).eval x (r,.inr (.inl j))) = value (x ∘ oldF.ptr (Layer.endpoint r)) := by
    simp only [Layer.inputs,Frame.subst_eval,Layer.source_owner,Layer.tableFields,Layer.table,Frame.withInput_eval_inl,
      Function.comp_def]
  rw [ho]
  rcases r with ⟨⟨i,b⟩,side⟩ | i
  · simp only [Layer.inputs,Frame.subst_eval,Layer.source_live,Layer.tableFields,Layer.table,Frame.withInput_eval_inl]
      at on
    obtain ⟨z,rfl⟩ := (used _).mp on.1
    cases side
    · exact ⟨p.layout.dst z,h.dst z⟩
    · exact ⟨p.layout.src z,h.src z⟩
  · simp only [Layer.inputs,Frame.subst_eval,Layer.source_port_live,Layer.tableFields] at on
    obtain ⟨a,rfl⟩ := (ports _).mp on
    exact ⟨p.layout.attach a,h.attach a⟩

variable [NeZero D]

/-- Contract of the physical interval emitter for all real geometric inputs. Every enabled row
has an attained owner. Its per-site records include all nine tagged scalars in source order. -/
def Realizes {z : ℕ} (code : Fin s ↪ Fin (2^z)) (f : Frame σ (Pins rows (rows × Fin 9 × Fin w) z)) : Prop :=
  ∀ {P : Type*} [Fintype P] {bits : P → ℕ} {A : Type} [Fintype A] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (binName : A → ℕ)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (siteID : p.layout.Site ↪ Fin s) (oldID : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np) (seed : A ↪ Fin seeds)
    (states : p.layout.Site → Site) (prior payload : p.layout.Site → ℕ) (x : σ → Bool),
    Layer.RealInputs e oldF newF cut work extent successor p bin perm binName positive first q
      siteID oldID portID seed states prior payload x →
    (∀ i, x (occupied i) = true ↔ i ∈ Set.range oldID) →
    (∀ i, portUsed i = true ↔ i ∈ Set.range portID) →
    (schema old D np w).Block (f.eval x) (fun v => (code (siteID v)).val)
      (fun v => (Layer.orderedCuts p oldID portID v e bin perm binName positive first q
        (outputRows e p bin perm positive first q oldID seed)).map (fun sl => marked (sl.record (states v))))

/-- Total gate bound for the two site tables, branch cut lookups and the nine scalar emitters. -/
noncomputable def budget := (Layer.table e oldF newF cut work extent).size +
    Fintype.card rows*(1+d+6*w)*(30*d+16) + 1 + Fintype.card rows*(4500*(w+1)^2)

/-- One fixed physical frame freezes all inherited commands under the old site keys. -/
theorem exists_layer :
    ∃ f, f.size ≤ budget e oldF newF cut work extent ∧
      Realizes e oldF newF cut work extent occupied portUsed successor oldF.sites f := by
  obtain ⟨f,size,active,ownerBit,words⟩ := Layer.exists_frozen e oldF newF cut work extent occupied portUsed successor
  refine ⟨NineWords.adapt f,by simpa only [budget,NineWords.adapt_size] using size,?_⟩
  intro P _ bits A _ p bin perm binName positive first q siteID oldID portID seed states prior payload x h used ports
  constructor
  · intro r _ en
    simp only [NineWords.adapt,Frame.select_eval,NineWords.pin,active] at en
    simpa only [owner,NineWords.adapt,Frame.select_eval,NineWords.pin,ownerBit] using
      active_owner e oldF newF cut work extent occupied portUsed successor p siteID oldID portID x
        h.previous used ports r en
  · intro v
    rw [schema,NineWords.atSite]
    have orderEq := Layer.selectedAt_names e oldF newF cut work extent occupied portUsed successor
      p siteID oldID portID h.previous used ports v
    simp only [rectangle,List.filter_map,Function.comp_def,active,ownerBit]
    simp only [Layer.selectedAt] at orderEq
    rw [orderEq,Layer.orderedCuts,List.map_ofFn,List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    exact words p bin perm binName positive first q siteID oldID portID seed states prior payload x h v
      (Layer.index p oldID portID v i)

/-- The successor's actual code on the prefix occupied by retained sites. -/
noncomputable def retainedCode : Fin s ↪ Fin (2^d') :=
  (Fin.castAddEmb (seeds * Fintype.card (TemplateSite e))).trans newF.sites

/-- One fixed frozen-tape frame names its nine-word records directly in the successor site
directory. The extra batch translates only owner keys and leaves the immutable fields in place. -/
theorem exists_successor_layer :
    ∃ f, f.size ≤ budget e oldF newF cut work extent + lookupCost s (Fintype.card rows) d d' ∧
      Realizes e oldF newF cut work extent occupied portUsed successor (retainedCode e newF) f := by
  obtain ⟨f,hf,real⟩ := exists_layer e oldF newF cut work extent occupied portUsed successor
  let next := retainedCode e newF
  refine ⟨(rekey oldF.sites next).subst f,?_,?_⟩
  · rw [Frame.subst_size]
    exact Nat.add_le_add hf (rekey_size _ _)
  · intro P _ bits A _ p bin perm binName positive first q siteID oldID portID seed states prior payload x h used ports
    have he : ((rekey oldF.sites next).subst f).eval x = (rekey oldF.sites next).eval (f.eval x) := by
      funext z; rw [Frame.subst_eval]
    rw [he]
    exact (real p bin perm binName positive first q siteID oldID portID seed states
      prior payload x h used ports).rekey _ oldF.sites next

omit [Fintype σ] [NeZero D] in
/-- A new seed-bank site has no inherited interval records in the successor tape. -/
theorem freshSeed {P : Type*} {bits : P → ℕ} {A : Type} (p : Pack D P bits K)
    (siteID : p.layout.Site ↪ Fin s) (seed : A ↪ Fin seeds) (a : A) (u : TemplateSite e)
    (x : Pins rows (rows × Fin 9 × Fin w) d' → Bool) (records : p.layout.Site → List (List (Kind × ℕ)))
    (h : (schema old D np w).Block x (fun v => (retainedCode e newF (siteID v)).val) records) :
    (schema old D np w).atSite x (newF.sites (siteRows e p siteID seed (.inr ⟨a,u⟩))).val = [] := by
  apply h.fresh
  intro v eqn
  have same : siteRows e p siteID seed (.inl v) = siteRows e p siteID seed (.inr ⟨a,u⟩) :=
    newF.sites.injective (Fin.ext eqn)
  cases (siteRows e p siteID seed).injective same

omit [Fintype σ] [NeZero D] in
/-- A layer block gives a whole-successor section, retaining the actual old row lists and
contributing the empty list at every newly inserted site. This section appends directly to
the prior chronological tape and to the new seed sections. -/
theorem successor_section {P : Type*} {bits : P → ℕ} {A : Type} (p : Pack D P bits K)
    (siteID : p.layout.Site ↪ Fin s) (seed : A ↪ Fin seeds)
    (x : Pins rows (rows × Fin 9 × Fin w) d' → Bool) (records : p.layout.Site → List CellSparse.Record)
    (h : (schema old D np w).Block x (fun v => (retainedCode e newF (siteID v)).val)
      (fun v => (records v).map marked)) :
    (schema old D np w).Section x ((siteRows e p siteID seed).trans (newF.sites.trans Fin.valEmbedding))
      (Sum.elim records (fun _ => [])) := by
  constructor
  · intro r hr live
    obtain ⟨v,hv⟩ := h.owners r hr live
    exact ⟨.inl v,hv⟩
  · rintro (v|⟨a,u⟩)
    · exact h.atSite v
    · exact freshSeed e newF p siteID seed a u x _ h

end Packing.Inherited.FrozenTape.LayerRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFieldBoundGrid
section
/-! # Relative fields and global IDs of actual routed bottom-grid private boxes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse

/-- All private key addresses and sizes are local; global identifiers of paid
gadget rows use their separate binary bound. -/
def Site.SplitFields (s : Site) (V U : ℕ) : Prop :=
  ∀ fs ∈ s.boxes, ∀ f ∈ fs, f.FieldBound V ∧ f.IDBound U

/-- Retaining earlier stages transports their complete relative fields and global IDs. -/
theorem Site.SplitFields.retain {s : Site} {V U : ℕ} (h : s.SplitFields V U) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).SplitFields V U := h

end Packing.Inherited

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

private def unstaged (V U : ℕ) (f : Factor) : Prop :=
  match f with
  | .unary wire _ => wire ≤ V
  | f => f.FieldBound V ∧ f.IDBound U

private theorem compareFields {a b V U : ℕ} (four : 4 ≤ V) (ha : a ≤ V) (hb : b ≤ V) :
    (compareUse a b).FieldBound V ∧ (compareUse a b).IDBound U := by
  simp [compareUse,Factor.IDBound,Factor.FieldBound,Factor.TableBound,ha,hb]
  omega

private theorem zeroFields {a V U : ℕ} (two : 2 ≤ V) (ha : a ≤ V) :
    (GridPadding.zeroFactor a).FieldBound V ∧ (GridPadding.zeroFactor a).IDBound U := by
  simp [GridPadding.zeroFactor,Factor.IDBound,Factor.FieldBound,Factor.TableBound,ha]
  omega

private theorem stageFields (rows : List Factor) (next V U : ℕ) (four : 4 ≤ V)
    (room : next+count rows ≤ V) (fields : ∀ f ∈ rows, unstaged V U f) :
    ∀ f ∈ stage next rows, f.FieldBound V ∧ f.IDBound U := by
  induction rows generalizing next with
  | nil => simp [stage]
  | cons f fs ih =>
    obtain ⟨hf,ht⟩ := List.forall_mem_cons.mp fields
    cases f with
    | unary wire report =>
      change next+(count fs+1) ≤ V at room
      simp only [stage,List.forall_mem_cons]
      exact ⟨compareFields four hf (by omega),ih _ (by omega) ht⟩
    | truth | sign | gadget =>
      simp only [stage,List.forall_mem_cons]
      exact ⟨hf,ih _ room ht⟩

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "fs" => GridBoxes.factors N cell v siteID edgeID portID rules

/-- Only the true one-copy slab and its optional staged use bits enter the numeric
private bound, even for a zero copy count. A source unary's original reported
address is replaced by a local two-input equality. Bottom cells have no gadget IDs. -/
theorem born_splitFields (copies capFine capReport V U : ℕ) (degree : ∀ u, Fintype.card (CellBox.Lane N u) ≤ 3)
    (eight : 8 ≤ V) (fine : GridBoxes.stride N cell v ≤ capFine)
    (report : Fintype.card {u : N.Site // cell u = v} ≤ capReport)
    (extent : capFine+incoming G v+capReport ≤ V) :
    (born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
      copies capFine capReport).SplitFields V U := by
  change ∀ boxes ∈ [stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules capFine capReport],
    ∀ f ∈ boxes, Factor.FieldBound f V ∧ Factor.IDBound f U
  rw [List.forall_mem_singleton]
  simp only [stored,wiring,List.forall_mem_append]
  have countCap : count fs ≤ capReport := (count_le_length fs).trans (by
    simpa only [GridBoxes.factors,List.length_map,GridBoxes.siteList_length] using report)
  refine ⟨⟨stageFields _ _ _ _ (by omega) (by omega) ?_,⟨⟨?_,?_⟩,?_⟩⟩,?_⟩
  · intro f hf
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hf
    cases hr : rules u with
    | unary wire port =>
      change (GridBoxes.lane N cell v edgeID portID u wire).val ≤ V
      exact (GridBoxes.lane N cell v edgeID portID u wire).isLt.le.trans (by omega)
    | truth tab =>
      have pass := GridBoxes.rule_factorFields N cell v edgeID portID u (Fintype.equivFin _) (degree u.val)
        eight (show GridBoxes.stride N cell v ≤ V by omega) (.truth tab) trivial
      exact Packet.factorFields_iff _ _ |>.mp pass
  · intro f hf
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
    apply compareFields (by omega)
    · have hj := j.isLt; unfold GridBoxes.stride at fine; omega
    · have hj := (publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v j).isLt
      omega
  · intro f hf
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
    have := List.mem_range.mp hj
    exact zeroFields (by omega) (by omega)
  · intro f hf
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hf
    apply zeroFields (by omega)
    unfold channelAddress
    have h := (sourceOrder G channelID groupID v (.inl ⟨j.1,j.2⟩)).isLt
    omega
  · intro f hf
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
    have := List.mem_range.mp hj
    exact zeroFields (by omega) (by omega)

/-- The public scalar words of the true routed bottom birth obey the verified
repeat-box bound at their actual copy count, one-copy stride and full site size. -/
theorem born_scalarBound (copies capFine capReport : ℕ) :
    let stride := bottomStride (capFine+incoming G v) capReport
    let s := born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
      copies capFine capReport
    s.ScalarBound (max 2 (max copies (max stride s.size))) := by
  intro stride s
  exact BottomRepeat.bornWith_scalarBound G channelID groupID v copies capFine stride
    (stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules capFine capReport)
    (Nat.le_add_right ..)

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedPaidModel
section
/-! # Paid-site birth on the sewn combining-step layout

The private fragment uses actual cable ordinals in the site's intrinsic input bank.
Its unique accepting staging word produces the genuine paid entry at each copy,
including zero-valued entries. Consequently the site can be saved, rebinned and
sewn again using the persistent local-table invariant.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Crossing.CellBox Shortening Shortening.CombiningStep PaidBox
open scoped Classical

namespace PaidSite

open private cable_width orderedLane readLane from OAI.Fused.B0360
open private bits_right from OAI.Fused.B0349x0
open private extendWires extendPorts from OAI.Computability.BorderVNP.PackedInheritedRoundValue
open private observed_ids from OAI.Fused.B0360

variable {D m ne np : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (s : A) (a : Fin e.count) (v : (e.net a).Site)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)

local notation3 "G₀" => (output e p bin perm positive first q).layout
local notation3 "here₀" => PaidPhysical.site e p bin perm positive first q s a v
local notation3 "ws" => PaidBox.widths (e.net a) v
local notation3 "cp₀" => Subtype.val (q s) a
local notation3 "inc₀" => incoming G₀ here₀

/-- Intrinsic incoming base of each physical term cable or feeder, in stable public edge order. -/
noncomputable def starts (r : Fin (Fintype.card (PaidBox.Bundle (e.net a) v))) : ℕ :=
  wireStart G₀ edgeID portID here₀
    (PaidPhysical.cable e p bin perm positive first q s a v ((Fintype.equivFin _).symm r))

local notation3 "start₀" => starts e p bin perm positive first q s a v edgeID portID
local notation3 "source₀" => source ws cp₀ start₀

/-- The true copied bundle occupies its full intrinsic interval, even when the width is zero. -/
theorem physical_room : Room ws cp₀ inc₀ start₀ := by
  intro r
  let b := (Fintype.equivFin (PaidBox.Bundle (e.net a) v)).symm r
  have h := wireEnd_le G₀ edgeID portID here₀ (PaidPhysical.cable e p bin perm positive first q s a v b)
  rw [cable_width] at h
  exact h

variable (position : e.Entry → ℕ)

/-- The persistent intrinsic birth program of an actual newly inserted paid site. -/
noncomputable def physical : Site := born ws cp₀ inc₀ start₀ (tableFactor e position a v)

local notation3 "state₀" => physical e p bin perm positive first q s a v edgeID portID position

/-- The birth program reads only its declared work and physical incident words. -/
theorem physical_local : (state₀).Local :=
  local_born cp₀ inc₀ e position a v start₀ (physical_room e p bin perm positive first q s a v edgeID portID)

variable (y : (output e p bin perm positive first q).layout.Assignment) (x : Ports bits)

local notation3 "input₀" => inputWords G₀ edgeID portID here₀ (fun u => y u.val) (fun u => x u.val)
local notation3 "bank₀" => Inherited.bits (fun _ : Fin (work ws cp₀) => false) input₀
local notation3 "profile₀" => PaidPhysical.profileWires e p bin perm positive first q s y

/-- Each intrinsic cable lane is the bit selected by the original bank's exact copy order. -/
theorem physical_data (i : Fin cp₀) (k : Fin (arity e a v)) :
    PaidBinding.data ws cp₀ source₀ bank₀ i k = PaidBox.data e a v (q s).val profile₀ i k := by
  obtain ⟨⟨r,k⟩,rfl⟩ := (finSigmaFinEquiv (n := ws)).surjective k
  let b := (Fintype.equivFin (PaidBox.Bundle (e.net a) v)).symm r
  let z := PaidPhysical.cable e p bin perm positive first q s a v b
  let lane := Fin.cast (cable_width e p bin perm positive first q s a v b).symm (finProdFinEquiv (i,k))
  let t := sourceOrder G₀ edgeID portID here₀ (.inl ⟨z,lane⟩)
  have pos : lane.val = i.val*ws r+k.val := by simp [lane,b,PaidBox.widths,Nat.mul_comm,Nat.add_comm]
  have hpos : t.val = start₀ r + (i.val*ws r+k.val) :=
    (wireOrdinal G₀ edgeID portID here₀ z lane).trans (congrArg (start₀ r + ·) pos)
  have h := (bits_right (fun _ : Fin (work ws cp₀) => false) input₀ t).trans
    (inputWords_wire G₀ edgeID portID here₀ _ _ z lane)
  change PaidBinding.data ws cp₀ source₀ bank₀ i (finSigmaFinEquiv ⟨r,k⟩) = _
  rw [PaidBinding.data,(finSigmaFinEquiv (n := ws)).symm_apply_apply ⟨r,k⟩,PaidBox.data,orderedLane]
  exact (by simpa only [hpos,source,Nat.add_assoc] using h :
    bank₀ (source₀ r + i.val*ws r+k.val) = y z.val lane).trans
    (readLane e p bin perm positive first q s a v y i b k)

/-- Intrinsic and physical observations address the same paid entry, before specialization. -/
theorem physical_entry (i : Fin cp₀) :
    PaidBinding.entryAt cp₀ e a v source₀ bank₀ i = selectedEntry e a v (q s).val profile₀ i := by
  let encode (b : Lane (e.net a) v → Bool) : e.Entry :=
    ⟨a,v,(fun u k => b (.inl ⟨u,k⟩)),(fun u k => b (.inr ⟨u,k⟩))⟩
  let localBits := fun l => PaidBinding.data ws cp₀ source₀ bank₀ i (laneOrder (e.net a) v l)
  let exactBits := bankLanes e.net antipodalPosition (fun u => by obtain ⟨j,b⟩ := u; cases b <;> simp [antipodalPosition])
    (q s).val profile₀ a v i
  change encode localBits = encode exactBits
  apply congrArg encode
  funext l
  have h := physical_data e p bin perm positive first q s a v edgeID portID y x i (laneOrder (e.net a) v l)
  exact h.trans (congrArg exactBits ((laneOrder (e.net a) v).symm_apply_apply l))

/-- The exact list of original paid-entry identifiers appears for precisely one
complete work vector. All other choices fail, regardless of the specialized scalars. -/
theorem physical_observe (g : Fin (work ws cp₀) → Bool) :
    (state₀).observe (Inherited.bits g input₀) =
      if g = canonicalWork cp₀ inc₀ e a v start₀ input₀ then
        some (List.ofFn fun i => (false,some (position (selectedEntry e a v (q s).val profile₀ i)))) else none := by
  change (born ws cp₀ inc₀ start₀ (tableFactor e position a v)).observe (Inherited.bits g input₀) = _
  rw [observe_work cp₀ inc₀ e position a v start₀ (physical_room e p bin perm positive first q s a v edgeID portID)]
  simp_rw [physical_entry e p bin perm positive first q s a v edgeID portID y x]

/-- Equality to any requested sequence identifies both the unique work and every
pre-specialization event. This form is convenient for composing observation fibers. -/
theorem physical_work_iff (g : Fin (work ws cp₀) → Bool) (obs : List (Bool × Option ℕ)) :
    (state₀).observe (Inherited.bits g input₀) = some obs ↔
      g = canonicalWork cp₀ inc₀ e a v start₀ input₀ ∧
        obs = List.ofFn fun i => (false,some (position (selectedEntry e a v (q s).val profile₀ i))) := by
  rw [physical_observe]
  by_cases h : g = canonicalWork cp₀ inc₀ e a v start₀ input₀
  · simp only [h,ite_true,Option.some.injEq,true_and,eq_comm]
  · simp [h]

/-- Summing the birth site's work gives exactly the physical list of selected paid-entry IDs,
for every additive interpretation of the sparse observation rows. -/
theorem physical_value {R : Type*} [AddCommMonoid R] (weight : List (Bool × Option ℕ) → R) :
    (state₀).value weight input₀ =
      weight (List.ofFn fun i => (false,some (position (selectedEntry e a v (q s).val profile₀ i)))) := by
  change (born ws cp₀ inc₀ start₀ (tableFactor e position a v)).value weight input₀ = _
  rw [value_born cp₀ inc₀ e position a v start₀ (physical_room e p bin perm positive first q s a v edgeID portID)]
  simp_rw [physical_entry e p bin perm positive first q s a v edgeID portID y x]

variable (values : ℕ → K) (hvals : ∀ i, values (position i) = e.entry i)

include hvals in
/-- The actual field-valued table at the inserted term site equals the full sparse-site contraction. -/
theorem physical_read : (state₀).value (fieldWeight values) input₀ =
    (G₀).read (output e p bin perm positive first q).table y x here₀ := by
  rw [physical_value,PaidPhysical.site_read]
  unfold fieldWeight
  rw [PaidPhysical.observed_sign,observed_ids,List.map_ofFn,List.prod_ofFn]
  simpa only [Bool.false_eq_true,ite_false,one_mul,Function.comp_apply] using
    Finset.prod_congr rfl fun i _ => hvals (selectedEntry e a v (q s).val profile₀ i)

include hvals in
/-- Universal persistent-table invariant at birth, suitable for the next dense save and combining round. -/
theorem models_birth : (state₀).Models G₀ edgeID portID here₀ rfl (fieldWeight values)
    (output e p bin perm positive first q).table := by
  intro z x
  let y := extendWires G₀ here₀ z
  let ports := extendPorts G₀ here₀ x
  have hz : (fun u : Incident G₀ here₀ => y u.val) = z := by
    funext u k
    simp only [y,extendWires,dite_eq_left u.property]
  have hx : (fun u : Attached G₀ here₀ => ports u.val) = x := by
    funext u k
    simp only [ports,extendPorts,dite_eq_left u.property]
  have h := physical_read e p bin perm positive first q s a v edgeID portID position y ports values hvals
  change (state₀).value (fieldWeight values)
    (inputWords G₀ edgeID portID here₀ (fun u => y u.val) (fun u => ports u.val)) =
    (output e p bin perm positive first q).table here₀ (fun u => y u.val) (fun u => ports u.val) at h
  rw [hz,hx] at h
  exact h

/-- With any injective address numbering the canonical scalar lookup realizes the
paid table directly. Addresses outside the paid table may be supplied by other gadget families. -/
theorem models_numbered (number : e.Entry ↪ ℕ) (other : ℕ → K) :
    (physical e p bin perm positive first q s a v edgeID portID number).Models G₀ edgeID portID here₀ rfl
      (fieldWeight (Function.extend number e.entry other)) (output e p bin perm positive first q).table :=
  models_birth e p bin perm positive first q s a v edgeID portID number _ (number.injective.extend_apply _ _)

end PaidSite
end Packing.Inherited

end BorderVNP
end Computability
end OAI
end
