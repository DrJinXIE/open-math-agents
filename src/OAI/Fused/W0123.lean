-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0109p1
import OAI.Fused.W0086
import OAI.Fused.W0112
import OAI.Fused.W0052a
import OAI.Fused.W0058
import OAI.Fused.W0109p0
import OAI.Fused.W0072a
import OAI.Fused.W0102
import OAI.Fused.W0034b

-- SOURCE OAI.Computability.BorderVNP.PackedInheritedNamedWidthRead
section
/-! # The two assigned private widths at a named geometry state

The source word valuation reads the original named geometry and the physical
work and extent of each private program. Its static port header and expanded
record bound are carried at the same state.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.Inherited Packing.Inherited.WorkWords InheritedBank
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop}
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
local notation3 "At" j => NamedState.Admissible (src.NamedGood last high V E w cap keep) j
local notation3 "Words" j => WithWidths (src.StatePins last high V E w j) (V j) w

/-- The full assigned geometry, both physical widths, static port addresses
and genuine expanded load at the scheduled inner state. -/
structure WidthRead (bound : ℕ → ℕ) (j : ℕ) (a : At j) (old : Site.Programs a.val.placed.pack.layout)
    (y : (Words j) → Bool) : Prop where
  /-- The geometry subarray is the named state's assigned valuation. -/
  geometry : y ∘ Sum.inl = a.val.words
  /-- Both columns cover every occupied row and give zero on every vacant row. -/
  widths : ∀ b, Covers a.val.names.sites (fun v => if b then (old v).program.size else (old v).program.work)
    (assignedColumn b) y
  /-- The recursively nested port table uses the actual layout and owner names. -/
  ports : (header.nested k V j).Reads a.val.placed.pack.layout a.val.names.sites (Parallel.nestedPorts k leaf j)
  /-- The actual placed programs meet the expanded record bound at this level. -/
  capacity : RecordsWithin a.val.placed old.bankFields true (bound j)

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNamedWidths
section
/-! # Child width operands of the named frozen-tape node

A public parallel site row decodes into its child and original row. Its work
and extent fields alias the assigned width bits of that child. The same
child valuation supplies the physical geometry. The private program at the
parallel input has exactly the incoming width certified by its lineage.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open ParseBatchSort Shortening.PublicParallel WorkWords VPVNP.VerifierNetwork
open scoped Classical

variable {σ : Type*} {k V w : ℕ}

/-- A work or extent bit at the public flat site row, selected from the
corresponding child's shared geometry-and-width input rectangle. -/
def childWidth {Geo : Type} (pin : Fin k → WithWidths Geo V w → σ) (extent : Bool)
    (z : Fin (k*V)) (bit : Fin w) : σ :=
  let a := finProdFinEquiv.symm z
  pin a.1 (.inr (a.2,extent,bit))

/-- Every flattened public slot selects its own child, site, field and bit. -/
theorem childWidth_flat {Geo : Type} (pin : Fin k → WithWidths Geo V w → σ) (extent : Bool)
    (i : Fin k) (z : Fin V) (bit : Fin w) :
    childWidth pin extent (flat i z) bit = pin i (.inr (z,extent,bit)) := by
  simp only [childWidth,flat,Equiv.symm_apply_apply]

/-- Every actual assigned child width is recovered without gates; vacant
public names remain zero across the disjoint flat array. -/
theorem childWidth_covers {Geo : Type} [Fintype Geo] [Fintype σ] {X : Fin k → Type*}
    (pin : Fin k → WithWidths Geo V w → σ) (extent : Bool) (x : σ → Bool)
    (names : ∀ i, X i ↪ Fin V) (amount : ∀ i, X i → ℕ)
    (h : ∀ i,WorkWords.Covers (names i) (amount i) (assignedColumn extent) (x ∘ pin i)) :
    WorkWords.Covers (parallelName names) (fun z => amount z.1 z.2)
      (Frame.initial (fun z : Fin (k*V) × Fin w => childWidth pin extent z.1 z.2)) x := by
  constructor
  · rintro ⟨i,v⟩
    change value (fun j => (Frame.initial _).eval x (flat i (names i v),j)) = _
    simpa only [Frame.initial_eval,childWidth_flat,assignedColumn,Function.comp_apply] using (h i).live v
  · intro z hz
    obtain ⟨⟨i,row⟩,rfl⟩ := finProdFinEquiv.surjective z
    have hole : row ∉ Set.range (names i) := fun hr => hz ((parallelName_mem names i row).mpr hr)
    change value (fun j => (Frame.initial _).eval x (flat i row,j)) = 0
    simpa only [Frame.initial_eval,childWidth_flat,assignedColumn,Function.comp_apply] using (h i).hole row hole

/-- The full flattened input column is a projection of existing pins. -/
theorem childWidth_frame_size {Geo : Type} [Fintype σ] (pin : Fin k → WithWidths Geo V w → σ) (extent : Bool) :
    (Frame.initial (fun z : Fin (k*V) × Fin w => childWidth pin extent z.1 z.2)).size = 0 := rfl

end Packing.Inherited.FrozenTape

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows Shortening.PublicParallel
open Packing Packing.Inherited Packing.Inherited.WorkWords Packing.Inherited.FrozenTape
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop}
variable (i : Fin b) (c : Fin k → NamedState.Admissible (src.NamedGood last high V E w cap keep) i.val)
variable (old : ∀ j,Site.Programs (c j).val.placed.pack.layout)
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np) (bound : ℕ → ℕ)
variable {σ : Type*} (x : σ → Bool)
variable (pin : Fin k → WithWidths (src.StatePins last high V E w i.val) (V i.val) w → σ)
variable (previous : ∀ j, WidthRead header leaf bound i.val (c j) (old j) (x ∘ pin j))
include previous

/-- On every genuine named child valuation the flat raw parallel pack has
exactly the work, extent and incoming operands required by the frozen node's
image theorem. The child geometry is the original named geometry. -/
theorem frozen_node_widths :
    let p := raw (fun j => (c j).val.placed)
    let names := parallelName (fun j => (c j).val.names.sites)
    let states (v : p.layout.Site) := (old v.1 v.2).program
    (∀ j, x ∘ pin j ∘ Sum.inl = (c j).val.words) ∧
    (∀ v : p.layout.Site, ParseBatchSort.value (x ∘ childWidth pin false (names v)) = (states v).work) ∧
    (∀ v : p.layout.Site, ParseBatchSort.value (x ∘ childWidth pin true (names v)) = (states v).size) ∧
    ∀ v : p.layout.Site,(states v).incoming = incoming p.layout v := by
  intro p names states
  refine ⟨fun j => (previous j).geometry,?_,?_,?_⟩
  · rintro ⟨j,v⟩
    have read := ((previous j).widths false).live v
    change ParseBatchSort.value (fun z => x (childWidth pin false (flat j ((c j).val.names.sites v)) z)) = _
    simpa only [childWidth_flat,assignedColumn,VPVNP.VerifierNetwork.Frame.initial_eval,Function.comp_apply,
      Bool.false_eq_true,ite_false] using read
  · rintro ⟨j,v⟩
    have read := ((previous j).widths true).live v
    change ParseBatchSort.value (fun z => x (childWidth pin true (flat j ((c j).val.names.sites v)) z)) = _
    simpa only [childWidth_flat,assignedColumn,VPVNP.VerifierNetwork.Frame.initial_eval,Function.comp_apply,
      ite_true] using read
  · rintro ⟨j,v⟩
    exact (old j v).size.trans ((Inherited.Parallel.incoming_eq (fun j => (c j).val.placed.pack.layout) j v).symm)

/-- The assigned work and extent both read zero on a vacant public parallel row. -/
theorem frozen_width_hole (field : Bool) (row : Fin (k*V i.val))
    (vacant : row ∉ Set.range (parallelName fun j => (c j).val.names.sites)) :
    ParseBatchSort.value (x ∘ childWidth pin field row) = 0 := by
  obtain ⟨⟨j,a⟩,rfl⟩ := finProdFinEquiv.surjective row
  have ha : a ∉ Set.range (c j).val.names.sites :=
    fun h => vacant ((parallelName_mem (fun j => (c j).val.names.sites) j a).mpr h)
  change ParseBatchSort.value (fun bit => x (childWidth pin field (flat j a) bit)) = 0
  simpa only [childWidth_flat,assignedColumn,VPVNP.VerifierNetwork.Frame.initial_eval,Function.comp_apply] using
    ((previous j).widths field).hole a ha

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNamedRead
section
/-! # Geometry, both width fields and immutable record image of an attained named node -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited Packing.Inherited.FrozenTape
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m b k last high w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (header : WorkWords.Ports np) (leaf : P ↪ Fin np) (bound : ℕ → ℕ) (j : ℕ) (S : Format)
    (a : NamedState.Admissible (path.NamedGood last high V E w cap keep) j)
    (programs : Site.Programs a.val.placed.pack.layout)
    (y : S.Output (path.StatePins last high V E w j) (V j) w w → Bool)

/-- The complete saved public valuation and its actual family of private programs. -/
structure Read : Prop where
  /-- True selected geometry, both private width columns, original port attachments and tile loads. -/
  widths : WidthRead header leaf bound j a programs (y ∘ Sum.inl)
  /-- All and only the actual site programs' public marked record fields at their saved names. -/
  tape : S.schema.Image (y ∘ Sum.inr) (a.val.names.sites.trans Fin.valEmbedding) (fun v => (programs v).program)

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkNamedKernel
section
/-! # The fixed work-augmented inner compiler on the actual named schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows Shortening.PublicParallel
open Shortening.PublicEndpoints Packing Packing.Inherited Packing.Inherited.WorkWords InheritedBank NamedKernel Physical
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, src.Node last high V E w k i}
variable (r : src.NamedRun last high V E w cap keep hk nodes)

local notation3 "Seeds" i => Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (Fin.val i+1))
local notation3 "Words" j => WithWidths (src.StatePins last high V E w j) (V j) w
local notation3 "Pins" => Pin (Cube D) (fun i => (src.pattern i).bins.Bin) (src.asPath.depth last high) e.count (fun _ => w)
local notation3 "At" j => NamedState.Admissible (src.NamedGood last high V E w cap keep) j
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
variable (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val) (Fintype.card
    (Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (i.val+1)))))
variable (fits : ∀ i : Fin b, V (i.val+1) ≤ 2^w)

/-- Static seed code chosen before the scheduler's children and guesses. -/
noncomputable abbrev widthSeed (i : Fin b) : (Seeds i) ≃ Fin (Fintype.card (Seeds i)) :=
  r.directorySeed i

/-- Native work kernel before the schedule's histogram coordinate reindexing. -/
noncomputable def widthNode (i : Fin b) : Frame (LocalPins k (Words i.val) ((Seeds i) × Fin e.count × Fin w))
    (Result (Words (i.val+1))) :=
  jointAt (n := Fintype.card (Seeds i)) (A := Seeds i) (Old := src.StatePins last high V E w i.val)
    (B := Cover.AddressCircuit.ProductSlots (Fintype.card (Cube D)) (src.asPath.depth last high (i.val+1)+1) ⊕ ↥(src.catalog (i.val+1)))
    (V := V i.val) (V' := V (i.val+1)) (E := E (i.val+1)) (k := k) (w := w) e (r.widthSeed i).toEmbedding (header.nested k V i.val) (rect i) (fits i) (nodes i)

/-- Gate family used by the inner physical tree. Profile wires are reindexed
in precisely the order of the normalized program's own codec. -/
noncomputable def widthSteps : Steps k b (fun j => Words j) Pins :=
  fun j hj => scheduled (r.widthNode header rect fits ⟨j,hj⟩)
    (pinEquiv (I := Cube D) (B := fun i => (src.pattern i).bins.Bin) (depth := src.asPath.depth last high)
      (e := e) (fun _ => w) ⟨j,hj⟩) id


end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkNamed
section
/-! # The true width and port image of the fixed named node -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows Shortening.PublicParallel
open Shortening.PublicEndpoints Packing Packing.Inherited Packing.Inherited.WorkWords InheritedBank NamedKernel Physical
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, src.Node last high V E w k i}
variable (r : src.NamedRun last high V E w cap keep hk nodes)

local notation3 (prettyPrint := false) "Seeds" i => Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (Fin.val i+1))
local notation3 (prettyPrint := false) "Words" j => WithWidths (src.StatePins last high V E w j) (V j) w
local notation3 (prettyPrint := false) "Pins" => Pin (Cube D) (fun i => (src.pattern i).bins.Bin) (src.asPath.depth last high) e.count (fun _ => w)
local notation3 (prettyPrint := false) "At" j => NamedState.Admissible (src.NamedGood last high V E w cap keep) j
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
variable (rect : ∀ i : Fin b, V (i.val+1)=siteCapacity e (k*V i.val) (Fintype.card (Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (i.val+1)))))
variable (fits : ∀ i : Fin b, V (i.val+1) ≤ 2^w)

variable (seeds : ∀ i : Fin b, (Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (i.val+1))) → ℕ) (number : e.Entry → ℕ) (bound : ℕ → ℕ)
variable (base : (PortTable.mk np leaf header).Widths bits w) (positive : ∀ i : Fin b, 0 < bound i.val)
variable (growth : ∀ i : Fin b, loadMultiplier e*(src.pattern i).record*k*bound i.val ≤ bound (i.val+1))
variable (word : ∀ i : Fin b, 2*bound (i.val+1) < 2^w)
variable (i : Fin b) (c : Fin k → NamedState.Admissible (src.NamedGood last high V E w cap keep) i.val)
variable (q : (r.program.stage i c).Index e)
variable (old : ∀ j, Site.Programs (c j).val.placed.pack.layout) (y : Fin k → WithWidths (src.StatePins last high V E w i.val) (V i.val) w → Bool)
local notation3 (prettyPrint := false) "st" => r.program.stage i c
local notation3 (prettyPrint := false) "dir" => r.directory i c q
local notation3 (prettyPrint := false) "g" => (r.program.codec r.fits).word i.val i.isLt c q
local notation3 (prettyPrint := false) "native" => NamedReceipt.word st (r.fits i c) q
local notation3 (prettyPrint := false) "port" => Parallel.nestedPorts k leaf i.val
local notation3 (prettyPrint := false) "ids" => Parallel.portRows k port
local notation3 (prettyPrint := false) "tape" => (st).privatePrograms e q old (dir).sites (dir).cables ids (seeds i) number
local notation3 (prettyPrint := false) "result" => r.program.advance i c q
local notation3 (prettyPrint := false) "assign" => Sum.elim (fun z : Fin k × Words i.val => y z.1 z.2)
local notation3 (prettyPrint := false) "out" => ((r.widthSteps header rect fits i.val i.isLt).eval (assign g)) ∘ Sum.inl

include base positive growth word in
/-- The raw work node on the true histogram word computes both fields at the
actual second dense save, for the very same private programs as the named geometry. -/
theorem widthNode_read (previous : ∀ j, WidthRead header leaf bound i.val (c j) (old j) (y j)) :
    WidthRead header leaf bound (i.val+1) result
      (r.program.savePrivatePrograms r.saveNames (r.privateSiteRows leaf seeds) number i c q old)
      ((r.widthNode header rect fits i).eval (assign native) ∘ Sum.inl) := by
  have oldGeo : (fun z : Fin k × src.StatePins last high V E w i.val => y z.1 (.inl z.2)) =
      fun z => (c z.1).val.words z.2 := funext fun z => congrFun (previous z.1).geometry z.2
  have hrows := (r.directorySeed_spec i c q).1
  have hs : (dir).sites.trans (finCongr (rect i)).toEmbedding =
      siteRows e (st).input (parallelName fun j => (c j).val.names.sites) (r.widthSeed i).toEmbedding :=
    DFunLike.ext _ _ fun v => Fin.ext (hrows v)
  have ep := r.geometry_endpoints i c q
  let T := loadMultiplier e*(src.pattern i).record*k*bound i.val
  have capT : 2*T < 2^w := (Nat.mul_le_mul_left 2 (growth i)).trans_lt (word i)
  let data := fun j => (old j).bankFields
  let fields := header.nested k V i.val
  have fieldOK := header.nested_widths leaf k V base i.val
  have prevOK := fun j => (previous j).ports
  have branch := jointAt_image (Old := src.StatePins last high V E w i.val)
    (B := Cover.AddressCircuit.ProductSlots (Fintype.card (Cube D)) (src.asPath.depth last high (i.val+1)+1) ⊕ ↥(src.catalog (i.val+1)))
    e fields (rect i) (fits i) st q old (fun j => (c j).val.names.sites) dir
    (r.widthSeed i).toEmbedding port (seeds i) number (nodes i) y (r.fits i c) hs
    (fun j => (previous j).widths true) (by rw [oldGeo]; exact ep)
    prevOK fieldOK.fit fieldOK.holes data (positive i) (r.installed i c).records
    (fun j => (previous j).capacity) (fun _ _ => ⟨le_rfl,le_rfl⟩) capT
  constructor
  · have geom := branch.1
    rw [oldGeo] at geom
    exact geom.trans (r.geometry_words i c q)
  · intro b
    let measure (s : Site) := if b then s.size else s.work
    exact Covers.stored dir (result).val.names (r.stored i c q) (r.saved_names i c q) tape
      (assignedColumn b) _ measure (branch.2 b)
  · let p := (st).result e q
    have hp : (fields.parallel k (V i.val)).Reads p.pack.layout (dir).sites ids := by
      constructor
      · rintro ⟨j,a⟩
        have he := finProdFinEquiv.symm_apply_apply (j,port a)
        change (finProdFinEquiv.symm (finProdFinEquiv (j,port a))).1.val*V i.val +
          fields.host (finProdFinEquiv.symm (finProdFinEquiv (j,port a))).2 = _
        rw [he,(prevOK j).attach a,hrows]
        change j.val*V i.val+_ = _+V i.val*j.val
        ac_rfl
      · exact (header.nested_widths leaf k V base (i.val+1)).live
      · exact (header.nested_widths leaf k V base (i.val+1)).holes
    exact Ports.Reads.stored p (result).val.placed dir (result).val.names (r.stored i c q)
      _ _ (r.saved_names i c q) hp
  · have ht := (st).privatePrograms_bankWithin e q old (dir).sites (dir).cables ids (seeds i) number data
      (r.installed i c).records true (positive i) (fun j => (previous j).capacity) (fun _ _ => ⟨le_rfl,le_rfl⟩)
    have stored := bankWithin_stored (fin' := portFintype (P := P) (k := k) (b := i.val+1)) ((st).result e q) (result).val.placed dir (r.stored i c q)
      tape true T ht
    exact fun t => (stored t).trans (growth i)

include base positive growth word in
/-- Reindexing the node's guess wires gives the same readback on the normalized
inner compiler's public history encoding. -/
theorem widthSteps_read (previous : ∀ j, WidthRead header leaf bound i.val (c j) (old j) (y j)) :
    WidthRead header leaf bound (i.val+1) result
      (r.program.savePrivatePrograms r.saveNames (r.privateSiteRows leaf seeds) number i c q old) out := by
  let localGuess := pinEquiv (I := Cube D) (B := fun i => (src.pattern i).bins.Bin) (depth := src.asPath.depth last high)
    (e := e) (fun _ => w) i
  have hw : g ∘ localGuess = native := word_at_pin (B := fun i => (src.pattern i).bins.Bin)
    (lev := src.asPath.depth last high) (w := fun _ => w) i st (r.fits i c) q
  have wire := scheduled_eval (r.widthNode header rect fits i) localGuess id (fun z : Fin k × Words i.val => y z.1 z.2) g
  rw [hw] at wire
  have outEq : out = (r.widthNode header rect fits i).eval (assign native) ∘ Sum.inl :=
    funext fun z => congrFun wire (.inl z)
  rw [outEq]
  exact r.widthNode_read header leaf rect fits seeds number bound base positive growth word i c q old y previous

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkNamedCost
section
/-! # Sparse work overhead on the named compiler's canonical histogram pins -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows Shortening.PublicParallel
open Shortening.PublicEndpoints Packing Packing.Inherited Packing.Inherited.WorkWords InheritedBank NamedKernel Physical
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, src.Node last high V E w k i}
variable (r : src.NamedRun last high V E w cap keep hk nodes)

local notation3 "Seeds" i => Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (Fin.val i+1))
local notation3 "Words" j => WithWidths (src.StatePins last high V E w j) (V j) w
local notation3 "Pins" => Pin (Cube D) (fun i => (src.pattern i).bins.Bin) (src.asPath.depth last high) e.count (fun _ => w)
local notation3 "At" j => NamedState.Admissible (src.NamedGood last high V E w cap keep) j
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
variable (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val) (Fintype.card
    (Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (i.val+1)))))
variable (fits : ∀ i : Fin b, V (i.val+1) ≤ 2^w)

/-- The actual scheduled geometry is shared. All additional gates are charged
to its live-capacity rectangle, the grouped ports and the seed population. -/
theorem widthSteps_cubic (i : Fin b) {R W : ℕ}
    (rows : 1+CellAddressCircuit.count (V (i.val+1)) (E (i.val+1)) (k*Parallel.nestedCapacity k np i.val) (V (i.val+1)) ≤ R)
    (seeds : Fintype.card (Seeds i) ≤ R) (width : w ≤ W) (depth : Nat.clog 2 R ≤ W) :
    (r.widthSteps header rect fits i.val i.isLt).size ≤ (nodes i).size +
      (4100+100*(2*e.count+1+birthNodes e))*R*(W+1)^3 := by
  have size : (r.widthSteps header rect fits i.val i.isLt).size = (r.widthNode header rect fits i).size :=
    scheduled_size ..
  rw [size]
  exact jointAt_cubic e (r.widthSeed i).toEmbedding (header.nested k V i.val) (rect i) (fits i)
    (nodes i) rows seeds width depth

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkSelectedScanCost
section
/-! # Sparse gate cost of a grouped exterior directory on the selected word width -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity Packing Packing.Inherited
open Packing.Inherited.WorkWords EnrichedOuter TeamScales
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m np : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
variable {start : ℕ}

/-- Each copy of each grouped original port has a slot in the site's actual old
rectangle. The same inequality holds on all intermediate source levels. -/
theorem widthPorts_le (base : np ≤ CoverScale.sites (Cube D) start) (t j : ℕ) :
    Parallel.nestedCapacity S.fanIn (portCapacity S np t) j ≤ (before S start t j).sites := by
  rw [path_count]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ base)).trans ((FrozenTape.ports_fit S start).2 t j)

/-- A bounded site, cable and grouped port rectangle pays for the work and extent scans. -/
theorem widthCharge_cubic {s n w L : ℕ} (edge : ℕ) (ports : n ≤ s) (sites : s ≤ 2^w)
    (edges : edge ≤ 2^w) (word : w = 60*L) (hL : 1 ≤ L) :
    Prep.charge s edge n w ≤ 32000*(s+edge+1)*66^3*L^3 := by
  let R := 8*(s+edge+1)
  have rs : 1+CellAddressCircuit.count s edge n s ≤ R := by dsimp [CellAddressCircuit.count,R]; omega
  have log : Nat.clog 2 R ≤ w+5 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    have pos : 0<2^w := by positivity
    dsimp only [R]
    norm_num
    omega
  have size := Prep.charge_cubic rs (show w ≤ w+5 by omega) log
  have bits : w+5+1 ≤ 66*L := by omega
  apply size.trans ((Nat.mul_le_mul_left (4000*R) (Nat.pow_le_pow_left bits 3)).trans_eq ?_)
  dsimp only [R]
  ring

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkSeedCost
section
/-! # Sparse gate budget of the repeated bottom work and extent initializer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords.BottomPrep

open Shortening.PublicEndpoints Shortening.PublicCapacity PackedHistoryCircuit
open PackedHistoryCircuit.Normalized.SelectedSchedule VPVNP.VerifierNetwork

variable {V E n w : ℕ} {σ Geo Data : Type} [Fintype σ] [Fintype Geo]
    (geom : Frame σ Geo) (read : Inputs Data V E w w → Geo) (ports : Ports n)
    (fits : V ≤ 2^w) (occupied : Fin V → Bool) (copies fine report : ℕ)

/-- Count every gate of the repeated bottom box initializer, including its physical
geometry and both incidence scans, with the one leaf flag charged to the same rectangle. -/
theorem frame_rowWork (tiles L : ℕ) (small : geom.size ≤ 2) (groups : n ≤ V) (cables : E ≤ 2^w)
    (word : w = 60*L) (hL : 1 ≤ L) :
    (frame geom read ports fits occupied copies fine report).size+1 ≤
      rowWork (3+64000*66^3) tiles L 3 ⟨V,E⟩ := by
  have counted := frame_size geom read ports fits occupied copies fine report
  have scan := widthCharge_cubic E groups fits cables word hL
  let s : Shape := ⟨V,E⟩
  have used : V+E+1 ≤ s.volume tiles := by dsimp only [s,Shape.volume]; omega
  have size := Nat.mul_le_mul_right (L^3) (Nat.mul_le_mul_right (66^3) (Nat.mul_le_mul_left 32000 used))
  have base : 1 ≤ s.volume tiles*L^3 := Nat.mul_pos ((by omega : 1 ≤ V+E+1).trans used) (Nat.pow_pos hL)
  calc
    _ ≤ 3+2*(32000*s.volume tiles*66^3*L^3) := by
      have cost := scan.trans size
      omega
    _ ≤ 3*(s.volume tiles*L^3)+2*(32000*s.volume tiles*66^3*L^3) :=
      Nat.add_le_add_right (by omega) _
    _ = _ := by unfold rowWork; dsimp only [s]; ring

end Packing.Inherited.WorkWords.BottomPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkSeedFrame
section
/-! # The joint work, extent and geometry circuit at the grouped seed -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.WorkWords Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open Shortening.PreparedBins TeamContraction SelectedSchedule
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 500000
set_option maxRecDepth 3000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "w" => 60*TeamScales.logWidth r n
local notation "B" => boundary S (d+1)
local notation "O" => Pins S (d+1) B w 0
local notation "size₀" => seedSiteCapacity n r axes d
local notation "extent" => copies*GridHosts.inputBlockWidth r n axes d
local notation "data₀" => AddressCircuit.ProductSlots axes (depth S (d+1) 0+1)
local notation "header" => WorkWords.grouped tiles extent

include plan in
private theorem seedFit : (B 0).sites ≤ 2^w := by
  rw [gridShape_zero]
  exact plan.fits

private abbrev endPin : Shortening.PublicEndpoints.Inputs (AddressCircuit.ProductSlots axes (depth S (d+1) 0+1))
    (B 0).sites (B 0).edges w w → O := fun j => .inr (.inr j)

variable {σ : Type} [Fintype σ] (base : Frame σ (Pins S (d+1) (boundary S (d+1)) (60*TeamScales.logWidth r n) 0))

/-- The physical seed initializer augmented by the two incidence passes for the real
one-copy fine and report padding. It is shared by every private verifier and table. -/
noncomputable def seedWidthFrame : Frame σ (OuterWidthPins S (d+1) B w 0) :=
  BottomPrep.frame (Geo := O) (Data := data₀) (V := (B 0).sites) (E := (B 0).edges)
    («w» := w) (n := tiles) base (endPin (n := n) (r := r) (d := d) S) header (seedFit S plan)
    (fun _ => true) copies (3*size₀) size₀

/-- The explicit cost of the geometric initializer and both width passes. -/
theorem seedWidthFrame_size : (seedWidthFrame S plan base).size ≤ base.size +
    2*Prep.charge (B 0).sites (B 0).edges tiles w :=
  BottomPrep.frame_size (Geo := O) (Data := data₀) (V := (B 0).sites) (E := (B 0).edges)
    («w» := w) (n := tiles) base (endPin (n := n) (r := r) (d := d) S) header (seedFit S plan)
    (fun _ => true) copies (3*size₀) size₀

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkMeasuredSeed
section
/-! # Rectangular gate bound at the width-bearing grouped seed -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.PublicCapacity
open Packing Packing.Inherited.WorkWords SelectedSchedule Diagonal TeamScales Filter
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {σ : Type} [Fintype σ]

/-- Every two-gate geometric initializer of the actual grouped seed pays for its two full
width passes and leaf guard within the bottom rectangle. -/
theorem seedWidthFrame_rowWork
    (base : Frame σ (Pins S (d+1) (boundary S (d+1)) (60*logWidth r n) 0)) (small : base.size ≤ 2)
    (edgeFit : (boundary S (d+1) 0).edges ≤ 2^(60*logWidth r n)) (hL : 1 ≤ logWidth r n) :
    (seedWidthFrame S plan base).size+1 ≤ rowWork (3+64000*66^3) (CoverScale.sites (Cube D) (d+1))
      (logWidth r n) 3 (bottom (D:=D) (d+1)) := by
  unfold seedWidthFrame
  apply BottomPrep.frame_rowWork _ _ _ _ _ _ _ _ _ _ small _ edgeFit rfl hL
  rw [gridShape_zero]
  exact le_rfl

/-- The cable range in the initial width computation follows uniformly from the calibrated
cover. Thus the cubic leaf bound holds for every realized seed plan at the chosen depth. -/
theorem eventually_seedWidthFrame_rowWork {a x : ℕ} (scales : EpochScales S a x) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let d := CoverScale.initialDepth (Cube D) r n-1
      let L := logWidth r n
      ∀ {T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
        {σ : Type} [Fintype σ] (base : Frame σ (Pins S (d+1) (boundary S (d+1)) (60*L) 0)),
        base.size ≤ 2 → (seedWidthFrame S plan base).size+1 ≤
          rowWork (3+64000*66^3) (CoverScale.sites (Cube D) (d+1)) L 3 (bottom (D:=D) (d+1)) := by
  filter_upwards [eventually_boundaries S scales,eventually_ge_atTop 1] with n rows hn
  intro r hr d L T copies headerFactor Q plan σ _ base small
  have hs : 1 ≤ CoverScale.initialDepth (Cube D) r n := Nat.succ_pos _
  have depth : d+1 = CoverScale.initialDepth (Cube D) r n := by dsimp only [d]; omega
  let start := CoverScale.initialDepth (Cube D) r n
  have hL : 1 ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact (by decide : 1≤Nat.clog 2 2).trans (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hn hr]))
  have fit : r*n ≤ 2^(60*L) := by
    have pow : 2*n*r ≤ 2^L := by
      rw [show L = Nat.clog 2 (2*n*r) from public_logWidth n r]
      exact Nat.le_pow_clog (by decide) _
    exact (show r*n ≤ 2*n*r by nlinarith).trans (pow.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  apply seedWidthFrame_rowWork S plan base small _ hL
  rw [depth]
  exact (show (boundary S start 0).edges ≤ (boundary S start 0).volume (CoverScale.sites (Cube D) start)
    by dsimp only [Shape.volume]; omega).trans (((rows r hr).1 0 (Nat.zero_le _)).trans fit)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenSeedInitial
section
/-! # Initial frozen-row, geometry and width frame of the actual grouped seed -/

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

/-- The initial physical immutable-row format before any choice of private
routed query witness, sidecar or coefficient table. -/
noncomputable abbrev seedFormat (copies : ℕ) := Format.bottom
  (FrozenTape.Seed.rows n r order position (groupedGridRows G axes d order position copies).edge groups copies) 0 w

variable {σ : Type} [Fintype σ] (base : Frame σ (Pins S (d+1) (boundary S (d+1)) (60*logWidth r n) 0))

local notation3 "fmt" => seedFormat G order position copies

/-- The actual initial public frame, sharing the geometric and width pass and
appending the literal original sparse records in the same physical row names. -/
noncomputable def seedTapeFrame : Frame σ (ProgramSchemas.outerPins S (d+1) w fmt 0) :=
  parallelFrame (seedWidthFrame S plan base) (Bottom.frame rs₀ 0 w key₀)

/-- Publishing the original sparse box references and ties adds at most two
constant gates to the real measured grouped-grid frame. -/
theorem seedTapeFrame_size :
    (seedTapeFrame S plan G order position base).size ≤ (seedWidthFrame S plan base).size+2 := by
  exact (parallelFrame_size (seedWidthFrame S plan base) (Bottom.frame rs₀ 0 w key₀)).le.trans
    (Nat.add_le_add_left (Bottom.frame_size (σ:=σ) rs₀ 0 w key₀) _)

/-- The gate coefficient and exponent at the base precede the verifier witness
and even its public input assignment. -/
theorem seedTapeFrame_rowWork (small : base.size ≤ 2) (edgeFit : (B 0).edges ≤ 2^w) (hL : 1 ≤ logWidth r n) :
    (seedTapeFrame S plan G order position base).size+1 ≤ rowWork (5+64000*66^3)
      (CoverScale.sites (Cube D) (d+1)) (logWidth r n) 3 (bottom (D:=D) (d+1)) := by
  have widths := seedWidthFrame_rowWork S plan base small edgeFit hL
  have two := seedTapeFrame_size S plan G order position base
  let vol := (bottom (D:=D) (d+1)).volume (CoverScale.sites (Cube D) (d+1))
  have vpos : 0 < vol := by unfold vol Shape.volume; omega
  have unit : 1 ≤ vol*(logWidth r n)^3 := Nat.mul_pos vpos (Nat.pow_pos hL)
  unfold rowWork at widths ⊢
  change _ ≤ (5+64000*66^3)*vol*(logWidth r n)^3
  have calcEq : (5+64000*66^3)*vol*(logWidth r n)^3 =
      (3+64000*66^3)*vol*(logWidth r n)^3 + 2*(vol*(logWidth r n)^3) := by ring
  rw [calcEq]
  change _ ≤ (3+64000*66^3)*vol*(logWidth r n)^3 at widths
  omega

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI
end
