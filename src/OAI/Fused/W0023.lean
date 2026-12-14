-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0009
import OAI.Fused.B0377x1a
import OAI.Fused.B0364
import OAI.Fused.B0378x0
import OAI.Fused.W0007
import OAI.Fused.W0001b
import OAI.Fused.B0360
import OAI.Fused.B0349x0
import OAI.Computability.BorderVNP.PackedInheritedBirthRaw
import OAI.Fused.B0176
import OAI.Fused.B0242
import OAI.Computability.BorderVNP.PackedInheritedBirthRawFrame
import OAI.Fused.B0361a
import OAI.Fused.B0365

-- SOURCE OAI.Computability.BorderVNP.PackedSewnTileItemFits
section
/-! # Address and width bounds of positive frozen tile operands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Fragment.Tile CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
set_option quotPrecheck false

variable {D R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
local notation "g" => blockWidth (r*n) V
local notation "w₀" => G.program.length+t
local notation "lane" => groupedLane G V hV groups copies count
open private tile_room from OAI.Fused.W0009
local notation "room" => tile_room G hV
local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h)) (fun _ : FreeBlock R V => g) (BlockHosts.groupOwner (N := FineView.layout N lane) (V := V) h)
local notation "tm" => teamBlocks groups copies count
local notation "params" => (⟨R,r,w₀,link,g,V⟩ : FieldExport.Params)
variable (oldEdge : N.Edge ↪ Fin old) (oldPort : (Fin groups × Fin V) ↪ Fin (groups*V))
local notation "edge" => FieldExport.mergedEdges params (⟨hg,small,room⟩ : (params).Valid) oldEdge
local notation "port" => (finProdFinEquiv : FreeBlock R V ≃ Fin ((R+1)*V)).toEmbedding

variable {σ : Type*} {W : ℕ} (f : Inputs σ (groups*V) (old+4*(R+1)*V) ((R+1)*V) W)
    (x : σ → Bool) (owner : N.Site → ℕ)

variable (v : N.Site) (a : Attached N v) (i : Fin copies)
local notation "u" => (tm).symm (a.val.1,i)
local notation "runspec" => TileRuns.Run R r w₀ link g u a.val.2.val
local notation "readAt" => copyRead G hV count N h hg oldEdge oldPort edge port v a i
local notation "fr" => fragment G hV count N h hg oldEdge oldPort edge port v a i
local notation "itemAt" => item count u a.val.2 old hg small room


/-- The enabled public operands fit the word width whenever the two true site inputs fit. -/
theorem tileItem_fits (cols : TileColumns G hV count N h hg small oldEdge oldPort f x owner)
    (q : runspec) (pos : 0 < q.width) (oldFit : incoming N v < 2^W) (newFit : incoming out v < 2^W) :
    f.Fits x (itemAt q) := by
  have team := (tm).apply_symm_apply (a.val.1,i)
  have oldSlot := cols.original v a
  have endOld := portEnd_le N oldEdge oldPort v a
  change portStart N oldEdge oldPort v a+copies*g ≤ incoming N v at endOld
  have nextCopy := Nat.mul_le_mul_right g (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at nextCopy
  have fit := q.fit
  have low : q.first < g := by omega
  have target := tile_source G hV count N h hg small oldEdge oldPort f x owner v a i cols q pos
  refine ⟨?_,?_,?_⟩
  · simp only [item,team,Prod.mk.eta,oldSlot]
    omega
  · change q.width < 2^W
    omega
  · intro e he
    rw [he,Option.map_some] at target
    change some _ = (if h : q.first<g then (readAt ⟨q.first,h⟩).map Fin.val else none) at target
    rw [dite_eq_left low] at target
    cases re : readAt ⟨q.first,low⟩ with
    | none => rw [re] at target; contradiction
    | some j =>
      rw [re,Option.map_some,Option.some.injEq] at target
      exact target ▸ j.isLt.trans newFit

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnTilePhysicalSemantic
section
/-! # Actual old and new singleton-site columns of the sewn tile candidate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Fragment.Tile CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
set_option quotPrecheck false

variable {D R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
local notation "g" => blockWidth (r*n) V
local notation "w₀" => G.program.length+t
local notation "lane" => groupedLane G V hV groups copies count
open private tile_room from OAI.Fused.W0009
local notation "room" => tile_room G hV
local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h)) (fun _ : FreeBlock R V => g) (BlockHosts.groupOwner (N := FineView.layout N lane) (V := V) h)
local notation "tm" => teamBlocks groups copies count
local notation "params" => (⟨R,r,w₀,link,g,V⟩ : FieldExport.Params)
variable (oldEdge : N.Edge ↪ Fin old) (oldPort : (Fin groups × Fin V) ↪ Fin (groups*V))
local notation "edge" => FieldExport.mergedEdges params (⟨hg,small,room⟩ : (params).Valid) oldEdge
local notation "port" => (finProdFinEquiv : FreeBlock R V ≃ Fin ((R+1)*V)).toEmbedding

variable {γ σ τ : Type*} [Fintype γ] [Fintype σ] [Fintype τ] {s C C' d d' k k' W : ℕ}
    (F : Fields s old (groups*V) C d k W σ)
    (B : Fields s (old+4*(R+1)*V) ((R+1)*V) C' d' k' W τ)
    (oldPin : σ → γ) (newPin : τ → γ) (hd : d ≤ W) (zero : γ) (x : γ → Bool)
    (oldName : N.Site ↪ Fin s) (newName : N.Site ↪ Fin s)
local notation "z" => (physicalBase F B oldPin newPin).eval x
local notation "fields" => physicalFields (m := old+4*(R+1)*V) (n := (R+1)*V) F oldPin hd zero
local notation "siteCode" => fun v => (F.sites (oldName v)).val

/-- Both singleton-cell scans and the old port pointer implement all columns used by the scalar fragment proof. -/
theorem TileColumns.of_physical (hz : x zero = false)
    (rowMajor : ∀ p, oldPort p = finProdFinEquiv p)
    (before : Views.EndpointData N F oldName oldEdge oldPort (x ∘ oldPin))
    (after : Views.EndpointData out B newName edge port (x ∘ newPin))
    (oldRoom : ∀ v, incoming N v < 2^W) (newRoom : ∀ v, incoming out v < 2^W) :
    TileColumns G hV count N h hg small oldEdge oldPort fields z siteCode := by
  constructor
  · intro p
    rw [physical_owner F B oldPin newPin hd zero x hz,← rowMajor p]
    exact before.attach p
  · intro v a
    rw [physical_oldStart F B oldPin newPin hd zero x,← rowMajor a.val]
    exact Views.attached_value N F oldName oldEdge oldPort before oldRoom v a
  · intro v a
    rw [physical_newStart F B oldPin newPin hd zero x]
    exact Views.attached_value out B newName edge port after newRoom v a
  · intro c
    rw [physical_newStart F B oldPin newPin hd zero x]
    exact Views.source_from_endpoints out B newName edge port after newRoom (.inr c)
  · intro c
    rw [physical_newStart F B oldPin newPin hd zero x]
    exact Views.dest_from_endpoints out B newName edge port after newRoom (.inr c)

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnFragmentOwners
section
/-! # Real owners of the joined exterior fragment passes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork (Frame)

/-- Every enabled descriptor in the published array is the parse of an occupied slot. -/
theorem exists_slot_of_mem {n w : ℕ} {x : Pin n w → Bool} {p : Parsed} (hp : p ∈ list x) :
    ∃ i, active x i = true ∧ parse x i = p := by
  obtain ⟨i,_,eq⟩ := List.mem_filterMap.mp hp
  cases live : active x i <;> simp [live] at eq
  exact ⟨i,live,eq⟩

/-- The two physical operand arrays share the same named site keys. -/
theorem joinFrame_owners {σ V : Type} [Fintype σ] {n m w : ℕ} (left : Frame σ (Pin n w))
    (right : Frame σ (Pin m w)) (x : σ → Bool) (key : V → ℕ)
    (h₁ : ∀ p ∈ list (left.eval x), ∃ v, p.site=key v) (h₂ : ∀ p ∈ list (right.eval x), ∃ v, p.site=key v) :
    ∀ p ∈ list ((joinFrame left right).eval x), ∃ v, p.site=key v := by
  rw [joinFrame_list]
  intro p hp
  exact (List.mem_append.mp hp).elim (h₁ p) (h₂ p)

end Packing.SewnField.Fragment

namespace Packing.SewnField.WireFragments

open Crossing CellAddressCircuit CellAddressPhysical ParseBatchSort Inherited
open scoped Classical

variable {D s m n M N C k w : ℕ} {A σ τ : Type} [Fintype A] [Fintype σ] [Fintype τ]
    {bits : A → ℕ} (L : Network D A bits) (siteID : L.Site ↪ Fin s) (edgeID : L.Edge ↪ Fin m) (portID : A ↪ Fin n)
variable (F : Fields s m n C w k w σ) (B : Fields s M N C w k w τ) (old : σ → τ)
    (present : Fin m → σ) (retained : Fin m → Fin M) (x : τ → Bool)

omit [Fintype A] in
/-- An enabled wire fragment's owner is the true old source or destination site; a
self-loop supplies just its source-end occurrence. This uses only the old incidence scan. -/
theorem owners (beforeOK : Views.EndpointData L F siteID edgeID portID (x ∘ old))
    (occupied : ∀ i, x (old (present i)) = true ↔ i ∈ Set.range edgeID) :
    ∀ a ∈ Fragment.list ((frame F B old present retained).eval x), ∃ v, a.site = (F.sites (siteID v)).val := by
  intro a ha
  obtain ⟨i,live,rfl⟩ := Fragment.exists_slot_of_mem ha
  obtain ⟨⟨v,⟨e,_⟩⟩,rfl⟩ := (active_range L edgeID F B old present retained siteID portID x beforeOK occupied i).mp live
  refine ⟨v,?_⟩
  rw [index,frame_parse]
  by_cases src : L.src e.val=v
  · simpa only [src,decide_true,Layer.edgeEnd,ite_true,Function.comp_def] using
      (beforeOK.src e.val).trans (congrArg (fun u => (F.sites (siteID u)).val) src)
  · simpa only [decide_eq_false src,Layer.edgeEnd,Bool.false_eq_true,ite_false,Function.comp_def] using
      (beforeOK.dst e.val).trans (congrArg (fun u => (F.sites (siteID u)).val) (e.property.resolve_left src))

end Packing.SewnField.WireFragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnTileOwners
section
/-! # Each enabled retained-port fragment belongs to a real old site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Fragment.Tile CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
set_option quotPrecheck false

variable {D R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
local notation "g" => blockWidth (r*n) V
local notation "w₀" => G.program.length+t
local notation "lane" => groupedLane G V hV groups copies count
include hV in
private theorem tile_room : r*(2*w₀+R*link) ≤ V*g := gridRoom G hV
local notation "room" => tile_room G hV
local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h)) (fun _ : FreeBlock R V => g) (BlockHosts.groupOwner (N := FineView.layout N lane) (V := V) h)
local notation "tm" => teamBlocks groups copies count
local notation "params" => (⟨R,r,w₀,link,g,V⟩ : FieldExport.Params)
variable (oldEdge : N.Edge ↪ Fin old) (oldPort : (Fin groups × Fin V) ↪ Fin (groups*V))
local notation "edge" => FieldExport.mergedEdges params (⟨hg,small,room⟩ : (params).Valid) oldEdge
local notation "port" => (finProdFinEquiv : FreeBlock R V ≃ Fin ((R+1)*V)).toEmbedding

variable {σ : Type*} {W : ℕ} (f : Inputs σ (groups*V) (old+4*(R+1)*V) ((R+1)*V) W)
    (x : σ → Bool) (owner : N.Site → ℕ)

variable [Fintype σ]
local notation "y" => (frame f (slot count old hg small room)).eval x

/-- Decode the copy, tile and six-slot address of each active old port operand. Its
assigned site is the attachment of that original tile, including linked and clamped lanes. -/
theorem tile_owners (cols : TileColumns G hV count N h hg small oldEdge oldPort f x owner)
    (oldFit : ∀ v, incoming N v < 2^W) (newFit : ∀ v, incoming out v < 2^W) :
    ∀ p ∈ Fragment.list y, ∃ v, p.site = owner v := by
  intro p hp
  obtain ⟨j,live,rfl⟩ := Fragment.exists_slot_of_mem hp
  obtain ⟨⟨team,tile,j⟩,rfl⟩ := (ordinal R V).surjective j
  obtain ⟨⟨group,i⟩,rfl⟩ := (tm).symm.surjective team
  let v := N.attach (group,tile)
  let a : Attached N v := ⟨(group,tile),rfl⟩
  let key := ordinal R V ((tm).symm (group,i),tile,j)
  let runs := TileRuns.runs (r:=r) (w:=w₀) ((tm).symm (group,i)) tile.val hg small
  let operand := item count ((tm).symm (group,i)) tile old hg small room
  let read (a : Fin (R+1) × Fin V × Fin 6) :=
    ((TileRuns.runs (r:=r) (w:=w₀) a.1 a.2.1.val hg small)[a.2.2.val]?).map (item count a.1 a.2.1 old hg small room)
  have sl : slot count old hg small room key = runs[j.val]?.map operand :=
    congrArg read ((ordinal R V).symm_apply_apply ((tm).symm (group,i),tile,j))
  have enabled := (active_iff f (slot count old hg small room) x key).mp live
  obtain ⟨row,hit,positive⟩ := enabled
  rw [sl] at hit
  cases get : runs[j.val]? with
  | none => simp [get] at hit
  | some q =>
    have eq : operand q = row := by simpa [get] using hit
    subst row
    change 0 < q.width at positive
    have fit := tileItem_fits G hV count N h hg small oldEdge oldPort f x owner v a i cols q positive (oldFit v) (newFit v)
    have read := (parse_eq f (slot count old hg small room) x (by rw [sl,get]; rfl) fit).trans
      (tileItem_parsed G hV count N h hg small oldEdge oldPort f x owner v a i cols q positive)
    exact ⟨v,congrArg Fragment.Parsed.site read⟩

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnRecordCompile
section
/-! # Compiling sparse sewing intervals and their public site-local operands

The first pass orders and coalesces genuine geometric fragments. Two batched
lookups on the resulting owner words read the measured work and complete old
extent. The final pass freezes the interval descriptors on the same bus.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open SewnField Crossing PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

/-- Index a bit of a source site’s work or total-size word. -/
abbrev Amounts (s w : ℕ) := Fin s × Bool × Fin w
/-- Input pins for the merged fragment together with its source-site amount table. -/
abbrev Columns (s n w : ℕ) := Fragment.Pin n w ⊕ Amounts s w

variable {s n w : ℕ} (code : Fin s ↪ Fin (2^w))

private noncomputable def amount (b : Bool) : Frame (Columns s n w) (Fin n × Fin w) :=
  PackedLookup.lookup (layout (Fin s) (Fin n)) code (fun v j => .input (.inr (v,b,j))) (fun i j => .input (.inl (i,.inr (0,j))))

private def readPin : Input n w → Columns s n w ⊕ ((Fin n × Fin w) ⊕ (Fin n × Fin w))
  | .inl z => .inl (.inl z)
  | .inr (i,b,j) => .inr (if b then .inr (i,j) else .inl (i,j))

/-- Look up both true old site prefixes once per active owner in the maximal sparse rectangle. -/
noncomputable def addressFrame : Frame (Columns s n w) (Input n w) :=
  (parallelFrame (amount code false) (amount code true)).withInput.select readPin

private theorem amount_size (b : Bool) : (amount (n:=n) code b).size ≤ lookupCost s n w w := by
  have h := queries_size (layout (Fin s) (Fin n)) (fun v => fixed (σ:=Columns s n w) (code v))
    (fun v j => .input (.inr (v,b,j))) (fun i j => .input (.inl (i,.inr (0,j))))
    1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simpa only [amount,PackedLookup.lookup,lookupCost,Fintype.card_fin,Nat.mul_one] using h

/-- Only the two physical sparse key searches contribute new gates in the address frame. -/
theorem addressFrame_size : (addressFrame (n:=n) code).size ≤ 2*lookupCost s n w w := by
  simp only [addressFrame,Frame.select_size,Frame.withInput_size,parallelFrame_size,two_mul]
  exact Nat.add_le_add (amount_size ..) (amount_size ..)

/-- The merged interval frame is forwarded without changing its enable or data words. -/
theorem addressFrame_fragment (x : Columns s n w → Bool) (z : Fragment.Pin n w) :
    (addressFrame code).eval x (.inl z) = x (.inl z) := by simp [addressFrame,readPin]

/-- A real site lookup reads the actual selected old scalar, including leading zeroes. -/
theorem addressFrame_value (x : Columns s n w → Bool) (i : Fin n) (v : Fin s) (b : Bool)
    (owner : (Fragment.parse (x ∘ Sum.inl) i).site = (code v).val) :
    value (fun j => (addressFrame code).eval x (.inr (i,b,j))) = value (fun j => x (.inr (v,b,j))) := by
  let table (a : Fin s) (j : Fin w) : Expr (Columns s n w) := .input (.inr (a,b,j))
  let query (r : Fin n) (j : Fin w) : Expr (Columns s n w) := .input (.inl (r,.inr (0,j)))
  have address : wordValue x (query i) = (code v).val := owner
  have h := PackedLookup.lookup_value (layout (Fin s) (Fin n)) code table query x i v address
  change value (fun j => (amount code b).eval x (i,j)) = value (fun j => x (.inr (v,b,j))) at h
  cases b <;> simpa only [addressFrame,readPin,Frame.select_eval,Frame.withInput_eval_inr,Bool.false_eq_true,
    ite_false,ite_true,parallelFrame_eval_inl,parallelFrame_eval_inr] using h

variable {σ : Type*} [Fintype σ] (raw : Frame σ (Fragment.Pin n w)) (col : Amounts s w → σ)

private noncomputable def together :=
  parallelFrame ((Fragment.maximal n w).subst raw) (Frame.initial col)

/-- The original state, its true geometry, maximal sparse sort, and two authenticated prefix reads. -/
noncomputable def sourceFrame := (addressFrame code).subst (together raw col)

/-- All public sewing words of the new immutable terminal site section. -/
noncomputable def tape := (frame n w).subst (sourceFrame code raw col)

/-- Gate count in terms of the physical fragment rectangle and real old site slots. -/
theorem tape_size : (tape code raw col).size ≤ raw.size + 3000*(n+1)*(w+Nat.clog 2 n+1)^3 +
    2*lookupCost s n w w + (2*n*(1+w)+9*n*w)*(16*w+22) := by
  simp only [tape,sourceFrame,together,Frame.subst_size,parallelFrame_size,Frame.initial_size,Nat.add_zero]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Fragment.maximal_size n w) _) (addressFrame_size code)) frame_size

/-- Real physical merged interval output inside the final encoder. -/
theorem source_fragment (x : σ → Bool) :
    (sourceFrame code raw col).eval x ∘ Sum.inl = (Fragment.maximal n w).eval (raw.eval x) := by
  funext z
  simp [sourceFrame,together,addressFrame_fragment]

/-- The work prefix and old extent are loaded from precisely the owner of the merged slot. -/
theorem source_base (x : σ → Bool) (i : Fin n) (v : Fin s) (b : Bool)
    (owner : (Fragment.parse ((Fragment.maximal n w).eval (raw.eval x)) i).site = (code v).val) :
    value (fun j => (sourceFrame code raw col).eval x (.inr (i,b,j))) = value (fun j => x (col (v,b,j))) := by
  let y := (together raw col).eval x
  have hy : y ∘ Sum.inl = (Fragment.maximal n w).eval (raw.eval x) := by
    funext z; simp [y,together]
  have h := addressFrame_value code y i v b (hy ▸ owner)
  simpa only [sourceFrame,Frame.subst_eval,y,together,parallelFrame_eval_inr,Frame.initial_eval] using h

end Packing.Inherited.FrozenTape.Sewn

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnWireOwners
section
/-! # Every live retained-cable fragment has a genuine terminal site owner -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.WireFragments

open Crossing Inherited CellAddressCircuit CellAddressPhysical ParseBatchSort
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport
open scoped Classical

variable {D s m n C k w : ℕ} {A P : Type} {bits : A → ℕ} (L : Network D A bits)
variable (siteID : L.Site ↪ Fin s) (edgeID : L.Edge ↪ Fin m)
variable {σ : Type} [Fintype σ] (F : Fields s m n C w k w σ) (p : Params) (name : ℕ → ℕ → ℕ)
variable (present : Fin m → σ) (hp : p.Valid) (lane : P ↪ Σ a, Fin (bits a))
variable {physical : PublicPort p.R p.processors p.literal p.link ≃ P} (hosts : BlockHosts (FineView.layout L lane) physical p.g)
variable (x : σ ⊕ Bool → Bool)
variable (post : Views.EndpointData (finalLayout p hosts) (FieldExport.fields F p name)
    siteID (mergedEdges p hp edgeID) finProdFinEquiv.toEmbedding x)

include post in
/-- The already represented sewn geometry identifies the site of every active old-wire
fragment. Unused rectangular slots cannot emit a fragment, since their width is zero. -/
theorem owners_of_sewn (a : Fragment.Parsed)
    (member : a ∈ Fragment.list ((sewnFrame F p name present).eval x)) :
    ∃ v, a.site = (F.sites (siteID v)).val := by
  let B := FieldExport.fields F p name
  let y := (sewnFrame F p name present).eval x
  change a ∈ (List.finRange (2*m)).filterMap (fun i => if Fragment.active y i then some (Fragment.parse y i) else none) at member
  obtain ⟨i,_,hm⟩ := List.mem_filterMap.mp member
  obtain ⟨⟨row,side⟩,rfl⟩ := ordinal.surjective i
  split at hm
  next enabled =>
    obtain rfl := Option.some.inj hm
    have live := (frame_active F B Sum.inl present (retainedRow m p.slots) x row side).mp enabled
    have occupied : row ∈ Set.range edgeID := by
      by_contra h
      have empty : retainedRow m p.slots row ∉ Set.range (mergedEdges p hp edgeID) := by
        rintro ⟨e,eq⟩
        cases e with
        | inl e => exact h ⟨e,Sum.inl.inj (finSumFinEquiv.injective eq)⟩
        | inr c =>
          have impossible : (Sum.inr (p.ordinal hp c) : Fin m ⊕ Fin p.slots) = .inl row := finSumFinEquiv.injective eq
          cases impossible
      have width := post.edgeHole _ empty
      simp only [fields,retainedRow,Equiv.symm_apply_apply,Sum.elim_inl,Function.comp_def] at width
      exact (Nat.ne_of_gt live.2.1) width
    obtain ⟨e,rfl⟩ := occupied
    have actual := frame_parse F B Sum.inl present (retainedRow m p.slots) x (edgeID e) side
    change ∃ v, (Fragment.parse y _).site = (F.sites (siteID v)).val
    have label : (Fragment.parse y (ordinal (edgeID e,side))).site = value (x ∘ Sum.inl ∘ F.ptr (Layer.edgeEnd (edgeID e) side)) :=
      congrArg Fragment.Parsed.site actual
    rw [label]
    cases side with
    | false =>
      refine ⟨L.dst e,?_⟩
      have ptr := post.dst (.inl e)
      change value (x ∘ B.ptr (.inl (.inr (finSumFinEquiv (Sum.inl (edgeID e) : Fin m ⊕ Fin p.slots))))) =
        (F.sites (siteID (L.dst e))).val at ptr
      simpa only [Layer.edgeEnd, Bool.false_eq_true, ite_false, B, fields, Equiv.symm_apply_apply,
        Sum.elim_inl,Function.comp_def] using ptr
    | true =>
      refine ⟨L.src e,?_⟩
      have ptr := post.src (.inl e)
      change value (x ∘ B.ptr (.inl (.inl (finSumFinEquiv (Sum.inl (edgeID e) : Fin m ⊕ Fin p.slots))))) =
        (F.sites (siteID (L.src e))).val at ptr
      simpa only [Layer.edgeEnd, ite_true, B, fields, Equiv.symm_apply_apply,Sum.elim_inl,Function.comp_def] using ptr
  next => cases hm

end Packing.SewnField.WireFragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedPaidPins
section
/-! # Intrinsic seed-packet pins of each paid site

Each bundle's static reference selects its own endpoint in the sewn layout.
The virtual endpoint prefix is measured with zero auxiliary storage, so adding
the site's work places the complete incoming cable in intrinsic coordinates.
The frozen packet expressions then give precisely the site's birth rows and
their relocation marks, for internal edges, self-loops and terminal feeders.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.PaidSite

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep
open BankJoint BankPacket
open scoped Classical
open private paidReference from OAI.Fused.B0347

private theorem atOwner {D ne np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (v : N.Site) (z : Incident N v) (edge : N.Edge) (hz : z.val = edge) (side : Bool)
    (hs : (if side then N.src edge else N.dst edge) = v) :
    (if side then wireStart N edgeID portID (N.src edge) ⟨edge,.inl rfl⟩
     else wireStart N edgeID portID (N.dst edge) ⟨edge,.inr rfl⟩) = wireStart N edgeID portID v z := by
  subst edge
  rcases z with ⟨z,hz⟩
  cases side <;> dsimp only [Bool.false_eq_true,ite_false,ite_true] at hs ⊢ <;> subst v <;> rfl

variable {D m ne np : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (s : S) (a : Fin e.count) (v : (e.net a).Site)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)

local notation3 "G₀" => (output e p bin perm positive first q).layout
local notation3 "tag₀" => (Sum.inr (Sum.inr ⟨a,v⟩) : TemplateSite e)
local notation3 "ws" => PaidBox.widths (e.net a) v
local notation3 "cp₀" => Subtype.val (q s) a
local notation3 "start₀" => starts e p bin perm positive first q s a v edgeID portID

/-- The selected end of every paid template bundle is the actual incident cable
used by the local sparse program. The source is selected at a paid self-loop. -/
theorem referenced_start (r : Fin (Fintype.card (PaidBox.Bundle (e.net a) v))) :
    ∃ u side, reference e tag₀ r = some (u,side) ∧
      let edge : (G₀).Edge := .inr (.inr ⟨s,u⟩)
      (if side then wireStart G₀ edgeID portID ((G₀).src edge) ⟨edge,.inl rfl⟩
       else wireStart G₀ edgeID portID ((G₀).dst edge) ⟨edge,.inr rfl⟩) = start₀ r := by
  let B := PaidBox.Bundle (e.net a) v
  let code (z : B) : TemplateEdge e × Bool := match z with
    | .inl z => (.inr (.inr ⟨a,z.val⟩),decide ((e.net a).src z.val = v))
    | .inr z => (.inr (.inl (a,z.val)),false)
  let z := (Fintype.equivFin B).symm r
  let cable := PaidPhysical.cable e p bin perm positive first q s a v z
  have href : reference e tag₀ r = some (code z) := by
    change paidReference e a v z = some (code z)
    cases z <;> rfl
  have hz : cable.val = .inr (.inr ⟨s,(code z).1⟩) := by
    change (PaidPhysical.cable e p bin perm positive first q s a v z).val = _
    cases z <;> rfl
  have hs := reference_site e p bin perm positive first q s tag₀ r (code z).1 (code z).2 href
  exact ⟨(code z).1,(code z).2,href,atOwner G₀ edgeID portID _ cable _ hz _ hs⟩

variable (position : e.Entry → ℕ)
local notation3 "state₀" => physical e p bin perm positive first q s a v edgeID portID position

/-- The common seed-packet emitter returns exactly the private persistent rows
when fed the site's zero offsets, physical histogram and intrinsic cable bases. -/
theorem emitted_rows (raw : Raw e → ℕ) (hc : raw (.inl (some a)) = cp₀)
    (ho : raw (.inr ⟨tag₀,none⟩) = 0) (hi : raw (.inr ⟨tag₀,some none⟩) = 0)
    (hb : ∀ r : Fin (Fintype.card (PaidBox.Bundle (e.net a) v)),
      raw (.inr ⟨tag₀,some (some r)⟩) = work ws cp₀ + start₀ r) :
    emitted e first raw tag₀ = (state₀).rows := by
  let f := PaidBox.tableFactor e position a v
  have fields : (fun i : Operands e tag₀ => word e raw (pin e tag₀ i)) =
      PaidBinding.fields ws cp₀ 0 0 (source ws cp₀ start₀) := by
    funext i
    rcases i with _ | _ | h | r
    · exact ho
    · exact hi
    · exact congrArg (fun c => PaidBox.header ws c h) hc
    · exact hb r
  have hrows : (state₀).rows = (PaidBinding.fragment ws cp₀ 0 0 (source ws cp₀ start₀) [[f]]).records := by
    exact congrArg CellSparse.Directory.records (directory ws cp₀ (incoming G₀ (PaidPhysical.site e p bin perm positive first q s a v)) start₀ f)
  rw [hrows]
  change (BankPacket.Paid.rows ws).map (RecordCode.read (fun i : Operands e tag₀ => word e raw (pin e tag₀ i))) = _
  rw [fields]
  rfl

/-- The relocation marks belong to precisely the words of those same stored rows. -/
theorem emitted_marks (raw : Raw e → ℕ) (h : emitted e first raw tag₀ = (state₀).rows) :
    ((rows e first tag₀).flatMap markedCode).map
      (fun z => (z.1,z.2.eval (fun i => word e raw (pin e tag₀ i)))) = (state₀).markedWords := by
  rw [Site.markedWords,← h]
  simp only [emitted,List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro r _
  exact markedCode_eval r _

end Packing.Inherited.PaidSite

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedPaidEmit
section
/-! # Shared relative-address emitter writes the actual paid birth history

The seed compiler receives the virtual endpoint columns before any relocation.
At each paid site the emitted rows and all address marks equal the permanent
local history used in the observation and field models.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.PaidSite

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep
open BankJoint InheritedProfile
open scoped Classical

variable {D m ne np : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (s : S) (a : Fin e.count) (v : (e.net a).Site)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (position : e.Entry → ℕ)

local notation3 "G₀" => (output e p bin perm positive first q).layout
local notation3 "tag₀" => (Sum.inr (Sum.inr ⟨a,v⟩) : TemplateSite e)
local notation3 "ws" => PaidBox.widths (e.net a) v
local notation3 "cp₀" => Subtype.val (q s) a
local notation3 "start₀" => starts e p bin perm positive first q s a v edgeID portID
local notation3 "raw₀" => relativeRaw e p bin perm positive first q s edgeID portID
local notation3 "state₀" => physical e p bin perm positive first q s a v edgeID portID position

omit [NeZero D] in
/-- Work in the compiler is exactly the two input and staging blocks of the paid program. -/
theorem raw_work (j : ℕ) (hist : Fin e.count → ℕ) :
    intrinsicWork e j hist tag₀ = work ws (hist a) := by
  change 2*(∑ r,ws r)*hist a = hist a*(∑ r,ws r)+hist a*(∑ r,ws r)
  ring

/-- Each genuine intrinsic seed operand is the actual base of the paid-site cable in its finite bank. -/
theorem raw_base (r : Fin (Fintype.card (PaidBox.Bundle (e.net a) v))) :
    raw₀ (.inr ⟨tag₀,some (some r)⟩) = work ws cp₀ + start₀ r := by
  obtain ⟨u,side,href,hs⟩ := referenced_start e p bin perm positive first q s a v edgeID portID r
  rw [relative_raw_ref e p bin perm positive first q s edgeID portID tag₀ r u side href,raw_work]
  exact congrArg (work ws cp₀ + ·) hs

/-- The new paid-site rows installed in the attained history are the actual output
of the common public seed-packet encoder, including every private staging and bundle tie. -/
theorem relative_emitted :
    emitted e first raw₀ tag₀ = (state₀).rows :=
  emitted_rows e p bin perm positive first q s a v edgeID portID position raw₀ rfl rfl rfl
    (raw_base e p bin perm positive first q s a v edgeID portID)

/-- Its persistent address/ID relocation marks are emitted in precisely the recorded order. -/
theorem relative_marks :
    ((rows e first tag₀).flatMap markedCode).map
      (fun z => (z.1,z.2.eval (fun i => word e raw₀ (pin e tag₀ i)))) = (state₀).markedWords :=
  emitted_marks e p bin perm positive first q s a v edgeID portID position raw₀
    (relative_emitted e p bin perm positive first q s a v edgeID portID position)

end Packing.Inherited.PaidSite

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedSeedCapacity
section
/-! # Intrinsic seed locations fit in the selected physical tile budget

The incident area of one site is bounded by its tile's expanded records.
The two copied paid banks or padded profile work prefix is bounded by the
same record budget times the frozen seed multiplier. Together they bound
all input addresses of the intrinsic packet compiler.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep
open Inherited BankSite BankJoint CellAddresses
open scoped Classical
open private localRecords_mono from OAI.Fused.B0242

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Intrinsic seed work is covered by the full expanded physical charge. -/
theorem intrinsic_work_le (j : ℕ) (h : Fin e.count → ℕ) (total : ∑ i,h i = j) (v : TemplateSite e) :
    intrinsicWork e j h v ≤ BankCharges.volume e j h v := by
  rcases v with ⟨⟩ | t | ⟨i,v⟩
  · exact (work_profile e j h total (.inl ())).le
  · exact (work_profile e j h total (.inr t)).le
  · rw [PaidSite.raw_work]
    change h i*PaidBox.arity e i v + h i*PaidBox.arity e i v ≤ h i*(1+2*PaidBox.arity e i v)
    ring_nf
    omega

variable [NeZero D] {P S : Type} [Fintype P] [Fintype S] {bits : P → ℕ} (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool)
    (first : Fin D × Bool) (q : Counts e p bin perm)
local notation3 "G₀" => (output e p bin perm positive first q).layout

variable {T : Type*} (tile : (output e p bin perm positive first q).layout.Site → T)
    (prior payload : p.layout.Site → ℕ) (M : ℕ)
    (cap : ∀ t, localRecords (output e p bin perm positive first q).layout true
      (Sum.elim prior (fun _ => 0)) (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2))
      (fun v => tile v = t) ≤ M)

include cap in
/-- Every virtual-cell incidence bank is bounded by the actual physical tile cap. -/
theorem incoming_le_cap (v : (G₀).Site) : incoming G₀ v ≤ M := by
  let prev : (G₀).Site → ℕ := Sum.elim prior (fun _ => 0)
  let pay : (G₀).Site → ℕ := Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2)
  have h := wireCapacity_le G₀ id v prev pay
  exact h.trans ((localRecords_mono G₀ true prev pay (fun u hu => congrArg tile (show u = v from hu))).trans (cap (tile v)))

include cap in
/-- Full work and physical input slab, including loops, fit the chosen word budget. -/
theorem seed_slab_le (a : S) (v : TemplateSite e) :
    intrinsicWork e (blocks p.layout bin perm m a) (q a).val v +
      incoming G₀ (seedSite e p bin perm positive first q a v) ≤ BankCharges.bound e*M+M := by
  have hw := BankCharges.site_le e p bin perm positive first q tile prior payload M cap a v
  exact Nat.add_le_add ((intrinsic_work_le e _ _ (profileCounts_total e _ q a) v).trans ((Nat.le_add_left _ _).trans hw))
    (incoming_le_cap e p bin perm positive first q tile prior payload M cap _)

variable {ne np : ℕ} (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)

include cap in
/-- Each actual intrinsic location field of the frozen public seed encoder fits that same slab bound. -/
theorem relative_location_le (a : S) (z : Σ v : TemplateSite e, Location e v) :
    relativeRaw e p bin perm positive first q a edgeID portID (.inr z) ≤ BankCharges.bound e*M+M := by
  rcases z with ⟨v,(_ | _ | r)⟩
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · cases hr : reference e v r with
    | none => simp [relativeRaw,hr]
    | some pair =>
      obtain ⟨u,side⟩ := pair
      rw [relative_raw_ref e p bin perm positive first q a edgeID portID v r u side hr]
      have hv := reference_site e p bin perm positive first q a v r u side hr
      apply (Nat.add_le_add_left _ _).trans (seed_slab_le e p bin perm positive first q tile prior payload M cap a v)
      cases side
      · exact (Nat.le_add_right _ _).trans ((wireEnd_le G₀ edgeID portID _ ⟨.inr (.inr ⟨a,u⟩),.inr rfl⟩).trans_eq (congrArg (incoming G₀) hv))
      · exact (Nat.le_add_right _ _).trans ((wireEnd_le G₀ edgeID portID _ ⟨.inr (.inr ⟨a,u⟩),.inl rfl⟩).trans_eq (congrArg (incoming G₀) hv))

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedSeedPacket
section
/-! # Compiled immutable seed packets with physical resource bounds

The public finite gate list first computes intrinsic addresses from the real
pointer and width registers. It then serializes the origin, terminal and paid
records. Every intermediate arithmetic fit follows from the common tile cap
and one binary word-width bound chosen before the geometry and histogram.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep
open Inherited BankSite BankJoint ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    (first : Fin D × Bool) (hm : 0 < m) {S : Type} [Fintype S] {n s k u C d h w : ℕ}
    (seed : S ↪ Fin n) {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e s n) (edgeCapacity e k n) u C d h w σ)
    (counts : Frame σ (S × Option (Fin e.count) × Fin w))

include hm in
/-- A single bounded gate list emits every intrinsic seed packet, using the
real histogram and cell pointer/width columns on every admissible input. -/
theorem exists_seedPackets :
    ∃ f : Frame σ (S × Output e first × Fin w),
      f.size ≤ counts.size+(Views.frame F).size+6+Fintype.card S *
        ((adjustNodes e + BankCircuit.headerNodes D e.count m + PaidBox.nodeBound e + nodes e first) * (100*(w+1)^2)) ∧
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
          ∀ a (z : Output e first),
            value (fun j => f.eval x (a,z,j)) =
              (Packet.fieldList Packet.record (emitted e first (relativeRaw e p bin perm positive first q a edge portID) z.1))[z.2.val]?.getD 0 := by
  obtain ⟨source,hs,he⟩ := exists_relativeRawFrame e seed F counts
  obtain ⟨f,hf,run⟩ := exists_packetFrame e first w source
  refine ⟨f,?_,?_⟩
  · simp only [Nat.add_mul,Nat.mul_add] at hf ⊢
    omega
  · intro P _ bits p bin perm positive q oldSite oldEdge portID G site edge cell aux x rep hcount prior payload M cap room a z
    let U := BankCharges.bound e*M+M
    have hpos : 0 < addressCoefficient e first := by unfold addressCoefficient; omega
    have hU : U < 2^w := (Nat.lt_succ_self U).trans_le (Nat.le_mul_of_pos_left _ hpos) |>.trans room
    have hi : ∀ v, incoming G v < 2^w := fun v =>
      (incoming_le_cap e p bin perm positive first q cell prior payload M cap v).trans_lt ((Nat.le_add_left _ _).trans_lt hU)
    have hv := he p bin perm positive first q oldSite oldEdge portID cell aux x rep hi a (hcount a)
      (fun v => (seed_slab_le e p bin perm positive first q cell prior payload M cap a v).trans_lt hU)
    let raw := relativeRaw e p bin perm positive first q a edge portID
    have wordRoom : addressCoefficient e first * (max (BankCharges.bound e*M) U+1) < 2^w := by
      rwa [max_eq_right (Nat.le_add_right _ _)]
    obtain ⟨hfit,words⟩ := fits_physical e first p bin perm positive q hm cell prior payload M cap a raw (fun _ => rfl)
      (relative_location_le e p bin perm positive first q cell prior payload M cap edge portID a) wordRoom
    have h := run x a
    dsimp only at h
    rw [funext hv] at h
    exact h hfit z (words z)

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenBirthFields
section
/-! # Scalar locations of the immutable main birth records

The count at word zero precedes the payload. A record's first scalar follows
all words of the preceding records, and its finite column selects the exact
relocation tag and expression from the immutable template.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Birth

open BankPacket BankJoint Word CellSparse Shortening.StaticRows Crossing ParseBatchSort
open scoped Classical

private theorem tape_split {I : Type*} (rs : List (RecordCode I)) (r : Fin rs.length) :
    tape rs = .const rs.length :: ((rs.take r.val).flatMap RecordCode.words ++
      (rs[r].words ++ (rs.drop (r.val+1)).flatMap RecordCode.words)) := by
  have h := congrArg (List.flatMap RecordCode.words) (List.take_append_drop r.val rs).symm
  rw [List.flatMap_append,List.drop_eq_getElem_cons r.isLt,List.flatMap_cons] at h
  exact congrArg (List.cons (.const rs.length)) h

/-- Word index of the indicated scalar in the full length-prefixed main-packet tape. -/
def wordIndex {I : Type*} (rs : List (RecordCode I)) (r : Fin rs.length) (i : Fin rs[r].words.length) :
    Fin (tape rs).length :=
  ⟨((rs.take r.val).flatMap RecordCode.words).length+i.val+1,by
    rw [tape_split rs r]
    simp only [List.length_cons,List.length_append]
    have := i.isLt
    omega⟩

/-- This finite index reads the indicated word of that record, with every prefix and tag included. -/
theorem wordIndex_read {I : Type*} (rs : List (RecordCode I)) (r : Fin rs.length) (i : Fin rs[r].words.length) :
    (tape rs)[wordIndex rs r i] = rs[r].words[i] := by
  apply Option.some.inj
  change some (tape rs)[(wordIndex rs r i).val] = some rs[r].words[i.val]
  rw [←List.getElem?_eq_getElem (wordIndex rs r i).isLt,←List.getElem?_eq_getElem i.isLt]
  change (tape rs)[((rs.take r.val).flatMap RecordCode.words).length+i.val+1]? = rs[r].words[i.val]?
  rw [tape_split rs r,List.getElem?_cons_succ,List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,List.getElem?_append_left i.isLt]

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)
    (S : Type*) [Fintype S]

/-- All record slots of the immutable main bank at each seed site. -/
noncomputable abbrev Row := Σ sv : S × TemplateSite e, Fin (rows e first sv.2).length

/-- The single stored record expression at its finite template row. -/
noncomputable def code (r : Row e first S) : RecordCode (Operands e r.1.2) := (rows e first r.1.2)[r.2]

/-- Enumeration of each site's main records in source order, within one complete seed rectangle. -/
noncomputable def rowList : List (Row e first S) :=
  (List.ofFn (Fintype.equivFin (S × TemplateSite e)).symm).flatMap
    (fun z => List.ofFn (fun i : Fin (rows e first z.2).length => (⟨z,i⟩ : Row e first S)))

/-- Relocation roles are fixed by the actual immutable seed schema. -/
noncomputable def fieldTags (r : Row e first S) : List Kind := (markedCode (code e first S r)).map Prod.fst

omit [Fintype S] in
private theorem columns (r : Row e first S) : (fieldTags e first S r).length = (code e first S r).words.length := by
  rw [← markedCode_words (code e first S r),List.length_map,fieldTags,List.length_map]

/-- Select exactly the emitted binary scalar of this immutable record. -/
noncomputable def scalar (r : Row e first S) (i : Fin (fieldTags e first S r).length) : Output e first :=
  ⟨r.1.2,wordIndex (rows e first r.1.2) r.2 (Fin.cast (columns e first S r) i)⟩

/-- The frozen record is stored at the exact original compiler word indices. -/
noncomputable def schema (w : ℕ) : Schema (Row e first S) (S × Output e first × Fin w) where
  rows := rowList e first S
  tags := fieldTags e first S
  width _ := w
  pin r i b := (r.1.1,scalar e first S r i,b)

/-- Every scalar selected from the public word frame has its correct fixed relocation role. -/
theorem read {w d : ℕ} (x : Pins (Row e first S) (S × Output e first × Fin w) d → Bool)
    (raw : S → Raw e → ℕ) (h : ∀ a z, value (fun j => x (.inr (a,z,j))) =
      (Packet.fieldList Packet.record (emitted e first (raw a) z.1))[z.2.val]?.getD 0)
    (r : Row e first S) :
    (schema e first S w).read x r =
      marked ((code e first S r).read (fun i => word e (raw r.1.1) (pin e r.1.2 i))) := by
  let vals := fun i => word e (raw r.1.1) (pin e r.1.2 i)
  let c := code e first S r
  let codes := markedCode c
  rw [← markedCode_eval]
  unfold Schema.read
  apply List.ext_getElem
  · simp [schema,fieldTags]
  · intro i hi hj
    let j : Fin (fieldTags e first S r).length := ⟨i,by simpa [schema] using hi⟩
    let k := Fin.cast (columns e first S r) j
    let z := scalar e first S r j
    have hh := (h r.1.1 z).trans (expr_packet e first (raw r.1.1) z).symm
    have hc : expr e first z = c.words[k] := wordIndex_read _ _ _
    have hw : c.words[k] = (codes[i]'(by simpa only [List.length_map,codes,c] using hj)).2 := by
      have hmap := markedCode_words c
      simpa [codes,k,j] using (List.getElem_of_eq hmap.symm (i := i) (by exact k.isLt))
    have hs : value (fun b => x (.inr (r.1.1,z,b))) = (codes[i]'(by simpa only [List.length_map,codes,c] using hj)).2.eval vals :=
      hh.trans (congrArg (WidthExpr.eval vals) (hc.trans hw))
    rw [List.getElem_ofFn,List.getElem_map]
    apply Prod.ext
    · simp [schema,fieldTags]
    · exact hs

end Packing.Inherited.FrozenTape.Birth

end BorderVNP
end Computability
end OAI
end
