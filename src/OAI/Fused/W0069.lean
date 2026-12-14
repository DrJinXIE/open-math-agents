-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0390x1
import OAI.Fused.W0056
import OAI.Fused.B0378x0
import OAI.Fused.B0349x0
import OAI.Fused.B0390x0
import OAI.Fused.B0355x1
import OAI.Fused.B0235x1
import OAI.Fused.W0050
import OAI.Fused.B0364
import OAI.Fused.B0301x2

-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryHistoryFinal
section
/-! # The real cell's stored history and final incidence rows identify its complete directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open Crossing Shortening CellSparse Packet Packing Packing.Inherited FrozenTape LiveWords SiteWords
open private actual_table from OAI.Fused.W0056

variable {a C cap d t : ℕ} {R B U V E Orig A : Type}

private theorem inactive (S : Schema R B) (x : Pins R B d → Bool) (siteID : A ↪ Fin a)
    (allOwners : ∀ r ∈ S.rows, x (.inl (r,.inl ())) = true → ∃ v, owner x r = (siteID v).val)
    (j : Fin a) (absent : j ∉ Set.range siteID) : S.selected x j.val = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro r hr active
  obtain ⟨live,key⟩ := Bool.and_eq_true_iff.mp active
  obtain ⟨v,hit⟩ := allOwners r hr live
  exact absent ⟨v,Fin.ext (hit.symm.trans (of_decide_eq_true key))⟩

variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
variable (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
local notation3 "G₀" => directory S L boxes sh lh priv rep args x y cells off box

variable {D n p : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin a) (edgeID : N.Edge ↪ Fin n) (portID : P ↪ Fin p)
variable (state : N.Site → Site)

/-- The native sparse initializer's site-major directory is exactly the
mathematical network directory on every genuine cell. The two actual frozen
tapes provide all records, including empty blocks on unused sparse IDs. -/
theorem placed_directory (c : Fin C) (H : ℕ) (slot : Orig → ℕ) (fs : Orig → List Factor)
    (pub desc ext scratch burst : ℕ) (external : List Bool)
    (historical : S.Image x (siteID.trans Fin.valEmbedding) state)
    (final : L.Section y (siteID.trans Fin.valEmbedding) (FinalCell.binding N cell siteID edgeID portID state))
    (table : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots siteID (fun v => (state v).boxes) i)
    (bitBase : ∀ v, off (siteID v)=CellAddresses.siteBase N cell (cell v) siteID (fun z => (state z).size) ⟨v,rfl⟩)
    (boxBase : ∀ v, box (siteID v)=FinalCell.firstBox siteID (fun j => (cells j).val) state v) :
    ((G₀).placed c.castSucc H slot fs pub desc ext scratch burst external).directory =
      FinalCell.directory (fun i => (cells i).val) N cell siteID edgeID portID state c.val ((G₀).reports c.castSucc) := by
  let G := G₀
  let target := FinalCell.directory (fun i => (cells i).val) N cell siteID edgeID portID state c.val (G.reports c.castSucc)
  have bx : (G.cellBoxes c.castSucc).map (Source.factors fs) = target.boxes := by
    rw [FinalCell.directory_boxes,cell_boxes,List.map_flatMap]
    exact actual_table cells c _ _ fun i _ => table i
  have rs : G.cellRecords c.castSucc = target.records := by
    rw [FinalCell.directory_rows,cell_rows]
    apply actual_table
    intro i _
    cases key : Function.partialInv siteID i with
    | none =>
      have absent : i ∉ Set.range siteID := by
        rintro ⟨v,rfl⟩
        rw [Function.partialInv_left siteID.injective] at key
        contradiction
      rw [rows_at_anchor,inactive S x siteID historical.owners i absent,inactive L y siteID final.owners i absent]
      simp [FinalCell.slots,key]
    | some v =>
      have eqn : siteID v=i := (siteID.injective.isPartialInv v i).mp key
      subst i
      rw [rows_at_image S L boxes sh lh priv rep args x y cells off box siteID state _ historical final.atSite v]
      simp [FinalCell.slots,key,bitBase,boxBase]
  change CellSparse.Directory.mk ((G.cellBoxes c.castSucc).map (Source.factors fs)) (G.cellRecords c.castSucc)
    (G.reports c.castSucc) = target
  rw [bx,rs]
  rfl

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryHistoryKeys
section
/-! # Gate-level site requests from the enabled, numerically encoded frozen owner columns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open Packing.Inherited FrozenTape ParseBatchSort ParseBatchLookup PackedHistogram VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open private zero_value from OAI.Fused.B0349x0

variable {a k w d t q : ℕ} {R B U V E σ A : Type}

/-- Physical table for one real final site's cell, bit start, and merged box start. -/
abbrev Column (k w : ℕ) := Fin k ⊕ (Bool × Fin w)

/-- Static pin selections on the actual joined public upstream frame. -/
structure Access (R B U V E σ : Type) (a d t k w : ℕ) where
  /-- The saved numeric records and owner flags of the historical site program. -/
  history : Pins R B d → σ
  /-- The final absolute incidence record bus. -/
  binding : Pins U V t → σ
  /-- The final cell, bit start, and box start of each stable site ID. -/
  table : Fin a → Column k w → σ
  /-- The shared private-size, report-address, and original-site pointer words. -/
  field : E × Fin w → σ
  /-- The validity bit propagated to the packet frame. -/
  valid : σ
  /-- One shared false wire for zero extension and empty field slots. -/
  zero : σ

/-- Copy a narrower big-endian word onto the suffix of a wider bus. -/
def widen {s z : ℕ} (h : s≤z) (f : Fin s → Expr σ) : Fin z → Expr σ :=
  fun j => prepend (fun _ : Fin (z-s) => .const false) f (j.cast (by omega))

theorem widen_value {s z : ℕ} (h : s≤z) (f : Fin s → Expr σ) (x : σ → Bool) :
    wordValue x (widen h f) = wordValue x f := by
  have cast_value {n m : ℕ} (he : n=m) (v : Fin m → Bool) : value (v ∘ Fin.cast he)=value v := by
    cases he; rfl
  have e := prepend_map (StatementCircuit.Expr.eval x) (fun _ : Fin (z-s) => (StatementCircuit.Expr.const false : Expr σ)) f
  have hc := cast_value (show z=s+(z-s) by omega)
    (fun j => (prepend (fun _ : Fin (z-s) => (StatementCircuit.Expr.const false : Expr σ)) f j).eval x)
  exact hc.trans ((congrArg value e).trans (by simp [value_prepend,zero_value,Function.comp_def,StatementCircuit.Expr.eval,wordValue]))

theorem widen_pin_size {s z : ℕ} (h : s≤z) (f : Fin s → σ) (j : Fin z) :
    (widen h (fun i => .input (f i)) j).size = 1 := by
  let e := prepend_map StatementCircuit.Expr.size (fun _ : Fin (z-s) => (StatementCircuit.Expr.const false : Expr σ))
    (fun i : Fin s => .input (f i))
  have he := prepend_map (fun _ : Unit => (1:ℕ)) (fun _ : Fin (z-s) => ()) (fun _ : Fin s => ())
  exact congrFun (e.trans he.symm) (j.cast (by omega))

variable (A₀ : Access R B U V E σ a d t k w) (hd : d≤q) (ht : t≤q) (room : a<2^q)

/-- Disabled row slots use the separate hole anchor. All original numeric owner
bits are forwarded, independently of how many old pieces share their site. -/
noncomputable def request : Slot a R U → Fin q → Expr σ
  | .inl i => fixed ⟨i.val,i.isLt.trans room⟩
  | .inr none => fixed ⟨a,room⟩
  | .inr (some (.inl r)) => fun j => mux (.input (A₀.history (.inl (r,.inl ()))))
      (widen hd (fun b => .input (A₀.history (.inl (r,.inr b)))) j) (fixed ⟨a,room⟩ j)
  | .inr (some (.inr u)) => fun j => mux (.input (A₀.binding (.inl (u,.inl ()))))
      (widen ht (fun b => .input (A₀.binding (.inl (u,.inr b)))) j) (fixed ⟨a,room⟩ j)

theorem request_size (r : Slot a R U) (j : Fin q) : (request A₀ hd ht room r j).size ≤ 8 := by
  rcases r with i | _ | r | u <;> simp [request,mux,StatementCircuit.Expr.size,widen_pin_size,fixed]

private theorem name_value {T X : Type} {d' : ℕ} (f : Pins T X d' → σ) (h : d'≤q)
    (x : σ → Bool) (r : T) (live : x (f (.inl (r,.inl ()))) = true → owner (x ∘ f) r < a) :
    wordValue x (fun j => mux (.input (f (.inl (r,.inl ()))))
      (widen h (fun b => .input (f (.inl (r,.inr b)))) j) (fixed ⟨a,room⟩ j)) =
      (name a (x ∘ f) r).elim a Fin.val := by
  by_cases yes : x (f (.inl (r,.inl ()))) = true
  · have bit : (fun j => (mux (.input (f (.inl (r,.inl ()))))
        (widen h (fun b => .input (f (.inl (r,.inr b)))) j) (fixed ⟨a,room⟩ j)).eval x) =
        fun j => (widen h (fun b => .input (f (.inl (r,.inr b)))) j).eval x := by
      funext j; simp [mux_eval,StatementCircuit.Expr.eval,yes]
    rw [wordValue,bit,← wordValue,widen_value]
    have hn : name a (x ∘ f) r = some ⟨owner (x ∘ f) r,live yes⟩ := dite_eq_left ⟨yes,live yes⟩
    rw [hn]
    rfl
  · have bit : (fun j => (mux (.input (f (.inl (r,.inl ()))))
        (widen h (fun b => .input (f (.inl (r,.inr b)))) j) (fixed ⟨a,room⟩ j)).eval x) =
        fun j => (fixed (σ := σ) ⟨a,room⟩ j).eval x := by
      funext j; simp [mux_eval,StatementCircuit.Expr.eval,yes]
    rw [wordValue,bit,← wordValue,fixed_value]
    simp [name,Function.comp_def,yes]

/-- On all actual roster slots the native address is exactly the real grouping
anchor, including every disabled history/binding row. -/
theorem request_value (S : Schema R B) (L : Schema U V) (x : σ → Bool)
    (old : ∀ r ∈ S.rows, x (A₀.history (.inl (r,.inl ()))) = true → owner (x ∘ A₀.history) r < a)
    (last : ∀ u ∈ L.rows, x (A₀.binding (.inl (u,.inl ()))) = true → owner (x ∘ A₀.binding) u < a)
    (i : Fin (roster a S L).length) :
    wordValue x (request A₀ hd ht room ((roster a S L).get i)) =
      (anchor S L (x ∘ A₀.history) (x ∘ A₀.binding) i).val := by
  have mem := List.get_mem (roster a S L) i
  unfold anchor
  rcases z : (roster a S L).get i with j | _ | r | u
  · simp [request,siteOf,anchorSlot]
  · simp [request,siteOf,holeSlot]
  · rw [z] at mem
    have rm : r ∈ S.rows := by simpa [roster] using mem
    have key := name_value room A₀.history hd x r (old r rm)
    change _ = ((name a _ _).elim (holeSlot a S L) (anchorSlot S L)).val
    exact key.trans (by cases name a (x ∘ A₀.history) r <;> rfl)
  · rw [z] at mem
    have um : u ∈ L.rows := by simpa [roster] using mem
    have key := name_value room A₀.binding ht x u (last u um)
    change _ = ((name a _ _).elim (holeSlot a S L) (anchorSlot S L)).val
    exact key.trans (by cases name a (x ∘ A₀.binding) u <;> rfl)

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryHistoryLookup
section
/-! # Shared sparse lookup of every active history piece's final site and two relocation offsets -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open Packing.Inherited FrozenTape ParseBatchSort ParseBatchCounts PackedHistogram VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {a C k w d t q : ℕ} {R B U V E σ : Type} [Fintype σ]
variable (S : Schema R B) (L : Schema U V) (A₀ : Access R B U V E σ a d t k w)
variable (hd : d≤q) (ht : t≤q) (room : a<2^q) (croom : C<2^k)

private noncomputable def columnID (k w : ℕ) : Column k w ≃ Fin (k+2*w) :=
  Fintype.equivOfCardEq (by simp [Column])

private def siteID : Fin (a+1) ↪ Fin (2^q) := ⟨fun i => ⟨i.val,Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt room)⟩,fun _ _ h => Fin.ext (congrArg (fun z : Fin (2^q) => z.val) h)⟩

private noncomputable def table (i : Fin (a+1)) (j : Fin (k+2*w)) : Expr σ :=
  let col := (columnID k w).symm j
  if h : i.val<a then .input (A₀.table ⟨i.val,h⟩ col) else col.elim (fixed ⟨C,croom⟩) (fun _ => .const false)

/-- One query per physical roster slot, shared by both offset fields and the
cell key. The extra table address has the skipped cell key and zero offsets. -/
noncomputable def sites : Frame σ (Fin (roster a S L).length × Column k w) :=
  let f := PackedLookup.lookup (layout (Fin (a+1)) (Fin (roster a S L).length)) (siteID room)
    (table A₀ croom) (fun i => request A₀ hd ht room ((roster a S L).get i))
  f.select fun z => (z.1,columnID k w z.2)

/-- Packed numeric address of an enabled owner or the sentinel. -/
def siteKey (r : Option (Fin a)) : Fin (a+1) := r.elim (Fin.last a) Fin.castSucc

private theorem key_value (u : Option (Fin a)) :
    (siteKey u).val = (u.elim (holeSlot a S L) (anchorSlot S L)).val := by cases u <;> rfl

/-- Every lookup recovers the actual site pin, or the appropriate inactive
cell/zero bits. This result is bitwise even for widths smaller than a machine word. -/
theorem sites_bits (x : σ → Bool)
    (old : ∀ r ∈ S.rows, x (A₀.history (.inl (r,.inl ()))) = true → owner (x ∘ A₀.history) r < a)
    (last : ∀ u ∈ L.rows, x (A₀.binding (.inl (u,.inl ()))) = true → owner (x ∘ A₀.binding) u < a)
    (i : Fin (roster a S L).length) (col : Column k w) :
    (sites S L A₀ hd ht room croom).eval x (i,col) =
      (siteOf (x ∘ A₀.history) (x ∘ A₀.binding) ((roster a S L).get i)).elim
        (col.elim ((numberWords k).symm ⟨C,croom⟩) (fun _ => false)) (fun j => x (A₀.table j col)) := by
  let opt := siteOf (x ∘ A₀.history) (x ∘ A₀.binding) ((roster a S L).get i)
  have h := request_value A₀ hd ht room S L x old last i
  have key : wordValue x (request A₀ hd ht room ((roster a S L).get i)) = (siteID room (siteKey opt)).val :=
    h.trans (key_value S L opt).symm
  have atCol := PackedLookup.lookup_bits (layout (Fin (a+1)) (Fin (roster a S L).length)) (siteID room)
    (table A₀ croom) (fun i => request A₀ hd ht room ((roster a S L).get i)) x i (siteKey opt) key (columnID k w col)
  refine (Frame.select_eval ..).trans (atCol.trans ?_)
  change (table A₀ croom (siteKey opt) (columnID k w col)).eval x = opt.elim _ _
  cases opt with
  | none => cases col <;> simp [siteKey,table,fixed,StatementCircuit.Expr.eval]
  | some j => simp [siteKey,table,j.isLt,StatementCircuit.Expr.eval]

/-- True finite gate cost of the sparse owner lookup; no scalar-field cap
or private description length enters this count. -/
def siteCost (a slots q k w : ℕ) :=
  let b := Nat.clog 2 ((a+1)+slots)
  let u := k+2*w
  2^b*((q+1+u)*8 + ((u+b)+1+q) + b^2*(24*((u+b)+1+q)+1) + u*(60*q+16*u+33) + b^2*(24*(u+b)+1))

theorem sites_size :
    (sites S L A₀ hd ht room croom).size ≤ siteCost a (roster a S L).length q k w := by
  have tabs (i : Fin (a+1)) (j : Fin (k+2*w)) : (table A₀ croom i j).size ≤ 8 := by
    unfold table
    split
    · simp [StatementCircuit.Expr.size]
    · cases (columnID k w).symm j <;> simp [fixed,StatementCircuit.Expr.size]
  have h := queries_size (layout (Fin (a+1)) (Fin (roster a S L).length)) (fun i => fixed (siteID room i))
    (table A₀ croom) (fun i => request A₀ hd ht room ((roster a S L).get i)) 8 (by decide)
    (fun _ _ => by simp [fixed,StatementCircuit.Expr.size]) tabs (fun i j => request_size A₀ hd ht room ((roster a S L).get i) j)
  simpa only [sites,Frame.select_size,PackedLookup.lookup,siteCost,Fintype.card_fin] using h

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryHistorySource
section
/-! # Physical upstream inputs to the sorted sparse packet geometry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open Packing.Inherited FrozenTape ParseBatchSort ParseBatchLookup ParseBatchCounts PackedHistogram
open VPVNP.VerifierNetwork LiveWords
open private readScalar from OAI.Fused.B0390x0
open private zero_value from OAI.Fused.B0349x0

variable {σ : Type}

private def extend {z s : ℕ} (h : s≤z) (zero : σ) (f : Fin s → σ) (j : Fin z) : σ :=
  prepend (fun _ : Fin (z-s) => zero) f (j.cast (by omega))

private theorem extend_value {z s : ℕ} (h : s≤z) (zero : σ) (f : Fin s → σ) (x : σ → Bool)
    (hz : x zero = false) : value (fun j => x (extend h zero f j)) = value (x ∘ f) := by
  have cast_value {n m : ℕ} (he : n=m) (v : Fin m → Bool) : value (v ∘ Fin.cast he)=value v := by
    cases he; rfl
  have e := prepend_map x (fun _ : Fin (z-s) => zero) f
  have hc := cast_value (show z=s+(z-s) by omega) (x ∘ prepend (fun _ : Fin (z-s) => zero) f)
  exact hc.trans ((congrArg value e).trans (by simp [value_prepend,Function.comp_def,hz,zero_value]))

variable {a C cap k w d t q : ℕ} {R B U V E : Type} [Fintype σ] [Fintype E]
variable (S : Schema R B) (L : Schema U V) (A₀ : Access R B U V E σ a d t k w)
variable (hd : d≤q) (ht : t≤q) (room : a<2^q) (croom : C<2^k)
variable (hs : ∀ r, S.width r ≤ w) (hl : ∀ u, L.width u ≤ w)

private def oneScalar {T X : Type} {m : ℕ} (f : Pins T X m → σ) (zero : σ) (schema : Schema T X)
    (bound : ∀ r, schema.width r ≤ w) (r : T) (j : Fin cap) : Fin w → σ :=
  if h : j.val < (schema.tags r).length then extend (bound r) zero (fun b => f (.inr (schema.pin r ⟨j.val,h⟩ b)))
  else fun _ => zero

private def scalarPin (row : Slot a R U) (j : Fin cap) : Fin w → σ :=
  match row with
  | .inr (some (.inl r)) => oneScalar A₀.history A₀.zero S hs r j
  | .inr (some (.inr u)) => oneScalar A₀.binding A₀.zero L hl u j
  | _ => fun _ => A₀.zero

omit [Fintype σ] in
private theorem one_value {T X : Type} {m : ℕ} (f : Pins T X m → σ) (zero : σ) (schema : Schema T X)
    (bound : ∀ r, schema.width r ≤ w) (x : σ → Bool) (hz : x zero = false) (r : T) (j : Fin cap) :
    value (fun b => x (oneScalar f zero schema bound r j b)) = readScalar schema (x ∘ f) r j.val := by
  by_cases h : j.val < (schema.tags r).length
  · simp only [oneScalar,h,dite_true,extend_value _ _ _ _ hz,readScalar]
    rfl
  · simp [oneScalar,h,readScalar,hz,zero_value]

private def selectPin : Base (roster a S L).length k w E (Field cap) → σ ⊕ (Fin (roster a S L).length × Column k w)
  | .inl (.inl (i,j)) => .inr (i,.inl j)
  | .inl (.inr (.inl ej)) => .inl (A₀.field ej)
  | .inl (.inr (.inr ())) => .inl A₀.valid
  | .inr (i,.inl b,j) => .inr (i,.inr (b,j))
  | .inr (i,.inr f,j) => .inl (scalarPin S L A₀ hs hl ((roster a S L).get i) f j)

/-- Every frozen scalar, including zero extension and unused scalar pins, is
selected from existing wires. The one batched site lookup is the only gate cost. -/
noncomputable def source : Frame σ (Base (roster a S L).length k w E (Field cap)) :=
  (sites S L A₀ hd ht room croom).withInput.select (selectPin S L A₀ hs hl)

/-- The public anchor bus used by the stable site sort. -/
noncomputable def anchors : Frame σ (Fin (roster a S L).length × Fin q) :=
  (Frame.initial (id : σ → σ)).step fun z => request A₀ hd ht room ((roster a S L).get z.1) z.2

theorem source_size : (source (cap := cap) S L A₀ hd ht room croom hs hl).size ≤ siteCost a (roster a S L).length q k w := by
  simpa only [source,Frame.select_size,Frame.withInput_size] using sites_size S L A₀ hd ht room croom

omit [Fintype E] in
theorem anchors_size : (anchors S L A₀ hd ht room).size ≤ (roster a S L).length*q*8 := by
  simpa only [anchors,Frame.initial_size,Fintype.card_prod,Fintype.card_fin,zero_add] using
    Frame.step_size_le (Frame.initial (id : σ → σ)) (fun z : Fin (roster a S L).length × Fin q =>
      request A₀ hd ht room ((roster a S L).get z.1) z.2) 8 (fun z => request_size A₀ hd ht room _ _)

variable (x : σ → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
variable (old : ∀ r ∈ S.rows, x (A₀.history (.inl (r,.inl ()))) = true → owner (x ∘ A₀.history) r < a)
variable (last : ∀ u ∈ L.rows, x (A₀.binding (.inl (u,.inl ()))) = true → owner (x ∘ A₀.binding) u < a)
local notation3 "F₀" => source (cap := cap) S L A₀ hd ht room croom hs hl

include old last in
omit [Fintype E] in
theorem anchors_value (i : Fin (roster a S L).length) : value (fun j => (anchors S L A₀ hd ht room).eval x (i,j)) =
    (anchor S L (x ∘ A₀.history) (x ∘ A₀.binding) i).val := by
  have e : (Frame.initial (id : σ → σ)).eval x = x := funext fun j => Frame.initial_eval ..
  simpa only [anchors,Frame.step_eval,e,wordValue] using request_value A₀ hd ht room S L x old last i

include old last in
theorem source_cell (values : ∀ s, value (fun j => x (A₀.table s (.inl j))) = (cells s).val)
    (i : Fin (roster a S L).length) : value (fun j => (F₀).eval x (.inl (.inl (i,j)))) =
      (cellOf S L (x ∘ A₀.history) (x ∘ A₀.binding) cells i).val := by
  simp only [source,selectPin,Frame.select_eval,Frame.withInput_eval_inr,sites_bits S L A₀ hd ht room croom x old last,Sum.elim_inl,cellOf]
  cases siteOf (x ∘ A₀.history) (x ∘ A₀.binding) ((roster a S L).get i) with
  | none => exact value_encode _
  | some s => exact values s

include old last in
theorem source_scalar (hz : x A₀.zero = false)
    (starts : ∀ s b, value (fun j => x (A₀.table s (.inr (b,j)))) = (if b then box else off) s)
    (i : Fin (roster a S L).length) (g : Field cap) :
    value (fun j => (F₀).eval x (.inr (i,g,j))) =
      scalarArgs S L (x ∘ A₀.history) (x ∘ A₀.binding) off box ((roster a S L).get i) g := by
  rcases g with b | field
  · simp only [source,selectPin,Frame.select_eval,Frame.withInput_eval_inr,sites_bits S L A₀ hd ht room croom x old last,Sum.elim_inr,scalarArgs]
    cases siteOf (x ∘ A₀.history) (x ∘ A₀.binding) ((roster a S L).get i) with
    | none => exact zero_value
    | some s => exact starts s b
  · simp only [source,selectPin,Frame.select_eval,Frame.withInput_eval_inl]
    rcases (roster a S L).get i with j | _ | r | u
    · simp [scalarArgs,scalarPin,hz,zero_value]
    · simp [scalarArgs,scalarPin,hz,zero_value]
    · exact one_value A₀.history A₀.zero S hs x hz r field
    · exact one_value A₀.binding A₀.zero L hl x hz u field

theorem source_field (e : E) (j : Fin w) : (F₀).eval x (.inl (.inr (.inl (e,j)))) = x (A₀.field (e,j)) := by
  simp [source,selectPin]

theorem source_valid : (F₀).eval x (.inl (.inr (.inr ()))) = x A₀.valid := by
  simp [source,selectPin]

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryHistoryFeeds
section
/-! # Joining the genuine public tapes and terminal geometric field programs once -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open Packing.Inherited FrozenTape VPVNP.VerifierNetwork Crossing LiveWords CellSparse Packet
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {a C cap k w d t q : ℕ} {R B U V E Orig σ : Type}
variable [Fintype R] [Fintype B] [Fintype U] [Fintype V] [Fintype E] [Fintype σ]

/-- The common public source buffer before the site-owner lookup and three stable sorts. -/
abbrev Bundle (R B U V E : Type) (a d t k w : ℕ) :=
  Pins R B d ⊕ (Pins U V t ⊕ ((Fin a × Column k w) ⊕ ((E × Fin w) ⊕ Bool)))

/-- Direct physical pin selection for the joined upstream buffers. -/
def access : Access R B U V E (Bundle R B U V E a d t k w) a d t k w where
  history := Sum.inl
  binding z := .inr (.inl z)
  table s col := .inr (.inr (.inl (s,col)))
  field e := .inr (.inr (.inr (.inl e)))
  valid := .inr (.inr (.inr (.inr true)))
  zero := .inr (.inr (.inr (.inr false)))

/-- Actual producers, all on the same terminal branch. Their finite row and
field layouts remain fixed before this branch is evaluated. -/
structure Feeds (σ R B U V E : Type) [Fintype σ] [Fintype R] [Fintype B] [Fintype U] [Fintype V] [Fintype E]
    (a d t k w : ℕ) where
  /-- The chronological site-program producer after public sewing. -/
  history : Frame σ (Pins R B d)
  /-- The absolute terminal wire and port binding producer. -/
  binding : Frame σ (Pins U V t)
  /-- The public cell and two relocation prefixes for each site. -/
  table : Frame σ (Fin a × Column k w)
  /-- The upstream report, pointer, and private-size field producer. -/
  field : Frame σ (E × Fin w)
  /-- The upstream validity bit, shared with the final geometry output. -/
  valid : σ

variable (F : Feeds σ R B U V E a d t k w)

private def flag (good : σ) (b : Bool) : Expr σ := if b then .input good else .const false

/-- Evaluate all the actual producers, retaining one shared constant false for
leading zeroes and unused operands. This is composed outside the two source consumers. -/
noncomputable def Feeds.frame : Frame σ (Bundle R B U V E a d t k w) :=
  parallelFrame F.history (parallelFrame F.binding (parallelFrame F.table (parallelFrame F.field
    ((Frame.initial (id : σ → σ)).step (flag F.valid)))))

theorem Feeds.frame_size : F.frame.size ≤ F.history.size+F.binding.size+F.table.size+F.field.size+2 := by
  have h := Frame.step_size_le (Frame.initial (id : σ → σ)) (flag F.valid) 1
    (fun b => by cases b <;> simp [flag,StatementCircuit.Expr.size])
  simp only [Frame.initial_size,Fintype.card_bool,mul_one,zero_add] at h
  simp only [Feeds.frame,parallelFrame_size]
  omega

local notation3 "A₀" => (access : Access R B U V E (Bundle R B U V E a d t k w) a d t k w)

theorem Feeds.history_read (x : σ → Bool) : F.frame.eval x ∘ (A₀).history = F.history.eval x := by
  funext j; simp [Feeds.frame,access]

theorem Feeds.binding_read (x : σ → Bool) : F.frame.eval x ∘ (A₀).binding = F.binding.eval x := by
  funext j; simp [Feeds.frame,access]

theorem Feeds.table_read (x : σ → Bool) (s : Fin a) (col : Column k w) :
    F.frame.eval x ((A₀).table s col) = F.table.eval x (s,col) := by simp [Feeds.frame,access]

theorem Feeds.field_read (x : σ → Bool) (e : E × Fin w) : F.frame.eval x ((A₀).field e) = F.field.eval x e := by
  simp [Feeds.frame,access]

theorem Feeds.valid_read (x : σ → Bool) : F.frame.eval x (A₀).valid = x F.valid := by
  simp [Feeds.frame,access,flag,StatementCircuit.Expr.eval]

theorem Feeds.zero_read (x : σ → Bool) : F.frame.eval x (A₀).zero = false := by
  simp [Feeds.frame,access,flag,StatementCircuit.Expr.eval]

variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))
variable (hd : d≤q) (ht : t≤q) (room : a<2^q) (croom : C<2^k)
variable (hs : ∀ r, S.width r ≤ w) (hl : ∀ u, L.width u ≤ w)
local notation3 "T₀" => template S L boxes sh lh priv rep
variable (base : Fin (roster a S L).length → Fin (C+1)) (pointer : Orig → (template S L boxes sh lh priv rep).Fields)
variable (pad : (roster a S L).length < 2^q) (dest H : ℕ)

/-- The complete terminal packet output circuit. The two source consumers use
the same retained history, binding, field and cell-prefix buffers. -/
noncomputable def Feeds.ordered : Frame σ (GeometryFrameEncoding.Outputs
    (Total (T₀).publicDepth (T₀).chunkDepth) w) := by
  let up := source (cap := cap) S L A₀ hd ht room croom hs hl
  let keys := anchors S L A₀ hd ht room
  let outer := Template.orderedFrame (template S L boxes sh lh priv rep) up keys base pointer pad dest H
  exact Frame.subst outer F.frame

/-- Numerical cost from actual generating frames and true native lookup/roster
dimensions. The common earlier terminal frame may be substituted once after
joining this output to the cable and routing output columns. -/
theorem Feeds.ordered_size (W : ℕ) (wk : k≤W) (ww : w≤W) (wq : q≤W)
    (wp : (T₀).publicDepth≤W) (wd : (T₀).chunkDepth≤W) (wb : (T₀).recordDepth≤W)
    (wh : Nat.clog 2 ((roster a S L).length+(C+1))≤W) :
    (F.ordered S L boxes sh lh priv rep hd ht room croom hs hl base pointer pad dest H).size ≤
      F.history.size+F.binding.size+F.table.size+F.field.size+2+
        siteCost a (roster a S L).length q k w + (roster a S L).length*q*8 +
        16000000*sourceVolume S L boxes rep*(W+1)^3 := by
  have baseCost := frame_size_le_source S L boxes sh lh priv rep
    (source S L A₀ hd ht room croom hs hl) (anchors S L A₀ hd ht room) base pointer pad dest H W wk ww wq wp wd wb wh
  have us := source_size (cap := cap) S L A₀ hd ht room croom hs hl
  have ak := anchors_size S L A₀ hd ht room
  have pre := F.frame_size
  simp only [Feeds.ordered,Frame.subst_size]
  omega

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryOrderedBuffer
section
/-! # Site-major typed buffers in a combined native geometry output -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open PackedHistogram ParseBatchSort Packing.Word Packing.BankPacket VPVNP.VerifierNetwork GeometryFrameEncoding
open private field from OAI.Fused.B0340x0

variable {σ E I Orig : Type} [Fintype σ] [Fintype E] [Fintype I] {s C q k w : ℕ}
variable (T : Template E I Orig s C) (up : Frame σ (Base s k w E I)) (anchors : Frame σ (Fin s × Fin q))
variable (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields) (pad : s<2^q) (dest H : ℕ) (x : σ → Bool)
variable (owner : Fin s → Fin C) (anchor : Fin s → Fin s) (linked : ∀ i, owner (anchor i)=owner i)

private noncomputable abbrev runtimeArgs (e : E) := value fun j : Fin w => up.eval x (.inl (.inr (.inl (e,j))))
private noncomputable abbrev runtimeFields (i : Fin s) (e : I) := value fun j : Fin w => up.eval x (.inr (i,e,j))
private noncomputable abbrev branchDirectory := (T.directory owner (runtimeArgs up x) (runtimeFields up x)).regroup anchor

local notation3 "g₀" => up.eval x
local notation3 "args₀" => fun (e : E) => value fun (j : Fin w) => (g₀) (.inl (.inr (.inl (e,j))))
local notation3 "fields₀" => fun (i : Fin s) (e : I) => value fun (j : Fin w) => (g₀) (.inr (i,e,j))
local notation3 "D₀" => T.directory owner (args₀) (fields₀)
local notation3 "G₀" => (D₀).regroup anchor
local notation3 "sorted₀" => T.orderedPins up anchors baseOwner T.sort_rooms.2.2 pad

include linked in
private theorem wordExtent : T.atoms.length=(G₀).words.length :=
  (((D₀).regroup_wordCapacity anchor rfl linked).trans (T.wordCapacity owner (args₀) (fields₀))).symm

private theorem chunkExtent : T.chunkLabels.length=((G₀).referenceRows pin).length := by
  simpa only [List.length_map] using congrArg List.length
    ((T.chunkLabels_eval owner (args₀) (fields₀) pin).trans ((D₀).regroup_owners anchor pin).symm)

variable (wide : 2^T.recordDepth ≤ 2^(w+k)) (keysFit : C<2^k)
variable (actual : ∀ i : Fin s, value (fun j : Fin q => anchors.eval x (i,j))=(anchor i).val)
variable (keys : ∀ i : Fin s, value (fun j : Fin k => up.eval x (.inl (.inl (i,j))))=(owner i).val)
variable (boxFit : ∀ c : Fin C, ((branchDirectory T up x owner anchor).cellBoxes c).length<2^w)
variable (rowFit : ∀ c : Fin C, ((branchDirectory T up x owner anchor).cellRecords c).length<2^w)
variable (fits : ∀ z : T.RowPin, ((tape (T.format z.1))[z.2.val]).Fits w (runtimeFields up x z.1))
variable (lit : ∀ i : Fin T.atoms.length, ∀ n, T.atoms[i.val].2=.literal n → n<2^w)

include linked wide keysFit actual keys boxFit rowFit fits lit in
private theorem ordered_inputs :
    (∀ i : Fin T.atoms.length, ((G₀).words[i.val]?).map (fun z => (z.1.val,z.2)) =
      some (SiteSort.pair ((sorted₀).eval x) i)) ∧
    (∀ i : Fin T.chunkLabels.length, value (fun j => (sorted₀).eval x (.inr (.inl (i,j)))) =
      (((G₀).referenceRows pin).get (i.cast (chunkExtent T up pin x owner anchor))).1.val) ∧
    (fun e => value fun j => (sorted₀).eval x (.inr (.inr (.inl (e,j))))) = T.arguments (args₀) (fields₀) ∧
    (sorted₀).eval x (.inr (.inr (.inr ()))) = (g₀) (.inl (.inr (.inr ()))) := by
  have rows (c : Fin C) := ((D₀).regroup_counts anchor rfl linked c).symm.trans_lt (rowFit c)
  obtain ⟨_,labels,argsOk,ok⟩ := (T.exists_liveFrame up T.chunkLabels.get).choose_spec.2
    x owner keys keysFit boxFit rows fits lit
  obtain ⟨words,rest⟩ := T.orderedPins_values up anchors baseOwner T.sort_rooms.2.2 pad wide x owner anchor linked
    actual keys keysFit boxFit rows fits lit
  refine ⟨words,?_,funext (fun e => (congrArg value (funext fun j => rest (.inr (.inl (e,j))))).trans (argsOk e)),
    (rest _).trans ok⟩
  intro i
  have h := congrArg (fun ys : List (Fin C) => ys[i.val]?)
    ((T.chunkLabels_eval owner (args₀) (fields₀) pin).trans ((D₀).regroup_owners anchor pin).symm)
  have bound : i.val < ((G₀).referenceRows pin).length := (i.cast (chunkExtent T up pin x owner anchor)).isLt
  simp only [List.getElem?_map,List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem bound,
    Option.map_some,Option.some.injEq] at h
  exact (congrArg value (funext fun j => rest (.inl (i,j)))).trans ((labels i).trans (congrArg Fin.val h))

include linked wide keysFit actual keys boxFit rowFit fits lit in
/-- The validity output of the site-major frame is the validity bit of the real
upstream geometry. It is available even before its word banks are emitted. -/
theorem Template.ordered_valid :
    (T.orderedFrame up anchors baseOwner pin pad dest H).eval x (.inr ()) = (g₀) (.inl (.inr (.inr ()))) := by
  have h := (ordered_inputs T up anchors baseOwner pin pad x owner anchor linked wide keysFit actual keys
    boxFit rowFit fits lit).2.2.2
  unfold Template.orderedFrame
  rw [joint_valid]
  exact (Frame.step_eval ..).trans h

include linked wide keysFit actual keys boxFit rowFit fits lit in
/-- A combined native emitter which publishes every word of this one Boolean
frame at the stated addresses supplies the genuine typed site-major buffers,
with the canonical three sort depths of the template. -/
theorem Template.ordered_buffers (sourceFit : dest+2^T.publicDepth<2^w) (hd : 2^T.chunkDepth≤2^w)
    (header : H<2^w) (one : 1<2^w) (mem : ℕ → ℕ)
    (output : ∀ i : Fin (Total T.publicDepth T.chunkDepth), mem (dest+i.val) =
      value (fun j => (T.orderedFrame up anchors baseOwner pin pad dest H).eval x (.inl (i,j)))) :
    ∃ π : Equiv.Perm (Fin (2^T.publicDepth)), Schema.Buffers (G₀)
      (wordExtent T up x owner anchor linked ▸ T.sort_rooms.1) (chunkExtent T up pin x owner anchor ▸ T.sort_rooms.2.1)
      dest H (fun i => (((G₀).referenceRows pin).get i).2) (fun i => (((G₀).referenceRows pin).get i).1)
      (T.arguments (args₀) (fields₀)) mem π := by
  obtain ⟨words,ids,argsEq,_⟩ := ordered_inputs T up anchors baseOwner pin pad x owner anchor linked wide keysFit
    actual keys boxFit rowFit fits lit
  obtain ⟨π,buf⟩ := Schema.fixed_buffers_of_output T.sort_rooms.1 T.sort_rooms.2.1 dest H
    (T.reference baseOwner pin) (sorted₀) x keysFit sourceFit hd header one (G₀) pin
    (wordExtent T up x owner anchor linked) (chunkExtent T up pin x owner anchor)
    (T.fixedReference_regroup baseOwner owner pin (args₀) (fields₀) anchor linked) words ids mem output
  exact ⟨π,argsEq ▸ buf⟩

end CellPacketGeometry.LiveWords

namespace CellPacketGeometry.History.Native

open Packing.Inherited FrozenTape VPVNP.VerifierNetwork LiveWords CellSparse Packet GeometryFrameEncoding

variable {a C cap k w d t q : ℕ} {R B U V E Orig σ : Type}
variable [Fintype R] [Fintype B] [Fintype U] [Fintype V] [Fintype E] [Fintype σ]

/-- Read any published word bit or the validity bit of the ordered packet bank
from the true retained feed frame of the single native emitter. -/
theorem Feeds.ordered_eval (F : Feeds σ R B U V E a d t k w)
    (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
    (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ u, (L.tags u).length≤cap)
    (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))
    (hd : d≤q) (ht : t≤q) (room : a<2^q) (croom : C<2^k)
    (hs : ∀ r, S.width r≤w) (hl : ∀ u, L.width u≤w)
    (base : Fin (roster a S L).length → Fin (C+1)) (pointer : Orig → (template S L boxes sh lh priv rep).Fields)
    (pad : (roster a S L).length<2^q) (dest H : ℕ) (x : σ → Bool) (z) :
    (F.ordered S L boxes sh lh priv rep hd ht room croom hs hl base pointer pad dest H).eval x z =
    ((template S L boxes sh lh priv rep).orderedFrame
      (source (cap := cap) S L access hd ht room croom hs hl) (anchors S L access hd ht room)
      base pointer pad dest H).eval (F.frame.eval x) z :=
  Frame.subst_eval ..

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryHistoryFits
section
/-! # Native arithmetic fits on the real final rows and the skipped history pieces -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open Crossing Shortening Packing CellSparse CellSparse.Packet Packing.Inherited FrozenTape Packing.BankPacket Packing.Word LiveWords SiteWords
open private record_fields from OAI.Fused.B0235x1
open private readScalar from OAI.Fused.B0390x0

variable {a C cap d t w : ℕ} {R B U V E Orig : Type}
variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
variable (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)

local notation3 "T₀" => template S L boxes sh lh priv rep
local notation3 "G₀" => directory S L boxes sh lh priv rep args x y cells off box

private theorem scalar_small {A Q : Type} {d' : ℕ} (F : Schema A Q) (v : Pins A Q d' → Bool) (r : A)
    (width : F.width r ≤ w) (j : ℕ) : readScalar F v r j < 2^w := by
  unfold readScalar
  split
  · exact (ParseBatchSort.value_lt _).trans_le (Nat.pow_le_pow_right (by decide) width)
  · exact Nat.two_pow_pos _

private theorem frozen_member (r : R) (hr : r ∈ S.rows) (j : Fin a) (active : name a x r=some j) :
    ((S.typed x r).shift (off j)).rebaseBox (box j) ∈ (G₀).cellRecords (cells j).castSucc := by
  rw [cell_rows S L boxes sh lh priv rep args x y cells off box]
  refine List.mem_flatMap.mpr ⟨j,by simp [owned],?_⟩
  rw [rows_at_anchor S L boxes sh lh priv rep args x y cells off box]
  apply List.mem_append_left
  apply List.mem_map.mpr
  have h := (name_eq x r j).mp active
  exact ⟨r,by simp [Schema.selected,hr,h.1,h.2],rfl⟩

private theorem historical_word (r : R) (hr : r ∈ S.rows) (width : S.width r≤w)
    (len : cap < 2^w) (three : 3<2^w)
    (small : ∀ c : Fin C, ∀ row ∈ (G₀).cellRecords c.castSucc, ∀ n ∈ record row, n<2^w) :
    let g := scalarArgs (cap := cap) S L x y off box (.inr (some (.inl r)) : Slot a R U)
    let code := (Stored.fromTags (S.tags r) (pin _ (sh r))).placed
      (.field (.inl false : Field cap)) (.field (.inl true))
    ∀ e ∈ code.words, e.Fits w g := by
  intro g code e he
  have inputs (j : Fin (S.tags r).length) : g (pin _ (sh r) j) < 2^w :=
    scalar_small S x r width j.val
  cases active : name a x r with
  | none =>
    apply Stored.placed_zero_fits _ _ (.inl false) (.inl true) g _ _ inputs three ((sh r).trans_lt len) e he
    · simp [g,scalarArgs,siteOf,active]
    · simp [g,scalarArgs,siteOf,active]
  | some j =>
    apply Stored.placed_word_fits _ _ (.inl false) (.inl true) g e he
    apply small (cells j) _ (frozen_member S L boxes sh lh priv rep args x y cells off box r hr j active)
    have read : code.read g = ((S.typed x r).shift (off j)).rebaseBox (box j) := by
      simpa only [format,rowRecords,active,Option.elim_some,List.map_cons,List.map_nil,List.cons.injEq,and_true,
        code,g] using format_read S L sh lh x y off box (.inr (some (.inl r)))
    rw [←read,←code.words_eval g]
    exact List.mem_map_of_mem he

/-- All intermediate arithmetic of every canonical native row-word expression
fits the machine. Active relocated rows use their genuine output values in the
final cells. Ignored history rows use zero offsets and arbitrary bounded input bits. -/
theorem rowPin_fits (widthS : ∀ r, S.width r≤w) (widthL : ∀ r, L.width r≤w)
    (len : cap<2^w) (three : 3<2^w)
    (small : ∀ c : Fin C, ∀ row ∈ (G₀).cellRecords c.castSucc, ∀ n ∈ record row, n<2^w)
    (z : (T₀).RowPin) :
    ((tape ((T₀).format z.1))[z.2.val]).Fits w
      (scalarArgs S L x y off box ((roster a S L).get z.1)) := by
  let v := (roster a S L).get z.1
  let g := scalarArgs (cap := cap) S L x y off box v
  have hm : v ∈ roster a S L := List.get_mem ..
  have all : ∀ e ∈ tape (format S L sh lh v), e.Fits w g := by
    intro e he
    rcases eqn : v with i | _ | r | u
    · simp [eqn,format,tape] at he
      subst e
      exact Nat.two_pow_pos _
    · simp [eqn,format,tape] at he
      subst e
      exact Nat.two_pow_pos _
    · rw [eqn] at hm he
      have hr : r∈S.rows := by simpa [roster] using hm
      simp only [format,tape,List.mem_cons,List.flatMap_singleton] at he
      rcases he with rfl | he
      · change 1<2^w; omega
      · change e.Fits w (scalarArgs S L x y off box v)
        rw [eqn]
        exact historical_word S L boxes sh lh priv rep args x y cells off box r hr (widthS r) len three small e he
    · rw [eqn] at he
      simp only [format,tape,List.mem_cons,List.flatMap_singleton] at he
      rcases he with rfl | he
      · change 1<2^w; omega
      · change e.Fits w (scalarArgs S L x y off box v)
        rw [eqn]
        exact Stored.fromTags_word_fits (L.tags u) (pin _ (lh u))
          (scalarArgs S L x y off box (.inr (some (.inr u)))) (fun j => scalar_small L y u (widthL u) j.val)
          three ((lh u).trans_lt len) e he
  exact all _ (List.getElem_mem z.2.isLt)

variable {D n p : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin a) (edgeID : N.Edge ↪ Fin n) (portID : P ↪ Fin p)
variable (state : N.Site → Site)

/-- Bounds on the fields of the genuine final network directory imply the actual
intermediate-fit obligations of the native history emitter, including all skipped
pieces. Site and final binding sections identify each real cell's physical records. -/
theorem rowPin_fits_final (fs : Orig → List Factor)
    (historical : S.Image x (siteID.trans Fin.valEmbedding) state)
    (final : L.Section y (siteID.trans Fin.valEmbedding) (FinalCell.binding N cell siteID edgeID portID state))
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots siteID (fun v => (state v).boxes) i)
    (bitBase : ∀ v, off (siteID v)=CellAddresses.siteBase N cell (cell v) siteID (fun z => (state z).size) ⟨v,rfl⟩)
    (boxBase : ∀ v, box (siteID v)=FinalCell.firstBox siteID (fun j => (cells j).val) state v)
    (widthS : ∀ r, S.width r≤w) (widthL : ∀ r, L.width r≤w) (len : cap<2^w)
    (three : 3<2^w) (limit : Fin C → ℕ) (room : ∀ c, limit c<2^w)
    (bounded : ∀ c : Fin C, ∀ r ∈ (FinalCell.directory (fun i => (cells i).val) N cell siteID edgeID
      portID state c.val ((G₀).reports c.castSucc)).records, RecordFields r (limit c))
    (z : (T₀).RowPin) :
    ((tape ((T₀).format z.1))[z.2.val]).Fits w
      (scalarArgs S L x y off box ((roster a S L).get z.1)) := by
  apply rowPin_fits S L boxes sh lh priv rep args x y cells off box widthS widthL len three _ z
  intro c r hr b hb
  have eqn := congrArg CellSparse.Directory.records
    (placed_directory S L boxes sh lh priv rep args x y cells off box N cell siteID edgeID portID state c
      0 (fun _ => 0) fs 0 0 0 0 0 [] historical final resolved bitBase boxBase)
  change (directory S L boxes sh lh priv rep args x y cells off box).cellRecords c.castSucc =
    (FinalCell.directory (fun i => (cells i).val) N cell siteID edgeID portID state c.val ((G₀).reports c.castSucc)).records at eqn
  exact (record_fields r (bounded c r (eqn ▸ hr)) b hb).trans_lt (max_lt three (room c))

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryHistoryBus
section
/-! # Reading the emitted packet source fields from genuine retained site programs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open Packing.Inherited FrozenTape VPVNP.VerifierNetwork ParseBatchSort CellSparse LiveWords

variable {a C cap k w d t q : ℕ} {R B U V E σ A : Type}
variable [Fintype R] [Fintype B] [Fintype U] [Fintype V] [Fintype E] [Fintype σ]
variable (F : Feeds σ R B U V E a d t k w) (S : Schema R B) (L : Schema U V)
variable (x : σ → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
variable (siteID : A ↪ Fin a) (state : A → Site) (binding : A → List Record)
variable (historic : S.Image (F.history.eval x) (siteID.trans Fin.valEmbedding) state)
variable (final : L.Section (F.binding.eval x) (siteID.trans Fin.valEmbedding) binding)
variable (hd : d≤q) (ht : t≤q) (room : a<2^q) (croom : C<2^k)
variable (hs : ∀ r, S.width r ≤ w) (hl : ∀ u, L.width u ≤ w)
local notation3 "A₀" => (access : Access R B U V E (Bundle R B U V E a d t k w) a d t k w)
local notation3 "up₀" => source (cap := cap) S L A₀ hd ht room croom hs hl
local notation3 "site₀" => anchor S L (F.history.eval x) (F.binding.eval x)
local notation3 "cells₀" => cellOf S L (F.history.eval x) (F.binding.eval x) cells

/-- Public operand numerals from the genuine source-field producer. -/
noncomputable def Feeds.arguments (e : E) : ℕ := value (fun j => F.field.eval x (e,j))

include historic final in
/-- All raw numerical pins required by the native ordered geometry come from
the four actual feed frames, with the two historical owner-range guarantees
derived from the installed per-site programs. -/
theorem Feeds.bus (tc : ∀ i, value (fun j => F.table.eval x (i,.inl j))=(cells i).val)
    (ts : ∀ i b, value (fun j => F.table.eval x (i,.inr (b,j)))=(if b then box else off) i) :
    (∀ i, value (fun j => (anchors S L A₀ hd ht room).eval (F.frame.eval x) (i,j)) = (site₀ i).val) ∧
    (∀ i, value (fun j => (up₀).eval (F.frame.eval x) (.inl (.inl (i,j)))) = (cells₀ i).val) ∧
    (fun (e : E) => value (fun j => (up₀).eval (F.frame.eval x) (.inl (.inr (.inl (e,j)))))) = F.arguments x ∧
    (fun (i : Fin (roster a S L).length) (g : Field cap) => value (fun j => (up₀).eval (F.frame.eval x) (.inr (i,g,j)))) =
      fun i => scalarArgs S L (F.history.eval x) (F.binding.eval x) off box ((roster a S L).get i) := by
  have old (r : R) (hr : r∈S.rows) (active : F.frame.eval x ((A₀).history (.inl (r,.inl ()))) = true) :
      owner (F.frame.eval x ∘ (A₀).history) r < a := by
    rw [F.history_read]
    have yes := (congrFun (F.history_read x) (.inl (r,.inl ()))).symm.trans active
    obtain ⟨v,hit⟩ := historic.owners r hr yes
    rw [hit]
    exact (siteID v).isLt
  have last (r : U) (hr : r∈L.rows) (active : F.frame.eval x ((A₀).binding (.inl (r,.inl ()))) = true) :
      owner (F.frame.eval x ∘ (A₀).binding) r < a := by
    rw [F.binding_read]
    have yes := (congrFun (F.binding_read x) (.inl (r,.inl ()))).symm.trans active
    obtain ⟨v,hit⟩ := final.owners r hr yes
    rw [hit]
    exact (siteID v).isLt
  refine ⟨fun i => ?_,fun i => ?_,?_,?_⟩
  · simpa only [F.history_read,F.binding_read] using
      anchors_value S L A₀ hd ht room (F.frame.eval x) old last i
  · have cellsRead s : value (fun j => F.frame.eval x ((A₀).table s (.inl j))) = (cells s).val := by
      simpa only [F.table_read] using tc s
    simpa only [F.history_read,F.binding_read] using source_cell (cap := cap) S L A₀ hd ht room croom hs hl
      (F.frame.eval x) cells old last cellsRead i
  · funext e
    simp only [source_field,F.field_read,Feeds.arguments]
  · funext i g
    have starts s b : value (fun j => F.frame.eval x ((A₀).table s (.inr (b,j)))) = (if b then box else off) s := by
      simpa only [F.table_read] using ts s b
    simpa only [F.history_read,F.binding_read] using source_scalar S L A₀ hd ht room croom hs hl (F.frame.eval x)
      off box old last (F.zero_read x) starts i g

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorDescriptorOrder
section
/-! # The real inverse descriptor-sort ranks respect the physical cell order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open PackedHistogram ParseBatchSort Packing.Word VPVNP.VerifierNetwork GeometryFrameEncoding
open private field keyPin natBit from OAI.Fused.B0340x0
open private key_mono from OAI.Fused.B0315x2

/-- Ranks in the returned inverse chunk sort, at the two marker indices for
every cell (including the spare). -/
structure DescriptorRanks (C stops db bank : ℕ) (mem : ℕ → ℕ) : Prop where
  startBound : ∀ c : Fin C, mem (bank+(2^db+c.val))<2^db
  stopBound : ∀ c : Fin C, mem (bank+(2^db+(stops+c.val)))<2^db
  separate : ∀ a b : Fin C, a<b →
    mem (bank+(2^db+(stops+a.val))) < mem (bank+(2^db+b.val))

/-- Both physical inverse-sort banks, including the public-word bound needed
when scanning the immutable public buffer up to the descriptor bank. -/
structure PacketRanks (C stops p d dest : ℕ) (mem : ℕ → ℕ) : Prop
    extends DescriptorRanks C stops d (descriptorBank dest p) mem where
  publicBound : ∀ j : Fin (2^p), mem (dest+(2^p+j.val))<2^p

/-- The complete ranks survive later writes when the real inverse-sort words
are retained. The only capacity used here is the fixed size of that sort. -/
theorem DescriptorRanks.readback {C stops d bank : ℕ} {first last : ℕ → ℕ}
    (rank : DescriptorRanks C stops d bank first) (space : stops+C≤2^d)
    (agree : ∀ j : Fin (2^d), last (bank+(2^d+j.val))=first (bank+(2^d+j.val))) :
    DescriptorRanks C stops d bank last := by
  have start (c : Fin C) := agree ⟨c.val,by have := c.isLt; omega⟩
  have stop (c : Fin C) := agree ⟨stops+c.val,by have := c.isLt; omega⟩
  refine ⟨fun c => (start c).trans_lt (rank.startBound c),fun c => (stop c).trans_lt (rank.stopBound c),?_⟩
  intro a b less
  exact (stop a).trans_lt ((rank.separate a b less).trans_eq (start b).symm)

namespace Schema

variable {σ E : Type} [Fintype σ] [Fintype E] {C N M k w p d : ℕ}

/-- Marker keys are hardwired to the cell ordinal. No hypothesis on the
data keys or the private descriptors is needed for their inverse ranks. -/
theorem packet_marker_ranks_of_output (fit : C+N+C≤2^p) (space : C+(coords M).length+C≤2^d)
    (dest H : ℕ) (refs : Fin M → Reference N E) (upstream : Frame σ (Pins N M k w E)) (x : σ → Bool)
    (keysFit : C<2^k) (sourceFit : dest+2^p<2^w) (hd : 2^d≤2^w) (header : H<2^w) (one : 1<2^w)
    (mem : ℕ → ℕ)
    (output : ∀ i : Fin (Total p d), mem (dest+i.val)=value (fun j =>
      (joint (source C p d upstream) (expression C d fit dest H refs)).eval x (.inl (i,j)))) :
    PacketRanks C (C+(coords M).length) p d dest mem := by
  let frame := source C p d upstream
  let up := frame.eval x
  let key := fun i : Fin (2^d) => value fun j => up (.inr (.inl (i,j)))
  obtain ⟨π,_,_,publicRanks,second⟩ := joint_values frame (expression C d fit dest H refs) x (by omega) hd
  obtain ⟨τ,order,_,inverse⟩ := second (fun i => expression_fits fit dest H refs up π i sourceFit header one)
  have ranks (i : Fin (2^d)) : mem (descriptorBank dest p+(2^d+i.val))=(τ.symm i).val := by
    simpa only [descriptorBank,Nat.add_assoc,outputIndex,Sum.map_inr,finSumFinEquiv_apply_right,Fin.val_natAdd]
      using (output (outputIndex (.inr (.inr i)))).trans (inverse i)
  have left (c : Fin C) : key (Markers.start space c)=c.val := by
    simp [key,up,frame,source,Frame.step_eval,field,keyPin,natBit,
      BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval,
      Nat.mod_eq_of_lt (c.isLt.trans keysFit)]
  have right (c : Fin C) : key (Markers.stop space c)=c.val := by
    simp [key,up,frame,source,Frame.step_eval,field,keyPin,natBit,
      BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval,
      Nat.mod_eq_of_lt (c.isLt.trans keysFit)]
  constructor
  swap
  · intro j
    exact ((output (outputIndex (.inl (.inr j)))).trans (publicRanks j)).trans_lt (π.symm j).isLt
  refine ⟨fun c => (ranks (Markers.start space c)) ▸ (τ.symm (Markers.start space c)).isLt,
    fun c => (ranks (Markers.stop space c)) ▸ (τ.symm (Markers.stop space c)).isLt,?_⟩
  intro a b less
  change mem (_+(2^d+(Markers.stop space a).val)) < mem (_+(2^d+(Markers.start space b).val))
  rw [ranks,ranks]
  by_contra! bad
  have rev := key_mono key τ order (show τ.symm (Markers.start space b)≤τ.symm (Markers.stop space a) from bad)
  simp only [Function.comp_apply,Equiv.apply_symm_apply,left,right] at rev
  exact (Nat.not_le_of_gt less) rev

end Schema

namespace LiveWords

open Packing.BankPacket

variable {σ E I Orig : Type} [Fintype σ] [Fintype E] [Fintype I] {s C q k w : ℕ}

/-- The native site-major directory inherits these ranks without assumptions on
the current branch's records, strings, or owners. -/
theorem Template.ordered_descriptor_ranks (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields)
    (pad : s<2^q) (dest H : ℕ) (x : σ → Bool) (keysFit : C<2^k)
    (sourceFit : dest+2^T.publicDepth<2^w) (hd : 2^T.chunkDepth≤2^w) (header : H<2^w) (one : 1<2^w)
    (mem : ℕ → ℕ) (output : ∀ i : Fin (Total T.publicDepth T.chunkDepth), mem (dest+i.val)=
      value (fun j => (T.orderedFrame up anchors baseOwner pin pad dest H).eval x (.inl (i,j)))) :
    PacketRanks C (C+(Schema.coords T.chunkLabels.length).length) T.publicDepth T.chunkDepth dest mem :=
  Schema.packet_marker_ranks_of_output T.sort_rooms.1 T.sort_rooms.2.1 dest H (T.reference baseOwner pin)
    (T.orderedPins up anchors baseOwner T.sort_rooms.2.2 pad) x keysFit sourceFit hd header one mem output

end LiveWords

namespace History.Native

open Packing.Inherited FrozenTape LiveWords CellSparse Packet GeometryFrameEncoding

variable {a C cap k w d t q : ℕ} {R B U V E Orig σ : Type}
variable [Fintype R] [Fintype B] [Fintype U] [Fintype V] [Fintype E] [Fintype σ]

/-- Read the sorted descriptor ranks from the same retained terminal bus that
produces the finite evaluator's cell packet. The record payload and the
private geometry may vary arbitrarily between returned histories. -/
theorem Feeds.ordered_descriptor_ranks (F : Feeds σ R B U V E a d t k w)
    (S : FrozenTape.Schema R B) (L : FrozenTape.Schema U V) (boxes : Fin a → List (Source.Box Orig))
    (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ u, (L.tags u).length≤cap)
    (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))
    (hd : d≤q) (ht : t≤q) (room : a<2^q) (keysFit : C+1<2^k)
    (hs : ∀ r, S.width r≤w) (hl : ∀ u, L.width u≤w)
    (base : Fin (roster a S L).length → Fin (C+1)) (pointer : Orig → (template S L boxes sh lh priv rep).Fields)
    (pad : (roster a S L).length<2^q) (dest H : ℕ) (x : σ → Bool) (mem : ℕ → ℕ)
    (sourceFit : dest+2^(template S L boxes sh lh priv rep).publicDepth<2^w)
    (descFit : 2^(template S L boxes sh lh priv rep).chunkDepth≤2^w) (header : H<2^w) (one : 1<2^w)
    (output : ∀ i : Fin (Total (template S L boxes sh lh priv rep).publicDepth (template S L boxes sh lh priv rep).chunkDepth),
      mem (dest+i.val)=value (fun j => (F.ordered S L boxes sh lh priv rep hd ht room
        (Nat.lt_trans (Nat.lt_succ_self C) keysFit) hs hl base pointer pad dest H).eval x (.inl (i,j)))) :
    let T := template S L boxes sh lh priv rep
    PacketRanks (C+1) (C+1+(CellPacketGeometry.Schema.coords T.chunkLabels.length).length)
      T.publicDepth T.chunkDepth dest mem := by
  let croom := Nat.lt_trans (Nat.lt_succ_self C) keysFit
  let upstream := source (cap := cap) S L (access : Access R B U V E (Bundle R B U V E a d t k w) a d t k w)
    hd ht room croom hs hl
  let origin := anchors S L (access : Access R B U V E (Bundle R B U V E a d t k w) a d t k w) hd ht room
  apply (template S L boxes sh lh priv rep).ordered_descriptor_ranks upstream origin base pointer pad dest H
    (F.frame.eval x) keysFit sourceFit descFit header one mem
  intro i
  exact (output i).trans (congrArg value (funext fun j => F.ordered_eval S L boxes sh lh priv rep hd ht room
    (Nat.lt_trans (Nat.lt_succ_self C) keysFit) hs hl base pointer pad dest H x (.inl (i,j))))

end History.Native

end CellPacketGeometry

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryOriginalDelivery
section
/-! # Authentic input-entry addresses for the real cells of the history geometry

Every opaque box occurrence in a real cell has its own original transmission
index. Its destination is the final cell of the retained original host. Both the
injection and this destination equality follow from the selected box roster.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited FrozenTape SiteWords LiveWords

variable {a C cap d t entries : ℕ} {R B U V E : Type}
variable (S : Schema R B) (L : Schema U V) (entry : Fin entries ↪ Fin a) (known : Fin a → List (List Factor))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
variable (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)

local notation3 "G₀" => directory S L (originalBoxes entry known) sh lh priv rep args x y cells off box

/-- Real cell/opaque-box positions, omitting the extra slot used for inactive history rows. -/
abbrev RealOccurrence {n C entries : ℕ} (G : Directory (Fin n) (Fin entries) (C+1)) :=
  Σ c : Fin C, Fin ((G.cellBoxes c.castSucc).filterMap Sum.getRight?).length

/-- Recover the original input row directly from the stable ordinal of the cell's
opaque box. Distinct positions of all real cells have distinct input rows. -/
noncomputable def originalDelivery : RealOccurrence (G₀) ↪ Fin entries :=
  (Fin.castSuccEmb.sigmaMap (fun c => Function.Embedding.refl
    (Fin (((G₀).cellBoxes c.castSucc).filterMap Sum.getRight?).length))).trans
      ((G₀).deliveryEmbedding (original_once S L entry known sh lh priv rep args x y cells off box))

local notation3 "sendRow" => originalDelivery S L entry known sh lh priv rep args x y cells off box

/-- The delivered row number is the private original name at this exact local
position of the actual native box table. -/
theorem originalDelivery_get (z : RealOccurrence (G₀)) :
    sendRow z = (((G₀).cellBoxes z.1.castSucc).filterMap Sum.getRight?).get z.2 :=
  congrArg Prod.snd ((G₀).originalIndex_get ⟨z.1.castSucc,z.2⟩)

/-- Exactly the original entries hosted by this real cell are selected from its
typed box table, including when its other sites carry arbitrary known boxes. -/
theorem originalDelivery_mem (c : Fin C) (j : Fin entries) :
    j ∈ (((G₀).cellBoxes c.castSucc).filterMap Sum.getRight?) ↔ cells (entry j)=c := by
  rw [cell_boxes S L (originalBoxes entry known) sh lh priv rep args x y cells off box c,List.filterMap_flatMap]
  simp only [List.mem_flatMap,originalBoxes_private,Option.mem_toList,owned,List.mem_filter,
    List.mem_finRange,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨host,selected,source⟩
    exact ((entry.injective.isPartialInv j host).mp source) ▸ selected
  · intro selected
    exact ⟨entry j,selected,Function.partialInv_left entry.injective j⟩

/-- The opaque transmission row's genuine retained host is in its receiver cell. -/
theorem originalDelivery_receiver (z : RealOccurrence (G₀)) : cells (entry (sendRow z)) = z.1 := by
  rw [originalDelivery_get]
  exact (originalDelivery_mem S L entry known sh lh priv rep args x y cells off box z.1 _).mp (List.get_mem ..)

/-- Every original input entry occurs at one of the real receiving cells. -/
theorem originalDelivery_surjective : Function.Surjective sendRow := by
  intro j
  let c := cells (entry j)
  have mem := (originalDelivery_mem S L entry known sh lh priv rep args x y cells off box c j).mpr rfl
  obtain ⟨n,hn,hj⟩ := List.getElem_of_mem mem
  exact ⟨⟨c,⟨n,hn⟩⟩,(originalDelivery_get S L entry known sh lh priv rep args x y cells off box _).trans hj⟩

end CellPacketGeometry.History

namespace Diagonal.ExternalSew

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Adaptive PublicCapacity PhysicalEpochs
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open CellSparse CellPacketGeometry.History
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)]
    {w : ℕ → ℕ → ℕ} {good : ∀ t, EnrichedOuter.State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} (M : EnrichedOuter.Machine.{_,u} deep good V w) (bottom : Admissible good 0)
    (q : (packHistory bottom M.epoch T).Index) (dir : Directory.Layout) (count : dir.entries = (fan S)^T*dir.sites)
    (order : Fin dir.sites ≃ bottom.val.pack.layout.Site)

local notation3 "lastState" => ((packHistory bottom M.epoch T).term q).val
local notation3 "original" => originalDescriptionRows M bottom q dir count order

/-- The specific chronological real-cell injection uses the row-major original
bundle/tile directory and the final sparse site numbering of the named execution.
The receiver and the description-payload charge refer to the same retained vertex. -/
theorem originalDescription_delivery {C cap d t : ℕ} {R B U J E : Type}
    (F : Inherited.FrozenTape.Schema R B) (L : Inherited.FrozenTape.Schema U J)
    (known : Fin (shape T).sites → List (List Factor))
    (sh : ∀ r, (F.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
    (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
    (x : Inherited.FrozenTape.Pins R B d → Bool) (y : Inherited.FrozenTape.Pins U J t → Bool)
    (cells : Fin (shape T).sites → Fin C) (off box : Fin (shape T).sites → ℕ)
    (base : RecordData bottom.val.pack.layout) (room : ∀ v, dir.description ≤ base.payload v) :
    let entry := (original).trans (lastState).rows.site
    let G := directory F L (originalBoxes entry known) sh lh priv rep args x y cells off box
    let rows := originalDelivery F L entry known sh lh priv rep args x y cells off box
    ∀ z : RealOccurrence G, cells ((lastState).rows.site (original (rows z))) = z.1 ∧
      dir.description ≤ (M.historyFields bottom base T q).payload (original (rows z)) := by
  intro entry G rows z
  exact ⟨originalDelivery_receiver F L entry known sh lh priv rep args x y cells off box z,
    originalDescriptionRows_payload M bottom q dir count order base room (rows z)⟩

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSparseReportDelivery
section
/-! # Paying for the actual opaque and report-bundle rows in the signed input clock -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.Layout

/-- The original ordinal and the attained receiver of every opaque box in a real
cell of the published geometry. -/
structure OriginalBoxRows {C : ℕ} (d : Packing.Directory.Layout) (pp : ℕ → ℕ × ℕ)
    (places : Fin C → RoutingISA.CellPacket.Placed (Fin d.entries)) where
  /-- Distinct placed boxes are distinct originally transmitted inputs. -/
  entry : ((c : Fin C) × Fin ((places c).boxes.filterMap Sum.getRight?).length) ↪ Fin d.entries
  /-- The original directory entry was sent to this box's actual cell. -/
  received : ∀ z, (pp (entry z).val).1=z.1.val

end Packing.Directory.Layout

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited FrozenTape SiteWords LiveWords Packing.Directory Cube.TeamRowClock RoutingISA
open scoped Classical

variable {a C cap d t : ℕ} {R B U V E A : Type} (dir : Packing.Directory.Layout)
    (pp lp : ℕ → ℕ × ℕ) (recv : A → Fin (C+1)) (width : A → ℕ)
    (located : RowLocations (dir.directory pp lp) Fin.val recv width)
    (tail : 0<dir.literal/2) (short : dir.description≤dir.literal/2)
    (S : Schema R B) (L : Schema U V) (entry : Fin dir.entries ↪ Fin a) (known : Fin a → List (List Factor))
    (sh : ∀ i, (S.tags i).length≤cap) (lh : ∀ i, (L.tags i).length≤cap)
    (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (arg : E → ℕ)
    (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)

local notation3 (prettyPrint := false) "G" => directory S L (originalBoxes entry known) sh lh priv rep arg x y cells off box

set_option maxHeartbeats 900000 in
/-- Each opaque source occurrence on the complete physical cell array uses
its unique transmitted entry. Surjectivity of the real-cell enumeration
ensures that the spare cell cannot introduce an additional opaque source. -/
noncomputable def placedBoxBitDelivery (places : Fin (C+1) → CellPacket.Placed (Fin dir.entries))
    (shape : ∀ c, (places c).boxes=(G).cellBoxes c) (whereSent : ∀ j, (pp j.val).1=(cells (entry j)).val) :
    BitDelivery (fun z : (c : Fin (C+1)) × Fin ((places c).boxes.filterMap Sum.getRight?).length => z.1)
      (fun _ => dir.description) recv width := by
  let occ := (G).deliveryEmbedding (original_once S L entry known sh lh priv rep arg x y cells off box)
  let ordinal (c : Fin (C+1)) : Fin ((places c).boxes.filterMap Sum.getRight?).length ≃
      Fin (((G).cellBoxes c).filterMap Sum.getRight?).length := finCongr (by rw [shape c])
  let convert := Equiv.sigmaCongrRight ordinal
  let original := originalDelivery S L entry known sh lh priv rep arg x y cells off box
  apply dir.privateBitDelivery pp lp _ (convert.toEmbedding.trans occ) Fin.valEmbedding recv width located _ tail short
  intro z
  obtain ⟨j,hj⟩ := originalDelivery_surjective S L entry known sh lh priv rep arg x y cells off box (occ (convert z))
  have same : (⟨j.1.castSucc,j.2⟩ : (c : Fin (C+1)) × Fin (((G).cellBoxes c).filterMap Sum.getRight?).length) =
      convert z := occ.injective hj
  have cell : j.1.val=z.1.val := congrArg (fun q => q.1.val) same
  have answer := originalDelivery_receiver S L entry known sh lh priv rep arg x y cells off box j
  exact (whereSent _).trans ((congrArg (fun u => (cells (entry u)).val) hj.symm).trans ((congrArg Fin.val answer).trans cell))

/-- Recover the precise original transmission ordinal and its attained receiver
for every placed opaque site visited by the real-cell scanner. -/
noncomputable def originalPlacedRows (places : Fin C → CellPacket.Placed (Fin dir.entries))
    (shape : ∀ c, (places c).boxes=(G).cellBoxes c.castSucc)
    (whereSent : ∀ j, (pp j.val).1=(cells (entry j)).val) : dir.OriginalBoxRows pp places := by
  let ordinal (c : Fin C) : Fin ((places c).boxes.filterMap Sum.getRight?).length ≃
      Fin (((G).cellBoxes c.castSucc).filterMap Sum.getRight?).length := finCongr (by rw [shape c])
  let convert := Equiv.sigmaCongrRight ordinal
  let original := originalDelivery S L entry known sh lh priv rep arg x y cells off box
  refine ⟨convert.toEmbedding.trans original,fun z => ?_⟩
  exact (whereSent _).trans (congrArg Fin.val (originalDelivery_receiver S L entry known sh lh priv rep arg x y cells off box (convert z)))

/-- Each hidden box of a real cell occupies the corresponding installed native
private row. The terminal sorter's spare cell has no processor visit. -/
noncomputable def realPlacedBoxBitDelivery (realRecv : A → Fin C)
    (locations : RowLocations (dir.directory pp lp) Fin.val realRecv width)
    (places : Fin C → CellPacket.Placed (Fin dir.entries))
    (shape : ∀ c, (places c).boxes=(G).cellBoxes c.castSucc)
    (whereSent : ∀ j, (pp j.val).1=(cells (entry j)).val) :
    BitDelivery (fun z : (c : Fin C) × Fin ((places c).boxes.filterMap Sum.getRight?).length => z.1)
      (fun _ => dir.description) realRecv width := by
  let r := originalPlacedRows dir pp S L entry known sh lh priv rep arg x y cells off box places shape whereSent
  exact dir.privateBitDelivery pp lp _ r.entry Fin.valEmbedding realRecv width locations r.received tail short

end CellPacketGeometry.History

namespace Packing.Directory

open Cube.TeamRowClock Packing.BundleDirectory

/-- Each guessed report row preserves the source-bundle count of its cell.
Its sampled digits can vary while the actual original-entry and byte map
continue to give the delivery charge. -/
noncomputable def Layout.reportBitDelivery {C N : ℕ} {A : Type} (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (home : Fin N → Fin C) (count : Fin C → ℕ)
    (grouped : ∀ c, count c=(sourceRows home c.val).length)
    (entry : Fin N ↪ Fin d.entries) (placed : ∀ j, (pp (entry j)).1=(home j).val)
    (recv : A → Fin C) (width : A → ℕ) (rows : RowLocations (d.directory pp lp) Fin.val recv width)
    (tail : 0<d.literal/2) (short : d.description≤d.literal/2) :
    BitDelivery (fun j : (c : Fin C) × Fin (count c) => j.1) (fun _ => d.description) recv width := by
  let ungroup := (Equiv.sigmaCongrRight fun c => finCongr (grouped c)).trans (sourceEquiv home)
  apply d.privateBitDelivery pp lp _ (ungroup.toEmbedding.trans entry) Fin.valEmbedding recv width rows _ tail short
  intro j
  change (pp (entry (ungroup j))).1=j.1.val
  rw [placed]
  exact mem_sourceRows.mp (List.get_mem (sourceRows home j.1.val) (finCongr (grouped j.1) j.2))

end Packing.Directory

end BorderVNP
end Computability
end OAI
end
