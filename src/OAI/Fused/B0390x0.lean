-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0378x0
import OAI.Fused.B0369x1
import OAI.Computability.BorderVNP.CellPacketGeometryStoredCost

-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryHistoryTemplate
section
/-! # Fixed geometry slots for the complete frozen history and final binding rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse CellSparse.Packet Packing.Inherited Packing.BankPacket Packing.Word
open FrozenTape LiveWords

variable {a C cap d t : ℕ} {R B U V E Orig : Type}

/-- One anchor for every physical site ID, one spare anchor for all inactive
source slots, then the complete frozen history and the final incidence bindings. -/
abbrev Slot (a : ℕ) (R U : Type) := Fin a ⊕ Option (R ⊕ U)

/-- Public scalar field roles at a physical row piece: final bit and box
offsets followed by the immutable numerically encoded record columns. -/
abbrev Field (cap : ℕ) := Bool ⊕ Fin cap

/-- The global chronological order of public rows, with a separate anchor
slot for every physical private/public box table. -/
def roster (a : ℕ) (S : Schema R B) (L : Schema U V) : List (Slot a R U) :=
  (List.finRange a).map Sum.inl ++ [.inr none] ++ S.rows.map (fun r => .inr (some (.inl r))) ++
    L.rows.map (fun r => .inr (some (.inr r)))

/-- Global ordinal of the real site anchor. -/
def anchorSlot (S : Schema R B) (L : Schema U V) (j : Fin a) : Fin (roster a S L).length :=
  ⟨j.val,by simp [roster]; omega⟩

/-- Real records are grouped ahead of the inactive anchor, which is distinct
from every old or newly introduced network site. -/
def holeSlot (a : ℕ) (S : Schema R B) (L : Schema U V) : Fin (roster a S L).length :=
  ⟨a,by simp [roster]⟩

theorem anchorSlot_get (S : Schema R B) (L : Schema U V) (j : Fin a) :
    (roster a S L).get (anchorSlot S L j) = Sum.inl j := by
  simp [anchorSlot,roster,List.get_eq_getElem,List.append_assoc,List.getElem_append_left]

theorem holeSlot_get (a : ℕ) (S : Schema R B) (L : Schema U V) :
    (roster a S L).get (holeSlot a S L) = Sum.inr none := by
  simp [holeSlot,roster,List.get_eq_getElem,List.append_assoc,List.getElem_append_right]

/-- Active-owner interpretation of the native enable and sparse public owner words. -/
def name (a : ℕ) (x : Pins R B d → Bool) (r : R) : Option (Fin a) :=
  if h : x (.inl (r,.inl ())) ∧ owner x r < a then some ⟨owner x r,h.2⟩ else none

/-- A real index is selected exactly when both native source columns select it. -/
theorem name_eq (x : Pins R B d → Bool) (r : R) (j : Fin a) :
    name a x r = some j ↔ x (.inl (r,.inl ())) = true ∧ owner x r=j.val := by
  unfold name
  split <;> rename_i h
  · simp [h.1,Fin.ext_iff]
  · simp only [reduceCtorEq,false_iff]
    rintro ⟨yes,key⟩
    exact h ⟨yes,key ▸ j.isLt⟩

/-- Destination site of every real history piece; the spare slot carries padding. -/
def siteOf (x : Pins R B d → Bool) (y : Pins U V t → Bool) : Slot a R U → Option (Fin a)
  | .inl i => some i
  | .inr none => none
  | .inr (some (.inl r)) => name a x r
  | .inr (some (.inr u)) => name a y u

/-- Actual final site anchor of a complete public source piece. -/
def anchor (S : Schema R B) (L : Schema U V) (x : Pins R B d → Bool) (y : Pins U V t → Bool)
    (i : Fin (roster a S L).length) : Fin (roster a S L).length :=
  (siteOf x y ((roster a S L).get i)).elim (holeSlot a S L) (anchorSlot S L)

/-- Final cell of a public piece, with the one extra skipped cell for holes. -/
def cellOf (S : Schema R B) (L : Schema U V) (x : Pins R B d → Bool) (y : Pins U V t → Bool)
    (cells : Fin a → Fin C) (i : Fin (roster a S L).length) : Fin (C+1) :=
  (siteOf x y ((roster a S L).get i)).elim (Fin.last C) (fun j => (cells j).castSucc)

/-- The actual global cell key agrees with that of its regrouping anchor for
both live and inactive rows. -/
theorem anchored (S : Schema R B) (L : Schema U V) (x : Pins R B d → Bool) (y : Pins U V t → Bool)
    (cells : Fin a → Fin C) (i : Fin (roster a S L).length) :
    cellOf S L x y cells (anchor S L x y i) = cellOf S L x y cells i := by
  unfold anchor cellOf
  cases h : siteOf x y ((roster a S L).get i) with
  | none => simp only [Option.elim_none,holeSlot_get,siteOf]
  | some j => simp only [Option.elim_some,anchorSlot_get,siteOf]

/-- Positional scalar operands of an immutable physical row, inside the
fixed common scalar alphabet of the private initializer. -/
def pin (ts : List Kind) (room : ts.length≤cap) (i : Fin ts.length) : Field cap := .inr (i.castLE room)

/-- Frozen historical records receive both final prefixes. Absolute final wire
bindings read the same finite tagged ABI with their original absolute operands. -/
def format (S : Schema R B) (L : Schema U V) (sh : ∀ r, (S.tags r).length≤cap)
    (lh : ∀ r, (L.tags r).length≤cap) : Slot a R U → List (RecordCode (Field cap))
  | .inl _ | .inr none => []
  | .inr (some (.inl r)) => [(Stored.fromTags (S.tags r) (pin _ (sh r))).placed
      (.field (.inl false)) (.field (.inl true))]
  | .inr (some (.inr u)) => [Stored.fromTags (L.tags u) (pin _ (lh u))]

/-- Actual static template for the joined public geometry stage. Each original
opaque table is placed once, at its site anchor, independently of all row copies. -/
def template (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
    (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
    (privateWires : Fin (C+1) → E) (reports : Fin (C+1) → List (List E)) :
    Template E (Field cap) Orig (roster a S L).length (C+1) where
  boxes i := ((roster a S L).get i).elim boxes (fun _ => [])
  format i := format S L sh lh ((roster a S L).get i)
  privateWires := privateWires
  reports := reports

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryHistoryFields
section
/-! # Numerical source operands for the cumulative history and final bindings -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse CellSparse.Packet Packing.Inherited Packing.BankPacket Packing.Word
open FrozenTape LiveWords
open private portAt routeAt from OAI.Fused.B0378x0

variable {a C cap d t : ℕ} {R B U V E Orig I J : Type}

private theorem code_congr (s : Stored.Shape) (f : ℕ → WidthExpr I) (g : ℕ → WidthExpr J) (x : I → ℕ) (y : J → ℕ)
    (eqn : ∀ n, (f n).eval x = (g n).eval y) :
    (s.code f).read x = (s.code g).read y := by
  cases s <;> simp [Stored.Shape.code,RecordCode.read,portAt,routeAt,PortCode.read,RouteCode.read,eqn,
    List.map_ofFn,Function.comp_def]

private def readScalar (S : Schema R B) (x : Pins R B d → Bool) (r : R) (j : ℕ) :=
  if h : j<(S.tags r).length then S.scalar x r ⟨j,h⟩ else 0

/-- The stored scalar field, or the shared final anchor offset. Final absolute
binding rows ignore the offset inputs. Inactive anchor operands can be zero. -/
def scalarArgs (S : Schema R B) (L : Schema U V) (x : Pins R B d → Bool) (y : Pins U V t → Bool)
    (off box : Fin a → ℕ) (row : Slot a R U) : Field cap → ℕ
  | .inl b => (siteOf x y row).elim 0 (if b then box else off)
  | .inr j => match row with
    | .inr (some (.inl r)) => readScalar S x r j.val
    | .inr (some (.inr u)) => readScalar L y u j.val
    | _ => 0

private theorem decoded (S : Schema R B) (x : Pins R B d → Bool) (r : R) (sh : (S.tags r).length≤cap)
    (v : Field cap → ℕ) (vals : ∀ i : Fin (S.tags r).length, v (pin _ sh i) = S.scalar x r i) :
    (Stored.fromTags (S.tags r) (pin _ sh)).read v = S.typed x r := by
  apply code_congr
  intro j
  by_cases h : j<(S.tags r).length <;> simp [Stored.fieldOf,h,WidthExpr.eval,vals]

/-- Direct numeric interpretation of every static slot in the true history
template. It is defined for inactive slots as well as live ones. -/
def rowRecords (S : Schema R B) (L : Schema U V) (x : Pins R B d → Bool) (y : Pins U V t → Bool)
    (off box : Fin a → ℕ) : Slot a R U → List Record
  | .inl _ | .inr none => []
  | .inr (some (.inl r)) => [((S.typed x r).shift ((name a x r).elim 0 off)).rebaseBox ((name a x r).elim 0 box)]
  | .inr (some (.inr u)) => [L.typed y u]

/-- Every native piece's geometry format has exactly its actual stored values.
All the old arithmetic intermediate operands were eliminated by freezing the row. -/
theorem format_read (S : Schema R B) (L : Schema U V) (sh : ∀ r, (S.tags r).length≤cap)
    (lh : ∀ u, (L.tags u).length≤cap) (x : Pins R B d → Bool) (y : Pins U V t → Bool)
    (off box : Fin a → ℕ) (r : Slot a R U) :
    (format S L sh lh r).map (RecordCode.read (scalarArgs S L x y off box r)) = rowRecords S L x y off box r := by
  rcases r with j | _ | r | u
  · rfl
  · rfl
  · have hr : (Stored.fromTags (S.tags r) (pin _ (sh r))).read
        (scalarArgs S L x y off box (.inr (some (.inl r)))) = S.typed x r :=
      decoded S x r _ _ (fun i => by simp [scalarArgs,pin,readScalar,i.isLt])
    simp only [format,List.map_cons,List.map_nil,RecordCode.placed_read,hr,rowRecords,WidthExpr.eval,scalarArgs,siteOf,
      Bool.false_eq_true,ite_false,ite_true]
  · have hu : (Stored.fromTags (L.tags u) (pin _ (lh u))).read
        (scalarArgs S L x y off box (.inr (some (.inr u)))) = L.typed y u :=
      decoded L y u _ _ (fun i => by simp [scalarArgs,pin,readScalar,i.isLt])
    simp only [format,List.map_cons,List.map_nil,hu,rowRecords]

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryHistoryGateCost
section
/-! # Charging the complete chronological source and the final bindings

Anchor boxes, frozen rows, final binding rows, and reports are charged at their
actual static counts. Private factor bytes do not enter the gate volume.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited FrozenTape Packing.BankPacket Packing.Word LiveWords SiteWords

variable {a C cap : ℕ} {R B U V E Orig : Type}

private theorem roster_sum (S : Schema R B) (L : Schema U V) (f : Slot a R U → ℕ) :
    (∑ i : Fin (roster a S L).length, f ((roster a S L).get i)) =
      (∑ j : Fin a, f (.inl j)) + f (.inr none) +
      (S.rows.map fun r => f (.inr (some (.inl r)))).sum +
      (L.rows.map fun u => f (.inr (some (.inr u)))).sum := by
  rw [←List.sum_ofFn]
  change (List.ofFn (fun i : Fin (roster a S L).length => f (roster a S L)[i.val])).sum = _
  rw [List.ofFn_getElem_eq_map]
  simp [roster,List.map_map,Function.comp_def,←List.ofFn_eq_map,List.sum_ofFn,Nat.add_assoc]

private theorem format_nodes (S : Schema R B) (L : Schema U V) (sh : ∀ r, (S.tags r).length≤cap)
    (lh : ∀ u, (L.tags u).length≤cap) (v : Slot a R U) :
    ∀ e ∈ tape (format S L sh lh v), e.nodes ≤ 3 := by
  rcases v with j | _ | r | u
  · simp [format,tape,WidthExpr.nodes]
  · simp [format,tape,WidthExpr.nodes]
  · intro e he
    simp only [format,tape,List.mem_cons,List.flatMap_singleton] at he
    rcases he with rfl | he
    · exact (by decide : 1 ≤ 3)
    · exact Stored.placed_fromTags_nodes _ _ _ _ _ he
  · intro e he
    simp only [format,tape,List.mem_cons,List.flatMap_singleton] at he
    rcases he with rfl | he
    · exact (by decide : 1 ≤ 3)
    · exact (Stored.fromTags_nodes _ _ _ he).le.trans (by decide)

/-- Number of immutable tag words of all declared row pieces, in chronological
order. Inactive rows are included because they still occupy source columns. -/
def tagWords (S : Schema R B) := (S.rows.map fun r => (S.tags r).length).sum

private theorem sum_bound {A : Type} (rows : List A) (f g : A → ℕ) (bound : ∀ r, f r ≤ 9*(g r+1)) :
    (rows.map f).sum ≤ 9*((rows.map g).sum+rows.length) := by
  induction rows with
  | nil => simp
  | cons r rows ih => simp only [List.map_cons,List.sum_cons,List.length_cons]; have := bound r; omega

variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ u, (L.tags u).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))

local notation3 "T" => template S L boxes sh lh priv rep

/-- Number of body scalar columns in the complete history/final roster. A
malformed reserved slot uses at most nine words per input tag plus one tag. -/
theorem recordSlots_bound :
    (T).recordSlots.length ≤ 9*(tagWords S + S.rows.length + tagWords L + L.rows.length) := by
  let cost := fun v : Slot a R U => (tape (format S L sh lh v)).length-1
  have costS (r : R) : cost (.inr (some (.inl r))) ≤ 9*((S.tags r).length+1) := by
    simpa [cost,format,tape,Stored.placed_words_length] using Stored.fromTags_length_le (S.tags r) (pin _ (sh r))
  have costL (u : U) : cost (.inr (some (.inr u))) ≤ 9*((L.tags u).length+1) := by
    simpa [cost,format,tape] using Stored.fromTags_length_le (L.tags u) (pin _ (lh u))
  have hist := sum_bound S.rows (fun r => cost (.inr (some (.inl r)))) _ costS
  have final := sum_bound L.rows (fun u => cost (.inr (some (.inr u)))) _ costL
  have zero (j : Fin a) : cost (.inl j)=0 := rfl
  rw [Template.recordSlots_sum]
  change (∑ i, cost ((roster a S L).get i)) ≤ _
  rw [roster_sum S L cost]
  simp only [zero,Finset.sum_const_zero,show cost (.inr none)=0 from rfl,Nat.zero_add]
  unfold tagWords
  omega

/-- Public source volume in physical input units: original site anchors, both
chronological row tapes, cell report words, and the one-copy box directories. -/
def sourceVolume [Fintype E] :=
  1+a+C+S.rows.length+tagWords S+L.rows.length+tagWords L+Fintype.card E+
    (∑ i, (boxes i).length)+(∑ i, (boxWords (boxes i)).length)+
      ∑ c, (1+((rep c).map fun row => 1+row.length).sum)

private theorem box_sum (m : List (Source.Box Orig) → ℕ) (zero : m []=0) :
    (∑ i, m ((T).boxes i)) = ∑ j, m (boxes j) := by
  let f : Slot a R U → ℕ := fun v => m (v.elim boxes (fun _ => []))
  change (∑ i, f ((roster a S L).get i)) = _
  rw [roster_sum S L f]
  simp [f,zero]

/-- The actual sparse public volume of the template is linear in the source
records, independently of multiplicity values and original opaque factor tables. -/
theorem publicVolume_le_source [Fintype E] :
    (T).publicVolume ≤ 64 * sourceVolume S L boxes rep := by
  let base := fun _ : Fin (roster a S L).length => Fin.last C
  have nodes (z : (T).RowPin) : (tape ((T).format z.1))[z.2].nodes ≤ 3 :=
    format_nodes S L sh lh ((roster a S L).get z.1) _ (List.getElem_mem _)
  have bound := (T).publicVolume_le base 3 nodes
  have boxn := box_sum S L boxes sh lh priv rep List.length rfl
  have boxw := box_sum S L boxes sh lh priv rep (fun xs => (boxWords xs).length) rfl
  rw [boxn,boxw] at bound
  have r := recordSlots_bound S L boxes sh lh priv rep
  have slots : (roster a S L).length = a+1+S.rows.length+L.rows.length := by simp [roster]; omega
  have report (c : Fin (C+1)) : (T).reportWordCount c = 1+((rep c).map fun row => 1+row.length).sum := rfl
  simp only [report] at bound
  unfold sourceVolume
  omega

private theorem public_box_cap (xs : List (Source.Box Orig)) (cap : ℕ)
    (h : ∀ fs, Sum.inl fs ∈ xs → (fieldList factor fs).length ≤ cap) :
    (boxWords xs).length ≤ cap*(xs.filterMap Sum.getLeft?).length := by
  induction xs with
  | nil => simp [boxWords]
  | cons x xs ih =>
    have rest := ih (fun fs hm => h fs (List.mem_cons_of_mem _ hm))
    cases x with
    | inr a =>
      rw [show (Sum.inr a :: xs).filterMap Sum.getLeft? = xs.filterMap Sum.getLeft? from rfl]
      simpa only [boxWords,List.map_cons,List.flatMap_cons,Source.boxPart,Source.Part.publicBuffer,
        List.nil_append] using rest
    | inl fs =>
      have width := h fs List.mem_cons_self
      simpa only [boxWords,List.map_cons,List.flatMap_cons,Source.boxPart,Source.Part.publicBuffer,
        List.length_append,List.filterMap_cons,Sum.getLeft?,List.length_cons,Nat.mul_succ,Nat.add_comm _ cap] using
        Nat.add_le_add width rest

/-- When public one-copy boxes have at most the indicated serialization width,
their volume is bounded by that width times the count of public boxes. Original
opaque sites are absent from this count regardless of their delivered body size. -/
theorem publicBoxes_le (boxes : Fin a → List (Source.Box Orig)) (width : ℕ)
    (h : ∀ j fs, Sum.inl fs ∈ boxes j → (fieldList factor fs).length ≤ width) :
    (∑ j, (boxWords (boxes j)).length) ≤ width*(∑ j, ((boxes j).filterMap Sum.getLeft?).length) := by
  simpa only [Finset.mul_sum] using
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => public_box_cap (boxes j) width (h j))

variable {σ : Type} [Fintype σ] [Fintype E] {k w q : ℕ}

/-- Gate count of the actual ordered assembler with its canonical least padded
sort widths, charged against the physical chronological history volume. -/
theorem frame_size_le_source (up : VPVNP.VerifierNetwork.Frame σ (Base (roster a S L).length k w E (Field cap)))
    (anchors : VPVNP.VerifierNetwork.Frame σ (Fin (roster a S L).length × Fin q))
    (base : Fin (roster a S L).length → Fin (C+1)) (pointer : Orig → (T).Fields)
    (pad : (roster a S L).length < 2^q) (dest H W : ℕ)
    (wk : k≤W) (ww : w≤W) (wq : q≤W) (wp : (T).publicDepth≤W) (wd : (T).chunkDepth≤W)
    (wb : (T).recordDepth≤W) (wh : Nat.clog 2 ((roster a S L).length+(C+1)) ≤ W) :
    ((T).orderedFrame up anchors base pointer pad dest H).size ≤
      up.size+anchors.size+16000000*sourceVolume S L boxes rep*(W+1)^3 := by
  have h := (T).orderedFrame_cubic up anchors base pointer pad dest H W wk ww wq wp wd wb wh
  have cost := Nat.mul_le_mul_right ((W+1)^3) (Nat.mul_le_mul_left 250000 (publicVolume_le_source S L boxes sh lh priv rep))
  rw [← Nat.mul_assoc] at cost
  exact h.trans (Nat.add_le_add_left cost _)

/-- The physical compiled gate table has the same chronological charge, with
the factor of four of the Boolean frame serializer included. -/
theorem table_size_le_source {u : ℕ}
    (up : VPVNP.VerifierNetwork.Frame σ (Base (roster a S L).length k w E (Field cap)))
    (anchors : VPVNP.VerifierNetwork.Frame σ (Fin (roster a S L).length × Fin q))
    (base : Fin (roster a S L).length → Fin (C+1)) (pointer : Orig → (T).Fields)
    (pad : (roster a S L).length < 2^q) (dest H : ℕ) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (W : ℕ)
    (wk : k≤W) (ww : w≤W) (wq : q≤W) (wp : (T).publicDepth≤W) (wd : (T).chunkDepth≤W)
    (wb : (T).recordDepth≤W) (wh : Nat.clog 2 ((roster a S L).length+(C+1)) ≤ W) :
    ((T).orderedGeometry up anchors base pointer (T).sort_rooms.2.2 pad (T).chunkDepth (T).sort_rooms.1
      dest H pins).size ≤ 4*(up.size+anchors.size)+64000000*sourceVolume S L boxes rep*(W+1)^3 := by
  have h := (T).orderedGeometry_cubic up anchors base pointer pad dest H pins W wk ww wq wp wd wb wh
  have cost := Nat.mul_le_mul_right ((W+1)^3)
    (Nat.mul_le_mul_left 1000000 (publicVolume_le_source S L boxes sh lh priv rep))
  rw [← Nat.mul_assoc] at cost
  exact h.trans (Nat.add_le_add_left cost _)

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryHistoryAnchors
section
/-! # Site-major order of every genuine historical and final row in the native template -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited Packing.BankPacket Packing.Word FrozenTape LiveWords SiteWords

variable {a C cap d t : ℕ} {R B U V E Orig : Type}

private theorem filter_flat {X A : Type*} (xs : List X) (test : X → Bool) (f : X → List A) :
    (xs.filter test).flatMap f = xs.flatMap (fun z => if test z then f z else []) := by
  induction xs with
  | nil => rfl
  | cons z xs ih => cases h : test z <;> simp [h,ih]

private theorem filter_single {X A : Type*} (xs : List X) (test : X → Bool) (f : X → A) :
    xs.flatMap (fun z => if test z then [f z] else []) = (xs.filter test).map f := by
  induction xs with
  | nil => rfl
  | cons z xs ih => cases h : test z <;> simp [h,ih]

private theorem addr_eq (S : Schema R B) (L : Schema U V) (z : Option (Fin a)) (j : Fin a) :
    z.elim (holeSlot a S L) (anchorSlot S L) = anchorSlot S L j ↔ z=some j := by
  cases z with
  | none =>
    simp only [Option.elim_none,reduceCtorEq,iff_false,Fin.ext_iff,holeSlot,anchorSlot]
    omega
  | some i =>
    simp [anchorSlot,Fin.ext_iff]

variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
variable (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)

/-- The branch directory fed by the actual public numeric source columns,
then stably regrouped at the physical site anchors by the native geometry. -/
def directory : SiteWords.Directory (Fin (roster a S L).length) Orig (C+1) :=
  let T := template S L boxes sh lh priv rep
  let words := fun i => scalarArgs S L x y off box ((roster a S L).get i)
  (T.directory (cellOf S L x y cells) args words).regroup (anchor S L x y)

local notation3 "G₀" => directory S L boxes sh lh priv rep args x y cells off box

/-- A real site's true historical rows precede all of its final absolute
cable/port bindings, regardless of their physical input rectangle positions. -/
theorem rows_at_anchor (j : Fin a) :
    (G₀).rows (anchorSlot S L j) =
      (S.selected x j.val).map (fun r => ((S.typed x r).shift (off j)).rebaseBox (box j)) ++
        (L.selected y j.val).map (L.typed y) := by
  let feed := fun z : Slot a R U => if siteOf x y z=some j then rowRecords S L x y off box z else []
  have slot (i : Fin (roster a S L).length) :
      (if decide (anchor S L x y i=anchorSlot S L j) then
        (format S L sh lh ((roster a S L).get i)).map
          (RecordCode.read (scalarArgs S L x y off box ((roster a S L).get i))) else []) =
        feed ((roster a S L).get i) := by
    simp [anchor,addr_eq,format_read,feed]
  change ((List.finRange _).filter _).flatMap _ = _
  rw [filter_flat]
  change (List.finRange _).flatMap (fun i => if decide (anchor S L x y i=anchorSlot S L j) then _ else []) = _
  refine (List.flatMap_congr (l := List.finRange (roster a S L).length) (fun i _ => slot i)).trans ?_
  have eqn := congrArg (List.flatMap feed) (List.map_get_finRange (roster a S L))
  simp only [List.flatMap_map] at eqn
  rw [eqn]
  have aRows : ((List.finRange a).map Sum.inl).flatMap feed = [] :=
    List.flatMap_eq_nil_iff.mpr (fun z hz => by obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz; simp [feed,rowRecords])
  have hole : feed (.inr none) = [] := by simp [feed,rowRecords]
  have hist (r : R) : feed (.inr (some (.inl r))) =
      if x (.inl (r,.inl ())) && decide (owner x r=j.val) then
        [((S.typed x r).shift (off j)).rebaseBox (box j)] else [] := by
    by_cases h : name a x r=some j
    · obtain ⟨live,atJ⟩ := (name_eq x r j).mp h
      simp [feed,siteOf,h,rowRecords,live,atJ]
    · have skip := (name_eq x r j).not.mp h
      simp [feed,siteOf,h,skip]
  have bind (u : U) : feed (.inr (some (.inr u))) =
      if y (.inl (u,.inl ())) && decide (owner y u=j.val) then [L.typed y u] else [] := by
    simp [feed,siteOf,rowRecords,name_eq]
  simp only [roster,List.flatMap_append,aRows,List.nil_append,List.flatMap_singleton,hole,List.flatMap_map,
     hist,bind,filter_single,Schema.selected]

/-- All true records at a live physical site coincide with the installed
network state and its genuine emitted final incidence bindings. -/
theorem rows_at_image {A : Type} (siteID : A ↪ Fin a) (states : A → Site) (binding : A → List Record)
    (historical : S.Image x (siteID.trans Fin.valEmbedding) states)
    (final : ∀ v, L.atSite y (siteID v).val = (binding v).map marked) (v : A) :
    (G₀).rows (anchorSlot S L (siteID v)) =
      (states v).placedRows (off (siteID v)) (box (siteID v)) ++ binding v := by
  rw [rows_at_anchor]
  have first := S.placed_atSite x (siteID.trans Fin.valEmbedding) states historical v (off (siteID v)) (box (siteID v))
  exact congrArg₂ List.append first (L.typed_section y (siteID v).val _ (final v))

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI
end
