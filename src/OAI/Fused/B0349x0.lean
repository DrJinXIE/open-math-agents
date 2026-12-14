-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0331
import OAI.Fused.B0235x1
import OAI.Fused.B0293x2
import OAI.Fused.B0211
import OAI.Fused.B0177
import OAI.Fused.B0290
import OAI.Fused.B0315x3

-- SOURCE OAI.Computability.BorderVNP.PackedInheritedState
section
/-! # Persistent site-local sparse histories

A site keeps its one-copy tables and earlier row blocks once. Every new layer
contributes only its interval ties. Local addresses start at zero. Each round
reserves the previous incident word area directly after the previous private
area, so a retained row continues to use exactly the same site-local integers.
A final cell gives the whole site one offset and its one-copy list one box
prefix.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse
open scoped Classical

/-- A site-local private area, current incident area and persistent public row blocks.
The newest block is consed onto a shared list; older blocks are stored only once. -/
structure Site where
  /-- Size of the private and previously staged portion. -/
  work : ℕ
  /-- Number of bits in the current canonical incidence words of this site. -/
  incoming : ℕ
  /-- Opaque one-copy local tables, independent of movement and subsequent histograms. -/
  boxes : List (List Factor)
  /-- Newest-first history of concrete, site-local sparse record blocks. -/
  layers : List (List Record)

/-- Physical rows in chronological order, as expected by the factor sweep. -/
def Site.rows (s : Site) : List Record := s.layers.reverse.flatten

/-- Whole size of the intrinsic site-local bank, before final placement in a cell. -/
def Site.size (s : Site) : ℕ := s.work + s.incoming

/-- The actual unmerged site directory. Count reports are aggregated at the final cell. -/
def Site.directory (s : Site) : Directory := ⟨s.boxes,s.rows,[]⟩

/-- A compressed equality interval between two adjacent generations of the site's inputs. -/
structure Slice where
  /-- Start within the previous generation's concatenated incidence words. -/
  oldStart : ℕ
  /-- Start within the next generation's concatenated incidence words. -/
  newStart : ℕ
  /-- Number of consecutive bits tied by this single public record. -/
  width : ℕ
  deriving DecidableEq

/-- One equality row on two actual ranges in the persistent site-local bank. -/
def Slice.record (s : Site) (p : Slice) : Record :=
  .equal 1 p.width ⟨s.work+p.oldStart,0,1⟩ ⟨s.size+p.newStart,0,1⟩

/-- A retained site acquires exactly its old incidence words as private staging, and
shares all prior table and row data. -/
def Site.retain (s : Site) (newInput : ℕ) (cuts : List Slice) : Site :=
  ⟨s.size,newInput,s.boxes,(cuts.map (Slice.record s)) :: s.layers⟩

/-- Every prior row is retained once, followed by exactly one command per incoming interval. -/
theorem Site.retain_rows (s : Site) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).rows = s.rows ++ cuts.map (Slice.record s) := by
  simp [Site.retain,Site.rows,List.flatten_append]

/-- New rows never create a one-copy factor visit. Earlier visits, including their
relative address, copy ordinal, sign and selected table position, retain their order. -/
theorem Site.retain_occurrences (s : Site) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).directory.occurrences = s.directory.occurrences := by
  have hn : (cuts.flatMap (fun _ => ([] : List Occurrence))) = [] := by induction cuts <;> simp_all
  simp only [Site.directory,Directory.occurrences,Site.retain_rows,List.flatMap_append,List.flatMap_map,
    Slice.record,hn,List.append_nil]
  rfl

/-- The result seen by a local signed/tally table before aggregation of cell-wide
count reports. Absence denotes rejection; every successful factor observation is
retained, even a zero-valued gadget position. -/
noncomputable def Site.observe (s : Site) (bank : ℕ → Bool) : Option (List (Bool × Option ℕ)) :=
  if ∀ r ∈ s.rows, r.Valid s.boxes bank then s.directory.observations bank else none

/-- The new layer restricts only its interval equalities. All other checks and
all actual one-copy observations belong to the retained program. -/
theorem Site.observe_retain (s : Site) (n : ℕ) (cuts : List Slice) (bank : ℕ → Bool) :
    (s.retain n cuts).observe bank =
      if ∀ p ∈ cuts, (p.record s).Valid s.boxes bank then s.observe bank else none := by
  have obs : (s.retain n cuts).directory.observations bank = s.directory.observations bank := by
    unfold Directory.observations
    rw [s.retain_occurrences]
  simp only [Site.observe,Site.retain_rows,List.forall_mem_append,List.forall_mem_map,obs]
  change (if (∀ r ∈ s.rows, r.Valid s.boxes bank) ∧ (∀ p ∈ cuts, (p.record s).Valid s.boxes bank) then
      s.directory.observations bank else none) = _
  split_ifs <;> simp_all

/-- Row count grows additively along a retained history. -/
theorem Site.retain_count (s : Site) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).rows.length = s.rows.length + cuts.length := by
  rw [s.retain_rows,List.length_append,List.length_map]

/-- Final absolute records use the owning cell's bit prefix and merged one-copy box ordinal. -/
def Site.placedRows (s : Site) (offset boxOffset : ℕ) : List Record :=
  s.rows.map (fun r => (r.shift offset).rebaseBox boxOffset)

/-- A retained layer compiles by one reference to its predecessor's row block plus
the current translated slice commands. No table literal is duplicated. -/
theorem Site.placedRows_retain (s : Site) (n : ℕ) (cuts : List Slice) (offset boxOffset : ℕ) :
    (s.retain n cuts).placedRows offset boxOffset = s.placedRows offset boxOffset ++
      cuts.map (fun p => (p.record s).shift offset) := by
  simp only [Site.placedRows,Site.retain_rows,List.map_append,List.map_map]
  rfl

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedStaging
section
/-! # Unique staging for an inherited interval layer

The old site can still have its own nondeterministic private choices. For each
such choice and each current physical input there is exactly one extension
to the added old incidence slots. Summing the actual sparse interpreter over
the larger bank therefore recovers its old table on the reconstructed words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse
open scoped Classical

/-- A complete site-local finite bank, extended by zero outside its allocated extent. -/
def bits {a b : ℕ} (work : Fin a → Bool) (input : Fin b → Bool) (k : ℕ) : Bool :=
  if h : k < a+b then Fin.append work input ⟨k,h⟩ else false

private theorem bits_left {a b : ℕ} (work : Fin a → Bool) (input : Fin b → Bool) (i : Fin a) :
    bits work input i.val = work i := by
  rw [bits,dite_eq_left (i.isLt.trans_le (Nat.le_add_right _ _))]
  exact Fin.append_left work input i

private theorem bits_right {a b : ℕ} (work : Fin a → Bool) (input : Fin b → Bool) (i : Fin b) :
    bits work input (a+i.val) = input i := by
  rw [bits,dite_eq_left (Nat.add_lt_add_left i.isLt a)]
  exact Fin.append_right work input i

/-- Evidence that the static interval list copies precisely the named old input from
the new incidence array. Many lanes can share one compressed record. -/
structure Covers (old next : ℕ) (cuts : List Slice) (read : Fin old → Fin next) : Prop where
  /-- Each clipped interval stays inside the old input. -/
  oldFit : ∀ p ∈ cuts, p.oldStart+p.width ≤ old
  /-- Each canonical source slice stays inside the new input. -/
  newFit : ∀ p ∈ cuts, p.newStart+p.width ≤ next
  /-- Every lane in the interval denotes the specified physical source. -/
  agrees : ∀ p (hp : p ∈ cuts) (i : Fin p.width),
    (read ⟨p.oldStart+i.val,(Nat.add_lt_add_left i.isLt _).trans_le (oldFit p hp)⟩).val = p.newStart+i.val
  /-- Every old lane occurs in at least one emitted row. -/
  covers : ∀ k : Fin old, ∃ p ∈ cuts, ∃ i : Fin p.width, p.oldStart+i.val = k.val

/-- The site's complete observable behavior depends only on its own finite bank.
This locality is preserved when more sparse layers are added. -/
def Site.Local (s : Site) : Prop :=
  ∀ (a b : ℕ → Bool), (∀ i < s.size, a i = b i) → s.observe a = s.observe b

private theorem tie_iff (s : Site) {n : ℕ} (p : Slice)
    (h₁ : p.oldStart+p.width ≤ s.incoming) (h₂ : p.newStart+p.width ≤ n)
    (g : Fin s.work → Bool) (old : Fin s.incoming → Bool) (new : Fin n → Bool) :
    (p.record s).Valid s.boxes (bits (Fin.append g old) new) ↔
      ∀ i : Fin p.width,
        old ⟨p.oldStart+i.val,(Nat.add_lt_add_left i.isLt _).trans_le h₁⟩ =
        new ⟨p.newStart+i.val,(Nat.add_lt_add_left i.isLt _).trans_le h₂⟩ := by
  have left (i : Fin p.width) :
      bits (Fin.append g old) new (s.work + (p.oldStart+i.val)) =
      old ⟨p.oldStart+i.val,(Nat.add_lt_add_left i.isLt _).trans_le h₁⟩ := by
    let j : Fin s.incoming := ⟨p.oldStart+i.val,(Nat.add_lt_add_left i.isLt _).trans_le h₁⟩
    exact (bits_left (Fin.append g old) new (j.natAdd s.work)).trans (Fin.append_right g old j)
  have right (i : Fin p.width) :
      bits (Fin.append g old) new (s.size + (p.newStart+i.val)) =
      new ⟨p.newStart+i.val,(Nat.add_lt_add_left i.isLt _).trans_le h₂⟩ :=
    bits_right (Fin.append g old) new ⟨p.newStart+i.val,(Nat.add_lt_add_left i.isLt _).trans_le h₂⟩
  constructor
  · intro h i
    have he := h 0 (by decide) i i.isLt
    simp only [Port.atBit,zero_mul,add_zero,mul_one,Nat.add_assoc] at he
    exact (left i).symm.trans (he.trans (right i))
  · intro h copy hcopy k hk
    let i : Fin p.width := ⟨k,hk⟩
    simpa only [Slice.record,Port.atBit,mul_zero,add_zero,mul_one,Nat.add_assoc] using
      (left i).trans ((h i).trans (right i).symm)

/-- The genuine interval checks uniquely determine all added staging bits. -/
theorem ties_iff (s : Site) {n : ℕ} (cuts : List Slice) (read : Fin s.incoming → Fin n)
    (cover : Covers s.incoming n cuts read)
    (g : Fin s.work → Bool) (old : Fin s.incoming → Bool) (new : Fin n → Bool) :
    (∀ p ∈ cuts, (p.record s).Valid s.boxes (bits (Fin.append g old) new)) ↔ old = new ∘ read := by
  constructor
  · intro h
    funext k
    obtain ⟨p,hp,i,hk⟩ := cover.covers k
    have ht := (tie_iff s p (cover.oldFit p hp) (cover.newFit p hp) g old new).mp (h p hp) i
    let o : Fin s.incoming := ⟨p.oldStart+i.val,(Nat.add_lt_add_left i.isLt _).trans_le (cover.oldFit p hp)⟩
    have he : o = k := Fin.ext hk
    have hn : read o = ⟨p.newStart+i.val,(Nat.add_lt_add_left i.isLt _).trans_le (cover.newFit p hp)⟩ := Fin.ext (cover.agrees p hp i)
    exact (congrArg old he).symm.trans (ht.trans ((congrArg new hn).symm.trans (congrArg (new ∘ read) he)))
  · rintro rfl p hp
    apply (tie_iff s p (cover.oldFit p hp) (cover.newFit p hp) g _ new).mpr
    intro i
    exact congrArg new (Fin.ext (cover.agrees p hp i))

/-- A correctly staged site has exactly the old observation, while any incorrect
extension is rejected by the actual interval records. -/
theorem observe_layer (s : Site) (locality : s.Local) {n : ℕ} (cuts : List Slice) (read : Fin s.incoming → Fin n)
    (cover : Covers s.incoming n cuts read) (g : Fin s.work → Bool) (old : Fin s.incoming → Bool)
    (new : Fin n → Bool) :
    (s.retain n cuts).observe (bits (Fin.append g old) new) =
      if old = new ∘ read then s.observe (bits g old) else none := by
  rw [s.observe_retain]
  have he := ties_iff s cuts read cover g old new
  by_cases h : old = new ∘ read
  · rw [ite_eq_left (he.mpr h),ite_eq_left h]
    apply locality
    intro i hi
    change i < s.work + s.incoming at hi
    rw [bits_left (Fin.append g old) new ⟨i,hi⟩,bits,dite_eq_left hi]
  · simp only [ite_eq_right (fun y => h (he.mp y)),ite_eq_right h]

/-- The older checks, observations, and new incidence equalities all remain local to the enlarged bank. -/
theorem Site.local_retain (s : Site) (loc : s.Local) {n : ℕ} (cuts : List Slice) (read : Fin s.incoming → Fin n)
    (cover : Covers s.incoming n cuts read) : (s.retain n cuts).Local := by
  intro a b h
  have old := loc a b (fun i hi => h i (hi.trans_le (Nat.le_add_right _ _)))
  have agrees (p : Slice) (hp : p ∈ cuts) : (p.record s).Valid s.boxes a ↔ (p.record s).Valid s.boxes b := by
    change (∀ c < 1, ∀ k < p.width, a _ = a _) ↔ (∀ c < 1, ∀ k < p.width, b _ = b _)
    apply forall_congr'; intro c
    apply imp_congr_right; intro _
    apply forall_congr'; intro k
    apply imp_congr_right; intro hk
    have h₁ := (Nat.add_lt_add_left hk p.oldStart).trans_le (cover.oldFit p hp)
    have h₂ := (Nat.add_lt_add_left hk p.newStart).trans_le (cover.newFit p hp)
    simp only [Port.atBit,mul_zero,add_zero,mul_one,Nat.add_assoc]
    rw [h _ ((Nat.add_lt_add_left h₁ s.work).trans_le (Nat.le_add_right s.size n)),h _ (Nat.add_lt_add_left h₂ s.size)]
  simp only [Site.observe_retain,old]
  congr 1
  exact propext (forall_congr' fun p => forall_congr' fun hp => agrees p hp)

/-- Local table read after summing its own private choices. Signed and tagged values
can interpret the same successful observation sequence. -/
noncomputable def Site.value {R : Type*} [AddCommMonoid R] (s : Site) (weight : List (Bool × Option ℕ) → R)
    (input : Fin s.incoming → Bool) : R :=
  ∑ work : Fin s.work → Bool, (s.observe (bits work input)).elim 0 weight

/-- The physical value of a retained sparse site is exactly its former table on the
reconstructed old wires. The equality holds for all exterior assignments and arbitrary
commutative additive target values. -/
theorem value_retain {R : Type*} [AddCommMonoid R] (s : Site) (loc : s.Local) {n : ℕ}
    (cuts : List Slice) (read : Fin s.incoming → Fin n) (cover : Covers s.incoming n cuts read)
    (weight : List (Bool × Option ℕ) → R) (new : Fin n → Bool) :
    (s.retain n cuts).value weight new = s.value weight (new ∘ read) := by
  classical
  let term (work : Fin (s.work+s.incoming) → Bool) := ((s.retain n cuts).observe (bits work new)).elim 0 weight
  change (∑ work, term work) = _
  rw [← (Fin.appendEquiv (α := Bool) s.work s.incoming).sum_comp term,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro g _
  change (∑ old, ((s.retain n cuts).observe (bits (Fin.append g old) new)).elim 0 weight) = _
  simp_rw [observe_layer s loc cuts read cover]
  rw [Finset.sum_eq_single (new ∘ read)]
  · simp
  · intro old _ h; simp [h]
  · simp

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedPieces
section
/-! # Physical interval list for a retained site

Each original cable contributes its compressed bands, using the chosen
source or destination hook when cut. A loop uses the source hook once.
Each attached exterior port contributes one intact interval. Both endpoints
of a slice are stable local addresses in consecutive incidence generations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.SeedIntervals Shortening.CombiningStep
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P A : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
variable {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (binName : S → ℕ) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
private noncomputable abbrev G := (output e p bin perm positive first q).layout

/-- The clipped descriptor actually emitted for a charged or uncharged old cable. -/
noncomputable def priorDescriptor (z : p.layout.Edge) (b : Band D) : CutDescriptor :=
  match h : bin z with
  | none => frozenDescriptor p.layout 0 z b
  | some c => descriptor p.layout bin perm m binName (⟨z,h⟩ : {u // bin u = some c}) b

variable (v : p.layout.Site) (z : Incident p.layout v) (b : Band D)

omit [Fintype P] [Fintype S] [Field K] in
/-- The emitted interval width is exactly the live physical band width. -/
theorem priorSpan : (layout p.layout bin perm m).width (z.val,b) = (priorDescriptor (m := m) p bin perm binName z.val b).span := by
  unfold priorDescriptor
  split
  · rename_i h
    exact frozen_width p.layout bin perm m 0 z.val h b
  · rename_i c h
    exact descriptor_width p.layout bin perm m binName (⟨z.val,h⟩ : {u // bin u = some c}) b

omit [Fintype P] [Fintype S] [Field K] in
/-- Clipping preserves the public within-cable order, including empty frozen bands. -/
theorem priorOrdinal (k : Fin ((layout p.layout bin perm m).width (z.val,b))) :
    ((p.layout.bandOrder (label p.layout bin perm m) z.val b k).val).val =
      (priorDescriptor (m := m) p bin perm binName z.val b).localStart+k.val := by
  unfold priorDescriptor
  split
  · rename_i h
    cases b with
    | none => simpa [frozenDescriptor,CutDescriptor.localStart,cutOffset] using frozen_oldBit p.layout bin perm m z.val h k
    | some u =>
      have hk := k.isLt.trans_eq (frozen_width p.layout bin perm m 0 z.val h (some u))
      simp [frozenDescriptor,CutDescriptor.span,overlapWidth,cutOffset] at hk
  · rename_i c h
    exact bandOrder_eq_oldBit p.layout bin perm m binName (⟨z.val,h⟩ : {u // bin u = some c}) b k

omit [Fintype P] [Fintype S] [Field K] in
/-- The end of a clipped descriptor fits even if its band is empty. -/
theorem priorEnd :
    let row := priorDescriptor (m := m) p bin perm binName z.val b
    row.localStart+row.span ≤ p.layout.width z.val := by
  intro row
  have hw : row.width = p.layout.width z.val := by dsimp only [row,priorDescriptor]; split <;> rfl
  rw [← hw]
  simp only [CutDescriptor.localStart,CutDescriptor.span,overlapWidth,cutOffset]
  omega

variable {old next np : ℕ} (oldID : p.layout.Edge ↪ Fin old)
variable (nextID : (G e p bin perm positive first q).Edge ↪ Fin next) (portID : P ↪ Fin np)

/-- All compact equality rows of the site: one per incident cable band and one per attached port. -/
abbrev LayerRow := (Incident p.layout v × Band D) ⊕ Attached p.layout v

/-- Exterior attachments are inherited by the same old fine site. -/
def portOfOld (u : Attached p.layout v) : Attached (G e p bin perm positive first q) (.inl v) :=
  ⟨u.val,congrArg Sum.inl u.property⟩

/-- Public interval between the exact old and successor incidence arrays. -/
noncomputable def layerSlice : LayerRow p v → Slice
  | .inl (z,b) =>
    let d := priorDescriptor (m := m) p bin perm binName z.val b
    ⟨wireStart p.layout oldID portID v z + d.localStart,
      wireStart (G e p bin perm positive first q) nextID portID (.inl v)
        (oldBandWire e p bin perm positive first q v z b),d.span⟩
  | .inr u =>
    ⟨portStart p.layout oldID portID v u,portStart (G e p bin perm positive first q) nextID portID
      (.inl v) (portOfOld e p bin perm positive first q v u),bits u.val⟩

/-- The lane in the new physical array which the old tensor table reads. -/
noncomputable def laneOfOld : InputLane p.layout v → InputLane (G e p bin perm positive first q) (.inl v)
  | .inl ⟨z,k⟩ =>
    let u := (p.layout.bandIndex (label p.layout bin perm m) z.val).symm k
    .inl ⟨oldBandWire e p bin perm positive first q v z u.1,Fin.cast
      (oldBandWire_width e p bin perm positive first q v z u.1).symm u.2⟩
  | .inr ⟨u,k⟩ => .inr ⟨portOfOld e p bin perm positive first q v u,k⟩

omit [Fintype P] in
/-- The physical source selected at a specific compressed band is exactly that successor cable and lane. -/
theorem lane_band (k : Fin ((layout p.layout bin perm m).width (z.val,b))) :
    laneOfOld e p bin perm positive first q v (.inl ⟨z,(p.layout.bandOrder (label p.layout bin perm m) z.val b k).val⟩) =
      .inl ⟨oldBandWire e p bin perm positive first q v z b,
        Fin.cast (oldBandWire_width e p bin perm positive first q v z b).symm k⟩ := by
  let E := p.layout.bandIndex (label p.layout bin perm m) z.val
  let g (u : Σ b : Band D, Fin ((layout p.layout bin perm m).width (z.val,b))) :
      InputLane (G e p bin perm positive first q) (.inl v) :=
    .inl ⟨oldBandWire e p bin perm positive first q v z u.1,
      Fin.cast (oldBandWire_width e p bin perm positive first q v z u.1).symm u.2⟩
  exact congrArg g (E.symm_apply_apply ⟨b,k⟩)

/-- The physical reconstruction map between flattened incidence words. -/
noncomputable def layerRead : Fin (incoming p.layout v) → Fin (incoming (G e p bin perm positive first q) (.inl v)) :=
  (sourceOrder (G e p bin perm positive first q) nextID portID (.inl v)) ∘
    (laneOfOld e p bin perm positive first q v) ∘ (sourceOrder p.layout oldID portID v).symm

/-- The whole compressed interval table of a retained site. -/
noncomputable def layerCuts : List Slice :=
  List.ofFn fun i : Fin (Fintype.card (LayerRow p v)) =>
    layerSlice e p bin perm binName positive first q v oldID nextID portID ((Fintype.equivFin _).symm i)

/-- Every actual old-site row occurs in this table, and all table rows come from such a physical interval. -/
theorem mem_layerCuts {x : Slice} :
    x ∈ layerCuts e p bin perm binName positive first q v oldID nextID portID ↔
      ∃ r, x = layerSlice e p bin perm binName positive first q v oldID nextID portID r := by
  simp only [layerCuts,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨r,rfl⟩
    exact ⟨Fintype.equivFin _ r,by simp⟩

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedFields
section
/-! # Address and directory tags on frozen site-local packet words

The public site history marks precisely the fields to be relocated. A final
pass adds the site's absolute bit offset or its merged one-copy directory
offset to those words. Other scalar fields are copied verbatim. The tag order
is fixed by the sparse record schema, including all routes in a profile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse BankPacket Word

/-- Whether a stored public word is copied, shifted in the local bit bank, or
shifted in the merged one-copy box directory. -/
inductive Kind where | plain | bitAddress | boxID
  deriving DecidableEq

/-- Execute the relocation designated for one stored word. -/
def Kind.move (offset boxOffset : ℕ) : Kind → ℕ → ℕ
  | .plain,n => n
  | .bitAddress,n => offset+n
  | .boxID,n => boxOffset+n

private def plain (xs : List ℕ) := xs.map (fun n => (Kind.plain,n))

private def port (p : Port) : List (Kind × ℕ) :=
  [(.bitAddress,p.base),(.plain,p.copyStride),(.plain,p.laneStride)]

private def route (r : Route) : List (Kind × ℕ) := plain [r.term,r.lanes] ++ port r.original ++ port r.compact

/-- Annotate the actual packet fields of one frozen local row. -/
def marked : Record → List (Kind × ℕ)
  | .zero n w p => plain [0,n,w] ++ port p
  | .equal n w p q => plain [1,n,w] ++ port p ++ port q
  | .box i b n d => [(.plain,2),(.boxID,i),(.bitAddress,b),(.plain,n),(.plain,d)]
  | .profile n s w h rs => plain [3,n] ++ port s ++ plain [w] ++ plain (h.length :: h) ++
      ((.plain,rs.length) :: rs.flatMap route)

private theorem plain_move (off id : ℕ) (xs : List ℕ) :
    (plain xs).map (fun w => w.1.move off id w.2) = xs := by
  simp [plain,List.map_map,Function.comp_def,Kind.move]

private theorem route_move (off id : ℕ) (r : Route) :
    (route r).map (fun w => w.1.move off id w.2) = Packet.route (r.shift off) := rfl

/-- The final address pass writes the exact canonical words of the relocated row. -/
theorem marked_move (off id : ℕ) (r : Record) :
    (marked r).map (fun w => w.1.move off id w.2) = Packet.record ((r.shift off).rebaseBox id) := by
  cases r with
  | zero | equal | box => rfl
  | profile n s w h rs =>
    simp only [marked,Record.shift,Record.rebaseBox,Packet.record,Packet.fieldList,Packet.vector,
      List.map_append,List.map_cons,plain_move,List.map_flatMap,List.flatMap_map,List.length_map]
    congr 2

/-- All stored site blocks carry their own relocation information, independent of which
final cell receives the site. -/
def Site.markedWords (s : Site) := s.rows.flatMap marked

/-- Applying the scalar relocator to the flattened history gives precisely the body's
actual tagged packet payload, in its stable observation order. -/
theorem Site.markedWords_move (s : Site) (off id : ℕ) :
    s.markedWords.map (fun w => w.1.move off id w.2) = (s.placedRows off id).flatMap Packet.record := by
  simp only [Site.markedWords,Site.placedRows,List.map_flatMap,List.flatMap_map]
  apply List.flatMap_congr
  intro r _
  exact marked_move off id r

/-- Growing the retained history preserves all prior marked words and appends only
the concrete new interval descriptors. -/
theorem Site.markedWords_retain (s : Site) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).markedWords = s.markedWords ++ cuts.flatMap (marked ∘ Slice.record s) := by
  simp only [Site.markedWords,Site.retain_rows,List.flatMap_append,List.flatMap_map,Function.comp_def]

/-- Number of frozen public words added by an interval layer. -/
theorem Site.markedWords_growth (s : Site) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).markedWords.length = s.markedWords.length + 9*cuts.length := by
  rw [s.markedWords_retain,List.length_append,List.length_flatMap]
  change _ + (cuts.map (fun _ => 9)).sum = _
  simp [Nat.mul_comm]

variable {I : Type*}

private def rawCode (xs : List (WidthExpr I)) := xs.map (fun v => (Kind.plain,v))

private def portCode (p : PortCode I) : List (Kind × WidthExpr I) :=
  [(.bitAddress,p.base),(.plain,p.copyStride),(.plain,p.laneStride)]

private def routeCode (r : RouteCode I) : List (Kind × WidthExpr I) :=
  rawCode [r.term,r.lanes] ++ portCode r.original ++ portCode r.compact

/-- Tags and expressions emitted by the same circuit that creates a seed packet. -/
def markedCode : RecordCode I → List (Kind × WidthExpr I)
  | .zero n w p => rawCode [.const 0,n,w] ++ portCode p
  | .equal n w s t => rawCode [.const 1,n,w] ++ portCode s ++ portCode t
  | .box i b n d => [(.plain,.const 2),(.boxID,i),(.bitAddress,b),(.plain,n),(.plain,d)]
  | .profile n s w h rs => rawCode [.const 3,n] ++ portCode s ++ rawCode [w] ++
      rawCode (.const h.length :: h) ++ ((.plain,.const rs.length) :: rs.flatMap routeCode)

/-- The compiled seed packet's plain numeric operands are exactly the projection of
the frozen, tagged program. -/
theorem markedCode_words (r : RecordCode I) : (markedCode r).map Prod.snd = r.words := by
  cases r with
  | zero | equal | box => rfl
  | profile n s w h rs =>
    simp only [markedCode,RecordCode.words,rawCode,List.map_append,List.map_map,Function.comp_def,
      List.map_cons,List.map_nil,List.map_flatMap]
    congr 2
    simp

/-- Evaluating the annotated program produces exactly the tags of the real local record.
Thus a previously generated seed site can later be retained without reparsing a private box. -/
theorem markedCode_eval (r : RecordCode I) (x : I → ℕ) :
    (markedCode r).map (fun w => (w.1,w.2.eval x)) = marked (r.read x) := by
  cases r with
  | zero | equal | box => rfl
  | profile n s w h rs =>
    simp only [markedCode,RecordCode.read,marked,plain,rawCode,List.map_append,List.map_map,
      List.map_cons,List.map_nil,List.map_flatMap,List.flatMap_map,List.length_map,Function.comp_def,WidthExpr.eval]
    congr 2

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWordCircuit
section
/-! # Batched final relocation of frozen public site words

The two tag bits select the site's bit prefix, its merged box ordinal, or zero.
One checked binary addition writes the final ABI word. Stable named-site lookups
supply both prefixes even when many stored rows belong to the same moved site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Word ParseBatchSort VPVNP.VerifierNetwork PackedHistogram
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

/-- Fixed binary tag representation for a frozen site word. -/
def Kind.flag (k : Kind) (bit : Bool) : Bool :=
  match k, bit with
  | .bitAddress,false | .boxID,true => true
  | _,_ => false

/-- The three word inputs followed by the two relocation flags. -/
abbrev RelocInput (w : ℕ) := (Fin 3 × Fin w) ⊕ Bool

private def pick {w : ℕ} (j : Fin w ⊕ Fin w) : Expr (RelocInput w) :=
  match j with
  | .inl i => .input (.inl (0,i))
  | .inr i => mux (.input (.inr false)) (.input (.inl (1,i)))
      (mux (.input (.inr true)) (.input (.inl (2,i))) (.const false))

/-- Local relocation circuit, without any inspection of the original one-copy tables. -/
noncomputable def relocFrame (w : ℕ) : Frame (RelocInput w) (Fin w) :=
  let flags := (Frame.initial (id : RelocInput w → _)).step pick
  let words := flags.select (fun i : Bool × Fin w => if i.1 then .inr i.2 else .inl i.2)
  (WidthExpr.frame w (.binary .add (.field false) (.field true))).subst words

private theorem zero_value {w : ℕ} : value (fun _ : Fin w => false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simpa only [value,Bool.toNat_false,zero_mul,zero_add] using ih

/-- Execution returns the designated relocated word and respects leading zeroes. -/
theorem relocFrame_value (w : ℕ) (x : RelocInput w → Bool) (k : Kind) (tag : ∀ b, x (.inr b) = k.flag b)
    (fit : k.move (value (fun j => x (.inl (1,j)))) (value (fun j => x (.inl (2,j))))
      (value (fun j => x (.inl (0,j)))) < 2^w) :
    value ((relocFrame w).eval x) =
      k.move (value (fun j => x (.inl (1,j)))) (value (fun j => x (.inl (2,j))))
        (value (fun j => x (.inl (0,j)))) := by
  let initial := (Frame.initial (id : RelocInput w → _)).step pick
  let words := initial.select (fun i : Bool × Fin w => if i.1 then .inr i.2 else .inl i.2)
  let a (b : Bool) := value (fun j => words.eval x (b,j))
  let expr : WidthExpr Bool := .binary .add (.field false) (.field true)
  have hd : a true + a false = k.move (value (fun j => x (.inl (1,j)))) (value (fun j => x (.inl (2,j))))
        (value (fun j => x (.inl (0,j)))) := by
    cases k <;> simp [a,words,initial,pick,StatementCircuit.Expr.eval,mux_eval,tag,Kind.flag,Kind.move,zero_value]
  have hfits : expr.Fits w a := ⟨value_lt _,value_lt _,by change a false + a true < 2^w; rw [Nat.add_comm,hd]; exact fit⟩
  have hw : (relocFrame w).eval x = (expr.frame w).eval (words.eval x) :=
    funext fun i => Frame.subst_eval _ _ _ _
  rw [hw, expr.frame_value w _ hfits]
  exact (Nat.add_comm _ _).trans hd

/-- Relocating one word costs a quadratic number of elementary gates. -/
theorem relocFrame_size (w : ℕ) : (relocFrame w).size ≤ 400*(w+1)^2 := by
  let flags := (Frame.initial (id : RelocInput w → _)).step pick
  have hp (j : Fin w ⊕ Fin w) : (pick j).size ≤ 20 := by
    cases j <;> simp [pick,mux,StatementCircuit.Expr.size]
  have hs := Frame.step_size_le (Frame.initial (id : RelocInput w → _)) pick 20 hp
  have ha := (WidthExpr.binary .add (.field false) (.field true)).frame_size w
  simp only [Frame.initial_size,Fintype.card_sum,Fintype.card_fin,zero_add] at hs
  simp only [WidthExpr.nodes] at ha
  simp only [relocFrame,Frame.subst_size,Frame.select_size]
  nlinarith

/-- Read both true site prefixes, relocate each marked word and preserve its row position.
The two lookup circuits and the local arithmetic have explicit finite gate counts. -/
theorem exists_relocatedWords {S Q σ : Type*} [Fintype S] [Fintype Q] [Fintype σ] {k w : ℕ}
    (index : S ↪ Fin (2^k)) (owner : Q → Fin k → σ) (payload : Q → Fin w → σ) (tag : Q → Bool → σ)
    (siteOffset boxOffset : S → Fin w → σ) :
    let lookup := fun (offset : S → Fin w → σ) =>
      PackedLookup.lookup (layout S Q) index (fun s i => .input (offset s i)) (fun q j => .input (owner q j))
    ∃ f : Frame σ (Q × Fin w),
      f.size ≤ (lookup siteOffset).size + (lookup boxOffset).size + 1 + Fintype.card Q*(400*(w+1)^2) ∧
      ∀ (x : σ → Bool) (q : Q) (s : S) (kind : Kind),
        value (x ∘ owner q) = (index s).val → (∀ b, x (tag q b) = kind.flag b) →
        let moved := kind.move (value (x ∘ siteOffset s)) (value (x ∘ boxOffset s)) (value (x ∘ payload q))
        moved < 2^w → value (fun j => f.eval x (q,j)) = moved := by
  intro lookup
  let both := Crossing.parallelFrame (lookup siteOffset) (lookup boxOffset)
  let pins (q : Q) : RelocInput w → σ ⊕ ((Q × Fin w) ⊕ (Q × Fin w))
    | .inl (f,i) => ![Sum.inl (payload q i),Sum.inr (.inl (q,i)),Sum.inr (.inr (q,i))] f
    | .inr b => .inl (tag q b)
  let one (q : Q) := (relocFrame w).subst (Frame.initial (pins q))
  obtain ⟨joint,hj,he⟩ := Crossing.exists_parallelFrames one
  let result := (joint.select fun i : Q × Fin w => ⟨i.1,i.2⟩).subst both.withInput
  refine ⟨result,?_,?_⟩
  · have hl (q : Q) : (one q).size ≤ 400*(w+1)^2 := by simpa [one] using relocFrame_size w
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun q _ => hl q)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at hsum
    simp only [result,Frame.subst_size,Frame.select_size,Frame.withInput_size,both,Crossing.parallelFrame_size]
    omega
  · intro x q s kind howner htag moved hfit
    let z := (Frame.initial (pins q)).eval (both.withInput.eval x)
    have hv (offset : S → Fin w → σ) : value (fun j => (lookup offset).eval x (q,j)) = value (x ∘ offset s) :=
      PackedLookup.lookup_value _ _ _ _ _ _ _ howner
    have hs : value (fun j => z (.inl (1,j))) = value (x ∘ siteOffset s) := by
      simpa [z,pins,both] using hv siteOffset
    have hb : value (fun j => z (.inl (2,j))) = value (x ∘ boxOffset s) := by
      simpa [z,pins,both] using hv boxOffset
    have hp : value (fun j => z (.inl (0,j))) = value (x ∘ payload q) := by simp [z,pins,Function.comp_def]
    have ht (b : Bool) : z (.inr b) = kind.flag b := by simpa [z,pins] using htag b
    have hfit' : kind.move (value (fun j => z (.inl (1,j)))) (value (fun j => z (.inl (2,j))))
      (value (fun j => z (.inl (0,j)))) < 2^w := by rwa [hs,hb,hp]
    have out : (fun j => result.eval x (q,j)) = (relocFrame w).eval z := by
      funext j
      simp [result,he,one,z]
    rw [out,relocFrame_value w z kind ht hfit',hs,hb,hp]

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedPlacement
section
/-! # Guard and observation semantics of final site relocation

The final directory points each reachable box reference into the common
one-copy list and adds the site's physical bit offset to each record. A
table whose factor wires are relative to its box keeps the same observation
at the new address. Both the guard and every accepted observation are
transported on arbitrary physical banks, before taking the private sum.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse
open scoped Classical

/-- Records for one site in the cell packet, with its original box table represented by a subinterval. -/
def Site.placedDirectory (s : Site) (merged : List (List Factor)) (off base : ℕ) : Directory :=
  ⟨merged,s.placedRows off base,[]⟩

/-- The observations accepted by the site's physical records before the cell combines count reports. -/
noncomputable def Site.placedObserve (s : Site) (merged : List (List Factor)) (off base : ℕ) (bank : ℕ → Bool) :
    Option (List (Bool × Option ℕ)) :=
  let d := s.placedDirectory merged off base
  if ∀ r ∈ d.records, r.Valid d.boxes bank then d.observations bank else none

private def shifted (s : Site) (off : ℕ) : Directory := ⟨s.boxes,s.rows.map (Record.shift · off),[]⟩

private theorem placed_eq (s : Site) (merged : List (List Factor)) (off base : ℕ) :
    s.placedDirectory merged off base = (shifted s off).rebaseBoxes merged base := by
  simp [Site.placedDirectory,Site.placedRows,shifted,Directory.rebaseBoxes,List.map_map,Function.comp_def]

private theorem shifted_refs (s : Site) (off : ℕ) (fit : ∀ r ∈ s.rows, r.BoxRefFits s.boxes.length) :
    ∀ r ∈ (shifted s off).records, r.BoxRefFits (shifted s off).boxes.length := by
  intro r hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  have ok := fit t ht
  cases t <;> exact ok

/-- Physical guards are exactly the old record checks on the subbank at the given offset. -/
theorem Site.placed_valid (s : Site) (merged : List (List Factor)) (off base : ℕ)
    (fit : ∀ r ∈ s.rows, r.BoxRefFits s.boxes.length) (span : base+s.boxes.length ≤ merged.length) (bank : ℕ → Bool) :
    (∀ r ∈ s.placedRows off base, r.Valid merged bank) ↔ ∀ r ∈ s.rows, r.Valid s.boxes (fun j => bank (off+j)) := by
  have hr := Directory.records_valid_rebaseBoxes (shifted s off) merged base bank (shifted_refs s off fit) span
  rw [←placed_eq] at hr
  exact hr.trans (by simp only [shifted,List.forall_mem_map,Record.valid_shift])

private def atOffset (off : ℕ) (o : Occurrence) : Occurrence := {o with offset := off+o.offset}

private theorem shifted_occurrences (s : Site) (off : ℕ) :
    (shifted s off).occurrences = s.directory.occurrences.map (atOffset off) := by
  simp only [shifted,Site.directory,Directory.occurrences,List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro r _
  cases r with
  | box id base copies stride =>
    simp only [Record.shift,List.map_flatMap,List.map_map,Function.comp_def,atOffset,Nat.add_assoc]
  | _ => rfl

private theorem placed_occurrences (s : Site) (merged : List (List Factor)) (off base : ℕ)
    (fit : ∀ r ∈ s.rows, r.BoxRefFits s.boxes.length)
    (get : ∀ i < s.boxes.length, merged.getD (base+i) [] = s.boxes.getD i []) :
    (s.placedDirectory merged off base).occurrences = s.directory.occurrences.map (atOffset off) := by
  rw [placed_eq,←Directory.blocks_visits,Directory.blocks_rebaseBoxes_of_getD _ _ _ (shifted_refs s off fit) get,
    Directory.blocks_visits,shifted_occurrences]

/-- Every reachable immutable factor is evaluated on its original relative wire list.
Unreferenced boxes need no shift condition. -/
theorem Site.placed_observations (s : Site) (merged : List (List Factor)) (off base : ℕ)
    (fit : ∀ r ∈ s.rows, r.BoxRefFits s.boxes.length)
    (get : ∀ i < s.boxes.length, merged.getD (base+i) [] = s.boxes.getD i [])
    (fixed : ∀ o ∈ s.directory.occurrences, o.factor.shift off = o.factor) (bank : ℕ → Bool) :
    (s.placedDirectory merged off base).observations bank = s.directory.observations (fun j => bank (off+j)) := by
  unfold Directory.observations
  rw [placed_occurrences s merged off base fit get,List.mapM_map]
  have go (xs : List Occurrence) (h : ∀ o ∈ xs, o.factor.shift off = o.factor) :
      xs.mapM (fun o => o.factor.observe bank (off+o.offset) o.copy) =
      xs.mapM (fun o => o.factor.observe (fun j => bank (off+j)) o.offset o.copy) := by
    induction xs with
    | nil => rfl
    | cons o xs ih =>
      have hr := o.factor.observe_shift off o.offset o.copy bank
      rw [h o List.mem_cons_self] at hr
      simp only [List.mapM_cons,hr,ih (fun x hx => h x (List.mem_cons_of_mem o hx))]
      rfl
  exact go _ fixed

/-- Final relocation preserves rejection, signs, gadget IDs, and their order for every bank. -/
theorem Site.placed_observe (s : Site) (merged : List (List Factor)) (off base : ℕ)
    (fit : ∀ r ∈ s.rows, r.BoxRefFits s.boxes.length) (span : base+s.boxes.length ≤ merged.length)
    (get : ∀ i < s.boxes.length, merged.getD (base+i) [] = s.boxes.getD i [])
    (fixed : ∀ o ∈ s.directory.occurrences, o.factor.shift off = o.factor) (bank : ℕ → Bool) :
    s.placedObserve merged off base bank = s.observe (fun j => bank (off+j)) := by
  unfold Site.placedObserve Site.observe
  have guards := s.placed_valid merged off base fit span bank
  change (∀ r ∈ (s.placedDirectory merged off base).records, r.Valid (s.placedDirectory merged off base).boxes bank) ↔ _ at guards
  simp only [guards,s.placed_observations merged off base fit get fixed bank]

/-- If the site's finite physical extent contains its own work and input words, summing
the placed observations over its private work gives its intrinsic table value. -/
theorem Site.placed_value {R : Type*} [AddCommMonoid R] (s : Site) (locality : s.Local)
    (merged : List (List Factor)) (off base : ℕ) (fit : ∀ r ∈ s.rows, r.BoxRefFits s.boxes.length)
    (span : base+s.boxes.length ≤ merged.length) (get : ∀ i < s.boxes.length, merged.getD (base+i) [] = s.boxes.getD i [])
    (fixed : ∀ o ∈ s.directory.occurrences, o.factor.shift off = o.factor) (weight : List (Bool × Option ℕ) → R)
    (input : Fin s.incoming → Bool) (bank : (Fin s.work → Bool) → ℕ → Bool)
    (extent : ∀ work j, j < s.size → bank work (off+j) = bits work input j) :
    (∑ work, (s.placedObserve merged off base (bank work)).elim 0 weight) = s.value weight input := by
  unfold Site.value
  apply Finset.sum_congr rfl
  intro work _
  rw [s.placed_observe merged off base fit span get fixed]
  exact congrArg (Option.elim · 0 weight) (locality _ _ (extent work))

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteSewnFieldRuns
section
/-! # Consecutive zero and equality intervals for exterior port sewing

A partial map of old lanes to new source lanes determines a zero clamp or
an equality at every old bit. A maximal consecutive interval with constant
translation uses a single sparse record, including a contiguous interval
of unoccupied lanes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open scoped Classical

/-- One interval of the old incidence word, either copied with unit stride
from a new public interval or pinned to zero throughout. -/
structure Interval where
  /-- First occupied lane in the predecessor word. -/
  oldStart : ℕ
  /-- Number of consecutive old lanes represented by this descriptor. -/
  width : ℕ
  /-- First new source lane, or a zero clamp for this entire interval. -/
  source : Option ℕ

/-- The interval descriptions really cover the complete partial input map. -/
structure Covers {old next : ℕ} (runs : List Interval) (read : Fin old → Option (Fin next)) : Prop where
  oldFit : ∀ p ∈ runs, p.oldStart+p.width ≤ old
  newFit : ∀ p ∈ runs, ∀ j, p.source = some j → j+p.width ≤ next
  agrees : ∀ p ∈ runs, ∀ i < p.width, ∀ k : Fin old, k.val = p.oldStart+i →
    (read k).map Fin.val = p.source.map (·+i)
  covers : ∀ k : Fin old, ∃ p ∈ runs, ∃ i < p.width, k.val = p.oldStart+i

private def start {α : Type*} [DecidableEq α] (label : ℕ → α) : ℕ → ℕ
  | 0 => 0
  | j+1 => if label (j+1) = label j then start label j else j+1

private theorem start_le {α : Type*} [DecidableEq α] (label : ℕ → α) (k : ℕ) : start label k ≤ k := by
  induction k with
  | zero => rfl
  | succ k ih => unfold start; split <;> omega

private theorem start_mono {α : Type*} [DecidableEq α] (label : ℕ → α) : Monotone (start label) := by
  apply monotone_nat_of_le_succ
  intro k
  have h := start_le label k
  rw [start]
  split <;> omega

private theorem start_idem {α : Type*} [DecidableEq α] (label : ℕ → α) (k : ℕ) :
    start label (start label k) = start label k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases h : label (k+1) = label k
    · simpa only [start,h,ite_true] using ih
    · simp only [start,h,ite_false]

private theorem label_start {α : Type*} [DecidableEq α] (label : ℕ → α) (k : ℕ) :
    label k = label (start label k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases h : label (k+1) = label k
    · simpa only [start,h,ite_true] using ih
    · simp only [start,h,ite_false]

private def slope {old next : ℕ} (read : Fin old → Option (Fin next)) (k : ℕ) : Option ℤ :=
  if h : k < old then (read ⟨k,h⟩).map (fun j => (j.val : ℤ)-k) else none

private def runStart {old next : ℕ} (read : Fin old → Option (Fin next)) (k : Fin old) : Fin old :=
  ⟨start (slope read) k.val,(start_le _ k.val).trans_lt k.isLt⟩

private def interval {old next : ℕ} (read : Fin old → Option (Fin next)) (k : Fin old) : Interval :=
  ⟨(runStart read k).val,k.val+1-(runStart read k).val,(read (runStart read k)).map Fin.val⟩

/-- Exactly the final lane of each maximal consecutive constant translation
contributes a row, in increasing order of that lane. Zero-clamped runs have a single absent translation. -/
noncomputable def intervals {old next : ℕ} (read : Fin old → Option (Fin next)) : List Interval :=
  ((Finset.univ.filter (fun k : Fin old => ∀ j : Fin old, runStart read j = runStart read k → j ≤ k)).sort).map
    (interval read)

private theorem interval_agrees {old next : ℕ} (read : Fin old → Option (Fin next)) (last : Fin old)
    (i : ℕ) (hi : i < (interval read last).width) (k : Fin old) (hk : k.val = (interval read last).oldStart+i) :
    (read k).map Fin.val = (interval read last).source.map (·+i) := by
  let l := runStart read last
  have hl : l.val ≤ last.val := start_le _ _
  change i < last.val+1-l.val at hi
  change k.val = l.val+i at hk
  have hkey : start (slope read) k.val = l.val := by
    apply le_antisymm
    · exact start_mono (slope read) (by omega : k.val ≤ last.val)
    · calc
        l.val = start (slope read) l.val := (start_idem (slope read) last.val).symm
        _ ≤ start (slope read) k.val := start_mono (slope read) (by omega : l.val ≤ k.val)
  have lab := label_start (slope read) k.val
  rw [hkey] at lab
  simp only [slope,k.isLt,l.isLt,dite_true,Fin.eta] at lab
  change (read k).map Fin.val = ((read l).map Fin.val).map (·+i)
  cases ha : read k <;> cases hb : read l <;> simp_all [Option.map_some,Option.map_none]
  omega

/-- The maximal intervals are a complete in-bounds cover of the actual
partial lane map, for all widths including zero. -/
theorem intervals_cover {old next : ℕ} (read : Fin old → Option (Fin next)) : Covers (intervals read) read := by
  have getLast (p : Interval) (hp : p ∈ intervals read) : ∃ j : Fin old, interval read j = p := by
    obtain ⟨j,_,hj⟩ := List.mem_map.mp hp
    exact ⟨j,hj⟩
  constructor
  · intro p hp
    obtain ⟨j,rfl⟩ := getLast p hp
    have h := start_le (slope read) j.val
    have hb := j.isLt
    simp only [interval,runStart]
    omega
  · intro p hp z hz
    obtain ⟨j,rfl⟩ := getLast p hp
    let l := runStart read j
    have hl : l.val ≤ j.val := start_le _ _
    have q := interval_agrees read j (j.val-l.val) (by change j.val-l.val < j.val+1-l.val; omega)
      j (by change j.val=l.val+(j.val-l.val); omega)
    rw [hz] at q
    cases hj : read j with
    | none => simp [hj] at q
    | some a =>
      simp [hj] at q
      have ha := a.isLt
      change z+(j.val+1-l.val) ≤ next
      omega
  · intro p hp
    obtain ⟨j,rfl⟩ := getLast p hp
    exact interval_agrees read j
  · intro k
    let members := Finset.univ.filter (fun j : Fin old => runStart read j = runStart read k)
    have hk : k ∈ members := by simp [members]
    let last := members.max' ⟨k,hk⟩
    have same : runStart read last = runStart read k := (Finset.mem_filter.mp (members.max'_mem ⟨k,hk⟩)).2
    have lastMem : interval read last ∈ intervals read := by
      apply List.mem_map.mpr
      refine ⟨last,(Finset.mem_sort _).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩),rfl⟩
      intro j hj
      exact members.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj.trans same⟩)
    have hk' : k.val ≤ last.val := members.le_max' k hk
    have hl : (runStart read last).val ≤ k.val := same ▸ start_le (slope read) k.val
    refine ⟨interval read last,lastMem,k.val-(runStart read last).val,?_,?_⟩
    · change k.val-(runStart read last).val < last.val+1-(runStart read last).val
      omega
    · exact (Nat.add_sub_of_le hl).symm

end Packing.SewnField

end BorderVNP
end Computability
end OAI
end
