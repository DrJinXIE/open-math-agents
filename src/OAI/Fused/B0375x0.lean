-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0360
import OAI.Fused.B0349x0
import OAI.Fused.B0338
import OAI.Fused.B0194x2
import OAI.Fused.B0225x0
import OAI.Fused.B0326
import OAI.Fused.B0364
import OAI.Fused.B0342x0

-- SOURCE OAI.Computability.BorderVNP.PackedBottomBoxLocality
section
/-! # Locality of the original repeated grid boxes

The public records access the private copy slabs and the following cable words.
Inside each immutable box, the original tests, selected-bit reports, relocation
checks and padding tests read relative lanes within the very same copy.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomRepeat

open Crossing Inherited CellSparse
open scoped Classical

variable {D qe qa : ℕ} {A : Type} [Fintype A] {width : A → ℕ}
variable (N : Network D A width) (edges : N.Edge ↪ Fin qe) (ports : A ↪ Fin qa) (v : N.Site)

private theorem rowEnd (r : Row N v) :
    oneStart N edges ports v r + rowWidth N v r ≤ incoming N v := by
  cases r with
  | inl z => exact wireEnd_le N edges ports v z
  | inr z => exact portEnd_le N edges ports v z

private theorem wideEnd (copies : ℕ) (r : Row N v) :
    wideStart N edges ports v copies r + copies * rowWidth N v r ≤ incoming (wide N copies) v := by
  cases r with
  | inl z => exact wireEnd_le (wide N copies) edges ports v z
  | inr z => exact portEnd_le (wide N copies) edges ports v z

private theorem copyBit_lt {copies stride i k : ℕ} (hi : i < copies) (hk : k < stride) :
    i*stride+k < copies*stride := by
  have h := Nat.mul_le_mul_right stride hi
  rw [Nat.succ_mul] at h
  omega

private theorem mapM_same {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ a ∈ xs, f a = g a) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.mapM_cons,h a List.mem_cons_self,ih fun b hb => h b (.tail _ hb)]

/-- Both sides of every strided incidence equality, and the complete ordered
list of observations from the repeated box, depend only on this site's bank. -/
theorem bornWith_local (copies capFine stride : ℕ) (box : List Factor)
    (fits : capFine + incoming N v ≤ stride) (localReads : ∀ f ∈ box, FactorWithin stride f) :
    (bornWith N edges ports v copies capFine stride box).Local := by
  let s := bornWith N edges ports v copies capFine stride box
  intro x y h
  have same (k) (hk : k < copies*stride+incoming (wide N copies) v) := h k hk
  have tiesEq : (∀ r ∈ s.rows,r.Valid s.boxes x) ↔ ∀ r ∈ s.rows,r.Valid s.boxes y := by
    have pass (b : ℕ → Bool) := (bornWith_rows_valid N edges ports v copies capFine stride box b).trans
      (ties_valid N edges ports v copies capFine stride [box] b)
    apply (pass x).trans
    apply Iff.trans _ (pass y).symm
    apply forall_congr'; intro r
    apply forall_congr'; intro i
    apply forall_congr'; intro k
    have he := rowEnd N edges ports v r
    have ha := copyBit_lt i.isLt (show capFine+oneStart N edges ports v r+k.val < stride by omega)
    have hw := wideEnd N edges ports v copies r
    have hb := copyBit_lt i.isLt k.isLt
    rw [same (i.val*stride+capFine+oneStart N edges ports v r+k.val) (by omega),
      same (copies*stride+wideStart N edges ports v copies r+i.val*rowWidth N v r+k.val) (by omega)]
  have obsEq : s.directory.observations x = s.directory.observations y := by
    unfold Directory.observations
    apply mapM_same
    intro occ ho
    rw [bornWith_occurrences] at ho
    obtain ⟨i,hi,hocc⟩ := List.mem_flatMap.mp ho
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hocc
    apply factor_agrees stride f (localReads f hf)
    intro k hk
    exact same _ ((copyBit_lt (List.mem_range.mp hi) hk).trans_le (Nat.le_add_right _ _))
  change s.observe x = s.observe y
  rw [Site.observe,Site.observe]
  by_cases hx : ∀ r ∈ s.rows,r.Valid s.boxes x
  · rw [ite_eq_left hx,ite_eq_left (tiesEq.mp hx),obsEq]
  · rw [ite_eq_right hx,ite_eq_right (mt tiesEq.mpr hx)]

/-- Relative reads below a smaller stride remain inside any containing stride. -/
theorem FactorWithin.mono {n m : ℕ} {f : Factor} (h : FactorWithin n f) (le : n ≤ m) :
    FactorWithin m f := by
  cases f with
  | truth | sign | gadget => exact fun k hk => (h k hk).trans_le le
  | unary => exact h.elim

end Packing.BottomRepeat

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports BottomRepeat Inherited
open scoped Classical

private theorem compare_within {n wire rel : ℕ} (hw : wire < n) (hr : rel < n) :
    FactorWithin n (compareUse wire rel) := by
  simp [FactorWithin,compareUse,hw,hr]

private theorem zero_within {n addr : ℕ} (h : addr < n) : FactorWithin n (GridPadding.zeroFactor addr) := by
  simp [FactorWithin,GridPadding.zeroFactor,h]

private theorem stage_within (n next : ℕ) (fs : List Factor) (room : next+count fs ≤ n)
    (fits : ∀ f ∈ fs, match f with | .unary wire _ => wire < n | _ => FactorWithin n f) :
    ∀ f ∈ stage next fs, FactorWithin n f := by
  induction fs generalizing next with
  | nil => simp [stage]
  | cons f fs ih =>
    obtain ⟨hhead,htail⟩ := List.forall_mem_cons.mp fits
    cases f with
    | unary wire tag =>
      simp only [count] at room
      exact List.forall_mem_cons.mpr ⟨compare_within hhead (by omega),ih _ (by omega) htail⟩
    | truth | sign | gadget =>
      exact List.forall_mem_cons.mpr ⟨hhead,ih _ room htail⟩

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)
variable (capFine capReport : ℕ)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "fs" => GridBoxes.factors N cell v siteID edgeID portID rules
local notation "sz" => bottomStride (capFine+incoming G v) capReport
local notation "box" => stored N cell position pack width owner lane aligned siteID edgeID portID channelID
  groupID v rules capFine capReport

/-- The relocation and zero-padding checks alone use only the fine storage
and grouped inputs. A scalar bottom box can use this bound with no report slab. -/
theorem wiring_within (hf : GridBoxes.stride N cell v ≤ capFine) :
    ∀ f ∈ wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine,
      FactorWithin (capFine+incoming G v) f := by
  simp only [wiring,List.forall_mem_append]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro f h
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp h
    have hk := (publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v k).isLt
    apply compare_within
    · exact (Nat.add_lt_add_left k.isLt _).trans_le (hf.trans (Nat.le_add_right _ _))
    · omega
  · intro f h
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    have hlt := List.mem_range.mp hk
    apply zero_within
    omega
  · intro f h
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp h
    apply zero_within
    unfold channelAddress
    have hlt := (sourceOrder G channelID groupID v (.inl ⟨l.1,l.2⟩)).isLt
    omega

/-- Every actual immutable factor, including padding at privately unused
cable lanes, is relative and reads below the declared copy stride. -/
theorem stored_within (hf : GridBoxes.stride N cell v ≤ capFine) (hr : count fs ≤ capReport) :
    ∀ f ∈ box, FactorWithin sz f := by
  simp only [stored,List.forall_mem_append]
  have hspan : GridBoxes.stride N cell v ≤ sz := hf.trans (by unfold bottomStride; omega)
  refine ⟨⟨stage_within _ _ _ (by unfold bottomStride; omega) ?_,?_⟩,?_⟩
  · intro f h
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
    cases hru : rules u with
    | truth t =>
      change ∀ k ∈ List.ofFn (fun i => (GridBoxes.lane N cell v edgeID portID u
        ((Fintype.equivFin _).symm i)).val), k < sz
      intro k hk
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hk
      exact Fin.isLt _ |>.trans_le hspan
    | unary k tag => exact (GridBoxes.lane N cell v edgeID portID u k).isLt.trans_le hspan
  · intro f h
    exact (wiring_within N cell position pack width owner lane aligned edgeID portID channelID groupID
      v capFine hf f h).mono (Nat.le_add_right _ _)
  · intro f h
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    have hlt := List.mem_range.mp hk
    apply zero_within
    unfold bottomStride
    omega

/-- The full program at a real routed bottom cell is an intrinsic local site
for every copy multiplicity, including an empty bundle. -/
theorem born_local (copies : ℕ) (hf : GridBoxes.stride N cell v ≤ capFine) (hr : count fs ≤ capReport) :
    (born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
      copies capFine capReport).Local :=
  bornWith_local G channelID groupID v copies capFine sz box (Nat.le_add_right _ _) <|
    stored_within N cell position pack width owner lane aligned siteID edgeID portID channelID groupID
      v rules capFine capReport hf hr

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomBoxCharges
section
/-! # The size of the complete original private grid box

Each fine site contributes one original factor. Relocation, zero padding and
report staging occupy linear space in the reserved copy slab. The one-copy
private packet is serialized only once. The visit count multiplies by the
number of actual copies.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomRepeat

open Crossing Inherited CellSparse
open scoped Classical

variable {D qe qa : ℕ} {A : Type} [Fintype A] {width : A → ℕ}
variable (N : Network D A width) (edges : N.Edge ↪ Fin qe) (ports : A ↪ Fin qa) (v : N.Site)
variable (copies capFine stride : ℕ) (box : List Factor)
local notation "s" => bornWith N edges ports v copies capFine stride box

/-- Only the public box reference creates a factor-sweep block. -/
theorem bornWith_blocks : (s).directory.blocks = [⟨0,copies,stride,box⟩] := by
  simp only [Site.directory,Site.rows,bornWith,List.reverse_singleton,List.flatten_cons,List.flatten_nil,
    List.append_nil,List.singleton_append,Directory.blocks,List.filterMap_cons,List.getD_eq_getElem?_getD,
    List.getElem?_cons_zero,Option.getD_some]
  congr 1
  apply List.filterMap_eq_nil_iff.mpr
  intro r hr
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hr
  rfl

/-- Every copy causes one visit to each factor, including all padding tests. -/
theorem bornWith_visits : (s).directory.visitCount = copies*box.length := by
  simp [Directory.visitCount,bornWith_blocks]

/-- One one-copy factor table and its header are stored for the whole bundle. -/
theorem bornWith_storedMass : Packet.storedMass (s).directory = 1+(box.map Factor.staticMass).sum := by
  simp [Packet.storedMass,Site.directory,bornWith]

/-- Exact sweep syntax mass of the sole repeat block. -/
theorem bornWith_boxMass : (s).directory.boxMass =
    5+box.length+(box.map (fun f => 10000*f.staticMass)).sum := by
  simp [Directory.boxMass,bornWith_blocks,sweepMass]
  omega

/-- The box reference and each real cable or port equality consume constant public syntax. -/
theorem bornWith_recordMass : (s).directory.recordMass = 1+1025*(1+Fintype.card (Row N v)) := by
  have hr : (ties N edges ports v copies capFine stride).map Record.guardMassBound =
      List.replicate (Fintype.card (Row N v)) 1024 := by
    simp [ties,List.map_map,Function.comp_def,tie,Record.guardMassBound]
  simp [Directory.recordMass,Site.directory,Site.rows,bornWith,Record.guardMassBound,hr,Nat.mul_add,Nat.mul_comm]
  omega

end Packing.BottomRepeat

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports BottomRepeat Inherited
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)
variable (capFine capReport : ℕ)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "sz" => bottomStride (capFine+incoming G v) capReport
local notation "box" => stored N cell position pack width owner lane aligned siteID edgeID portID channelID
  groupID v rules capFine capReport
local notation "sites" => Fintype.card {u : N.Site // cell u = v}
local notation "s" => born N cell position pack width owner lane aligned siteID edgeID portID channelID
  groupID v rules

include channelID groupID in
omit [Fintype P] in
private theorem channelVolume :
    Fintype.card {q : Q // src q = v ∨ dst q = v} * H ≤ incoming G v := by
  let tag (l : GridPadding.LocalLane (N := N.cellNetwork cell position) (src := src) (dst := dst) (H := H) v) :
      InputLane G v := .inl ⟨l.1,l.2⟩
  have hinj : Function.Injective tag := by
    rintro ⟨q,i⟩ ⟨r,k⟩ e
    dsimp only [tag] at e
    cases Sum.inl.inj e
    rfl
  have h := Fintype.card_le_of_injective _ ((sourceOrder G channelID groupID v).injective.comp hinj)
  simpa only [GridPadding.LocalLane,Fintype.card_prod,Fintype.card_fin] using h

/-- Every fine site, including a selected source, occupies one factor. The
additional private rows fit within the copy capacity and its incident words. -/
theorem stored_length_le (hf : GridBoxes.stride N cell v ≤ capFine) :
    (box).length ≤ sites+sz := by
  have hp := (GridPadding.factors_length_le pack v
    (channelAddress (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v capFine)).trans
    (channelVolume N cell position width owner channelID groupID v)
  simp only [stored,wiring,List.length_append,stage_length,factors,List.length_map,siteList_length,
    fineTies,List.length_ofFn,fineZeros,List.length_range,reportZeros,bottomStride]
  change guessedSize N cell v + suppliedSize N cell v ≤ capFine at hf
  unfold GridBoxes.stride
  omega

private theorem stage_truth (next : ℕ) (rows : List Factor)
    (h : ∀ f ∈ rows, (∃ ws rs, f = .truth ws rs) ∨ ∃ i t, f = .unary i t) :
    ∀ f ∈ stage next rows, ∃ ws rs, f = .truth ws rs := by
  induction rows generalizing next with
  | nil => simp [stage]
  | cons f fs ih =>
    obtain ⟨hf,hs⟩ := List.forall_mem_cons.mp h
    rcases hf with ⟨ws,rs,rfl⟩ | ⟨i,t,rfl⟩
    · exact List.forall_mem_cons.mpr ⟨⟨ws,rs,rfl⟩,ih _ hs⟩
    · exact List.forall_mem_cons.mpr ⟨⟨_,_,rfl⟩,ih _ hs⟩

/-- Even the originally weighted source is represented here by a relative
Boolean comparison against its separately reported use bit. -/
theorem stored_truth : ∀ f ∈ box, ∃ ws rs, f = .truth ws rs := by
  simp only [stored,wiring,List.forall_mem_append]
  refine ⟨⟨stage_truth _ _ ?_,⟨⟨?_,?_⟩,?_⟩⟩,?_⟩
  · intro f hf
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hf
    cases h : rules u
    · exact Or.inl ⟨_,_,rfl⟩
    · exact Or.inr ⟨_,_,rfl⟩
  · intro f hf; obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hf; exact ⟨_,_,rfl⟩
  all_goals intro f hf; obtain ⟨k,_,rfl⟩ := List.mem_map.mp hf; exact ⟨_,_,rfl⟩

private theorem bound_sum {α : Type} (xs : List α) (f : α → ℕ) (B : ℕ)
    (h : ∀ x ∈ xs, f x ≤ B) : (xs.map f).sum ≤ B*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := h x List.mem_cons_self
    have ht := ih fun a ha => h a (.tail _ ha)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

/-- Actual one-copy storage mass, expanded visit count, and private sweep mass,
charged to the same trivalent fine sites and their true work stride. -/
theorem born_charges (copies : ℕ) (hf : GridBoxes.stride N cell v ≤ capFine)
    (degree : ∀ u, Fintype.card (CellBox.Lane N u) ≤ 3) :
    let site := s copies capFine capReport
    Packet.storedMass site.directory ≤ 1+81*(sites+sz) ∧
      site.directory.boxMass ≤ 5+810001*(sites+sz) ∧ site.directory.visitCount ≤ copies*(sites+sz) := by
  have htable := born_tableBound N cell position pack width owner lane aligned siteID edgeID portID
    channelID groupID v rules copies capFine capReport degree
  have hl := stored_length_le N cell position pack width owner lane aligned siteID edgeID portID
    channelID groupID v rules capFine capReport hf
  have hmass (f) (h : f ∈ box) : f.staticMass ≤ 81 := by
    have ht := htable box List.mem_cons_self f h
    obtain ⟨ws,rs,rfl⟩ := stored_truth N cell position pack width owner lane aligned siteID edgeID
      portID channelID groupID v rules capFine capReport f h
    exact Nat.mul_le_mul (Nat.succ_le_succ ht.1) (Nat.succ_le_succ ht.2)
  have h1 := bound_sum box Factor.staticMass 81 hmass
  have h2 := bound_sum box (fun f => 10000*f.staticMass) 810000
    (fun f h => Nat.mul_le_mul_left 10000 (hmass f h))
  dsimp only
  change Packet.storedMass (bornWith G channelID groupID v copies capFine sz box).directory ≤ _ ∧ _
  rw [bornWith_storedMass]
  refine ⟨by omega,?_,?_⟩
  · change (bornWith G channelID groupID v copies capFine sz box).directory.boxMass ≤ _
    rw [bornWith_boxMass]
    omega
  · exact (bornWith_visits G channelID groupID v copies capFine sz box).le.trans (Nat.mul_le_mul_left _ hl)

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomBoxBits
section
/-! # The transmitted private bit string of an original grid site

The box body uses the actual scalar encoding consumed by the packet decoder.
All truth tables have bounded arity. All lane numbers are relative to one
copy, so neither the body nor the stored sidecar repeats with the bundle.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports BottomRepeat Inherited
open scoped Classical
open private scalar_records_le from OAI.Computability.BorderVNP.CellPacketInputSize
open private small_list factor_fields from OAI.Fused.B0235x1

/-- Public bit reservation for one box whose factor count and relative stride
are both at most the indicated capacity. -/
def bodyBudget (capacity : ℕ) : ℕ := (1+19*capacity)*(2*(max 8 capacity).size+2)

private theorem truth_words {ws : List ℕ} {rs : List Bool} (h : (Factor.truth ws rs).TableBound 8) :
    (Packet.factor (.truth ws rs)).length ≤ 19 := by
  obtain ⟨hw,hr⟩ := h
  simp [Packet.factor,Packet.vector]
  omega

private theorem body_words (fs : List Factor) (h : ∀ f ∈ fs,(Packet.factor f).length ≤ 19) :
    (Packet.fieldList Packet.factor fs).length ≤ 1+19*fs.length := by
  have hh : (fs.flatMap Packet.factor).length ≤ 19*fs.length := by
    induction fs with
    | nil => simp
    | cons f fs ih =>
      have hf := h f List.mem_cons_self
      have ht := ih fun a ha => h a (.tail _ ha)
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
      omega
  simp only [Packet.fieldList,List.length_cons]
  omega

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)
variable (capFine capReport : ℕ)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "rows₀" => GridBoxes.factors N cell v siteID edgeID portID rules
local notation "sz" => bottomStride (capFine+incoming G v) capReport
local notation "box" => stored N cell position pack width owner lane aligned siteID edgeID portID channelID
  groupID v rules capFine capReport
local notation "sites" => Fintype.card {u : N.Site // cell u = v}


/-- Bound every actual key, table length, and scalar of the immutable one-copy
directory. The formerly weighted source tag is serialized in the sidecar. -/
theorem stored_factorFields (hf : GridBoxes.stride N cell v ≤ capFine) (hr : count rows₀ ≤ capReport)
    (degree : ∀ u, Fintype.card (CellBox.Lane N u) ≤ 3)
    : ∀ f ∈ box, Packet.FactorFields f (max 8 sz) := by
  have within := stored_within N cell position pack width owner lane aligned siteID edgeID portID
    channelID groupID v rules capFine capReport hf hr
  have tables := born_tableBound N cell position pack width owner lane aligned siteID edgeID portID
    channelID groupID v rules 0 capFine capReport degree
  intro f hm
  obtain ⟨ws,rs,rfl⟩ := stored_truth N cell position pack width owner lane aligned siteID edgeID
    portID channelID groupID v rules capFine capReport f hm
  have ht : (Factor.truth ws rs).TableBound 8 := tables box List.mem_cons_self _ hm
  have reads : ∀ k ∈ ws, k < sz := within (.truth ws rs) hm
  refine ⟨⟨⟨ht.1.trans (le_max_left ..),ht.2.trans (le_max_left ..)⟩,?_⟩,trivial⟩
  exact fun k hk => (reads k hk).le.trans (le_max_right ..)

/-- The true framed private body fits any public reservation derived from the
fine-site capacity plus the private per-copy stride. -/
theorem stored_body_bits (hf : GridBoxes.stride N cell v ≤ capFine) (hr : count rows₀ ≤ capReport)
    (degree : ∀ u, Fintype.card (CellBox.Lane N u) ≤ 3)
    (capacity : ℕ) (room : sites+sz ≤ capacity) :
    (Packet.Source.boxBody box).length ≤ bodyBudget capacity := by
  have hlen := (stored_length_le N cell position pack width owner lane aligned siteID edgeID portID
    channelID groupID v rules capFine capReport hf).trans room
  have htbl := born_tableBound N cell position pack width owner lane aligned siteID edgeID portID
    channelID groupID v rules 0 capFine capReport degree
  have hw := body_words box (fun f h => by
    obtain ⟨ws,rs,rfl⟩ := stored_truth N cell position pack width owner lane aligned siteID edgeID
      portID channelID groupID v rules capFine capReport f h
    exact truth_words (htbl box List.mem_cons_self _ h))
  have hfactors := stored_factorFields N cell position pack width owner lane aligned siteID edgeID
    portID channelID groupID v rules capFine capReport hf hr degree
  have fields := small_list (U := max 8 capacity) Packet.factor box (hlen.trans (le_max_right ..))
    (fun f hm i hi => by
      have hh := factor_fields f (hfactors f hm) i hi
      have hsz : sz ≤ capacity := (Nat.le_add_left _ _).trans room
      omega)
  apply (scalar_records_le (Packet.fieldList Packet.factor box) (L := (max 8 capacity).size)
    (fun i hi => Nat.size_le_size (by have h := fields i hi; omega))).trans
  exact Nat.mul_le_mul_right _ (hw.trans (by omega))

/-- The actual site string with one fixed-width three-field sidecar entry per
weighted original factor has the promised width, independently of copy count. -/
theorem stored_description_bits (hf : GridBoxes.stride N cell v ≤ capFine) (hr : count rows₀ ≤ capReport)
    (degree : ∀ u, Fintype.card (CellBox.Lane N u) ≤ 3)
    (header capacity : ℕ) (room : sites+sz ≤ capacity) :
    header+(Packet.Source.boxBody box).length+
      (TallySidecar.bits header (positions (capFine+incoming G v) rows₀)).length ≤
      header+bodyBudget capacity+header*(1+3*capReport) :=
  TallySidecar.description_cap header (bodyBudget capacity) capReport _ _
    (stored_body_bits N cell position pack width owner lane aligned siteID edgeID portID channelID
      groupID v rules capFine capReport hf hr degree capacity room)
    (by simpa only [positions_length] using hr)

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomBoxValue
section
/-! # Summing the checked private guesses of a repeated original box

A private scalar factor reads a sign and an optional gadget position. The other
private rows and public incidence ties enforce the physical work layout. Once
these wiring checks pass, the free guesses are exactly the original fine wire
choices, independently in each copy.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

/-- The scalar attached to a single successful observation of the sparse evaluator. -/
def fieldEntry {K : Type*} [Field K] (values : ℕ → K) (obs : Bool × Option ℕ) : K :=
  (if obs.1 then -1 else 1) * obs.2.elim 1 values

/-- Multiplication of the individual signed entries implements the evaluator's
joint parity and product of selected scalars, including zero-valued scalars. -/
theorem fieldWeight_eq_prod {K : Type*} [Field K] (values : ℕ → K) (obs : List (Bool × Option ℕ)) :
    fieldWeight values obs = (obs.map (fieldEntry values)).prod := by
  induction obs with
  | nil => simp [fieldWeight]
  | cons o os ih =>
    rw [List.map_cons,List.prod_cons,← ih]
    have shift (b : Bool) : (os.map Prod.fst).foldl Bool.xor b =
        (b ^^ (os.map Prod.fst).foldl Bool.xor false) := by
      simpa only [Bool.xor_false] using
        (List.foldl_assoc (op := Bool.xor) (l := os.map Prod.fst) (a₁ := b) (a₂ := false))
    rcases o with ⟨b,g⟩
    cases b <;> cases g <;>
      cases h : (os.map Prod.fst).foldl Bool.xor false <;>
      simp [fieldWeight,fieldEntry,shift true,h]

end Packing.Inherited

namespace Packing.BottomRepeat

open Crossing CellSparse Inherited BottomReports
open scoped Classical

variable {R : Type*} [CommSemiring R]

private theorem mapM_product {α β : Type*} (xs : List α) (read : α → Option β) (entry : β → R) :
    (xs.mapM read).elim 0 (fun os => (os.map entry).prod) =
      (xs.map (fun x => (read x).elim 0 entry)).prod := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [List.map_cons,List.prod_cons,← ih]
    cases ha : read a <;> cases ht : as.mapM read <;>
      simp [List.mapM_cons,ha,ht,Option.pure_def]

/-- The product of the privately interpreted scalar factors for a single copy.
An absent row contributes zero. -/
def boxProduct (entry : (Bool × Option ℕ) → R) (fs : List Factor)
    (bank : ℕ → Bool) (stride c : ℕ) : R :=
  (fs.map (fun f => (f.observe bank (c*stride) c).elim 0 entry)).prod

variable {D qe qa : ℕ} {A : Type} [Fintype A] {width : A → ℕ}
variable (N : Network D A width) (edges : N.Edge ↪ Fin qe) (ports : A ↪ Fin qa) (v : N.Site)

/-- At any physical bank satisfying the public ties, the scalar read of the
actual private program is the product of the copy-local factor products. -/
theorem bornWith_product (copies capFine stride : ℕ) (box : List Factor)
    (bank : ℕ → Bool) (entry : (Bool × Option ℕ) → R)
    (ht : ∀ r ∈ ties N edges ports v copies capFine stride, r.Valid [box] bank) :
    ((bornWith N edges ports v copies capFine stride box).observe bank).elim 0
      (fun os => (os.map entry).prod) = ∏ c : Fin copies, boxProduct entry box bank stride c.val := by
  rw [Site.observe,ite_eq_left ((bornWith_rows_valid N edges ports v copies capFine stride box bank).mpr ht),
    Directory.observations,mapM_product,bornWith_occurrences]
  rw [List.map_flatMap,List.flatMap_def,List.prod_flatten]
  simp only [List.map_map,Function.comp_def]
  rw [Fin.prod_univ_def]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [boxProduct]

/-- Physical lane checks in all copies for a fixed choice of supplied inputs
and externally prescribed uses. -/
def WorkChecks (s : Slab) (copies : ℕ)
    (u : Fin copies → Fin s.supplied → Bool) (x : Fin copies → Fin s.incoming → Bool)
    (use : Fin copies → Fin s.used → Bool) (work : Fin (copies*s.stride) → Bool) : Prop :=
  ∀ c : Fin copies, s.Checks (fun j => if h : j < s.stride then work (finProdFinEquiv (c,⟨j,h⟩)) else false)
    (u c) (x c) (use c)

/-- The native bottom-site value reindexed by the original independent fine-wire
guesses. Public padding and the copy-local work checks come from the physical
wiring predicate. A wiring failure contributes zero even when all scalar factors
would otherwise have valid rows. -/
theorem bornWith_value_reindex (copies : ℕ) (s : Slab) (fs wiring : List Factor)
    (input : Fin (incoming (wide N copies) v) → Bool)
    (u : Fin copies → Fin s.supplied → Bool) (x : Fin copies → Fin s.incoming → Bool)
    (use : Fin copies → Fin s.used → Bool) (pad : Prop)
    (entry : (Bool × Option ℕ) → R)
    (neutral : ∀ f ∈ wiring, ∀ bank off copy o, f.observe bank off copy = some o → entry o = 1)
    (checked : ∀ work : Fin (copies*s.stride) → Bool,
      ((∀ r ∈ ties N edges ports v copies s.capFine s.stride,
        r.Valid [fs ++ wiring] (bits work input)) ∧ ∀ c : Fin copies, ∀ f ∈ wiring,
        (f.observe (bits work input) (c.val*s.stride) c.val).isSome = true) ↔
      WorkChecks s copies u x use work ∧ pad) :
    (bornWith N edges ports v copies s.capFine s.stride (fs ++ wiring)).value
      (fun os => (os.map entry).prod) input =
      if pad then ∑ g : Fin copies → Fin s.guessed → Bool,
        ∏ c : Fin copies, boxProduct entry fs
          (bits ((s.checkedGuessEquiv copies u x use g).val) input) s.stride c.val else 0 := by
  let site := bornWith N edges ports v copies s.capFine s.stride (fs ++ wiring)
  let P := WorkChecks s copies u x use
  let term := fun work : Fin (copies*s.stride) → Bool =>
    ∏ c : Fin copies, boxProduct entry fs (bits work input) s.stride c.val
  have point (work : Fin (copies*s.stride) → Bool) :
      (site.observe (bits work input)).elim 0 (fun os => (os.map entry).prod) =
      if P work ∧ pad then term work else 0 := by
    by_cases h : P work ∧ pad
    · obtain ⟨ht,hw⟩ := (checked work).mpr h
      rw [ite_eq_left h,bornWith_product N edges ports v copies s.capFine s.stride (fs ++ wiring)
        (bits work input) entry ht]
      apply Finset.prod_congr rfl
      intro c _
      simp only [boxProduct,List.map_append,List.prod_append]
      suffices h₁ : (wiring.map (fun f => (f.observe (bits work input) (c.val*s.stride) c.val).elim 0 entry)).prod = 1 by
        rw [h₁,mul_one]
      apply List.prod_eq_one
      intro y hy
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hy
      cases ho : f.observe (bits work input) (c.val*s.stride) c.val with
      | none => have bad := hw c f hf; simp [ho] at bad
      | some o => exact neutral f hf _ _ _ o ho
    · rw [ite_eq_right h]
      cases ho : site.observe (bits work input) with
      | none => rfl
      | some os =>
        have accepted : (site.observe (bits work input)).isSome = true := by rw [ho]; rfl
        have ha := (bornWith_accepts N edges ports v copies s.capFine s.stride
          (fs ++ wiring) (bits work input)).mp accepted
        exact (h ((checked work).mp ⟨ha.1,fun c f hf => ha.2 c.val c.isLt f (List.mem_append_right fs hf)⟩)).elim
  change (∑ work : Fin (copies*s.stride) → Bool,
    (site.observe (bits work input)).elim 0 (fun os => (os.map entry).prod)) = _
  simp_rw [point]
  by_cases hp : pad
  · simp only [hp,and_true,ite_true]
    rw [← Finset.sum_filter,Finset.sum_subtype (p := P) _ (fun _ => by simp) term]
    exact ((s.checkedGuessEquiv copies u x use).sum_comp (fun w => term w.val)).symm
  · simp [hp]

end Packing.BottomRepeat

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ne np qe qa : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)

/-- Every successful private fine tie, fine padding check or physical grid padding
check returns the positive sign and no gadget position. -/
theorem wiring_neutral (capFine : ℕ) (f : Factor)
    (hf : f ∈ wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine)
    (bank : ℕ → Bool) (off copy : ℕ) (o : Bool × Option ℕ) (ho : f.observe bank off copy = some o) :
    o = (false,none) := by
  simp only [wiring,List.mem_append,fineTies,List.mem_ofFn,fineZeros,List.mem_map,GridPadding.factors] at hf
  rcases hf with ((⟨k,rfl⟩ | ⟨k,_,rfl⟩) | ⟨k,_,rfl⟩)
  · rw [compareUse_observe] at ho
    split at ho <;> simp_all
  all_goals
    rw [GridPadding.observe_zero] at ho
    split at ho <;> simp_all

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteBottomGridFactors
section
/-! # Finite scalar table positions on the concrete fine grid slab

Each retained fine site stores the genuine finite field row IDs and the
physical within-cell guessed or supplied lane of every input bit. Zero is
a valid scalar entry, and a zero-input site still stores its one table row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FiniteBottom

open Crossing CellSparse CellAddresses GridBoxes Inherited
open scoped BigOperators Classical

variable {D m n s : ℕ} {P C : Type} [Fintype P] {bits : P → ℕ}
  (N : Network D P bits) (cell : N.Site → C) (v : C)
  (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
  {F : Type*} [Field F] [Fintype F]

/-- Actual field scalar at an allocated finite table ID. -/
noncomputable def scalarValue (F : Type*) [Field F] [Fintype F] : ℕ → F :=
  FieldPowers.entry (Fintype.equivFin F).symm

/-- Encoding and reading a finite field element also recovers the value zero. -/
theorem scalarValue_code (a : F) : scalarValue F (Fintype.equivFin F a).val = a := by
  simp [scalarValue,FieldPowers.entry]

/-- Physical fine lanes in the exact order used by the little-endian row directory. -/
noncomputable def scalarAddresses (z : {i : N.Site // cell i = v}) : List ℕ :=
  List.ofFn fun i : Fin (Fintype.card (FieldDirectory.Lane N z.val)) =>
    (lane N cell v edgeID portID z ((Fintype.equivFin _).symm i)).val

/-- One immutable gadget factor for a fine site, storing the true field row IDs. -/
noncomputable def scalarFactor (T : N.Tables F) (z : {i : N.Site // cell i = v}) : Factor :=
  .gadget (scalarAddresses N cell v edgeID portID z) (FieldDirectory.rowIds N T z.val)

/-- The single-copy directory lists every retained fine site in physical site-name order. -/
noncomputable def scalarFactors (T : N.Tables F) : List Factor :=
  (siteList N cell v siteID).map (scalarFactor N cell v edgeID portID T)

omit [Field F] in
/-- Reading a sparse site selects exactly the row indexed by its current fine
lanes, at the supplied absolute offset and copy number. -/
theorem observe_scalarFactor (T : N.Tables F) (z : {i : N.Site // cell i = v})
    (bank : ℕ → Bool) (off copy : ℕ) :
    (scalarFactor N cell v edgeID portID T z).observe bank off copy =
      some (false,some (Fintype.equivFin F (CellBox.localRow N T z.val
        (fun l => bank (off+(lane N cell v edgeID portID z l).val)))).val) := by
  let wires := (scalarAddresses N cell v edgeID portID z).map (off+·)
  let j := word bank wires
  have len : wires.length = Fintype.card (FieldDirectory.Lane N z.val) := by
    simp [wires,scalarAddresses]
  have hj : j < 2^Fintype.card (FieldDirectory.Lane N z.val) := len ▸ word_bound bank wires
  have digit (l : FieldDirectory.Lane N z.val) :
      j.testBit (Fintype.equivFin (FieldDirectory.Lane N z.val) l).val =
        bank (off+(lane N cell v edgeID portID z l).val) := by
    have h := word_digit bank wires (Fintype.equivFin (FieldDirectory.Lane N z.val) l).val
      (len.symm ▸ (Fintype.equivFin _ l).isLt)
    simpa [wires,scalarAddresses,j] using h
  unfold scalarFactor Factor.observe
  change (FieldDirectory.rowIds N T z.val)[j]?.map _ = _
  rw [List.getElem?_eq_getElem (by simpa [FieldDirectory.rowIds] using hj)]
  simp only [FieldDirectory.rowIds,List.getElem_ofFn,Option.map_some,FieldDirectory.row,
    CellBox.localRow,digit]

omit [Field F] in
/-- The complete immutable scalar portion can never reject due to a missing field entry. -/
theorem scalarFactors_present (T : N.Tables F) (bank : ℕ → Bool) (off copy : ℕ) :
    ∀ f ∈ scalarFactors N cell v siteID edgeID portID T, (f.observe bank off copy).isSome = true := by
  intro f hf
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hf
  simp [observe_scalarFactor]

/-- Reading the encoded scalar at a copy's real bank position gives its original
table value on the concatenated fine guessed and supplied bits. -/
theorem read_scalarFactor (T : N.Tables F) (z : {i : N.Site // cell i = v}) (bank : ℕ → Bool) (off copy : ℕ)
    (g : Fin (guessedSize N cell v) → Bool) (x : Fin (suppliedSize N cell v) → Bool)
    (h : ∀ i : Fin (stride N cell v), bank (off+i.val) = copyBits N cell v g x i)
    (values : ℕ → F) (lookup : ∀ a : F, values (Fintype.equivFin F a).val = a) :
    ((scalarFactor N cell v edgeID portID T z).observe bank off copy).elim 0
      (fieldEntry values) =
      T z.val (fun e k => (wire N cell v edgeID portID z e k).elim g x)
        (fun p k => x (port N cell v edgeID portID z p k)) := by
  rw [observe_scalarFactor]
  simp only [fieldEntry, Bool.false_eq_true, ite_false, Option.elim_some, one_mul, lookup, CellBox.localRow]
  congr 1 <;> funext e k <;> rw [h] <;>
    simp only [GridBoxes.lane,copyBits,Equiv.symm_apply_apply,Sum.elim_inr]

omit [Fintype P] in
private theorem siteList_prod {Y : Type*} [CommMonoid Y] (f : {i : N.Site // cell i = v} → Y) :
    ((siteList N cell v siteID).map f).prod = ∏ i, f i := by
  let order := (Function.Embedding.subtype (fun i => cell i = v)).trans siteID
  let := LinearOrder.lift' order order.injective
  let e := (Fintype.orderIsoFinOfCardEq {i : N.Site // cell i = v} rfl).toEquiv
  change ((List.ofFn e).map f).prod = _
  rw [List.map_ofFn,List.prod_ofFn]
  exact e.prod_comp f

/-- Every fine site is visited once in the ordinary field product of an immutable copy. -/
theorem scalarFactors_product (T : N.Tables F) (bank : ℕ → Bool) (off copy : ℕ)
    (g : Fin (guessedSize N cell v) → Bool) (x : Fin (suppliedSize N cell v) → Bool)
    (h : ∀ i : Fin (stride N cell v), bank (off+i.val) = copyBits N cell v g x i)
    (values : ℕ → F) (lookup : ∀ a : F, values (Fintype.equivFin F a).val = a) :
    ((scalarFactors N cell v siteID edgeID portID T).map (fun f =>
      (f.observe bank off copy).elim 0 (fieldEntry values))).prod =
      CellAddresses.factor N cell v edgeID portID T g x := by
  rw [scalarFactors,List.map_map,siteList_prod]
  exact Finset.prod_congr rfl fun z _ => read_scalarFactor N cell v edgeID portID T z bank off copy g x h values lookup

end Packing.FiniteBottom

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomSiteForced
section
/-! # A passing original site has exactly its extracted fine wire assignment

The actual private truth tables supply the fine-to-public equalities and fine
padding tests. Public ties identify the copy-major staged inputs with the
true grouped cable and port slices. The supplemental rows identify the report
lanes with the compact external guesses. This derives the full work-slab
condition from the checked record interpreter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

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
local notation "rows₀" => stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
local notation "s₀" => slab (H := H) (src := src) (dst := dst) N cell position width owner siteID edgeID portID v rules
local notation "birth" => born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
local notation "fineIndex" => publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v

/-- Canonical single-copy public input read from the actual repeated cable or grouped
port in the current site's physical incidence suffix. -/
noncomputable def copyInput (copies stride : ℕ) (bank : ℕ → Bool) (i : Fin copies) (k : Fin (incoming G v)) : Bool :=
  bank (copies*stride+(sourceOrder (BottomRepeat.wide G copies) channelID groupID v
    (BottomRepeat.repeatInput G v copies i ((sourceOrder G channelID groupID v).symm k))).val)

local notation "slice₀" => copyInput (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v

/-- A real accepted original-box call satisfies every lane equation required by the
bijection from original fine wire guesses. The full private work-vector prefix and
current public suffix share the same site-local bank in this statement. -/
theorem accepted_checks (copies capFine capReport cursor : ℕ)
    (hf : GridBoxes.stride N cell v ≤ capFine) (hc : Fintype.card {u : N.Site // cell u = v} ≤ capReport)
    (bank : ℕ → Bool) (boxes : List (List Factor)) (i : Fin copies) :
    let s := s₀ capFine capReport hf hc
    let input := slice₀ copies s.stride bank i
    ((birth copies capFine capReport).observe bank).isSome = true →
    (∀ r ∈ reportRows 0 s.orig capReport copies cursor fs, r.Valid boxes bank) →
    s.Checks (fun k => bank (i.val*s.stride+k)) (fun k => input (fineIndex k)) input
      (fun k => bank (cursor+k.val*copies+i.val)) := by
  intro s input pass supplemental
  let raw := rows₀ capFine capReport
  have h := (BottomRepeat.bornWith_accepts G channelID groupID v copies capFine s.stride raw bank).mp pass
  have rowOK := h.2 i.val i.isLt
  have hs : s.stride = bottomStride s.orig capReport := rfl
  have sc : s.capFine = capFine := rfl
  have su : s.used = count fs := rfl
  have inputRead (j : Fin (incoming G v)) : bank (i.val*s.stride+capFine+j.val) = input j := by
    have hj := BottomRepeat.tie_reads G channelID groupID v copies capFine s.stride [raw] bank h.1 i
      ((sourceOrder G channelID groupID v).symm j)
    rw [(sourceOrder G channelID groupID v).apply_symm_apply] at hj
    exact hj
  have tiesOK : (fineTies N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine).all
      (fun f => (f.observe bank (i.val*s.stride) i.val).isSome) = true := by
    apply List.all_eq_true.mpr
    intro f hm
    apply rowOK
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hm)))
  have zerosOK : (fineZeros (GridBoxes.stride N cell v) capFine).all
      (fun f => (f.observe bank (i.val*s.stride) i.val).isSome) = true := by
    apply List.all_eq_true.mpr
    intro f hm
    apply rowOK
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hm)))
  have hu := (fineTies_pass N cell position pack width owner lane aligned edgeID portID channelID groupID v
    capFine (i.val*s.stride) i.val bank).mp tiesOK
  have hz := (fineZeros_pass (GridBoxes.stride N cell v) capFine (i.val*s.stride) i.val bank).mp zerosOK
  have reports := (reportRows_valid bank boxes 0 s.orig capReport copies cursor fs s.reportFits).mp supplemental i.val i.isLt
  refine ⟨fun j => (hu j).trans (by simpa only [Nat.add_assoc] using inputRead (fineIndex j)),
    hz,fun j => by simpa only [sc,Nat.add_assoc] using inputRead j,?_,?_⟩
  · intro j
    have hj : j.val < count fs := j.isLt
    have hh := reports j.val (lt_of_lt_of_le hj s.reportFits)
    simpa only [hs,stageValue,ite_eq_left hj,Nat.zero_add,Nat.add_assoc] using hh
  · intro k hk
    have hc' : count fs ≤ capReport := s.reportFits
    have hk' : count fs+k < capReport := by change k < capReport-count fs at hk; omega
    have hh := reports (count fs+k) hk'
    simpa only [hs,su,stageValue,Nat.not_lt.mpr (Nat.le_add_right (count fs) k),ite_false,
      Nat.zero_add,Nat.add_assoc] using hh

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomScalarWiring
section
/-! # Canonical work assignments for original sites with field-valued factors

For scalar source boxes no weighted report region is needed. The same private
fine-to-public ties and padding factors still describe exactly the original
hidden wires and the true public grid padding predicate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ne np qe qa : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "ord" => sourceOrder G channelID groupID v
local notation "W" => wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "ft" => fineTies N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "fineIndex" => publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "slice₀" => copyInput (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v

/-- Public original-box capacity in the scalar specialization. -/
noncomputable def scalarSlab (capFine : ℕ) (fit : GridBoxes.stride N cell v ≤ capFine) : Slab :=
  ⟨guessedSize N cell v,suppliedSize N cell v,capFine,incoming G v,0,0,fit,le_rfl⟩

local notation "s₀" => scalarSlab (src := src) (dst := dst) (H := H) N cell position width owner v

private theorem pairValue {m n : ℕ} (i : Fin m) (k : Fin n) :
    (finProdFinEquiv (i,k)).val = i.val*n+k.val := by change k.val+n*i.val = _; ac_rfl

omit [Fintype P] in
/-- The public repeated interval records pass exactly when the staged full-grid
incidence array equals every copy slice of the current grouped input. -/
theorem public_ties_iff (copies capFine stride : ℕ) (boxes : List (List Factor)) (bank : ℕ → Bool) :
    (∀ r ∈ BottomRepeat.ties G channelID groupID v copies capFine stride, r.Valid boxes bank) ↔
      ∀ i : Fin copies, ∀ j : Fin (incoming G v),
        bank (i.val*stride+capFine+j.val) = slice₀ copies stride bank i j := by
  constructor
  · intro hh i j
    have h := BottomRepeat.tie_reads G channelID groupID v copies capFine stride boxes bank hh i ((ord).symm j)
    rw [(ord).apply_symm_apply] at h
    exact h
  · intro h
    apply (BottomRepeat.ties_valid G channelID groupID v copies capFine stride boxes bank).mpr
    intro row i k
    rcases row with e | p
    · change Fin ((G).width e.val) at k
      have hh := h i (ord (.inl ⟨e,k⟩))
      simp only [copyInput,Equiv.symm_apply_apply,BottomRepeat.repeatInput,wireOrdinal G channelID groupID v e k,
        wireOrdinal (BottomRepeat.wide G copies) channelID groupID v e (finProdFinEquiv (i,k)),pairValue i k] at hh
      simpa only [BottomRepeat.oneStart,BottomRepeat.wideStart,BottomRepeat.rowWidth,Sum.elim_inl,Nat.add_assoc]
        using hh
    · change Fin (width p.val) at k
      have hh := h i (ord (.inr ⟨p,k⟩))
      simp only [copyInput,Equiv.symm_apply_apply,BottomRepeat.repeatInput,portOrdinal G channelID groupID v p k,
        portOrdinal (BottomRepeat.wide G copies) channelID groupID v p (finProdFinEquiv (i,k)),pairValue i k] at hh
      simpa only [BottomRepeat.oneStart,BottomRepeat.wideStart,BottomRepeat.rowWidth,Sum.elim_inr,Nat.add_assoc]
        using hh

/-- The exact public cable padding condition on a compact one-copy grouped input. -/
def publicPad (input : Fin (incoming G v) → Bool) : Prop :=
  ∀ q : {q : Q // src q = v ∨ dst q = v}, pack.ZeroPad q.val (fun k => input (ord (.inl ⟨q,k⟩)))

/-- The complete physical wiring and padding checks, with no report lanes, are
exactly the canonical hidden-wire extension and the channel padding test. -/
theorem nonreport_wiring_iff (copies capFine : ℕ) (fit : GridBoxes.stride N cell v ≤ capFine)
    (bank : ℕ → Bool) (boxes : List (List Factor)) :
    let s := s₀ capFine fit
    let input := slice₀ copies s.stride bank
    ( (∀ r ∈ BottomRepeat.ties G channelID groupID v copies capFine s.stride, r.Valid boxes bank) ∧
      ∀ i : Fin copies, ∀ f ∈ W capFine, (f.observe bank (i.val*s.stride) i.val).isSome = true) ↔
    ( (∀ i : Fin copies, s.Checks (fun j => bank (i.val*s.stride+j)) (fun k => input i (fineIndex k))
          (input i) Fin.elim0) ∧
      ∀ i : Fin copies, publicPad N cell position pack width owner channelID groupID v (input i)) := by
  intro s input
  let qAddr := channelAddress (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v capFine
  let Pad := GridPadding.factors pack v qAddr
  let Zero := fineZeros (GridBoxes.stride N cell v) capFine
  have pub := public_ties_iff (H := H) (src := src) (dst := dst) N cell position width owner channelID groupID
    v copies capFine s.stride boxes bank
  have sub (i : Fin copies) :
      (∀ f ∈ W capFine, (f.observe bank (i.val*s.stride) i.val).isSome = true) ↔
        ((ft capFine).all (fun f => (f.observe bank (i.val*s.stride) i.val).isSome) = true ∧
         Zero.all (fun f => (f.observe bank (i.val*s.stride) i.val).isSome) = true) ∧
         Pad.all (fun f => (f.observe bank (i.val*s.stride) i.val).isSome) = true := by
    simp only [wiring,List.forall_mem_append,List.all_eq_true,Zero,Pad,qAddr]
  have pd (i : Fin copies)
      (hpub : ∀ j : Fin (incoming G v), bank (i.val*s.stride+capFine+j.val) = input i j) :
      (Pad.all (fun f => (f.observe bank (i.val*s.stride) i.val).isSome)) = true ↔
        publicPad N cell position pack width owner channelID groupID v (input i) :=
    GridPadding.factors_pass pack v qAddr (fun q k => input i (ord (.inl ⟨q,k⟩))) bank (i.val*s.stride)
      i.val (fun l => by simpa only [qAddr,channelAddress,Nat.add_assoc] using hpub (ord (.inl ⟨l.1,l.2⟩)))
  rw [pub]
  constructor
  · rintro ⟨hp,hw⟩
    refine ⟨?_,fun i => (pd i (hp i)).mp ((sub i).mp (hw i)).2⟩
    intro i
    obtain ⟨⟨hu,hz⟩,_⟩ := (sub i).mp (hw i)
    have ft' := (fineTies_pass N cell position pack width owner lane aligned edgeID portID channelID groupID
      v capFine (i.val*s.stride) i.val bank).mp hu
    have hz' := (fineZeros_pass _ capFine (i.val*s.stride) i.val bank).mp hz
    refine ⟨fun k => (ft' k).trans (by simpa only [Nat.add_assoc] using hp i (fineIndex k)),hz',?_,
      fun j => Fin.elim0 j,fun k hk => (Nat.not_lt_zero k hk).elim⟩
    intro j
    change bank (i.val*s.stride+(capFine+j.val)) = input i j
    simpa only [Nat.add_assoc] using hp i j
  · rintro ⟨hc,hpad⟩
    have hp (i : Fin copies) (j : Fin (incoming G v)) : bank (i.val*s.stride+capFine+j.val) = input i j := by
      have hh := (hc i).2.2.1 j
      change bank (i.val*s.stride+(capFine+j.val)) = input i j at hh
      simpa only [Nat.add_assoc] using hh
    refine ⟨hp,?_⟩
    intro i
    apply (sub i).mpr
    refine ⟨⟨?_,(fineZeros_pass _ capFine (i.val*s.stride) i.val bank).mpr (hc i).2.1⟩,
      (pd i (hp i)).mpr (hpad i)⟩
    apply (fineTies_pass N cell position pack width owner lane aligned edgeID portID channelID groupID
      v capFine (i.val*s.stride) i.val bank).mpr
    intro j
    exact ((hc i).1 j).trans (by simpa only [Nat.add_assoc] using (hp i (fineIndex j)).symm)

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomScalarValue
section
/-! # Scalar contraction at a padded grouped bottom site

The two private padding ranges and the public incidence ties give a unique
extension of each tuple of fine wire guesses when the exterior grid padding
passes. The original scalar tables then read precisely their physical
fine-wire lanes in each copy.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical
open private bits_left bits_right from OAI.Fused.B0349x0

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ne np qe qa : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "W" => wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "fineIndex" => publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "slab₀" => scalarSlab (src := src) (dst := dst) (H := H) N cell position width owner v

/-- Read one copy's true incidence vector from the cable-major repeated public input. -/
noncomputable def scalarSlice (copies : ℕ) (input : Fin (incoming (BottomRepeat.wide G copies) v) → Bool)
    (i : Fin copies) (j : Fin (incoming G v)) : Bool :=
  input (sourceOrder (BottomRepeat.wide G copies) channelID groupID v
    (BottomRepeat.repeatInput G v copies i ((sourceOrder G channelID groupID v).symm j)))

local notation "slice₀" => scalarSlice (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v

/-- Pull back the true grouped input to the compact fine supplied lanes. -/
noncomputable def scalarFine (copies : ℕ) (input : Fin (incoming (BottomRepeat.wide G copies) v) → Bool)
    (i : Fin copies) (j : Fin (suppliedSize N cell v)) : Bool := slice₀ copies input i (fineIndex j)

local notation "fine₀" => scalarFine N cell position pack width owner lane aligned edgeID portID channelID groupID v

/-- The unique physical work prefix for a tuple of independent original fine-wire guesses. -/
noncomputable def scalarWork (copies capFine : ℕ) (fit : GridBoxes.stride N cell v ≤ capFine)
    (input : Fin (incoming (BottomRepeat.wide G copies) v) → Bool)
    (g : Fin copies → Fin (guessedSize N cell v) → Bool) :
    Fin (copies*(slab₀ capFine fit).stride) → Bool :=
  ((slab₀ capFine fit).checkedGuessEquiv copies (fine₀ copies input) (slice₀ copies input) (fun _ => Fin.elim0) g).val

local notation "work₀" => scalarWork N cell position pack width owner lane aligned edgeID portID channelID groupID v

private theorem pair_value {a b : ℕ} (i : Fin a) (j : Fin b) :
    (finProdFinEquiv (i,j)).val = i.val*b+j.val := by change j.val+b*i.val = _; ac_rfl

private theorem work_bit {a b d : ℕ} (work : Fin (a*b) → Bool) (input : Fin d → Bool) (i : Fin a) (k : Fin b) :
    bits work input (i.val*b+k.val) = work (finProdFinEquiv (i,k)) := by
  rw [← pair_value i k]
  exact bits_left work input _

private theorem checked_lane (s : Slab) (b : ℕ) (u : Fin b → Fin s.supplied → Bool)
    (x : Fin b → Fin s.incoming → Bool) (use : Fin b → Fin s.used → Bool)
    (g : Fin b → Fin s.guessed → Bool) (i : Fin b) (k : Fin s.stride) :
    ((s.checkedGuessEquiv b u x use g).val) (finProdFinEquiv (i,k)) =
      s.complete (g i) (u i) (x i) (use i) k := by
  change s.complete _ _ _ _ _ = _
  simp only [Equiv.symm_apply_apply]

/-- The actual physical fine-wire read on the canonical extended work bank equals
the one-copy fine assignment used by the source site's own local factors. -/
theorem scalarWork_fine (copies capFine : ℕ) (fit : GridBoxes.stride N cell v ≤ capFine)
    (input : Fin (incoming (BottomRepeat.wide G copies) v) → Bool)
    (g : Fin copies → Fin (guessedSize N cell v) → Bool) (i : Fin copies)
    (k : Fin (GridBoxes.stride N cell v)) :
    bits (work₀ copies capFine fit input g) input (i.val*(slab₀ capFine fit).stride+k.val) =
      copyBits N cell v (g i) (fine₀ copies input i) k := by
  let s := slab₀ capFine fit
  have hfit : GridBoxes.stride N cell v ≤ s.stride := by
    change _ ≤ (capFine+incoming G v)+0
    omega
  let j : Fin s.stride := ⟨k.val,k.isLt.trans_le hfit⟩
  rw [work_bit (work₀ copies capFine fit input g) input i j]
  refine (checked_lane s copies (fine₀ copies input) (slice₀ copies input) (fun _ => Fin.elim0) g i j).trans ?_
  obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective k
  rcases z with a | b
  · simp only [copyBits,Equiv.symm_apply_apply,Sum.elim_inl]
    change (s.complete _ _ _ _ ⟨a.val,_⟩) = _
    have ha : a.val < s.guessed := a.isLt
    simp only [Slab.complete,dite_eq_left ha]
    rfl
  · simp only [copyBits,Equiv.symm_apply_apply,Sum.elim_inr]
    change s.complete _ _ _ _ ⟨s.guessed+b.val,_⟩ = _
    have hb : b.val < s.supplied := b.isLt
    simp only [Slab.complete,Nat.not_lt.mpr (Nat.le_add_right s.guessed b.val),dite_false,
      dite_eq_left (Nat.add_lt_add_left hb s.guessed),Nat.add_sub_cancel_left]
    rfl

/-- The physical scalar site, with one immutable fine table list and the real
fine ties, zeroes and public cable padding, computes the product over copies
summed over independent original wire guesses. -/
theorem scalarBox_value {R : Type*} [CommSemiring R] (copies capFine : ℕ) (fit : GridBoxes.stride N cell v ≤ capFine)
    (fs : List Factor) (entry : (Bool × Option ℕ) → R) (neutral : entry (false,none) = 1)
    (input : Fin (incoming (BottomRepeat.wide G copies) v) → Bool) :
    let s := slab₀ capFine fit
    (BottomRepeat.bornWith G channelID groupID v copies capFine s.stride (fs ++ W capFine)).value
      (fun os => (os.map entry).prod) input =
      if ∀ i, publicPad N cell position pack width owner channelID groupID v (slice₀ copies input i) then
        ∑ g : Fin copies → Fin (guessedSize N cell v) → Bool,
        ∏ c : Fin copies, BottomRepeat.boxProduct entry fs (bits (work₀ copies capFine fit input g) input) s.stride c.val
      else 0 := by
  intro s
  refine (BottomRepeat.bornWith_value_reindex G channelID groupID v copies s fs (W capFine) input
    (fine₀ copies input) (slice₀ copies input) (fun _ => Fin.elim0)
    (∀ i, publicPad N cell position pack width owner channelID groupID v (slice₀ copies input i))
    entry ?_ ?_).trans ?_
  · intro f hf bank off copy o ho
    rw [wiring_neutral N cell position pack width owner lane aligned edgeID portID channelID groupID v
      capFine f hf bank off copy o ho,neutral]
  · intro work
    have h := nonreport_wiring_iff N cell position pack width owner lane aligned edgeID portID channelID groupID v
      copies capFine fit (bits work input) [fs ++ W capFine]
    have hs : copyInput (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v
        copies s.stride (bits work input) = slice₀ copies input := by
      funext i k
      apply bits_right
    dsimp only at h
    rw [hs] at h
    apply h.trans
    apply and_congr_left
    intro _
    apply forall_congr'
    intro c
    let read₁ := fun j => bits work input (c.val*s.stride+j)
    let read₂ := fun j => if hk : j < s.stride then work (finProdFinEquiv (c,⟨j,hk⟩)) else false
    refine (s.checks_iff read₁ (fine₀ copies input c) (slice₀ copies input c) Fin.elim0).trans
      (Iff.trans ?_ (s.checks_iff read₂ (fine₀ copies input c) (slice₀ copies input c) Fin.elim0).symm)
    have he : (fun k : Fin s.stride => bits work input (c.val*s.stride+k.val)) =
        fun k => if hk : k.val < s.stride then work (finProdFinEquiv (c,⟨k.val,hk⟩)) else false := by
      funext k
      simp only [k.isLt,dite_true,Fin.eta]
      exact work_bit work input c k
    exact Iff.of_eq (congrArg (s.Lanes (fine₀ copies input c) (slice₀ copies input c) Fin.elim0) he)
  · split_ifs <;> rfl

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomReportAcceptance
section
/-! # Exact acceptance of an original weighted box and its report supplement

The local native reader and the sparse use links accept precisely the original
fine guards on the completed work assignment and the public channel zero tests.
This statement treats every false use and every unused lane explicitly.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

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
local notation "ord" => sourceOrder G channelID groupID v
local notation "fs" => GridBoxes.factors N cell v siteID edgeID portID rules
local notation "rows₀" => stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
local notation "s₀" => slab (H := H) (src := src) (dst := dst) N cell position width owner siteID edgeID portID v rules
local notation "birth" => born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
local notation "fineIndex" => publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "slice₀" => copyInput (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v
local notation "padAddr" => channelAddress (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v
local notation "Pad" => publicPad N cell position pack width owner channelID groupID v

omit [Fintype C] in
private theorem namedPass (bank : ℕ → Bool) (boxes : List (List Factor)) (use : Port → Bool)
    (copies stride next cursor : ℕ) (i : Fin copies)
    (linksPass : ∀ r ∈ links 0 stride copies cursor (sidecar next fs), r.Valid boxes bank)
    (names : NamedAt bank use copies i.val cursor (sidecar next fs)) :
    (∀ f ∈ stage next fs, (f.observe bank (i.val*stride) i.val).isSome = true) ↔
      ∀ w : {u : N.Site // cell u = v}, (rules w).passes
        (fun l => bank (i.val*stride+(GridBoxes.lane N cell v edgeID portID w l).val)) use = true := by
  have hh := staged_grid_reads N cell v siteID edgeID portID rules bank boxes use 0 stride copies
    i.val next cursor i.isLt linksPass names
  simp only [Nat.zero_add] at hh
  let pred := fun (a : Option (Bool × Option ℕ)) => a.isSome = true
  have hp := congrArg (fun xs => ∀ x ∈ xs, pred x) hh
  simp only [List.forall_mem_map,pred,mem_siteList,forall_true_left] at hp
  rw [hp]
  apply forall_congr'
  intro w
  cases he : (rules w).passes (fun l => bank (i.val*stride+(GridBoxes.lane N cell v edgeID portID w l).val)) use <;>
    simp

/-- Reading the immutable staged factors at each physical offset is equivalent to
the intended original fine checks, provided the native use reports resolve the
actual names. All three classes of private wiring/padding factors are also tested. -/
theorem complete_acceptance (copies capFine capReport cursor : ℕ)
    (hf : GridBoxes.stride N cell v ≤ capFine) (hc : Fintype.card {u : N.Site // cell u = v} ≤ capReport)
    (bank : ℕ → Bool) (boxes : List (List Factor)) (use : Fin copies → Port → Bool) :
    let s := s₀ capFine capReport hf hc
    let input := slice₀ copies s.stride bank
    let supp := ∀ r ∈ reportRows 0 s.orig capReport copies cursor fs, r.Valid boxes bank
    (∀ i : Fin copies, NamedAt bank (use i) copies i.val cursor (sidecar s.orig fs)) →
    (( ((birth copies capFine capReport).observe bank).isSome = true ∧ supp) ↔
      ((∀ i : Fin copies, s.Checks (fun k => bank (i.val*s.stride+k))
        (fun k => input i (fineIndex k)) (input i) (fun k => bank (cursor+k.val*copies+i.val))) ∧
       (∀ i : Fin copies, Pad (input i)) ∧
       ∀ (i : Fin copies) (w : {u : N.Site // cell u = v}), (rules w).passes
         (fun l => bank (i.val*s.stride+(GridBoxes.lane N cell v edgeID portID w l).val)) (use i) = true)) := by
  intro s input supp names
  let box := rows₀ capFine capReport
  have hs : s.stride = bottomStride s.orig capReport := rfl
  have su : s.used = count fs := rfl
  have sc : s.capFine = capFine := rfl
  have hbase := BottomRepeat.bornWith_accepts G channelID groupID v copies capFine s.stride box bank
  have ht := public_ties_iff (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID
    v copies capFine s.stride [box] bank
  have hl (h : supp) : ∀ r ∈ links 0 s.stride copies cursor (sidecar s.orig fs), r.Valid boxes bank := by
    rw [hs]
    exact fun r hr => h r (List.mem_append_left _ hr)
  have hn (h : supp) (i : Fin copies) := namedPass N cell siteID edgeID portID v rules bank boxes (use i)
    copies s.stride s.orig cursor i (hl h) (names i)
  have pd (i : Fin copies)
      (hpub : ∀ j : Fin (incoming G v), bank (i.val*s.stride+capFine+j.val) = input i j) :
      (∀ f ∈ GridPadding.factors pack v (padAddr capFine), (f.observe bank (i.val*s.stride) i.val).isSome = true) ↔
        Pad (input i) := by
    rw [← List.all_eq_true]
    apply GridPadding.factors_pass
    intro l
    simpa only [channelAddress,Nat.add_assoc] using hpub (ord (.inl ⟨l.1,l.2⟩))
  constructor
  · rintro ⟨ok,h⟩
    have hb := hbase.mp ok
    have hp := ht.mp hb.1
    refine ⟨fun i => accepted_checks N cell position pack width owner lane aligned siteID edgeID portID
      channelID groupID v rules copies capFine capReport cursor hf hc bank boxes i ok h,?_,?_⟩
    · intro i
      apply (pd i (hp i)).mp
      intro f hm
      exact hb.2 i i.isLt f (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hm)))
    · intro i
      apply (hn h i).mp
      intro f hm
      exact hb.2 i i.isLt f (List.mem_append_left _ (List.mem_append_left _ hm))
  · rintro ⟨checks,hpad,hfine⟩
    have hp (i : Fin copies) (j : Fin (incoming G v)) : bank (i.val*s.stride+capFine+j.val) = input i j := by
      simpa only [sc,Nat.add_assoc] using (checks i).2.2.1 j
    have h : supp := by
      apply (reportRows_valid bank boxes 0 s.orig capReport copies cursor fs s.reportFits).mpr
      intro i hi t htc
      by_cases hw : t < count fs
      · have hh := (checks ⟨i,hi⟩).2.2.2.1 ⟨t,hw⟩
        simpa only [stageValue,ite_eq_left hw,Nat.zero_add,hs,Nat.add_assoc] using hh
      · have htc' : t-count fs < capReport-count fs := by omega
        have hh := (checks ⟨i,hi⟩).2.2.2.2 (t-count fs) htc'
        have add : count fs+(t-count fs) = t := Nat.add_sub_of_le (Nat.le_of_not_lt hw)
        simpa only [stageValue,ite_eq_right hw,Nat.zero_add,hs,su,Nat.add_assoc,add] using hh
    refine ⟨hbase.mpr ⟨ht.mpr hp,?_⟩,h⟩
    intro i hi
    let c : Fin copies := ⟨i,hi⟩
    change ∀ f ∈ rows₀ capFine capReport, (f.observe bank (i*s.stride) i).isSome = true
    simp only [stored,wiring,List.forall_mem_append]
    refine ⟨⟨(hn h c).mpr (hfine c),⟨⟨?_,?_⟩,(pd c (hp c)).mpr (hpad c)⟩⟩,?_⟩
    · rw [← List.all_eq_true,fineTies_pass]
      intro j
      exact ((checks c).1 j).trans (by simpa only [Nat.add_assoc] using (hp c (fineIndex j)).symm)
    · rw [← List.all_eq_true,fineZeros_pass]
      exact (checks c).2.1
    · rw [← List.all_eq_true,reportZeros_pass]
      exact (checks c).2.2.2.2

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomPhysicalReads
section
/-! # Recovering the true conditioned fine-site inputs from a passing bottom box

The original fine-wire guesses occupy the first interval of each copy. The
remaining fine bits are the subwords selected by the concrete channel packing
and grouped external slot map. A verifier's named rule then reads exactly its
conditioned original table row, without interpreting a source name as a local
RAM address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes Inherited Diagonal.CellEntries
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ne np qe qa : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "ord" => sourceOrder G channelID groupID v
local notation "fineIndex" => publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v

/-- Physical one-copy public channel word at the site's canonical incidence positions. -/
noncomputable def channelRead (input : Fin (incoming G v) → Bool)
    (q : {q : Q // src q = v ∨ dst q = v}) (k : Fin H) := input (ord (.inl ⟨q,k⟩))

/-- The live original port reads its actual lane in the site's grouped exterior word. -/
noncomputable def argumentRead (input : Fin (incoming G v) → Bool)
    (p : {p : P // cell (N.attach p) = v}) (_ : Fin 1) :=
  input (ord (.inr ⟨⟨(lane p.val).1,(aligned p.val).trans p.property⟩,(lane p.val).2⟩))

local notation "a₀" => channelRead (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v
local notation "x₀" => argumentRead (src := src) (dst := dst) (H := H) N cell position width owner lane aligned channelID groupID v

/-- The fine supplied vector on the physical grouped input is exactly the
canonical decoder of the subwords needed by the fine cell. -/
theorem supplied_decoder (input : Fin (incoming G v) → Bool) :
    (fun k => input (fineIndex k)) =
      (suppliedWords N cell v edgeID portID).symm
        (publicWords cell position pack v (a₀ input) (x₀ input)) := by
  apply (suppliedWords N cell v edgeID portID).injective
  rw [Equiv.apply_symm_apply]
  funext u k
  change input (fineIndex (suppliedOrdinal N cell v edgeID portID u k)) = _
  rw [publicIndex_supplied]
  cases u <;> rfl

/-- Exact fine prefix of the old physical word array, after recovering the
free internal wire vector and the forced external subwords. -/
theorem prefix_physical (input : Fin (incoming G v) → Bool) (hidden : ∀ u, N.InsideAssignment cell u)
    (bank : ℕ → Bool) (off : ℕ)
    (guess : ∀ k : Fin (guessedSize N cell v), bank (off+k.val) = ((guessedWords N cell v edgeID).symm (hidden v)) k)
    (supply : ∀ k : Fin (suppliedSize N cell v), bank (off+(guessedSize N cell v+k.val)) = input (fineIndex k)) :
    ∀ k : Fin (GridBoxes.stride N cell v), bank (off+k.val) =
      physicalBits cell position hidden pack edgeID portID v (a₀ input) (x₀ input) k := by
  intro k
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := guessedSize N cell v) (n := suppliedSize N cell v)).surjective k
  cases j with
  | inl j =>
    simp only [physicalBits,copyBits,Equiv.symm_apply_apply,Sum.elim_inl]
    exact guess j
  | inr j =>
    simp only [physicalBits,copyBits,Equiv.symm_apply_apply,Sum.elim_inr]
    exact (supply j).trans (congrFun (supplied_decoder N cell position pack width owner lane aligned edgeID portID
      channelID groupID v input) j)

/-- Reading a named report from a source-major sidecar does not require any report
label to be a local RAM pointer. At each passing copy its original fine guard is
the genuine cell read for the extracted private wire assignment. -/
theorem named_guard_read (rules : ∀ u, Rule N u) (use : Port → Bool) (u : {u : N.Site // cell u = v})
    (input : Fin (incoming G v) → Bool) (hidden : ∀ c, N.InsideAssignment cell c)
    (bank : ℕ → Bool) (off : ℕ)
    (hread : ∀ k : Fin (GridBoxes.stride N cell v), bank (off+k.val) =
      physicalBits cell position hidden pack edgeID portID v (a₀ input) (x₀ input) k) :
    (rules u.val).passes (fun l => bank (off+(GridBoxes.lane N cell v edgeID portID u l).val)) use =
      cellRead cell position hidden pack (guard rules use) v u (a₀ input) (x₀ input) :=
  accepts_cellRead cell position hidden pack edgeID portID
    (fun u => .truth (fun r => (rules u).passes r use)) v u (a₀ input) (x₀ input) bank off 0 hread

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI
end
