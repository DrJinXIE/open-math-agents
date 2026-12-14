-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0390x0
import OAI.Fused.B0235x1
import OAI.Computability.BorderVNP.CellPacketGeometryStoredCost
import OAI.Fused.B0375x1
import OAI.Fused.B0360
import OAI.Fused.B0326
import OAI.Fused.B0299x2
import OAI.Fused.B0243x0
import OAI.Computability.BorderVNP.DiagonalPhysicalMeanOwner
import OAI.Fused.B0367x2
import OAI.Fused.B0353x0
import OAI.Fused.B0298x0
import OAI.Fused.B0380x0
import OAI.Fused.B0322x3
import OAI.Fused.B0368x0
import OAI.Fused.B0356
import OAI.Fused.B0381x1
import OAI.Fused.B0375x0

-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryHistoryCells
section
/-! # Removing inactive and non-anchor slots from a real cell's grouped source rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited Packing.BankPacket Packing.Word FrozenTape LiveWords SiteWords
open private filter_flat from OAI.Fused.B0390x0

variable {a C cap d t : ℕ} {R B U V E Orig : Type}

private theorem truncate {A : Type*} {n : ℕ} (room : a≤n) (f : Fin n → List A) (g : Fin a → List A)
    (small : ∀ i : Fin a, f (i.castLE room)=g i) (large : ∀ i : Fin n, (a ≤ i.val) → f i=[]) :
    (List.finRange n).flatMap f = (List.finRange a).flatMap g := by
  obtain ⟨tail,rfl⟩ := Nat.exists_eq_add_of_le room
  rw [List.flatMap_def,List.flatMap_def,← List.ofFn_eq_map,← List.ofFn_eq_map,List.ofFn_add,List.flatten_append]
  have head : (fun i : Fin a => f (i.castLE room)) = g := funext small
  have rest : (fun i : Fin tail => f (Fin.natAdd a i)) = fun _ => [] := by
    funext i
    apply large
    simp
  rw [head,rest]
  simp

variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
variable (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
local notation3 "G₀" => directory S L boxes sh lh priv rep args x y cells off box

private theorem anchor_owner (j : Fin a) : (G₀).owner (anchorSlot S L j) = (cells j).castSucc := by
  change (siteOf x y ((roster a S L).get (anchorSlot S L j))).elim _ _ = _
  rw [anchorSlot_get]
  rfl

private theorem hole_owner : (G₀).owner (holeSlot a S L) = Fin.last C := by
  change (siteOf x y ((roster a S L).get (holeSlot a S L))).elim _ _ = _
  rw [holeSlot_get]
  rfl

private theorem rows_beyond (i : Fin (roster a S L).length) (hi : a < i.val) : (G₀).rows i=[] := by
  change ((List.finRange _).filter _).flatMap _ = _
  have empty : ((List.finRange (roster a S L).length).filter fun z => decide (anchor S L x y z=i))=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro z _ eqn
    have h := congrArg Fin.val (of_decide_eq_true eqn)
    unfold anchor at h
    cases key : siteOf x y ((roster a S L).get z) with
    | none => simp only [key,Option.elim_none,holeSlot] at h; omega
    | some j => simp only [key,Option.elim_some,anchorSlot] at h; omega
  rw [empty,List.flatMap_nil]

/-- At a real cell only anchor rows contribute, in exactly the original
physical site-ID order. All dynamically assigned chronological piece slots
have been emptied by regrouping. -/
theorem cell_rows (c : Fin C) :
    (G₀).cellRecords c.castSucc =
      (owned c cells (List.finRange a)).flatMap (fun j => (G₀).rows (anchorSlot S L j)) := by
  let G := G₀
  change ((List.finRange (roster a S L).length).filter (fun i => decide (G.owner i=c.castSucc))).flatMap G.rows =
    ((List.finRange a).filter (fun i => decide (cells i=c))).flatMap _
  rw [filter_flat,filter_flat]
  have room : a ≤ (roster a S L).length := by simp [roster]
  apply truncate room
  · intro j
    change (if decide (G.owner (anchorSlot S L j)=c.castSucc) then _ else []) = _
    rw [anchor_owner]
    simp only [Fin.castSucc_inj,decide_eq_true_eq]
    rfl
  · intro i hi
    by_cases hole : i.val=a
    · have eqn : i=holeSlot a S L := Fin.ext hole
      rw [eqn,hole_owner]
      have ne : Fin.last C ≠ c.castSucc := by intro h; have h' := congrArg Fin.val h; simp at h'; omega
      simp [ne]
    · have past : a < i.val := by omega
      rw [rows_beyond S L boxes sh lh priv rep args x y cells off box i past]
      simp

/-- Real cells retain exactly the anchor box tables. Opaque original keys and
known paid factors therefore use the same ordinal prefix as the final network. -/
theorem cell_boxes (c : Fin C) :
    (G₀).cellBoxes c.castSucc = (owned c cells (List.finRange a)).flatMap boxes := by
  let G := G₀
  change ((List.finRange (roster a S L).length).filter (fun i => decide (G.owner i=c.castSucc))).flatMap G.boxes = _
  rw [filter_flat]
  let feed (z : Slot a R U) : List (Source.Box Orig) :=
    if (siteOf x y z).elim (Fin.last C) (fun j => (cells j).castSucc) = c.castSucc
    then z.elim boxes (fun _ => []) else []
  change (List.finRange (roster a S L).length).flatMap (fun i => if decide _ then _ else []) = _
  have same (i : Fin (roster a S L).length) :
      (if decide (G.owner i=c.castSucc) then G.boxes i else []) = feed ((roster a S L).get i) := by
    change (if decide _ then _ else []) = if _ then _ else []
    simp only [decide_eq_true_eq]
    rfl
  refine (List.flatMap_congr (fun i _ => same i)).trans ?_
  have he := congrArg (List.flatMap feed) (List.map_get_finRange (roster a S L))
  simp only [List.flatMap_map] at he
  rw [he]
  have skip (z : Option (R ⊕ U)) : feed (.inr z) = [] := by simp [feed]
  have take (j : Fin a) : feed (.inl j) = if cells j=c then boxes j else [] := by simp [feed,siteOf]
  simp [roster,List.flatMap_map,skip,take,owned,filter_flat]

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryHistoryLiteralFits
section
/-! # Width of the true history counts and hardwired public scalar literals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open CellSparse CellSparse.Packet Packing.Inherited FrozenTape LiveWords SiteWords
open private factor_fields small_list from OAI.Fused.B0235x1
open private group reportAtoms rowAtoms from OAI.Fused.B0355x0
open private roster_sum box_sum from OAI.Fused.B0390x0

variable {a C cap w d t : ℕ} {R B U V E Orig : Type}

private def scalarBound {A : Type} (w : ℕ) : Atom A C → Prop
  | .literal n => n<2^w
  | _ => True

private theorem group_bound {A K X : Type} (xs : List X) (own : X → K) (f : X → List (Atom A C))
    (ok : ∀ i ∈ xs, ∀ z ∈ f i, scalarBound w z) :
    ∀ z ∈ group xs own f, scalarBound w z.2 := by
  intro z hz
  obtain ⟨i,hi,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
  exact ok i hi v hv

/-- Only the known-box natural words and the report-list arities enter the fixed
scalar literals. Dynamic site, count, and record pins require no literal width premise. -/
theorem LiveWords.Template.literal_fits {s : ℕ} {I : Type} (T : Template E I Orig s C)
    (boxes : ∀ i n, n ∈ boxWords (T.boxes i) → n<2^w)
    (rep : ∀ c, (T.reports c).length<2^w) (vector : ∀ c r, r∈T.reports c → r.length<2^w) :
    ∀ i : Fin T.atoms.length, ∀ n, T.atoms[i.val].2=.literal n → n<2^w := by
  have ok : ∀ z ∈ T.atoms, scalarBound w z.2 := by
    simp only [Template.atoms,List.forall_mem_append]
    refine ⟨⟨⟨⟨group_bound _ _ _ ?_,group_bound _ _ _ ?_⟩,group_bound _ _ _ ?_⟩,group_bound _ _ _ ?_⟩,
      group_bound _ _ _ ?_⟩
    · simp [scalarBound]
    · intro i _ v hv
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hv
      exact boxes i n hn
    · simp [scalarBound]
    · intro i _ v hv
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
      trivial
    · intro c _ z hz
      rcases List.mem_cons.mp hz with rfl | rest
      · exact rep c
      · obtain ⟨r,hr,hz⟩ := List.mem_flatMap.mp rest
        rcases List.mem_cons.mp hz with rfl | h
        · exact vector c r hr
        · obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
          trivial
  intro i n hn
  have hb := ok _ (List.getElem_mem i.isLt)
  rwa [hn] at hb

/-- Literal widths of public box words follow from the factor fields and the
one-copy factor count. The proof has no premise on the opaque delivered data. -/
theorem known_words_fit (xs : List (Source.Box Orig)) {bound : ℕ}
    (small : bound<2^w) (three : 3<2^w)
    (known : ∀ fs, Sum.inl fs∈xs → fs.length ≤ bound ∧ ∀ f∈fs, FactorFields f bound) :
    ∀ n ∈ boxWords xs, n<2^w := by
  intro n hn
  obtain ⟨part,hm,member⟩ := List.mem_flatMap.mp hn
  obtain ⟨b,hb,part_eq⟩ := List.mem_map.mp hm
  subst part
  cases b with
  | inr i => cases member
  | inl fs =>
    obtain ⟨hlen,hfields⟩ := known fs hb
    exact (small_list factor fs hlen (fun f hf => factor_fields f (hfields f hf)) n member).trans_lt
      (max_lt three small)

namespace History

variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
variable (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)

local notation3 "T₀" => template S L boxes sh lh priv rep
local notation3 "G₀" => directory S L boxes sh lh priv rep args x y cells off box

private theorem total_le {n C : ℕ} (own : Fin n → Fin C) (weights : Fin n → ℕ) (c : Fin C) :
    total own weights c ≤ ∑ i, weights i :=
  Finset.sum_le_sum (fun i _ => by split <;> simp)

/-- Every real and skipped cell fits both list-count words once the global
physical box count and the total frozen and final row-slot count fit. -/
theorem cell_counts_fit (boxRoom : (∑ i, (boxes i).length) < 2^w)
    (rowRoom : S.rows.length+L.rows.length < 2^w) (c : Fin (C+1)) :
    ((G₀).cellBoxes c).length<2^w ∧ ((G₀).cellRecords c).length<2^w := by
  let owner := cellOf S L x y cells
  let vals := fun i : Fin (roster a S L).length => scalarArgs (cap := cap) S L x y off box ((roster a S L).get i)
  let D := (T₀).directory owner args vals
  change (D.cellBoxes c).length < _ ∧ ((D.regroup (anchor S L x y)).cellRecords c).length < _
  rw [D.regroup_counts _ rfl (anchored S L x y cells) c]
  constructor
  · change ((owned c owner (List.finRange _)).flatMap (T₀).boxes).length < _
    rw [←merged_length]
    apply (total_le owner _ c).trans_lt
    rwa [box_sum S L boxes sh lh priv rep List.length rfl]
  · change ((owned c owner (List.finRange _)).flatMap D.rows).length < _
    rw [←merged_length]
    apply (total_le owner _ c).trans_lt
    have len (i) : (D.rows i).length = (format (a := a) S L sh lh ((roster a S L).get i)).length := List.length_map ..
    simp only [len]
    rw [roster_sum S L (fun v => (format S L sh lh v).length)]
    simpa [format,List.map_const'] using rowRoom

/-- Literal-fit specialization at the actual chronological site roster; padded row
slots emit no box literals of their own. -/
theorem literal_fits (known : ∀ i n, n ∈ boxWords (boxes i) → n<2^w)
    (reports : ∀ c, (rep c).length<2^w) (vectors : ∀ c r, r∈rep c → r.length<2^w) :
    ∀ i : Fin (T₀).atoms.length, ∀ n, (T₀).atoms[i.val].2=.literal n → n<2^w := by
  apply (T₀).literal_fits _ reports vectors
  intro i n hn
  change n ∈ boxWords (((roster a S L).get i).elim boxes (fun _ => [])) at hn
  cases e : (roster a S L).get i with
  | inl v => rw [e] at hn; exact known v n hn
  | inr v => rw [e] at hn; simp [boxWords] at hn

end History
end CellPacketGeometry

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryStoredFits
section
/-! # Arithmetic width of the positional frozen-row decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket.Stored

open Inherited CellSparse Word
open private portAt routeAt from OAI.Fused.B0378x0
open private portWords routeWords from OAI.Fused.B0290

variable {I : Type*} {w : ℕ}

private theorem nodes_pos (e : WidthExpr I) : 0<e.nodes := by cases e <;> simp [WidthExpr.nodes]

private theorem leaf_fits (e : WidthExpr I) (x : I → ℕ) (leaf : e.nodes=1) :
    e.Fits w x ↔ e.eval x < 2^w := by
  cases e with
  | const | field => rfl
  | binary op l r =>
    have := nodes_pos l
    simp only [WidthExpr.nodes] at leaf
    omega

private theorem shape_bounded (s : Shape) (f : ℕ → WidthExpr I) (x : I → ℕ)
    (operands : ∀ i, (f i).eval x < 2^w) (three : 3<2^w)
    (arities : ∀ h r, s=.profile h r → h<2^w ∧ r<2^w) :
    ∀ e ∈ (s.code f).words, e.eval x < 2^w := by
  have h₀ : 0 < 2^w := by omega
  have h₁ : 1 < 2^w := by omega
  have h₂ : 2 < 2^w := by omega
  cases s with
  | zero | equal | box =>
    simp [Shape.code,RecordCode.words,portAt,portWords,WidthExpr.eval,operands,h₁,h₂]
  | profile h r =>
    obtain ⟨hh,hr⟩ := arities h r rfl
    simp [Shape.code,RecordCode.words,portAt,portWords,routeAt,routeWords,WidthExpr.eval,three,operands,hh]
    intro e he
    rcases he with ⟨j,rfl⟩ | rfl | ⟨j,hj⟩
    · exact operands _
    · exact hr
    · rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact operands _

private theorem decoded_arities (ts : List Kind) (h r : ℕ) (eqn : decodeShape ts = .profile h r) :
    h ≤ ts.length ∧ r ≤ ts.length := by
  unfold decodeShape at eqn
  split at eqn
  · cases eqn
  · split at eqn
    · cases eqn
      have := List.count_le_length (a := Kind.bitAddress) (l := ts)
      omega
    · split at eqn <;> cases eqn

/-- Decoding any tag stream reads bounded input fields and bounded constructor
constants. The fallback for malformed tags has the same width bound. -/
theorem fromTags_bounded (ts : List Kind) (pin : Fin ts.length → I) (x : I → ℕ)
    (inputs : ∀ j, x (pin j) < 2^w) (three : 3<2^w) (len : ts.length < 2^w) :
    ∀ e ∈ (fromTags ts pin).words, e.eval x < 2^w := by
  apply shape_bounded
  · intro i
    unfold fieldOf
    split
    · exact inputs _
    · exact Nat.two_pow_pos _
  · exact three
  · intro h r eqn
    obtain ⟨hh,hr⟩ := decoded_arities ts h r eqn
    exact ⟨hh.trans_lt len,hr.trans_lt len⟩

/-- An unplaced row consists of leaves, so its bounded evaluated words fit at
every intermediate arithmetic node. -/
theorem fromTags_word_fits (ts : List Kind) (pin : Fin ts.length → I) (x : I → ℕ)
    (inputs : ∀ j, x (pin j) < 2^w) (three : 3<2^w) (len : ts.length < 2^w) :
    ∀ e ∈ (fromTags ts pin).words, e.Fits w x := fun e he =>
  (leaf_fits e x (fromTags_nodes ts pin e he)).mpr (fromTags_bounded ts pin x inputs three len e he)

/-- Each relocated word is a leaf or one addition of two nonnegative leaves.
A bound on its actual serialized value therefore bounds all of its intermediates. -/
theorem placed_word_fits (ts : List Kind) (pin : Fin ts.length → I) (off box : I) (x : I → ℕ)
    (e : WidthExpr I) (he : e ∈ ((fromTags ts pin).placed (.field off) (.field box)).words)
    (output : e.eval x < 2^w) : e.Fits w x := by
  rw [RecordCode.placed_words] at he
  obtain ⟨⟨k,v⟩,hm,rfl⟩ := List.mem_map.mp he
  have hv : v ∈ (fromTags ts pin).words := by rw [←markedCode_words]; exact List.mem_map_of_mem hm
  have leaf := leaf_fits (w := w) v x (fromTags_nodes ts pin v hv)
  cases k <;> simp only [moved,WidthExpr.eval,WidthExpr.Fits,Op.apply,leaf] at output ⊢ <;> omega

/-- Zero offsets leave every evaluated scalar at its unplaced value. Inactive
slots thus need only the original raw word and immutable schema widths. -/
theorem placed_zero_fits (ts : List Kind) (pin : Fin ts.length → I) (off box : I) (x : I → ℕ)
    (hz : x off=0) (hb : x box=0) (inputs : ∀ j, x (pin j)<2^w) (three : 3<2^w) (len : ts.length<2^w) :
    ∀ e ∈ ((fromTags ts pin).placed (.field off) (.field box)).words, e.Fits w x := by
  intro e he
  apply placed_word_fits _ _ _ _ _ e he
  rw [RecordCode.placed_words] at he
  obtain ⟨⟨k,v⟩,hm,rfl⟩ := List.mem_map.mp he
  have hv : v ∈ (fromTags ts pin).words := by rw [←markedCode_words]; exact List.mem_map_of_mem hm
  cases k <;> simpa only [moved,WidthExpr.eval,Op.apply,hz,hb,Nat.zero_add] using
    fromTags_bounded ts pin x inputs three len v hv

end Packing.BankPacket.Stored

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalCubeRawTapes
section
/-! # Actual selector-dependent routed payloads and flat private cell work bits

The flat private vector of each cell starts with its internal cables and
then carries all inherited work slabs. These slabs include every underlying
bottom choice and every value tested by the stored sparse directory. Reading
them at their numbered site intervals is inverse to constructing the raw
private vector, before any field value or sign has been discarded.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldSiteDirectory

open Crossing Packing.CellAddresses BorderVNP.Cube BorderVNP.Cube.Physical Physical.NativeAssignments
open scoped BigOperators Classical

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

variable {D m teams : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] {T : N.Tables F} (S : FieldSiteDirectory N T) (L : FieldPacketPlan N F)
  (siteID : N.Site ↪ Fin m)
  (owners : (Packet L.dimension L.alphabet L.blocks → Selector L.dimension L.alternatives L.copies) →
    Fin L.alphabet → Fin teams)

/-- The true size of each inherited work slab. -/
abbrev workWidth (v : N.Site) := (S.site v).work

/-- Every bit of the actual flat private region of each cell. -/
abbrev FlatWork := ∀ c : L.Cell, Fin (externalBase N L.cell c S.workWidth) → Bool

/-- Read the unique inherited work word at its real local site interval. -/
noncomputable def workOfFlat (raw : S.FlatWork L) : S.Work := fun v =>
  siteWords N L.cell (L.cell v) siteID S.workWidth
    (privateStaging N L.cell S.workWidth (L.cell v) (raw (L.cell v))) ⟨v,rfl⟩

/-- In each cell the private suffix of the real tape recovers all its
sites' private work vectors at their physical slab offsets. -/
theorem workOfFlat_cell (raw : S.FlatWork L) (c : L.Cell) (v : {v : N.Site // L.cell v = c}) :
    S.workOfFlat L siteID raw v.val =
    siteWords N L.cell c siteID S.workWidth (privateStaging N L.cell S.workWidth c (raw c)) v := by
  rcases v with ⟨v,hv⟩
  subst c
  rfl

/-- One assignment of the actual shared and co-located payload lanes and
one independent physical work vector per cell. -/
abbrev RoutedRaw :=
  Routed (b := L.bitWidth) (s := L.supply) owners × S.FlatWork L

/-- The entire raw field evaluator choice space is the product of the
original site work vectors and all independently assigned post-cube bits. -/
noncomputable def routedRawEquiv : S.RoutedRaw L owners ≃ (S.Work × L.Path) := by
  let expected (work : S.Work) (_ : Routed (b := L.bitWidth) (s := L.supply) owners) :
      Expected N L.cell S.workWidth := fun _ _ v => work v.val
  let extract (_ : Routed (b := L.bitWidth) (s := L.supply) owners) (raw : S.FlatWork L) :=
    S.workOfFlat L siteID raw
  let checked : S.RoutedRaw L owners ≃ CheckedCells N L.cell siteID S.workWidth owners expected extract :=
    { toFun := fun ⟨q,raw⟩ => ⟨q,raw,fun c => funext (fun v => (S.workOfFlat_cell L siteID raw c v).symm)⟩
      invFun := fun ⟨q,raw⟩ => ⟨q,raw.val⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply checked.trans
  apply NativeAssignments.checkedPathEquiv N L.cell S.edgeID siteID S.workWidth owners expected extract
  intro q work raw
  funext v
  exact congrFun (raw.property (L.cell v)) ⟨v,rfl⟩

private theorem sum_prod_explicit {A B K : Type*} [AddCommMonoid K]
    (a : Fintype A) (b : Fintype B) (c : Fintype (A × B)) (f : A × B → K) :
    (∑ i ∈ @Finset.univ A a, ∑ j ∈ @Finset.univ B b, f (i,j)) =
      ∑ v ∈ @Finset.univ (A × B) c, f v := by
  let := a
  let := b
  refine (Fintype.sum_prod_type f).symm.trans ?_
  exact congrArg (fun inst : Fintype (A × B) => ∑ v ∈ @Finset.univ _ inst, f v)
    (Subsingleton.elim _ c)

/-- The sum over actual flat local private vectors and selector-dependent
payloads equals the field tensor on all independently supplied port values. -/
theorem value_eq_raw_sum (x : Ports bits) :
    N.value T x = ∑ raw : S.RoutedRaw L owners,
      let a := S.routedRawEquiv L siteID owners raw
      S.pathValue L x a.2 a.1 := by
  rw [L.value_eq_sum T x]
  calc
    (∑ a : L.Path, L.weight T x a) =
        ∑ a : L.Path, ∑ work : S.Work, S.pathValue L x a work :=
      Finset.sum_congr rfl (fun a _ => S.weight_eq_sum L x a)
    _ = ∑ work : S.Work, ∑ a : L.Path, S.pathValue L x a work := Finset.sum_comm
    _ = ∑ p : S.Work × L.Path, S.pathValue L x p.2 p.1 := sum_prod_explicit _ _ _ (fun p : S.Work × L.Path => S.pathValue L x p.2 p.1)
    _ = _ := ((S.routedRawEquiv L siteID owners).sum_comp (fun p => S.pathValue L x p.2 p.1)).symm

end FiniteDiagonal.FieldSiteDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalCubeRawGrid
section
/-! # The field diagonal sum on the physical evaluator's complete raw choices

The owner schedule for a profile depends on the minimum cut of its selected
packets, the actual incoming data, and their public product labels. Each
term retains its own routed payloads and all bits of each cell's flat private
vector, before filtering any checks or combining any signs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] {T : N.Tables F}

/-- The public numbered site rows and the incoming deliveries used by the
actual greedy assignment of groups to teams. -/
structure FieldRawLayout (L : FieldPacketPlan N F) (S : FieldSiteDirectory N T) where
  /-- Number of site slots in the public frame. -/
  sites : ℕ
  /-- Real public ordering of the inherited work regions. -/
  siteID : N.Site ↪ Fin sites
  /-- The operands delivered to cells after the incoming index checks. -/
  Operand : Type
  finiteOperand : Fintype Operand
  /-- The cell receiving each operand. -/
  recv : Operand → L.Cell
  /-- Number of incoming bits for each delivered operand. -/
  dataWidth : Operand → ℕ

attribute [instance] FieldRawLayout.finiteOperand

namespace FieldRawLayout

variable {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T} (V : FieldRawLayout L S)

/-- Team owner computed by the real first-minimum-cut and greedy group schedule. -/
def owners (R : ℕ) (select : Packet L.dimension L.alphabet L.blocks → Selector L.dimension L.alternatives L.copies) :
    Fin L.alphabet → Fin (R+1) :=
  greedyOwner R L.bitWidth L.supply L.label V.recv V.dataWidth select

/-- Raw routed payload choices and the complete private wire and work bits. -/
abbrev Raw (R : ℕ) := S.RoutedRaw L (V.owners R)

/-- Each full raw choice array reconstructs its work bits and physical cube assignment. -/
noncomputable def read (R : ℕ) : V.Raw R ≃ (S.Work × L.Path) :=
  S.routedRawEquiv L V.siteID (V.owners R)

end FieldRawLayout
end FiniteDiagonal

namespace FinitePrewire

open Crossing Packing ParseBatch.Prewire TeamContraction FieldTeam FiniteDiagonal
open scoped BigOperators Classical

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {D R r t d link inner n b K h : ℕ} {Edge : Type} [Fintype Edge]
  {F : Type*} [Field F] [Fintype F]
  (G : Wiring R r t d link inner n Edge)
  (teams : PackPorts Unit b K h ≃ Fin (R+1))
  (H : ProfileSum (ValuedPack F D (packWidth (fun _ : Fin r × Fin (publicWidth G) => 1) b K h)))
  (plans : ∀ i : H.Index, FieldPacketPlan (H.term i).1 F)
  (dirs : ∀ i : H.Index, FieldSiteDirectory (H.term i).1 (H.term i).2)
  (frames : ∀ i : H.Index, FieldRawLayout (plans i) (dirs i))

/-- Each complete raw term has one exterior assignment, one adaptive history
and the data choices of that history's real cell and cube layout. -/
abbrev GridRawTerm (R r link : ℕ) {P : Type} [Fintype P] {bits : P → ℕ}
    (H : ProfileSum (ValuedPack F D bits)) (plans : ∀ i : H.Index, FieldPacketPlan (H.term i).1 F)
    (dirs : ∀ i : H.Index, FieldSiteDirectory (H.term i).1 (H.term i).2)
    (frames : ∀ i : H.Index, FieldRawLayout (plans i) (dirs i)) :=
  (Exterior R r link → Bool) × (i : H.Index) × (frames i).Raw R

/-- Product of every scalar/sign observation and every selected cube vertex on these literal bits. -/
noncomputable def rawValue (pin : Fin d → Bool) (raw : GridRawTerm R r link H plans dirs frames) : F :=
  let i := raw.2.1
  let a := (frames i).read R raw.2.2
  (dirs i).pathValue (plans i) (historyPorts G teams pin raw.1) a.2 a.1

omit [Fintype Edge] [Fintype F] in
/-- Summing all raw private bits contracts the real sparse tables at the
independently opened host ends, then sums the ordinary cube expansion. -/
theorem sum_rawValue (pin : Fin d → Bool) :
    (∑ raw : GridRawTerm R r link H plans dirs frames, rawValue G teams H plans dirs frames pin raw) =
      ∑ a : GridAssignedTerm R r link H, gridAssignedWeight G teams H pin a := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine Finset.sum_congr (Finset.ext fun _ => by simp) fun ext _ => ?_
  rw [Fintype.sum_sigma,Fintype.sum_sigma]
  refine Finset.sum_congr (Finset.ext fun _ => by simp) fun i _ => ?_
  exact ((dirs i).value_eq_raw_sum (plans i) (frames i).siteID ((frames i).owners R)
    (historyPorts G teams pin ext)).symm

/-- The substituted tensor is the field sum on the actual layout's raw
assignments, including the complete, possibly nondeterministic private tapes. -/
theorem field_contraction_eq_raw_values
    (B : ValuedPack F D (fun _ : Fin r × Fin (publicWidth G) => 1)) (pin : Fin d → Bool)
    (computes : ∀ ext team, B.tensor (fun p _ => publicBits G team pin ext p) = fieldValue G F pin ext team)
    (expand : ∀ ports, (unshortened B b K h).tensor ports = ∑ i, (H.term i).tensor ports) :
    fieldContraction G F pin = ∑ raw : GridRawTerm R r link H plans dirs frames,
      rawValue G teams H plans dirs frames pin raw :=
  (field_contraction_eq_grid_assignments G teams H B pin computes expand).trans
    (sum_rawValue G teams H plans dirs frames pin).symm

end FinitePrewire

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalCubeMeanOwner
section
/-! # Ownership of the finite-field terms on the true public mean-label placement -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldPacketPlan

open Crossing _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical Diagonal
open scoped Classical

variable {D m d sites : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {F : Type*} [Field F]
  {Cell A : Type} [Fintype Cell] [DecidableEq Cell] [Fintype A]
  (N : Network D P bits) (cell : N.Site → Cell)
  (recv : A → Cell) (width : A → ℕ) (ord : N.CrossingEdge cell ≃ Fin m)
  (cs : List Cell) (distinct : cs.Nodup) (cover : cs.toFinset = Finset.univ)
  (cube : FixedCube F) (hd : 0 < d) {W : ℝ} {M : ℕ}
  (budget : PackedLabelBudget N cell recv width W M (d^(cube.pred+1)))
  {T : N.Tables F} (directory : FieldSiteDirectory N T) (siteID : N.Site ↪ Fin sites)

local notation "blocks" => blocksFor W (cube.h*cube.b) (d^(cube.pred+1))
local notation "label" => meanPackedLabel N cell recv width cs cube.pred d hd
local notation "plan" => meanPlan N cell recv width ord cs distinct cover cube hd budget

/-- The site's real tape enumeration and the native incoming data rows form
the public field frame of the very same mean-labelled cube placement. -/
noncomputable def meanFrame : FieldRawLayout plan directory where
  sites := sites
  siteID := siteID
  Operand := A
  finiteOperand := inferInstance
  recv := recv
  dataWidth := width

/-- The actual selected cube's owner in a field term equals the deterministic
group allocator computed from the selector and its own compact data rows. -/
theorem meanFrame_owners (R : ℕ) (select : Packet cube.pred d blocks → Selector cube.pred cube.copies cube.h) :
    (meanFrame N cell recv width ord cs distinct cover cube hd budget directory siteID).owners R select =
      greedyOwner R cube.b cube.width label recv width select := rfl

/-- The words in the native owner bank name the teams used by the public
finite-field path sum, even when the physical cell numbers are permuted. -/
theorem meanFrame_owner_stored {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
    (cells : Cell ≃ Fin l.cells) (hg : 0 < l.groups)
    (initial : PackedLabelBudget N cell recv width W M (l.groups^(cube.pred+1)))
    (schedule : GroupWeights.ScheduleResult l teams orig mem)
    (select : Packet cube.pred l.groups (blocksFor W (cube.h*cube.b) (l.groups^(cube.pred+1))) →
      Selector cube.pred cube.copies cube.h)
    {decl : LengthDeclaration cube.pred l.groups} (pass : passesLengths cube.b cube.width select decl)
    (physical : GroupWeights.PhysicalImage l orig (blocksFor W (cube.h*cube.b) (l.groups^(cube.pred+1)))
      cube.b cube.copies cube.h decl (meanPackedLabel N cell recv width cs cube.pred l.groups hg ∘ cells.symm)
      (cells ∘ recv) width) (g : Fin l.groups) :
    mem (teams.owners+g.val) = ((meanFrame N cell recv width ord cs distinct cover cube hg initial directory siteID).owners teams.r select g).val := by
  have stored := greedyOwner_stored schedule select pass _ _ _ physical g
  rwa [CellEntries.PacketPlacement.greedyOwner_reindex cells] at stored

end FiniteDiagonal.FieldPacketPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeBanks
section
/-! # Routed finite-field paths in the native packet banks

A chronological team tape, a common strict-row word, and an owned table
lookup all use the same distributed assignment. The selector and incident
wires of the lookup are read from the path reconstructed by the finite-field
diagonal bijection. A single vertex is indexed by its packet and cube corner.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.Tally Padding.Banks
open RoutingISA VPVNP.BurstRAM VPVNP.MotifBase DiagonalTallyPacketEmit
open scoped Classical

variable {D R w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R)

local notation "Packets" => Packet L.dimension L.alphabet L.blocks
local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "path" => Prod.snd (V.read R raw)

/-- The true physical scatter data obtained by reading the routed raw choices. -/
noncomputable def bankData (packetBase singleBase : ℕ) :
    Padding.Banks.Data L.dimension L.alphabet L.blocks L.bitWidth L.copies L.alternatives L.supply :=
  Assignment.bankData raw.1.2 packetBase singleBase

/-- The table lookup for this actual packet and cube corner, using the very
selector, antipodal end words and edge words in the reconstructed field path. -/
noncomputable def visit (packetBase : ℕ) (p : Packets) (v : Vertex (L.dimension+1)) :
    Visit L.dimension L.bitWidth L.copies L.alternatives L.supply :=
  ⟨OwnedVertex.bankAt packetBase (bankWidth L.dimension L.bitWidth L.copies L.alternatives L.supply) p,
    path.2.2.2.1 p,v,path.2.2.1 p,path.2.2.2.2 p⟩

/-- Redistributing the reconstructed physical path returns exactly the original
selector tuple and all of its routed bits, including the co-located rows. -/
theorem read_routed :
    ((Assignment.adaptivePathEquiv N L.cell L.dimension L.alphabet L.blocks L.bitWidth
      L.copies L.alternatives L.supply (V.owners R)) path).2 = raw.1 := by
  let E := Assignment.adaptivePathEquiv N L.cell L.dimension L.alphabet L.blocks L.bitWidth
    L.copies L.alternatives L.supply (V.owners R)
  change (E (E.symm (_,raw.1))).2=raw.1
  rw [E.apply_symm_apply]

/-- Actual singleton contents are the independently assigned singleton lanes in the
same reconstructed path used for the inherited cell and packet weights. -/
theorem bank_single (packetBase singleBase : ℕ) (z : SingleSlot L.dimension L.alphabet L.blocks (L.copies*L.bitWidth)) :
    (V.bankData R raw packetBase singleBase).value z.1.val z.2 = path.2.1 z :=
  SingleRowData.extendSlots_apply (fun q => Assignment.lookup raw.1.2 (.inl q)) z

/-- A successful native scatter of this vertex is the physical bank read by
the exact diagonal table visit, at all locally attached ends and incident edges. -/
theorem visit_bank (packetBase singleBase : ℕ) (m : Memory w) (p : Packets) (v : Vertex (L.dimension+1)) :
    (V.bankData R raw packetBase singleBase).Holds m (.vertex p v) ↔
    let z := V.visit R raw packetBase p v
    VertexAt m z.base z.selector z.vertex z.ends z.supply := Iff.rfl

/-- The finite-field lookup at this physical address returns the actual factor
of the selected packet network at the indexed corner. -/
theorem visit_value (packetBase : ℕ) (p : Packets) (v : Vertex (L.dimension+1)) :
    L.table p ((V.visit R raw packetBase p v).entry D) =
      (packetNetwork D L.bitWidth L.supply (path.2.2.2.1 p)).read (packetTables (L.table p) D (path.2.2.2.1 p))
        (path.2.2.2.2 p) (path.2.2.1 p) v := rfl

/-- Exact assignment of each returned vertex word to the symbol's greedy owner. -/
theorem visit_of_owned (packetBase singleBase : ℕ) (m : Memory w) (team : Fin (R+1))
    (views : ∀ x, V.owners R raw.1.1 (x.row axis).1=team → (V.bankData R raw packetBase singleBase).Holds m x)
    (p : Packets) (v : Vertex (L.dimension+1)) (owned : V.owners R raw.1.1 (vertexLabel p v axis)=team) :
    let z := V.visit R raw packetBase p v
    VertexAt m z.base z.selector z.vertex z.ends z.supply :=
  (V.visit_bank R raw packetBase singleBase m p v).mp (views (.vertex p v) ((View.vertex_row_owner axis p v).symm ▸ owned))

/-- The actual native selector-dependent shared and private words of the entire
field path agree with encoding its original routed choices. -/
theorem read_tapes :
    ((pathWordsEquiv N L.cell L.dimension L.alphabet L.blocks L.bitWidth L.copies L.alternatives L.supply (V.owners R)) path).2 =
      ⟨raw.1.1,nativeWordsEquiv L.bitWidth L.supply raw.1.1 axis (V.owners R raw.1.1) raw.1.2⟩ := by
  let enc := Equiv.sigmaCongrRight (fun u => nativeWordsEquiv L.bitWidth L.supply u
    (chosen L.bitWidth L.supply u) (V.owners R u))
  exact congrArg enc (V.read_routed R raw)

/-- The word on each shared row contains its selected crossing wires once. -/
theorem shared_tape (pair : Symbols L.alphabet) :
    (((nativeWordsEquiv L.bitWidth L.supply raw.1.1 axis (V.owners R raw.1.1)) raw.1.2).1 pair).val =
      commonCrossings L.bitWidth axis pair raw.1.1 path.2.2.2.2 path.2.1 :=
  nativeWordsEquiv_shared raw.1.2 pair

/-- The actual native dispatcher consumes the chronological team word supplied by
the same shared/private equivalence, even if both sides are on this team. -/
theorem team_tape (team : Fin (R+1)) (l : TeamRowPrepare.Layout) (dim : l.d=L.alphabet)
    (id : l.teamID=team.val) (packetBase singleBase : ℕ) :
    (((nativeWordsEquiv L.bitWidth L.supply raw.1.1 axis (V.owners R raw.1.1)) raw.1.2).2 team).val =
      TeamRows.choices l (TeamRows.wordOwner (Fin.val ∘ V.owners R raw.1.1))
        ((V.bankData R raw packetBase singleBase).privateTapeAt l) :=
  nativeWordsEquiv_teamRows ⟨Fin.val,Fin.val_injective⟩ raw.1.2 team l dim id packetBase singleBase

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterTransmissionRoutedValue
section
/-! # Field contraction over the full selector-bearing transmission and private tapes

The native row words replace the routed component of each actual cell layout.
The internal cable choices, private work slabs, exterior assignment and
profile index retain their original multiplicity. The bijection is applied
separately at each profile's true greedy team assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

set_option synthInstance.maxSize 2048

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter.Assignment
open scoped Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S)

/-- Checked common transmissions and chronological team words paired with the
original complete private vectors of all cells. -/
abbrev Transmitted (R : ℕ) :=
  {z : Routed.Words L.dimension L.alphabet (Fin (R+1)) // Routed.Accepts L.bitWidth L.supply (V.owners R) z} ×
    S.FlatWork L

/-- Exact replacement of the first component of the actual routed raw cube evaluator. -/
noncomputable def transmissionEquiv (R : ℕ) : V.Raw R ≃ V.Transmitted R :=
  (Routed.wordsEquiv (V.owners R) L.bitWidth L.supply).prodCongr (Equiv.refl _)


/-- One host, at arbitrary supplied port values, contracts to the sum over
its full received words and flat cell choices. This applies directly to an
already-sewn exterior host before summing over its profile. -/
theorem value_eq_transmitted (R : ℕ) (bank : Ports bits) :
    let e := V.transmissionEquiv R
    letI := Fintype.ofEquiv _ e
    N.value T bank = ∑ z : V.Transmitted R,
      let a := V.read R (e.symm z)
      S.pathValue L bank a.2 a.1 := by
  intro e
  let : Fintype (V.Transmitted R) := Fintype.ofEquiv _ e
  rw [S.value_eq_raw_sum L V.siteID (V.owners R) bank]
  exact (e.symm.sum_comp (fun q => let a := V.read R q; S.pathValue L bank a.2 a.1)).symm

end FiniteDiagonal.FieldRawLayout

namespace FinitePrewire

open Crossing Packing ParseBatch.Prewire TeamContraction FieldTeam FiniteDiagonal
open scoped BigOperators Classical

set_option synthInstance.maxSize 2048

variable {D R r t d link inner n b K h : ℕ} {Edge : Type} [Fintype Edge] {F : Type*} [Field F] [Fintype F]
variable (G : Wiring R r t d link inner n Edge) (teams : PackPorts Unit b K h ≃ Fin (R+1))
variable (H : ProfileSum (ValuedPack F D (packWidth (fun _ : Fin r × Fin (publicWidth G) => 1) b K h)))
variable (plans : ∀ i : H.Index, FieldPacketPlan (H.term i).1 F)
variable (dirs : ∀ i : H.Index, FieldSiteDirectory (H.term i).1 (H.term i).2)
variable (frames : ∀ i : H.Index, FieldRawLayout (plans i) (dirs i))

/-- Complete transmitted words on each profile of the physical exterior sum. -/
abbrev TransmittedTerm (R r link : ℕ) {P : Type} [Fintype P] {bits : P → ℕ}
    (H : ProfileSum (ValuedPack F D bits)) (plans : ∀ i : H.Index, FieldPacketPlan (H.term i).1 F)
    (dirs : ∀ i : H.Index, FieldSiteDirectory (H.term i).1 (H.term i).2)
    (frames : ∀ i : H.Index, FieldRawLayout (plans i) (dirs i)) :=
  (Exterior R r link → Bool) × (i : H.Index) × (frames i).Transmitted R

/-- The original raw grid term and every transmitted field remain in bijection, retaining exterior and profile. -/
noncomputable def transmittedTermEquiv :
    GridRawTerm R r link H plans dirs frames ≃ TransmittedTerm R r link H plans dirs frames :=
  (Equiv.refl _).prodCongr (Equiv.sigmaCongrRight fun i => (frames i).transmissionEquiv R)

/-- The original field contraction equals the sum over actual full shared
lists and independent native private tapes of the profile's greedy owners. -/
theorem field_contraction_eq_transmitted_words
    (B : ValuedPack F D (fun _ : Fin r × Fin (publicWidth G) => 1)) (pin : Fin d → Bool)
    (computes : ∀ ext team, B.tensor (fun p _ => publicBits G team pin ext p) = fieldValue G F pin ext team)
    (expand : ∀ ports, (unshortened B b K h).tensor ports = ∑ i, (H.term i).tensor ports) :
    let e := transmittedTermEquiv G H plans dirs frames
    letI := Fintype.ofEquiv _ e
    fieldContraction G F pin = ∑ z : TransmittedTerm R r link H plans dirs frames,
      rawValue G teams H plans dirs frames pin (e.symm z) := by
  intro e
  let : Fintype (TransmittedTerm R r link H plans dirs frames) := Fintype.ofEquiv _ e
  rw [field_contraction_eq_raw_values G teams H plans dirs frames B pin computes expand]
  exact (e.symm.sum_comp (rawValue G teams H plans dirs frames pin)).symm

end FinitePrewire

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeBanksTeams
section
/-! # All native vertex reads on one complete routed field assignment

Each directory rank is the corresponding entry of the actual team traversal.
Its visit uses the physical packet-bank address and the assignment recovered
from the routed words. Multiplying these addressed entries recovers exactly
the cube factor in the fully opened field path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally Padding.Banks
open FiniteEvaluator RoutingISA VPVNP.BurstRAM DiagonalTallyPacketEmit
open scoped Classical BigOperators

variable {D R w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R)

local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "path" => Prod.snd (V.read R raw)

/-- Packets and vertices in the exact order of this team's native triple directory. -/
noncomputable def teamPairs (team : Fin (R+1)) :=
  CubeVisits.teamList axis L.blocks (V.owners R raw.1.1) team

/-- Physical lookup on the actual local directory ordinal. -/
noncomputable def teamVisit (packetBase : ℕ) (team : Fin (R+1)) (j : Fin (V.teamPairs R raw team).length) :
    Visit L.dimension L.bitWidth L.copies L.alternatives L.supply :=
  let pv := (V.teamPairs R raw team).get j
  V.visit R raw packetBase pv.1 pv.2

/-- Every lookup in the emitted directory has its true selector and incident
wire words in the team's memory after a successful owned-group traversal. -/
theorem team_banks (packetBase singleBase : ℕ) (m : Memory w) (team : Fin (R+1))
    (views : ∀ x, V.owners R raw.1.1 (x.row axis).1=team → (V.bankData R raw packetBase singleBase).Holds m x)
    (j : Fin (V.teamPairs R raw team).length) :
    let z := V.teamVisit R raw packetBase team j
    VertexAt m z.base z.selector z.vertex z.ends z.supply :=
  V.visit_of_owned R raw packetBase singleBase m team views _ _
    ((CubeVisits.mem_teamList ..).mp (List.get_mem (V.teamPairs R raw team) j))

/-- The actual assigned scalar of a local directory position. -/
noncomputable def teamEntry (packetBase : ℕ) (team : Fin (R+1)) (j : Fin (V.teamPairs R raw team).length) : F :=
  L.table ((V.teamPairs R raw team).get j).1 ((V.teamVisit R raw packetBase team j).entry D)

/-- The product of all true local directory reads over all teams is precisely
the assigned cube product, permitting packet-dependent scalar tables. -/
theorem team_entries (packetBase : Fin (R+1) → ℕ) :
    (∏ t : Fin (R+1), ∏ j : Fin (V.teamPairs R raw t).length, V.teamEntry R raw (packetBase t) t j) =
      cubeTermWeight L.table (fun _ _ => 1) path.2 := by
  let factor (pv : Packet L.dimension L.alphabet L.blocks × Vertex (L.dimension+1)) :=
    (packetNetwork D L.bitWidth L.supply (path.2.2.2.1 pv.1)).read (packetTables (L.table pv.1) D (path.2.2.2.1 pv.1))
      (path.2.2.2.2 pv.1) (path.2.2.1 pv.1) pv.2
  calc
    _ = ∏ t : Fin (R+1), ∏ j : Fin (V.teamPairs R raw t).length, factor ((V.teamPairs R raw t).get j) :=
      Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun j _ =>
        V.visit_value R raw (packetBase t) _ _
    _ = ∏ pv, factor pv := CubeVisits.team_product axis L.blocks (V.owners R raw.1.1) factor
    _ = _ := by rw [Fintype.prod_prod_type,cubeTermWeight,one_mul]; rfl

/-- Each complete raw path carries the sparse host value times precisely the
entries of the addressed team vertex directories. -/
theorem pathValue_team_entries (x : Ports bits) (packetBase : Fin (R+1) → ℕ) :
    S.pathValue L x path (V.read R raw).1 =
      S.hostValue L x path (V.read R raw).1 *
        ∏ t : Fin (R+1), ∏ j : Fin (V.teamPairs R raw t).length, V.teamEntry R raw (packetBase t) t j := by
  rw [V.team_entries R raw packetBase,FieldSiteDirectory.pathValue]

end FiniteDiagonal.FieldRawLayout

namespace FiniteDiagonal.FieldPacketPlan

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical Diagonal
open scoped Classical

variable {D m d : ℕ} {P : Type*} {bits : P → ℕ} {F : Type*} [Field F]
  {Cell A : Type} [Fintype Cell] [DecidableEq Cell] [Fintype A]
  (N : Network D P bits) [DecidableEq N.Edge] (cell : N.Site → Cell)
  (recv : A → Cell) (dataWidth : A → ℕ) (ord : N.CrossingEdge cell ≃ Fin m)
  (cs : List Cell) (hcs : cs.toFinset = Finset.univ) (cube : FixedCube F) (hd : 0 < d)
  {W : ℝ} {M : ℕ} (budget : PackedLabelBudget N cell recv dataWidth W M (d^(cube.pred+1)))

/-- Every local read in the deterministically balanced public plan uses the scalar
table of the selected finite cube identity. The same installed deck serves all packets. -/
theorem publicPlan_table (p : Packet cube.pred d (blocksFor W (cube.h*cube.b) (d^(cube.pred+1)))) :
    (publicPlan N cell recv dataWidth ord cs hcs cube hd budget).table p = cube.table := rfl

end FiniteDiagonal.FieldPacketPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeBanksInputs
section
/-! # Native cube inputs at the published vertex count

The count in frame word 46 indexes the true owned directory. Its native
word-sized owner numbers give exactly the same order as the finite greedy
owners. Each table lookup uses the three emitted words and the corresponding
routed selector and incident payloads, after the cell stage's actual writes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally Padding.Banks
open FiniteEvaluator RoutingISA VPVNP.BurstRAM DiagonalTallyPacketEmit
open scoped Classical BigOperators

variable {D R w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R) (t : Fin (R+1))

local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "width" => bankWidth L.dimension L.bitWidth L.copies L.alternatives L.supply
local notation "argument" => argumentWidth L.dimension L.bitWidth L.copies L.alternatives L.supply
local notation "number" => Fin.val ∘ V.owners R (Sigma.fst (Prod.fst raw))

omit [Fintype F] in
/-- The native word comparison against the published numeric team identifier
keeps precisely the same ordered roles as the physical finite owner map. -/
theorem numbered_pairs : CubeVisits.teamList axis L.blocks number t.val = V.teamPairs R raw t := by
  unfold teamPairs CubeVisits.teamList
  apply List.flatMap_congr
  intro q _
  simp only [CubeVisits.teamRow,Function.comp_apply,Fin.val_inj]

omit [Fintype F] in
/-- The native emitted triples at the original word addresses are exactly the
three words of the actual semantic field visits, in their original order. -/
theorem team_triples (packetBase singleBase base : ℕ) (mem : Memory w)
    (emitted : let A := V.bankData R raw packetBase singleBase
      let xs := CubeVisits.teamList A.axis L.blocks number t.val
      ∀ j : Fin xs.length, (CubeTriple.visit A.packetBase width A.select A.demand A.supply (xs.get j)).tripleAt
        (readings mem) (base+3*j.val)) :
    ∀ j : Fin (V.teamPairs R raw t).length, (V.teamVisit R raw packetBase t j).tripleAt (readings mem) (base+3*j.val) := by
  let read := fun (pv : Packet L.dimension L.alphabet L.blocks × Vertex (L.dimension+1)) => V.visit R raw packetBase pv.1 pv.2
  let atRows (xs : List (Packet L.dimension L.alphabet L.blocks × Vertex (L.dimension+1))) :=
    ∀ j : Fin xs.length, (read (xs.get j)).tripleAt (readings mem) (base+3*j.val)
  change atRows (CubeVisits.teamList axis L.blocks number t.val) at emitted
  change atRows (V.teamPairs R raw t)
  exact V.numbered_pairs R raw t ▸ emitted

variable (packetBase : ℕ) (f : Frame) (count : f.count=(V.teamPairs R raw t).length)
variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F) (fresh dst : ℕ)

local notation "stop" => CubeConstants.arenaEnd fresh (CubeDeck.entry table)
local notation "ptr" => CubeConstants.idBase fresh L.dimension L.bitWidth L.copies L.alternatives L.supply
local notation "frame" => CubeConstants.inArena f fresh L.dimension L.bitWidth L.copies L.alternatives L.supply

/-- Concrete input of the installed evaluator, using the real published count. -/
noncomputable def cubeInputs : CubePacket.Inputs L.dimension L.bitWidth L.copies L.alternatives L.supply F :=
  CubeDeck.inputs table f fresh (fun i => V.teamVisit R raw packetBase t (Fin.cast count i)) dst D

local notation "Y" => cubeInputs V R raw t packetBase f count table fresh dst

omit [Fintype F] in
/-- The field product computed over the published count equals the product
over actual owned packet/vertex ranks, including an empty directory. -/
theorem cubeInputs_product (fixed : ∀ p, L.table p=table) :
    (∏ i, (Y).scalar i) = ∏ j : Fin (V.teamPairs R raw t).length, V.teamEntry R raw packetBase t j := by
  refine (Fintype.prod_equiv (finCongr count) _ _ fun i => ?_)
  change table ((V.teamVisit R raw packetBase t (Fin.cast count i)).entry D) = L.table _ _
  rw [fixed]
  congr 3

/-- The original shared image physically supplies the lookup, before any cell writes. -/
theorem cubeInputs_original {pub : Arg → Word w} {mem : Memory w} (singleBase : ℕ)
    (actual : CubeDeck.At table f fresh (readings mem)) (loaded : Frame.resident frame (readings pub) (readings mem))
    (emitted : ∀ j : Fin (V.teamPairs R raw t).length,
      (V.teamVisit R raw packetBase t j).tripleAt (readings mem) (f.triples+3*j.val))
    (views : ∀ x, V.owners R raw.1.1 (x.row axis).1=t → (V.bankData R raw packetBase singleBase).Holds mem x)
    (tableWord : (mem ((pub 0).val+47)).val=ptr) (dstWord : (mem ((pub 0).val+71)).val=dst)
    (frameRoom : (pub 0).val+112 ≤ fresh) (tableRoom : stop ≤ f.descriptors)
    (tripleRoom : f.triples+3*f.count ≤ f.descriptors)
    (banksRoom : ∀ j, (V.teamVisit R raw packetBase t j).base+width ≤ f.descriptors)
    (outputs : f.descriptors+2*f.count ≤ f.refs) (separate : f.refs+f.count*argument ≤ dst)
    (room : dst+f.count < 2^w) :
    CubePacket.Prepared Y pub mem := by
  let visits (i : Fin f.count) := V.teamVisit R raw packetBase t (Fin.cast count i)
  exact CubeDeck.prepared table f fresh visits dst D pub mem actual loaded (fun i => emitted (Fin.cast count i))
    (fun i => V.team_banks R raw packetBase singleBase mem t views (Fin.cast count i)) tableWord dstWord
    frameRoom tableRoom tripleRoom (fun i => banksRoom (Fin.cast count i)) outputs separate room

/-- A single allocated deck protects its two literal words, its entire fixed
recipe column and the complete scalar table. The ordered triples and packet
banks occupy their own allocated source regions. -/
theorem cubeInputs_sources (l : TypedTaskBuilder.Layout) (deckRange : l.SourceRange fresh (stop-fresh))
    (tripleRange : l.SourceRange f.triples (3*f.count))
    (bankRange : ∀ j, l.SourceRange (V.teamVisit R raw packetBase t j).base width) : CubePacket.Sources Y l := by
  have ends : stop = fresh+2+(CubeConstants.recipes L.dimension L.bitWidth L.copies L.alternatives L.supply).length +
      2^argument := by simp only [CubeConstants.arenaEnd,CubeConstants.idBase,CubeConstants.ids,List.length_ofFn]
  have countPositive := Nat.two_pow_pos argument
  have piece (a k : ℕ) (lo : fresh ≤ a) (hi : a+k ≤ stop) : l.SourceRange a k := by
    have top := deckRange.end_le
    exact ⟨by omega,by rcases deckRange.calls with left|right <;> omega⟩
  refine ⟨piece fresh 1 le_rfl (by omega),piece (fresh+1) 1 (by omega) (by omega),
    piece (fresh+2) _ (by omega) (by omega),piece ptr _ (by unfold CubeConstants.idBase; omega) ?_,
    tripleRange,fun i => bankRange (Fin.cast count i)⟩
  unfold CubeConstants.idBase
  omega

/-- All lookup inputs are genuinely prepared in the final cell memory. The
source regions account for the common fixed deck, the emitted triples and the
addressable banks of the owned vertices. -/
theorem cubeInputs_prepared {pub : Arg → Word w} {mem : Memory w} {n : ℕ}
    (X : Cells.Inputs F) (cells : Cells.Prepared X pub mem n) (singleBase : ℕ)
    (actual : CubeDeck.At table f fresh (readings mem)) (loaded : Frame.resident frame (readings pub) (readings mem))
    (emitted : ∀ j : Fin (V.teamPairs R raw t).length,
      (V.teamVisit R raw packetBase t j).tripleAt (readings mem) (f.triples+3*j.val))
    (views : ∀ x, V.owners R raw.1.1 (x.row axis).1=t → (V.bankData R raw packetBase singleBase).Holds mem x)
    (tableWord : (mem ((pub 0).val+47)).val=ptr) (dstWord : (mem ((pub 0).val+71)).val=dst)
    (frameRoom : (pub 0).val+112 ≤ fresh) (tableRoom : stop ≤ f.descriptors)
    (tripleRoom : f.triples+3*f.count ≤ f.descriptors)
    (banksRoom : ∀ j, (V.teamVisit R raw packetBase t j).base+width ≤ f.descriptors)
    (outputs : f.descriptors+2*f.count ≤ f.refs) (separate : f.refs+f.count*argument ≤ dst)
    (room : dst+f.count < 2^w)
    (deckRange : X.layout.SourceRange fresh (stop-fresh))
    (tripleRange : X.layout.SourceRange f.triples (3*f.count))
    (bankRange : ∀ j, X.layout.SourceRange (V.teamVisit R raw packetBase t j).base width) :
    CubePacket.Prepared Y pub (X.post mem) := by
  exact (V.cubeInputs_original R raw t packetBase f count table fresh dst singleBase actual loaded emitted
    views tableWord dstWord frameRoom tableRoom tripleRoom banksRoom outputs separate room).post X cells Y
    (V.cubeInputs_sources R raw t packetBase f count table fresh dst X.layout deckRange tripleRange bankRange)

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeBanksNative
section
/-! # Preparing every routed field visit with the actual owned-group program

The physical traversal reads its delivered row inputs, makes the exact private
choices of the finite path, publishes the number of genuine vertices and
retains the static deck. Its returned memory and the length-only allocation
supply all lookup hypotheses needed before the field cell evaluator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical Padding.Banks TeamRowSources
open VPVNP.BurstRAM RoutingISA DiagonalTallyPacketEmit

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout} {A : Data n l.d blocks b h K s}
variable {owner : Fin l.d → ℕ} {power base stop : ℕ} {initial final : Memory w}

/-- Any allocated frame word except the owned count is unchanged after the physical traversal. -/
theorem Readback.field (h : Readback (l:=l) A owner power base stop initial final) (j : ℕ) (hj : j<112) (other : j≠46) :
    readings final (l.frame+j)=readings initial (l.frame+j) :=
  congrArg Fin.val (h.sourceWords _ (primary hj) (by omega))

/-- The primary frame becomes the genuine cube lookup frame when the count is published.
The original arbitrary count word is immaterial. -/
theorem Readback.resident (h : Readback (l:=l) A owner power base stop initial final) (f : Frame)
    {pub : Arg → Word w} (ptr : readings pub 0=l.frame)
    (count : f.count=(CubeVisits.teamList A.axis blocks owner l.teamID).length)
    (initialFrame : Frame.resident {f with count:=readings initial (l.frame+46)} (readings pub) (readings initial)) :
    f.resident (readings pub) (readings final) := by
  dsimp only [Frame.resident] at initialFrame ⊢
  rw [ptr] at initialFrame ⊢
  obtain ⟨_,tr,rec,ref,ds,z,o,wd,vt⟩ := initialFrame
  exact ⟨h.count.trans count.symm,(h.field 78 (by decide) (by decide)).trans tr,(h.field 79 (by decide) (by decide)).trans rec,
    (h.field 80 (by decide) (by decide)).trans ref,(h.field 45 (by decide) (by decide)).trans ds,
    (h.field 81 (by decide) (by decide)).trans z,(h.field 82 (by decide) (by decide)).trans o,
    (h.field 83 (by decide) (by decide)).trans wd,(h.field 84 (by decide) (by decide)).trans vt⟩

end FiniteEvaluator.CubeTriple

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally Padding.Banks
open FiniteEvaluator RoutingISA VPVNP.BurstRAM DiagonalTallyPacketEmit
open scoped Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R) (t : Fin (R+1))

/-- Place the paper's finite packet plan in the native length-only routing arena.
The secondary header starts immediately after the supplied geometry allocation. -/
def planArena (L : FieldPacketPlan N F) (R header profile cells cables maxRows stride : ℕ) : CubeArena.Layout :=
  ⟨⟨header,L.alphabet,L.dimension+1,L.blocks,profile,declarationCap L.dimension L.alphabet L.blocks L.bitWidth L.copies L.supply⟩,
    L.dimension,L.bitWidth,L.copies,L.alternatives,L.supply,cells,cables,maxRows,R+1,stride⟩

variable (header profile cells cables maxRows stride : ℕ)
variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
variable (B : DiagonalTallyAllocation.Bounds) (l : TypedTaskBuilder.Layout) (sw bw : ℕ)
variable (pub : Arg → Word w)

local notation "arena" => planArena L R header profile cells cables maxRows stride
local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "number" => Fin.val ∘ V.owners R (Sigma.fst (Prod.fst raw))
local notation "packetBase" => CubeHeaderInstall.Inputs.packetBase (CubeArena.Layout.header arena)
local notation "singleBase" => CubeArena.Layout.singleBank arena
local notation "A" => bankData V R raw packetBase singleBase
local notation "scan" => CubeArena.Layout.scanner arena (Fin.val (pub 0)) (Fin.val t) (Fin.val axis) (CubeArena.Layout.rowSelectorBits arena)
local notation "vBase" => CubeArena.Layout.vertexBase arena
local notation "publicBase" => CubeArena.Layout.publicBase arena
local notation "power" => CubeArena.Layout.powerBase arena
local notation "fresh" => CubeArena.Layout.stop arena
local notation "f" => CubeAllocation.frame arena table B l sw bw (List.length (teamPairs V R raw t))
local notation "dst" => DiagonalTallyAllocation.AfterTasks.ids (CubeAllocation.after arena table B l sw bw)
local notation "ptr" => CubeConstants.idBase fresh L.dimension L.bitWidth L.copies L.alternatives L.supply
local notation "Y" => cubeInputs V R raw t packetBase f rfl table fresh dst

/-- Original cube precondition and allocated sources at any genuine readback,
also for an inverse-reconstructed physical history. -/
theorem cube_ready_of_readback (initial mem : Memory w)
    (h : CubeTriple.Readback (l:=scan) A number power vBase publicBase initial mem)
    (boot : CubeDeck.At table f fresh (readings initial))
    (initialFrame : Frame.resident {f with count:=readings initial ((pub 0).val+46)} (readings pub) (readings initial))
    (tableWord : readings initial ((pub 0).val+47)=ptr) (dstWord : readings initial ((pub 0).val+71)=dst)
    (first : (pub 0).val+112 ≤ header) (word : (CubeAllocation.after arena table B l sw bw).packed ≤ 2^w) :
    CubePacket.Prepared Y pub mem ∧ CubePacket.Sources Y (CubeAllocation.tasks arena table B l sw bw) := by
  have ordered := V.numbered_pairs R raw t
  have cap := CubeAllocation.team_count arena axis number t.val
  have length := congrArg List.length ordered
  have bounded : (V.teamPairs R raw t).length ≤ (arena).vertexCap := length.symm ▸ cap
  have place : publicBase ≤ fresh := by
    have ss := (arena).separated
    have pair : (arena).pairBase ≤ (arena).cellBank := Nat.le_add_right ..
    exact ss.2.2.2.1.trans (pair.trans ss.2.2.2.2.2)
  have triple := V.team_triples R raw t packetBase singleBase vBase mem h.triples
  have views x (who : V.owners R raw.1.1 (x.row axis).1=t) := h.views x (congrArg Fin.val who)
  have deck := h.deck table f f fresh place boot
  have frame := h.resident f (pub:=pub) rfl length.symm initialFrame
  have room := CubeAllocation.rooms arena table B l sw bw A rfl bounded first word
  obtain ⟨frameRoom,deckRoom,tripleRoom,bankRoom,descs,refs,endWord⟩ := room
  have regions := CubeAllocation.sources arena table B l sw bw A rfl bounded
  exact ⟨V.cubeInputs_original R raw t packetBase f rfl table fresh dst singleBase deck frame triple views
    ((h.field 47 (by decide) (by decide)).trans tableWord) ((h.field 71 (by decide) (by decide)).trans dstWord)
    frameRoom deckRoom tripleRoom (fun j => bankRoom ((V.teamPairs R raw t).get j).1) descs refs endWord,
    V.cubeInputs_sources R raw t packetBase f rfl table fresh dst _ regions.1 regions.2.1
      (fun j => regions.2.2 ((V.teamPairs R raw t).get j).1)⟩

/-- The native outer loop consumes the original private routed word and returns
with the actual cube inputs ready for evaluation in shared memory. Both the
pre-cell lookup precondition and all regions protected during the cell stage
come from this run and the jointly allocated address space. -/
theorem owned_cube_ready (mac : TeamOpcode.Macros w 8) (r : Bank w) (initial : Memory w)
    (actual claimed : ℕ) (rows : Sym2 (Fin L.alphabet) → Fin (L.dimension+1) → ℕ)
    (setup : TeamRows.PhysicalSetup (l:=scan) A number power vBase publicBase actual claimed rows pub initial)
    (boot : CubeDeck.At table f fresh (readings initial))
    (initialFrame : Frame.resident {f with count:=readings initial ((pub 0).val+46)} (readings pub) (readings initial))
    (tableWord : readings initial ((pub 0).val+47)=ptr) (dstWord : readings initial ((pub 0).val+71)=dst)
    (first : (pub 0).val+112 ≤ header) (word : (CubeAllocation.after arena table B l sw bw).packed ≤ 2^w) :
    let tape := (((Scatter.nativeWordsEquiv L.bitWidth L.supply raw.1.1 axis (V.owners R raw.1.1)) raw.1.2).2 t).val
    Owned.TraceRun pub mac (TeamRows.ownedGroups L.dimension L.bitWidth L.copies L.alternatives L.supply)
      r initial tape (4+(TeamRows.ticks scan (TeamRows.wordOwner number)
        (TeamRows.physicalCostAt scan L.blocks L.bitWidth L.copies L.alternatives L.supply axis)+11))
      (fun _ mem => CubePacket.Prepared Y pub mem ∧ CubePacket.Sources Y (CubeAllocation.tasks arena table B l sw bw)) := by
  intro tape
  have run := CubeTriple.native_run setup mac r
  have script := V.team_tape R raw t scan rfl rfl packetBase singleBase
  rw [show tape = _ from script]
  apply run.mono le_rfl
  intro _ mem h
  exact V.cube_ready_of_readback R raw t header profile cells cables maxRows stride table B l sw bw pub
    initial mem h boot initialFrame tableWord dstWord first word

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteBottomGridTables
section
/-! # Reindexing an actual finite grid cell's supplied inputs

The compact supplied word reads each crossing cable at its packed lane and
each exterior bit at the slot owned by its group. Summing the private fine
guesses at these inputs evaluates the original cell contraction with the
physical channel padding test.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FiniteBottom

open Crossing CellAddresses Inherited BottomGridBank
open scoped Classical BigOperators

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ne np qe qa : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable {F : Type*} [CommSemiring F]

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "grid" => Network.uniformGrid (Network.cellNetwork N cell position) src dst H
local notation "fineIndex" => publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "pad" => publicPad N cell position pack width owner channelID groupID v

/-- One copy of the packed, grouped physical table is exactly the sum of the
private original-wire choices when all its public cable padding tests pass. -/
theorem oneCopy_entry (T : N.Tables F)
    (z : ∀ e : Incident G v, Fin ((G).width e.val) → Bool)
    (x : ∀ p : Attached G v, Fin (width p.val) → Bool) :
    (if pad (inputWords G channelID groupID v z x) then
      ∑ g, factor N cell v edgeID portID T g (fun k => inputWords G channelID groupID v z x (fineIndex k))
     else 0) =
      (grid).externalTables width lane owner aligned (pack.tables (N.cellTables cell position T)) v z x := by
  let w (e : Boundary N cell v) (k : Fin (N.width e.val.val)) := z
    ⟨pack.channel e.val,e.property.imp ((pack.src_eq e.val).trans) ((pack.dst_eq e.val).trans)⟩
    (pack.address ⟨e.val,k⟩).2
  let args (p : {p : P // cell (N.attach p) = v}) (_ : Fin 1) :=
    x ⟨(lane p.val).1,(aligned p.val).trans p.property⟩ (lane p.val).2
  let values : ∀ u : Supplied N cell v, Fin (suppliedWidth N cell v u) → Bool := fun u =>
    match u with | .inl e => w e | .inr p => args p
  have pull : (fun k => inputWords G channelID groupID v z x (fineIndex k)) =
      (suppliedWords N cell v edgeID portID).symm values := by
    apply (suppliedWords N cell v edgeID portID).injective
    rw [Equiv.apply_symm_apply]
    funext u k
    change inputWords G channelID groupID v z x (fineIndex (suppliedOrdinal N cell v edgeID portID u k)) = _
    rw [publicIndex_supplied]
    cases u with
    | inl e => exact inputWords_wire G channelID groupID v z x _ _
    | inr p => exact inputWords_port G channelID groupID v z x _ _
  have guard : pad (inputWords G channelID groupID v z x) ↔
      ∀ q : {q : Q // src q = v ∨ dst q = v}, pack.ZeroPad q.val (z q) := by
    simp only [publicPad,inputWords_wire]
  rw [pull,Network.externalTables,Network.ChannelPacking.tables,propext guard]
  split
  · convert! sum_factor N cell v edgeID portID position T w args using 2
    congr 2
    funext u
    cases u <;> rfl
  · rfl

omit [Fintype P] [Fintype A] in
/-- Grouping the physical repeated external port words commutes with reading
each copy's own channel and external subwords in the original grouped grid. -/
theorem repeated_entry (copies : ℕ) (T : N.Tables F)
    (z : Incident (BottomRepeat.wide G copies) v → Fin (copies*H) → Bool)
    (x : ∀ p : Attached (BottomRepeat.wide G copies) v, Fin (copies*width p.val) → Bool) :
    (∏ i : Fin copies, (grid).externalTables width lane owner aligned (pack.tables (N.cellTables cell position T))
      v (fun e k => z e (finProdFinEquiv (i,k))) (fun p k => x p (finProdFinEquiv (i,k)))) =
    ((grid).repeatGrid copies).externalTables _ (Network.repeatLane width lane copies) owner
      (fun p => aligned p.2) ((grid).repeatTables copies (pack.tables (N.cellTables cell position T))) v z x := rfl

end Packing.FiniteBottom

end BorderVNP
end Computability
end OAI
end
