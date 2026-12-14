-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0349x0
import OAI.Fused.B0375x1
import OAI.Fused.B0235x1
import OAI.Fused.B0375x0
import OAI.Fused.B0018

-- SOURCE OAI.Computability.BorderVNP.PackedInheritedPlacementTies
section
/-! # Final compressed incidence ties in the owning cell

Each persistent site receives one staging slab for its complete finite state.
One contiguous equality per live cable or port binds its incidence region to
the cell's canonical assignment. A loop has one equality, and empty-width
rows are harmless. The ties fix exactly the incidence bits, for arbitrary
choices of all remaining site work bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Placement

open Crossing CellAddresses CellSparse
open scoped Classical

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns)
    (edgeID : N.Edge ↪ Fin M) (portID : P ↪ Fin np) (state : N.Site → Site)

/-- One final binding row per cable or attached argument at a virtual site. -/
abbrev Row (v : N.Site) := Incident N v ⊕ Attached N v

/-- Number of lanes tied by this single final binding row. -/
def width (v : N.Site) : Row N v → ℕ := Sum.elim (fun e => N.width e.val) (fun p => bits p.val)

/-- Persistent site's intrinsic start for the incident word. -/
noncomputable def localStart (v : N.Site) : Row N v → ℕ :=
  Sum.elim (wireStart N edgeID portID v) (portStart N edgeID portID v)

/-- Start of the same physical word in its owning cell's guessed or supplied regions. -/
noncomputable def physicalStart (v : {v : N.Site // cell v = c}) : Row N v.val → ℕ :=
  Sum.elim (wireBase N cell c edgeID portID (fun u => (state u).size) v)
    (portBase N cell c edgeID portID (fun u => (state u).size) v)

private noncomputable abbrev offset (v : {v : N.Site // cell v = c}) :=
  siteBase N cell c siteID (fun u => (state u).size) v

/-- One contiguous equality tying a site's staged word to the real shared cable or port. -/
noncomputable def tie (v : {v : N.Site // cell v = c}) (r : Row N v.val) : Record :=
  .equal 1 (width N v.val r) ⟨offset N cell c siteID state v+(state v.val).work+localStart N edgeID portID v.val r,0,1⟩
    ⟨physicalStart N cell c edgeID portID state v r,0,1⟩

/-- Directory order uses the stable sparse IDs of the cables followed by the stable port IDs. -/
def rowID (v : N.Site) : Row N v ↪ Fin (M+np) :=
  ((((Function.Embedding.subtype _).trans edgeID).sumMap ((Function.Embedding.subtype _).trans portID))).trans finSumFinEquiv.toEmbedding

/-- Live rows at one site, in public ID order. -/
noncomputable def ordered (v : N.Site) : List (Row N v) :=
  let _ := LinearOrder.lift' (rowID N edgeID portID v) (rowID N edgeID portID v).injective
  Finset.univ.sort

/-- Final binding rows for the complete persistent input region. -/
noncomputable def ties (v : {v : N.Site // cell v = c}) : List Record :=
  (ordered N edgeID portID v.val).map (tie N cell c siteID edgeID portID state v)

/-- Each live wire and port has one record, including any empty word. -/
theorem length_ties (v : {v : N.Site // cell v = c}) :
    (ties N cell c siteID edgeID portID state v).length =
    Fintype.card (Incident N v.val) + Fintype.card (Attached N v.val) := by
  simp only [ties,List.length_map,ordered,Finset.length_sort,Finset.card_univ,Fintype.card_sum]

/-- The full width of the binding rows equals the site's complete incoming array. -/
theorem sum_width (v : N.Site) : (∑ r : Row N v, width N v r) = incoming N v := by
  have h := Fintype.card_congr (sourceOrder N (Fintype.equivFin N.Edge).toEmbedding (Fintype.equivFin P).toEmbedding v)
  simp only [InputLane,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin] at h
  simpa only [Row,Fintype.sum_sum_type,width,Sum.elim_inl,Sum.elim_inr] using h

private noncomputable def ord (v : N.Site) (r : Row N v) (j : Fin (width N v r)) : Fin (incoming N v) :=
  match r with
  | .inl e => sourceOrder N edgeID portID v (.inl ⟨e,j⟩)
  | .inr p => sourceOrder N edgeID portID v (.inr ⟨p,j⟩)

private theorem ord_val (v : N.Site) (r : Row N v) (j : Fin (width N v r)) :
    (ord N edgeID portID v r j).val = localStart N edgeID portID v r+j.val := by
  rcases r with e|p
  · exact wireOrdinal N edgeID portID v e j
  · exact portOrdinal N edgeID portID v p j

variable (v : {v : N.Site // cell v = c}) (hs : (state v.val).incoming = incoming N v.val)
    (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c (fun u => (state u).size)) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool)

private abbrev aux := fun u => (state u).size
private noncomputable abbrev bankBits := lookup (bank N cell c (aux N state) g a x)

/-- Incoming vector that the physical assignment presents to the private site. -/
noncomputable def canonical : Fin (incoming N v.val) → Bool :=
  inputWords N edgeID portID v.val (fun e j => (wire N cell c edgeID portID v e j).elim g x)
    (fun p j => x (port N cell c edgeID portID v p j))

/-- Incoming portion of the guessed site slab, in its exact local order. -/
noncomputable def staged (j : Fin (incoming N v.val)) : Bool :=
  siteWords N cell c siteID (aux N state) a v (Fin.natAdd (state v.val).work (Fin.cast hs.symm j))

private theorem physical_at (r : Row N v.val) (j : Fin (width N v.val r)) :
    bankBits N cell c state g a x (physicalStart N cell c edgeID portID state v r+j.val) =
      canonical N cell c edgeID portID v g x (ord N edgeID portID v.val r j) := by
  rcases r with e|p
  · exact (wire_at N cell c edgeID portID (aux N state) g a x v e j).trans
      (inputWords_wire N edgeID portID v.val (fun t k => (wire N cell c edgeID portID v t k).elim g x)
        (fun t k => x (port N cell c edgeID portID v t k)) e j).symm
  · exact (port_at N cell c edgeID portID (aux N state) g a x v p j).trans
      (inputWords_port N edgeID portID v.val (fun t k => (wire N cell c edgeID portID v t k).elim g x)
        (fun t k => x (port N cell c edgeID portID v t k)) p j).symm

private theorem staged_at (r : Row N v.val) (j : Fin (width N v.val r)) :
    bankBits N cell c state g a x (offset N cell c siteID state v+(state v.val).work+localStart N edgeID portID v.val r+j.val) =
    staged N cell c siteID state v hs a (ord N edgeID portID v.val r j) := by
  let z := Fin.natAdd (state v.val).work (Fin.cast hs.symm (ord N edgeID portID v.val r j))
  have loc : z.val = (state v.val).work + (localStart N edgeID portID v.val r+j.val) := by
    change _ + (ord N edgeID portID v.val r j).val = _
    rw [ord_val]
  have atBit := site_at N cell c (aux N state) siteID g a x v z
  rw [loc] at atBit
  change lookup (bank N cell c (aux N state) g a x)
      (siteBase N cell c siteID (aux N state) v+(state v.val).work+localStart N edgeID portID v.val r+j.val) =
      siteWords N cell c siteID (aux N state) a v z
  simpa only [Nat.add_assoc] using atBit

private theorem tie_iff (boxes : List (List Factor)) (r : Row N v.val) :
    (tie N cell c siteID edgeID portID state v r).Valid boxes (bankBits N cell c state g a x) ↔
    ∀ j : Fin (width N v.val r),
      staged N cell c siteID state v hs a (ord N edgeID portID v.val r j) =
      canonical N cell c edgeID portID v g x (ord N edgeID portID v.val r j) := by
  change (∀ i < 1, ∀ j < _, _ = _) ↔ _
  constructor
  · intro valid j
    have eq := valid 0 Nat.zero_lt_one j.val j.isLt
    simp only [Port.atBit,Nat.mul_zero,Nat.add_zero,Nat.mul_one] at eq
    exact (staged_at N cell c siteID edgeID portID state v hs g a x r j).symm.trans
      (eq.trans (physical_at N cell c edgeID portID state v g a x r j))
  · intro valid i _ j hj
    have eq := (staged_at N cell c siteID edgeID portID state v hs g a x r ⟨j,hj⟩).trans
      ((valid ⟨j,hj⟩).trans (physical_at N cell c edgeID portID state v g a x r ⟨j,hj⟩).symm)
    simpa only [Port.atBit,Nat.mul_zero,Nat.add_zero,Nat.mul_one] using eq

/-- Satisfying all final sparse ties is exactly equality of the staged and physical incoming vectors. -/
theorem ties_valid (boxes : List (List Factor)) :
    (∀ r ∈ ties N cell c siteID edgeID portID state v, r.Valid boxes (bankBits N cell c state g a x)) ↔
      staged N cell c siteID state v hs a = canonical N cell c edgeID portID v g x := by
  simp only [ties,List.forall_mem_map,ordered,Finset.mem_sort,Finset.mem_univ,true_implies,tie_iff N cell c siteID edgeID portID state v hs g a x]
  constructor
  · intro h
    funext j
    obtain ⟨t,rfl⟩ := (sourceOrder N edgeID portID v.val).surjective j
    rcases t with ⟨e,k⟩|⟨p,k⟩
    · exact h (.inl e) k
    · exact h (.inr p) k
  · intro h r j
    exact congrFun h _

end Packing.Inherited.Placement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedPlacementSum
section
/-! # Eliminating the final canonical incidence staging

For each assignment of the cell's internal wires, the sparse ties force one
incidence word vector at each site. Its earlier private work remains free.
The packed cell-wide staging sum therefore factors into the actual private
site sums, with all multiplicities and weights retained.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Placement

open Crossing CellAddresses CellSparse
open scoped Classical

private def extent (s : Site) (z : Fin s.size → Bool) (j : ℕ) : Bool :=
  if h : j < s.size then z ⟨j,h⟩ else false

private noncomputable def slabValue {R : Type*} [Zero R] (s : Site) (weight : List (Bool × Option ℕ) → R)
    (input : Fin s.incoming → Bool) (z : Fin s.size → Bool) : R :=
  if (fun j => z (Fin.natAdd s.work j)) = input then (s.observe (extent s z)).elim 0 weight else 0

private theorem sum_slab {R : Type*} [AddCommMonoid R] (s : Site) (weight : List (Bool × Option ℕ) → R)
    (input : Fin s.incoming → Bool) :
    (∑ z, slabValue s weight input z) = s.value weight input := by
  have split : (∑ z : Fin s.size → Bool, slabValue s weight input z) =
      ∑ gx : (Fin s.work → Bool) × (Fin s.incoming → Bool), slabValue s weight input (Fin.append gx.1 gx.2) :=
    ((Fin.appendEquiv (α := Bool) s.work s.incoming).sum_comp (slabValue s weight input)).symm
  rw [split,Fintype.sum_prod_type]
  unfold Site.value
  apply Finset.sum_congr rfl
  intro g _
  have h (x : Fin s.incoming → Bool) : slabValue s weight input (Fin.append g x) =
      if x = input then (s.observe (bits g x)).elim 0 weight else 0 := by
    unfold slabValue
    rw [show (fun j => Fin.append g x (Fin.natAdd s.work j)) = x from funext (Fin.append_right g x)]
    rfl
  change (∑ x, slabValue s weight input (Fin.append g x)) = _
  simp_rw [h]
  simp

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns)
    (edgeID : N.Edge ↪ Fin M) (portID : P ↪ Fin np) (state : N.Site → Site)
variable {R : Type*} [CommSemiring R] (weight : N.Site → List (Bool × Option ℕ) → R)
    (merged : List (List Factor)) (base : N.Site → ℕ) (g : Fin (guessedSize N cell c) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool)

private abbrev sizes := fun v => (state v).size
private noncomputable abbrev address (v : {v : N.Site // cell v = c}) := siteBase N cell c siteID (sizes N state) v

/-- Contribution of a physically located site program and all of its final binding rows on the cell bank. -/
noncomputable def siteFactor (v : {v : N.Site // cell v = c}) (a : Fin (siteSize N cell c (sizes N state)) → Bool) : R :=
  let bankBits := lookup (bank N cell c (sizes N state) g a x)
  if ∀ r ∈ ties N cell c siteID edgeID portID state v, r.Valid merged bankBits then
    ((state v.val).placedObserve merged (address N cell c siteID state v) (base v.val) bankBits).elim 0 (weight v.val)
  else 0

variable (hs : ∀ v, (state v).incoming = incoming N v) (loc : ∀ v, (state v).Local)
    (fit : ∀ v r, r ∈ (state v).rows → r.BoxRefFits (state v).boxes.length)
    (span : ∀ v : {v : N.Site // cell v = c}, base v.val + (state v.val).boxes.length ≤ merged.length)
    (get : ∀ v : {v : N.Site // cell v = c}, ∀ j < (state v.val).boxes.length,
      merged.getD (base v.val+j) [] = (state v.val).boxes.getD j [])
    (fixed : ∀ v : {v : N.Site // cell v = c}, ∀ o ∈ (state v.val).directory.occurrences,
      o.factor.shift (address N cell c siteID state v) = o.factor)

private noncomputable abbrev expected (v : {v : N.Site // cell v = c}) :=
  canonical N cell c edgeID portID v g x ∘ Fin.cast (hs v.val)

include loc fit span get fixed in
private theorem siteFactor_eq (v : {v : N.Site // cell v = c}) (a : Fin (siteSize N cell c (sizes N state)) → Bool) :
    siteFactor N cell c siteID edgeID portID state weight merged base g x v a =
    slabValue (state v.val) (weight v.val) (expected N cell c edgeID portID state g x hs v)
      (siteWords N cell c siteID (sizes N state) a v) := by
  let s := state v.val
  let z := siteWords N cell c siteID (sizes N state) a v
  let off := address N cell c siteID state v
  let bankBits := lookup (bank N cell c (sizes N state) g a x)
  have guards : (∀ r ∈ ties N cell c siteID edgeID portID state v, r.Valid merged bankBits) ↔
      (fun j => z (Fin.natAdd s.work j)) = expected N cell c edgeID portID state g x hs v := by
    refine (ties_valid N cell c siteID edgeID portID state v (hs v.val) g a x merged).trans ?_
    constructor
    · intro eq
      funext j
      exact congrFun eq (Fin.cast (hs v.val) j)
    · intro eq
      funext j
      exact congrFun eq (Fin.cast (hs v.val).symm j)
  have value_eq : s.placedObserve merged off (base v.val) bankBits = s.observe (extent s z) := by
    rw [s.placed_observe merged off (base v.val) (fit v.val) (span v) (get v) (fixed v) bankBits]
    apply loc v.val
    intro j hj
    rw [extent,dite_eq_left hj]
    exact site_at N cell c (sizes N state) siteID g a x v ⟨j,hj⟩
  unfold siteFactor slabValue
  exact if_congr guards (congrArg (Option.elim · 0 (weight v.val)) value_eq) rfl

set_option maxHeartbeats 900000 in
include loc fit span get fixed in
/-- Eliminating all final staging guesses yields exactly the tensor's local product
for this cell, with the shared internal wire assignment held fixed. -/
theorem sum_siteFactor (table : N.Tables R)
    (models : ∀ v, (state v).Models N edgeID portID v (hs v) (weight v) table) :
    (∑ a, ∏ v : {v : N.Site // cell v = c},
      siteFactor N cell c siteID edgeID portID state weight merged base g x v a) =
    CellAddresses.factor N cell c edgeID portID table g x := by
  let term := fun z : ∀ v : {v : N.Site // cell v = c}, Fin ((state v.val).size) → Bool =>
    ∏ v, slabValue (state v.val) (weight v.val) (expected N cell c edgeID portID state g x hs v) (z v)
  calc
    _ = ∑ a, term (siteWords N cell c siteID (sizes N state) a) := by
      apply Finset.sum_congr rfl; intro a _
      apply Finset.prod_congr rfl; intro v _
      exact siteFactor_eq N cell c siteID edgeID portID state weight merged base g x hs loc fit span get fixed v a
    _ = ∑ z, term z := (siteWords N cell c siteID (sizes N state)).sum_comp term
    _ = ∏ v : {v : N.Site // cell v = c}, ∑ z : Fin ((state v.val).size) → Bool,
        slabValue (state v.val) (weight v.val) (expected N cell c edgeID portID state g x hs v) z :=
      (Fintype.prod_sum (fun (v : {v : N.Site // cell v = c}) z =>
        slabValue (state v.val) (weight v.val) (expected N cell c edgeID portID state g x hs v) z)).symm
    _ = CellAddresses.factor N cell c edgeID portID table g x := by
      unfold CellAddresses.factor
      apply Finset.prod_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
      intro v _
      exact (sum_slab (state v.val) (weight v.val) (expected N cell c edgeID portID state g x hs v)).trans
        (models v.val (fun e j => (wire N cell c edgeID portID v e j).elim g x) (fun p j => x (port N cell c edgeID portID v p j)))

include loc fit span get fixed in
/-- The complete sum of the physically relocated programs and their sparse bindings is
the contracted cell tensor on its actual crossing words and attached exterior ports. -/
theorem sum_cell [Fintype C] [DecidableEq C]
    (position : C → {z : EuclideanSpace ℝ (Fin D) // ‖z‖ ≤ 1}) (table : N.Tables R)
    (models : ∀ v, (state v).Models N edgeID portID v (hs v) (weight v) table)
    (w : ∀ e : Boundary N cell c, Fin (N.width e.val.val) → Bool)
    (args : ∀ u : {u : P // cell (N.attach u) = c}, Fin (bits u.val) → Bool) :
    let values : ∀ u : Supplied N cell c, Fin (suppliedWidth N cell c u) → Bool := fun u =>
      match u with | .inl e => w e | .inr p => args p
    let x := (suppliedWords N cell c edgeID portID).symm values
    (∑ g, ∑ a, ∏ v : {v : N.Site // cell v = c},
      siteFactor N cell c siteID edgeID portID state weight merged base g x v a) =
    N.cellTables cell position table c w args := by
  intro values x
  refine (Finset.sum_congr rfl (fun g _ => ?_)).trans (sum_factor N cell c edgeID portID position table w args)
  refine Eq.trans ?_ (sum_siteFactor N cell c siteID edgeID portID state
    weight merged base g x hs loc fit span get fixed table models)
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.prod_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)

end Packing.Inherited.Placement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedTieFields
section
/-! # Numeric fields of the installed final incidence ties

Both half-open intervals of a tie fit the physical assignment bank. The
proof uses the ends of the allocated words, including a zero-width word at
the very end of its region. The finite row IDs determine ordering only.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Placement

open Crossing CellAddresses CellSparse
open scoped Classical

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns)
    (edgeID : N.Edge ↪ Fin M) (portID : P ↪ Fin np) (state : N.Site → Site)
    (v : {v : N.Site // cell v = c})

/-- The physical cable or port word ends within the owning cell's three allocated regions. -/
theorem physicalStart_end_le (r : Row N v.val) :
    physicalStart N cell c edgeID portID state v r + width N v.val r ≤
      guessedSize N cell c + siteSize N cell c (fun u => (state u).size) + suppliedSize N cell c := by
  let aux := fun u => (state u).size
  cases r with
  | inl e =>
    change wireBase N cell c edgeID portID aux v e + N.width e.val ≤
      externalBase N cell c aux + suppliedSize N cell c
    unfold wireBase
    split
    · apply (CellSlabs.end_le_capacity _ _ _).trans
      change guessedSize N cell c ≤ guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c
      omega
    · rw [Nat.add_assoc]
      exact Nat.add_le_add_left (CellSlabs.end_le_capacity _ _ _) _
  | inr p =>
    change portBase N cell c edgeID portID aux v p + bits p.val ≤
      externalBase N cell c aux + suppliedSize N cell c
    rw [portBase,Nat.add_assoc]
    exact Nat.add_le_add_left (CellSlabs.end_le_capacity _ _ _) _

/-- The staged copy of the row ends within the site's actual allocated slab. -/
theorem stagedStart_end_le (hin : (state v.val).incoming = incoming N v.val) (r : Row N v.val) :
    siteBase N cell c siteID (fun u => (state u).size) v + (state v.val).work +
      localStart N edgeID portID v.val r + width N v.val r ≤
      guessedSize N cell c + siteSize N cell c (fun u => (state u).size) := by
  have localEnd : localStart N edgeID portID v.val r + width N v.val r ≤ incoming N v.val := by
    cases r with
    | inl e => exact wireEnd_le N edgeID portID v.val e
    | inr p => exact portEnd_le N edgeID portID v.val p
  have h := siteBase_fits N cell c siteID (fun u => (state u).size) v
  change siteBase N cell c siteID (fun u => (state u).size) v + ((state v.val).work+(state v.val).incoming) ≤ _ at h
  rw [hin] at h
  omega

/-- All numeric guard fields of one installed equality are bounded by the bank
length plus one. The extra one also covers the unit lane stride when the bank is empty. -/
theorem tie_guardBound (hin : (state v.val).incoming = incoming N v.val) (r : Row N v.val) :
    (tie N cell c siteID edgeID portID state v r).GuardBound
      (guessedSize N cell c + siteSize N cell c (fun u => (state u).size) + suppliedSize N cell c + 1) := by
  have hl := stagedStart_end_le N cell c siteID edgeID portID state v hin r
  have hr := physicalStart_end_le N cell c edgeID portID state v r
  let U := guessedSize N cell c + siteSize N cell c (fun u => (state u).size) + suppliedSize N cell c + 1
  change 1 ≤ U ∧ width N v.val r ≤ U ∧
    (siteBase N cell c siteID (fun u => (state u).size) v+(state v.val).work+localStart N edgeID portID v.val r ≤ U ∧
      0 ≤ U ∧ 1 ≤ U) ∧ (physicalStart N cell c edgeID portID state v r ≤ U ∧ 0 ≤ U ∧ 1 ≤ U)
  dsimp only [U]
  omega

/-- Every installed final tie satisfies the compact guard bound, in its actual public row order. -/
theorem ties_guardBound (hin : (state v.val).incoming = incoming N v.val) (r : Record)
    (hr : r ∈ ties N cell c siteID edgeID portID state v) :
    r.GuardBound (guessedSize N cell c + siteSize N cell c (fun u => (state u).size) + suppliedSize N cell c + 1) := by
  obtain ⟨row,_,rfl⟩ := List.mem_map.mp hr
  exact tie_guardBound N cell c siteID edgeID portID state v hin row

/-- The full transported fields of every final binding record satisfy the same local bound. -/
theorem ties_recordFields (hin : (state v.val).incoming = incoming N v.val) (r : Record)
    (hr : r ∈ ties N cell c siteID edgeID portID state v) :
    Packet.RecordFields r (guessedSize N cell c + siteSize N cell c (fun u => (state u).size) +
      suppliedSize N cell c + 1) := by
  obtain ⟨row,_,rfl⟩ := List.mem_map.mp hr
  exact ⟨tie_guardBound N cell c siteID edgeID portID state v hin row,trivial⟩

/-- The transported equality has nine scalar fields regardless of its width and base addresses. -/
theorem ties_record_length (r : Record) (hr : r ∈ ties N cell c siteID edgeID portID state v) :
    (Packet.record r).length = 9 := by
  obtain ⟨row,_,rfl⟩ := List.mem_map.mp hr
  rfl

end Packing.Inherited.Placement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedMergeField
section
/-! # Signed observation products of merged physical directories

The scalar of a guarded one-copy factor is zero when its table read rejects.
Multiplication of these scalars in record order handles both unsuccessful
private reads and successful selections of a zero field entry. The combined
directory checks one public count for each actual field position. Its signed
weight times the executed power scanner is the product of the site scalars
exactly on the matching counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.MergeField

open CellSparse
open private mapM_product from OAI.Fused.B0375x0
open scoped Classical

variable {K : Type*} [Field K] (values : ℕ → K)

/-- The field value of all successful private reads after the local record checks. -/
noncomputable def guarded (D : Directory) (bank : ℕ → Bool) : K :=
  if ∀ r ∈ D.records, r.Valid D.boxes bank then (D.observations bank).elim 0 (fieldWeight values) else 0

private theorem observations_eq (D : Directory) (bank : ℕ → Bool) :
    (D.observations bank).elim 0 (fieldWeight values) =
      (D.occurrences.map (fun o => (o.factor.observe bank o.offset o.copy).elim 0 (fieldEntry values))).prod := by
  have h := mapM_product D.occurrences (fun o => o.factor.observe bank o.offset o.copy) (fieldEntry values)
  exact (congrArg ((D.observations bank).elim 0) (funext (fieldWeight_eq_prod values))).trans h

private theorem guarded_product {A : Type*} (sites : List A) (ok : A → Prop) [DecidablePred ok] (f : A → K) :
    (if ∀ i ∈ sites, ok i then (sites.map f).prod else 0) =
    (sites.map (fun i => if ok i then f i else 0)).prod := by
  induction sites with
  | nil => simp
  | cons i sites ih =>
    by_cases hi : ok i
    · simp only [List.forall_mem_cons,hi,true_and,List.map_cons,List.prod_cons,ite_true,←ih]
      split <;> simp
    · simp [hi]

/-- Physical concatenation multiplies all local values in the actual stable order,
including rejection and zero-weight choices. Every local row sees the common box table. -/
theorem guarded_merge {A : Type*} (sites : List A) (boxes : A → List (List Factor))
    (rows : A → List Record) (reports : List (List ℕ)) (bank : ℕ → Bool) :
    guarded values (Directory.mergeSites sites boxes rows reports) bank =
    (sites.map (fun i => guarded values ⟨sites.flatMap boxes,rows i,[]⟩ bank)).prod := by
  let merged := sites.flatMap boxes
  let localDir := fun i => (⟨merged,rows i,[]⟩ : Directory)
  let ok := fun i => ∀ r ∈ rows i, r.Valid merged bank
  let f := fun i => ((localDir i).observations bank).elim 0 (fieldWeight values)
  have valid : (∀ r ∈ (Directory.mergeSites sites boxes rows reports).records,
      r.Valid (Directory.mergeSites sites boxes rows reports).boxes bank) ↔ ∀ i ∈ sites, ok i := by
    simp only [Directory.mergeSites,List.forall_mem_flatMap,ok,merged]
  have product : ((Directory.mergeSites sites boxes rows reports).observations bank).elim 0 (fieldWeight values) =
      (sites.map f).prod := by
    rw [observations_eq values,Directory.mergeSites_occurrences]
    let score := fun o : Occurrence => (o.factor.observe bank o.offset o.copy).elim 0 (fieldEntry values)
    have split (is : List A) :
        ((is.flatMap (fun i => (localDir i).occurrences)).map score).prod = (is.map f).prod := by
      induction is with
      | nil => rfl
      | cons i is ih =>
        simp only [List.flatMap_cons,List.map_append,List.prod_append,List.map_cons,List.prod_cons,ih]
        exact congrArg (· * _) (observations_eq values (localDir i) bank).symm
    exact split sites
  unfold guarded
  rw [if_congr valid product rfl]
  let _ : DecidablePred ok := fun i => List.decidableBAll (Record.Valid merged bank) (rows i)
  exact guarded_product sites ok f

/-- Report words match the actual aggregate read. A rejected table read needs no report choice. -/
def Matches (D : Directory) (bank : ℕ → Bool) : Prop :=
  ∀ obs, D.observations bank = some obs → countsValid bank D.reportedCounts obs

variable [Fintype K]

/-- Actual checker output times the finite-field power scanner on the reported bit lists. -/
noncomputable def checked (D : Directory) (bank : ℕ → Bool) (v : Fin D.reportedCounts.length → K) : K :=
  let counts := fun i : Fin D.reportedCounts.length => D.reportedCounts[i].map bank
  (D.weight bank : K) * FieldStack.productPaths (FieldPowers.program v) FieldPowers.factor (fun _ => 1)
    (1+∑ i, (2*(counts i).length+2)) (.visit (Fin.last _)) counts

/-- The exact count gate between the executed scanner and the unrestricted signed factor product. -/
theorem checked_eq (D : Directory) (bank : ℕ → Bool) (v : Fin D.reportedCounts.length → K) :
    checked D bank v = if Matches D bank then guarded (FieldPowers.entry v) D bank else 0 := by
  unfold checked
  rw [FieldPowers.cell_weight]
  unfold Matches guarded
  cases he : D.observations bank with
  | none => simp
  | some obs =>
    by_cases hg : ∀ r ∈ D.records, r.Valid D.boxes bank
    · by_cases hc : countsValid bank D.reportedCounts obs
      · simp [hc,fieldWeight]
      · simp [hc]
    · simp [hg]

/-- The common counts filter a product of individual site field factors. -/
theorem checked_merge {A : Type*} (sites : List A) (boxes : A → List (List Factor))
    (rows : A → List Record) (reports : List (List ℕ)) (bank : ℕ → Bool) (v : Fin reports.length → K) :
    let D := Directory.mergeSites sites boxes rows reports
    checked D bank v = if Matches D bank then
      (sites.map (fun i => guarded (FieldPowers.entry v) ⟨sites.flatMap boxes,rows i,[]⟩ bank)).prod else 0 := by
  dsimp only
  exact (checked_eq (Directory.mergeSites sites boxes rows reports) bank v).trans
    (if_congr Iff.rfl (guarded_merge (FieldPowers.entry v) sites boxes rows reports bank) rfl)

end Packing.Inherited.MergeField

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSubdivisionSlices
section
/-! # Exact incidence intervals at a retained site of a wire subdivision

A former source reads hop zero; a destination reads the last hop. When a
subdivided loop returns to its source, the old table's single word comes from
hop zero. Equality relays test all adjacent hops separately. Exterior ports
keep their original attachments. One whole-word interval per nonempty input
binds the old sparse tape to the corresponding new physical lanes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing Placement
open scoped Classical

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (route : N.WireRoutes) (v : N.Site)
local notation "G" => N.subdivide route

/-- Source-first endpoint choice of the subdivided local table, including self-loops. -/
noncomputable def endpoint (e : Incident N v) : Incident G (.inl v) :=
  if h : N.src e.val = v then ⟨⟨e.val,0⟩,Or.inl (congrArg Sum.inl h)⟩
  else ⟨⟨e.val,Fin.last _⟩,Or.inr (by simp [Network.subdivide,e.property.resolve_left h])⟩

omit [Fintype P] in
/-- The subdivided table always reads a word of exactly the old width. -/
@[simp] theorem endpoint_width (e : Incident N v) : (G).width (endpoint N route v e).val = N.width e.val := by
  unfold endpoint
  split <;> rfl

/-- An exterior port keeps its old name and attaches to the retained source site. -/
def attached (p : Attached N v) : Attached G (.inl v) := ⟨p.val,congrArg Sum.inl p.property⟩

/-- The actual new incident word used by the prior site table. -/
noncomputable def nextRow : Row N v → Row G (.inl v) :=
  Sum.map (endpoint N route v) (attached N route v)

variable (oldID : N.Edge ↪ Fin m) (newID : (N.subdivide route).Edge ↪ Fin n) (portID : P ↪ Fin np)

/-- One physical copy from a chosen endpoint word into its old site-local input slot. -/
noncomputable def slice (r : Row N v) : Slice :=
  ⟨localStart N oldID portID v r,localStart G newID portID (.inl v) (nextRow N route v r),width N v r⟩

/-- The public rows are emitted in source ID order. Empty old words consume no records. -/
noncomputable def cuts : List Slice :=
  ((ordered N oldID portID v).filter fun r => decide (0 < width N v r)).map (slice N route v oldID newID portID)

/-- The location of each old input bit in the newly presented incidence array. -/
noncomputable def nextLane : InputLane N v → InputLane G (.inl v)
  | .inl ⟨e,j⟩ => .inl ⟨endpoint N route v e,Fin.cast (endpoint_width N route v e).symm j⟩
  | .inr ⟨p,j⟩ => .inr ⟨attached N route v p,j⟩

/-- Project the subdivided incidence vector onto the old source-first table input. -/
noncomputable def read : Fin (incoming N v) → Fin (incoming G (.inl v)) :=
  sourceOrder G newID portID (.inl v) ∘ nextLane N route v ∘ (sourceOrder N oldID portID v).symm

private theorem limits (r : Row N v) :
    (slice N route v oldID newID portID r).oldStart+width N v r ≤ incoming N v ∧
    (slice N route v oldID newID portID r).newStart+width N v r ≤ incoming G (.inl v) := by
  cases r with
  | inl e =>
    refine ⟨wireEnd_le N oldID portID v e,?_⟩
    change wireStart G newID portID (.inl v) (endpoint N route v e) + N.width e.val ≤ _
    rw [←endpoint_width N route v e]
    exact wireEnd_le G newID portID (.inl v) (endpoint N route v e)
  | inr p =>
    exact ⟨portEnd_le N oldID portID v p,portEnd_le G newID portID (.inl v) (attached N route v p)⟩

private theorem lane (r : Row N v) (j : Fin (width N v r)) :
    ∃ k : Fin (incoming N v), k.val = (slice N route v oldID newID portID r).oldStart+j.val ∧
      (read N route v oldID newID portID k).val = (slice N route v oldID newID portID r).newStart+j.val := by
  cases r with
  | inl e =>
    refine ⟨sourceOrder N oldID portID v (.inl ⟨e,j⟩),wireOrdinal N oldID portID v e j,?_⟩
    simp only [read,Function.comp_apply,Equiv.symm_apply_apply,nextLane]
    exact wireOrdinal G newID portID (.inl v) (endpoint N route v e) _
  | inr p =>
    refine ⟨sourceOrder N oldID portID v (.inr ⟨p,j⟩),portOrdinal N oldID portID v p j,?_⟩
    simp only [read,Function.comp_apply,Equiv.symm_apply_apply,nextLane]
    exact portOrdinal G newID portID (.inl v) (attached N route v p) j

private theorem has_cut (r : Row N v) (positive : 0 < width N v r) :
    slice N route v oldID newID portID r ∈ cuts N route v oldID newID portID := by
  apply List.mem_map.mpr ⟨r,?_,rfl⟩
  apply List.mem_filter.mpr
  exact ⟨by simp [ordered],decide_eq_true positive⟩

/-- The sparse whole-word rows cover exactly the canonical reading of every old bit. -/
theorem covers : Covers (incoming N v) (incoming G (.inl v)) (cuts N route v oldID newID portID)
    (read N route v oldID newID portID) := by
  refine { oldFit := ?old, newFit := ?new, agrees := ?agrees, covers := ?covers }
  case old =>
    rintro p hp
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
    exact (limits N route v oldID newID portID r).1
  case new =>
    rintro p hp
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
    exact (limits N route v oldID newID portID r).2
  case agrees =>
    rintro p hp
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
    intro j
    obtain ⟨k,ho,hn⟩ := lane N route v oldID newID portID r j
    exact (congrArg (fun t => (read N route v oldID newID portID t).val) (Fin.ext ho).symm).trans hn
  case covers =>
    intro k
    obtain ⟨a,rfl⟩ := (sourceOrder N oldID portID v).surjective k
    rcases a with ⟨e,j⟩ | ⟨p,j⟩
    · exact ⟨_,has_cut N route v oldID newID portID (.inl e) (Nat.zero_lt_of_lt j.isLt),j,
        (wireOrdinal N oldID portID v e j).symm⟩
    · exact ⟨_,has_cut N route v oldID newID portID (.inr p) (Nat.zero_lt_of_lt j.isLt),j,
        (portOrdinal N oldID portID v p j).symm⟩

/-- One record per nonempty old incidence, independent of each represented word's width. -/
theorem cuts_count : (cuts N route v oldID newID portID).length ≤
    Fintype.card (Incident N v)+Fintype.card (Attached N v) := by
  simp only [cuts,List.length_map]
  exact (List.length_filter_le ..).trans_eq (by simp [ordered,Row])

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI
end
