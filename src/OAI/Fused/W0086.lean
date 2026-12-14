-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0058
import OAI.Fused.B0355x0
import OAI.Computability.BorderVNP.PackedFinalCellSupplement
import OAI.Fused.W0056
import OAI.Fused.W0005a
import OAI.Fused.B0390x0
import OAI.Fused.W0069
import OAI.Computability.BorderVNP.DiagonalExternalSewFields
import OAI.Fused.W0030
import OAI.Fused.W0062
import OAI.Fused.W0072a
import OAI.Fused.B0374x1
import OAI.Fused.W0053
import OAI.Fused.W0071

-- SOURCE OAI.Computability.BorderVNP.PackedFinalTieOrder
section
/-! # Fixed public row order of the final incidence ties

Each original incidence contributes one tie, including empty words. A cable with both
ends at the same site contributes its canonical source-side row. Restricting the global
cable-and-port order to a site reproduces that site's intrinsic placement order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening.PublicCapacity Placement Subdivision
open private order_facts increasing from OAI.Fused.W0058
open scoped Classical

/-- Public index of a final tie: both endpoint slots of each cable precede all exterior ports. -/
def ordinal {m np : ℕ} : Gates.Old m np ≃ Fin (m*2+np) :=
  let side := (Equiv.prodCongr (Equiv.refl (Fin m)) finTwoEquiv.symm).trans finProdFinEquiv
  (side.sumCongr (Equiv.refl (Fin np))).trans finSumFinEquiv

/-- Complete static rectangle for final cable-end and exterior ties. -/
def staticRows (m np : ℕ) : List (Gates.Old m np) := (List.finRange (m*2+np)).map ordinal.symm

variable {D np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {s : Shape} (old : Rows s N) (portID : P ↪ Fin np)

/-- Filtering real enabled owners retains precisely their named incidences in their canonical
order. Zero-width cables and ports participate in the same ordering proof. -/
theorem selected_names (v : N.Site) (keep : Gates.Old s.edges np → Bool)
    (correct : ∀ t, keep t = true ↔ ∃ r : Placement.Row N v, Gates.nameOld old portID v r = t) :
    (staticRows s.edges np).filter keep = (ordered N old.edge portID v).map (Gates.nameOld old portID v) := by
  let xs := (List.finRange (s.edges*2+np)).filter fun i => keep (ordinal.symm i)
  let names := Gates.nameOld old portID v
  let f := ordinal ∘ names
  obtain ⟨dup,order,all⟩ := order_facts old portID v
  have inject : Function.Injective f := ordinal.injective.comp names.injective
  have mem (i) : i ∈ xs ↔ i ∈ (ordered N old.edge portID v).map f := by
    simp only [xs,List.mem_filter,List.mem_finRange,true_and,correct,List.mem_map,all,true_and]
    constructor
    · rintro ⟨r,hr⟩
      exact ⟨r,(congrArg ordinal hr).trans (ordinal.apply_symm_apply i)⟩
    · rintro ⟨r,hr⟩
      exact ⟨r,((ordinal.symm_apply_apply (names r)).symm.trans (congrArg ordinal.symm hr))⟩
  have perm := (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (dup.map inject)).mpr mem
  have source : (List.finRange (s.edges*2+np)).Pairwise (· ≤ ·) :=
    List.ofFn_id _ ▸ (monotone_id : Monotone (id : Fin (s.edges*2+np) → _)).sortedLE_ofFn.pairwise
  have target : ((ordered N old.edge portID v).map f).Pairwise (· ≤ ·) :=
    List.Pairwise.map f (fun a b h => (increasing (extra := 0) old portID v a b h).le) order
  have same : xs = (ordered N old.edge portID v).map f := perm.eq_of_pairwise' (source.filter _) target
  rw [staticRows,List.filter_map]
  change xs.map ordinal.symm = _
  rw [same,List.map_map]
  simp only [f,names,Function.comp_def,Equiv.symm_apply_apply]

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFinalReportTemplate
section
/-! # Count and private-wire fields in the actual sorted public packet template -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FinalReports

open Crossing CellAddresses CellAddressViews CellAddressPhysical CellAddressCircuit ParseBatchSort
open VPVNP.VerifierNetwork CellPacketGeometry.LiveWords CellPacketGeometry.SiteWords
open DiagonalTallyCellReports Inherited
open scoped Classical

variable {s m n C g digits w : ℕ} {E I Orig : Type}

/-- Install the fixed operand list in the native emitter template. Existing
site records and one-copy box references retain their physical row ordering. -/
def Template.installReports (T : Template E I Orig s C) (g digits : ℕ) :
    Template (Pin C g digits ⊕ E) I Orig s C where
  boxes := T.boxes
  format := T.format
  privateWires c := .inl (.inl c)
  reports c := (countPins c).map (List.map Sum.inl)

variable {σ : Type*} [Fintype σ] [Fintype E]

/-- Shared gate list exposing the computed report operands and the other
upstream public fields on the emitter's combined input alphabet. -/
noncomputable def joinFields (base : Frame σ (View s m n C × Fin w)) (rest : Frame σ (E × Fin w)) :
    Frame σ ((Pin C g digits ⊕ E) × Fin w) :=
  (Crossing.parallelFrame (frame base) rest).select (fun z => z.1.elim (fun p => .inl (p,z.2)) (fun e => .inr (e,z.2)))

theorem joinFields_size (base : Frame σ (View s m n C × Fin w)) (rest : Frame σ (E × Fin w)) :
    (joinFields (g := g) (digits := digits) base rest).size ≤
      base.size+(C+C*g*digits)*w*(100*(w+1))+rest.size := by
  rw [joinFields,Frame.select_size,Crossing.parallelFrame_size]
  exact Nat.add_le_add_right (frame_size base) _

variable {D d k : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  (cell : N.Site → Fin C) (state : N.Site → Site)

/-- Passing from the physical finite cell IDs to their natural numerals
preserves all three measured bank widths. -/
theorem bank_sizes (c : Fin C) :
    guessedSize N (fun v => (cell v).val) c.val = guessedSize N cell c ∧
    siteSize N (fun v => (cell v).val) c.val (fun v => (state v).size) =
      siteSize N cell c (fun v => (state v).size) ∧
    suppliedSize N (fun v => (cell v).val) c.val = suppliedSize N cell c := by
  refine ⟨?_,?_,?_⟩
  · let a : N.InsideEdge (fun v => (cell v).val) c.val ≃ N.InsideEdge cell c :=
      Equiv.subtypeEquivRight fun i => by simp only [Fin.val_inj]
    unfold guessedSize
    convert! Fintype.sum_equiv a (fun e => N.width e.val) (fun e => N.width e.val) (fun _ => rfl) using 1 <;>
      exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)
  · let a : {v : N.Site // (cell v).val = c.val} ≃ {v : N.Site // cell v=c} :=
      Equiv.subtypeEquivRight fun _ => Fin.val_inj
    unfold siteSize
    convert! Fintype.sum_equiv a (fun v => (state v.val).size) (fun v => (state v.val).size) (fun _ => rfl) using 1 <;>
      exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)
  · let a : Boundary N (fun v => (cell v).val) c.val ≃ Boundary N cell c :=
      { toFun := fun e => ⟨⟨e.val.val,fun he => e.val.property (congrArg Fin.val he)⟩,
          e.property.imp (fun h => Fin.ext h) (fun h => Fin.ext h)⟩
        invFun := fun e => ⟨⟨e.val.val,fun he => e.val.property (Fin.ext he)⟩,
          e.property.imp (congrArg Fin.val) (congrArg Fin.val)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let b := Equiv.subtypeEquivRight (p := fun u => (cell (N.attach u)).val = c.val)
      (q := fun u => cell (N.attach u)=c) (fun _ => Fin.val_inj)
    unfold suppliedSize
    convert! Fintype.sum_equiv (Equiv.sumCongr a b) (suppliedWidth N (fun v => (cell v).val) c.val)
      (suppliedWidth N cell c) (fun i => by cases i <;> rfl) using 1 <;>
      exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)

variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
  (F : Fields s m n C d k w σ) {x : σ → Bool}
  (h : Represents N cell (fun v => (state v).size) siteID edgeID portID F x)
  (fit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)
  (T : Template E I Orig s C) (rest : Frame σ (E × Fin w)) (owner : Fin s → Fin C)
  (localWords : Fin s → I → ℕ) (anchor : Fin s → Fin s)

include h fit

/-- Evaluation and owner sorting deliver the actual private-bank end and the
complete list of gadget count addresses to the cell. The field words come from
the physical marker frame. -/
theorem emitted (c : Fin C)
    (room : guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c+g*digits ≤ 2^w) :
    let f := joinFields (g := g) (digits := digits) (CellAddressViews.frame F) rest
    let args := fun p => value fun j => f.eval x (p,j)
    let G := ((Template.installReports T g digits).directory owner args localWords).regroup anchor
    G.privateWires c = FinalCell.privateBits N (fun v => (cell v).val) state c.val ∧
      G.reports c = countFields (FinalCell.countBase N (fun v => (cell v).val) state c.val) g digits := by
  obtain ⟨hguess,hsite,hsupply⟩ := bank_sizes N cell state c
  have hp := private_value (g := g) (digits := digits) N cell (fun v => (state v).size) siteID edgeID portID F h fit c
  have hc := countPins_value N cell (fun v => (state v).size) siteID edgeID portID F h fit c room
  dsimp only [Directory.regroup,Template.directory,Template.installReports]
  simp only [joinFields,Frame.select_eval,Sum.elim_inl,Crossing.parallelFrame_eval_inl,
    Function.comp_def,List.map_ofFn,countPins] at hc ⊢
  simpa only [FinalCell.privateBits,FinalCell.countBase,hguess,hsite,hsupply] using And.intro hp hc

omit fit in
/-- The terminal tile load and the actual external report length give the
width conditions for every physical marker and for the selected count fields. -/
theorem emitted_of_load (c : Fin C) (M E₀ : ℕ)
    (hin : ∀ v, (state v).incoming = incoming N v)
    (hexp : ∀ u : Fin C, Shortening.localRecords N true (fun v => (state v).staticNodes)
      (fun v => (state v).expandedLoad) (fun v => cell v=u) ≤ M)
    (hext : suppliedSize N cell c + g*digits ≤ E₀) (width : 3*M+E₀ < 2^w) :
    let f := joinFields (g := g) (digits := digits) (CellAddressViews.frame F) rest
    let args := fun p => value fun j => f.eval x (p,j)
    let G := ((Template.installReports T g digits).directory owner args localWords).regroup anchor
    G.privateWires c = FinalCell.privateBits N (fun v => (cell v).val) state c.val ∧
      G.reports c = countFields (FinalCell.countBase N (fun v => (cell v).val) state c.val) g digits := by
  have cap (u : Fin C) := (merged_bank_capacity N state cell u hin).trans (Nat.mul_le_mul_left 3 (hexp u))
  apply emitted N cell state siteID edgeID portID F h (fun u => (cap u).trans_lt (by omega)) T rest owner localWords anchor c
  have hprivate := (Nat.le_add_right _ (suppliedSize N cell c)).trans (cap c)
  omega

end Packing.FinalReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFinalTieNatural
section
/-! # Finite cell keys and the physical addresses of final binding records

Passing to the natural numeral of a finite cell preserves the start of each guessed cable,
each site slab, each crossing endpoint and each attached external port. The comparison
is on the start itself, including the start of a word of width zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing CellAddresses
open private endRow from OAI.Fused.B0061x1
open private offset from OAI.Fused.W0005a
open scoped Classical

private theorem start_congr {A B : Type*} (i : Fintype A) (j : Fintype B) (f : A ≃ B)
    (a : A ↪ ℕ) (b : B ↪ ℕ) (u : A → ℕ) (v : B → ℕ)
    (rows : ∀ z, a z = b (f z)) (widths : ∀ z, u z = v (f z)) (z : A) :
    @CellSlabs.start _ i a u z = @CellSlabs.start _ j b v (f z) := by
  let _ := i
  let _ := j
  unfold CellSlabs.start
  apply Fintype.sum_equiv f
  intro t
  rw [rows t,rows z,widths t]

variable {D s m np C : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (c : Fin C)
local notation3 "key" => fun v => (cell v).val

private def inside : N.InsideEdge key c.val ≃ N.InsideEdge cell c :=
  Equiv.subtypeEquivRight fun _ => by simp only [Fin.val_inj]

private def boundary : Boundary N key c.val ≃ Boundary N cell c where
  toFun e := ⟨⟨e.val.val,fun h => e.val.property (congrArg Fin.val h)⟩,
    e.property.imp (fun h => Fin.ext h) (fun h => Fin.ext h)⟩
  invFun e := ⟨⟨e.val.val,fun h => e.val.property (Fin.ext h)⟩,
    e.property.imp (congrArg Fin.val) (congrArg Fin.val)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def supplied : Supplied N key c.val ≃ Supplied N cell c :=
  Equiv.sumCongr (boundary N cell c) (Equiv.subtypeEquivRight fun _ => Fin.val_inj)

variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin np) (state : N.Site → Site)
local notation3 "size" => fun u => (state u).size

omit [Fintype P] in
private theorem supplied_number (t : Supplied N key c.val) :
    suppliedRow N key c.val edgeID portID t = suppliedRow N cell c edgeID portID (supplied N cell c t) := by
  rcases t with e | p
  · have ends : endRow N key c.val edgeID e = endRow N cell c edgeID (boundary N cell c e) := by
      simp only [endRow,Function.Embedding.coeFn_mk,boundary,Equiv.coe_fn_mk,Fin.val_inj]
      by_cases h : cell (N.src e.val.val) = c <;> simp [h]
    exact congrArg (fun z : Fin m ⊕ Fin m => ((finSumFinEquiv (Sum.inl (finSumFinEquiv z) :
      Fin (m+m) ⊕ Fin np)) : ℕ)) ends
  · rfl

omit [Fintype P] in
private theorem supplied_start (i : Fintype (Supplied N key c.val)) (j : Fintype (Supplied N cell c))
    (t : Supplied N key c.val) :
    @CellSlabs.start _ i (suppliedRow N key c.val edgeID portID) (suppliedWidth N key c.val) t =
      @CellSlabs.start _ j (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) (supplied N cell c t) :=
  @start_congr _ _ i j (supplied N cell c) _ _ _ _ (supplied_number N cell c edgeID portID)
    (fun z => by cases z <;> rfl) t

private theorem external : externalBase N key c.val size = externalBase N cell c size := by
  obtain ⟨g,s,_⟩ := FinalReports.bank_sizes N cell state c
  exact congrArg₂ Nat.add g s

private theorem site (v : {v : N.Site // cell v = c}) :
    siteBase N key c.val siteID size ⟨v.val,congrArg Fin.val v.property⟩ = siteBase N cell c siteID size v := by
  let eqv : {v : N.Site // (cell v).val = c.val} ≃ {v : N.Site // cell v = c} :=
    Equiv.subtypeEquivRight fun _ => Fin.val_inj
  apply congrArg₂ Nat.add (FinalReports.bank_sizes N cell state c).1
  apply @start_congr _ _ _ _ eqv <;> intro _ <;> rfl

private theorem wire (v : {v : N.Site // cell v = c}) (e : Incident N v.val) :
    wireBase N key c.val edgeID portID size ⟨v.val,congrArg Fin.val v.property⟩ e =
      wireBase N cell c edgeID portID size v e := by
  by_cases h : cell (N.src e.val) = cell (N.dst e.val)
  · simp only [wireBase,h,dite_true]
    apply @start_congr _ _ _ _ (inside N cell c) <;> intro _ <;> rfl
  · have hn : (cell (N.src e.val)).val ≠ (cell (N.dst e.val)).val := fun H => h (Fin.ext H)
    simp only [wireBase,h,hn,dite_false]
    apply congrArg₂ Nat.add (external N cell c state)
    apply supplied_start N cell c edgeID portID

private theorem port (v : {v : N.Site // cell v = c}) (p : Attached N v.val) :
    portBase N key c.val edgeID portID size ⟨v.val,congrArg Fin.val v.property⟩ p =
      portBase N cell c edgeID portID size v p := by
  apply congrArg₂ Nat.add (external N cell c state)
  apply supplied_start N cell c edgeID portID

/-- The natural-labelled private cell binding and the finite-labelled physical emitter have
the same entire record list, including empty incidences and both classes of cable endpoints. -/
theorem binding_nat (v : N.Site) :
    Placement.ties N key (cell v).val siteID edgeID portID state ⟨v,rfl⟩ =
      Placement.ties N cell (cell v) siteID edgeID portID state ⟨v,rfl⟩ := by
  unfold Placement.ties
  apply List.map_congr_left
  intro r _
  have hs := site N cell (cell v) siteID state ⟨v,rfl⟩
  rcases r with e | p
  · have hw := wire N cell (cell v) edgeID portID state ⟨v,rfl⟩ e
    simp only [Placement.tie,offset,Placement.physicalStart,Sum.elim_inl,hs,hw]
  · have hp := port N cell (cell v) edgeID portID state ⟨v,rfl⟩ p
    simp only [Placement.tie,offset,Placement.physicalStart,Sum.elim_inr,hs,hp]

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFinalReportSpare
section
/-! # Real count fields and the skipped owner in the native history template

The physical address frame ranges over the real cells. The history sorter
also has one last, skipped owner for unused rows. That owner's private-size
word uses one shared false pin and its empty report list contributes one
encoded length word. Other public fields include the original slot offsets.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FinalReports.Spare

open Crossing CellAddresses CellAddressViews CellAddressPhysical CellAddressCircuit ParseBatchSort
  VPVNP.VerifierNetwork CellPacketGeometry CellPacketGeometry.LiveWords CellPacketGeometry.SiteWords
  Inherited Inherited.FrozenTape CellSparse.Packet DiagonalTallyCellReports
open Diagonal.ExternalSew.FieldExport (constants constants_eval constants_size)
open private zero_value from OAI.Fused.B0290
open scoped Classical

/-- Shared report pins, the spare's literal zero, and the independent public
fields used elsewhere by the chronological packet emitter. -/
abbrev Field (C g digits : ℕ) (E : Type) := Option (Pin C g digits) ⊕ E

variable {a s m n C g digits w : ℕ} {E I Orig : Type}

/-- Source of the true private-wire word for each owner of the history table. -/
def priv : Fin (C+1) → Field C g digits E :=
  Fin.lastCases (.inl none) (fun c => .inl (some (.inl c)))

/-- Real rows have the complete gadget-major field list. The skipped owner
has an empty report list, including when there are no real cells. -/
def reports : Fin (C+1) → List (List (Field C g digits E)) :=
  Fin.lastCases [] (fun c => (countPins c).map (List.map (fun p => .inl (some p))))

/-- Install the spare-aware public report metadata on the full history roster. -/
def install (T : Template E I Orig s (C+1)) (g digits : ℕ) : Template (Field C g digits E) I Orig s (C+1) where
  boxes := T.boxes
  format := T.format
  privateWires := priv
  reports := reports

/-- Select a report wire, the shared literal-zero wire, or an independent
public operand at its original bit position. -/
def fieldPin {σ : Type*} (live : (Pin C g digits ⊕ E) × Fin w → σ) (zero : σ) :
    Field C g digits E × Fin w → σ
  | (.inl none,_) => zero
  | (.inl (some p),j) => live (.inl p,j)
  | (.inr p,j) => live (.inr p,j)

variable {σ : Type*} [Fintype σ] [Fintype E]

/-- Actual word frame for all real cells, plus the single constant wire
used for every bit of the skipped cell's private size. -/
noncomputable def fields (base : Frame σ (View s m n C × Fin w)) (rest : Frame σ (E × Fin w)) :
    Frame σ (Field C g digits E × Fin w) :=
  ((constants _).subst (joinFields base rest)).select (fieldPin Sum.inl (.inr false))

/-- The optional field costs at most two shared constant gates in addition
to the real physical address frame and the independent public operand frame. -/
theorem fields_size (base : Frame σ (View s m n C × Fin w)) (rest : Frame σ (E × Fin w)) :
    (fields (g := g) (digits := digits) base rest).size ≤
      base.size+(C+C*g*digits)*w*(100*(w+1))+rest.size+2 := by
  rw [fields,Frame.select_size,Frame.subst_size]
  have h := joinFields_size (g := g) (digits := digits) base rest
  have hc := constants_size ((Pin C g digits ⊕ E) × Fin w)
  omega

/-- Evaluation exposes the same physical report and public operands for
every real cell, and a genuine false Boolean at the spare. -/
theorem fields_eval (base : Frame σ (View s m n C × Fin w)) (rest : Frame σ (E × Fin w))
    (x : σ → Bool) (p : Field C g digits E) (j : Fin w) :
    (fields base rest).eval x (p,j) =
      p.elim (fun o => o.elim false (fun r => (FinalReports.frame base).eval x (r,j))) (fun z => rest.eval x (z,j)) := by
  rcases p with (_|r) | z <;>
    simp [fields,fieldPin,Frame.select_eval,Frame.subst_eval,constants_eval,joinFields]

variable {cap d t : ℕ} {R B U V : Type} (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
    (sh : ∀ r, (S.tags r).length ≤ cap) (lh : ∀ r, (L.tags r).length ≤ cap)
    (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)

omit [Fintype E] in
/-- Numeric directory fields at a real physical owner of the chronological
roster, after the stable site regrouping. -/
theorem directory_real (args : Field C g digits E → ℕ) (c : Fin C) :
    let D := History.directory S L boxes sh lh priv reports args x y cells off box
    D.privateWires c.castSucc = args (.inl (some (.inl c))) ∧
      D.reports c.castSucc = (countPins c).map (List.map (fun p => args (.inl (some p)))) := by
  simp only [History.directory,Directory.regroup,Template.directory,History.template,priv,reports,
    Fin.lastCases_castSucc,List.map_map,Function.comp_def,and_self]

omit [Fintype E] in
/-- The actual skipped directory entry reads the designated zero operand
and contains exactly the empty report list. -/
theorem directory_spare (args : Field C g digits E → ℕ) :
    let D := History.directory S L boxes sh lh priv reports args x y cells off box
    D.privateWires (Fin.last C) = args (.inl none) ∧ D.reports (Fin.last C) = [] := by
  simp only [History.directory,Directory.regroup,Template.directory,History.template,priv,reports,
    Fin.lastCases_last,List.map_nil,and_self]

omit [Fintype E] in
/-- Each real native packet has one count-list prefix and the fixed
row length and digit addresses of each gadget field. -/
theorem reportWordCount_real (c : Fin C) :
    (History.template S L boxes sh lh (priv (g := g) (digits := digits) (E := E)) reports).reportWordCount c.castSucc =
      1+g*(1+digits) := by
  change 1+((reports (g := g) (digits := digits) (E := E) c.castSucc).map (fun r => 1+r.length)).sum = _
  simp [reports,countPins,List.map_ofFn,Function.comp_def]

omit [Fintype E] in
/-- The skipped native packet still encodes the zero length of its empty
count-list directory. -/
theorem reportWordCount_spare :
    (History.template S L boxes sh lh (priv (C := C) (g := g) (digits := digits) (E := E)) reports).reportWordCount
      (Fin.last C) = 1 := by
  change 1+((reports (g := g) (digits := digits) (E := E) (Fin.last C)).map (fun r => 1+r.length)).sum = _
  simp [reports]

omit [Fintype E] in
/-- Total report words, with each actual row prefix, every real cell prefix,
and the one empty skipped-cell prefix. -/
theorem reportWords_sum :
    (∑ c : Fin (C+1), (1+((reports (g := g) (digits := digits) (E := E) c).map (fun r => 1+r.length)).sum)) =
      C*(1+g*(1+digits))+1 := by
  rw [Fin.sum_univ_castSucc]
  simp [reports,countPins,List.map_ofFn,Function.comp_def]

/-- Exact static source volume for the full native template, including the
extra operand and the skipped owner's one report word. -/
theorem sourceVolume_eq :
    History.sourceVolume S L boxes (reports (C := C) (g := g) (digits := digits) (E := E)) =
      1+a+C+S.rows.length+History.tagWords S+L.rows.length+History.tagWords L+
      (C+C*g*digits+1+Fintype.card E)+(∑ i, (boxes i).length)+
      (∑ i, (CellPacketGeometry.SiteWords.boxWords (boxes i)).length)+(C*(1+g*(1+digits))+1) := by
  rw [History.sourceVolume,reportWords_sum]
  simp only [Field,Pin,Fintype.card_sum,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
  ring

variable {D d₀ k : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  (cell : N.Site → Fin C) (state : N.Site → Site)
  (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
  (F : Fields s m n C d₀ k w σ) (z : σ → Bool) (h : Represents N cell (fun v => (state v).size) siteID edgeID portID F z)
  (fit : ∀ c, guessedSize N cell c + siteSize N cell c (fun v => (state v).size) + suppliedSize N cell c < 2^w)
  (rest : Frame σ (E × Fin w))
local notation3 "args₀" => fun p => value fun j => (fields (g := g) (digits := digits) (CellAddressViews.frame F) rest).eval z (p,j)

include h fit in
/-- The real owners of the native history directory contain the physical
private-bit size and canonical report addresses computed from the terminal network. -/
theorem emitted_real (c : Fin C)
    (room : guessedSize N cell c + siteSize N cell c (fun v => (state v).size) + suppliedSize N cell c + g*digits ≤ 2^w) :
    let G := History.directory S L boxes sh lh priv reports args₀ x y cells off box
    G.privateWires c.castSucc = FinalCell.privateBits N (fun v => (cell v).val) state c.val ∧
      G.reports c.castSucc = countFields (FinalCell.countBase N (fun v => (cell v).val) state c.val) g digits := by
  obtain ⟨hp,hr⟩ := directory_real S L boxes sh lh x y cells off box args₀ c
  obtain ⟨h₁,h₂,h₃⟩ := bank_sizes N cell state c
  dsimp only
  rw [hp,hr]
  simp only [fields_eval,Sum.elim_inl,Option.elim_some,FinalCell.privateBits,FinalCell.countBase,h₁,h₂,h₃]
  exact ⟨private_value N cell _ siteID edgeID portID F h fit c,
    countPins_value N cell _ siteID edgeID portID F h fit c room⟩

include h in
/-- The measured terminal tile load and external report length supply
the required word capacity for a real owner. -/
theorem emitted_real_of_load (c : Fin C) (M E₀ : ℕ)
    (hin : ∀ v, (state v).incoming = incoming N v)
    (hexp : ∀ u : Fin C, Shortening.localRecords N true (fun v => (state v).staticNodes)
      (fun v => (state v).expandedLoad) (fun v => cell v=u) ≤ M)
    (hext : suppliedSize N cell c + g*digits ≤ E₀) (width : 3*M+E₀ < 2^w) :
    let G := History.directory S L boxes sh lh priv reports args₀ x y cells off box
    G.privateWires c.castSucc = FinalCell.privateBits N (fun v => (cell v).val) state c.val ∧
      G.reports c.castSucc = countFields (FinalCell.countBase N (fun v => (cell v).val) state c.val) g digits := by
  have cap (u : Fin C) := (merged_bank_capacity N state cell u hin).trans (Nat.mul_le_mul_left 3 (hexp u))
  apply emitted_real S L boxes sh lh x y cells off box N cell state siteID edgeID portID F z h
    (fun u => (cap u).trans_lt (by omega)) rest c
  have hp := (Nat.le_add_right _ (suppliedSize N cell c)).trans (cap c)
  omega

/-- The spare entry of this actual Boolean frame emits numerical zero even
at width zero and never emits a subtotal field. -/
theorem emitted_spare (base : Frame σ (View s m n C × Fin w)) (z : σ → Bool) :
    let args := fun p => value fun j => (fields (g := g) (digits := digits) base rest).eval z (p,j)
    let G := History.directory S L boxes sh lh priv reports args x y cells off box
    G.privateWires (Fin.last C) = 0 ∧ G.reports (Fin.last C) = [] := by
  intro args G
  obtain ⟨hp,hr⟩ := directory_spare S L boxes sh lh x y cells off box args
  refine ⟨hp.trans ?_,hr⟩
  simpa only [args,fields_eval,Sum.elim_inl,Option.elim_none] using zero_value w

end Packing.FinalReports.Spare

namespace CellPacketGeometry.History.Native

open Packing.FinalReports

/-- Route the single additional emitter operand to the already shared zero
pin of the native access frame. -/
def Access.withSpareReports {a d t k w C g digits : ℕ} {R B U V E σ : Type}
    (A : Access R B U V (Pin C g digits ⊕ E) σ a d t k w) :
    Access R B U V (Spare.Field C g digits E) σ a d t k w where
  history := A.history
  binding := A.binding
  table := A.table
  field := Spare.fieldPin A.field A.zero
  valid := A.valid
  zero := A.zero

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryPrivateNamedRows
section
/-! # The physical named run supplies the row coherence of private-site replay

A named receipt sorts exactly the parallel child cable rectangle and stores
the emitted dense directory on its successor. Exterior port rectangles are
constructed recursively from the original leaf's public injection. These are
the row equalities consumed by the actual sparse model induction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Parallel

open Shortening.Adaptive

/-- Capacity of the nested copy-and-port rectangle. -/
def nestedCapacity (k cap : ℕ) : ℕ → ℕ
  | 0 => cap
  | n+1 => k*nestedCapacity k cap n

/-- One public row per nested free port, using the same stride as each parallel step. -/
def nestedPorts {P : Type} {np : ℕ} (k : ℕ) (port : P ↪ Fin np) :
    (n : ℕ) → Port k P n ↪ Fin (nestedCapacity k np n)
  | 0 => port
  | n+1 => portRows k (nestedPorts k port n)

end Packing.Inherited.Parallel

namespace PackedHistoryCircuit.Normalized.SourcePath

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Packing Packing.Inherited
open Epoch Epoch.Round
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m b k last high w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {p : SourcePath b e h H ν}
    {V E cap : ℕ → ℕ} {Extra : ℕ → Type*}
    {keep : ∀ j, p.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0 < k}
    {nodes : ∀ i : Fin b, p.Node last high V E w k i}
    (r : p.NamedRun last high V E w cap keep hk nodes) (port : P ↪ Fin np)
    (seeds : ∀ i : Fin b, ((Cube D → Deck (p.asPath.depth last high (i.val+1)+1)) × (p.pattern i).bins.Bin) → ℕ)

/-- The real serializer's site rows, the nested exterior rows, and the public seed numbering. -/
noncomputable def NamedRun.privateSiteRows : r.program.SiteRows where
  nSite i _ _ := V (i.val+1)
  sites i c q := (r.directory i c q).sites
  nPort := Parallel.nestedCapacity k np
  ports := Parallel.nestedPorts k port
  seeds := seeds

private theorem directory_cable_heq {D lev V E : ℕ} {P K : Type} {bits : P → ℕ}
    {x y : PlacedPack D P bits K (Cube D) lev} (dx : Directory x V E) (dy : Directory y V E)
    (h : x = y) (hd : HEq dx dy) : HEq dx.cables dy.cables := by
  subst y
  obtain rfl := eq_of_heq hd
  rfl

/-- A concrete named run supplies every cable, capacity and port coherence
witness required for the field semantics of the private-program history. -/
noncomputable def NamedRun.modelRows :
    r.program.SiteModelRows r.saveNames (r.privateSiteRows port seeds) where
  capacity := E
  edges _ x := x.val.names.cables
  inputCap i c := (r.installed i c).capacity
  inputRows i c := (r.installed i c).slots
  savedCap _ _ _ := rfl
  savedRows i c q := directory_cable_heq (r.program.advance i c q).val.names (r.directory i c q).dense
    (r.stored i c q) (r.saved_names i c q)
  portCap _ := rfl
  portRows _ _ := rfl

end PackedHistoryCircuit.Normalized.SourcePath

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenProgramSchemas
section
/-! # Complete frozen public schemas through a selected combining path

At each active level the child directory is copied exactly once for each
branch of the parallel node. Its new record blocks use the node's genuine
tile/bin seed type and the same nested exterior-port naming as the named
private-program replay.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Shortening Shortening.PublicDenseReceipt PackedHistoryCircuit.Normalized

variable {D m b : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {h H ν : ℝ}
    (path : SourcePath b e h H ν) (last high k : ℕ) (E : ℕ → ℕ) (np w : ℕ)

/-- The actual public seed type of the stage that writes the new intrinsic rows. -/
noncomputable abbrev Seeds (i : Fin b) :=
  PublicDenseReceipt.Seed (path.pattern i).bins (path.asPath.depth last high (i.val+1))

/-- One active selected node, with the exact public joined edge and port capacities. -/
noncomputable def innerRound (i : Fin b) (prior : Format) : Format :=
  Format.round e (Seeds path last high i) k (k*E i.val) (Parallel.nestedCapacity k np (i.val+1)) w prior

/-- The installed frozen format at each level of this finite path. An index past its end
refers to the terminal format, so only the path's actual stages introduce fresh rows. -/
noncomputable def inner (base : Format) : ℕ → Format
  | 0 => base
  | j+1 => let prior := inner base j
           if hj : j < b then innerRound path last high k E np w ⟨j,hj⟩ prior else prior

/-- The source state includes exactly its existing chronology before the first node. -/
@[simp] theorem inner_zero (base : Format) : inner path last high k E np w base 0 = base := rfl

/-- At every attained physical stage, the next format is its four-way public node schema. -/
theorem inner_next (base : Format) (i : Fin b) :
    inner path last high k E np w base (i.val+1) =
      innerRound path last high k E np w i (inner path last high k E np w base i.val) := by
  rw [inner,dite_eq_left i.isLt]

/-- Stages beyond the finite path have no associated physical node. -/
theorem inner_past (base : Format) {j : ℕ} (hj : b ≤ j) :
    inner path last high k E np w base (j+1) = inner path last high k E np w base j := by
  rw [inner,dite_eq_right (Nat.not_lt.mpr hj)]

/-- The product-copy port rectangle agrees numerically with the true nested port shape. -/
theorem nested_ports (k np : ℕ) (j : ℕ) : Parallel.nestedCapacity k np j = k^j*np := by
  induction j with
  | zero => simp [Parallel.nestedCapacity]
  | succ j ih => rw [Parallel.nestedCapacity,ih,pow_succ',Nat.mul_assoc]

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenSchemaMeasures
section
/-! # Exact scalar and row counts of the physical frozen tape combinators

The word count traverses the actual ordered source list and sums each stored tag
list. The pin counts include the entire reserved finite types, including holes.
Parallel copying and chronological append act additively on all four counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Shortening CellPacketGeometry.History

variable {R B R' B' : Type}

/-- Parallel children repeat the complete ordered source list once per child. -/
theorem Schema.parallel_length (S : Schema R B) (k : ℕ) :
    (S.parallel k).rows.length = k*S.rows.length := by
  have h (xs : List (Fin k)) : (xs.flatMap (fun i => S.rows.map (i,·))).length = xs.length*S.rows.length := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp only [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul]; omega
  simpa only [Schema.parallel,List.length_finRange] using h (List.finRange k)

/-- All tag lists are retained with every parallel copy, including disabled candidates. -/
theorem Schema.parallel_words (S : Schema R B) (k : ℕ) :
    tagWords (S.parallel k) = k*tagWords S := by
  let sum := fun xs : List (Fin k × R) => (xs.map (fun z => (S.tags z.2).length)).sum
  have h (xs : List (Fin k)) : sum (xs.flatMap (fun i => S.rows.map (i,·))) = xs.length*tagWords S := by
    induction xs with
    | nil => simp [sum]
    | cons a xs ih =>
      simp only [sum,tagWords,List.flatMap_cons,List.map_append,List.sum_append,List.map_map,Function.comp_def,
        List.length_cons,Nat.succ_mul] at ih ⊢
      omega
  simpa only [sum,tagWords,Schema.parallel,List.length_finRange] using h (List.finRange k)

/-- Chronological append preserves every slot, in order. -/
theorem Schema.append_length (S : Schema R B) (T : Schema R' B') :
    (S.append T).rows.length = S.rows.length+T.rows.length := by simp [Schema.append]

/-- The two stored blocks' scalar tag words occupy disjoint successive source intervals. -/
theorem Schema.append_words (S : Schema R B) (T : Schema R' B') :
    tagWords (S.append T) = tagWords S+tagWords T := by
  simp only [tagWords,Schema.append,List.map_append,List.sum_append,List.map_map,Function.comp_def,Sum.elim_inl,Sum.elim_inr]

/-- Four finite source costs needed by the routing geometry and packet compiler. -/
inductive Measure where
  /-- The entire type of possible record slots. -/
  | slots
  /-- Number of entries traversed by the public physical roster. -/
  | rows
  /-- Number of scalar positions represented by that roster's relocation tags. -/
  | words
  /-- The entire type of immutable scalar-bit pins. -/
  | payload

/-- Read the cost of the actual named physical format. -/
def Measure.count : Measure → Format → ℕ
  | .slots,S => Fintype.card S.Rows
  | .rows,S => S.schema.rows.length
  | .words,S => tagWords S.schema
  | .payload,S => Fintype.card S.Payload

/-- Complete finite cost of all child copies. -/
theorem Measure.parallel (M : Measure) (S : Format) (k : ℕ) : M.count (S.parallel k) = k*M.count S := by
  cases M
  · change Fintype.card (Fin k × S.Rows) = _
    simp [count]
  · exact S.schema.parallel_length k
  · exact S.schema.parallel_words k
  · change Fintype.card (Fin k × S.Payload) = _
    simp [count]

/-- Complete finite cost of a chronological splice. -/
theorem Measure.append (M : Measure) (S T : Format) : M.count (S.append T) = M.count S+M.count T := by
  cases M
  · change Fintype.card (S.Rows ⊕ T.Rows) = _
    simp [count]
  · exact S.schema.append_length T.schema
  · exact S.schema.append_words T.schema
  · change Fintype.card (S.Payload ⊕ T.Payload) = _
    simp [count]

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The three actual fresh block types introduced by one combining node. -/
noncomputable def freshFormat (A : Type) [Fintype A] (old np w : ℕ) : Format :=
  Format.ofSchema ((LayerRows.schema old D np w).append
    ((Birth.schema e (0,false) A w).append (HookTape.schema old D w)))

/-- The actual node writer preserves all prior child slots and appends exactly
the retained interval, birth, and hook formats. -/
theorem Measure.round (M : Measure) (A : Type) [Fintype A] (k old np w : ℕ) (S : Format) :
    M.count (Format.round e A k old np w S) = k*M.count S+M.count (freshFormat e A old np w) := by
  change M.count ((S.parallel k).append (freshFormat e A old np w)) = _
  rw [M.append,M.parallel]

end Packing.Inherited.FrozenTape

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Shortening Shortening.PublicDenseReceipt PackedHistoryCircuit.Normalized

variable {D m b : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {h H ν : ℝ}
    (path : SourcePath b e h H ν) (last high k : ℕ) (E : ℕ → ℕ) (np w : ℕ)

/-- Fresh source cost at an attained inner index. Indices outside the path have
no physical node and contribute no block. -/
noncomputable def innerIncrement (M : Measure) (j : ℕ) : ℕ :=
  if hj : j < b then M.count (freshFormat e (Seeds path last high ⟨j,hj⟩)
    (k*E j) (Parallel.nestedCapacity k np (j+1)) w) else 0

/-- All four measures follow the exact integer recurrence of the true inner
format, with the row counts and tag words read directly from the stored schema. -/
theorem inner_count (M : Measure) (base : Format) {j : ℕ} (hj : j ≤ b) :
    M.count (inner path last high k E np w base j) =
      combineSlots k (innerIncrement path last high k E np w M) (M.count base) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have lt : j < b := hj
    rw [inner_next path last high k E np w base ⟨j,lt⟩,innerRound,Measure.round,combineSlots,ih lt.le]
    simp only [innerIncrement,dite_eq_left lt]

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkNames
section
/-! # Stage-wide seed numbering in the work circuit's physical rectangle

The selected geometric compiler fixes one seed code before all child states
and guesses. Its image gives the precise birth rows used by the arithmetic
work circuit. Densely saving cables retains every site row, including holes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Shortening Epoch Epoch.Round Shortening.StaticRows Shortening.PublicParallel Cover
open PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m b k : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, src.Node last high V E w k i}
variable (r : src.NamedRun last high V E w cap keep hk nodes) (i : Fin b)

local notation3 "Seeds" => Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (i.val+1))

private theorem seedCard : r.seedCount i = Fintype.card Seeds := by
  simpa only [Fintype.card_fin] using (Fintype.card_congr (r.seedCode i)).symm

/-- The single common static seed enumeration for all site and cable emitters
at this stage, expressed in the true cardinality of its type. -/
noncomputable def directorySeed : Seeds ≃ Fin (Fintype.card Seeds) :=
  (r.seedCode i).trans (finCongr (seedCard r i))

/-- Both returned directories use this one code for every physical branch. -/
theorem directorySeed_spec (c : Fin k → NamedState.Admissible (src.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e) :
    (∀ v, ((r.directory i c q).sites v).val = (siteRows e (r.program.stage i c).input
      (parallelName fun j => (c j).val.names.sites) (r.directorySeed i).toEmbedding v).val) ∧
    ∀ z, ((r.directory i c q).cables z).val =
      (r.program.stage i c).cableNumber e (r.directorySeed i).toEmbedding q z :=
  by
    have castSpec {n : ℕ} (code : Seeds ≃ Fin n) (hn : n = Fintype.card Seeds)
        (old : (∀ v, ((r.directory i c q).sites v).val = (siteRows e (r.program.stage i c).input
          (parallelName fun j => (c j).val.names.sites) code.toEmbedding v).val) ∧
          ∀ z, ((r.directory i c q).cables z).val = (r.program.stage i c).cableNumber e code.toEmbedding q z) :
        (∀ v, ((r.directory i c q).sites v).val = (siteRows e (r.program.stage i c).input
          (parallelName fun j => (c j).val.names.sites) (code.trans (finCongr hn)).toEmbedding v).val) ∧
          ∀ z, ((r.directory i c q).cables z).val =
            (r.program.stage i c).cableNumber e (code.trans (finCongr hn)).toEmbedding q z := by
      subst n
      exact old
    exact castSpec (r.seedCode i) (seedCard r i) (r.numbered i c q)

/-- Recover the stage-wide seed ordering in the rectangle of its actual
cardinality. The natural row assertion holds for every selected child tuple
and every branch, simultaneously. -/
theorem fixed_birth_rows :
    ∃ code : Seeds ≃ Fin (Fintype.card Seeds),
      ∀ (c : Fin k → NamedState.Admissible (src.NamedGood last high V E w cap keep) i.val) q v,
        ((r.directory i c q).sites v).val =
          (siteRows e (r.program.stage i c).input (parallelName fun j => (c j).val.names.sites) code.toEmbedding v).val :=
  ⟨r.directorySeed i,fun c q => (r.directorySeed_spec i c q).1⟩

/-- The physical site embedding after a dense save has exactly the work
compiler's indexing, now with the scheduled successor rectangle's type. -/
theorem fixed_birth_directory
    (rect : V (i.val+1) = siteCapacity e (k*V i.val) (Fintype.card Seeds)) :
    ∃ code : Seeds ≃ Fin (Fintype.card Seeds),
      ∀ (c : Fin k → NamedState.Admissible (src.NamedGood last high V E w cap keep) i.val) q,
        ((r.directory i c q).dense.sites.trans (finCongr rect).toEmbedding) =
          siteRows e (r.program.stage i c).input (parallelName fun j => (c j).val.names.sites) code.toEmbedding := by
  obtain ⟨code,hcode⟩ := r.fixed_birth_rows i
  refine ⟨code,fun c q => DFunLike.ext _ _ fun v => Fin.ext ?_⟩
  exact hcode c q v

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkReceipt
section
/-! # Saved endpoint provenance on the named node's literal input histogram -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Shortening Epoch Epoch.Round Cover PackedHistoryCircuit.Normalized
open Shortening.PublicRelative Shortening.PublicSegments Shortening.PublicEndpoints NamedKernel Physical
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
universe u
variable {D m b k : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, src.Node last high V E w k i}
variable (r : src.NamedRun last high V E w cap keep hk nodes) (i : Fin b)
variable (c : Fin k → NamedState.Admissible (src.NamedGood last high V E w cap keep) i.val)
variable (q : (r.program.stage i c).Index e)

local notation3 "child" => fun z : Fin k × src.StatePins last high V E w i.val => (c z.1).val.words z.2
local notation3 "st" => r.program.stage i c
local notation3 "actual" => NamedReceipt.word st (r.fits i c) q
local notation3 "geom" => (nodes i).eval (Sum.elim child actual) ∘ Sum.inl

/-- The raw physical node and the normalized named machine give the same
saved bits when each is run on its actual encoding of this histogram. -/
theorem geometry_words : geom = (r.program.advance i c q).val.words := by
  let g := (r.program.codec r.fits).word i.val i.isLt c q
  let pin := pinEquiv (I := Cube D) (B := fun i => (src.pattern i).bins.Bin)
    (depth := src.asPath.depth last high) (e := e) (fun _ => w) i
  have hword : g ∘ pin = actual := word_at_pin (B := fun i => (src.pattern i).bins.Bin)
    (lev := src.asPath.depth last high) (w := fun _ => w) i st (r.fits i c) q
  have heval := scheduled_eval (nodes i) pin id child g
  rw [hword] at heval
  have h := r.correct.next i.val i.isLt c (fun j => (c j).val.words) g q (fun _ => rfl) rfl
  change ((scheduled (nodes i) pin id).eval (Sum.elim child g) ∘ Sum.inl) = _ at h
  exact (funext fun z => (congrFun heval (.inl z)).symm).trans h

omit [NeZero D] [Field K] in
private theorem reads_saved {Q B : Type} {bs : Q → ℕ} {lev s t : ℕ}
    (p saved : PlacedPack D Q bs K (Cube D) lev) (dir : Directory p s t) (ns : Directory saved s t)
    (eq : saved = p.dense dir.cables) (ids : HEq ns dir.dense) {x : Inputs B s t w w → Bool}
    (ready : PublicEndpoints.Represents saved.pack.layout ns.sites ns.cables ns.dummy x) :
    PublicEndpoints.Represents (p.dense dir.cables).pack.layout dir.dense.sites dir.dense.cables dir.dummy x := by
  subst saved
  cases eq_of_heq ids
  exact ready

/-- The saved endpoint bits consumed by the work scan satisfy the real
padded directory on this very selected physical node output. -/
theorem geometry_endpoints :
    let dir := r.directory i c q
    PublicEndpoints.Represents (((st).result e q).dense dir.cables).pack.layout dir.dense.sites dir.dense.cables dir.dummy
      ((geom ∘ Sum.inr) ∘ Sum.inr) := by
  intro dir
  rw [r.geometry_words i c q]
  let result := r.program.advance i c q
  exact reads_saved ((st).result e q) result.val.placed dir result.val.names (r.stored i c q) (r.saved_names i c q)
    result.property.reads.geometry.names

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedNamedPortSave
section
/-! # Stable result rows of the actual named combining step -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicRelative Shortening.PublicParallel
open Shortening.StaticRows Shortening.CombiningStep Shortening.PublicEndpoints Packing Inherited CellAddressCircuit
open DirectoryCircuit
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

variable {D m b k np last high w : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e)
local notation3 (prettyPrint := false) "st" => r.program.stage i c
local notation3 (prettyPrint := false) "dir" => r.directory i c q
local notation3 (prettyPrint := false) "sd" => (r.directorySeed i).toEmbedding
local notation3 (prettyPrint := false) "seedN" => Fintype.card (Shortening.PublicDenseReceipt.Seed (path.pattern i).bins (path.asPath.depth last high (i.val+1)))
local notation3 (prettyPrint := false) "old" => CutCircuit.denseRows (raw fun j => (c j).val.placed).layout (st).slot
local notation3 (prettyPrint := false) "vs" => siteRows e (st).input (parallelName fun j => (c j).val.names.sites) sd
local notation3 (prettyPrint := false) "es" => outputRows e (st).input (st).label (st).perm (st).orient (0,false) q old sd

variable {σ : Type} {C d a : ℕ} (F : Fields (V (i.val+1)) (E (i.val+1)) np C d a w σ)
    (ports : Port k P (i.val+1) ↪ Fin np) {x : σ → Bool}

/-- The physical output cable name in the preallocated successor rectangle.
Only its type needs the equality of the selected row count and the static
parallel input capacity. -/
noncomputable def resultCableRows : ((st).result e q).pack.layout.Edge ↪ Fin (edgeCapacity e (k*E i.val) seedN) :=
  (es).trans (finCongr (congrArg (fun a => edgeCapacity e a seedN) (r.installed i c).capacity)).toEmbedding

/-- The true named result rows are precisely the arithmetic rows of the
preselected code at the static site and cable capacities. -/
theorem resultFieldRows (sv : V (i.val+1) = siteCapacity e (k*V i.val) seedN)
    (se : E (i.val+1) = edgeCapacity e (k*E i.val) seedN)
    (raw : Views.EndpointData ((st).result e q).pack.layout F (dir).sites (dir).cables ports x) :
    Views.EndpointData ((st).result e q).pack.layout (F.castRect sv se) vs (r.resultCableRows i c q) ports x := by
  have ids := r.directorySeed_spec i c q
  exact raw.castRect F ports sv se ids.1 ids.2

/-- Transport the saved branch's true readback to the native unsorted
result, using the same static seed code for site names and cable names. -/
theorem resultPortEndpoints (sv : V (i.val+1) = siteCapacity e (k*V i.val) seedN)
    (se : E (i.val+1) = edgeCapacity e (k*E i.val) seedN)
    (saved : Views.EndpointData (r.program.advance i c q).val.placed.pack.layout F (r.program.advance i c q).val.names.sites
      (r.program.advance i c q).val.names.cables ports x) :
    Views.EndpointData ((st).result e q).pack.layout (F.castRect sv se) vs (r.resultCableRows i c q) ports x :=
  r.resultFieldRows i c q F ports sv se (Views.EndpointData.of_named_save ((st).result e q)
    (r.program.advance i c q).val.placed dir (r.program.advance i c q).val.names F ports
    (r.stored i c q) (r.saved_names i c q) saved)

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedNamedBoxRoster
section
/-! # The fixed table roster at the actual saved named rows

A public rectangle carries the same site ordinals across a dense cable save.
The next fixed roster repeats the child rectangle and appends every seed's
immutable factor table. This construction is independent of the histogram.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Shortening Shortening.Adaptive Shortening.StaticRows Shortening.PublicParallel Epoch Epoch.Round
open Cover Packing Packing.Inherited Packing.Inherited.BoxRoster CellSparse Diagonal.ExternalSew Diagonal.CellEntries
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

private theorem savedRoster {D d ns ne : ℕ} {K P : Type}
    {fin fin' : Fintype P} {bits : P → ℕ} (p saved : PlacedPack D P bits K (Cube D) d)
    (dir : Directory p ns ne) (dst : Directory saved ns ne) (stored : saved = p.dense dir.cables)
    (ids : HEq dst dir.dense) (old : @Site.Programs D P fin bits p.pack.layout)
    (known : Fin ns → List (List Factor))
    (h : Realizes dir.sites (fun v => (old v).program.boxes) known) :
    Realizes dst.sites (fun v => (carryPrivatePrograms p saved dir.cables stored (fin := fin) (fin' := fin') old v).program.boxes) known := by
  subst saved
  obtain rfl := eq_of_heq ids
  exact h

universe u
variable {D m b k : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
    {V E cap : ℕ → ℕ} {w : ℕ} {Extra : ℕ → Type u}
    {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b, src.Node last high V E w k i}
    (r : src.NamedRun last high V E w cap keep hk nodes)
/-- Exact number of complete public template populations at each inner level. -/
noncomputable def rosterSeeds (src : SourcePath b e h H ν) (last high : ℕ) (i : Fin b) : ℕ :=
  Fintype.card (Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (i.val+1)))

local notation3 "States" => NamedState.Admissible (src.NamedGood last high V E w cap keep)

variable (rows : r.program.SiteRows) (number : e.Entry → ℕ)
variable (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val) (rosterSeeds src last high i))
variable (base : Fin (V 0) → List (List Factor))

/-- Publicly fixed factor arrays on the consecutive named rectangles. The
initial array may contain the supplied opaque original factors. -/
noncomputable abbrev boxRoster : (j : ℕ) → Fin (V j) → List (List Factor) := BoxRoster.steps (b := b) (k := k) (V := V) e number (rosterSeeds src last high) rect base

/-- Exact all-slot table roster after the actual named program's second
stable save, under its attained histogram. -/
theorem savePrivatePrograms_roster (i : Fin b) (c : Fin k → States i.val) (q : (r.program.stage i c).Index e)
    (old : ∀ j, Site.Programs (c j).val.placed.pack.layout)
    (good : ∀ j, Realizes (c j).val.names.sites (fun v => (old j v).program.boxes) (boxRoster (src := src) (last := last) (high := high) (k := k) (V := V) number rect base i.val)) :
    Realizes (r.program.advance i c q).val.names.sites
      (fun v => (r.program.savePrivatePrograms r.saveNames rows number i c q old v).program.boxes)
      (boxRoster (src := src) (last := last) (high := high) (k := k) (V := V) number rect base (i.val+1)) := by
  let st := r.program.stage i c
  let srcID := parallelName (fun j => (c j).val.names.sites)
  let dir := r.directory i c q
  let slots := siteRows e st.input srcID (r.directorySeed i).toEmbedding
  let pr := st.privatePrograms e q old (rows.sites i c q) dir.cables (rows.ports (i.val+1)) (rows.seeds i) number
  let cuts := fun v => Layer.orderedCuts st.input (CutCircuit.denseRows (raw (fun j => (c j).val.placed)).layout st.slot)
    (rows.ports (i.val+1)) v e st.label st.perm (rows.seeds i) st.orient (0,false) q dir.cables
  let known := BoxRoster.parallel (k := k) fun _ => boxRoster (src := src) (last := last) (high := high) (k := k) (V := V) number rect base i.val
  have hold : Realizes srcID (fun v => (old v.1 v.2).program.boxes) known := Realizes.parallel good
  have ha := sewn_realizes e number st.input st.label st.perm st.orient (0,false) q (rows.seeds i)
    srcID (r.directorySeed i) (rows.sites i c q) dir.cables (rows.ports (i.val+1))
    (fun v => (old v.1 v.2).program) cuts known hold
  have he (v) : (pr v).program = roundSites e st.input st.label st.perm st.orient (0,false) q
      (rows.seeds i) number (rows.sites i c q) dir.cables (rows.ports (i.val+1))
      (fun v => (old v.1 v.2).program) cuts v :=
    st.privatePrograms_program e q old _ _ _ _ _ v
  have ht : Realizes slots (fun v => (pr v).program.boxes) (BoxRoster.sewn e number known) := by
    simpa only [he] using ha
  have hn := ht.reindex dir.sites (finCongr (rect i)) (fun v => Fin.ext ((r.directorySeed_spec i c q).1 v))
  have hs := savedRoster (fin' := portFintype) (st.result e q) (r.program.advance i c q).val.placed dir
    (r.program.advance i c q).val.names (r.stored i c q) (r.saved_names i c q) pr _ hn
  simp only [boxRoster,BoxRoster.steps,dite_eq_left i.isLt]
  convert! hs using 2

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI
end
