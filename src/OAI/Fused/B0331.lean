-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0315x1
import OAI.Fused.B0315x3
import OAI.Fused.B0284x2
import OAI.Fused.B0235x1
import OAI.Fused.B0083
import OAI.Fused.B0314ba
import OAI.Fused.B0194x2
import OAI.Fused.B0197x0
import OAI.Fused.B0193x0
import OAI.Fused.B0290
import OAI.Fused.B0287x1

-- SOURCE OAI.Computability.BorderVNP.PackedBankBoxOrdinal
section
/-! # Stable box numbers inside a merged cell

A site contributes its one-copy box list once, independently of the number of
invocations. A stable same-owner scan of these list lengths gives the site's
first box number in the cell packet. Both inherited lists and empty sites use
the same allocation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankBoxOrdinal

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped BigOperators

variable {s k w : ℕ} {α : Type*}

private def entries (owner : Fin s → ℕ) (boxes : Fin s → List α) (cell : ℕ) :=
  List.ofFn fun i => if owner i = cell then boxes i else []

/-- One cell's merged box table in increasing public site-row order. -/
def table (owner : Fin s → ℕ) (boxes : Fin s → List α) (cell : ℕ) : List α :=
  (entries owner boxes cell).flatten

/-- The first merged ordinal reserved for a site. -/
def base (owner count : Fin s → ℕ) (v : Fin s) : ℕ :=
  ∑ i, if owner i = owner v ∧ i < v then count i else 0

/-- The stable table is the concatenation of the sites owned by this cell. -/
theorem table_eq_filtered (owner : Fin s → ℕ) (boxes : Fin s → List α) (cell : ℕ) :
    table owner boxes cell = ((List.finRange s).filter fun i => owner i = cell).flatMap boxes := by
  unfold table entries
  rw [List.ofFn_eq_map]
  generalize List.finRange s = xs
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    by_cases he : owner i = cell <;> simp [he,ih]

/-- The directory's public count includes all local list entries, even unused ones. -/
theorem table_length (owner : Fin s → ℕ) (boxes : Fin s → List α) (cell : ℕ) :
    (table owner boxes cell).length = ∑ i, if owner i = cell then (boxes i).length else 0 := by
  simp only [table,entries,List.length_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  apply Finset.sum_congr rfl
  intro i _
  split <;> rfl

private theorem before_length (owner : Fin s → ℕ) (boxes : Fin s → List α) (v : Fin s) :
    ((entries owner boxes (owner v)).take v.val).flatten.length =
      base owner (fun i => (boxes i).length) v := by
  rw [entries,List.length_flatten,List.map_take,List.map_ofFn,List.sum_take_ofFn,Finset.sum_filter,base]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i < v <;> by_cases he : owner i = owner v <;> simp [h,he]

private theorem split_table (owner : Fin s → ℕ) (boxes : Fin s → List α) (v : Fin s) :
    let rows := entries owner boxes (owner v)
    table owner boxes (owner v) = (rows.take v.val).flatten ++
      (boxes v ++ (rows.drop (v.val+1)).flatten) := by
  intro rows
  have h : v.val < rows.length := by simp [rows,entries]
  have hv : rows[v.val] = boxes v := by simp [rows,entries]
  rw [← hv,← List.flatten_cons,← List.drop_eq_getElem_cons h,← List.flatten_append,List.take_append_drop]
  rfl

/-- Every local ordinal, relocated by the site prefix, lies in the merged table. -/
theorem index_lt (owner : Fin s → ℕ) (boxes : Fin s → List α) (v : Fin s) (j : Fin (boxes v).length) :
    base owner (fun i => (boxes i).length) v + j.val < (table owner boxes (owner v)).length := by
  rw [split_table,List.length_append,List.length_append,← before_length]
  have := j.isLt
  omega

/-- Reading the relocated number in the cell retrieves exactly the site's original entry. -/
theorem table_get (owner : Fin s → ℕ) (boxes : Fin s → List α) (v : Fin s) (j : Fin (boxes v).length) :
    (table owner boxes (owner v))[base owner (fun i => (boxes i).length) v + j.val]? =
      some ((boxes v).get j) := by
  rw [split_table,← before_length,List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,List.getElem?_append_left j.isLt]
  exact getElem?_pos (boxes v) j.val j.isLt

/-- Input bit rows carry the owning cell and the number of one-copy box entries. -/
abbrev Input (s k w : ℕ) := Fin s × (Fin k ⊕ Fin w)

private def slot (s : ℕ) : Fin s ↪ Fin (2^Nat.clog 2 s) :=
  Fin.castLEEmb (Nat.le_pow_clog (by decide) _)

private def pad (u : Stable.Input (Nat.clog 2 s) k w) : Input s k w ⊕ Unit :=
  if h : u.1.val < s then .inl (⟨u.1.val,h⟩,u.2) else .inr ()

private noncomputable def source (s k w : ℕ) : Frame (Input s k w) (Stable.Input (Nat.clog 2 s) k w) :=
  (((Frame.initial id).step (fun _ : Unit => .const false)).withInput).select pad

/-- Public Boolean circuit returning a base box number at each real site row. -/
noncomputable def frame (s k w : ℕ) : Frame (Input s k w) (Fin s × Fin w) :=
  ((Stable.frame (Nat.clog 2 s) k w).subst (source s k w)).select fun ij => (slot s ij.1,ij.2)

/-- Stable-sort and scan gates per padded site. -/
def laneCost (b k w : ℕ) : ℕ :=
  ((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) + w*(60*k+40*w+63) + b^2*(24*(w+b)+1)

/-- The number of gates is linear in sites times a polynomial in the binary word widths. -/
theorem frame_size (s k w : ℕ) :
    (frame s k w).size ≤ 2 + 2*(s+1)*laneCost (Nat.clog 2 s) k w := by
  have h := Frame.step_size_le (Frame.initial (id : Input s k w → _)) (fun _ : Unit => .const false) 1 (fun _ => le_rfl)
  have hs : (source s k w).size ≤ 1 := by simpa [source] using h
  have hp : 2^Nat.clog 2 s ≤ 2*(s+1) := by
    by_cases hn : s = 0
    · simp [hn]
    · have hlt := layout_size (Fin s) (Fin 0) (by simpa using Nat.pos_of_ne_zero hn)
      simp only [Fintype.card_fin,Nat.add_zero] at hlt
      omega
  have hf : (Stable.frame (Nat.clog 2 s) k w).size ≤ 1 + 2^Nat.clog 2 s*laneCost (Nat.clog 2 s) k w :=
    Stable.frame_size _ _ _
  simp only [frame,Frame.select_size,Frame.subst_size]
  have hm := Nat.mul_le_mul_right (laneCost (Nat.clog 2 s) k w) hp
  omega

/-- Decoded owner word of one real input row. -/
def ownerWord (x : Input s k w → Bool) (i : Fin s) := value fun j => x (i,.inl j)

/-- Decoded one-copy box count, independent of the multiplicity of the local tensor. -/
def countWord (x : Input s k w → Bool) (i : Fin s) := value fun j => x (i,.inr j)

private theorem source_key (x : Input s k w → Bool) (i : Fin s) :
    Stable.key ((source s k w).eval x) (slot s i) = ownerWord x i := by
  simp [Stable.key,source,slot,pad,ownerWord,i.isLt]

private theorem source_count (x : Input s k w → Bool) (i : Fin s) :
    Stable.weight ((source s k w).eval x) (slot s i) = countWord x i := by
  simp [Stable.weight,source,slot,pad,countWord,i.isLt]

private theorem selected_sum (x : Input s k w → Bool) (pick : Fin (2^Nat.clog 2 s) → Prop) [DecidablePred pick] :
    (∑ i, if pick i then Stable.weight ((source s k w).eval x) i else 0) =
      ∑ u, if pick (slot s u) then countWord x u else 0 := by
  symm
  apply Fintype.sum_of_injective (slot s) (slot s).injective
  · intro i hi
    have hn : ¬ i.val < s := fun h => hi ⟨⟨i.val,h⟩,Fin.ext rfl⟩
    have hzero : ∀ a, value (fun _ : Fin a => false) = 0 := by
      intro a
      induction a with
      | zero => rfl
      | succ a ih => simp [value,ih]
    simp [Stable.weight,source,pad,hn,StatementCircuit.Expr.eval,hzero]
  · intro u
    rw [source_count]

/-- Two stable sorts and a segmented scan give the first ordinal of each input site. -/
theorem frame_value (x : Input s k w → Bool)
    (fits : ∀ c, (∑ i, if ownerWord x i = c then countWord x i else 0) < 2^w) (v : Fin s) :
    value (fun j => (frame s k w).eval x (v,j)) = base (ownerWord x) (countWord x) v := by
  let y := (source s k w).eval x
  have hfit (c : ℕ) : bucket (Stable.key y) (Stable.weight y) c < 2^w := by
    unfold bucket
    rw [selected_sum x (fun i => Stable.key y i = c)]
    simpa only [y,source_key] using fits c
  simp only [frame,Frame.select_eval,Frame.subst_eval]
  rw [Stable.frame_value y hfit,selected_sum x (fun i => Stable.key y i = Stable.key y (slot s v) ∧ i < slot s v)]
  simp only [y,source_key]
  rfl

/-- The actual public frame's number selects the intended box in the merged packet. -/
theorem frame_getD (x : Input s k w → Bool) (owner : Fin s → ℕ) (boxes : Fin s → List α)
    (ho : ∀ i, ownerWord x i = owner i) (hc : ∀ i, countWord x i = (boxes i).length)
    (room : ∀ c, (table owner boxes c).length < 2^w) (v : Fin s) (j : Fin (boxes v).length) (d : α) :
    (table owner boxes (owner v)).getD (value (fun b => (frame s k w).eval x (v,b)) + j.val) d =
      (boxes v).get j := by
  have hfit (c : ℕ) : (∑ i, if ownerWord x i = c then countWord x i else 0) < 2^w := by
    simpa only [ho,hc,table_length] using room c
  rw [frame_value x hfit,funext ho,funext hc,List.getD_eq_getElem?_getD,table_get,Option.getD_some]

end Packing.BankBoxOrdinal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellDirectoryRetained
section
/-! # Retaining a site's private records through box-table relocation

New hook records follow the retained records at an old site. Rebasing an old box
ordinal preserves the lookup of its one-copy factors in the new cell. The proof
keeps the sparse syntax and the expanded multiplicities as separate counts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Directory

theorem recordNodes_append (a b : List Record) :
    recordNodes (a++b) = recordNodes a+recordNodes b := by simp [recordNodes]; omega

theorem tableNodes_append (a b : List (List Factor)) :
    tableNodes (a++b) = tableNodes a+tableNodes b := by simp [tableNodes]; omega

theorem blockNodes_append (a b : List BoxBlock) :
    blockNodes (a++b) = blockNodes a+blockNodes b := by simp [blockNodes]

theorem resolvedRows_append (table : List (List Factor)) (a b : List Record) :
    resolvedRows table (a++b) = resolvedRows table a++resolvedRows table b := List.filterMap_append

private theorem recordNodes_rebase (rs : List Record) (base : ℕ) :
    recordNodes (rs.map (Record.rebaseBox base)) = recordNodes rs := by
  simp only [recordNodes,List.length_map,List.map_map,Function.comp_def,Record.rebaseBox_guardMassBound]

/-- Complete accounting of the old site's retained rows followed by its new public rows.
The first factor-lookup hypothesis is a valid local box reference. The second is the
actual ordinal guarantee of the stable owner sort. -/
theorem retained_charges (old : Directory) (table : List (List Factor)) (offset : ℕ)
    (extra : List Record) (h : ∀ r ∈ old.records, r.BoxRefFits old.boxes.length)
    (get : ∀ i < old.boxes.length, table.getD (offset+i) [] = old.boxes.getD i []) :
    let rs := old.records.map (Record.rebaseBox offset) ++ extra
    let fresh := resolvedRows table extra
    recordNodes rs = recordNodes old.records + recordNodes extra ∧
      blockNodes (resolvedRows table rs) = blockNodes old.blocks + blockNodes fresh ∧
      ((resolvedRows table rs).map fun b => b.copies*b.factors.length).sum =
        old.visitCount + (fresh.map fun b => b.copies*b.factors.length).sum := by
  dsimp only
  have eqn : resolvedRows table (old.records.map (Record.rebaseBox offset)) = old.blocks :=
    old.blocks_rebaseBoxes_of_getD table offset h get
  rw [recordNodes_append,recordNodes_rebase,resolvedRows_append,eqn,blockNodes_append,List.map_append,List.sum_append]
  exact ⟨rfl,rfl,rfl⟩

/-- A stable sort by physical owner supplies the exact prefix base and factor lookup
needed by each retained old site. -/
theorem retained_sorted {s : ℕ} (owner : Fin s → ℕ) (old : Fin s → Directory)
    (v : Fin s) (extra : List Record) (valid : ∀ r ∈ (old v).records, r.BoxRefFits (old v).boxes.length) :
    let boxes := fun i => (old i).boxes
    let table := Packing.BankBoxOrdinal.table owner boxes (owner v)
    let offset := Packing.BankBoxOrdinal.base owner (fun i => (boxes i).length) v
    let rs := (old v).records.map (Record.rebaseBox offset) ++ extra
    let fresh := resolvedRows table extra
    recordNodes rs = recordNodes (old v).records + recordNodes extra ∧
      blockNodes (resolvedRows table rs) = blockNodes (old v).blocks + blockNodes fresh ∧
      ((resolvedRows table rs).map fun b => b.copies*b.factors.length).sum =
        (old v).visitCount + (fresh.map fun b => b.copies*b.factors.length).sum := by
  intro boxes table offset
  apply retained_charges _ _ _ _ valid
  intro i hi
  have h := Packing.BankBoxOrdinal.table_get owner boxes v ⟨i,hi⟩
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem _ _ hi]
  rw [show table[offset+i]? = some ((old v).boxes[i]) from h]
  rfl

/-- A pure wire hook adds no factor visits, regardless of its copy and lane counts.
Its descriptor still contributes to public syntax in every occupied site. -/
theorem resolvedRows_wires (table : List (List Factor)) (rows : List Record)
    (hw : ∀ r ∈ rows, ∀ id base copies stride, r ≠ .box id base copies stride) :
    resolvedRows table rows = [] := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have hh := ih fun s hs => hw _ (.tail _ hs)
    cases r with
    | box id base c stride => exact (hw _ List.mem_cons_self _ _ _ _ rfl).elim
    | zero | equal | profile => exact hh

end CellSparse.Directory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankRecordWords
section
/-! # Boolean public fields for the origin and terminal sparse records

The public branch supplies the number of matched blocks and one count per fixed
term. Each row's base, its padding offset, and its padding length are computed
by a fixed straight-line expression in those words. The private verifier reads
the resulting rectangles by copy and lane indices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCircuit

open ParseBatchSort VPVNP.VerifierNetwork Crossing.Profile.Cell Word
open scoped Classical

/-- A selector spoke at the origin, or a selector, original, or feeder at a terminal. -/
abbrev Slice (D A : ℕ) := (Fin D × Bool) ⊕ (Unit ⊕ Unit ⊕ Fin A)

/-- Mutable address columns of a row of the fixed-stride local assignment bank. -/
inductive SliceColumn where | base | padBase | padWidth
  deriving DecidableEq

instance : Fintype SliceColumn :=
  ⟨{.base,.padBase,.padWidth},by intro c; cases c <;> simp⟩

/-- Pass-through count words, followed by the computed addresses of all sparse rows. -/
abbrev Header (D A : ℕ) := Option (Fin A) ⊕ (Slice D A × SliceColumn)

variable {D A : ℕ} (b : ℕ)

private noncomputable def rank : Slice D A → ℕ
  | .inl u => (Fintype.equivFin (Fin D × Bool) u).val
  | .inr u => (Fintype.equivFin (Unit ⊕ Unit ⊕ Fin A) u).val

/-- The fixed number of lanes per copy in this physical slice. -/
def lanes : Slice D A → ℕ
  | .inl _ | .inr (.inl _) => Nat.clog 2 A
  | .inr (.inr _) => b

private def countField : Slice D A → Option (Fin A)
  | .inr (.inr (.inr a)) => some a
  | _ => none

private def strideScale : Slice D A → ℕ
  | .inl _ => Fintype.card (Fin D × Bool) * Nat.clog 2 A
  | .inr _ => Nat.clog 2 A + 2*b

private noncomputable def code (r : Slice D A) (c : SliceColumn) : WidthExpr (Option (Fin A)) :=
  let base := PoolCircuit.scaleExpr none (rank r * strideScale b r)
  let stride := PoolCircuit.scaleExpr none (strideScale b r)
  let used := PoolCircuit.scaleExpr (countField r) (lanes b r)
  match c with
  | .base => base
  | .padBase => .binary .add base used
  | .padWidth => .binary .sub stride used

/-- Each accepted header has exactly these linear arithmetic field values. -/
noncomputable def headerWord (x : Option (Fin A) → ℕ) : Header D A → ℕ
  | .inl i => x i
  | .inr (r,c) =>
    let stride := strideScale b r * x none
    let start := rank r * stride
    let used := lanes b r * x (countField r)
    match c with
    | .base => start
    | .padBase => start + used
    | .padWidth => stride - used

private noncomputable def expression : Header D A → WidthExpr (Option (Fin A))
  | .inl i => .field i
  | .inr (r,c) => code b r c

private theorem expr_value (x : Option (Fin A) → ℕ) (i : Header D A) :
    (expression b i).eval x = headerWord b x i := by
  rcases i with _ | ⟨r,c⟩
  · rfl
  · cases c <;> simp only [expression,code,headerWord,WidthExpr.eval,PoolCircuit.scale_eval,Op.apply,Nat.mul_assoc]

/-- A bound on the end of every reserved row and its occupied prefix. -/
def HeaderFits (w : ℕ) (x : Option (Fin A) → ℕ) : Prop :=
  ∀ r : Slice D A, (rank r + 1) * (strideScale b r * x none) < 2^w ∧
    lanes b r * x (countField r) ≤ strideScale b r * x none

private theorem expr_fits {w : ℕ} (x : Option (Fin A) → ℕ) (h : ∀ i, x i < 2^w)
    (hf : HeaderFits (D := D) b w x) (i : Header D A) : (expression b i).Fits w x := by
  rcases i with i | ⟨r,c⟩
  · exact h i
  · obtain ⟨hroom,hused⟩ := hf r
    rw [Nat.add_mul,Nat.one_mul] at hroom
    have hstart : rank r * strideScale b r * x none < 2^w := by rw [Nat.mul_assoc]; omega
    have hs := PoolCircuit.scale_fits w x none _ (h none) hstart
    have ht := PoolCircuit.scale_fits w x none (strideScale b r) (h none) (by omega)
    have hu := PoolCircuit.scale_fits w x (countField r) (lanes b r) (h _) (by omega)
    cases c with
    | base => exact hs
    | padBase =>
      refine ⟨hs,hu,?_⟩
      simp only [Op.apply,PoolCircuit.scale_eval,Nat.mul_assoc]
      omega
    | padWidth =>
      refine ⟨ht,hu,?_⟩
      simp only [Op.apply,PoolCircuit.scale_eval]
      omega

/-- Static size coefficient of the public word compiler for one seed. -/
noncomputable def headerNodes (D A b : ℕ) : ℕ :=
  ∑ i : Header D A, (expression b i).nodes

/-- All origin and terminal record operands are emitted by one shared gate list. -/
theorem exists_headerFrame {S σ : Type*} [Fintype S] [Fintype σ] (D A b w : ℕ)
    (source : Frame σ (S × Option (Fin A) × Fin w)) :
    ∃ f : Frame σ (S × Header D A × Fin w),
      f.size ≤ source.size + 1 + Fintype.card S * (headerNodes D A b * (100*(w+1)^2)) ∧
      ∀ x s, let counts := fun i => value (fun j => source.eval x (s,i,j))
        HeaderFits (D := D) b w counts →
          ∀ i, value (fun j => f.eval x (s,i,j)) = headerWord b counts i := by
  classical
  let leaf (p : S × Header D A) := ((expression b p.2).frame w).subst
    (Frame.initial (fun i : Option (Fin A) × Fin w => (p.1,i)))
  obtain ⟨joint,hs,he⟩ := Crossing.exists_parallelFrames leaf
  let pins (i : S × Header D A × Fin w) : Σ _ : S × Header D A, Fin w := ⟨(i.1,i.2.1),i.2.2⟩
  refine ⟨(joint.select pins).subst source, ?_, ?_⟩
  · have hl (p : S × Header D A) : (leaf p).size ≤ (expression b p.2).nodes * (100*(w+1)^2) := by
      simp only [leaf,Frame.subst_size,Frame.initial_size,zero_add]
      exact (expression b p.2).frame_size w
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hl t)
    have htotal : (∑ p : S × Header D A, (expression b p.2).nodes * (100*(w+1)^2)) =
        Fintype.card S * (headerNodes D A b * (100*(w+1)^2)) := by
      simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        Nat.cast_id,headerNodes,← Finset.sum_mul,Nat.mul_assoc]
    rw [htotal] at hsum
    simp only [Frame.subst_size,Frame.select_size]
    exact (Nat.add_le_add_left (hs.trans (Nat.add_le_add_left hsum 1)) _).trans_eq (by omega)
  · intro x s counts hfit i
    let z := fun p : Option (Fin A) × Fin w => source.eval x (s,p)
    have hv : (fun j => ((joint.select pins).subst source).eval x (s,i,j)) = ((expression b i).frame w).eval z := by
      funext j
      simp [Frame.subst_eval,pins,he,leaf,z]
      congr 1
      funext k
      simp
    rw [hv]
    exact ((expression b i).frame_value w z (expr_fits b counts (fun _ => value_lt _) hfit i)).trans
      (expr_value b counts i)

/-- Numerical values of the three columns of a physical assignment-bank slice. -/
noncomputable def sliceRead {R : Type*} [Fintype R] (L : BankLayout R) (r : R) : SliceColumn → ℕ
  | .base => address L r 0
  | .padBase => address L r (active L r)
  | .padWidth => L.stride - active L r

/-- At the origin the computed columns use exactly the shared selector-bank stride. -/
theorem origin_word (j : ℕ) (p : Fin A → ℕ) (r : Fin D × Bool) (c : SliceColumn) :
    headerWord b (fun i => i.elim j p) (.inr (.inl r,c)) =
      sliceRead (originLayout (Fin D × Bool) j A) r c := by
  cases c <;> simp only [headerWord,rank,strideScale,lanes,countField,Option.elim,sliceRead,
    address,active,originStride,add_zero] <;> (try simp only [originLayout]) <;> ac_rfl

/-- For an attained histogram the terminal uses the selector and the two copies of the
matched lanes (one gathered and one distributed over the feeders). -/
theorem terminal_word (j : ℕ) (p : Fin A → ℕ) (hp : ∑ a, p a = j)
    (r : Unit ⊕ Unit ⊕ Fin A) (c : SliceColumn) :
    headerWord (D := D) b (fun i => i.elim j p) (.inr (.inr r,c)) =
      sliceRead (terminalLayout j b p) r c := by
  rcases r with _ | _ | _ <;> cases c <;>
    simp only [headerWord,rank,strideScale,lanes,countField,Option.elim,sliceRead,address,
      active,terminalStride j b p hp,add_zero] <;> (try simp only [terminalLayout,Sum.elim_inl,Sum.elim_inr]) <;> ac_rfl

/-- The arithmetic fit conditions follow from the sizes of the two allocated physical
banks and attainability of the count vector. -/
theorem headerFits_of_capacity (w j : ℕ) (p : Fin A → ℕ) (hp : ∑ a, p a = j)
    (ho : Fintype.card (Fin D × Bool) * (originLayout (Fin D × Bool) j A).stride < 2^w)
    (ht : Fintype.card (Unit ⊕ Unit ⊕ Fin A) * (terminalLayout j b p).stride < 2^w) :
    HeaderFits (D := D) b w (fun i => i.elim j p) := by
  intro r
  rcases r with u | v
  · let L := originLayout (Fin D × Bool) j A
    have hstride : strideScale b (.inl u : Slice D A) * j = L.stride := by
      rw [show L.stride = _ from originStride (P := Fin D × Bool) j A]
      dsimp [strideScale]
      ac_rfl
    change (rank (.inl u : Slice D A) + 1) * (strideScale b (.inl u : Slice D A) * j) < 2^w ∧
      Nat.clog 2 A * j ≤ strideScale b (.inl u : Slice D A) * j
    rw [hstride]
    refine ⟨(Nat.mul_le_mul_right _ (Fintype.equivFin (Fin D × Bool) u).isLt).trans_lt ho, ?_⟩
    rw [Nat.mul_comm]
    exact Finset.single_le_sum (f := fun r => L.copies r * L.lanes r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
  · let L := terminalLayout j b p
    have hstride : strideScale b (.inr v : Slice D A) * j = L.stride := by
      rw [show L.stride = _ from terminalStride j b p hp]
      exact Nat.mul_comm _ _
    change (rank (.inr v : Slice D A) + 1) * (strideScale b (.inr v : Slice D A) * j) < 2^w ∧
      lanes b (.inr v : Slice D A) * (countField (.inr v : Slice D A)).elim j p ≤ strideScale b (.inr v : Slice D A) * j
    rw [hstride]
    refine ⟨(Nat.mul_le_mul_right _ (Fintype.equivFin (Unit ⊕ Unit ⊕ Fin A) v).isLt).trans_lt ht, ?_⟩
    have h := Finset.single_le_sum (f := fun r => L.copies r * L.lanes r)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    rcases v with _ | _ | _ <;> rw [Nat.mul_comm] <;> exact h

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankRecords
section
/-! # Origin and terminal descriptors assembled from the public words

The generated ports use the computed row addresses. Each row has one suffix
zero check. On the unique padded bank the whole generated list checks exactly
the local predicate of the physical network.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCircuit

open Crossing.Profile Crossing.Profile.Cell CellSparse
open scoped Classical

variable {D A : ℕ} (b : ℕ)

/-- Reconstruct the strided port from its publicly computed base and fixed lane count. -/
def readPort (words : Header D A → ℕ) (r : Slice D A) : Port :=
  ⟨words (.inr (r,.base)),lanes b r,1⟩

/-- The zero-padding command uses the two generated padding columns. -/
def readPadding (words : Header D A → ℕ) (r : Slice D A) : Record :=
  .zero 1 (words (.inr (r,.padWidth))) ⟨words (.inr (r,.padBase)),0,1⟩

/-- Enumerate the fixed rows of one sparse header in public template order. -/
noncomputable def allRows {R : Type*} [Fintype R] (f : R → Record) : List Record :=
  List.ofFn fun i : Fin (Fintype.card R) => f ((Fintype.equivFin R).symm i)

private theorem allRows_valid {R : Type*} [Fintype R] (f : R → Record) (P : Record → Prop) :
    (∀ t ∈ allRows f, P t) ↔ ∀ r, P (f r) := by
  simp only [allRows,List.forall_mem_ofFn_iff]
  constructor
  · intro h r
    simpa using h (Fintype.equivFin R r)
  · exact fun h i => h _

/-- The origin reads one route-free profile header and compares each selector spoke
with its reference spoke. One further row per spoke checks the bank padding. -/
noncomputable def originList (words : Header D A → ℕ) (first : Fin D × Bool) : List Record :=
  originRecords (words (.inl none)) (fun t => words (.inl (some t))) first
    (fun u => readPort b words (.inl u)) ++ allRows (fun u => readPadding words (.inl u))

/-- Each terminal needs one histogram routing record and one zero record per row. -/
noncomputable def terminalList (words : Header D A → ℕ) : List Record :=
  terminalRecord (words (.inl none)) b (fun t => words (.inl (some t))) (readPort b words (.inr (.inl ())))
    (readPort b words (.inr (.inr (.inl ())))) (fun t => readPort b words (.inr (.inr (.inr t)))) ::
      allRows (fun u => readPadding words (.inr u))

/-- The record count at an origin is independent of its matched multiplicity. -/
theorem originList_length (words : Header D A → ℕ) (first : Fin D × Bool) :
    (originList b words first).length = 1+2*Fintype.card (Fin D × Bool) := by
  simp only [originList,originRecords,allRows,List.length_append,List.length_cons,List.length_ofFn]
  omega

/-- Terminal record multiplicity depends only on the alphabet of the paid identity. -/
theorem terminalList_length (words : Header D A → ℕ) : (terminalList b words).length = A+3 := by
  simp [terminalList,allRows]; omega

variable (j : ℕ) (p : Fin A → ℕ)

/-- The compiled public words supply the exact origin ports used by the assignment layout. -/
theorem origin_port (r : Fin D × Bool) :
    readPort b (headerWord b (fun i => i.elim j p)) (.inl r) =
      (originLayout (Fin D × Bool) j A).port r := by
  unfold readPort
  rw [origin_word]
  simp [sliceRead,address,BankLayout.port,lanes,originLayout]

/-- The generated zero record constrains precisely the unused origin suffix. -/
theorem origin_padding (r : Fin D × Bool) :
    readPadding (headerWord b (fun i => i.elim j p)) (.inl r) =
      padding (originLayout (Fin D × Bool) j A) r := by
  unfold readPadding
  rw [origin_word,origin_word]
  rfl

/-- The compiled public words give the exact selector, original, and feeder ports. -/
theorem terminal_port (hp : ∑ a, p a = j) (r : Unit ⊕ Unit ⊕ Fin A) :
    readPort b (headerWord (D := D) b (fun i => i.elim j p)) (.inr r) = (terminalLayout j b p).port r := by
  unfold readPort
  rw [terminal_word b j p hp]
  rcases r with _ | _ | _ <;> simp [sliceRead,address,BankLayout.port,lanes,terminalLayout]

/-- At each terminal the two emitted words constrain precisely the unused suffix. -/
theorem terminal_padding (hp : ∑ a, p a = j) (r : Unit ⊕ Unit ⊕ Fin A) :
    readPadding (headerWord (D := D) b (fun i => i.elim j p)) (.inr r) = padding (terminalLayout j b p) r := by
  unfold readPadding
  rw [terminal_word b j p hp,terminal_word b j p hp]
  rfl

/-- The generated origin records on the padded physical bits test exactly the source
profile's common selector and attained histogram. -/
theorem originList_exact (first : Fin D × Bool) (boxes : List (List Factor))
    (s : (Fin D × Bool) → Fin j → Fin (Nat.clog 2 A) → Fin 2) :
    let L := originLayout (Fin D × Bool) j A
    let bank := paddedBank L (fun u i k => finTwoEquiv (s u i k))
    (∀ r ∈ originList b (headerWord b (fun i => i.elim j p)) first, r.Valid boxes bank) ↔ originTest first p s := by
  intro L bank
  rw [originList,List.forall_mem_append,allRows_valid]
  have hpad (u : Fin D × Bool) : (readPadding (headerWord b (fun i => i.elim j p)) (.inl u)).Valid boxes bank := by
    rw [origin_padding]; exact padded_valid _ _ _ _
  rw [and_iff_left hpad]
  have hports : (fun u => readPort b (headerWord b (fun i => i.elim j p)) (.inl u)) = L.port :=
    funext (origin_port b j p)
  rw [hports]
  change (∀ r ∈ originRecords j p first L.port, r.Valid boxes bank) ↔ _
  rw [origin_records_iff]
  have he : (fun u => selector (A := A) (j := j) bank (L.port u)) = s := by
    funext u i k
    exact (congrArg finTwoEquiv.symm (padded_read L _ u i k)).trans (finTwoEquiv.symm_apply_apply _)
  rw [he]

/-- The generated terminal records check precisely the private order-preserving feeder
routing of the physical profile table. Every padded bit is fixed by the zero rows. -/
theorem terminalList_exact (hp : ∑ a, p a = j) (boxes : List (List Factor))
    (s : Fin j → Fin (Nat.clog 2 A) → Fin 2) (f : ∀ a, Fin (p a) → Fin b → Bool)
    (x : Fin (j*b) → Bool) :
    let L := terminalLayout j b p
    let bank := paddedBank L (terminalData p s f x)
    (∀ r ∈ terminalList b (headerWord (D := D) b (fun i => i.elim j p)), r.Valid boxes bank) ↔ terminalTest p s f x := by
  intro L bank
  rw [terminalList,List.forall_mem_cons,allRows_valid]
  have hpad (r : Unit ⊕ Unit ⊕ Fin A) :
      (readPadding (headerWord (D := D) b (fun i => i.elim j p)) (.inr r)).Valid boxes bank := by
    rw [terminal_padding b j p hp]; exact padded_valid _ _ _ _
  rw [and_iff_left hpad]
  simp only [terminal_port b j p hp]
  change profileValid bank j (L.port (.inl ())) (Nat.clog 2 A) (List.ofFn p)
    (routes A b (L.port (.inr (.inl ()))) (fun a => L.port (.inr (.inr a)))) ↔ _
  rw [terminal_record_iff]
  have hs : selector (A := A) (j := j) bank (L.port (.inl ())) = s := by
    funext i k
    exact (congrArg finTwoEquiv.symm (padded_read L _ (.inl ()) i k)).trans (finTwoEquiv.symm_apply_apply _)
  have hf : feeders (b := b) p bank (fun a => L.port (.inr (.inr a))) = f := by
    funext a i k
    exact padded_read L _ (.inr (.inr a)) i k
  have hx : external (j := j) (b := b) bank (L.port (.inr (.inl ()))) = x := by
    apply blocks.injective
    funext i k
    rw [external,Equiv.apply_symm_apply]
    exact padded_read L _ (.inr (.inl ())) i k
  rw [hs,hf,hx]

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankCharges
section
/-! # Charging the concrete seed-site directories to physical tile records

The spoke at an origin pays for its rectangular staging area. At a terminal the
incoming spoke and the outgoing compact feeders pay for the whole padded
assignment, including the original input area. A paid-term site is charged at
its own multiplicity. All charges stay at the site being tested, even for a
nonlocal cable with its other end in a different tile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCharges

open Crossing Crossing.Profile.Cell Shortening Shortening.CombiningStep Shortening.SeedIntervals
  Shortening.StaticRows Finset
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Local sparse rows, including fixed ties to physical incident words. For a
paid site there is one staging equality per lane and one whole-cable tie per
incident bundle, including a zero-width bundle. Variable terminal hook rows are separate. -/
noncomputable def sparse : TemplateSite e → ℕ
  | .inl _ => 1 + 3*Fintype.card (Fin D × Bool)
  | .inr (.inl _) => (e.count+3) + (e.count+1)
  | .inr (.inr ⟨i,v⟩) =>
    let d := PaidBox.arity e i v
    d + 1 + Fintype.card (PaidBox.Bundle (e.net i) v)

/-- Bits of the actual padded origin/terminal assignment, or all allocated bits
and private factor visits of a repeated paid-term site. -/
noncomputable def volume (j : ℕ) (h : Fin e.count → ℕ) : TemplateSite e → ℕ
  | .inl _ => Fintype.card (Fin D × Bool) * (originLayout (Fin D × Bool) j e.count).stride
  | .inr (.inl _) => Fintype.card (Unit ⊕ Unit ⊕ Fin e.count) * (terminalLayout j m h).stride
  | .inr (.inr ⟨i,v⟩) => h i * (1 + 2*PaidBox.arity e i v)

private noncomputable def multiplier : TemplateSite e → ℕ
  | .inl _ => Fintype.card (Fin D × Bool) * Fintype.card (Fin D × Bool)
  | .inr (.inl _) => 2 * Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)
  | .inr (.inr ⟨i,v⟩) => 1 + 2*PaidBox.arity e i v

/-- A common multiplier fixed by the paid identity, before any public branch
or tested output tile. -/
noncomputable def bound := (∑ v : TemplateSite e, sparse e v) + ∑ v : TemplateSite e, multiplier e v

private theorem sparse_le (v : TemplateSite e) : sparse e v ≤ bound e :=
  (single_le_sum (fun z _ => Nat.zero_le (sparse e z)) (mem_univ v)).trans (Nat.le_add_right _ _)

private theorem multiplier_le (v : TemplateSite e) : multiplier e v ≤ bound e :=
  (single_le_sum (fun z _ => Nat.zero_le (multiplier e z)) (mem_univ v)).trans (Nat.le_add_left _ _)

/-- Physical cost summed at just one end of each incident cable. -/
private noncomputable def endAt {E V : Type*} [Fintype E] (w : E → ℕ) (endSite : E → V) (v : V) :=
  ∑ z, if endSite z = v then w z else 0

private theorem endAt_sum {E V : Type*} [Fintype E] [Fintype V] (w : E → ℕ)
    (endSite : E → V) (test : V → Prop) :
    testedWidth (endAt w endSite) test = testedWidth w (fun z => test (endSite z)) := by
  unfold testedWidth endAt
  calc
    _ = ∑ v, ∑ z, if endSite z = v then (if test v then w z else 0) else 0 := by
      apply sum_congr rfl
      intro v _
      by_cases h : test v <;> simp [h]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro z _
      simp

private theorem tested_add {E : Type*} [Fintype E] (f g : E → ℕ) (p : E → Prop) :
    testedWidth (fun x => f x + g x) p = testedWidth f p + testedWidth g p := by
  unfold testedWidth
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases h : p x <;> simp [h]

private theorem tested_mul {E : Type*} [Fintype E] (c : ℕ) (f : E → ℕ) (p : E → Prop) :
    testedWidth (fun x => c * f x) p = c * testedWidth f p := by
  unfold testedWidth
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases h : p x <;> simp [h]

private theorem sub_sum {I E : Type*} [Fintype I] [Fintype E] (f : I ↪ E) (w : E → ℕ) :
    ∑ i, w (f i) ≤ ∑ z, w z := by
  rw [← sum_map univ f w]
  exact sum_le_sum_of_subset (subset_univ _)

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
  {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

private noncomputable abbrev L := (output e p bin perm positive first q).layout
private noncomputable abbrev matched := blocks p.layout bin perm m

/-- Physical charge of the newly emitted sites alone. All variable hook ranges
and any retained input directories may be charged separately. -/
noncomputable def charge (ex : Bool) : (L e p bin perm positive first q).Site → ℕ
  | .inl _ => 0
  | .inr ⟨a,v⟩ => sparse e v + if ex then volume e (matched (m := m) p bin perm a) (q a).val v else 0

omit [Fintype P] in
private theorem spoke_le (a : A) (u : Fin D × Bool) :
    let G := L e p bin perm positive first q
    matched (m := m) p bin perm a * Nat.clog 2 e.count ≤ endAt (fun z => recordCost true (G.width z))
      G.src (.inr ⟨a,.inl ()⟩) ∧
    matched (m := m) p bin perm a * Nat.clog 2 e.count ≤ endAt (fun z => recordCost true (G.width z))
      G.dst (.inr ⟨a,.inr (.inl u)⟩) := by
  let G := L e p bin perm positive first q
  let z : G.Edge := .inr (.inr ⟨a,.inl u⟩)
  have atEnd (get : G.Edge → G.Site) : G.width z ≤ endAt (fun z => recordCost true (G.width z)) get (get z) := by
    have h := single_le_sum (fun x _ => Nat.zero_le
      (if get x = get z then recordCost true (G.width x) else 0)) (mem_univ z)
    exact (Nat.le_add_left _ 1).trans (by simpa only [endAt,ite_true,recordCost] using h)
  exact ⟨atEnd G.src,atEnd G.dst⟩

omit [Fintype P] in
private theorem feeders_le (a : A) (u : Fin D × Bool) :
    let G := L e p bin perm positive first q
    matched (m := m) p bin perm a * m ≤ endAt (fun z => recordCost true (G.width z))
      G.src (.inr ⟨a,.inr (.inl u)⟩) := by
  let G := L e p bin perm positive first q
  let v : G.Site := .inr ⟨a,.inr (.inl u)⟩
  let f : Fin e.count ↪ G.Edge := ⟨fun i => .inr (.inr ⟨a,.inr (.inl (i,u))⟩), by
    intro i k h
    have hk := congrArg (fun z : G.Edge => match z with
      | .inr (.inr ⟨_,.inr (.inl (t,_))⟩) => some t | _ => none) h
    exact Option.some.inj hk⟩
  let cost (z : G.Edge) := if G.src z = v then recordCost true (G.width z) else 0
  have hval (i : Fin e.count) : (q a).val i * m ≤ cost (f i) := by
    change _ ≤ if v = v then 1 + (q a).val i * m else 0
    simp
  rw [← profileCounts_total e (matched (m := m) p bin perm) q a, sum_mul]
  exact (sum_le_sum (s := univ) fun i _ => hval i).trans (sub_sum f cost)

omit [Fintype P] in
private theorem volume_le (a : A) (v : TemplateSite e) :
    let G := L e p bin perm positive first q
    let u : G.Site := .inr ⟨a,v⟩
    volume e (matched (m := m) p bin perm a) (q a).val v ≤ bound e *
      (bankUses e (matched (m := m) p bin perm a) (q a).val v +
        endAt (fun z => recordCost true (G.width z)) G.src u +
        endAt (fun z => recordCost true (G.width z)) G.dst u) := by
  dsimp only
  let G := L e p bin perm positive first q
  let j := matched (m := m) p bin perm a
  let C := bound e
  rcases v with o | u | ⟨i,v⟩
  · cases o
    have hs := (spoke_le e p bin perm positive first q a first).1
    have hc := multiplier_le e (.inl ())
    rw [volume, originStride, ← Nat.mul_assoc (Fintype.card (Fin D × Bool)) (Fintype.card (Fin D × Bool))]
    apply Nat.mul_le_mul hc
    apply hs.trans
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  · let R := Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)
    let s := endAt (fun z => recordCost true (G.width z)) G.src (.inr ⟨a,.inr (.inl u)⟩)
    let d := endAt (fun z => recordCost true (G.width z)) G.dst (.inr ⟨a,.inr (.inl u)⟩)
    have hs : j*m ≤ s := feeders_le e p bin perm positive first q a u
    have hd : j*Nat.clog 2 e.count ≤ d := (spoke_le e p bin perm positive first q a u).2
    have hc : 2*R ≤ C := multiplier_le e (.inr (.inl u))
    change R * (terminalLayout j m (q a).val).stride ≤ C*(0+s+d)
    rw [terminalStride _ _ _ (profileCounts_total e _ q a), zero_add]
    have hslots : j*(Nat.clog 2 e.count + 2*m) ≤ 2*(s+d) := by
      rw [Nat.mul_add, Nat.mul_left_comm j 2]
      omega
    exact (Nat.mul_le_mul_left R hslots).trans
      ((by rw [← Nat.mul_assoc, Nat.mul_comm R 2] : R*(2*(s+d)) = (2*R)*(s+d)).le.trans
        (Nat.mul_le_mul_right _ hc))
  · have hc := multiplier_le e (.inr (.inr ⟨i,v⟩))
    rw [volume,Nat.mul_comm ((q a).val i)]
    exact Nat.mul_le_mul hc (by dsimp only [bankUses]; omega)

/-- For any tile test, the actual new record and bit budgets are bounded by a fixed
multiple of the corresponding physical local record count of the sewn output.
The expanded mode charges every box visit and its two allocated bit regions. -/
theorem tile_le (ex : Bool) (prior payload : p.layout.Site → ℕ)
    (test : (L e p bin perm positive first q).Site → Prop) :
    let G := L e p bin perm positive first q
    let hist := Sum.elim prior (fun _ => 0)
    let pay := Sum.elim payload (fun z => bankUses e (matched (m := m) p bin perm z.1) (q z.1).val z.2)
    testedWidth (charge e p bin perm positive first q ex) test ≤ bound e * localRecords G ex hist pay test := by
  let G := L e p bin perm positive first q
  let hist : G.Site → ℕ := Sum.elim prior (fun _ => 0)
  let pay : G.Site → ℕ := Sum.elim payload (fun z => bankUses e (matched (m := m) p bin perm z.1) (q z.1).val z.2)
  let boxes (v : G.Site) := boxCost ex (hist v) (pay v)
  let wc (z : G.Edge) := recordCost ex (G.width z)
  let mass (v : G.Site) := boxes v + endAt wc G.src v + endAt wc G.dst v
  have h (v : SiteShape e p A) : charge e p bin perm positive first q ex v ≤ bound e * mass v := by
    rcases v with old | ⟨a,v⟩
    · exact Nat.zero_le _
    · cases ex with
      | false =>
        simp only [charge, Bool.false_eq_true, ite_false, add_zero]
        apply (sparse_le e v).trans
        change bound e ≤ bound e * (1 + _ + _)
        exact Nat.le_mul_of_pos_right _ (by omega)
      | true =>
        have hvol := volume_le e p bin perm positive first q a v
        have hs := sparse_le e v
        let payloadHere := bankUses e (matched (m := m) p bin perm a) (q a).val v
        let c := fun z : G.Edge => recordCost true (G.width z)
        let s := endAt c G.src (.inr ⟨a,v⟩)
        let d := endAt c G.dst (.inr ⟨a,v⟩)
        refine (Nat.add_le_add hs hvol).trans_eq ?_
        change bound e + bound e*(payloadHere+s+d) = bound e*((0+(1+payloadHere))+s+d)
        ring
  have hm : testedWidth (charge e p bin perm positive first q ex) test ≤
      testedWidth (fun v => bound e * mass v) test := by
    apply sum_le_sum
    intro v _
    by_cases hv : test v <;> simp [hv,h v]
  rw [tested_mul] at hm
  apply hm.trans (Nat.mul_le_mul_left _ ?_)
  change testedWidth (fun v => boxes v + endAt wc G.src v + endAt wc G.dst v) test ≤ localRecords G ex hist pay test
  rw [tested_add,tested_add,endAt_sum,endAt_sum]
  exact Nat.le_add_right _ _

/-- Any metadata fixed by one template site can be charged to that site's compulsory
physical box record. The same bound applies to any set of tiles and either mode. -/
theorem static_tile_le (cost : TemplateSite e → ℕ) (ex : Bool)
    (prior payload : (L e p bin perm positive first q).Site → ℕ)
    (test : (L e p bin perm positive first q).Site → Prop) :
    let G := L e p bin perm positive first q
    testedWidth (Sum.elim (fun _ : p.layout.Site => 0) (fun z : Σ _ : A, TemplateSite e => cost z.2)) test ≤
      (∑ v : TemplateSite e, cost v) * localRecords G ex prior payload test := by
  let G := L e p bin perm positive first q
  let bo (v : G.Site) := boxCost ex (prior v) (payload v)
  let C := ∑ v : TemplateSite e, cost v
  have h (v : SiteShape e p A) : Sum.elim (fun _ => 0) (fun z : Σ _ : A, TemplateSite e => cost z.2) v
      ≤ C * bo v := by
    rcases v with v | ⟨a,v⟩
    · exact Nat.zero_le _
    · have hc : cost v ≤ C := single_le_sum (fun x _ => Nat.zero_le (cost x)) (mem_univ v)
      exact hc.trans (Nat.le_mul_of_pos_right _ (by dsimp [bo,boxCost,recordCost]; omega))
  have htest : testedWidth (Sum.elim (fun _ : p.layout.Site => 0) (fun z : Σ _ : A, TemplateSite e => cost z.2)) test ≤ testedWidth (fun v => C * bo v) test := by
    apply sum_le_sum
    intro v _
    by_cases hv : test v <;> simp [hv,h v]
  rw [tested_mul] at htest
  refine htest.trans (Nat.mul_le_mul_left _ ?_)
  change testedWidth bo test ≤ testedWidth bo test + _ + _ + _
  omega

/-- An individual seed site's complete expanded charge is bounded by the
uniform tile cap at its own location. -/
theorem site_le {T : Type*} (tile : (L e p bin perm positive first q).Site → T)
    (prior payload : p.layout.Site → ℕ) (M : ℕ)
    (cap : ∀ t, localRecords (L e p bin perm positive first q) true
      (Sum.elim prior (fun _ => 0))
      (Sum.elim payload (fun z => bankUses e (matched (m := m) p bin perm z.1) (q z.1).val z.2))
      (fun v => tile v = t) ≤ M)
    (a : A) (v : TemplateSite e) :
    sparse e v + volume e (matched (m := m) p bin perm a) (q a).val v ≤ bound e * M := by
  let G := L e p bin perm positive first q
  let u : G.Site := .inr ⟨a,v⟩
  let c := charge e p bin perm positive first q true
  have ht := tile_le e p bin perm positive first q true prior payload (fun z => tile z = tile u)
  have hu := single_le_sum (fun z _ => Nat.zero_le (if tile z = tile u then c z else 0)) (mem_univ u)
  exact (by simpa only [testedWidth,ite_true] using hu : c u ≤ testedWidth c (fun z => tile z = tile u)).trans
    (ht.trans (Nat.mul_le_mul_left _ (cap (tile u))))

end Packing.BankCharges

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankShift
section
/-! # Relocation and ties to the owning cell's physical assignment bank

A public site prefix locates the complete auxiliary subbank inside its cell.
All descriptor tests are invariant under that change of origin. Additional
strided equalities tie the occupied auxiliary rows to their physical data.
Together with the zero suffixes these equalities determine every guessed bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Relocate both ports of one occurrence-routing rule. -/
def Route.shift (r : Route) (off : ℕ) : Route :=
  { r with original := r.original.shift off, compact := r.compact.shift off }

/-- Move every absolute bit address in the record by the owning site's prefix. -/
def Record.shift (r : Record) (off : ℕ) : Record :=
  match r with
  | .zero n w p => .zero n w (p.shift off)
  | .equal n w s t => .equal n w (s.shift off) (t.shift off)
  | .box id base n d => .box id (off+base) n d
  | .profile n s w p rs => .profile n (s.shift off) w p (rs.map (fun r => r.shift off))

private theorem word_shift (bank : ℕ → Bool) (off : ℕ) (xs : List ℕ) :
    word bank (xs.map (off+·)) = word (fun t => bank (off+t)) xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.map_cons,word,ih]

private theorem label_shift (bank : ℕ → Bool) (off : ℕ) (p : Port) (w i : ℕ) :
    label bank (p.shift off) w i = label (fun t => bank (off+t)) p w i := by
  unfold label
  rw [← word_shift]
  congr 1
  simp [Port.lanes,Function.comp_def]

private theorem earlier_shift (bank : ℕ → Bool) (off : ℕ) (p : Port) (w t i : ℕ) :
    earlier bank (p.shift off) w t i = earlier (fun n => bank (off+n)) p w t i := by
  simp only [earlier,funext (label_shift bank off p w)]

/-- A record at the relocated address reads exactly its original site-local assignment. -/
theorem Record.valid_shift (r : Record) (boxes : List (List Factor)) (bank : ℕ → Bool) (off : ℕ) :
    (r.shift off).Valid boxes bank ↔ r.Valid boxes (fun t => bank (off+t)) := by
  cases r with
  | zero n w p => simp [Record.shift,Record.Valid,zeroValid]
  | equal n w s t => simp [Record.shift,Record.Valid,equalValid]
  | box id base n d => rfl
  | profile n s w p rs =>
    simp only [Record.shift,Record.Valid,profileValid,label_shift,earlier_shift,List.forall_mem_map,
      Route.shift,Port.atBit_shift]

end CellSparse

namespace Packing.BankCircuit

open Crossing.Profile.Cell CellSparse
open scoped Classical

variable {R : Type*} [Fintype R] (L : BankLayout R)

/-- One whole-bundle tie from a canonical physical port to its occupied auxiliary row. -/
noncomputable def tie (off : ℕ) (canonical : R → Port) (r : R) : Record :=
  .equal (L.copies r) (L.lanes r) (canonical r) ((L.port r).shift off)

/-- The endpoint comparisons generated by a strided tie are exactly the physical data
equalities for all occupied bits, including zero-width rows. -/
theorem tie_valid (off : ℕ) (canonical : R → Port) (r : R) (boxes : List (List Factor)) (bank : ℕ → Bool) :
    (tie L off canonical r).Valid boxes bank ↔
      ∀ (i : Fin (L.copies r)) (k : Fin (L.lanes r)),
        bank (off + (L.port r).atBit i k) = bank ((canonical r).atBit i k) := by
  constructor
  · intro h i k
    exact ((Port.atBit_shift _ _ _ _).symm ▸ (h i i.isLt k k.isLt).symm)
  · intro h i hi k hk
    simpa only [Port.atBit_shift] using (h ⟨i,hi⟩ ⟨k,hk⟩).symm

/-- The cell's canonical wires, each stored once, determine every auxiliary slot
after applying the sparse ties and relocated suffix pins. -/
theorem tiedBank_unique (off : ℕ) (canonical : R → Port) (boxes : List (List Factor)) (bank : ℕ → Bool)
    (htie : ∀ r, (tie L off canonical r).Valid boxes bank)
    (hpad : ∀ r, ((padding L r).shift off).Valid boxes bank)
    {i : ℕ} (hi : i < Fintype.card R * L.stride) :
    bank (off+i) = paddedBank L (fun r n k => bank ((canonical r).atBit n k)) i := by
  apply padded_unique L _ boxes (fun t => bank (off+t)) _ _ hi
  · exact fun r => (Record.valid_shift _ _ _ _).mp (hpad r)
  · exact fun r => (tie_valid L off canonical r boxes bank).mp (htie r)

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankPacketBox
section
/-! # Serialized repeated paid-site boxes

The site contributes one strided tie per fixed incident physical bundle, one
staging equality per one-copy lane, and one box. The box ID is its actual
slot in the merged cell directory. All addresses include the cell-local
site offset and all numerical fields are emitted by public word expressions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket.Paid

open BankPacket PaidBox CellSparse Word
open scoped Classical

/-- Site prefix, merged box ID, compiled paid-box operands and canonical cable bases. -/
abbrev Input (n d : ℕ) := Unit ⊕ Unit ⊕ Operand d ⊕ Fin n

variable {n : ℕ} (w : Fin n → ℕ)

private abbrev I := Input n (∑ r, w r)

private def off : WidthExpr (I w) := .field (.inl ())

private def field (k : Operand (∑ r,w r)) : WidthExpr (I w) := .field (.inr (.inr (.inl k)))

private def relative (k : Operand (∑ r,w r)) : WidthExpr (I w) := .binary .add (off w) (field w k)

private def port (base : WidthExpr (I w)) (stride : ℕ) : PortCode (I w) := ⟨base,.const stride,.const 1⟩

private def tie (r : Fin n) : RecordCode (I w) :=
  let base := .binary .add (off w) (PoolCircuit.scaleExpr (.inr (.inr (.inl none))) (start w r))
  .equal (field w none) (.const (w r)) (port w (.field (.inr (.inr (.inr r)))) (w r)) (port w base (w r))

/-- Complete fixed public record shape of one repeated paid-term bank site. -/
def rows : List (RecordCode (I w)) :=
  (List.ofFn (fun k : Fin (∑ r,w r) =>
    let r := (finSigmaFinEquiv (n := w)).symm k
    .equal (field w none) (.const 1) (port w (relative w (some (some (k,false)))) (w r.1))
      (port w (relative w (some (some (k,true)))) (∑ r,w r))) ++
    [.box (.field (.inr (.inl ()))) (relative w (some none)) (field w none) (.const (∑ r,w r))]) ++
    List.ofFn (tie w)

/-- Bind the local repeated table to its slot in the merged one-copy directory. -/
def withBoxID (id : ℕ) : Record → Record
  | .box _ base copies stride => .box id base copies stride
  | r => r

variable (x : I w → ℕ)

/-- Numeric tie between a physical canonical cable and its consecutive site-input slice. -/
def bundleTie (r : Fin n) : Record :=
  let copies := x (.inr (.inr (.inl none)))
  .equal copies (w r) ⟨x (.inr (.inr (.inr r))),w r,1⟩
    ⟨x (.inl ()) + start w r * copies,w r,1⟩

private theorem tie_read (r : Fin n) : (tie w r).read x = bundleTie w x r := by
  simp [tie,bundleTie,RecordCode.read,field,port,PortCode.read,WidthExpr.eval,Op.apply,off,PoolCircuit.scale_eval]

/-- The emitted packet materializes the relocated actual staged records and the fixed
physical bundle ties. The incoming operands may be any values; on a genuine branch
the paid-box operand compiler provides exactly the actual multiplicity-dependent header. -/
theorem read_rows :
    (rows w).map (RecordCode.read x) =
      ((decode w (fun i => x (.inr (.inr (.inl i))))).map (fun r => withBoxID (x (.inr (.inl ()))) (r.shift (x (.inl ()))))) ++
        List.ofFn (bundleTie w x) := by
  simp only [rows,PaidBox.decode,List.map_append,List.map_ofFn,Function.comp_def,List.map_cons,List.map_nil,tie_read]
  rfl

/-- Substituting the genuine count header yields the actual sparse records of the paid
site with its cell-local addresses and merged directory ID. -/
theorem physical_rows {K : Type*} [Field K] {D m : ℕ} (e : Crossing.PaidIdentity K D m)
    (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site) (copies : ℕ)
    (x : I (widths (e.net a) v) → ℕ)
    (hx : ∀ i, x (.inr (.inr (.inl i))) = header (widths (e.net a) v) copies i) :
    (rows (widths (e.net a) v)).map (RecordCode.read x) =
      ((siteDirectory e position a v copies).records.map
        (fun r => withBoxID (x (.inr (.inl ()))) (r.shift (x (.inl ()))))) ++
        List.ofFn (bundleTie (widths (e.net a) v) x) := by
  rw [read_rows, funext hx, decode_header e position a v copies]

end Packing.BankPacket.Paid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankPacketProfiles
section
/-! # Physical origin and terminal packet emitters

The static word tapes cover the relocated profile, padding, and whole-bundle
ties at each fixed site. The terminal's gathered original bundle has an
interval tie for each incoming hook, emitted by the cut-descriptor pass.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket

open Word BankCircuit CellSparse Crossing.Profile.Cell

/-- The site offset, header operands, and bases of canonical physical bundles. -/
abbrev SiteInput (D A : ℕ) := Option (Header D A ⊕ Slice D A)

variable {D A : ℕ} (b : ℕ)

private def header (h : Header D A) : WidthExpr (SiteInput D A) := .field (some (.inl h))

private def count (i : Option (Fin A)) : WidthExpr (SiteInput D A) := header (.inl i)

private def moved (r : Slice D A) (c : SliceColumn) : WidthExpr (SiteInput D A) :=
  .binary .add (.field none) (header (.inr (r,c)))

private def aux (r : Slice D A) : PortCode (SiteInput D A) := ⟨moved r .base,.const (lanes b r),.const 1⟩

private def phys (r : Slice D A) : PortCode (SiteInput D A) :=
  ⟨.field (some (.inr r)),.const (lanes b r),.const 1⟩

private def zero (r : Slice D A) : RecordCode (SiteInput D A) :=
  .zero (.const 1) (header (.inr (r,.padWidth))) ⟨moved r .padBase,.const 0,.const 1⟩

private def ties (i : Option (Fin A)) (r : Slice D A) : RecordCode (SiteInput D A) :=
  .equal (count i) (.const (lanes b r)) (phys b r) (aux b r)

private noncomputable def ordered {R T : Type*} [Fintype R] (f : R → T) : List T :=
  List.ofFn fun i : Fin (Fintype.card R) => f ((Fintype.equivFin R).symm i)

/-- Executable record templates at the origin, including the ties from the canonical spokes. -/
noncomputable def origin (first : Fin D × Bool) : List (RecordCode (SiteInput D A)) :=
  (.profile (count none) (aux b (.inl first)) (.const (Nat.clog 2 A)) (List.ofFn (fun a => count (some a))) [] ::
      ordered (fun u => .equal (count none) (.const (Nat.clog 2 A)) (aux b (.inl u)) (aux b (.inl first)))) ++
    ordered (fun u => zero (.inl u)) ++ ordered (fun u => ties b none (.inl u))

/-- Executable record templates at the terminal. Only the gathered original is filled
by the variable list of incoming cut-hook intervals. -/
noncomputable def terminal : List (RecordCode (SiteInput D A)) :=
  let original := aux b (.inr (.inr (.inl ())))
  let routes := List.ofFn fun a : Fin A =>
    (⟨.const a.val,.const b,original,aux b (.inr (.inr (.inr a)))⟩ : RouteCode (SiteInput D A))
  let head := RecordCode.profile (count none) (aux b (.inr (.inl ()))) (.const (Nat.clog 2 A))
    (List.ofFn (fun a => count (some a))) routes
  (head :: ordered (fun r => zero (.inr r))) ++
    (ties b none (.inr (.inl ())) :: List.ofFn (fun a => ties b (some a) (.inr (.inr (.inr a)))))

variable (x : SiteInput D A → ℕ)

/-- Header values at the assigned physical site. -/
def localHeader (h : Header D A) := x (some (.inl h))

/-- Canonical cell-bank port for one physical selector or feeder cable. -/
def physicalPort (r : Slice D A) : Port := ⟨x (some (.inr r)),lanes b r,1⟩

/-- A whole-cable tie produced by the site emitter. -/
def bind (i : Option (Fin A)) (r : Slice D A) : Record :=
  .equal (localHeader x (.inl i)) (lanes b r) (physicalPort b x r) ((readPort b (localHeader x) r).shift (x none))

private theorem aux_read (r : Slice D A) :
    (aux b r).read x = (readPort b (localHeader x) r).shift (x none) := rfl

/-- Exact flattened origin record sequence, with all cell-local address shifts already applied. -/
theorem origin_read (first : Fin D × Bool) :
    (origin (A := A) b first).map (RecordCode.read x) =
      (originList b (localHeader x) first).map (fun r => r.shift (x none)) ++
        allRows (fun u => bind b x none (.inl u)) := by
  simp only [origin,originList,originRecords,allRows,ordered,List.map_append,List.map_cons,
    List.map_ofFn,Function.comp_def,RecordCode.read,aux_read,
    count,header,WidthExpr.eval,List.map_nil,Record.shift,localHeader]
  rfl

/-- Exact flattened terminal record sequence, including the canonical selector and feeder ties. -/
theorem terminal_read :
    (terminal (D := D) (A := A) b).map (RecordCode.read x) =
      (terminalList b (localHeader x)).map (fun r => r.shift (x none)) ++
        (bind b x none (.inr (.inl ())) :: List.ofFn fun a => bind b x (some a) (.inr (.inr (.inr a)))) := by
  simp only [terminal,terminalList,terminalRecord,Crossing.Profile.Cell.routes,allRows,ordered,
    List.map_append,List.map_cons,List.map_ofFn,Function.comp_def,RecordCode.read,aux_read,
    count,header,WidthExpr.eval,Record.shift,localHeader,RouteCode.read,Route.shift]
  rfl

end Packing.BankPacket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankJoint
section
/-! # Shared preparation of all sparse packets in one seed bank

The public location columns are the site prefixes, merged box IDs and the bases
of the canonical physical cable words. The matched size and histogram compute
the remaining operands. All sites of a seed share those arithmetic gates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open BankCircuit Shortening.StaticRows Crossing ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Actual number of incident physical bundles in a paid site. -/
noncomputable abbrev bundles (a : Fin e.count) (v : (e.net a).Site) :=
  Fintype.card (PaidBox.Bundle (e.net a) v)

/-- Physical bundle-base references needed at a fixed site. -/
noncomputable def Bases : TemplateSite e → Type
  | .inl _ | .inr (.inl _) => Slice D e.count
  | .inr (.inr ⟨a,v⟩) => Fin (bundles e a v)

noncomputable instance (v : TemplateSite e) : Fintype (Bases e v) := by
  rcases v with _ | _ | ⟨a,v⟩ <;> dsimp [Bases] <;> infer_instance

/-- The absent field is the site offset, the second absent field is its merged box ID.
A present physical reference supplies the base of a canonical cable. -/
abbrev Location (v : TemplateSite e) := Option (Option (Bases e v))

/-- Counts and concrete physical addresses supplied by earlier public passes. -/
abbrev Raw := Option (Fin e.count) ⊕ Σ v : TemplateSite e, Location e v

/-- Shared, computed header and paid-box pins, together with the original addresses. -/
abbrev Prepared := Header D e.count ⊕ PaidBox.Pin e ⊕ Σ v : TemplateSite e, Location e v

/-- Numeric semantics of each shared preparation pin. -/
noncomputable def word (raw : Raw e → ℕ) : Prepared e → ℕ
  | .inl h => headerWord m (fun i => raw (.inl i)) h
  | .inr (.inl ⟨a,v,h⟩) => PaidBox.header (PaidBox.widths (e.net a) v) (raw (.inl (some a))) h
  | .inr (.inr z) => raw (.inr z)

/-- The preparation passes use only the physical origin/terminal bank sizes and the
affine input/staging addresses of a one-copy paid table. -/
def Fits (w : ℕ) (raw : Raw e → ℕ) : Prop :=
  HeaderFits (D := D) m w (fun i => raw (.inl i)) ∧
    ∀ u : PaidBox.Pin e, word e raw (.inr (.inl u)) < 2^w

/-- Evaluate all shared preparation gates from the actual source frame, retaining
the address columns without additional gates. -/
theorem exists_prepare {S σ : Type*} [Fintype S] [Fintype σ] (w : ℕ)
    (source : Frame σ (S × Raw e × Fin w)) :
    ∃ f : Frame σ (S × Prepared e × Fin w),
      f.size ≤ source.size + 2 + Fintype.card S *
        ((headerNodes D e.count m + PaidBox.nodeBound e) * (100*(w+1)^2)) ∧
      ∀ x s, let raw := fun r => value (fun j => source.eval x (s,r,j))
        Fits e w raw → ∀ r, value (fun j => f.eval x (s,r,j)) = word e raw r := by
  classical
  let C : Frame (S × Raw e × Fin w) (S × Option (Fin e.count) × Fin w) :=
    Frame.initial (fun i => (i.1,.inl i.2.1,i.2.2))
  let P : Frame (S × Raw e × Fin w) (S × Fin e.count × Fin w) :=
    Frame.initial (fun i => (i.1,.inl (some i.2.1),i.2.2))
  let L : Frame (S × Raw e × Fin w) (S × (Σ v : TemplateSite e, Location e v) × Fin w) :=
    Frame.initial (fun i => (i.1,.inr i.2.1,i.2.2))
  obtain ⟨head,hh,he⟩ := exists_headerFrame D e.count m w C
  obtain ⟨paid,hp,pe⟩ := PaidBox.exists_frame e w P
  let joined := Crossing.parallelFrame head (Crossing.parallelFrame paid L)
  let select (i : S × Prepared e × Fin w) := match i.2.1 with
    | .inl h => Sum.inl (i.1,h,i.2.2)
    | .inr (.inl p) => Sum.inr (Sum.inl (i.1,p,i.2.2))
    | .inr (.inr l) => Sum.inr (Sum.inr (i.1,l,i.2.2))
  refine ⟨(joined.select select).subst source, ?_, ?_⟩
  · simp only [Frame.subst_size,Frame.select_size,joined,Crossing.parallelFrame_size,L,Frame.initial_size,add_zero]
    simp only [C,P,Frame.initial_size,zero_add] at hh hp
    rw [Nat.add_mul,Nat.mul_add]
    omega
  · intro x s raw hfit r
    let input := source.eval x
    have hraw : (fun i => value (fun j => C.eval input (s,i,j))) = (fun i => raw (.inl i)) := by
      funext i
      simp [C,input,raw]
    rcases r with h | u | v
    · have hv : (fun j => ((joined.select select).subst source).eval x (s,.inl h,j)) =
          (fun j => head.eval input (s,h,j)) := by funext j; simp [joined,select,input]
      rw [hv]
      have h := he input s (hraw.symm ▸ hfit.1) h
      rw [hraw] at h
      exact h
    · have hv : (fun j => ((joined.select select).subst source).eval x (s,.inr (.inl u),j)) =
          (fun j => paid.eval input (s,u,j)) := by funext j; simp [joined,select,input]
      rw [hv]
      have hpin : value (fun j => P.eval input (s,u.1,j)) = raw (.inl (some u.1)) := by simp [P,input,raw]
      have h := pe input s u
      dsimp only at h
      rw [hpin] at h
      exact h (hfit.2 u)
    · simp [joined,select,L,word,raw]

/-- Operand type of a physical site's sparse packet. -/
noncomputable def Operands : TemplateSite e → Type
  | .inl _ | .inr (.inl _) => BankPacket.SiteInput D e.count
  | .inr (.inr ⟨a,v⟩) => BankPacket.Paid.Input (bundles e a v) (PaidBox.arity e a v)

noncomputable instance (v : TemplateSite e) : Fintype (Operands e v) := by
  rcases v with _ | _ | ⟨a,v⟩ <;> dsimp [Operands] <;> infer_instance

/-- Static word tape shape selected by the actual site tag of a paid seed bank. -/
noncomputable def rows (first : Fin D × Bool) : (v : TemplateSite e) → List (BankPacket.RecordCode (Operands e v))
  | .inl _ => BankPacket.origin m first
  | .inr (.inl _) => BankPacket.terminal m
  | .inr (.inr ⟨a,v⟩) => BankPacket.Paid.rows (PaidBox.widths (e.net a) v)

private def profilePin (v : TemplateSite e) (p : Slice D e.count → Bases e v) :
    BankPacket.SiteInput D e.count → Prepared e
  | none => .inr (.inr ⟨v,none⟩)
  | some (.inl h) => .inl h
  | some (.inr b) => .inr (.inr ⟨v,some (some (p b))⟩)

/-- Input pin wiring of the particular site template. It involves no query or search
over a histogram branch. -/
noncomputable def pin : (v : TemplateSite e) → Operands e v → Prepared e
  | .inl u => profilePin e (.inl u) id
  | .inr (.inl u) => profilePin e (.inr (.inl u)) id
  | .inr (.inr ⟨a,v⟩) => fun i => match i with
    | .inl _ => .inr (.inr ⟨.inr (.inr ⟨a,v⟩),none⟩)
    | .inr (.inl _) => .inr (.inr ⟨.inr (.inr ⟨a,v⟩),some none⟩)
    | .inr (.inr (.inl h)) => .inr (.inl ⟨a,v,h⟩)
    | .inr (.inr (.inr z)) => .inr (.inr ⟨.inr (.inr ⟨a,v⟩),some (some z)⟩)

end Packing.BankJoint

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankBoxBinding
section
/-! # Binding paid-site staging to the shared cable bank

The relocated equality records tie each input bundle to its canonical physical
word and each staged lane to the corresponding input bit. Their valid
assignments are exactly the one canonical two-region bit string, regardless
of which directory slot contains the site's private matrix.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidBinding

open private affine from OAI.Fused.B0314ba
open BankPacket BankPacket.Paid PaidBox CellSparse Crossing.CellBox

variable {n : ℕ} (w : Fin n → ℕ) (copies off id : ℕ) (physical : Fin n → ℕ)

/-- The complete actual operands of the merged paid-site emitter. -/
def fields : Input n (∑ r,w r) → ℕ :=
  Sum.elim (fun _ => off) (Sum.elim (fun _ => id) (Sum.elim (PaidBox.header w copies) physical))

/-- Physical cable-major bits in the shared cell bank, reindexed to single-copy
lane order, prior to the staging guesses. -/
def data (bank : ℕ → Bool) (i : Fin copies) (k : Fin (∑ r,w r)) : Bool :=
  let b := (finSigmaFinEquiv (n := w)).symm k
  bank (physical b.1 + i.val*w b.1 + b.2.val)

/-- The unique canonical bit string in this site's auxiliary slab. -/
def canonical (bank : ℕ → Bool) : ℕ → Bool :=
  stageBank (copies := copies) (inputBank w (data w copies physical bank)) (copies*∑ r,w r) (src w copies)

private theorem decode_shape :
    decode w (PaidBox.header w copies) =
      stageRecords copies (copies * ∑ r,w r) (src w copies) ++ [.box 0 (copies*∑ r,w r) copies (∑ r,w r)] := by
  unfold decode
  simp only [PaidBox.header,affine,stageRecords,stagePort,src,Nat.mul_comm copies,Nat.add_zero]

private theorem rows_shape :
    (rows w).map (RecordCode.read (fields w copies off id physical)) =
      ((stageRecords copies (copies * ∑ r,w r) (src w copies)).map (fun r => r.shift off) ++
        [.box id (off + copies*∑ r,w r) copies (∑ r,w r)]) ++
      List.ofFn (bundleTie w (fields w copies off id physical)) := by
  rw [read_rows]
  change ((decode w (PaidBox.header w copies)).map (fun r => withBoxID id (r.shift off))) ++ _ = _
  rw [decode_shape,List.map_append]
  congr 2
  simp [stageRecords,List.map_ofFn,Record.shift,withBoxID,Function.comp_def]

private theorem tie_iff (boxes : List (List Factor)) (bank : ℕ → Bool) :
    (∀ r, (bundleTie w (fields w copies off id physical) r).Valid boxes bank) ↔
    ∀ (i : Fin copies) (k : Fin (∑ r,w r)), bank (off + (src w copies k).atBit i.val 0) =
      data w copies physical bank i k := by
  constructor
  · intro h i k
    let b := (finSigmaFinEquiv (n := w)).symm k
    have hv := h b.1 i.val i.isLt b.2.val b.2.isLt
    change bank (physical b.1 + i.val*w b.1 + b.2.val*1) =
      bank (off+start w b.1 * copies+i.val*w b.1+b.2.val*1) at hv
    change bank (off+(copies*start w b.1+b.2.val+i.val*w b.1+0*1)) = _
    dsimp only [data]
    simpa only [Nat.mul_one,Nat.zero_mul,Nat.add_zero,Nat.zero_add,Nat.mul_comm copies,
      Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,b] using hv.symm
  · intro h r i hi l hl
    let k := finSigmaFinEquiv (n := w) ⟨r,⟨l,hl⟩⟩
    have hv := h ⟨i,hi⟩ k
    change bank (off + (copies*start w ((finSigmaFinEquiv (n := w)).symm k).1 +
      ((finSigmaFinEquiv (n := w)).symm k).2.val + i*w ((finSigmaFinEquiv (n := w)).symm k).1 + 0*1)) =
      bank (physical ((finSigmaFinEquiv (n := w)).symm k).1 + i*w ((finSigmaFinEquiv (n := w)).symm k).1 +
        ((finSigmaFinEquiv (n := w)).symm k).2.val) at hv
    have hback : (finSigmaFinEquiv (n := w)).symm k = ⟨r,⟨l,hl⟩⟩ :=
      (finSigmaFinEquiv (n := w)).symm_apply_apply _
    rw [hback] at hv
    simp only [Nat.zero_mul,Nat.add_zero] at hv
    change bank (physical r+i*w r+l*1) = bank (off+start w r*copies+i*w r+l*1)
    simpa only [Nat.mul_one,Nat.mul_comm copies,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hv.symm

private theorem stage_lt {d c : ℕ} (i : Fin c) (k : Fin d) : i.val*d+k.val < c*d := by
  simpa only [finProdFinEquiv_apply_val,Nat.mul_comm,Nat.add_comm] using
    (finProdFinEquiv (i,k)).isLt

/-- Validity of the merged paid-site rows, expressed solely in terms of the box
ID's presence and the unique allocation of auxiliary bits. Canonical wire
addresses may refer to internal or supplied storage. -/
theorem valid_iff (boxes : List (List Factor)) (bank : ℕ → Bool) :
    (∀ r ∈ (rows w).map (RecordCode.read (fields w copies off id physical)), r.Valid boxes bank) ↔
      id < boxes.length ∧ ∀ t < copies*(∑ r,w r) + copies*(∑ r,w r),
        bank (off+t) = canonical w copies physical bank t := by
  let base := copies*(∑ r,w r)
  let source := src w copies
  let old := inputBank w (data w copies physical bank)
  let localBank := fun t => bank (off+t)
  have hsrc (i : Fin copies) (k : Fin (∑ r,w r)) := src_lt w i k
  have hcanonical := stageBank_valid old base source hsrc boxes
  rw [rows_shape]
  simp only [List.forall_mem_append,List.forall_mem_map,List.forall_mem_singleton,List.forall_mem_ofFn_iff,
    Record.valid_shift]
  constructor
  · rintro ⟨⟨hs,hid⟩,ht⟩
    have hi := (tie_iff w copies off id physical boxes bank).mp ht
    refine ⟨hid, stageBank_unique old localBank base source hsrc (fun t h => ?_) boxes hs⟩
    obtain ⟨i,k,rfl⟩ := src_cover w h
    exact (hi i k).trans (inputBank_read w _ i k).symm
  · rintro ⟨hid,he⟩
    refine ⟨⟨(stageRecords_valid_iff _ _ _ _).2 ?_,hid⟩,(tie_iff w copies off id physical boxes bank).2 ?_⟩
    · intro i k
      have hlt := stage_lt i k
      have hp : base + (i.val*(∑ r,w r)+k.val) < base+base := Nat.add_lt_add_left hlt base
      have hr := (hsrc i k).trans_le (Nat.le_add_right base base)
      rw [he _ hp, he _ hr]
      exact (stageRecords_valid_iff _ _ _ _).1 hcanonical.2 i k
    · intro i k
      rw [he _ ((hsrc i k).trans_le (Nat.le_add_right base base))]
      exact (hcanonical.1 _ (hsrc i k)).trans (inputBank_read w _ i k)

end Packing.PaidBinding

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankPacketCharges
section
/-! # Static word counts of the emitted seed-site packets

The shapes used here are the actual frozen record emitters. Their operand
values may vary with the history, multiplicity, and relocation, while their
numbers of words are fixed. A paid site's private factor explicitly includes
all entries of its little-endian truth-table directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCharges

open Crossing CellSparse BankPacket BankCircuit Shortening Shortening.StaticRows Shortening.CombiningStep
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The concrete record-emitting tape and its operand type at each seed site. -/
noncomputable def format (first : Fin D × Bool) : TemplateSite e → Σ I : Type, List (RecordCode I)
  | .inl _ => ⟨SiteInput D e.count,origin m first⟩
  | .inr (.inl _) => ⟨SiteInput D e.count,terminal m⟩
  | .inr (.inr ⟨i,v⟩) =>
    let w := PaidBox.widths (e.net i) v
    ⟨Paid.Input (Fintype.card (PaidBox.Bundle (e.net i) v)) (∑ r,w r), Paid.rows w⟩

/-- Actual one-copy private box-directory fragment. -/
noncomputable def metadata (position : e.Entry → ℕ) : TemplateSite e → List (List Factor)
  | .inl _ | .inr (.inl _) => []
  | .inr (.inr ⟨i,v⟩) => [[PaidBox.tableFactor e position i v]]

/-- The single factor contains its tag, two lengths, the lane addresses, and all
two-to-the-arity gadget positions. Its length is independent of the IDs' values. -/
theorem factor_length (position : e.Entry → ℕ) (i : Fin e.count) (v : (e.net i).Site) :
    (Packet.factor (PaidBox.tableFactor e position i v)).length =
      3 + PaidBox.arity e i v + 2^(PaidBox.arity e i v) := by
  simp [PaidBox.tableFactor,CellBox.factor,CellBox.rows,Packet.factor,Packet.vector,PaidBox.arity]
  omega

private noncomputable def metadataSize : TemplateSite e → ℕ
  | .inl _ | .inr (.inl _) => 1
  | .inr (.inr ⟨i,v⟩) => 2 + (3 + PaidBox.arity e i v + 2^(PaidBox.arity e i v))

/-- Length-prefixed public records and one-copy box metadata at a single site. -/
noncomputable def wordCount (first : Fin D × Bool) (v : TemplateSite e) : ℕ :=
  (tape (format e first v).2).length + metadataSize e v

/-- Equality with the two length-prefixed parts of the private packet wire format,
for every possible setting of the public arithmetic operands. -/
theorem encoded_words (position : e.Entry → ℕ) (first : Fin D × Bool) (v : TemplateSite e)
    (x : (format e first v).1 → ℕ) :
    (Packet.fieldList Packet.record ((format e first v).2.map (RecordCode.read x))).length +
      (Packet.fieldList (Packet.fieldList Packet.factor) (metadata e position v)).length =
        wordCount e first v := by
  rw [← tape_eval, List.length_map,wordCount]
  congr 1
  rcases v with _ | _ | ⟨i,v⟩
  · rfl
  · rfl
  · simp [metadata,metadataSize,Packet.fieldList,factor_length]
    omega

/-- The three frozen record emitters have the exact counts used by the sparse
per-tile estimate, including one whole-cable tie for each fixed incident bundle. -/
theorem row_count (first : Fin D × Bool) (v : TemplateSite e) :
    (format e first v).2.length = sparse e v := by
  rcases v with _ | u | ⟨i,v⟩
  · let x : SiteInput D e.count → ℕ := fun _ => 0
    have h := congrArg List.length (origin_read m x first)
    simpa [format,sparse,allRows,originList_length] using h.trans (by
      simp [allRows,originList_length]; omega)
  · let x : SiteInput D e.count → ℕ := fun _ => 0
    have h := congrArg List.length (terminal_read m x)
    simpa [format,sparse,terminalList_length] using h
  · simp [format,sparse,Paid.rows,PaidBox.arity]
    omega

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

/-- In any physical output tile, the complete frozen public packets and their
full private one-copy gadget tables use at most a fixed number of words per
physical public record, with no factor from the matched multiplicities. -/
theorem packet_tile_le (prior payload : (output e p bin perm positive first q).layout.Site → ℕ)
    (test : (output e p bin perm positive first q).layout.Site → Prop) :
    testedWidth (Sum.elim (fun _ : p.layout.Site => 0)
      (fun z : Σ _ : A, TemplateSite e => wordCount e first z.2)) test ≤
      (∑ v, wordCount e first v) * localRecords (output e p bin perm positive first q).layout
        false prior payload test :=
  static_tile_le e p bin perm positive first q (wordCount e first) false prior payload test

end Packing.BankCharges

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankSiteProof
section
/-! # Unique staging of the physical origin and terminal packets

The cell checker reads an arbitrary owning-cell assignment. The whole-cable
ties and padding records determine the auxiliary slab on every allocated bit.
The profile record on that slab then tests the actual selector and feeder data.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket

open BankCircuit Crossing.Profile Crossing.Profile.Cell CellSparse
open scoped Classical

variable {R : Type*} [Fintype R] (L : BankLayout R)

/-- Agreement with the padded physical assignment throughout the allocated slab. -/
def Stages (localBank : ℕ → Bool) (data : L.Data) : Prop :=
  ∀ k : Fin (Fintype.card R * L.stride), localBank k.val = paddedBank L data k.val

/-- All occupied lanes together with the suffix records specify exactly one slab. -/
theorem stages_iff (localBank : ℕ → Bool) (data : L.Data) (boxes : List (List Factor)) :
    Stages L localBank data ↔
      (∀ r, (padding L r).Valid boxes localBank) ∧
        ∀ r (i : Fin (L.copies r)) (k : Fin (L.lanes r)), localBank ((L.port r).atBit i k) = data r i k := by
  constructor
  · intro h
    constructor
    · intro r
      rw [padding_valid]
      intro k hlo hk
      have hidx := (finProdFinEquiv (Fintype.equivFin R r, (⟨k,hk⟩ : Fin L.stride))).isLt
      have hbound : address L r k < Fintype.card R * L.stride := by
        simpa [address, Nat.mul_comm, Nat.add_comm] using hidx
      exact (h ⟨_,hbound⟩).trans ((padding_valid L r boxes _).mp (padded_valid L data boxes r) k hlo hk)
    · intro r i k
      exact (h ⟨_,L.atBit_lt r i k⟩).trans (padded_read L data r i k)
  · rintro ⟨hp,ha⟩ k
    exact padded_unique L data boxes localBank hp ha k.isLt

private theorem rows_iff {T : Type*} [Fintype T] (f : T → Record) (P : Record → Prop) :
    (∀ z ∈ allRows f, P z) ↔ ∀ t, P (f t) := by
  simp only [allRows,List.forall_mem_ofFn_iff]
  constructor
  · intro h t
    simpa using h (Fintype.equivFin T t)
  · exact fun h i => h _

variable {D A : ℕ} (b j : ℕ) (p : Fin A → ℕ) (x : SiteInput D A → ℕ)
variable (hx : localHeader x = headerWord b (fun i => i.elim j p))
variable (boxes : List (List Factor)) (bank : ℕ → Bool)

include hx in
/-- On any assignment of the owning cell, the emitted origin tape checks the
physical origin predicate and fixes every bit of its reserved slab. -/
theorem origin_accept_iff (first : Fin D × Bool) :
    let L := originLayout (Fin D × Bool) j A
    let phys := fun u => physicalPort b x (.inl u)
    let s := fun u => selector (A := A) (j := j) bank (phys u)
    (∀ z ∈ (origin (A := A) b first).map (RecordCode.read x), z.Valid boxes bank) ↔
      Stages L (fun t => bank (x none+t)) (fun u i k => bank ((phys u).atBit i k)) ∧ originTest first p s := by
  intro L phys s
  let g := fun t => bank (x none+t)
  let data : L.Data := fun u i k => bank ((phys u).atBit i k)
  have hbind (u : Fin D × Bool) : bind b x none (.inl u) = tie L (x none) phys u := by
    unfold bind
    rw [hx,origin_port]
    rfl
  have hports : (fun u => readPort b (headerWord b (fun i => i.elim j p)) (.inl u)) = L.port :=
    funext (origin_port b j p)
  rw [origin_read,List.forall_mem_append,List.forall_mem_map,rows_iff,hx]
  simp only [Record.valid_shift,hbind,tie_valid,originList,List.forall_mem_append,rows_iff,
    origin_padding,hports]
  change ((∀ z ∈ originRecords j p first L.port,z.Valid boxes g) ∧
    (∀ u, (padding L u).Valid boxes g)) ∧
    (∀ u (i : Fin (L.copies u)) (k : Fin (L.lanes u)), g ((L.port u).atBit i k) = data u i k) ↔ _
  rw [origin_records_iff,stages_iff L g data boxes]
  have hs (h : ∀ u (i : Fin (L.copies u)) (k : Fin (L.lanes u)), g ((L.port u).atBit i k) = data u i k) :
      (fun u => selector (A := A) (j := j) g (L.port u)) = s := by
    funext u i k
    exact congrArg finTwoEquiv.symm (h u i k)
  constructor
  · rintro ⟨⟨ht,hp⟩,ha⟩
    exact ⟨⟨hp,ha⟩,hs ha ▸ ht⟩
  · rintro ⟨⟨hp,ha⟩,ht⟩
    exact ⟨⟨(hs ha).symm ▸ ht,hp⟩,ha⟩


private abbrev TerminalRow (A : ℕ) := Unit ⊕ Unit ⊕ Fin A
private abbrev spoke {A : ℕ} : TerminalRow A := .inl ()
private abbrev input {A : ℕ} : TerminalRow A := .inr (.inl ())
private abbrev feeder {A : ℕ} (a : Fin A) : TerminalRow A := .inr (.inr a)

/-- Block coordinates of an original terminal bit agree with its consecutive linear address. -/
theorem input_address (i : Fin j) (k : Fin b) :
    let o := (terminalLayout j b p).port (.inr (.inl ()))
    o.atBit i k = o.atBit 0 (finProdFinEquiv (i,k)).val := by
  simp [BankLayout.port,Port.atBit,terminalLayout,Nat.mul_comm,Nat.add_comm,Nat.add_assoc]

private theorem terminal_reads (g : ℕ → Bool) (phys : TerminalRow A → Port) (orig : Fin (j*b) → Bool) :
    let L := terminalLayout j b p
    let s := selector (A := A) (j := j) bank (phys spoke)
    let f := feeders (b := b) p bank (fun a => phys (feeder a))
    (∀ r (i : Fin (L.copies r)) (k : Fin (L.lanes r)),
      g ((L.port r).atBit i k) = terminalData p s f orig r i k) ↔
      ((∀ (i : Fin j) (k : Fin (Nat.clog 2 A)), g ((L.port spoke).atBit i k) = bank ((phys spoke).atBit i k)) ∧
        ∀ a (i : Fin (p a)) (k : Fin b), g ((L.port (feeder a)).atBit i k) = bank ((phys (feeder a)).atBit i k)) ∧
      ∀ k : Fin (j*b), g ((L.port input).atBit 0 k.val) = orig k := by
  intro L s f
  constructor
  · intro h
    refine ⟨⟨fun i k => ?_,fun a i k => h (feeder a) i k⟩,fun z => ?_⟩
    · simpa [terminalData,spoke,s,selector] using h spoke i k
    · obtain ⟨⟨i,k⟩,rfl⟩ := finProdFinEquiv.surjective z
      rw [← input_address b j p i k]
      exact h input i k
  · rintro ⟨⟨hs,hf⟩,ho⟩ (⟨⟩ | ⟨⟩ | a) i k
    · simpa [terminalData,s,selector] using hs i k
    · exact (congrArg g (input_address b j p i k)).trans (ho _)
    · exact hf a i k

include hx in
/-- The terminal's packet ties the selector and all feeder cables. Once its clipped
hook rows supply the gathered input, its checks fix the entire slab and test the
order-preserving physical feeder routing. -/
theorem terminal_accept_iff (hp : ∑ a, p a = j) (orig : Fin (j*b) → Bool) :
    let L := terminalLayout j b p
    let phys := fun r => physicalPort b x (.inr r)
    let s := selector (A := A) (j := j) bank (phys (.inl ()))
    let f := feeders (b := b) p bank (fun a => phys (.inr (.inr a)))
    ((∀ z ∈ (terminal (D := D) (A := A) b).map (RecordCode.read x), z.Valid boxes bank) ∧
      ∀ k : Fin (j*b), bank (((L.port (.inr (.inl ()))).shift (x none)).atBit 0 k.val) = orig k) ↔
      Stages L (fun t => bank (x none+t)) (terminalData p s f orig) ∧ terminalTest p s f orig := by
  intro L phys s f
  let g := fun t => bank (x none+t)
  let data := terminalData p s f orig
  have hbS : bind b x none (.inr spoke) = tie L (x none) phys spoke := by
    unfold bind
    rw [hx,terminal_port b j p hp]
    rfl
  have hbF (a : Fin A) : bind b x (some a) (.inr (feeder a)) = tie L (x none) phys (feeder a) := by
    unfold bind
    rw [hx,terminal_port b j p hp]
    rfl
  rw [terminal_read,List.forall_mem_append,List.forall_mem_map,hx]
  simp only [List.forall_mem_cons,List.forall_mem_ofFn_iff,Record.valid_shift,terminalList,rows_iff,
    terminal_port b j p hp,terminal_padding b j p hp,hbS,hbF,tie_valid,Port.atBit_shift]
  change (((profileValid g j (L.port spoke) (Nat.clog 2 A) (List.ofFn p)
      (routes A b (L.port input) (fun a => L.port (feeder a))) ∧
    (∀ r, (padding L r).Valid boxes g)) ∧
      (∀ (i : Fin j) (k : Fin (Nat.clog 2 A)), g ((L.port spoke).atBit i k) = bank ((phys spoke).atBit i k)) ∧
        ∀ a (i : Fin (p a)) (k : Fin b), g ((L.port (feeder a)).atBit i k) = bank ((phys (feeder a)).atBit i k)) ∧
    (∀ k : Fin (j*b), g ((L.port input).atBit 0 k.val) = orig k)) ↔ _
  rw [terminal_record_iff,stages_iff L g data boxes]
  have hparts := terminal_reads b j p bank g phys orig
  have replace (h : ∀ r (i : Fin (L.copies r)) (k : Fin (L.lanes r)), g ((L.port r).atBit i k) = data r i k) :
      (terminalTest p (selector g (L.port spoke)) (feeders p g (fun a => L.port (feeder a)))
          (external (j := j) (b := b) g (L.port input))) ↔ terminalTest p s f orig := by
    have hs : selector (A := A) (j := j) g (L.port spoke) = s := by
      funext i k
      exact (congrArg finTwoEquiv.symm (h spoke i k)).trans (finTwoEquiv.symm_apply_apply _)
    have hf : feeders (b := b) p g (fun a => L.port (feeder a)) = f := by
      funext a i k
      exact h (feeder a) i k
    have ho : external (j := j) (b := b) g (L.port input) = orig := by
      apply blocks.injective
      funext i k
      rw [external,Equiv.apply_symm_apply]
      exact h input i k
    rw [hs,hf,ho]
  constructor
  · rintro ⟨⟨⟨ht,hp'⟩,hbind⟩,ho⟩
    have ha := hparts.mpr ⟨hbind,ho⟩
    exact ⟨⟨hp',ha⟩,(replace ha).mp ht⟩
  · rintro ⟨⟨hp',ha⟩,ht⟩
    have hh := hparts.mp ha
    exact ⟨⟨⟨(replace ha).mpr ht,hp'⟩,hh.1⟩,hh.2⟩

end Packing.BankPacket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedPaidBoxWordLimit
section
/-! # A fixed public word bound for each paid box of a crossing identity -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.BoxRoster

open Crossing CellSparse CellPacketGeometry
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Maximum encoded length of a single known paid box. One word counts its
factor and the next three describe the truth table before its lanes and entries. -/
noncomputable def paidWordLimit : ℕ :=
  Finset.univ.sup fun a : Fin e.count => Finset.univ.sup fun v : (e.net a).Site =>
    (3 + PaidBox.arity e a v + 2^PaidBox.arity e a v) + 1

/-- The complete public one-copy factor stream obeys the fixed identity's
word bound for every numbering of its scalar table entries. -/
theorem paidBoxWords_le {Orig : Type} (number : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site) :
    (SiteWords.boxWords (Orig := Orig) [Sum.inl [PaidBox.tableFactor e number a v]]).length ≤ paidWordLimit e := by
  simp only [SiteWords.boxWords,List.map_cons,List.map_nil,Packet.Source.boxPart,List.flatMap_cons,
    Packet.Source.Part.publicBuffer,List.flatMap_nil,List.append_nil,Packet.fieldList,List.length_cons,
    BankCharges.factor_length]
  exact (Finset.le_sup (s := Finset.univ)
    (f := fun z : (e.net a).Site => (3 + PaidBox.arity e a z + 2^PaidBox.arity e a z) + 1)
    (Finset.mem_univ v)).trans (Finset.le_sup (s := Finset.univ)
      (f := fun b : Fin e.count => Finset.univ.sup fun z : (e.net b).Site =>
        (3 + PaidBox.arity e b z + 2^PaidBox.arity e b z) + 1) (Finset.mem_univ a))

end Packing.Inherited.BoxRoster

end BorderVNP
end Computability
end OAI
end
