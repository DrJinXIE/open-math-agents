-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.BorderVNP.PackedCellAddressCost
import OAI.Fused.B0330x0
import OAI.Fused.B0290
import OAI.Fused.B0240
import OAI.Fused.B0324
import OAI.Fused.B0301x0
import OAI.Fused.B0107x0
import OAI.Fused.B0252x2
import OAI.Fused.B0251x0
import OAI.Fused.B0107x1
import OAI.Fused.B0270x1
import OAI.Fused.B0242
import OAI.Fused.B0300x0
import OAI.Fused.B0330x1b
import OAI.Fused.B0281x0
import OAI.Computability.BorderVNP.DiagonalExternalSewFields
import OAI.Fused.B0256
import OAI.Fused.B0264

-- SOURCE OAI.Computability.BorderVNP.PackedCableTriples
section
/-! # Exporting the three cable words for the cube chooser

The source and destination cells come from the batched lookup of the actual site
pointers. The last word is the compressed width. Empty and cell-internal cables
produce the canonical zero triple. Thus neither can add nodes to a cell's incidence
list, and surviving edges retain their stable physical edge order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Crossing CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open private eqWord eqWord_eval eqWord_size from OAI.Fused.B0289
open private extend extend_value extend_map from OAI.Fused.B0290
open scoped Classical

variable {s m n C d k w b : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

private abbrev Work (σ : Type*) (m n k : ℕ) := σ ⊕ (End m n × Fin k)
private def label (e : Fin m) (left : Bool) (j : Fin k) : Expr (Work σ m n k) :=
  .input (.inr (.inl (if left then .inl e else .inr e),j))
private def width (e : Fin m) (j : Fin w) : Expr (Work σ m n k) := .input (.inl (F.edgeWidth e j))

private def live (e : Fin m) : Expr (Work σ m n k) :=
  ((eqWord (label e true) (label e false)).not).and ((eqWord (width F e) (fun _ => .const false)).not)

private def pad {a b : ℕ} {ι : Type*} (h : a ≤ b) (xs : Fin a → Expr ι) : Fin b → Expr ι :=
  fun j => extend (.const false) xs (b-a) (Fin.cast (by omega) j)

private theorem pad_value {a b : ℕ} {ι : Type*} (h : a ≤ b) (xs : Fin a → Expr ι) (x : ι → Bool) :
    wordValue x (pad h xs) = wordValue x xs := by
  have castValue (v : ℕ) (eq : b = a+v) :
      wordValue x (fun j : Fin b => extend (.const false) xs v (Fin.cast eq j)) = wordValue x xs := by
    subst b
    have eq := extend_map (fun e : Expr ι => e.eval x) (.const false) xs v
    change value ((fun e : Expr ι => e.eval x) ∘ extend (.const false) xs v) = _
    rw [eq]
    exact extend_value _ _
  exact castValue (b-a) (by omega)

private theorem pad_size {a b : ℕ} {ι : Type*} (h : a ≤ b) (xs : Fin a → Expr ι)
    (hs : ∀ j, (xs j).size = 1) (j : Fin b) : (pad h xs j).size = 1 := by
  have eq := extend_map (fun e : Expr ι => e.size) (.const false) xs (b-a)
  have one : (fun e : Expr ι => e.size) ∘ xs = fun _ => 1 := funext hs
  rw [one] at eq
  have all (v : ℕ) (j : Fin (a+v)) : extend 1 (fun _ : Fin a => (1 : ℕ)) v j = 1 := by
    induction v with
    | zero => rfl
    | succ v ih => exact Fin.cases rfl ih j
  exact (congrFun eq _).trans (all ..)

private def column (hk : k ≤ b) (hw : w ≤ b) (i : Fin m) (c : Fin 3) : Fin b → Expr (Work σ m n k) :=
  if c = 0 then pad hk (label i true) else if c = 1 then pad hk (label i false) else pad hw (width F i)

private def masked (hk : k ≤ b) (hw : w ≤ b) (p : (Fin m × Fin 3) × Fin b) : Expr (Work σ m n k) :=
  (live F p.1.1).and (column F hk hw p.1.1 p.1.2 p.2)

/-- The exported rows form a contiguous, row-major array of triples. -/
noncomputable def frame (hk : k ≤ b) (hw : w ≤ b) : Frame σ (Fin (m*3) × Fin b) :=
  ((labels F).withInput.step (masked F hk hw)).select fun ij => (finProdFinEquiv.symm ij.1,ij.2)

/-- Word offset in the flat cable array. -/
def index (i : Fin m) (c : Fin 3) : Fin (m*3) := finProdFinEquiv (i,c)

/-- Cable word offset is three times the stable row plus its column. -/
theorem index_val (i : Fin m) (c : Fin 3) : (index i c).val = i.val*3+c.val := by
  change c.val+3*i.val = _
  omega

/-- Decode the numerical triple from the genuine physical cell lookup and width column. -/
noncomputable def row (x : σ → Bool) (i : Fin m) : Cube.LabelIndex.Cable :=
  let a := data F x
  let l := a.loc (.inl (.inl i))
  let r := a.loc (.inl (.inr i))
  if l = r ∨ a.edge i = 0 then ⟨0,0,0⟩ else ⟨l,r,a.edge i⟩

/-- Interpret each of the three output words in the native ABI. -/
def get (r : Cube.LabelIndex.Cable) (c : Fin 3) := if c=0 then r.src else if c=1 then r.dst else r.width

private theorem zero_value : ∀ a, value (fun _ : Fin a => false) = 0
  | 0 => rfl
  | a+1 => by simp [value,zero_value a]

/-- Every output word has the value specified by the original cable directory. -/
theorem frame_value (hk : k ≤ b) (hw : w ≤ b) (x : σ → Bool) (i : Fin m) (c : Fin 3) :
    value (fun j => (frame F hk hw).eval x (index i c,j)) = get (row F x i) c := by
  let y := (labels F).withInput.eval x
  let a := data F x
  have hl : wordValue y (label i true) = a.loc (.inl (.inl i)) := by
    simp [y,a,wordValue,label,StatementCircuit.Expr.eval,data]
  have hr : wordValue y (label i false) = a.loc (.inl (.inr i)) := by
    simp [y,a,wordValue,label,StatementCircuit.Expr.eval,data]
  have he : wordValue y (width F i) = a.edge i := by
    simp [y,a,wordValue,width,StatementCircuit.Expr.eval,data,Function.comp_def]
  have hz : wordValue y (fun _ : Fin w => .const false) = 0 := zero_value w
  have flag : (live F i).eval y = true ↔ ¬ (a.loc (.inl (.inl i)) = a.loc (.inl (.inr i)) ∨ a.edge i = 0) := by
    simp only [live,StatementCircuit.Expr.eval,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
      eqWord_eval,hl,hr,he,hz,not_or]
  simp only [frame,Frame.select_eval,index,Equiv.symm_apply_apply,Frame.step_eval,masked,
    StatementCircuit.Expr.eval]
  change value (fun j => (live F i).eval y && (column F hk hw i c j).eval y) = get (row F x i) c
  by_cases h : a.loc (.inl (.inl i)) = a.loc (.inl (.inr i)) ∨ a.edge i = 0
  · have hfalse := Bool.eq_false_iff.mpr (fun ht => flag.mp ht h)
    simp only [hfalse,Bool.false_and,zero_value]
    have rowEq : row F x i = ⟨0,0,0⟩ := ite_eq_left h
    simp [rowEq,get]
  · rw [show (live F i).eval y = true from flag.mpr h]
    have rowEq : row F x i = ⟨a.loc (.inl (.inl i)),a.loc (.inl (.inr i)),a.edge i⟩ := ite_eq_right h
    simp only [Bool.true_and,rowEq]
    change wordValue y (column F hk hw i c) = _
    fin_cases c <;> simp [column,get,pad_value,hl,hr,he]

/-- The export is linear in the number of sparse rows, times the word arithmetic
widths. The only nonlocal step is the shared batched endpoint lookup. -/
theorem frame_size (hk : k ≤ b) (hw : w ≤ b) :
    (frame F hk hw).size ≤ labelBound s m n d k + (m*3)*b*(30*k+30*w+11) := by
  have hs (i : Fin m) : (live F i).size ≤ 30*k+30*w+9 := by
    have a := eqWord_size (label (σ:=σ) (k:=k) (n:=n) i true) (label i false) (fun _ => le_rfl) (fun _ => le_rfl)
    have b := eqWord_size (width F i) (fun _ => .const false) (fun _ => le_rfl) (fun _ => le_rfl)
    simp only [live,StatementCircuit.Expr.size]; omega
  have bound (p : (Fin m × Fin 3) × Fin b) : (masked F hk hw p).size ≤ 30*k+30*w+11 := by
    have hcol : (column F hk hw p.1.1 p.1.2 p.2).size = 1 := by
      unfold column
      split <;> first | apply pad_size _ _ (fun _ => rfl) | (split <;> apply pad_size _ _ (fun _ => rfl))
    simp only [masked,StatementCircuit.Expr.size,hcol]
    have := hs p.1.1
    omega
  have hh := Frame.step_size_le (labels F).withInput (masked F hk hw) _ bound
  simp only [Frame.withInput_size,Fintype.card_prod,Fintype.card_fin] at hh
  exact hh.trans (Nat.add_le_add_right (labels_size F) _)

end Packing.CableTriples

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCablePhysical
section
/-! # Cable triples on the final adaptive network

Each surviving nonlocal cable uses the physical ordinal of its edge in the
public sparse layout. Every other slot is exactly the zero triple, including
same-cell edges and unoccupied ordinals. Cell numbers in these tables are the
public ordinals consumed by the native cube chooser.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Crossing CellAddressCircuit CellAddressPhysical Cube.LabelIndex Function
open private srcKey dstKey from OAI.Fused.B0330x0
open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}

/-- The embedding keeps each surviving cable in the original physical edge order. -/
def wireOrd : N.CrossingEdge cell ↪ Fin m := (Embedding.subtype _).trans edgeID

/-- All three words for an occupied sparse slot on the actual network. -/
theorem row_edge (h : Represents N cell aux siteID edgeID portID F x)
    (code : ∀ c, (F.cells c).val = c.val) (e : N.Edge) :
    row F x (edgeID e) = if cell (N.src e) = cell (N.dst e) ∨ N.width e = 0 then ⟨0,0,0⟩
      else ⟨(cell (N.src e)).val,(cell (N.dst e)).val,N.width e⟩ := by
  have he : (data F x).edge (edgeID e) = N.width e := h.edge e
  simp only [row,srcKey N cell aux siteID edgeID portID F h,dstKey N cell aux siteID edgeID portID F h,
    he,code,Fin.val_inj]

/-- A positive-width crossing row supplies the true endpoints and compressed width. -/
theorem row_crossing (h : Represents N cell aux siteID edgeID portID F x)
    (code : ∀ c, (F.cells c).val = c.val) (e : N.CrossingEdge cell) :
    row F x (wireOrd N cell edgeID e) = if N.width e.val = 0 then ⟨0,0,0⟩
      else ⟨(cell (N.src e.val)).val,(cell (N.dst e.val)).val,N.width e.val⟩ := by
  simpa only [wireOrd,Embedding.trans_apply,Embedding.subtype_apply,e.property,false_or] using
    row_edge N cell aux siteID edgeID portID F h code e.val

/-- Vacant slots have zero width irrespective of the unresolved site pointer. -/
theorem row_hole (h : Represents N cell aux siteID edgeID portID F x)
    (i : Fin m) (hi : i ∉ Set.range edgeID) : row F x i = ⟨0,0,0⟩ := by
  exact ite_eq_left (Or.inr (h.edgeHole i hi))

/-- Every slot outside the crossing-edge embedding has three zero words. -/
theorem row_unused (h : Represents N cell aux siteID edgeID portID F x)
    (code : ∀ c, (F.cells c).val = c.val) (i : Fin m) (hi : i ∉ Set.range (wireOrd N cell edgeID)) :
    row F x i = ⟨0,0,0⟩ := by
  by_cases occupied : i ∈ Set.range edgeID
  · obtain ⟨e,rfl⟩ := occupied
    have same : cell (N.src e) = cell (N.dst e) := by
      by_contra ne
      exact hi ⟨⟨e,ne⟩,rfl⟩
    rw [row_edge N cell aux siteID edgeID portID F h code,ite_eq_left (Or.inl same)]
  · exact row_hole N cell aux siteID edgeID portID F h i occupied

/-- Every sparse cable row names legal cells, including the zero sentinel. -/
theorem row_endpoints (h : Represents N cell aux siteID edgeID portID F x)
    (code : ∀ c, (F.cells c).val = c.val) (pos : 0 < C) (i : Fin m) :
    (row F x i).src < C ∧ (row F x i).dst < C := by
  by_cases occupied : i ∈ Set.range edgeID
  · obtain ⟨e,rfl⟩ := occupied
    rw [row_edge N cell aux siteID edgeID portID F h code]
    split
    · exact ⟨pos,pos⟩
    · exact ⟨(cell _).isLt,(cell _).isLt⟩
  · rw [row_hole N cell aux siteID edgeID portID F h i occupied]
    exact ⟨pos,pos⟩

end Packing.CableTriples

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCableColumns
section
/-! # Native public cable and delivery columns

Geometry emits three consecutive words per sparse cable. The subsequent
compacting writer installs seven consecutive words per nonempty delivery.
The cable array survives the disjoint delivery stores.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Cube.LabelIndex CellAddressCircuit ParseBatchSort RoutingISA VPVNP.BurstRAM DiagonalResidueRAM

variable {s m n C d k w b W : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- Decoding the native geometry outputs yields the same triple as the endpoint lookup. -/
theorem cableAt_outputs (hk : k ≤ b) (hw : w ≤ b) (outFit : b ≤ W) (x : σ → Bool)
    (l : Cube.LabelIndex.Layout) (mz : Memory W)
    (outputs : ∀ a : Fin (m*3), mz (l.cables+a.val) = word W (value fun j => (frame F hk hw).eval x (a,j)))
    (i : Fin m) : cableAt l (readings mz) i = row F x i := by
  have col (c : Fin 3) : readings mz (l.cables+i.val*3+c.val) = get (row F x i) c := by
    have raw := outputs (index i c)
    rw [index_val,frame_value] at raw
    have hfit := (value_lt (fun j => (frame F hk hw).eval x (index i c,j))).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) outFit)
    rw [frame_value] at hfit
    change (mz (l.cables+i.val*3+c.val)).val = _
    rw [← Nat.add_assoc] at raw
    exact (congrArg Fin.val raw).trans (word_val _ _ hfit)
  have a := col 0
  have b := col 1
  have c := col 2
  cases r : row F x i with
  | mk v u t =>
    rw [r] at a b c
    change Cube.LabelIndex.Cable.mk _ _ _ = _
    congr 1

/-- The complete geometry output is unchanged at an address outside the compact data writes. -/
theorem published_outside (mz : Memory W) (head base : ℕ) (rows : List Directory.Row)
    (a : ℕ) (different : a ≠ head+9) (outside : a < base ∨ base+7*rows.length ≤ a) :
    Directory.ISA.publish mz head base rows a = mz a := by
  rw [Directory.ISA.publish,Function.update_of_ne different,Directory.ISA.putWords_outside]
  simpa only [Directory.ISA.encodeRows_length] using outside

/-- Cable columns are immutable during publication of the separate delivery directory. -/
theorem cableAt_publish (mz : Memory W) (head : ℕ) (l : Cube.LabelIndex.Layout) (rows : List Directory.Row)
    (header : head+9 < l.cables)
    (separate : l.cables+l.cableCount*3 ≤ l.deliveries ∨ l.deliveries+7*rows.length ≤ l.cables)
    (i : Fin l.cableCount) :
    cableAt l (readings (Directory.ISA.publish mz head l.deliveries rows)) i = cableAt l (readings mz) i := by
  have col (j : Fin 3) : Directory.ISA.publish mz head l.deliveries rows (l.cables+i.val*3+j.val) =
      mz (l.cables+i.val*3+j.val) := by
    have := i.isLt
    have := j.isLt
    exact published_outside mz head l.deliveries rows _ (by omega) (by omega)
  change Cube.LabelIndex.Cable.mk _ _ _ = Cube.LabelIndex.Cable.mk _ _ _
  have hs := congrArg Fin.val (col 0)
  have hd := congrArg Fin.val (col 1)
  have hw := congrArg Fin.val (col 2)
  congr 1

/-- The chooser reads exactly the receiving cell and width of each nonempty delivery. -/
theorem deliveryAt_publish (mz : Memory W) (head : ℕ) (l : Cube.LabelIndex.Layout) (rows : List Directory.Row)
    (before : head+9 < l.deliveries) (i : Fin rows.length) (fits : ∀ a ∈ rows[i.val].words, a < 2^W) :
    deliveryAt l (readings (Directory.ISA.publish mz head l.deliveries rows)) i =
      (rows[i.val].cell,rows[i.val].width) :=
  congrArg (fun r : Directory.Row => (r.cell,r.width)) (Transmission.DataWriter.demandAt_published mz head l.deliveries rows before i fits)

/-- For a nonempty data row, its destination lies in the finite cell table because
a real lane recovers a private description or an original team/site key. -/
theorem delivery_cell_lt (D : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (bound : D.DestinationBounds)
    (legal : ∀ key, (D.keyPlacement pp lp key).1 < C) (i : Fin (D.directory pp lp).length) :
    (D.directory pp lp)[i.val].cell < C := by
  have pos : 0 < (D.directory pp lp)[i.val].width := ((D.mem_directory_iff pp lp _).mp
    (List.getElem_mem i.isLt)).choose_spec.2.2
  let bit : D.PopulatedBit pp lp := ⟨i,⟨0,pos⟩⟩
  let raw := D.rawBit pp lp bit
  have eq := (D.destinationKey_placement pp lp bound raw).1
  have actual := congrArg Directory.Row.cell (D.populatedRow pp lp i)
  exact (actual.trans eq) ▸ legal _

end Packing.CableTriples

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelProducerVolumes
section
/-! # Exact traffic volumes of the sparse cable and delivery producers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Crossing CellAddressCircuit CellAddressPhysical Cube.LabelIndex
open scoped BigOperators Classical

/-- Even the *raw* width sum of all reserved slots counts only physical cables
between distinct final cells. Holes and absorbed rows have actual width word zero. -/
theorem raw_width_sum {D s m n C d k w : ℕ} {P : Type*} {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}
    (h : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val) :
    (∑ i, (row F x i).width) = ∑ e : N.CrossingEdge cell, N.width e.val := by
  let E := wireOrd N cell edgeID
  symm
  apply Fintype.sum_of_injective E E.injective
  · intro i hi
    rw [row_unused N cell aux siteID edgeID portID F h code i hi]
  · intro e
    rw [row_crossing N cell aux siteID edgeID portID F h code e]
    split <;> simp_all

end Packing.CableTriples

namespace Packing.Directory

open scoped BigOperators

/-- Every nonempty candidate is sourced at an actual team. In the private region
this follows from intersection with the allocated concatenation of processor tails. -/
theorem Layout.populated_team (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (hp : 0 < d.processors) (hf : 0 < d.fields)
    (fits : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    {r : Row} (mem : r ∈ d.directory pp lp) : r.team < d.teams := by
  obtain ⟨i,hi,rfl,positive⟩ := (d.mem_directory_iff pp lp r).mp mem
  by_cases priv : i < 2*d.entries
  · simp only [Layout.row,ite_eq_left priv] at positive ⊢
    let j := i/2
    let tail := d.literal/2
    let start := j*d.description
    let k := i%2
    let p := slice start d.description tail k
    change 0 < p.2 at positive
    have hit := (mem_slice_iff start d.description tail k p.1).mp
      ⟨le_rfl,Nat.lt_add_of_pos_right positive⟩
    change _ ∧ p.1 < start+d.description ∧ _ ≤ p.1 ∧ _ at hit
    have a : j < d.entries := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)
    have h := (Nat.mul_le_mul_right d.description a).trans fits
    have upto : start+d.description ≤ d.teams*d.processors*tail := by
      simpa only [start,tail,Nat.succ_mul] using h
    have mul : (start/tail+k)*tail < (d.teams*d.processors)*tail := hit.2.2.1.trans_lt (hit.2.1.trans_le upto)
    exact (Nat.div_lt_iff_lt_mul hp).mpr (Nat.lt_of_mul_lt_mul_right mul)
  · simp only [Layout.row,ite_eq_right priv,Layout.liveRow]
    let pieces := d.literal/d.block+2
    have pos : 0 < pieces := Nat.zero_lt_succ _
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    apply (Nat.div_lt_iff_lt_mul hf).mpr
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    unfold candidates at hi
    dsimp [pieces]
    omega

private theorem list_get_sum {α : Type*} (xs : List α) (f : α → ℕ) :
    (xs.map f).sum = ∑ i, f (xs.get i) := by
  conv_lhs => rw [← List.ofFn_get xs,List.map_ofFn,List.sum_ofFn]
  rfl

/-- All delivered widths, summed across both optional fields and every compact
row, are bounded by the manuscript's total source volume. -/
theorem Layout.populated_width (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (hp : 0 < d.processors) (hf : 0 < d.fields) (hb : 0 < d.block)
    (fits : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2)) :
    ((d.directory pp lp).map Row.width).sum ≤ d.teams*((d.fields+1)*(d.processors*d.literal)) := by
  let rows := d.directory pp lp
  have splitRow (i : Fin rows.length) :
      (∑ t : Fin d.teams, if (rows.get i).team = t.val then (rows.get i).width else 0) = (rows.get i).width := by
    let t : Fin d.teams := ⟨(rows.get i).team,d.populated_team pp lp hp hf fits (List.get_mem ..)⟩
    change (∑ u : Fin d.teams, if t.val = u.val then (rows.get i).width else 0) = _
    simp only [Fin.val_inj,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have team (t : Fin d.teams) :
      (∑ i : Fin rows.length, if (rows.get i).team = t.val then (rows.get i).width else 0) ≤
        (d.fields+1)*(d.processors*d.literal) := by
    simpa only [list_get_sum] using d.populated_outgoing pp lp t.val hp hf hb
  rw [list_get_sum]
  change (∑ i : Fin rows.length, (rows.get i).width) ≤ _
  calc
    _ = ∑ i : Fin rows.length, ∑ t : Fin d.teams, if (rows.get i).team = t.val then (rows.get i).width else 0 :=
      Finset.sum_congr rfl (fun i _ => (splitRow i).symm)
    _ = _ := Finset.sum_comm
    _ ≤ ∑ _t : Fin d.teams, (d.fields+1)*(d.processors*d.literal) := Finset.sum_le_sum (fun t _ => team t)
    _ = _ := by simp

end Packing.Directory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCableMeans
section
/-! # Packing labels computed from the produced native arrays

The router's complete traffic array consists of one original edge ordinal per
sparse cable and exactly the positive delivery intervals. Native publication
preserves the geometry words. Hence the chooser on the resulting memory uses
the directed cable and data loads of the actual final network.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Crossing BorderVNP.Cube Cube.Physical Cube.LabelIndex CellAddressCircuit CellAddressPhysical
open ParseBatchSort RoutingISA VPVNP.BurstRAM DiagonalResidueRAM Function

variable {D s n d k w b W : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (l : LabelIndex.Layout) (cell : N.Site → Fin l.cells) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin l.cableCount) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s l.cableCount n l.cells d k w σ) {x : σ → Bool}

/-- For the real geometry and compact directory outputs, the native sparse arrays
supply legal endpoints and the exact row placement for the physical chooser. -/
theorem published_placement (hk : k ≤ b) (hw : w ≤ b) (wordFit : b ≤ W)
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (cells : 0 < l.cells) (mz : Memory W) (head : ℕ)
    (geom : ∀ i : Fin (l.cableCount*3), mz (l.cables+i.val) = word W (value fun j => (frame F hk hw).eval x (i,j)))
    (dir : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (bound : dir.DestinationBounds)
    (legal : ∀ key, (dir.keyPlacement pp lp key).1 < l.cells) (count : (dir.directory pp lp).length = l.deliveryCount)
    (header : head+9 < l.cables) (before : head+9 < l.deliveries)
    (separate : l.cables+l.cableCount*3 ≤ l.deliveries ∨ l.deliveries+7*l.deliveryCount ≤ l.cables)
    (fits : ∀ i : Fin (dir.directory pp lp).length, ∀ a ∈ (dir.directory pp lp)[i.val].words, a < 2^W) :
    let rows := dir.directory pp lp
    let mem := readings (Directory.ISA.publish mz head l.deliveries rows)
    let recv (i : Fin rows.length) := (⟨rows[i.val].cell,delivery_cell_lt dir pp lp bound legal i⟩ : Fin l.cells)
    let size (i : Fin rows.length) := rows[i.val].width
    ∃ ep : Endpoints l mem,
      MeanChoice.RowPlacement (networkRows N cell recv size) (fromTables l mem ep) (Equiv.refl _)
        ((wireOrd N cell edgeID).sumMap (finCongr count).toEmbedding) := by
  intro rows mem recv size
  have hc (i : Fin l.cableCount) : cableAt l mem i = row F x i :=
    (cableAt_publish mz head l rows header (by simpa only [rows,count] using separate) i).trans
      (cableAt_outputs F hk hw wordFit x l mz geom i)
  have hd (i : Fin rows.length) : deliveryAt l mem i = (rows[i.val].cell,rows[i.val].width) :=
    deliveryAt_publish mz head l rows before i (fits i)
  have ep : Endpoints l mem := by
    constructor
    · intro i hi
      rw [hc ⟨i,hi⟩]
      exact row_endpoints N cell aux siteID edgeID portID F net code cells _
    · intro i hi
      let j : Fin rows.length := ⟨i,by simpa only [rows,count] using hi⟩
      rw [hd j]
      exact delivery_cell_lt dir pp lp bound legal j
  refine ⟨ep,placement_of_columns N cell recv size l mem ep (Equiv.refl _) (wireOrd N cell edgeID)
    (finCongr count).toEmbedding ?_ ?_ ?_ ?_⟩
  · intro e
    dsimp only
    rw [hc,row_crossing N cell aux siteID edgeID portID F net code]
    split
    · exact Or.inr ⟨rfl,by assumption⟩
    · exact Or.inl ⟨rfl,rfl,rfl⟩
  · intro i
    exact Or.inl ⟨congrArg Prod.fst (hd i),congrArg Prod.snd (hd i)⟩
  · intro i hi
    rw [hc,row_unused N cell aux siteID edgeID portID F net code i hi]
    rfl
  · intro i hi
    exact (hi ((finCongr count).surjective i)).elim

end Packing.CableTriples

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeGroupDirectoryVolume
section
/-! # Incoming width in the published seven-word delivery directory

The group-weight pass reads the width at offset six in each compact row. These
widths account for the private tail and up to two live literal fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Cube.LabelIndex RoutingISA VPVNP.BurstRAM
open scoped BigOperators

/-- Summing the actual width column over the published row count recovers the
total width of the compact list. -/
theorem published_deliveryWidth_eq {W : ℕ} (l : Cube.LabelIndex.Layout) (m : Memory W)
    (rows : List Directory.Row) (head : ℕ) (count : l.deliveryCount = rows.length)
    (before : head + 9 < l.deliveries)
    (fits : ∀ i : Fin rows.length, ∀ a ∈ rows[i.val].words, a < 2 ^ W) :
    let pub := Directory.ISA.publish m head l.deliveries rows
    (∑ j : Fin l.deliveryCount, (deliveryAt l (readings pub) j.val).2) =
      (rows.map Directory.Row.width).sum := by
  intro pub
  rw [count]
  have datum (i : Fin rows.length) : (deliveryAt l (readings pub) i.val).2 = (rows.get i).width :=
    congrArg Prod.snd (deliveryAt_publish m head l rows before i (fits i))
  simp only [datum]
  conv_rhs => rw [← List.ofFn_get rows, List.map_ofFn, List.sum_ofFn]
  rfl

/-- All incoming deliveries in the seven-word directory fit three literal
fields per processor when the live-field count is at most two. -/
theorem published_deliveryWidth_le {W : ℕ} (l : Cube.LabelIndex.Layout) (m : Memory W)
    (src : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (head : ℕ)
    (hp : 0 < src.processors) (hf : 0 < src.fields) (hb : 0 < src.block) (fields : src.fields ≤ 2)
    (tails : src.entries * src.description ≤ src.teams * src.processors * (src.literal / 2))
    (count : l.deliveryCount = (src.directory pp lp).length) (before : head + 9 < l.deliveries)
    (fits : ∀ i : Fin (src.directory pp lp).length,
      ∀ a ∈ (src.directory pp lp)[i.val].words, a < 2 ^ W) :
    let pub := Directory.ISA.publish m head l.deliveries (src.directory pp lp)
    (∑ j : Fin l.deliveryCount, (deliveryAt l (readings pub) j.val).2) ≤
      3 * src.teams * src.processors * src.literal := by
  intro pub
  calc
    _ = _ := published_deliveryWidth_eq l m (src.directory pp lp) head count before fits
    _ ≤ src.teams * ((src.fields + 1) * (src.processors * src.literal)) :=
      src.populated_width pp lp hp hf hb tails
    _ ≤ src.teams * (3 * (src.processors * src.literal)) := by
      gcongr
      omega
    _ = _ := by ring

end Packing.CableTriples

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDirectoryRowFields
section
/-! # Word range of the seven fields of every populated delivery row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- The fitted ends of the source arrays and the occupied receiving intervals
bound every word actually emitted in the compact directory. -/
theorem Layout.populated_words_fit_of_slabs (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (bounds : d.DestinationBounds) (fields : 0 < d.fields)
    (tails : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    {W : ℕ} (teamsFit : d.teams ≤ 2^W) (procFit : d.processors ≤ 2^W)
    (fieldFit : d.fields ≤ 2^W) (literalFit : d.literal < 2^W)
    (cellFit : ∀ key, (d.keyPlacement pp lp key).1 < 2^W)
    (endFit : ∀ key, (d.keyPlacement pp lp key).2 + d.keyWidth key ≤ 2^W)
    (i : Fin (d.directory pp lp).length) :
    ∀ a ∈ (d.directory pp lp)[i.val].words, a < 2^W := by
  let r := (d.directory pp lp)[i.val]
  have mem : r ∈ d.directory pp lp := List.getElem_mem i.isLt
  obtain ⟨j,hj,row,pos⟩ := (d.mem_directory_iff pp lp r).mp mem
  have team := (d.populated_team pp lp bounds.processors fields tails mem).trans_le teamsFit
  have ⟨proc,last⟩ := d.populated_source_bounds pp lp mem bounds.processors
    (e := r.width-1) (by omega)
  have procWord := proc.trans_le procFit
  have field : r.field < d.fields := by
    rw [← row]
    by_cases p : j < 2*d.entries
    · simpa only [Layout.row,p,ite_true,Layout.privateRow] using fields
    · simp only [Layout.row,p,ite_false,Layout.liveRow]
      exact Nat.mod_lt _ fields
  have fieldWord := field.trans_le fieldFit
  let b : d.CandidateBit pp lp := ⟨⟨j,hj⟩,⟨0,by change 0 < (d.row pp lp j).width; rwa [row]⟩⟩
  let x := d.destinationKey pp lp bounds b
  obtain ⟨hc,hs⟩ := d.destinationKey_placement pp lp bounds b
  change (d.row pp lp j).cell = (d.keyPlacement pp lp x.1).1 at hc
  change (d.row pp lp j).slot + 0 = (d.keyPlacement pp lp x.1).2 + x.2.val at hs
  rw [row] at hc hs
  have cellWord := hc ▸ cellFit x.1
  have slotWord := (Nat.add_lt_add_left x.2.isLt (d.keyPlacement pp lp x.1).2).trans_le (endFit x.1)
  change ∀ a ∈ r.words, a < 2^W
  intro a ha
  simp only [Row.words,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with h|h|h|h|h|h|h <;> omega

/-- The polynomial room used by the native candidate loop also bounds the compact
output words. Placement offsets are inspected only at true private and live entries. -/
private theorem polynomial_fit (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (bounds : d.DestinationBounds) (fields : 0 < d.fields)
    (tails : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    {W cells pb lb extent : ℕ} (cellsFit : cells ≤ 2^W)
    (legal : ∀ key, (d.keyPlacement pp lp key).1 < cells)
    (occupied : ∀ k, (d.keyPlacement pp lp k).2 ≤ extent)
    (room : ISA.wordBound (ISA.placementBound d pb lb extent) < 2^W)
    (i : Fin (d.directory pp lp).length) :
    ∀ a ∈ (d.directory pp lp)[i.val].words, a < 2^W := by
  let B := ISA.placementBound d pb lb extent
  have scalar : B < 2^W := by
    apply lt_of_le_of_lt _ room
    change B ≤ 32*(B+1)^4
    nlinarith [Nat.zero_le (B^4), Nat.zero_le (B^3), Nat.zero_le (B^2)]
  have teamsPos : 0 < d.teams := Nat.zero_lt_of_lt
    (d.populated_team pp lp bounds.processors fields tails (List.getElem_mem i.isLt))
  have tp : d.teams ≤ d.teams*d.processors :=
    Nat.le_mul_of_pos_right d.teams bounds.processors
  have pt : d.processors ≤ d.teams*d.processors :=
    Nat.le_mul_of_pos_left d.processors teamsPos
  have both : d.teams*d.processors ≤ d.teams*d.processors*d.fields :=
    Nat.le_mul_of_pos_right _ fields
  have allFields : d.fields ≤ d.teams*d.processors*d.fields :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos teamsPos bounds.processors)
  have pieces : d.teams*d.processors*d.fields ≤ d.candidates :=
    (Nat.le_mul_of_pos_right _ (show 0 < d.literal/d.block+2 from Nat.zero_lt_succ _)).trans (Nat.le_add_left ..)
  have candidates : d.candidates ≤ B := by dsimp [B,ISA.placementBound]; omega
  have literal : d.literal ≤ B := by dsimp [B,ISA.placementBound]; omega
  apply d.populated_words_fit_of_slabs pp lp bounds fields tails
    (tp.trans (both.trans (pieces.trans (candidates.trans scalar.le))))
    (pt.trans (both.trans (pieces.trans (candidates.trans scalar.le))))
    (allFields.trans (pieces.trans (candidates.trans scalar.le))) (literal.trans_lt scalar)
    (fun k => (legal k).trans_le cellsFit) _ i
  intro k
  apply le_trans _ scalar.le
  have offset := occupied k
  cases k <;> dsimp only [Layout.keyWidth] <;> dsimp only [B,ISA.placementBound] <;> omega

/-- The polynomial room used by the native candidate loop also bounds the compact
output words. Placement offsets are inspected only at true private and live entries. -/
theorem Layout.populated_words_fit (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (bounds : d.DestinationBounds) (fields : 0 < d.fields)
    (tails : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    {W cells pb lb extent : ℕ} (cellsFit : cells ≤ 2^W)
    (legal : ∀ key, (d.keyPlacement pp lp key).1 < cells)
    (privateRoom : ∀ j < d.entries, (pp j).2 ≤ extent)
    (liveRoom : ∀ a < d.teams*d.sites, (lp a).2 ≤ extent)
    (room : ISA.wordBound (ISA.placementBound d pb lb extent) < 2^W)
    (i : Fin (d.directory pp lp).length) :
    ∀ a ∈ (d.directory pp lp)[i.val].words, a < 2^W :=
  polynomial_fit d pp lp bounds fields tails cellsFit legal (fun key => by
    cases key with
    | inl j => exact privateRoom j.val j.isLt
    | inr pair =>
      obtain ⟨t,s⟩ := pair
      have lim := Nat.mul_le_mul_right d.sites t.isLt
      rw [Nat.succ_mul] at lim
      have hsite := s.isLt
      exact liveRoom (t.val*d.sites+s.val) (by omega)) room i

/-- In the physical bank image, both the row owner and its occupied offset follow
from the placement certificate and the actual per-cell size of the supplied data. -/
theorem BankPlacement.populated_words_fit {d : Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (place : BankPlacement d pp lp A cell id width)
    (bounds : d.DestinationBounds) (fields : 0 < d.fields)
    (tails : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    {W pb lb extent : ℕ} (cellsFit : cells ≤ 2^W)
    (size : ∀ c, DataSlabs.size cell width c ≤ extent)
    (room : ISA.wordBound (ISA.placementBound d pb lb extent) < 2^W)
    (i : Fin (d.directory pp lp).length) :
    ∀ a ∈ (d.directory pp lp)[i.val].words, a < 2^W :=
  polynomial_fit d pp lp bounds fields tails cellsFit
    (fun k => by rw [place.entry k]; exact (cell (place.key k)).isLt)
    (fun k => by
      rw [place.entry k]
      exact (Nat.le_add_right ..).trans ((DataSlabs.base_end_le cell id width (place.key k)).trans (size _)))
    room i

end Packing.Directory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelPublishedVolume
section
/-! # Reading the physical traffic volume after both sparse tables are published -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Crossing CellAddressCircuit CellAddressPhysical ParseBatchSort RoutingISA VPVNP.BurstRAM
open Cube.LabelIndex DiagonalResidueRAM
open scoped BigOperators Classical

/-- The three-word geometry output and the seven-word compact directory carry at
most the physical intercell wire volume plus the total delivery capacity. -/
theorem published_inputWidth {D s n C d k w b W : ℕ} (l : Cube.LabelIndex.Layout)
    {P : Type} {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin l.cableCount) (portID : P ↪ Fin n)
    {σ : Type*} [Fintype σ] (F : Fields s l.cableCount n C d k w σ) (x : σ → Bool)
    (physical : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (hk : k ≤ b) (hw : w ≤ b) (wide : b ≤ W) (m : Memory W)
    (outputs : ∀ a : Fin (l.cableCount*3), m (l.cables+a.val) =
      word W (value fun j => (frame F hk hw).eval x (a,j)))
    (src : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (head : ℕ)
    (hp : 0 < src.processors) (hf : 0 < src.fields) (hb : 0 < src.block)
    (tails : src.entries*src.description ≤ src.teams*src.processors*(src.literal/2))
    (count : l.deliveryCount = (src.directory pp lp).length) (before : head+9 < l.deliveries)
    (hframe : head+9 < l.cables)
    (separate : l.cables+l.cableCount*3 ≤ l.deliveries ∨ l.deliveries+7*l.deliveryCount ≤ l.cables)
    (fits : ∀ i : Fin (src.directory pp lp).length, ∀ a ∈ (src.directory pp lp)[i.val].words, a < 2^W) :
    let rows := src.directory pp lp
    let pub := Directory.ISA.publish m head l.deliveries rows
    inputWidth l (readings pub) ≤ Diagonal.ExternalSew.intercellWidth N cell +
      src.teams*((src.fields+1)*(src.processors*src.literal)) := by
  intro rows pub
  change l.deliveryCount = rows.length at count
  have cables (i : Fin l.cableCount) : cableAt l (readings pub) i = row F x i :=
    (cableAt_publish m head l rows hframe (by simpa only [← count] using separate) i).trans
      (cableAt_outputs F hk hw wide x l m outputs i)
  have sumc : sumWidth (Cube.LabelIndex.Cable.width ∘ cableAt l (readings pub)) l.cableCount =
      Diagonal.ExternalSew.intercellWidth N cell := by
    rw [sumWidth_eq_fin]
    simp only [Function.comp_apply,cables,raw_width_sum N cell aux siteID edgeID portID F physical code]
    unfold Diagonal.ExternalSew.intercellWidth Shortening.testedWidth
    apply Fintype.sum_of_injective (fun e : N.CrossingEdge cell => e.val) Subtype.val_injective
    · intro e he
      have h : ¬ cell (N.src e) ≠ cell (N.dst e) := fun hc => he ⟨⟨e,hc⟩,rfl⟩
      simp [h]
    · intro e
      simp [e.property]
  have datum (i : Fin rows.length) : (deliveryAt l (readings pub) i).2 = (rows.get i).width :=
    congrArg Prod.snd (deliveryAt_publish m head l rows before i (fits i))
  have sumd : sumWidth (Prod.snd ∘ deliveryAt l (readings pub)) l.deliveryCount = (rows.map Directory.Row.width).sum := by
    rw [count,sumWidth_eq_fin]
    change (∑ i : Fin rows.length, (deliveryAt l (readings pub) i).2) = _
    simp only [datum]
    conv_rhs => rw [← List.ofFn_get rows,List.map_ofFn,List.sum_ofFn]
    rfl
  unfold inputWidth
  rw [sumc,sumd]
  exact Nat.add_le_add_left (src.populated_width pp lp hp hf hb tails) _

end Packing.CableTriples

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentRowsPublishedStream
section
/-! # The public fragment scans consume the genuinely published seven-word rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM Packing Diagonal.ExternalSew.Fragments
open DiagonalResidueRAM (word_val)

/-- Reading all counted seven-word records after publication gives the original
chronological directory, including empty and unused rows. -/
theorem rows_from_published {w : ℕ} (old : Memory w) (head base : ℕ) (D : Directory.Layout)
    (pp lp : ℕ → ℕ × ℕ) (m : ℕ → ℕ) (original : readings old (head+8)=base) (apart : head+9<base)
    (room : (D.directory pp lp).length<2^w)
    (fit : ∀ i : Fin (D.directory pp lp).length, ∀ x ∈ (D.directory pp lp)[i.val].words, x<2^w) :
    let rows := D.directory pp lp
    let published := readings (Directory.ISA.publish old head base rows)
    let f := Layout.fromFrame head m
    m (head+8)=published (head+8) → m (head+9)=published (head+9) →
    (∀ a, base≤a → a<base+7*rows.length → m a=published a) →
    (List.range f.count).map (f.row m)=rows := by
  intro rows published f ptr count keep
  have samePtr := CableTriples.published_outside old head base rows (head+8) (by omega) (.inl (by omega))
  have baseEq : f.deliveries=base := ptr.trans ((congrArg Fin.val samePtr).trans original)
  have lenEq : f.count=rows.length := count.trans
    ((congrArg Fin.val (Directory.ISA.publish_read old head base rows apart).1).trans (word_val _ _ room))
  have demand (i : Fin rows.length) : f.row m i.val=rows[i.val] := by
    have atCol (k : ℕ) (hk : k<7) : m (base+7*i.val+k)=published (base+7*i.val+k) :=
      keep _ (by omega) (by have := i.isLt; omega)
    have first : m (base+7*i.val)=published (base+7*i.val) := atCol 0 (by decide)
    change Transmission.DataWriter.demandAt m (f.deliveries+7*i.val)=_
    rw [baseEq]
    have same : Transmission.DataWriter.demandAt m (base+7*i.val)=
        Transmission.DataWriter.demandAt published (base+7*i.val) := by
      simp only [Transmission.DataWriter.demandAt,first,atCol 1 (by decide),atCol 2 (by decide),
        atCol 3 (by decide),atCol 4 (by decide),atCol 5 (by decide),atCol 6 (by decide)]
    exact same.trans (Nat.mul_comm i.val 7 ▸ Transmission.DataWriter.demandAt_published old head base rows apart i (fit i))
  apply List.ext_getElem
  · simp [lenEq]
  · intro i hi hj
    simpa using demand ⟨i,hj⟩


/-- Later stages may change the cube banks while preserving the two directory frame
fields and the populated seven-word interval. The fragment emitter then reads exactly
the original chronological placement list, including when that list is empty. -/
theorem stream_from_published {w : ℕ} (old : Memory w) (head base : ℕ) (D : Directory.Layout)
    (pp lp : ℕ → ℕ × ℕ) (m : ℕ → ℕ) (original : readings old (head+8)=base) (apart : head+9<base)
    (room : (D.directory pp lp).length<2^w)
    (fit : ∀ i : Fin (D.directory pp lp).length, ∀ x ∈ (D.directory pp lp)[i.val].words, x<2^w) :
    let rows := D.directory pp lp
    let published := readings (Directory.ISA.publish old head base rows)
    let f := Layout.fromFrame head m
    m (head+8)=published (head+8) → m (head+9)=published (head+9) →
    (∀ a, base≤a → a<base+7*rows.length → m a=published a) →
    f.stream m=Diagonal.ExternalSew.Fragments.stream f.host m (fun c => m (f.supplied+c)) rows := by
  intro rows published f ptr count keep
  exact congrArg (Diagonal.ExternalSew.Fragments.stream f.host m (fun c => m (f.supplied+c)))
    (rows_from_published old head base D pp lp m original apart room fit ptr count keep)

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSuppliedOffsets
section
/-! # Actual supplied offsets and sizes for the routing directory

A second batched lookup resolves each endpoint's private-region end from its
current cell label. Subtraction computes a relative supplied-slot address for
every cable end and every grouped external port. The per-cell count is the
difference of the supplied and private end markers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SuppliedOffsets

open Crossing PackedHistogram ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressViews
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open private formula eval_formula formula_size from OAI.Fused.B0290
open scoped Classical

variable {s m n C d k w : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

private abbrev Joint (s m n C k w : ℕ) := (View s m n C × Fin w) ⊕ (End m n × Fin k)
private abbrev Pins (s m n C k w : ℕ) := Joint s m n C k w ⊕ (End m n × Fin w)

private noncomputable def joint : Frame σ (Joint s m n C k w) := parallelFrame (CellAddressViews.frame F) (labels F)

private def marker (r : Fin 3) (c : Fin C) (j : Fin w) : Expr (Joint s m n C k w) :=
  .input (.inl (.inr (.inr (r,c)),j))

private def query (e : End m n) (j : Fin k) : Expr (Joint s m n C k w) := .input (.inr (e,j))

private noncomputable def fetch (codes : Fin C ↪ Fin (2^k)) :
    Frame (Joint s m n C k w) (End m n × Fin w) :=
  PackedLookup.lookup (layout (Fin C) (End m n)) codes (marker 1) query

private noncomputable def prepared : Frame σ (Pins s m n C k w) :=
  ((fetch F.cells).withInput).subst (joint F)

/-- Output numbers are endpoint-relative slots followed by per-cell supplied sizes. -/
abbrev Result (m n C : ℕ) := End m n ⊕ Fin C

private def operand (i : Result m n C) : Fin w ⊕ Fin w → Expr (Pins s m n C k w)
  | .inl j => .input (.inl (.inl (i.elim Sum.inl (fun c => .inr (.inr (2,c))),j)))
  | .inr j => .input (i.elim (fun e => .inr (e,j)) (fun c => .inl (.inl (.inr (.inr (1,c)),j))))

private def relative (i : Result m n C × Fin w) : Expr (Pins s m n C k w) :=
  plugExpr (operand i.1) (formula w Word.Op.sub i.2)

/-- Fixed shared Boolean program for every requested supplied slot and cell size. -/
noncomputable def frame : Frame σ (Result m n C × Fin w) := (prepared F).step relative

private theorem difference (x : σ → Bool) (i : Result m n C) :
    let y := (prepared F).eval x
    let z (a : Fin w ⊕ Fin w) := (operand i a).eval y
    value (fun j => (frame F).eval x (i,j)) = value (z ∘ Sum.inl) - value (z ∘ Sum.inr) := by
  intro y z
  simp only [frame,Frame.step_eval,relative,plugExpr_eval]
  exact eval_formula w Word.Op.sub z ((Nat.sub_le ..).trans_lt (value_lt _))

/-- The public relative offset uses precisely the private-end marker of the
owner resolved by the physical site-pointer lookup. -/
theorem endpoint_value (x : σ → Bool) (e : End m n) (c : Fin C)
    (owner : (data F x).loc e = (F.cells c).val) :
    value (fun j => (frame F).eval x (.inl e,j)) = suppliedSlot F x c (.inl e) 0 := by
  have addr : wordValue ((joint F).eval x) (query e) = (F.cells c).val := by
    simpa [joint,query,wordValue,StatementCircuit.Expr.eval,data] using owner
  have selected := PackedLookup.lookup_value (layout (Fin C) (End m n)) F.cells
    (marker (s:=s) (w:=w) 1) query ((joint F).eval x) e c addr
  rw [difference]
  simp only [Function.comp_def,operand,Sum.elim_inl,StatementCircuit.Expr.eval,
    prepared,Frame.subst_eval,Frame.withInput_eval_inl,Frame.withInput_eval_inr,
    joint,parallelFrame_eval_inl,suppliedSlot,Nat.add_zero]
  apply congrArg (_ - ·)
  simpa only [fetch,wordValue,marker,StatementCircuit.Expr.eval,joint,parallelFrame_eval_inl] using selected

/-- The size of a cell's supplied bank uses its exact two exported markers. -/
theorem size_value (x : σ → Bool) (c : Fin C) :
    value (fun j => (frame F).eval x (.inr c,j)) =
      value (fun j => (CellAddressViews.frame F).eval x (.inr (.inr (2,c)),j)) -
      value (fun j => (CellAddressViews.frame F).eval x (.inr (.inr (1,c)),j)) := by
  rw [difference]
  simp [operand,StatementCircuit.Expr.eval,Function.comp_def,prepared,joint]

/-- Sparse lookup and fixed-width subtraction are linear in padded row count
times a polynomial in the encoded address and offset widths. -/
theorem frame_size :
    let z := Nat.clog 2 (C+((m+m)+n))
    (frame F).size ≤ (CellAddressViews.frame F).size+(labels F).size+
      2^z*((k+1+w)+((w+z)+1+k)+z^2*(24*((w+z)+1+k)+1)+w*(60*k+16*w+33)+z^2*(24*(w+z)+1))+
      (((m+m)+n)+C)*w*(100*(w+1)) := by
  intro z
  have sub (i : Result m n C × Fin w) : (relative (s:=s) (k:=k) i).size ≤ 100*(w+1) := by
    have tiny (j : Fin w ⊕ Fin w) : (operand (s:=s) (k:=k) i.1 j).size ≤ 1 := by cases j <;> exact le_rfl
    exact (plugExpr_size _ _ (by decide : 1 ≤ 1) tiny).trans (by simpa using formula_size w Word.Op.sub i.2)
  have q := queries_size (layout (Fin C) (End m n)) (fun u => fixed (F.cells u))
    (marker (s:=s) (w:=w) 1) (query (m:=m) (n:=n)) 1 (by decide)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  have h := Frame.step_size_le (prepared F) relative _ sub
  simp only [Result,End,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,prepared,Frame.subst_size,
    Frame.withInput_size,joint,parallelFrame_size,fetch,PackedLookup.lookup] at h
  simp only [End,Fintype.card_fin,Fintype.card_sum,Nat.mul_one] at q
  change (frame F).size ≤ _ at h
  dsimp only [z]
  omega

end Packing.SuppliedOffsets

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSuppliedOffsetPhysical
section
/-! # The supplied offsets at true crossing ends and grouped ports -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SuppliedOffsets

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical CellAddressViews ParseBatchSort
open private srcKey dstKey portKey from OAI.Fused.B0330x0
open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
variable {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)

include h fit

/-- Source-relative address plus lane is the true supplied wire index in the source's cell. -/
theorem source_lane (e : N.CrossingEdge cell) (i : Fin (N.width e.val)) :
    let c := cell (N.src e.val)
    value (fun j => (frame F).eval x (.inl (.inl (.inl (edgeID e.val))),j))+i.val =
      (suppliedOrdinal N cell c edgeID portID (.inl ⟨e,.inl rfl⟩) i).val := by
  intro c
  rw [endpoint_value F x _ c (srcKey N cell aux siteID edgeID portID F h _)]
  let zero : Fin (N.width e.val) := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
  have eq := source_slot N cell aux siteID edgeID portID F h fit e zero
  change suppliedSlot F x c _ 0 = _ at eq
  rw [eq]
  rfl

/-- Destination-relative address plus lane is the true supplied wire index in its own cell. -/
theorem dest_lane (e : N.CrossingEdge cell) (i : Fin (N.width e.val)) :
    let c := cell (N.dst e.val)
    value (fun j => (frame F).eval x (.inl (.inl (.inr (edgeID e.val))),j))+i.val =
      (suppliedOrdinal N cell c edgeID portID (.inl ⟨e,.inr rfl⟩) i).val := by
  intro c
  rw [endpoint_value F x _ c (dstKey N cell aux siteID edgeID portID F h _)]
  let zero : Fin (N.width e.val) := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
  have eq := dest_slot N cell aux siteID edgeID portID F h fit e zero
  change suppliedSlot F x c _ 0 = _ at eq
  rw [eq]
  rfl

/-- The slot at an external port is its typed bank prefix even when its width is zero. -/
theorem port_base (p : P) :
    let c := cell (N.attach p)
    value (fun j => (frame F).eval x (.inl (.inr (portID p)),j)) =
      CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) (.inr ⟨p,rfl⟩) := by
  intro c
  rw [endpoint_value F x _ c (portKey N cell aux siteID edgeID portID F h _),suppliedSlot,
    port_value N cell aux siteID edgeID portID F h fit,marker_value N cell aux siteID edgeID portID F h fit]
  simp [portBase,externalBase,c]
  unfold CellSlabs.start
  congr 2; exact Subsingleton.elim _ _

/-- The output consumed by the private-description prefix pass is the real complete
size of the supplied bank in the chosen cell. -/
theorem cell_size (c : Fin C) :
    value (fun j => (frame F).eval x (.inr c,j)) = suppliedSize N cell c := by
  rw [size_value F x c,marker_value N cell aux siteID edgeID portID F h fit,
    marker_value N cell aux siteID edgeID portID F h fit]
  simp

end Packing.SuppliedOffsets

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFragmentCableOrder
section
/-! # Physical ordering of the two crossing-end passes inside each supplied bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses
open private endRow from OAI.Fused.B0061x1
open private end_le_start from OAI.Fused.B0061x1
open scoped Classical

variable {D C m n : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- Source in pass zero or destination in pass one of an actual crossing wire. -/
def endpointCell (side : Bool) (e : N.CrossingEdge cell) : Fin C :=
  if side then cell (N.dst e.val) else cell (N.src e.val)

/-- The actual supplied-word index in the indicated receiving cell. -/
def endpointWord (c : Fin C) (side : Bool) (e : N.CrossingEdge cell)
    (here : endpointCell N cell side e = c) : Supplied N cell c :=
  .inl ⟨e,by cases side; exact Or.inl here; exact Or.inr here⟩

/-- Physical start of the word in the compact supplied slab of its endpoint's cell. -/
noncomputable def endpointRow [Fintype P] (side : Bool) (e : N.CrossingEdge cell) : ℕ :=
  let c := endpointCell N cell side e
  CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c)
    (endpointWord N cell c side e rfl)

/-- The ordinal entering the slab prefix scan is exactly the sparse cable ID,
shifted by the whole source rectangle for a destination. -/
theorem endpointWord_id (c : Fin C) (side : Bool) (e : N.CrossingEdge cell)
    (here : endpointCell N cell side e = c) :
    suppliedRow N cell c edgeID portID (endpointWord N cell c side e here) =
      (if side then m else 0) + (edgeID e.val).val := by
  subst c
  cases side
  · let c := cell (N.src e.val)
    let b : Boundary N cell c := ⟨e,Or.inl rfl⟩
    have select : endRow N cell c edgeID b = .inl (edgeID e.val) := by simp [endRow,b,c]
    change (finSumFinEquiv (endRow N cell c edgeID b)).val = 0+(edgeID e.val).val
    rw [select,finSumFinEquiv_apply_left,Fin.val_castAdd,Nat.zero_add]
  · let c := cell (N.dst e.val)
    let b : Boundary N cell c := ⟨e,Or.inr rfl⟩
    have select : endRow N cell c edgeID b = .inr (edgeID e.val) := by simp [endRow,b,c,e.property]
    change (finSumFinEquiv (endRow N cell c edgeID b)).val = m+(edgeID e.val).val
    rw [select,finSumFinEquiv_apply_right,Fin.val_natAdd]

variable [Fintype P]

/-- Any proved common cell can be used to compare these dependent slab starts. -/
theorem endpointRow_at (c : Fin C) (side : Bool) (e : N.CrossingEdge cell)
    (here : endpointCell N cell side e = c) :
    endpointRow N cell edgeID portID side e =
      CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c)
        (endpointWord N cell c side e here) := by subst c; rfl

/-- Two ordered physical endpoint row numbers give disjoint supplied intervals. -/
theorem endpointRow_le (a b : Bool) (e f : N.CrossingEdge cell)
    (same : endpointCell N cell a e = endpointCell N cell b f)
    (lt : (if a then m else 0)+(edgeID e.val).val < (if b then m else 0)+(edgeID f.val).val) :
    endpointRow N cell edgeID portID a e + N.width e.val ≤ endpointRow N cell edgeID portID b f := by
  let c := endpointCell N cell b f
  let first := endpointWord N cell c a e same
  let last := endpointWord N cell c b f rfl
  have order : suppliedRow N cell c edgeID portID first < suppliedRow N cell c edgeID portID last := by
    rw [endpointWord_id,endpointWord_id]
    exact lt
  rw [endpointRow_at N cell edgeID portID c a e same]
  exact end_le_start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) order

/-- All source rows in a cell precede all destination rows in that cell. -/
theorem endpoint_source_before_dest (e f : N.CrossingEdge cell)
    (same : endpointCell N cell false e = endpointCell N cell true f) :
    endpointRow N cell edgeID portID false e + N.width e.val ≤ endpointRow N cell edgeID portID true f := by
  apply endpointRow_le N cell edgeID portID false true e f same
  simpa only [Bool.false_eq_true,ite_false,ite_true,Nat.zero_add] using
    (edgeID e.val).isLt.trans_le (Nat.le_add_right m (edgeID f.val).val)

/-- The entire cable word lies inside the actual supplied bank of its receiving cell. -/
theorem endpointRow_fits (side : Bool) (e : N.CrossingEdge cell) :
    endpointRow N cell edgeID portID side e + N.width e.val ≤ suppliedSize N cell (endpointCell N cell side e) := by
  let c := endpointCell N cell side e
  let u := endpointWord N cell c side e rfl
  have h := CellSlabs.end_le_capacity (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) u
  refine h.trans_eq ?_
  unfold suppliedSize
  apply Finset.sum_congr _ (fun _ _ => rfl)
  exact congrArg (@Fintype.elems _) (Subsingleton.elim _ _)

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewFieldRows
section
/-! # Semantic exterior rows in the Boolean fields of the final pack -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FieldExport

open Crossing Packing.CellAddressCircuit Packing.CellAddressPhysical ParseBatchSort
open scoped Classical

/-- Positive block width, the two-probe property, and capacity of the initial site directory. -/
structure Params.Valid (p : Params) : Prop where
  /-- The site block is nonempty. -/
  block : 0 < p.g
  /-- A site block meets at most two exterior fields. -/
  small : p.g ≤ p.link
  /-- All processor slots fit the initial site blocks. -/
  room : p.processors*(2*p.literal+p.R*p.link) ≤ p.sites*p.g

/-- The physical nonempty exterior wires. -/
abbrev Params.Wires (p : Params) := Cables p.R p.processors p.literal p.link p.g

/-- Stable injection of true physical wires into the entire four-slot rectangle. -/
def Params.ordinal (p : Params) (h : p.Valid) : p.Wires ↪ Fin p.slots :=
  (⟨FourSlot.index p.sites h.block (by omega) h.room,
    FourSlot.index_injective p.sites h.block h.small (by omega) h.room⟩ :
    p.Wires ↪ Fin (p.R+1) × Fin p.sites × (Bool×Bool)).trans (FourSlot.slotOrdinal _ _).toEmbedding

/-- The three exterior fields at the true wire's stable sparse ordinal are
its low and high host names and its complete field interval width. -/
theorem Params.ordinal_fields (p : Params) (h : p.Valid) (name : ℕ → ℕ → ℕ) (c : p.Wires) :
    let i := p.ordinal h c
    p.pointer name i false = name c.1.1.val.1.val c.2.val.1 ∧
      p.pointer name i true = name c.1.1.val.2.val c.2.val.2 ∧ p.width i = cableWidth c := by
  have fit : p.literal+p.R*p.link ≤ 2*p.literal+p.R*p.link := by omega
  have key : p.key (p.ordinal h c) = FourSlot.index p.sites h.block fit h.room c :=
    (FourSlot.slotOrdinal _ _).symm_apply_apply _
  dsimp only
  simp only [Params.pointer,Params.width,Params.record,key,FourSlot.index,
    FourSlot.row_index c h.block h.small fit,Bool.false_eq_true,ite_false,ite_true]
  exact ⟨trivial,trivial,trivial⟩

/-- A reserved ordinal outside the physical wire image has zero width in the
actual Boolean columns, independently of its natural clipped arithmetic. -/
theorem Params.width_unused (p : Params) (h : p.Valid) (j : Fin p.slots)
    (unused : j ∉ Set.range (p.ordinal h)) : p.width j = 0 := by
  have live : (p.record j).live ≠ true := by
    intro isLive
    obtain ⟨c,he⟩ := (FourSlot.row_live_iff h.block h.small (by omega) h.room (p.key j)).mp isLive
    apply unused
    refine ⟨c,?_⟩
    apply (FourSlot.slotOrdinal _ _).symm.injective
    exact ((FourSlot.slotOrdinal _ _).symm_apply_apply _).trans he
  simp [Params.width,live]

/-- Physical embedding of the union of old cables and sewn exterior cables. -/
def mergedEdges {old : ℕ} {E : Type*} (p : Params) (h : p.Valid) (prev : E ↪ Fin old) :
    (E ⊕ p.Wires) ↪ Fin (old+p.slots) :=
  (prev.sumMap (p.ordinal h)).trans finSumFinEquiv.toEmbedding

/-- Every old or new slot not hit by the combined embedding is a hole on its own side. -/
theorem merged_hole {old : ℕ} {E : Type*} (p : Params) (h : p.Valid) (prev : E ↪ Fin old)
    (i : Fin (old+p.slots)) (hi : i ∉ Set.range (mergedEdges p h prev)) :
    match finSumFinEquiv.symm i with
    | .inl j => j ∉ Set.range prev
    | .inr j => j ∉ Set.range (p.ordinal h) := by
  rcases eq : finSumFinEquiv.symm i with j|j
  · rintro ⟨e,rfl⟩
    exact hi ⟨.inl e,finSumFinEquiv.symm_apply_eq.mp eq |>.symm⟩
  · rintro ⟨e,rfl⟩
    exact hi ⟨.inr e,finSumFinEquiv.symm_apply_eq.mp eq |>.symm⟩

end Diagonal.ExternalSew.FieldExport

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewFieldImage
section
/-! # Physical field representation after exterior sewing and free-port grouping -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FieldExport

open Crossing Packing.CellAddressCircuit Packing.CellAddressPhysical ParseBatchSort RoutingISA
open scoped Classical

/-- Site and internal-cable columns of a sparse pack, independent of how its
external slots are grouped or subsequently sewn. -/
structure CoreColumns {D s m n C d k w : ℕ} {P : Type*} {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
    {σ : Type*} (F : Fields s m n C d k w σ) (x : σ → Bool) : Prop where
  /-- Original site placement words. -/
  owner : ∀ v, value (x ∘ F.owner (siteID v)) = (F.cells (cell v)).val
  /-- Old source pointers. -/
  src : ∀ e, value (x ∘ F.ptr (.inl (.inl (edgeID e)))) = (F.sites (siteID (N.src e))).val
  /-- Old destination pointers. -/
  dst : ∀ e, value (x ∘ F.ptr (.inl (.inr (edgeID e)))) = (F.sites (siteID (N.dst e))).val
  /-- Cable width register in each occupied row. -/
  edge : ∀ e, value (x ∘ F.edgeWidth (edgeID e)) = N.width e
  /-- Staging width at each site. -/
  stage : ∀ v, value (x ∘ F.auxWidth (siteID v)) = aux v
  /-- No cable lanes in a vacant old row. -/
  edgeHole : ∀ i ∉ Set.range edgeID, value (x ∘ F.edgeWidth i) = 0
  /-- No staging words in an absent site row. -/
  stageHole : ∀ i ∉ Set.range siteID, value (x ∘ F.auxWidth i) = 0

/-- A previously verified placement supplies all the surviving sparse columns. -/
theorem CoreColumns.of_represents {D s m n C d k w : ℕ} {P : Type*} {bits : P → ℕ}
    {N : Network D P bits} {cell : N.Site → Fin C} {aux : N.Site → ℕ} {siteID : N.Site ↪ Fin s}
    {edgeID : N.Edge ↪ Fin m} {portID : P ↪ Fin n} {σ : Type*} {F : Fields s m n C d k w σ}
    {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x) :
    CoreColumns N cell aux siteID edgeID F x :=
  ⟨h.owner,h.src,h.dst,h.edge,h.stage,h.edgeHole,h.stageHole⟩

/-- The actual layout underlying `BlockHosts.grouped`, with one free block per
team and site and the union of old and true exterior cables. -/
noncomputable abbrev finalLayout {D : ℕ} (p : Params) {P : Type} {N : Network D P (fun _ => 1)}
    {phys : PublicPort p.R p.processors p.literal p.link ≃ P} (h : BlockHosts N phys p.g) :=
  h.bundle.layout.packExternal (fun _ : FreeBlock p.R p.sites => p.g) h.groupOwner

private theorem input_value {σ : Type*} [Fintype σ] (x : σ → Bool) {b : ℕ} (pins : Fin b → σ) :
    value ((constants σ).eval x ∘ (fun j => .inl (pins j))) = value (x ∘ pins) := by
  rw [constants_eval]; rfl

/-- Exact sparse field representation of the sewn terminal pack. Old branch-dependent
columns are read from the incoming frame. The exterior row names depend only on the
retained original block hosts; the same site and edge ordinal maps can feed the prefix
scan, the cable triples and the cell evaluator. -/
theorem sewn_represents {D s old n C d k w : ℕ} (p : Params) (hp : p.Valid)
    {P : Type} {N : Network D P (fun _ => 1)} {phys : PublicPort p.R p.processors p.literal p.link ≃ P}
    (h : BlockHosts N phys p.g) (cell : N.Site → Fin C) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin old)
    {σ : Type*} [Fintype σ] (F : Fields s old n C d k w σ) (x : σ → Bool)
    (core : CoreColumns N cell aux siteID edgeID F x) (name : ℕ → ℕ → ℕ)
    (host : ∀ (u : Fin (p.R+1)) i, i < p.sites → name u.val i = (F.sites (siteID (h.host (u,i)))).val)
    (word : p.g < 2^w) :
    Packing.CellAddressPhysical.Represents (finalLayout p h) cell aux siteID (mergedEdges p hp edgeID)
      finProdFinEquiv.toEmbedding (fields F p name) ((constants σ).eval x) := by
  have bound (c : p.Wires) (side : Bool) :=
    fieldBlock_lt p.literal (2*p.literal+p.R*p.link) p.link p.g p.sites hp.block
      (show p.literal+p.R*p.link ≤ 2*p.literal+p.R*p.link by omega) hp.room c side
  have keyLow (c : p.Wires) : name c.1.1.val.1.val c.2.val.1 =
      (F.sites (siteID (h.bundle.endpoint c false))).val :=
    host c.1.1.val.1 c.2.val.1 (bound c false)
  have keyHigh (c : p.Wires) : name c.1.1.val.2.val c.2.val.2 =
      (F.sites (siteID (h.bundle.endpoint c true))).val :=
    host c.1.1.val.2 c.2.val.2 (bound c true)
  constructor
  · intro v; exact (input_value x _).trans (core.owner v)
  · rintro (e|c)
    · change value ((constants σ).eval x ∘ (fields F p name).ptr (.inl (.inl (finSumFinEquiv (.inl (edgeID e)))))) = (F.sites (siteID (N.src e))).val
      simp only [fields,Equiv.symm_apply_apply,Sum.elim_inl]
      exact (input_value x _).trans (core.src e)
    · change value ((constants σ).eval x ∘ (fields F p name).ptr (.inl (.inl (finSumFinEquiv (.inr (p.ordinal hp c)))))) = (F.sites (siteID (h.bundle.endpoint c false))).val
      simp only [fields,Equiv.symm_apply_apply,Sum.elim_inr,(p.ordinal_fields hp name c).1,keyLow]
      exact constPins_value x d _ (F.sites _).isLt
  · rintro (e|c)
    · change value ((constants σ).eval x ∘ (fields F p name).ptr (.inl (.inr (finSumFinEquiv (.inl (edgeID e)))))) = (F.sites (siteID (N.dst e))).val
      simp only [fields,Equiv.symm_apply_apply,Sum.elim_inl]
      exact (input_value x _).trans (core.dst e)
    · change value ((constants σ).eval x ∘ (fields F p name).ptr (.inl (.inr (finSumFinEquiv (.inr (p.ordinal hp c)))))) = (F.sites (siteID (h.bundle.endpoint c true))).val
      simp only [fields,Equiv.symm_apply_apply,Sum.elim_inr,(p.ordinal_fields hp name c).2.1,keyHigh]
      exact constPins_value x d _ (F.sites _).isLt
  · intro a
    change value ((constants σ).eval x ∘ (fields F p name).ptr (.inr (finProdFinEquiv a))) =
      (F.sites (siteID (h.groupOwner a))).val
    simp only [fields,Equiv.symm_apply_apply,host a.1 a.2.val a.2.isLt]
    exact constPins_value x d _ (F.sites _).isLt
  · rintro (e|c)
    · change value ((constants σ).eval x ∘ (fields F p name).edgeWidth (finSumFinEquiv (.inl (edgeID e)))) = N.width e
      simp only [fields,Equiv.symm_apply_apply,Sum.elim_inl]
      exact (input_value x _).trans (core.edge e)
    · change value ((constants σ).eval x ∘ (fields F p name).edgeWidth (finSumFinEquiv (.inr (p.ordinal hp c)))) = cableWidth c
      simp only [fields,Equiv.symm_apply_apply,Sum.elim_inr,(p.ordinal_fields hp name c).2.2]
      exact constPins_value x w _ ((pieceWidth_le _ _ hp.block c).trans_lt word)
  · intro v; exact (input_value x _).trans (core.stage v)
  · intro _; exact constPins_value x _ _ word
  · intro i hole
    have inactive := merged_hole p hp edgeID i hole
    rcases key : (finSumFinEquiv.symm i : Fin old ⊕ Fin p.slots) with j|j
    · simp only [key] at inactive
      simp only [fields,key,Sum.elim_inl,input_value]
      exact core.edgeHole j inactive
    · simp only [key] at inactive
      simp only [fields,key,Sum.elim_inr,p.width_unused hp j inactive]
      exact constPins_value x _ _ (Nat.two_pow_pos _)
  · intro i hole; exact (input_value x _).trans (core.stageHole i hole)
  · intro i hole; exact (hole ⟨finProdFinEquiv.symm i,finProdFinEquiv.apply_symm_apply i⟩).elim

end Diagonal.ExternalSew.FieldExport

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewFieldFrame
section
/-! # Composition of the public sewn fields with the retained-history Boolean frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FieldExport

open Crossing Packing.CellAddressCircuit Packing.CellAddressPhysical VPVNP.VerifierNetwork

/-- Exposing fine lanes for the contraction retains every *internal* sparse field.
No fine-lane directory is created or read. -/
theorem CoreColumns.fine {D s old n C d k w : ℕ} {A P : Type} {width : A → ℕ}
    {L : Network D A width} (lane : P ↪ Σ a, Fin (width a)) {cell : L.Site → Fin C} {aux : L.Site → ℕ}
    {siteID : L.Site ↪ Fin s} {edgeID : L.Edge ↪ Fin old} {σ : Type*} {F : Fields s old n C d k w σ}
    {x : σ → Bool} (h : CoreColumns L cell aux siteID edgeID F x) :
    CoreColumns (FineView.layout L lane) cell aux siteID edgeID F x :=
  ⟨h.owner,h.src,h.dst,h.edge,h.stage,h.edgeHole,h.stageHole⟩

/-- Add the sewn-field pins to a true public history frame. The dynamic internal
data is shared, and only two additional constant Boolean gates are needed. -/
noncomputable def withSewnFields {σ γ : Type*} [Fintype σ] [Fintype γ]
    (source : Frame γ σ) : Frame γ (σ ⊕ Bool) := (constants σ).subst source

/-- The composed gate count charges the entire prior public history. -/
theorem withSewnFields_size {σ γ : Type*} [Fintype σ] [Fintype γ] (source : Frame γ σ) :
    (withSewnFields source).size ≤ source.size+2 := by
  rw [withSewnFields,Frame.subst_size]
  exact Nat.add_le_add_left (constants_size _) _

/-- From the original compressed pack's already checked sparse field representation,
the composite public Boolean frame represents the actual physically sewn and
grouped network, with the exact same internal gate sharing and physical slot order. -/
theorem frame_represents {D s old n C d k w : ℕ} (p : Params) (hp : p.Valid)
    {A P : Type} {bits : A → ℕ} (L : Network D A bits) (lane : P ↪ Σ a, Fin (bits a))
    {phys : PublicPort p.R p.processors p.literal p.link ≃ P}
    (h : BlockHosts (FineView.layout L lane) phys p.g) (cell : L.Site → Fin C) (aux : L.Site → ℕ)
    (siteID : L.Site ↪ Fin s) (edgeID : L.Edge ↪ Fin old) (portID : A ↪ Fin n)
    {σ γ : Type*} [Fintype σ] [Fintype γ] (F : Fields s old n C d k w σ) (source : Frame γ σ) (y : γ → Bool)
    (checked : Represents L cell aux siteID edgeID portID F (source.eval y)) (name : ℕ → ℕ → ℕ)
    (host : ∀ (u : Fin (p.R+1)) i, i < p.sites → name u.val i = (F.sites (siteID (h.host (u,i)))).val)
    (word : p.g < 2^w) :
    Represents (finalLayout p h) cell aux siteID (mergedEdges p hp edgeID)
      finProdFinEquiv.toEmbedding (fields F p name) ((withSewnFields source).eval y) := by
  have vals : (withSewnFields source).eval y = (constants σ).eval (source.eval y) :=
    funext fun i => Frame.subst_eval _ _ y i
  rw [vals]
  exact sewn_represents p hp h cell aux siteID edgeID F _ ((CoreColumns.of_represents checked).fine lane)
    name host word

end Diagonal.ExternalSew.FieldExport

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewStoredRow
section
/-! # Stored endpoint rows of the sewn and grouped layout

Each occupied exterior interval has the same global ordinal in the appended
arithmetic directory and in the exported Boolean field table. The decoded
team and block are the low endpoint, and the live row's partner and remote
block are the high endpoint of that very cable.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FieldExport

open Crossing
open scoped Classical

variable (p : Params) (hp : p.Valid) {E : Type*} {old : ℕ} (previous : E ↪ Fin old)

/-- The new cable ID in the physical scan is the same global ordinal used
by the arithmetic four-slot reader after the old reserved rectangle. -/
theorem merged_pieceOrdinal (c : p.Wires) :
    mergedEdges p hp previous (.inr c) =
      FourSlot.pieceOrdinal old p.sites hp.block hp.small
        (show p.literal+p.R*p.link ≤ 2*p.literal+p.R*p.link by omega) hp.room c := rfl

/-- Splitting the global physical ID selects the appended field at the
real cable's local directory ordinal. -/
theorem merged_pieceSlot (c : p.Wires) :
    finSumFinEquiv.symm (mergedEdges p hp previous (.inr c)) = Sum.inr (p.ordinal hp c) :=
  finSumFinEquiv.symm_apply_apply (Sum.inr (p.ordinal hp c) : Fin old ⊕ Fin p.slots)

/-- Arithmetic decoding of the global ID agrees with the physical low team,
its site block, and the two selected probes. -/
theorem merged_pieceDecode (c : p.Wires) :
    let idx := (mergedEdges p hp previous (.inr c)).val-old
    idx/4/p.sites = c.1.1.val.1.val ∧ idx/4%p.sites = c.2.val.1 ∧
      idx%4/2 = (FourSlot.rightProbe c).toNat ∧ idx%4%2 = (FourSlot.nextBlock c).toNat :=
  FourSlot.appendedSlot_decode old _ _ _ _

/-- The Boolean row at the cable's true ID, including the decoded remote
partner block and the physical first offset inside the shared field. -/
theorem Params.record_ordinal (c : p.Wires) :
    p.record (p.ordinal hp c) =
      ⟨true,c.1.2.val,(fieldRank c.1.1 false).val,c.1.1.val.2.val,c.2.val.2,
        (pieceBounds _ _ c).1,cableWidth c⟩ := by
  have key : p.key (p.ordinal hp c) = FourSlot.index p.sites hp.block (by omega) hp.room c :=
    (FourSlot.slotOrdinal _ _).symm_apply_apply _
  unfold Params.record
  rw [key]
  exact FourSlot.row_index c hp.block hp.small (by omega)

/-- Every unoccupied exterior directory row has canonical zero pointers and
width, even if its arithmetic probe computes nonzero candidate fields. -/
theorem Params.empty_fields (name : ℕ → ℕ → ℕ) (j : Fin p.slots)
    (unused : j ∉ Set.range (p.ordinal hp)) :
    (p.record j).live = false ∧ p.pointer name j false = 0 ∧
      p.pointer name j true = 0 ∧ p.width j = 0 := by
  have live : (p.record j).live = false := by
    cases h : (p.record j).live with
    | false => rfl
    | true =>
      obtain ⟨c,hc⟩ := (FourSlot.row_live_iff hp.block hp.small (by omega) hp.room (p.key j)).mp h
      exact False.elim (unused ⟨c,(FourSlot.slotOrdinal _ _).symm.injective
        (((FourSlot.slotOrdinal _ _).symm_apply_apply _).trans hc)⟩)
  simp [live,Params.pointer,Params.width]

variable {D : ℕ} {P : Type} {N : Network D P (fun _ => 1)}
    {phys : PublicPort p.R p.processors p.literal p.link ≃ P} (h : BlockHosts N phys p.g)

/-- The decoded source and destination addresses name the two actual retained
hosts in the grouped network, and the stored width is its physical cable width. -/
theorem endpoint_fields (c : p.Wires) :
    let j := p.ordinal hp c
    let row := p.record j
    ∃ partner : Fin (p.R+1), partner.val = row.partner ∧
      (finalLayout p h).src (.inr c) = h.host ((p.key j).1,(p.key j).2.1.val) ∧
      (finalLayout p h).dst (.inr c) = h.host (partner,row.remote) ∧
      (finalLayout p h).width (.inr c) = p.width j := by
  let j := p.ordinal hp c
  have key : p.key j = FourSlot.index p.sites hp.block (by omega) hp.room c :=
    (FourSlot.slotOrdinal _ _).symm_apply_apply _
  dsimp only
  refine ⟨c.1.1.val.2,?_,?_,?_,?_⟩
  · exact (congrArg FourSlot.Row.partner (p.record_ordinal hp c)).symm
  · rw [show p.key (p.ordinal hp c) = _ from key]
    rfl
  · exact congrArg (fun row : FourSlot.Row => h.host (c.1.1.val.2,row.remote)) (p.record_ordinal hp c).symm
  · exact (p.ordinal_fields hp (fun _ _ => 0) c).2.2.symm

end Diagonal.ExternalSew.FieldExport

end BorderVNP
end Computability
end OAI
end
