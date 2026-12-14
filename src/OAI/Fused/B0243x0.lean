-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0226x1
import OAI.Fused.B0223
import OAI.Fused.B0225x0
import OAI.Fused.B0210x3
import OAI.Computability.BorderVNP.TeamSitePorts
import OAI.Fused.B0177
import OAI.Computability.BorderVNP.TeamClockedProgram

-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalCubePlan
section
/-! # The fixed field cube and the deterministically balanced host labels -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldPacketPlan

open Crossing Cube Cube.Physical Diagonal
open scoped Classical

variable {D m d : ℕ} {P : Type*} {bits : P → ℕ} {F : Type*} [Field F]
  {Cell A : Type} [Fintype Cell] [DecidableEq Cell] [Fintype A]
  (N : Network D P bits) [DecidableEq N.Edge] (cell : N.Site → Cell)
  (recv : A → Cell) (dataWidth : A → ℕ)
  (ord : N.CrossingEdge cell ≃ Fin m)
  (cs : List Cell) (hcs : cs.toFinset = Finset.univ)
  (cube : FixedCube F) (hd : 0 < d) {W : ℝ} {M : ℕ}
  (budget : PackedLabelBudget N cell recv dataWidth W M (d^(cube.pred+1)))

/-- Build the actual plan from the finite-field cube, incoming operand loads
and the public search for balanced product labels. -/
noncomputable def publicPlan : FieldPacketPlan N F where
  Cell := Cell
  finiteCell := inferInstance
  decEqCell := inferInstance
  cell := cell
  dimension := cube.pred
  alphabet := d
  blocks := blocksFor W (cube.h*cube.b) (d^(cube.pred+1))
  bitWidth := cube.b
  copies := cube.h
  alternatives := cube.copies
  supply := cube.width
  count := m
  order := ord
  label := publicPackedLabel N cell recv dataWidth cs cube.pred d hd
  capacity := load_le_blocks ord (crossSrc N cell) (crossDst N cell) (crossWidth N cell) _
    (fun e => e.property) ((Nat.cast_nonneg _).trans budget.dataVolume) cube.block_pos
    (pow_pos hd _) (publicPackedLoads N cell recv dataWidth cs hcs cube.pred d hd budget).1
  table := fun _ => cube.table
  valid := fun _ => cube.valid

/-- Each bit is read at the same deterministic address as the real public
slot embedding in the packet geometry. -/
theorem publicPlan_slot :
    (publicPlan N cell recv dataWidth ord cs hcs cube hd budget).slot =
      publicPackedEmbedding N cell recv dataWidth ord cs hcs cube.pred d hd cube.block_pos budget := rfl

end FiniteDiagonal.FieldPacketPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalCubeMeanPlan
section
/-! # The finite-field packet plan produced by the actual native mean-label scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldPacketPlan

open Crossing Cube Cube.Physical Diagonal
open scoped Classical

variable {D m d : ℕ} {P : Type*} {bits : P → ℕ} {F : Type*} [Field F]
  {Cell A : Type} [Fintype Cell] [DecidableEq Cell] [Fintype A]
  (N : Network D P bits) (cell : N.Site → Cell)
  (recv : A → Cell) (dataWidth : A → ℕ) (ord : N.CrossingEdge cell ≃ Fin m)
  (cs : List Cell) (distinct : cs.Nodup) (cover : cs.toFinset = Finset.univ)
  (cube : FixedCube F) (hd : 0 < d) {W : ℝ} {M : ℕ}
  (budget : PackedLabelBudget N cell recv dataWidth W M (d^(cube.pred+1)))

/-- Every padded slot, including those on entirely vacant pairs, belongs to
this physical field plan. The assignment sum uses one fixed table for each
packet selected by the native conditional-mean placement. -/
noncomputable def meanPlan : FieldPacketPlan N F where
  Cell := Cell
  finiteCell := inferInstance
  decEqCell := inferInstance
  cell := cell
  dimension := cube.pred
  alphabet := d
  blocks := blocksFor W (cube.h*cube.b) (d^(cube.pred+1))
  bitWidth := cube.b
  copies := cube.h
  alternatives := cube.copies
  supply := cube.width
  count := m
  order := ord
  label := meanPackedLabel N cell recv dataWidth cs cube.pred d hd
  capacity := load_le_blocks ord (crossSrc N cell) (crossDst N cell) (crossWidth N cell) _
    (fun e => e.property) ((Nat.cast_nonneg _).trans budget.dataVolume) cube.block_pos
    (pow_pos hd _) (meanPackedLoads N cell recv dataWidth cs distinct cover cube.pred d hd budget).1
  table := fun _ => cube.table
  valid := fun _ => cube.valid

/-- The native scatter and the finite-field expansion use the same slot
embedding of the original live crossing bits. -/
theorem meanPlan_slot :
    (meanPlan N cell recv dataWidth ord cs distinct cover cube hd budget).slot =
      meanPackedEmbedding N cell recv dataWidth ord cs distinct cover cube.pred d hd cube.block_pos budget := rfl

/-- Including a vacant padded packet opens its true scalar identity, with all
selector words retained in the physical field contraction. -/
theorem meanPlan_table (p : Packet cube.pred d (blocksFor W (cube.h*cube.b) (d^(cube.pred+1)))) :
    (meanPlan N cell recv dataWidth ord cs distinct cover cube hd budget).table p = cube.table := rfl

end FiniteDiagonal.FieldPacketPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteCellCopiesScan
section
/-! # A unique joint field subtotal for every repeated site box

The prefix of the physical bank contains the original wires of every copy.
The suffix contains one binary word per scalar for the entire bottom bundle.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldDirectory.Copies

open Crossing CellSparse VPVNP.RAMSerialization
open scoped BigOperators Classical
open private idFacts from OAI.Fused.B0225x0

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {F : Type*} [Fintype F]

/-- Decode the suffix of the physical bit bank at its subtotal addresses. -/
def claimBits (w : ℕ) (c : Fin (Fintype.card F) → Fin w → Bool) (j : ℕ) : Bool :=
  if hj : j < w*Fintype.card F then
    let vi := finProdFinEquiv.symm (⟨j,hj⟩ : Fin (w*Fintype.card F))
    c vi.2 vi.1
  else false

private theorem bank_claim {copies w : ℕ} (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits)
    (c : Fin (Fintype.card F) → Fin w → Bool) (v : Fin (Fintype.card F)) (i : Fin w) :
    bank N a x (claimBits w c) (claimAddress N copies w v i) = c v i := by
  simp only [bank,claimAddress,Nat.not_lt_of_ge (Nat.le_add_right ..),dite_false,Nat.add_sub_cancel_left,
    claimBits,(finProdFinEquiv (i,v)).isLt,dite_true,Fin.eta,Equiv.symm_apply_apply]

private theorem word_claim {copies w : ℕ} (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits)
    (c : Fin (Fintype.card F) → Fin w → Bool) (v : Fin (Fintype.card F)) :
    word (bank N a x (claimBits w c)) (List.ofFn (claimAddress N copies w v)) = ((wordBits w).symm (c v)).val := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < w
  · rw [word_digit _ _ _ (by simpa using hi)]
    simp only [List.getElem_ofFn,bank_claim]
    exact (congrFun ((wordBits w).apply_symm_apply (c v)) ⟨i,hi⟩).symm.trans (VPVNP.LiveHeader.testBit_wordBits _ _).symm
  · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : w ≤ i)
    have hleft := word_bound (bank N a x (claimBits w c)) (List.ofFn (claimAddress N copies w v))
    rw [List.length_ofFn] at hleft
    rw [Nat.testBit_lt_two_pow (hleft.trans_le hpow),Nat.testBit_lt_two_pow (((wordBits w).symm (c v)).isLt.trans_le hpow)]

/-- A valid report contains the actual total across all copies, for every field element. -/
theorem counts_iff {copies : ℕ} (sites : List N.Site) (table : N.Tables F) (w : ℕ)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) :
    countsValid (bank N a x (claimBits w c)) (directory N sites table copies w).reportedCounts
      ((ids N sites table a x).map fun z => (false,some z)) ↔
      ∀ j, (ids N sites table a x).count j.val = ((wordBits w).symm (c j)).val := by
  simp only [countsValid,(idFacts _).1,directory,List.length_ofFn]
  constructor
  · rintro ⟨_,h⟩ j
    have hj := h (Fin.cast (List.length_ofFn ..).symm j)
    simpa only [Fin.getElem_fin,List.getElem_ofFn,Fin.val_cast,word_claim] using hj
  · intro h
    refine ⟨?_,?_⟩
    · intro z hz
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hz
      exact Fin.isLt _
    · rintro ⟨v,hv⟩
      let j : Fin (List.ofFn fun i : Fin (Fintype.card F) => List.ofFn (claimAddress N copies w i)).length := ⟨v,hv⟩
      have hj := h (Fin.cast (List.length_ofFn ..) j)
      simpa only [j,Fin.cast_mk,Fin.getElem_fin,List.getElem_ofFn,word_claim] using hj

/-- The single joint report is uniquely forced, even when the visits select zero
entries or when the bundle is empty. -/
theorem unique_claims {copies : ℕ} (sites : List N.Site) (table : N.Tables F) (w : ℕ)
    (fits : copies * sites.length < 2^w) (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) :
    ∃! c : Fin (Fintype.card F) → Fin w → Bool,
      countsValid (bank N a x (claimBits w c)) (directory N sites table copies w).reportedCounts
        ((ids N sites table a x).map fun z => (false,some z)) := by
  let num (j : Fin (Fintype.card F)) : Fin (2^w) := ⟨(ids N sites table a x).count j.val,
    (List.count_le_length ..).trans_lt (by rwa [ids_length])⟩
  refine ⟨fun j => wordBits w (num j), (counts_iff ..).mpr (fun j => by simp [num]), ?_⟩
  intro c hc
  funext j
  apply (wordBits w).symm.injective
  apply Fin.ext
  simpa [num] using ((counts_iff ..).mp hc j).symm

/-- The field elements used by the physical subtotal scanner, indexed by their literal positions. -/
noncomputable def scalar (sites : List N.Site) (table : N.Tables F) (copies w : ℕ) :
    Fin (directory N sites table copies w).reportedCounts.length → F :=
  fun j => (Fintype.equivFin F).symm (Fin.cast (by simp [directory]) j)

variable [Field F]

/-- Apply the sparse directory validator and the concrete stack power scanner once
to the joint report for the whole bundle. -/
noncomputable def scan {copies : ℕ} (sites : List N.Site) (table : N.Tables F) (w : ℕ)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) : F :=
  let B := directory N sites table copies w
  let b := bank N a x (claimBits w c)
  let counts := fun i : Fin B.reportedCounts.length => B.reportedCounts[i].map b
  (B.weight b : F) * FieldStack.productPaths (FieldPowers.program (scalar N sites table copies w))
    FieldPowers.factor (fun _ => 1) (1+∑ i, (2*(counts i).length+2)) (.visit (Fin.last _)) counts

/-- At an arbitrary tuple, the scanner returns the full product precisely at the
passing report, and zero elsewhere. -/
theorem scan_claims {copies : ℕ} (sites : List N.Site) (table : N.Tables F) (w : ℕ)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) (c : Fin (Fintype.card F) → Fin w → Bool) :
    scan N sites table w a x c =
      if (∀ j, (ids N sites table a x).count j.val = ((wordBits w).symm (c j)).val) then
        ∏ i : Fin copies, (sites.map (N.read table (a i) (x i))).prod else 0 := by
  unfold scan
  rw [FieldPowers.cell_weight,observations]
  let B := directory N sites table copies w
  let b := bank N a x (claimBits w c)
  have hbox : ∀ r ∈ B.records, r.Valid B.boxes b := by simp [B,directory,Record.Valid]
  change (if (∀ r ∈ B.records, r.Valid B.boxes b) ∧ countsValid b B.reportedCounts _ then _ else 0) = _
  by_cases hc : ∀ j, (ids N sites table a x).count j.val = ((wordBits w).symm (c j)).val
  · rw [ite_eq_left ⟨hbox,(counts_iff ..).mpr hc⟩,ite_eq_left hc,(idFacts _).1,(idFacts _).2,← entries_prod]
    simp only [Bool.false_eq_true,ite_false,one_mul,ids,List.map_map]
    have he (z : F) : FieldPowers.entry (scalar N sites table copies w) (Fintype.equivFin F z).val = z := by
      have hz : (Fintype.equivFin F z).val < (directory N sites table copies w).reportedCounts.length := by
        simpa only [directory,List.length_ofFn] using (Fintype.equivFin F z).isLt
      rw [FieldPowers.entry,dite_eq_left hz,scalar]
      apply (Fintype.equivFin F).injective
      rw [Equiv.apply_symm_apply]
      exact Fin.ext rfl
    simp [Function.comp_def,he]
  · rw [ite_eq_right (fun h => ((counts_iff ..).mp h.2 |> hc)),ite_eq_right hc]

/-- Logarithmically many bits per scalar suffice for the unique joint report.
The bank uses one stride per copy and a single collection of count words. -/
theorem sum_scan {copies : ℕ} (sites : List N.Site) (table : N.Tables F)
    (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits) :
    let w := Nat.clog 2 (copies*sites.length+1)
    (∑ c, scan N sites table w a x c) = ∏ i : Fin copies, (sites.map (N.read table (a i) (x i))).prod := by
  intro w
  obtain ⟨c₀,h₀,unique⟩ := unique_claims N sites table w (Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) _)) a x
  let good (c : Fin (Fintype.card F) → Fin w → Bool) := ∀ j, (ids N sites table a x).count j.val = ((wordBits w).symm (c j)).val
  have eqc c : good c ↔ c = c₀ := ⟨fun h => unique c ((counts_iff ..).mpr h),fun h => h ▸ (counts_iff ..).mp h₀⟩
  have eqv c : scan N sites table w a x c = if c = c₀ then ∏ i : Fin copies, (sites.map (N.read table (a i) (x i))).prod else 0 := by
    simpa only [← eqc] using scan_claims N sites table w a x c
  simp [eqv]

end FieldDirectory.Copies

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteCellCopiesContraction
section
/-! # Cellwise tensor contraction with shared site directories

At an original cell, every bottom copy uses the same literal site table.
Reindexing the independent internal wires and the actual assigned site lists
expresses the complete tensor power by one joint checked report per cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldDirectory.Copies

open Crossing
open scoped BigOperators Classical
open private siteList_prod from OAI.Fused.B0225x0

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {F : Type*} [Field F] [Fintype F] {copies : ℕ}

omit [Field F] in
/-- A degree-three site contributes its table once, even when the copy count is zero.
The expanded visit count determines only the width of the scalar reports. -/
theorem directory_layout (sites : List N.Site) (table : N.Tables F) (copies w : ℕ) :
    (directory N sites table copies w).boxes = [sites.map (factor N table)] ∧
    (directory N sites table copies w).records = [.box 0 0 copies (Fintype.card (Wire N))] ∧
    ((directory N sites table copies w).reportedCounts.map List.length).sum = Fintype.card F * w := by
  simp [directory,List.map_ofFn,Function.comp_def]

omit [Field F] in
/-- Every reported bit lies below the total linear lane bank plus the joint report
width, independent of the number of times any literal table is visited. -/
theorem claimAddress_lt (copies w : ℕ) (v : Fin (Fintype.card F)) (i : Fin w) :
    claimAddress N copies w v i < width N copies + Fintype.card F*w :=
  by simpa only [claimAddress,Nat.mul_comm w (Fintype.card F)] using Nat.add_lt_add_left (finProdFinEquiv (i,v)).isLt (width N copies)

variable {Cell : Type} [Fintype Cell] (cell : N.Site → Cell)

omit [Fintype Cell] in
/-- One joint report at a cell recovers the entries on exactly that cell's actual sites. -/
theorem sum_scan_cell (table : N.Tables F) (a : Fin copies → N.Assignment) (x : Fin copies → Ports bits)
    (v : Cell) :
    let sites := siteList N cell v
    (∑ c, scan N sites table (Nat.clog 2 (copies*sites.length+1)) a x c) =
      ∏ i : Fin copies, ∏ s : {s : N.Site // cell s = v}, N.read table (a i) (x i) s.val := by
  intro sites
  rw [sum_scan]
  exact Finset.prod_congr rfl fun i _ => siteList_prod N cell table (a i) (x i) v

/-- The complete tensor power on independent external ports, summed over the actual
internal cable assignments with exactly one physically checked count tuple per cell. -/
theorem value_by_cells (table : N.Tables F) (x : Fin copies → Ports bits) :
    (∏ i : Fin copies, N.value table (x i)) =
      ∑ a : Fin copies → N.Assignment, ∏ v : Cell,
        let sites := siteList N cell v
        ∑ c, scan N sites table (Nat.clog 2 (copies*sites.length+1)) a x c := by
  unfold Network.value
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a _
  calc
    _ = ∏ i : Fin copies, ∏ v : Cell, ∏ s : {s : N.Site // cell s = v}, N.read table (a i) (x i) s.val :=
      Finset.prod_congr rfl fun i _ => (Fintype.prod_fiberwise cell (N.read table (a i) (x i))).symm
    _ = ∏ v : Cell, ∏ i : Fin copies, ∏ s : {s : N.Site // cell s = v}, N.read table (a i) (x i) s.val :=
      Finset.prod_comm
    _ = _ := Finset.prod_congr rfl fun v _ => (sum_scan_cell N cell table a x v).symm

end FieldDirectory.Copies

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteDiagonalCellTracePower
section
/-! # A terminal field return for the cell multiplicity scanner

The scanner multiplies field factors along its deterministic count-bit loop.
The compiled finite control carries this accumulator into its sole possible
successful native terminal. At a nonzero output the consumed choice tape is empty.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace

open VPVNP.RAMTape CellMacro.StackTape TeamPrivateTape

private theorem deterministicLeaves {K Q : Type} [DecidableEq K] {V : Type*}
    (C : StackCode K Q) (weight : Q → V) (hd : ∀ q l r, C q ≠ .choose l r) (fuel : ℕ) (q : Q) (s : Stacks K) :
    FieldReplay.leaves C weight fuel q s = ∅ ∨ ∃ v, FieldReplay.leaves C weight fuel q s = {([],v)} := by
  classical
  induction fuel generalizing q s with
  | zero => exact Or.inl rfl
  | succ t ih =>
    rw [FieldReplay.leaves]
    cases h : C q with
    | push | pop | goto => exact ih _ _
    | choose l r => exact (hd q l r h).elim
    | halt b => cases b <;> simp

private theorem nonzero_deterministic_return {K Q : Type} [DecidableEq K] {F : Type*} [Field F]
    (C : StackCode K Q) (weight : Q → F) (hd : ∀ q l r, C q ≠ .choose l r) (fuel : ℕ) (q : Q) (s : Stacks K)
    (bs : List Bool) {z : F} (hz : z ≠ 0) :
    (bs,z) ∈ FieldReplay.leaves C weight fuel q s ↔ bs = [] ∧ z = FieldStack.paths C weight fuel q s := by
  rw [FieldReplay.paths_eq_sum]
  rcases deterministicLeaves C weight hd fuel q s with h | ⟨v,h⟩ <;> simp [h,hz]

variable {F : Type*} [Field F] [Fintype F] {k : ℕ}

/-- The weighted scanner becomes a finite, deterministic program with an actual field ID
in its terminal state. The accumulator starts at the ID of one. -/
noncomputable def powerCode (v : Fin k → F) :=
  FieldStack.productCode (FieldPowers.program v) FieldPowers.factor

/-- Scalar emitted on the private machine's accepting terminal. -/
noncomputable def powerOutput (q : FieldStack.ProductState (FieldPowers.State k (Fintype.card F)) F) :=
  FieldStack.productOutput FieldPowers.factor (fun _ => 1) q

private theorem powerDeterministic (v : Fin k → F) (q l r) : powerCode v q ≠ .choose l r := by
  rcases q with ⟨q,a⟩
  cases q with
  | visit left => by_cases h : left.val = 0 <;> simp [powerCode,FieldStack.productCode,FieldPowers.program,h,StackOp.rename]
  | read | useBit => simp [powerCode,FieldStack.productCode,FieldPowers.program,StackOp.rename]

/-- At the physical two-tick compilation clock and fixed scalar table, exactly the empty
private tape can return a nonzero product, and the product equals the decoded field powers. -/
theorem power_native_return (v : Fin k → F) (t : Fin k → SymbolTape (Option Bool)) (bs : List Bool)
    {z : F} (hz : z ≠ 0) :
    let counts := values (Equiv.refl (Fin k)) t
    let fuel := 1 + ∑ i, (2*(counts i).length+2)
    let start : FieldStack.ProductState (FieldPowers.State k (Fintype.card F)) F :=
      (.visit (Fin.last k),Fintype.equivFin F 1)
    FieldSelect.nativeReturn (table (Equiv.refl (Fin k)) (powerCode v) (fun _ => false)) none
      (terminalOutput powerOutput) (2*fuel) (.ready start) t bs = some z ↔
      bs = [] ∧ z = ∏ i, v i ^ FieldPowers.digits (counts i) := by
  intro counts fuel start
  rw [nativeReturn_iff,nonzero_deterministic_return _ _ (powerDeterministic v) _ _ _ _ hz]
  have h := FieldStack.productCode_value (FieldPowers.program v) FieldPowers.factor (fun _ => 1)
    fuel (.visit (Fin.last k)) counts (1 : F)
  change FieldStack.paths (powerCode v) powerOutput fuel start counts = _ at h
  rw [one_mul, FieldPowers.evaluate] at h
  rw [h]

end FiniteDiagonal.CellTrace

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteLocalCellScan
section
/-! # Sparse finite-field scans on the actual one-cell network

The private wire bank contains exactly the internal cable words of this cell.
The crossing and original external words are supplied at its boundary. One
joint tuple of reported field multiplicities is summed for the whole bundle.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteLocalCell
open Crossing FieldDirectory
open scoped BigOperators Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  {Cell : Type} [Fintype Cell] [DecidableEq Cell] (cell : N.Site → Cell) (c : Cell)

/-- The physical enumeration of every actual fine site inside this one public cell. -/
noncomputable def siteList : List (network N cell c).Site :=
  List.ofFn (Fintype.equivFin (network N cell c).Site).symm

omit [Fintype P] [Fintype Cell] in
/-- Site enumeration includes every local factor once, including when there are none. -/
theorem siteList_prod {A : Type*} [CommMonoid A] (f : (network N cell c).Site → A) :
    ((siteList N cell c).map f).prod = ∏ s, f s := by
  rw [siteList, List.map_ofFn, List.prod_ofFn]
  exact (Fintype.equivFin (network N cell c).Site).symm.prod_comp f

variable {F : Type*} [Field F] [Fintype F]
  (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) (table : N.Tables F)

/-- At fixed boundary data, summing both the private wire assignments and the
literal finite-field report recovers the exact entry of the cell's tensor. -/
theorem sum_scan_cellTables (a : ∀ e : Boundary N cell c, Fin (N.width e.val.val) → Bool)
    (x : ∀ p : External N cell c, Fin (bits p.val) → Bool) :
    let sites := siteList N cell c
    let w := Nat.clog 2 (sites.length + 1)
    (∑ z : (network N cell c).Assignment, ∑ report : Fin (Fintype.card F) → Fin w → Bool,
      FieldDirectory.scan (network N cell c) sites (tables N cell c table) w z (ports N cell c a x) report) =
      N.cellTables cell position table c a x := by
  dsimp only
  rw [← value_eq_cellTables N cell c position table a x]
  unfold Network.value
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro z _
  exact (FieldDirectory.sum_scan _ _ _ _ (Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) _)) z _).trans
    (siteList_prod N cell c _)

/-- Repeated copies share one physical directory and a single set of subtotal
words. Summing those words and all independent private assignments recovers
the product of the original cell entries on their supplied boundary data. -/
theorem sum_copies_scan_cellTables {copies : ℕ}
    (a : Fin copies → ∀ e : Boundary N cell c, Fin (N.width e.val.val) → Bool)
    (x : Fin copies → ∀ p : External N cell c, Fin (bits p.val) → Bool) :
    let sites := siteList N cell c
    let w := Nat.clog 2 (copies * sites.length + 1)
    (∑ z : Fin copies → (network N cell c).Assignment, ∑ report : Fin (Fintype.card F) → Fin w → Bool,
      Copies.scan (network N cell c) sites (tables N cell c table) w z
        (fun i => ports N cell c (a i) (x i)) report) =
      ∏ i : Fin copies, N.cellTables cell position table c (a i) (x i) := by
  dsimp only
  let M := network N cell c
  let T := tables N cell c table
  let X (i : Fin copies) := ports N cell c (a i) (x i)
  let f (i : Fin copies) (z : M.Assignment) := ∏ v : M.Site, M.read T z (X i) v
  calc
    _ = ∑ z : Fin copies → M.Assignment, ∏ i : Fin copies, f i (z i) := by
      apply Finset.sum_congr (Finset.ext fun _ => by simp)
      intro z _
      exact (Copies.sum_scan M _ T z X).trans (Finset.prod_congr rfl fun i _ => siteList_prod N cell c _)
    _ = ∏ i : Fin copies, ∑ z : M.Assignment, f i z := (Fintype.prod_sum f).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      rw [← value_eq_cellTables N cell c position table (a i) (x i)]
      unfold Network.value
      apply Finset.sum_congr (Finset.ext fun _ => by simp)
      intro z _
      apply Finset.prod_congr (Finset.ext fun _ => by simp)
      intro v _
      rfl

end FiniteLocalCell

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamSiteConsistencyMemory
section
/-! # Native memory correctness of the actual per-site sorting rows

The full bit-level input is concatenated once in real-processor order. Initial writes
use time zero, and all later guesses are checked against that same mutable memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP RAMTape RAMSerialization TeamRAM TeamEventRecords
open BurstRAM (Word Memory)
open TeamProbeEmit (widen widenRecord widenAccess)
open TeamContraction.Wires TeamTapeSorting TeamTapeInputRoute.Verify
variable {w r k e : ℕ}

/-- All input words in chronological address order, including each processor's program
prefix and exterior pins. -/
def inputMemory (w : ℕ) (input : Fin r → List Bool) : Memory w :=
  let bits := (List.ofFn input).flatten
  RAMMemory.initialMemory bits.length (TeamTapeInputEmit.headerWord w bits)

/-- Actual native access sequence, zero-extended onto the doubled-phase sorter. -/
def actions (input : Fin r → List Bool) (blocks : Fin r → List (Event w)) :
    List (TeamRecords.Access (Word (w+1))) :=
  let bits := (List.ofFn input).flatten
  (TeamTranscript.accesses Event.action bits.length (TeamTapeInputEmit.headerWord w bits)
    (List.ofFn blocks).flatten).map widenAccess

private theorem widen_probes (hw : 0 < w) (a : ℕ) (bits : List Bool) :
    (TeamTapeInputEmit.probes w a bits).map widenRecord = TeamTapeInputEmit.probes (w+1) a bits := by
  have hh : 1 < 2^w := Nat.one_lt_two_pow hw.ne'
  have one (b : Bool) : widen (TeamTapeInputEmit.word w b.toNat) = TeamTapeInputEmit.word (w+1) b.toNat := by
    apply Fin.ext
    change b.toNat % 2^w = b.toNat % 2^(w+1)
    rw [Nat.mod_eq_of_lt (by have := b.toNat_le; omega), Nat.mod_eq_of_lt (by have := b.toNat_le; rw [pow_succ]; omega)]
  induction bits generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [TeamTapeInputEmit.probes,List.map_cons,ih]
    exact congrArg (· :: TeamTapeInputEmit.probes (w+1) (a+1) bs)
      (show widenRecord (TeamTapeInputEmit.probe w a b) = TeamTapeInputEmit.probe (w+1) a b from
        by exact congrArg (TeamRecords.Record.mk a 0 (0 : Word (w+1))) (one b))

private theorem chronological (hw : 0 < w) (input : Fin r → List Bool) (blocks : Fin r → List (Event w)) :
    chronology input blocks =
      ((TeamTapeInputEmit.probes w 0 (List.ofFn input).flatten) ++ historyFields 1 (List.ofFn blocks).flatten).map widenRecord := by
  simp only [chronology,List.map_append,widen_probes hw]

/-- Every emitted field is an admissible claim for its own native access. The times of
the claims are exactly the ordered logical times, including all time-zero writes. -/
theorem chronology_spec {S : Type*} (hw : 0 < w) (input : Fin r → List Bool) (blocks : Fin r → List (Event w))
    {P : S → Instr w S} {s : S} (loc : Local P s (List.ofFn blocks).flatten) :
    TeamRecords.Matches (actions input blocks) (chronology input blocks) ∧ TeamRecords.Timed (actions input blocks) := by
  let bits := (List.ofFn input).flatten
  let es := (List.ofFn blocks).flatten
  let h := TeamTapeInputEmit.headerWord w bits
  rw [chronological hw, actions]
  refine ⟨TeamProbeEmit.matches_widen ?_,(TeamProbeEmit.timed_widen_iff _).mpr (TeamTranscript.accesses_timed ..)⟩
  change TeamRecords.Matches (TeamRecords.initialization bits.length h ++ TeamTranscript.probes Event.action 1 es) _
  rw [TeamTapeInputEmit.probes_initialization]
  exact List.rel_append (TeamRecords.matches_transcript ..) (history_spec 1 es (arity_of_local loc)).1

/-- A full widened transcript agrees with the proposed physical fields exactly when
the register path used the actual RAM words initialized by the real raw input. -/
theorem chronology_eq_transcript_iff {S : Type*} (hw : 0 < w) (input : Fin r → List Bool)
    (blocks : Fin r → List (Event w)) {P : S → Instr w S} {s : S}
    (loc : Local P s (List.ofFn blocks).flatten) :
    chronology input blocks = TeamRecords.transcript (fun _ => 0) (actions input blocks) ↔
      Correct (inputMemory w input) (List.ofFn blocks).flatten := by
  let bits := (List.ofFn input).flatten
  let es := (List.ofFn blocks).flatten
  let h := TeamTapeInputEmit.headerWord w bits
  rw [chronological hw,actions,TeamProbeEmit.widen_transcript_iff,TeamTranscript.accesses,
    TeamTapeInputEmit.probes_initialization,TeamRecords.transcript_initialization]
  have start := TeamRecords.transcript_initialization bits.length h []
  simp only [List.append_nil,TeamRecords.transcript] at start
  rw [start,List.append_right_inj]
  exact history_eq_transcript_iff loc _ _

/-- The complete interior bit assignment is unique for each locally valid path on
true memory and a fixed handoff chain. This uses the actual initialized and appended
physical rows, and all virtual sort blocks are checked on their real owners. -/
theorem unique_links_iff_native {S : Type*} (hr : 0 < r) (hw : 2 ≤ w+1)
    (hc : 2^(Nat.clog 2 r)*2^e < 2^(w+1)) (input : Fin r → List Bool) (blocks : Fin r → List (Event w))
    (frames : Fin (r-1) → TeamTapeHandoff.Frame w k)
    (hi : ∀ j, 2*(TeamTapeInputEmit.rowStart input j + (input j).length) ≤ 2^(w+1))
    (hf : ∀ j, ∀ z ∈ rowFields input blocks j, ProbeFits z)
    (hfit : ∀ j, 2*(rowFields input blocks j).length ≤ 4*2^e)
    {P : S → Instr w S} {s : S} (loc : Local P s (List.ofFn blocks).flatten) :
    let x := rowInput e (padRows (realRows input blocks))
    (∃! links : Edge r k w e (w+1) → Bool,
      (∀ j, List.ofFn ((edgeEquiv links).1 j) = (frames j).bits) ∧
        ∀ j, ownerValid hw hc (edgeEquiv links).2 x (primary j) (secondary j)) ↔
      execute P s (inputMemory w input) ((List.ofFn blocks).flatten.map Event.choices) = some (List.ofFn blocks).flatten := by
  have positive : 0 < w := by omega
  have he : realRows input blocks = fun j => packRow (rowFields input blocks j) (hf j) := by
    funext j; exact realRows_eq_packRow _ _ _ (hi j) (hf j)
  obtain ⟨hm,ht⟩ := chronology_spec positive input blocks loc
  dsimp only
  have h := unique_interior_iff hr hw hc frames _ hf hfit hm ht (chronology_perm input blocks)
  dsimp only at h
  rw [he,h,
    chronology_eq_transcript_iff positive input blocks loc,execute_iff]
  exact ⟨fun correct => ⟨loc,correct,rfl⟩, fun h => h.2.1⟩

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamSiteConsistencyInterior
section
/-! # Individual raw assignments of the team interior

All physical successor, sort-send and boundary bits of a locally replayed block trace
are tested on their real owners. The individual assignment passes exactly when it is
the native one and the trace uses true RAM memory at every guessed word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP RAMTape RAMSerialization TeamRAM TeamContraction.Wires TeamTapeSorting TeamTapeInputRoute.Verify
open BurstRAM (Word Memory)
variable {w r k e : ℕ}

/-- The actual globally addressed physical sorting array of the emitted processor rows. -/
def array (e : ℕ) (input : Fin r → List Bool) (blocks : Fin r → List (Event w)) :=
  rowInput e (padRows (realRows input blocks))

private theorem occupied_perm (input : Fin r → List Bool) (blocks : Fin r → List (Event w))
    (hi : ∀ j, 2*(TeamTapeInputEmit.rowStart input j + (input j).length) ≤ 2^(w+1))
    (hf : ∀ j, ∀ z ∈ rowFields input blocks j, ProbeFits z)
    (size : ∀ j, (realRows input blocks j).length ≤ 4*2^e) :
    ((chronology input blocks).flatMap TeamRecords.pair).Perm
      (occupied ((2+e)+Nat.clog 2 r) (array e input blocks)) := by
  have cap (v) : (padRows (realRows input blocks) v).length ≤ 4*2^e := by
    by_cases h : v.val < r
    · simpa [padRows,h] using size ⟨v.val,h⟩
    · simp [padRows,h]
  have decode (j) : (realRows input blocks j).map WordRecord.record =
      (rowFields input blocks j).flatMap TeamRecords.pair := by
    rw [realRows_eq_packRow _ _ j (hi j) (hf j),packRow_decode]
  rw [array,occupied_rowInput _ cap,flatten_padRows,List.map_flatten]
  have flat : ((List.ofFn (rowFields input blocks)).flatten.flatMap TeamRecords.pair) =
      ((List.ofFn (realRows input blocks)).map (List.map WordRecord.record)).flatten := by
    simp only [List.flatMap_def,List.map_flatten,List.map_ofFn,Function.comp_def,decode,List.flatten_flatten]
  rw [←flat]
  exact (chronology_perm input blocks).flatMap fun _ _ => .refl _

/-- The predicate tested at all real owners for the physically shared edges of one
team, including the possible second virtual block. -/
def OwnerChecks (hw : 2 ≤ w+1) (hc : 2^(Nat.clog 2 r)*2^e < 2^(w+1))
    (input : Fin r → List Bool) (blocks : Fin r → List (Event w))
    (frames : Fin (r-1) → TeamTapeHandoff.Frame w k) (links : Edge r k w e (w+1) → Bool) : Prop :=
  (∀ j, List.ofFn ((edgeEquiv links).1 j) = (frames j).bits) ∧
    ∀ j, ownerValid hw hc (edgeEquiv links).2 (array e input blocks) (primary j) (secondary j)

/-- For an arbitrary assignment, the real owner checks determine *every* interior
bit and recover precisely the true native computation. The bounds are on the original
word clock and the actual inputs and emitted buffers. -/
theorem ownerChecks_iff_execute {S : Type*} (hr : 0 < r) (hw : 2 ≤ w+1)
    (hc : 2^(Nat.clog 2 r)*2^e < 2^(w+1)) (input : Fin r → List Bool) (blocks : Fin r → List (Event w))
    (frames : Fin (r-1) → TeamTapeHandoff.Frame w k) (links : Edge r k w e (w+1) → Bool)
    {P : S → Instr w S} {s : S} (loc : Local P s (List.ofFn blocks).flatten)
    (time : 1+RAMBuckets.cost (fun z => z.action.extra) (List.ofFn blocks).flatten ≤ 2^w)
    (header : (List.ofFn input).flatten.length ≤ 2^w)
    (size : ∀ j, (realRows input blocks j).length ≤ 4*2^e) :
    OwnerChecks hw hc input blocks frames links ↔
      links = canonicalLinks hw frames (array e input blocks) ∧
      execute P s (inputMemory w input) ((List.ofFn blocks).flatten.map Event.choices) = some (List.ofFn blocks).flatten := by
  have positive : 0 < w := by omega
  obtain ⟨hm,ht⟩ := chronology_spec positive input blocks loc
  have perm := occupied_perm input blocks (row_input_size input header)
    (rowFields_fit input blocks loc time header) size
  rw [OwnerChecks,valid_links_iff hr hw hc frames _ hm ht perm links,
    chronology_eq_transcript_iff positive input blocks loc,execute_iff]
  tauto

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamSiteLayout
section
/-! # Shared physical port layout of a signed processor

The raw input parser and the RAM callbacks use the same record buffer. Public words
are loaded directly into the ISA and meter destinations. Interior fields and the
first processor's public register frame are cut from their actual source streams.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Layout

open VPVNP BurstRAM RAMTape

variable {r k d w : ℕ}

/-- Physical port families of the entire processor, including both virtual sorting lanes. -/
inductive Port (r k d : ℕ) where
  | route (p : TeamTapeInputRoute.Verify.Port)
  | work (p : TeamSite.Port r k d)
  | incoming | outgoing | width | tag | pc | tmp | payload
  | frameWidth | unused
  deriving DecidableEq, Fintype

/-- Parser, initialization emitter and physical routing bank. -/
abbrev entry (p : TeamTapeInput.Entry.Port) : Port r k d := .route (.inr (.entry p))

/-- All initialized and runtime probe records share these exact stacks. -/
abbrev buffer (p : RecordBuffer.Port) : Port r k d := entry (.inr (.emit (.buffer p)))

/-- RAM simulation uses the input parser's buffer and separate registers everywhere else. -/
def site : TeamSite.Port r k d → Port r k d
  | .burst (.probe (.buffer p)) => buffer p
  | p => .work p

/-- Replacing the buffer by its physical alias preserves distinct work locations. -/
theorem site_injective : Function.Injective (site (r := r) (k := k) (d := d)) := by
  let back (p : Port r k d) : TeamSite.Port r k d := match p with
    | .route (.inr (.entry (.inr (.emit (.buffer i))))) => TeamSite.probe (.buffer i)
    | .work i => i
    | _ => .high
  apply Function.LeftInverse.injective (g := back)
  rintro (i|i|i|_|_|i) <;> first | rfl | (cases i <;> first | rfl | (rename_i j; cases j <;> rfl))

/-- The physical stream at the beginning of the local input tape. -/
abbrev input : Port r k d := entry (.inl (.cut .input))

/-- Remainder of the public literal before the exterior inputs and pin positions. -/
abbrev metadata : Port r k d := .route (.inr TeamTapeInputRoute.metadata)

/-- The unmodified team interior segment cut from the raw input. -/
abbrev incident : Port r k d := .route (.inr TeamTapeInputRoute.source)

/-- The eight words initialize the block and global caps, burst cap, persistent zero
registers, and the three literal meter registers. All belong to the pinned public prefix. -/
def headerWords (H limit max : Word w) : Fin 8 → Word w := ![H,limit,max,0,0,0,1,0]

/-- RAM parameters followed by the startup controller's public constants. -/
def parameters (pub : Fin k → Word w) (H limit max : Word w) : Fin (k+8) → Word w :=
  Fin.append pub (headerWords H limit max)

private def clockPort (p : TeamLocalClock.Port r k) : Port r k d := .work (.clock p)

private def headerPort : Fin 8 → Port r k d :=
  ![clockPort (.meter (.reg 0)),clockPort (.meter (.reg 1)),clockPort .maxBurst,
    clockPort (.isa .persistent),clockPort (.meter .persistent),clockPort (.meter (.reg 3)),
    clockPort (.meter (.reg 4)),clockPort (.meter (.reg 5))]

/-- Physical destinations of all the words read by the fixed startup routine. -/
def paramPort : Fin (k+8) → Port r k d :=
  Fin.append (fun i => clockPort (.isa (.pub i))) headerPort

/-- One physical installation of the literal-word decoder. -/
def publicPort : TeamPublicStartup.Port (k+8) → Port r k d
  | .inl p => entry p
  | .inr (.pub i) => paramPort i
  | .inr .input => .unused
  | .inr .width => .width
  | .inr .tmp => .tmp

private def backHeader (p : TeamLocalClock.Port r k) : Option (Fin (k+8)) :=
  match p with
  | .isa (.pub i) => some (i.castAdd 8)
  | .meter (.reg i) => some ((![0,1,0,5,6,7] i : Fin 8).natAdd k)
  | .maxBurst => some ((2 : Fin 8).natAdd k)
  | .isa .persistent => some ((3 : Fin 8).natAdd k)
  | .meter .persistent => some ((4 : Fin 8).natAdd k)
  | _ => none

/-- The physical decoder has exactly one destination per fixed public register. -/
theorem publicPort_injective : Function.Injective (publicPort (r := r) (k := k) (d := d)) := by
  let back (p : Port r k d) : TeamPublicStartup.Port (k+8) := match p with
    | .route (.inr (.entry q)) => .inl q
    | .width => .inr .width
    | .tmp => .inr .tmp
    | .work (.clock q) => (backHeader q).elim (.inr .input) (fun i => .inr (.pub i))
    | _ => .inr .input
  apply Function.LeftInverse.injective (g := back)
  rintro (p | p)
  · rfl
  · cases p with
    | pub i =>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp [publicPort,paramPort,Fin.append,clockPort,back,backHeader]
      · fin_cases j <;> simp [publicPort,paramPort,Fin.append,headerPort,clockPort,back,backHeader]
    | _ => rfl

end TeamSite.Layout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamSiteLayoutFrames
section
/-! # Cutting raw register handoffs from a signed processor tape

The first processor reads a pinned initial frame from the literal. Every later processor
reads its predecessor frame from the incident interior bits. Every processor with a
successor reads its proposed outgoing frame from the same stream. The sorter receives
the remaining bytes in their original order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Layout

open VPVNP BurstRAM RAMTape

variable {r k d w : ℕ}

/-- One tag and one word each for the PC, the registers, and the elapsed clock. -/
def frameSize (r w : ℕ) := 1+(r+2)*w

local notation "P" => Port r k d

private def marks : ℕ → FiniteRoutine P
  | 0 => .ofRoutine { entry := (), code := fun _ => .push .frameWidth true none }
  | n+1 => (WordCopy.mapWord .tmp .frameWidth (fun _ => true) .width).followedBy (marks n)

private theorem marks_runs (n : ℕ) (s : Stacks P) (ht : s .tmp = []) :
    (marks n).Runs (n*(5*(s .width).length+2)+1) s
      (Function.update s .frameWidth (List.replicate (1+n*(s .width).length) true ++ s .frameWidth)) := by
  induction n generalizing s with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero, List.replicate_one, List.singleton_append]
    exact .cons (.push rfl) (.nil ..)
  | succ n ih =>
    let L := (s .width).length
    let mid := Function.update s .frameWidth (List.replicate L true ++ s .frameWidth)
    have h₁ : (WordCopy.mapWord .tmp .frameWidth (fun _ => true) .width).Runs (5*L+2) s mid := by
      simpa [mid,L,List.map_const'] using WordCopy.mapWord_run (.tmp : P) .frameWidth (fun _ => true)
        (show (Port.width : P) ≠ .tmp by intro e; cases e) (by intro e; cases e)
        (by intro e; cases e) s ht
    have h₂ := ih mid (by simpa [mid] using ht)
    change (marks n).Runs (n*(5*L+2)+1) mid
      (Function.update mid .frameWidth (List.replicate (1+n*L) true ++ mid .frameWidth)) at h₂
    change (marks (n+1)).Runs ((n+1)*(5*L+2)+1) s
      (Function.update s .frameWidth (List.replicate (1+(n+1)*L) true ++ s .frameWidth))
    rw [show (n+1)*(5*L+2)+1 = (5*L+2)+(n*(5*L+2)+1) by ring,
      show 1+(n+1)*L = (1+n*L)+L by ring, List.replicate_add, List.append_assoc]
    simpa only [marks,mid,Function.update_idem,Function.update_self] using h₁.followedBy h₂

/-- Prepare a reusable unary frame width from the measured logical word width. -/
def frameMarks : FiniteRoutine P := marks (r+2)

/-- The constructor uses one marker per tag or word bit, independent of all frame values. -/
theorem frameMarks_runs (s : Stacks P) (hw : (s .width).length = w)
    (hs : s .frameWidth = []) (ht : s .tmp = []) :
    frameMarks.Runs ((r+2)*(5*w+2)+1) s
      (Function.update s .frameWidth (List.replicate (frameSize r w) true)) := by
  simpa only [frameMarks,frameSize,hw,hs,List.append_nil] using marks_runs (r+2) s ht

/-- Whether a physical frame is supplied as public initialization, predecessor data,
or a candidate successor. -/
inductive FrameSource | literal | previous | next
  deriving DecidableEq

/-- The physical field supplying this frame. -/
def FrameSource.source : FrameSource → P
  | .literal => metadata
  | .previous | .next => incident

/-- The endpoint checker consumes predecessor and successor data on distinct stacks. -/
def FrameSource.dest : FrameSource → P
  | .literal | .previous => .incoming
  | .next => .outgoing

private def wordPorts (f : FrameSource) : SuccessorFields.WordPort → P
  | .input => f.source
  | .width => .frameWidth
  | .tmp => .tmp
  | .out => f.dest

private theorem wordPorts_injective (f : FrameSource) : Function.Injective (wordPorts (r := r) (k := k) (d := d) f) := by
  intro i j h; cases f <;> cases i <;> cases j <;> simp_all [wordPorts,FrameSource.source,FrameSource.dest]

/-- Consume exactly one fixed-size raw frame. Its tags and canonicality are checked by the
endpoint machine after extraction. -/
def takeFrame (f : FrameSource) : FiniteRoutine P :=
  FiniteRoutine.ofStackCode SuccessorFields.wordCode (wordPorts f) .collect (fun q => decide (q = .done))

/-- The extracted frame preserves every bit, including invalid payloads, and the route
stream now begins with the next field. -/
theorem takeFrame_runs (f : FrameSource) (s : Stacks P) (data tail : List Bool)
    (hin : s f.source = data ++ tail) (hw : s .frameWidth = List.replicate data.length true)
    (ht : s .tmp = []) (he : s f.dest = []) :
    (takeFrame f).Runs (6*data.length+2) s
      (Function.update (Function.update s f.source tail) f.dest data) := by
  let small := s ∘ wordPorts f
  unfold takeFrame
  apply FiniteRoutine.runs_ofStackCode_framed (wordPorts_injective f)
    (src := SuccessorFields.wordCode) (normal := fun q => decide (q = .done)) (entry := .collect)
    (exit := .done) rfl rfl (fun q h => by obtain rfl := of_decide_eq_true h; rfl)
    (SuccessorFields.word_runs small data tail hin hw ht) (fun _ => rfl)
  · intro q
    cases f <;> cases q <;> simp_all [small,wordPorts,FrameSource.source,FrameSource.dest]
  · intro p h
    have hi := Ne.symm (h .input)
    have ho := Ne.symm (h .out)
    simp only [wordPorts] at hi ho
    simp [hi,ho]

end TeamSite.Layout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamPrivateMeterReset
section
/-! # Restoring the physical private clock at the beginning of each call

The caller retains one trusted unary template. The routine copies it into an empty
loader, restores the template, and spreads the encoded clock symbol across the
right stacks of the added native tape. The first clock symbol remains in finite control.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateMeterReset

open VPVNP RAMTape
variable {g : ℕ}

/-- The two copy ports and the existing first-symbol loader's ports. -/
inductive Port (g : ℕ) where
  | template
  | copyScratch
  | loader (p : TeamPrivateInput.Port g)
  deriving DecidableEq, Fintype

/-- Copy the number of trusted remaining steps and restore the original template. -/
def copy (g : ℕ) : FiniteRoutine (Port g) :=
  FiniteRoutine.ofRoutine (Tally.copyAdd .template (.loader .raw) .copyScratch)

private def source (g N : ℕ) : Tally.State (Port g)
  | .template => N
  | _ => 0

/-- The initial physical port image for a fresh call, with all clock-private scratch empty. -/
def initial (g N : ℕ) : Stacks (Port g) := Tally.encode (source g N)

private def copied (g N : ℕ) : Stacks (Port g) :=
  Tally.encode (Function.update (source g N) (.loader .raw) N)

/-- The terminal physical stacks: the original template, empty scratch, and the encoded
right neighbors of the unary timer. The left timer stacks are outside this port set. -/
def filled (markBits : Fin g → Bool) (N : ℕ) : Stacks (Port g)
  | .template => List.replicate N true
  | .loader (.lane j) => List.replicate (N-1) (markBits j)
  | _ => []

/-- Fixed finite control that performs the copy followed by loading the unary symbols. -/
abbrev State (g : ℕ) := (copy g).State ⊕ TeamPrivateInput.State g

/-- On completion of the unary copy, the original clock-symbol input loader takes
control and records the first symbol in its finite state. -/
def code (markBits : Fin g → Bool) : StackCode (Port g) (State g)
  | .inl q => ((copy g).body.code q).rename id (Option.elim · (.inr .start) Sum.inl)
  | .inr q => (TeamPrivateInput.code (fun _ => markBits) q).rename Port.loader Sum.inr

/-- Entry to the native clock reset fragment. -/
def entry (g : ℕ) : State g := .inl (copy g).body.entry

/-- Exact physical reset steps, independent of the macro input and choices. -/
def steps (g N : ℕ) := (5*N+2) + ((g+4)*(N-1)+3)

private theorem copy_runs (g N : ℕ) : (copy g).Runs (5*N+2) (initial g N) (copied g N) := by
  have run := Tally.copyAdd_runs (.template : Port g) (.loader .raw) .copyScratch
    (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (source g N) rfl
  change (copy g).Runs (5*N+2) (initial g N) (Tally.encode (Function.update (source g N) (.loader .raw) (0+N))) at run
  simpa only [Nat.zero_add,copied] using run

/-- An elementary finite reset preserving the original trusted template, with a
correct initial head marker on both empty and positive budgets. -/
theorem runs (markBits : Fin g → Bool) (N : ℕ) :
    StackRuns (code markBits) (steps g N) (entry g) (initial g N)
      (.inr (.done (List.replicate N true).head?)) (filled markBits N) := by
  let label (z : Option (copy g).State) : State g := z.elim (.inr .start) Sum.inl
  have row (q) (hc : ((copy g).body.standalone q).returns = false) :
      code markBits (label q) = ((copy g).body.standalone q).rename id label := by
    cases q with
    | none => contradiction
    | some q => rfl
  have first := (copy_runs g N).lift id Function.injective_id label (initial g N) row
  have ident (s : Stacks (Port g)) : installStacks id (initial g N) s = s := by
    funext i; exact installStacks_at Function.injective_id ..
  rw [ident,ident] at first
  have inj : Function.Injective (@Port.loader g) := fun _ _ => Port.loader.inj
  let word := List.replicate N true
  have body := (TeamPrivateInput.runs (fun _ => markBits) word).lift Port.loader inj
    (target := code markBits) Sum.inr (copied g N) (fun _ _ => rfl)
  have before (i : TeamPrivateInput.Port g) : copied g N (.loader i) =
      TeamPrivateInput.store word [] (fun _ => []) i := by
    cases i <;> simp [copied,source,Tally.encode,TeamPrivateInput.store,word]
  have after (i : TeamPrivateInput.Port g) : filled markBits N (.loader i) =
      TeamPrivateInput.store [] [] (fun j => word.tail.map fun _ => markBits j) i := by
    cases i with
    | raw | scratch => rfl
    | lane j => cases N <;> simp [filled,TeamPrivateInput.store,word,List.replicate_succ]
  have outside (p : Port g) (hp : ∀ i, Port.loader i ≠ p) : filled markBits N p = copied g N p := by
    cases p with
    | template | copyScratch => rfl
    | loader i => exact (hp i rfl).elim
  rw [installStacks_eq inj _ _ before,installStacks_frame inj after outside] at body
  have size : TeamPrivateInput.steps g word = (g+4)*(N-1)+3 := by cases N <;> simp [TeamPrivateInput.steps,word,List.replicate_succ]
  rw [size] at body
  exact first.trans body

/-- Embed the reset in the true clock-wrapped site. Its three temporary stacks
are disjoint from the real burst input and from every original private tape. -/
def wired (reg k m g : ℕ) : Port g → TeamClocked.Port (TeamSite.Layout.Port reg k ((m+1)*g))
  | .template => .tally .fuel
  | .copyScratch => .reader .tmp
  | .loader .raw => .reader .input
  | .loader .scratch => .reader .size
  | .loader (.lane j) => .user (TeamSite.Layout.site (.track (finProdFinEquiv ((0 : Fin (m+1)),j),true)))

/-- Distinct reset ports are distinct actual site stacks. -/
theorem wired_injective (reg k m g : ℕ) : Function.Injective (wired reg k m g) := by
  rintro (_ | _ | (_ | _ | i)) (_ | _ | (_ | _ | j)) eq <;> simp_all [wired,TeamSite.Layout.site]

/-- A linked reset on the physical processor leaves all unrelated processor stacks
untouched and replaces exactly the timer lane values. -/
theorem runs_wired {reg k m : ℕ} {Q : Type} (markBits : Fin g → Bool) (N : ℕ)
    (target : StackCode (TeamClocked.Port (TeamSite.Layout.Port reg k ((m+1)*g))) Q) (label : State g → Q)
    (s : Stacks (TeamClocked.Port (TeamSite.Layout.Port reg k ((m+1)*g))))
    (ready : ∀ i, s (wired reg k m g i) = initial g N i)
    (rows : ∀ q, (code markBits q).returns = false →
      target (label q) = (code markBits q).rename (wired reg k m g) label) :
    StackRuns target (steps g N) (label (entry g)) s (label (.inr (.done (List.replicate N true).head?)))
      (installStacks (wired reg k m g) s (filled markBits N)) := by
  have run := (runs markBits N).lift _ (wired_injective reg k m g) label s rows
  rwa [installStacks_eq (wired_injective reg k m g) _ _ ready] at run

end TeamPrivateMeterReset

end BorderVNP
end Computability
end OAI
end
