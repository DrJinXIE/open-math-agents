-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0079x1
import OAI.Fused.B0035ba
import OAI.Fused.B0082x2
import Mathlib.Data.List.Basic
import Mathlib.Data.List.NodupEquivFin

-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentOpenContraction
section
/-! # Coefficient contraction on the internal wires of a trivalent tree

All internal wires may use the same upper bound on their index dimensions.
A local ternary table vanishes outside its three original index ranges. Summing
over shared indices then gives the recursive evaluation at every boundary tuple.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical BigOperators

namespace PlanarPatch.TrivalentTree

variable {K V : Type*} {d : V → ℕ} {q i j D : ℕ}

/-- The input index at a leaf address. Values at addresses that are not leaves
are immaterial to contraction. -/
def leafRead (x : ∀ v, Fin (d v)) : {q : ℕ} → TrivalentTree K d q → List Bool → ℕ
  | _, .port v, [] => (x v).val
  | _, .branch _ l _, false :: p => leafRead x l p
  | _, .branch _ _ r, true :: p => leafRead x r p
  | _, _, _ => 0

/-- The index on the output of the subtree at an address. -/
def wireRead (t : TrivalentTree K d q) (x : ∀ v, Fin (d v)) (y : t.Role → Fin D)
    (p : List Bool) : ℕ :=
  if h : p ∈ t.branchAddresses then (y ⟨p, h⟩).val else t.leafRead x p

/-- Boundary and internal indices on the output of a subtree when the root is fixed. -/
def fixedRead (t : TrivalentTree K d q) (x : ∀ v, Fin (d v)) (c : Fin q)
    (y : t.InternalWire → Fin D) (p : List Bool) : ℕ :=
  if h0 : p = [] then c.val else
    if h : p ∈ t.branchAddresses then (y ⟨⟨p, h⟩, h0⟩).val else t.leafRead x p

variable [CommSemiring K]

/-- Zero-extension of a coefficient to ambient integer coordinates. -/
def BranchData.paddedCoeff (A : BranchData K d) (a b c : ℕ) : K :=
  if ha : a < A.q then if hb : b < A.i then if hc : c < A.j then
    A.coeff ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ else 0 else 0 else 0

/-- Product of the ternary coefficients for a complete assignment to the
outputs of all branches, including the root. -/
def roleProduct (t : TrivalentTree K d q) (x : ∀ v, Fin (d v))
    (y : t.Role → Fin D) : K :=
  ∏ v : t.Role, (t.branchAt v).paddedCoeff (t.wireRead x y v.val)
    (t.wireRead x y (v.val ++ [false])) (t.wireRead x y (v.val ++ [true]))

section
variable (B : TriTable K q i j) (l : TrivalentTree K d i) (r : TrivalentTree K d j)

/-- The output at the branch root and the assignments in the two subtrees
are independent. -/
def branchAssignments :
    ((branch B l r).Role → Fin D) ≃ Fin D × ((l.Role → Fin D) × (r.Role → Fin D)) where
  toFun y := (y (rootRole B l r), y ∘ leftRole B l r, y ∘ rightRole B l r)
  invFun z v := match branchRoleEquiv B l r v with
    | .inl _ => z.1
    | .inr (.inl a) => z.2.1 a
    | .inr (.inr b) => z.2.2 b
  left_inv y := by
    funext v
    obtain ⟨⟨⟩ | (a | a), rfl⟩ := (branchRoleEquiv B l r).symm.surjective v <;> rfl
  right_inv z := rfl

omit [CommSemiring K] in
private theorem wireRead_root (x : ∀ v, Fin (d v)) (y : (branch B l r).Role → Fin D) :
    (branch B l r).wireRead x y [] = (y (rootRole B l r)).val := by
  simp [wireRead, rootRole]

omit [CommSemiring K] in
private theorem wireRead_left (x : ∀ v, Fin (d v)) (y : (branch B l r).Role → Fin D)
    (p : List Bool) :
    (branch B l r).wireRead x y (false :: p) = l.wireRead x (y ∘ leftRole B l r) p := by
  by_cases h : p ∈ l.branchAddresses <;> simp [wireRead, h, leafRead, leftRole]

omit [CommSemiring K] in
private theorem wireRead_right (x : ∀ v, Fin (d v)) (y : (branch B l r).Role → Fin D)
    (p : List Bool) :
    (branch B l r).wireRead x y (true :: p) = r.wireRead x (y ∘ rightRole B l r) p := by
  by_cases h : p ∈ r.branchAddresses <;> simp [wireRead, h, leafRead, rightRole]

private theorem roleProduct_branch (x : ∀ v, Fin (d v)) (y : (branch B l r).Role → Fin D) :
    (branch B l r).roleProduct x y =
    (BranchData.mk q i j B l r).paddedCoeff (y (rootRole B l r)).val
        (l.wireRead x (y ∘ leftRole B l r) []) (r.wireRead x (y ∘ rightRole B l r) []) *
      (l.roleProduct x (y ∘ leftRole B l r) * r.roleProduct x (y ∘ rightRole B l r)) := by
  unfold roleProduct
  rw [← (branchRoleEquiv B l r).symm.prod_comp]
  simp [Fintype.prod_sum_type, rootRole, leftRole, rightRole, wireRead_root, wireRead_left,
    wireRead_right, branchAt]

end

/-- Integrating two independent subtrees against a table is a double sum against
their output tensors. -/
private theorem sum_two_outputs
    {A B : Type*} [Fintype A] [Fintype B]
    (readL : A → ℕ) (readR : B → ℕ) (P : A → K) (Q : B → K)
    (L : Fin i → K) (R : Fin j → K)
    (hL : ∀ f : ℕ → K, (∑ a, f (readL a) * P a) = ∑ u, f u.val * L u)
    (hR : ∀ f : ℕ → K, (∑ b, f (readR b) * Q b) = ∑ v, f v.val * R v)
    (T : ℕ → ℕ → K) :
    (∑ a, ∑ b, T (readL a) (readR b) * (P a * Q b)) =
      ∑ u, ∑ v, T u.val v.val * L u * R v := by
  calc
    _ = ∑ a, (∑ v, T (readL a) v.val * R v) * P a := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← hR (T (readL a)), Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = ∑ u, (∑ v, T u.val v.val * R v) * L u := hL (fun z => ∑ v, T z v.val * R v)
    _ = _ := by
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      ring

/-- Summing over all role outputs, weighted at the root by an arbitrary test
function, recovers the recursive tree functional. -/
theorem sum_roleProduct (t : TrivalentTree K d q) (hb : t.Bounded D)
    (x : ∀ v, Fin (d v)) (f : ℕ → K) :
    (∑ y : t.Role → Fin D, f (t.wireRead x y []) * t.roleProduct x y) =
      ∑ c : Fin q, f c.val * t.eval x c := by
  induction t generalizing f with
  | port v =>
    let _ : IsEmpty ((port (K := K) (d := d) v).Role) :=
      ⟨fun a => Finset.notMem_empty a.val a.property⟩
    simp [roleProduct, wireRead, branchAddresses, leafRead, eval, boundaryValue,
      mul_ite]
  | @branch q i j B l r hl hr =>
    let A := BranchData.mk q i j B l r
    rw [← (branchAssignments B l r).symm.sum_comp, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, wireRead_root, roleProduct_branch]
    change (∑ z : Fin D, ∑ yl : l.Role → Fin D, ∑ yr : r.Role → Fin D,
      f z.val * (A.paddedCoeff z.val (l.wireRead x yl []) (r.wireRead x yr []) *
        (l.roleProduct x yl * r.roleProduct x yr))) = _
    simp_rw [← Finset.mul_sum]
    have hc (z : Fin D) :
        (∑ yl : l.Role → Fin D, ∑ yr : r.Role → Fin D,
          A.paddedCoeff z.val (l.wireRead x yl []) (r.wireRead x yr []) *
            (l.roleProduct x yl * r.roleProduct x yr)) =
        ∑ a : Fin i, ∑ b : Fin j, A.paddedCoeff z.val a.val b.val * l.eval x a * r.eval x b :=
      sum_two_outputs _ _ _ _ _ _ (hl hb.2.1) (hr hb.2.2) _
    simp_rw [hc]
    symm
    apply Fintype.sum_of_injective (Fin.castLE hb.1) (Fin.castLE_injective _)
    · intro z hz
      have h : ¬ z.val < q := fun h => hz ⟨⟨z.val, h⟩, Fin.ext rfl⟩
      simp [A, BranchData.paddedCoeff, h]
    · intro z
      simp [A, BranchData.paddedCoeff, eval, triEval]

/-- Split the root coordinate from the assignment on the nonroot wires. -/
def rootAssignments (t : TrivalentTree K d q) (h : [] ∈ t.branchAddresses) :
    (t.Role → Fin D) ≃ Fin D × (t.InternalWire → Fin D) where
  toFun y := (y ⟨[], h⟩, fun e => y e.val)
  invFun z v := if hp : v.val = [] then z.1 else z.2 ⟨v, hp⟩
  left_inv y := by
    funext v
    dsimp only
    split_ifs with hv
    · exact congrArg y (Subtype.ext hv.symm)
    · rfl
  right_inv z := by
    refine Prod.ext (by simp) ?_
    funext e
    simp [e.property]

omit [CommSemiring K] in
private theorem wireRead_fixed (t : TrivalentTree K d q) (h : [] ∈ t.branchAddresses)
    (x : ∀ v, Fin (d v)) (c : Fin q) (y : t.InternalWire → Fin D)
    (hd : q ≤ D) (p : List Bool) :
    t.wireRead x ((t.rootAssignments h).symm (c.castLE hd, y)) p = t.fixedRead x c y p := by
  by_cases hp : p = []
  · subst p
    simp [wireRead, h, rootAssignments, fixedRead]
  · by_cases hp' : p ∈ t.branchAddresses <;>
      simp [wireRead, rootAssignments, fixedRead, hp, hp']

/-- Finite open contraction of the actual ternary coefficients. The sum runs
over the graph's internal edges. The top output and the labeled leaf inputs
are fixed, and every internal role appears once in the product. -/
theorem eval_eq_sum_internal (t : TrivalentTree K d q) (hb : t.Bounded D)
    (hroot : [] ∈ t.branchAddresses) (x : ∀ v, Fin (d v)) (c : Fin q) :
    t.eval x c = ∑ y : t.InternalWire → Fin D, ∏ v : t.Role,
      (t.branchAt v).paddedCoeff (t.fixedRead x c y v.val)
        (t.fixedRead x c y (v.val ++ [false])) (t.fixedRead x c y (v.val ++ [true])) := by
  let hd := t.output_bounded hb
  have step := t.sum_roleProduct hb x (fun n => if n = c.val then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul, Fin.val_inj, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at step
  rw [← step, ← (t.rootAssignments hroot).symm.sum_comp, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single (c.castLE hd)]
  · apply Finset.sum_congr rfl
    intro y _
    have hc : t.fixedRead x c y [] = c.val := by simp [fixedRead]
    simp only [roleProduct, wireRead_fixed, hc, ite_true]
  · intro z hz
    have hzc : z.val ≠ c.val := fun h => hz (Fin.ext h)
    simp [wireRead, rootAssignments, hroot, hzc]

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentOpenShape
section
/-! # The actual three incident ports at every vertex of a pruned tensor tree

Paths follow the ordered children. The root output and the leaf inputs are
stubs; every other output is an internal wire to the parent. At a branch the
three incident positions are the output, left input and right input.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PlanarPatch.TrivalentTree

open PortGraph
open scoped Classical

variable {K V : Type*} {d : V → ℕ} {q : ℕ}

/-- The leaf addresses in left-to-right order, including repeated labels at distinct addresses. -/
def leafPaths : {a : ℕ} → TrivalentTree K d a → List (List Bool)
  | _, .port _ => [[]]
  | _, .branch _ l r => l.leafPaths.map (false :: ·) ++ r.leafPaths.map (true :: ·)

@[simp] theorem leafPaths_length (t : TrivalentTree K d q) : t.leafPaths.length = t.labels.length := by
  induction t <;> simp [leafPaths, labels, *]

theorem leafPaths_nodup (t : TrivalentTree K d q) : t.leafPaths.Nodup := by
  induction t with
  | port => simp [leafPaths]
  | branch B l r hl hr =>
    rw [leafPaths, List.nodup_append]
    exact ⟨hl.map List.cons_injective, hr.map List.cons_injective, by simp⟩

private theorem cons_mem_leaves {a i j : ℕ} (B : TriTable K a i j)
    (l : TrivalentTree K d i) (r : TrivalentTree K d j) (b : Bool) (p : List Bool) :
    b :: p ∈ (branch B l r).leafPaths ↔ if b then p ∈ r.leafPaths else p ∈ l.leafPaths := by
  cases b <;> simp [leafPaths]

private theorem nil_not_mem_leaves {a i j : ℕ} (B : TriTable K a i j)
    (l : TrivalentTree K d i) (r : TrivalentTree K d j) : [] ∉ (branch B l r).leafPaths := by
  simp [leafPaths]

theorem leaf_not_branch (t : TrivalentTree K d q) {p : List Bool}
    (hp : p ∈ t.leafPaths) : p ∉ t.branchAddresses := by
  induction t generalizing p with
  | port => simp [branchAddresses]
  | branch B l r hl hr =>
    cases p with
    | nil => exact False.elim (nil_not_mem_leaves B l r hp)
    | cons b p => cases b <;> simp_all [cons_mem_leaves]

theorem leaf_parent (t : TrivalentTree K d q) {p : List Bool}
    (hp : p ∈ t.leafPaths) (hn : p ≠ []) : p.dropLast ∈ t.branchAddresses := by
  induction t generalizing p with
  | port => simp [leafPaths, hn] at hp
  | branch B l r hl hr =>
    cases p with
    | nil => contradiction
    | cons b p =>
      by_cases h : p = []
      · subst p; simp
      rw [List.dropLast_cons_of_ne_nil h]
      cases b <;> simp_all [cons_mem_leaves]

/-- Both child paths exist at a branch. Branch addresses and leaf addresses are disjoint. -/
theorem child_mem (t : TrivalentTree K d q) {p : List Bool} (hp : p ∈ t.branchAddresses)
    (b : Bool) : p ++ [b] ∈ t.branchAddresses ∨ p ++ [b] ∈ t.leafPaths := by
  induction t generalizing p with
  | port => simp [branchAddresses] at hp
  | branch B l r hl hr =>
    cases p with
    | nil =>
      cases b
      · cases l <;> simp [branchAddresses, leafPaths]
      · cases r <;> simp [branchAddresses, leafPaths]
    | cons a p =>
      cases a <;> simp_all [cons_mem_leaves]

abbrev Leaf (t : TrivalentTree K d q) := {p : List Bool // p ∈ t.leafPaths}
abbrev Stub (t : TrivalentTree K d q) := Option t.Leaf

private theorem leaf_nonempty (t : TrivalentTree K d q) (h : [] ∈ t.branchAddresses) (p : t.Leaf) :
    p.val ≠ [] := fun he => t.leaf_not_branch p.property (he ▸ h)

/-- The root output touches the root and each leaf input touches its parent. -/
def attach (t : TrivalentTree K d q) (h : [] ∈ t.branchAddresses) : t.Stub → t.Role
  | none => ⟨[],h⟩
  | some p => ⟨p.val.dropLast, t.leaf_parent p.property (t.leaf_nonempty h p)⟩

/-- The open port graph retains the literal branch roles and child wires. -/
def openPiece (t : TrivalentTree K d q) (h : [] ∈ t.branchAddresses) : OpenPiece t.Stub where
  Vertex := t.Role
  Edge := t.InternalWire
  graph := t.internalGraph
  attach := t.attach h

/-- A tree template with specified ambient directions on its boundary stubs. -/
def template (t : TrivalentTree K d q) (h : [] ∈ t.branchAddresses) (direction : t.Stub → Bool) :
    ReplacementTemplate.{0,0,0} where
  Role := t.Role
  Wire := t.InternalWire
  Stub := t.Stub
  graph := t.internalGraph
  root := ⟨[],h⟩
  tree := t.rootedTreeData h
  attach := t.attach h
  direction := direction

abbrev TreeEnd (t : TrivalentTree K d q) := (t.InternalWire × Bool) ⊕ t.Stub

/-- Owner of an interior or boundary dart. -/
def endOwner (t : TrivalentTree K d q) (h : [] ∈ t.branchAddresses) : t.TreeEnd → t.Role
  | .inl (w,b) => t.internalGraph.vertex w b
  | .inr s => t.attach h s

/-- The output has index `none`, followed by indices `some false` and `some true`. -/
def endPosition (t : TrivalentTree K d q) (h : [] ∈ t.branchAddresses) : t.TreeEnd → Option Bool
  | .inl (_,false) => none
  | .inl (w,true) => some (w.val.val.getLast w.property)
  | .inr none => none
  | .inr (some p) => some (p.val.getLast (t.leaf_nonempty h p))

/-- A branch's output belongs to the parent wire unless it is the root. -/
def openOutputEnd (t : TrivalentTree K d q) (v : t.Role) : t.TreeEnd :=
  if h : v.val = [] then .inr none else .inl (⟨v,h⟩,false)

/-- The left/right port connects either to the corresponding child branch or to the child stub. -/
def openChildEnd (t : TrivalentTree K d q) (v : t.Role) (b : Bool) : t.TreeEnd :=
  if h : v.val ++ [b] ∈ t.branchAddresses then
    .inl (⟨⟨v.val ++ [b],h⟩, by simp⟩,true)
  else .inr (some ⟨v.val ++ [b], (t.child_mem v.property b).resolve_left h⟩)

@[simp] theorem owner_openOutputEnd (t : TrivalentTree K d q) (h : [] ∈ t.branchAddresses)
    (v : t.Role) : t.endOwner h (t.openOutputEnd v) = v := by
  unfold openOutputEnd
  split
  · apply Subtype.ext; exact ‹_ = []›.symm
  · rfl

@[simp] theorem owner_openChildEnd (t : TrivalentTree K d q) (h : [] ∈ t.branchAddresses)
    (v : t.Role) (b : Bool) : t.endOwner h (t.openChildEnd v b) = v := by
  unfold openChildEnd
  split <;> apply Subtype.ext <;> exact List.dropLast_concat

@[simp] theorem position_openOutputEnd (t : TrivalentTree K d q) (h : [] ∈ t.branchAddresses)
    (v : t.Role) : t.endPosition h (t.openOutputEnd v) = none := by
  unfold openOutputEnd
  split <;> rfl

@[simp] theorem position_openChildEnd (t : TrivalentTree K d q) (h : [] ∈ t.branchAddresses)
    (v : t.Role) (b : Bool) : t.endPosition h (t.openChildEnd v b) = some b := by
  unfold openChildEnd
  split <;> apply congrArg some <;> exact List.getLast_append_singleton _

/-- Exactly one dart of every position occurs at each branch, including the root. -/
def treeEndEquiv (t : TrivalentTree K d q) (h : [] ∈ t.branchAddresses) :
    t.TreeEnd ≃ t.Role × Option Bool where
  toFun e := (t.endOwner h e, t.endPosition h e)
  invFun x := match x.2 with
    | none => t.openOutputEnd x.1
    | some b => t.openChildEnd x.1 b
  right_inv := by rintro ⟨v, _ | b⟩ <;> simp
  left_inv := by
    rintro (⟨w,_|_⟩ | (_ | p))
    · simp [endPosition, endOwner, internalGraph, PortGraph.vertex, openOutputEnd, w.property]
    · have he := List.dropLast_concat_getLast w.property
      simp only [endPosition, endOwner, internalGraph, PortGraph.vertex, openChildEnd, he, w.val.property, ↓reduceDIte]
    · simp [endPosition, endOwner, attach, openOutputEnd]
    · have he := List.dropLast_concat_getLast (t.leaf_nonempty h p)
      simp only [endPosition, endOwner, attach, openChildEnd, he, t.leaf_not_branch p.property, ↓reduceDIte]

/-- The same darts, indexed locally at a fixed table. -/
def openDartEquiv (t : TrivalentTree K d q) (h : [] ∈ t.branchAddresses) (v : t.Role) :
    t.internalGraph.Port v ⊕ {s : t.Stub // t.attach h s = v} ≃
      {e : t.TreeEnd // t.endOwner h e = v} where
  toFun := Sum.elim (fun p => ⟨.inl p.val,p.property⟩) (fun s => ⟨.inr s.val,s.property⟩)
  invFun
    | ⟨.inl p,hp⟩ => .inl ⟨p,hp⟩
    | ⟨.inr s,hs⟩ => .inr ⟨s,hs⟩
  left_inv := by rintro (p | s) <;> rfl
  right_inv := by rintro ⟨(p | s),hp⟩ <;> rfl

/-- Linear port numbers at a branch: 0 is the output, 1 is the left input
and 2 is the right input. This fixes the cyclic order used in the disk. -/
def slotOfPosition : Option Bool ≃ Fin 3 where
  toFun
    | none => 0
    | some false => 1
    | some true => 2
  invFun i := if i = 0 then none else some (i != 1)
  left_inv := by rintro (_ | (_ | _)) <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- The local table has exactly the three ordered positions at every role. -/
def openSlotEquiv (t : TrivalentTree K d q) (h : [] ∈ t.branchAddresses) (v : t.Role) :
    t.internalGraph.Port v ⊕ {s : t.Stub // t.attach h s = v} ≃ Fin 3 :=
  (t.openDartEquiv h v).trans <| (Equiv.ofBijective (fun e => t.endPosition h e.val) (by
    constructor
    · rintro ⟨a,ha⟩ ⟨b,hb⟩ hab
      exact Subtype.ext ((t.treeEndEquiv h).injective (Prod.ext (ha.trans hb.symm) hab))
    · intro pos
      let e := (t.treeEndEquiv h).symm (v, pos)
      have he : (t.endOwner h e, t.endPosition h e) = (v,pos) := (t.treeEndEquiv h).apply_symm_apply _
      exact ⟨⟨e,congrArg Prod.fst he⟩,congrArg Prod.snd he⟩)).trans slotOfPosition

theorem openSlotEquiv_apply (t : TrivalentTree K d q) (h : [] ∈ t.branchAddresses)
    (v : t.Role) (p : t.internalGraph.Port v ⊕ {s : t.Stub // t.attach h s = v}) :
    t.openSlotEquiv h v p = slotOfPosition (t.endPosition h ((t.openDartEquiv h v) p).val) := rfl

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.TrivalentStubNames
section
/-! # Retaining the original boundary names in the tree replacement -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PlanarPatch.TrivalentTree

open PortGraph
open scoped Classical

variable {K V S : Type*} {d : V → ℕ} {q : ℕ}

/-- Number input leaves in the order in which pruning retained the boundary labels. -/
def leafSlot (t : TrivalentTree K d q) : t.Leaf ≃ Fin t.labels.length :=
  ((t.leafPaths_nodup).getEquiv t.leafPaths).symm.trans (finCongr t.leafPaths_length)

/-- Output first, followed by the left to right leaf slots. -/
def stubSlot (t : TrivalentTree K d q) : t.Stub ≃ Fin (t.labels.length+1) where
  toFun := Option.elim' 0 (fun p => (t.leafSlot p).succ)
  invFun := Fin.cases none (some ∘ t.leafSlot.symm)
  left_inv := by rintro (_ | p) <;> simp [Option.elim', Function.comp_def]
  right_inv := by intro i; induction i using Fin.cases <;> simp [Option.elim', Function.comp_def]

/-- The original name at an input leaf occurrence. -/
def leafName (t : TrivalentTree K d q) (p : t.Leaf) : V := t.labels.get (t.leafSlot p)

/-- The stub names are a bijection when the distinguished output followed by
the retained leaf list visits all original stubs exactly once. -/
def stubNames (t : TrivalentTree K d q) (out : V) (nd : (out :: t.labels).Nodup)
    (all : ∀ v, v ∈ out :: t.labels) : t.Stub ≃ V :=
  (t.stubSlot).trans (nd.getEquivOfForallMemList _ all)

@[simp] theorem stubNames_output (t : TrivalentTree K d q) (out : V)
    (nd : (out :: t.labels).Nodup) (all : ∀ v, v ∈ out :: t.labels) :
    t.stubNames out nd all none = out := rfl

@[simp] theorem stubNames_input (t : TrivalentTree K d q) (out : V)
    (nd : (out :: t.labels).Nodup) (all : ∀ v, v ∈ out :: t.labels) (p : t.Leaf) :
    t.stubNames out nd all (some p) = t.leafName p := rfl

/-- Renaming the boundary does not change the internal graph. Stub direction
data are those of the original patch, even when they disagree with the
output/input convention for tensor evaluation. -/
def templateAt {S : Type} (t : TrivalentTree K d q) (h : [] ∈ t.branchAddresses)
    (e : S ≃ t.Stub) (dir : S → Bool) : ReplacementTemplate.{0,0,0} where
  Role := t.Role
  Wire := t.InternalWire
  Stub := S
  graph := t.internalGraph
  root := ⟨[],h⟩
  tree := t.rootedTreeData h
  attach := t.attach h ∘ e
  direction := dir

/-- Renaming an attached stub induces a bijection on the three ports of each
role, preserving its prescribed slot number. -/
def namedSlotEquiv (t : TrivalentTree K d q) (h : [] ∈ t.branchAddresses)
    (e : S ≃ t.Stub) (v : t.Role) :
    t.internalGraph.Port v ⊕ {s : S // t.attach h (e s) = v} ≃ Fin 3 :=
  (Equiv.sumCongr (Equiv.refl _) (e.subtypeEquiv (fun _ => Iff.rfl))).trans (t.openSlotEquiv h v)

end PlanarPatch.TrivalentTree

end

end SpectralBooks
end LinearAlgebra
end OAI
end
