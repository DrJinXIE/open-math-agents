-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchGluing
import OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchTreeTables
import OAI.Fused.B0035a
import Mathlib.Data.List.Range

-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchTree
section
/-!
# Ordered tensor trees from a patch triangulation

Each vertex table is assigned to its outgoing side. The leaf on that side
exposes a physical port when the table has a free index. A triangle joins
its two child messages by matching the three pairs of corner states.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace PlanarPatch

variable {K V : Type*} [CommSemiring K] {d : V → ℕ}

/-- A corner table with its incident state and at most one physical boundary leg. -/
inductive CornerTable (K : Type*) {V : Type*} (d : V → ℕ) (A : Type*)
  | scalar (table : A → K)
  | stub (v : V) (table : A → Fin (d v) → K)

namespace CornerTable

def label {A : Type*} (U : CornerTable K d A) : Option V :=
  match U with
  | .scalar _ => none
  | .stub v _ => some v

def value {A : Type*} (U : CornerTable K d A) (x : ∀ v, Fin (d v)) : A → K :=
  match U with
  | .scalar f => f
  | .stub v f => fun a ↦ f a (x v)

/-- A boundary side contributes its polygon edge check and the table of its
left endpoint. -/
def sideTree {A B : Type*} [Fintype A] [Fintype B]
    (U : CornerTable K d A) (e : A → B → K) :
    OrderedTensorTree K d (Fintype.card (A × B)) :=
  match U with
  | .scalar f => .scalar (fun k ↦ let p := statePair A B k; e p.1 p.2 * f p.1)
  | .stub v f => .stub v (fun k c ↦ let p := statePair A B k; e p.1 p.2 * f p.1 c)

@[simp] theorem sideTree_labels {A B : Type*} [Fintype A] [Fintype B]
    (U : CornerTable K d A) (e : A → B → K) :
    (U.sideTree e).labels = U.label.toList := by cases U <;> rfl

@[simp] theorem sideTree_eval {A B : Type*} [Fintype A] [Fintype B]
    (U : CornerTable K d A) (e : A → B → K) (x : ∀ v, Fin (d v)) (k) :
    (U.sideTree e).eval x k = e (statePair A B k).1 (statePair A B k).2 *
      U.value x (statePair A B k).1 := by
  cases U with
  | scalar => rfl
  | stub v f => simp [sideTree, OrderedTensorTree.eval, value, linEval, boundaryValue, mul_ite]

theorem sideTree_bounded {A B : Type*} [Fintype A] [Fintype B]
    (U : CornerTable K d A) (e : A → B → K) {m : ℕ} (hq : Fintype.card (A × B) ≤ m)
    (hd : ∀ v, U.label = some v → d v ≤ m) : (U.sideTree e).Bounded m := by
  cases U with
  | scalar => exact hq
  | stub v f => exact ⟨hq, hd v rfl⟩

end CornerTable

namespace Triangulation

variable {l h : ℕ}

/-- The ordered tensor tree computes the triangulation's two-endpoint message. -/
def orderedTree {l h : ℕ} (T : Triangulation l h) (S : ℕ → Type*) [∀ i, Fintype (S i)]
    (U : ∀ i, CornerTable K d (S i)) (E : ∀ i j, S i → S j → K) :
    OrderedTensorTree K d (Fintype.card (S l × S h)) :=
  match T with
  | .side i => (U i).sideTree (E i (i+1))
  | .split (lo := i) (mid := m) (hi := j) _ _ L R =>
    .branch (pairingTable (S m) (E i j)) (L.orderedTree S U E) (R.orderedTree S U E)

theorem orderedTree_eval (T : Triangulation l h) (S : ℕ → Type*) [∀ i, Fintype (S i)]
    (U : ∀ i, CornerTable K d (S i)) (E : ∀ i j, S i → S j → K)
    (x : ∀ v, Fin (d v)) (k : Fin (Fintype.card (S l × S h))) :
    (T.orderedTree S U E).eval x k = T.eval S (fun i ↦ (U i).value x) E
      (statePair (S l) (S h) k).1 (statePair (S l) (S h) k).2 := by
  induction T with
  | side i => exact (U i).sideTree_eval _ _ _
  | split hl hr L R il ir =>
    simp only [orderedTree, OrderedTensorTree.eval]
    rw [funext il, funext ir]
    exact triEval_pairingTable _ _ _ k

/-- The leaves retain the cyclic order, starting after the distinguished root stub. -/
theorem orderedTree_labels (T : Triangulation l h) (S : ℕ → Type*) [∀ i, Fintype (S i)]
    (U : ∀ i, CornerTable K d (S i)) (E : ∀ i j, S i → S j → K) :
    (T.orderedTree S U E).labels =
      (List.range' l (h-l)).filterMap (fun i ↦ (U i).label) := by
  induction T with
  | side i =>
    simp only [orderedTree, CornerTable.sideTree_labels, Nat.add_sub_cancel_left, List.range'_succ,
      List.range'_zero, List.filterMap_cons, List.filterMap_nil]
    cases (U i).label <;> rfl
  | @split i m j hl hr L R il ir =>
    rw [orderedTree, OrderedTensorTree.labels, il, ir, ← List.filterMap_append]
    have hlist := @List.range'_append i (m-i) (j-m) 1
    rw [one_mul, show i+(m-i)=m by omega, show m-i+(j-m)=j-i by omega] at hlist
    rw [hlist]

/-- Only polygon-side pairs and the existing stub dimensions occur as channel dimensions. -/
theorem orderedTree_bounded (T : Triangulation l h) (S : ℕ → Type*) [∀ i, Fintype (S i)]
    (U : ∀ i, CornerTable K d (S i)) (E : ∀ i j, S i → S j → K) {m : ℕ}
    (hp : ∀ a b, (a,b) ∈ T.edges → Fintype.card (S a × S b) ≤ m)
    (hd : ∀ i v, l ≤ i → i < h → (U i).label = some v → d v ≤ m) :
    (T.orderedTree S U E).Bounded m := by
  induction T with
  | side i => exact (U i).sideTree_bounded _ (hp _ _ (root_mem _)) (fun v ↦ hd i v le_rfl (by omega))
  | split hl hr L R il ir =>
    refine ⟨hp _ _ (root_mem _), il ?_ ?_, ir ?_ ?_⟩
    · exact fun a b he ↦ hp a b (split_hasEdge.mpr (Or.inr (Or.inl he)))
    · exact fun i v h₁ h₂ ↦ hd i v h₁ (h₂.trans hr)
    · exact fun a b he ↦ hp a b (split_hasEdge.mpr (Or.inr (Or.inr he)))
    · exact fun i v h₁ h₂ ↦ hd i v (hl.le.trans h₁) h₂

end Triangulation
end PlanarPatch

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchTreeRoot
section
/-! # Closing and pruning a planar patch at its distinguished boundary stub

The root sums both endpoint states of the triangulation. Its boundary tensor
acts on the final state and exposes the distinguished stub as the free output.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace PlanarPatch.Triangulation

open scoped BigOperators

variable {K V : Type*} [CommSemiring K] {d : V → ℕ} {lo hi q : ℕ}
    (T : Triangulation lo hi) (S : ℕ → Type*) [∀ i, Fintype (S i)]
    (U : ∀ i, CornerTable K d (S i)) (E : ∀ i j, S i → S j → K)
    (A : Fin q → S hi → K)

/-- Contract the endpoints of the root edge with the distinguished output. -/
def rootedTree : OrderedTensorTree K d q :=
  .unary (fun c k ↦ A c (statePair (S lo) (S hi) k).2) (T.orderedTree S U E)

/-- The root edge sums each pair of endpoint states once. -/
theorem rootedTree_eval (x : ∀ v, Fin (d v)) (c : Fin q) :
    (T.rootedTree S U E A).eval x c =
      ∑ p : S lo × S hi, A c p.2 * T.eval S (fun i ↦ (U i).value x) E p.1 p.2 := by
  unfold rootedTree OrderedTensorTree.eval linEval
  apply Fintype.sum_equiv (statePair (S lo) (S hi))
  intro k
  rw [orderedTree_eval]

/-- With at least two other boundary stubs, closing and pruning the root
preserves the partition sum and the boundary order. All surviving vertices
are trivalent, and their number is two fewer than the total stub count. -/
theorem pruned_rootedTree {B : ℕ} (hq : q ≤ B)
    (hp : ∀ i j, (i,j) ∈ T.edges → Fintype.card (S i × S j) ≤ B)
    (hd : ∀ i v, lo ≤ i → i < hi → (U i).label = some v → d v ≤ B)
    (hl : 2 ≤ ((List.range' lo (hi-lo)).filterMap (fun i ↦ (U i).label)).length) :
    ∃ t : TrivalentTree K d q, t.labels = (List.range' lo (hi-lo)).filterMap (fun i ↦ (U i).label) ∧
      t.Bounded B ∧ t.vertices + 2 = t.labels.length + 1 ∧
      ∀ x c, t.eval x c =
        ∑ p : S lo × S hi, A c p.2 * T.eval S (fun i ↦ (U i).value x) E p.1 p.2 := by
  have hb := T.orderedTree_bounded S U E hp hd
  have heq : (T.rootedTree S U E A).labels =
      (List.range' lo (hi-lo)).filterMap (fun i ↦ (U i).label) := T.orderedTree_labels S U E
  obtain ⟨t, ht, htb, htv, he⟩ := (T.rootedTree S U E A).trivalent_pruning ⟨hq, hb⟩ (by simpa only [heq] using hl)
  refine ⟨t, ht.trans heq, htb, ht.symm ▸ htv, fun x c ↦ ?_⟩
  exact (congrFun (he x) c).trans (T.rootedTree_eval S U E A x c)

/-- A triangulation message uses the corner tables on its half-open interval. -/
private theorem eval_congr_corners (T : Triangulation lo hi) (S : ℕ → Type*) [∀ i, Fintype (S i)]
    {U W : ∀ i, S i → K} (E : ∀ i j, S i → S j → K)
    (h : ∀ i, lo ≤ i → i < hi → U i = W i) : T.eval S U E = T.eval S W E := by
  induction T with
  | side i => simp [eval, h i le_rfl (by omega)]
  | @split a b c hab hbc L R il ir =>
    rw [eval, eval, il (fun i ha hb ↦ h i ha (hb.trans hbc)),
      ir (fun i hb hc ↦ h i (hab.le.trans hb) hc)]

/-- If the corner weights include the distinguished end table, the root
value is the state sum with each corner weight and each edge test once. -/
theorem rootedTree_eval_partition {n : ℕ} (T : Triangulation 0 n) (hn : 0 < n)
    (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (U : ∀ i, CornerTable K d (S i)) (E : ∀ i j, S i → S j → K)
    (A : Fin q → S n → K) (x : ∀ v, Fin (d v)) (c : Fin q)
    (W : ∀ i, S i → K) (hW : ∀ i, i < n → (U i).value x = W i)
    (hA : A c = W n) :
    (T.rootedTree S U E A).eval x c =
      ∑ a : (i : Fin (n+1)) → S i.val, (∏ i : Fin (n+1), W i.val (a i)) *
        ∏ e ∈ T.edges, E e.1 e.2 (polygonState a e.1) (polygonState a e.2) := by
  rw [T.rootedTree_eval, T.eval_congr_corners S E (fun i _ hi ↦ hW i hi),
    hA, Fintype.sum_prod_type]
  exact T.eval_closed hn S W E

/-- A single bounded trivalent tree realizes the patch partition tensor
simultaneously for all assignments to the physical boundary indices. -/
theorem pruned_rootedTree_partition {n B : ℕ} (T : Triangulation 0 n) (hn : 0 < n)
    (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (U : ∀ i, CornerTable K d (S i)) (E : ∀ i j, S i → S j → K)
    (A : Fin q → S n → K) (W : (∀ v, Fin (d v)) → Fin q → ∀ i, S i → K)
    (hW : ∀ x c i, i < n → (U i).value x = W x c i)
    (hA : ∀ x c, A c = W x c n)
    (hq : q ≤ B) (hp : ∀ i j, (i,j) ∈ T.edges → Fintype.card (S i × S j) ≤ B)
    (hd : ∀ i v, i < n → (U i).label = some v → d v ≤ B)
    (hl : 2 ≤ ((List.range' 0 n).filterMap (fun i ↦ (U i).label)).length) :
    ∃ t : TrivalentTree K d q, t.labels = (List.range' 0 n).filterMap (fun i ↦ (U i).label) ∧
      t.Bounded B ∧ t.vertices + 2 = t.labels.length + 1 ∧
      ∀ x c, t.eval x c =
        ∑ a : (i : Fin (n+1)) → S i.val, (∏ i : Fin (n+1), W x c i.val (a i)) *
          ∏ e ∈ T.edges, E e.1 e.2 (polygonState a e.1) (polygonState a e.2) := by
  obtain ⟨t, ht, hb, hv, he⟩ := T.pruned_rootedTree S U E A hq hp (fun i v _ ↦ hd i v)
    (by simpa only [Nat.sub_zero] using hl)
  refine ⟨t, by simpa only [Nat.sub_zero] using ht, hb, hv, fun x c ↦ ?_⟩
  rw [he, ← T.rootedTree_eval S U E A x c]
  exact T.rootedTree_eval_partition hn S U E A x c (W x c) (hW x c) (hA x c)

end PlanarPatch.Triangulation

end

end SpectralBooks
end LinearAlgebra
end OAI
end
