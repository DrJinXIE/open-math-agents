-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0035a
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic

-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchPruneMap
section
/-! # Specializing table entries in a single ordered pruning

The tree and all its edge dimensions are shared across evaluations of the input tables.
Specializing a table by a homomorphism commutes with contraction at every boundary assignment.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V K R : Type*} {d : V → ℕ}

namespace OrderedTensorTree

/-- Apply a scalar map to each table entry, preserving the ordered tree. -/
def map (f : K → R) : {q : ℕ} → OrderedTensorTree K d q → OrderedTensorTree R d q
  | _, .scalar v => .scalar (fun o => f (v o))
  | _, .stub j M => .stub j (fun o a => f (M o a))
  | _, .unary M t => .unary (fun o a => f (M o a)) (t.map f)
  | _, .branch B t u => .branch (fun o a b => f (B o a b)) (t.map f) (u.map f)

theorem eval_map [CommSemiring K] [CommSemiring R] (f : K →+* R) {q : ℕ}
    (t : OrderedTensorTree K d q) (x : ∀ j, Fin (d j)) (o : Fin q) :
    (t.map f).eval x o = f (t.eval x o) := by
  induction t with
  | scalar => rfl
  | stub => simp [map, eval, linEval, boundaryValue, apply_ite]
  | unary _ _ ih => simp [map, eval, linEval, ih]
  | branch _ _ _ ih jh => simp [map, eval, triEval, ih, jh]

end OrderedTensorTree

namespace TrivalentTree

/-- Apply a scalar map to every trivalent table. The ports retain their labels and dimensions. -/
def map (f : K → R) : {q : ℕ} → TrivalentTree K d q → TrivalentTree R d q
  | _, .port j => .port j
  | _, .branch B t u => .branch (fun o a b => f (B o a b)) (t.map f) (u.map f)

@[simp] theorem labels_map (f : K → R) {q : ℕ} (t : TrivalentTree K d q) :
    (t.map f).labels = t.labels := by induction t <;> simp [map, labels, *]

@[simp] theorem vertices_map (f : K → R) {q : ℕ} (t : TrivalentTree K d q) :
    (t.map f).vertices = t.vertices := by induction t <;> simp [map, vertices, *]

@[simp] theorem bounded_map (f : K → R) {q m : ℕ} (t : TrivalentTree K d q) :
    (t.map f).Bounded m ↔ t.Bounded m := by induction t <;> simp [map, Bounded, *]

theorem eval_map [CommSemiring K] [CommSemiring R] (f : K →+* R) {q : ℕ}
    (t : TrivalentTree K d q) (x : ∀ j, Fin (d j)) (o : Fin q) :
    (t.map f).eval x o = f (t.eval x o) := by
  induction t with
  | port v => by_cases h : o = x v <;> simp [map, eval, boundaryValue, h]
  | branch _ _ _ ih jh => simp [map, eval, triEval, ih, jh]

end TrivalentTree

/-- A pruning obtained with symbolic entries specializes simultaneously over all
homomorphisms into a commutative semiring. -/
theorem OrderedTensorTree.trivalent_pruning_specializes [CommSemiring K] [CommSemiring R]
    {q m : ℕ} (t : OrderedTensorTree K d q) (h : t.Bounded m) (hports : 2 ≤ t.labels.length) :
    ∃ u : TrivalentTree K d q, u.labels = t.labels ∧ u.Bounded m ∧
      u.vertices + 2 = t.labels.length + 1 ∧ ∀ (f : K →+* R) x,
        (u.map f).eval x = (t.map f).eval x := by
  obtain ⟨u, hl, hb, hv, he⟩ := t.trivalent_pruning h hports
  refine ⟨u, hl, hb, hv, fun f x => ?_⟩
  funext o
  rw [TrivalentTree.eval_map, OrderedTensorTree.eval_map, he]

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchEntries
section
/-! # The table entries of a trivalent patch

Each entry has an address identifying its vertex and the values at the three
incident ports. A common dimension bound gives at most its cube per vertex.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

variable {V K : Type*} {d : V → ℕ}

namespace TrivalentTree

/-- Addresses of scalar table entries at the internal vertices. -/
def Entry : {q : ℕ} → TrivalentTree K d q → Type
  | _, .port _ => Empty
  | q, .branch (i := i) (j := j) _ t u =>
    (Fin q × Fin i × Fin j) ⊕ (Entry t ⊕ Entry u)

instance instFintypeEntry : {q : ℕ} → (t : TrivalentTree K d q) → Fintype t.Entry
  | _, .port _ => inferInstanceAs (Fintype Empty)
  | q, .branch (i := i) (j := j) _ t u => by
    letI := instFintypeEntry t
    letI := instFintypeEntry u
    exact inferInstanceAs (Fintype ((Fin q × Fin i × Fin j) ⊕ (Entry t ⊕ Entry u)))

/-- Read the three-index table at a given address. -/
def entry : {q : ℕ} → (t : TrivalentTree K d q) → t.Entry → K
  | _, .port _ => Empty.elim
  | _, .branch B t u => Sum.elim (fun p ↦ B p.1 p.2.1 p.2.2) (Sum.elim t.entry u.entry)

theorem output_bounded {q D : ℕ} (t : TrivalentTree K d q) (h : t.Bounded D) : q ≤ D := by
  cases t with
  | port => exact h
  | branch => exact h.1

/-- A uniform cost estimate for enumerating all entries is cubic in the
maximum bond dimension, irrespective of the shape of the tree. -/
theorem card_entry_le {q D : ℕ} (t : TrivalentTree K d q) (h : t.Bounded D) :
    Fintype.card t.Entry ≤ t.vertices * D ^ 3 := by
  induction t with
  | port =>
    change @Fintype.card Empty _ ≤ 0 * D ^ 3
    rw [Fintype.card_of_isEmpty, Nat.zero_mul]
  | @branch q i j B t u ih jh =>
    obtain ⟨hq, ht, hu⟩ := h
    have hroot := Nat.mul_le_mul hq (Nat.mul_le_mul (t.output_bounded ht) (u.output_bounded hu))
    change Fintype.card ((Fin q × Fin i × Fin j) ⊕ (t.Entry ⊕ u.Entry)) ≤ _
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, vertices, Nat.add_mul,
      one_mul]
    have hc : q * (i * j) ≤ D ^ 3 := by simpa [pow_succ, Nat.mul_assoc] using hroot
    have hl := ih ht
    have hr := jh hu
    omega

end TrivalentTree

namespace OrderedTensorTree

/-- The number of contraction levels bounds the number of successive
coefficient-table operations on any path in the pruning algorithm. -/
def height : {q : ℕ} → OrderedTensorTree K d q → ℕ
  | _, .scalar _ | _, .stub _ _ => 0
  | _, .unary _ t => t.height + 1
  | _, .branch _ t u => max t.height u.height + 1

end OrderedTensorTree

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarPatch.PlanarPatchTriangulation
section
/-! # Completing noncrossing wires to a triangulation

A triangulation rooted at the closing polygon side splits a vertex interval
at a third corner. The maximal neighbour of the left endpoint determines a
split such that every prescribed chord belongs to one of the two intervals.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PlanarPatch

open Finset

/-- The rooted dual of a triangulation, including the polygon sides as leaves. -/
inductive Triangulation : ℕ → ℕ → Type
  | side (lo : ℕ) : Triangulation lo (lo+1)
  | split {lo mid hi : ℕ} (h₁ : lo < mid) (h₂ : mid < hi)
      (left : Triangulation lo mid) (right : Triangulation mid hi) : Triangulation lo hi

namespace Triangulation

/-- Sorted vertex pairs of every rooted side, both boundary and internal. -/
def edges {lo hi : ℕ} (T : Triangulation lo hi) : Finset (ℕ × ℕ) :=
  match T with
  | .side lo => {(lo, lo+1)}
  | .split (lo := lo) (hi := hi) _ _ left right => insert (lo,hi) (left.edges ∪ right.edges)

def HasEdge {lo hi : ℕ} (T : Triangulation lo hi) (a b : ℕ) := (a,b) ∈ T.edges

theorem mem_edges {lo hi a b : ℕ} {T : Triangulation lo hi} :
    (a,b) ∈ T.edges ↔ T.HasEdge a b := Iff.rfl

@[simp] theorem side_hasEdge {lo a b : ℕ} :
    (side lo).HasEdge a b ↔ a=lo ∧ b=lo+1 := by simp [HasEdge, edges]

@[simp] theorem split_hasEdge {lo mid hi a b : ℕ} {hl : lo < mid} {hr : mid < hi}
    {l : Triangulation lo mid} {r : Triangulation mid hi} :
    (split hl hr l r).HasEdge a b ↔ (a=lo ∧ b=hi) ∨ l.HasEdge a b ∨ r.HasEdge a b := by
  simp [HasEdge, edges]

@[simp] theorem root_mem {lo hi : ℕ} (T : Triangulation lo hi) : (lo,hi) ∈ T.edges := by
  cases T <;> simp [edges]

theorem bounds_of_mem_edges {lo hi a b : ℕ} (T : Triangulation lo hi)
    (h : (a,b) ∈ T.edges) : lo ≤ a ∧ a < b ∧ b ≤ hi := by
  induction T with
  | side lo =>
    obtain ⟨rfl,rfl⟩ := side_hasEdge.mp h
    omega
  | split hl hr l r ihl ihr =>
    rcases split_hasEdge.mp h with ⟨rfl,rfl⟩ | hx | hx
    · omega
    · obtain ⟨_,_,_⟩ := ihl hx
      omega
    · obtain ⟨_,_,_⟩ := ihr hx
      omega

/-- The two recursive edge sets are disjoint, so each prescribed wire has
a unique node to which its equality test can be assigned. -/
theorem disjoint_branches {lo mid hi : ℕ} (l : Triangulation lo mid) (r : Triangulation mid hi) :
    Disjoint l.edges r.edges := by
  apply disjoint_left.mpr
  rintro ⟨a,b⟩ hl hr
  have := l.bounds_of_mem_edges hl
  have := r.bounds_of_mem_edges hr
  omega

end Triangulation

/-- Every set of noncrossing sorted chords in an interval is contained in
a rooted triangulation on that same vertex order. -/
theorem exists_triangulation (W : ℕ → ℕ → Prop)
    (hW : ∀ a b c d, W a c → W b d → a<b → b<c → c<d → False)
    (lo hi : ℕ) (h : lo < hi) :
    ∃ T : Triangulation lo hi, ∀ a b, lo ≤ a → a < b → b ≤ hi → W a b → T.HasEdge a b := by
  classical
  by_cases he : hi = lo+1
  · subst hi
    refine ⟨.side lo, fun a b ha hab hb _ ↦ Triangulation.side_hasEdge.mpr ?_⟩
    omega
  let S := (range hi).filter (fun v ↦ lo < v ∧ (v=lo+1 ∨ W lo v))
  have hs : lo+1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), by simp⟩
  let m := S.max' ⟨_,hs⟩
  obtain ⟨hmt, hlm, hmW⟩ := mem_filter.mp (S.max'_mem ⟨_,hs⟩)
  have hml : lo < m := hlm
  have hmr : m < hi := mem_range.mp hmt
  obtain ⟨l,hl⟩ := exists_triangulation W hW lo m hml
  obtain ⟨r,hr⟩ := exists_triangulation W hW m hi hmr
  refine ⟨.split hml hmr l r, fun a b ha hab hb hw ↦ Triangulation.split_hasEdge.mpr ?_⟩
  by_cases he : a=lo ∧ b=hi
  · exact Or.inl he
  by_cases hb' : b ≤ m
  · exact Or.inr (Or.inl (hl _ _ ha hab hb' hw))
  by_cases ha' : m ≤ a
  · exact Or.inr (Or.inr (hr _ _ ha' hab hb hw))
  exfalso
  by_cases hal : a=lo
  · subst a
    apply hb'
    apply S.le_max'
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hab, Or.inr hw⟩
  · change m = lo+1 ∨ W lo m at hmW
    rcases hmW with he | hmW
    · omega
    · exact hW lo a m b hmW hw (by omega) (by omega) (by omega)
termination_by hi-lo
decreasing_by
  · change m - lo < hi - lo
    omega
  · change hi - m < hi - lo
    omega

/-- Complete the positive-width wires of a polygon whose ordered vertices are
indexed by `Fin k`. The closing side runs from vertex zero to vertex `k-1`. -/
theorem exists_triangulation_fin {k : ℕ} (hk : 2 ≤ k) (W : Fin k → Fin k → Prop)
    (hW : ∀ a b c d, W a c → W b d → a<b → b<c → c<d → False) :
    ∃ T : Triangulation 0 (k-1), ∀ a b : Fin k, a < b → W a b → T.HasEdge a.val b.val := by
  let E (a b : ℕ) := ∃ x y : Fin k, x.val = a ∧ y.val = b ∧ W x y
  have hE (a b c d : ℕ) (hac : E a c) (hbd : E b d) (hab : a<b) (hbc : b<c)
      (hcd : c<d) : False := by
    obtain ⟨p,r,rfl,rfl,hpr⟩ := hac
    obtain ⟨q,s,rfl,rfl,hqs⟩ := hbd
    exact hW p q r s hpr hqs hab hbc hcd
  obtain ⟨T,hT⟩ := exists_triangulation E hE 0 (k-1) (by omega)
  exact ⟨T, fun a b hab h ↦ hT _ _ (Nat.zero_le _) hab (by have := b.isLt; omega)
    ⟨a,b,rfl,rfl,h⟩⟩

end PlanarPatch

end SpectralBooks
end LinearAlgebra
end OAI
end
