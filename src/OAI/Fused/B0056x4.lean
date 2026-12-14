-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0046x2
import OAI.LinearAlgebra.SpectralBooks.IndependentSetGraph.IndependentSetPolynomial
import OAI.LinearAlgebra.SpectralBooks.IndependentSetGraph.IndependentSetIncidence
import OAI.LinearAlgebra.SpectralBooks.IndependentSetPadding
import OAI.Fused.B0056x3

-- SOURCE OAI.LinearAlgebra.SpectralBooks.IndependentSetCubic.IndependentSetCubic
section
/-! # The cubic projection for homogeneous independent-set polynomials

The first copy retains the variable pair of the original vertex, the other
copies have unit weight, and each of the two internal vertices of a link
receives the signed pair `(1,-1)`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace IndependentSetCubic

open scoped Classical BigOperators
open IndependentSetGraph (independent weightedSum)
variable {V E R : Type*} [Fintype V] [Fintype E] [CommRing R] (l r : E → V)

/-- The original unary table appears on the zeroth copy in each chain. -/
def weights (w : V → Bool → R) : Vertex l r → Bool → R
  | .inl ⟨v, i⟩, b => if i = 0 then w v b else 1
  | .inr _, b => signWeight b

private theorem sum_split {A B M : Type*} [Fintype (A ⊕ B → Bool)]
    [Fintype (A → Bool)] [Fintype (B → Bool)] [AddCommMonoid M]
    (f : (A ⊕ B → Bool) → M) :
    (∑ z, f z) = ∑ a, ∑ b, f (Sum.elim a b) := by
  rw [← (Equiv.sumArrowEquivProdArrow A B Bool).symm.sum_comp f, Fintype.sum_prod_type]
  rfl

omit [Fintype V] in
private theorem independent_iff (c : Copies (incidenceDegree l r) → Bool)
    (p q : Links (incidenceDegree l r) → Bool) :
    independent (left l r) (right l r) (Sum.elim c (Sum.elim p q)) ↔
      (∀ e, c (port l r (.inl e)) = true → c (port l r (.inr e)) ≠ true) ∧
        ∀ j, pathCompatible (c (prev j)) (p j) (q j) (c (nextCopy j)) := by
  unfold independent pathCompatible
  simp only [Sum.forall, left, right, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨h, h₁, h₂, h₃⟩
    exact ⟨h, fun j => ⟨h₁ j, h₂ j, h₃ j⟩⟩
  · rintro ⟨h, hlinks⟩
    exact ⟨h, fun j => (hlinks j).1, fun j => (hlinks j).2.1, fun j => (hlinks j).2.2⟩

private theorem prod_weights (w : V → Bool → R) (c : Copies (incidenceDegree l r) → Bool)
    (p q : Links (incidenceDegree l r) → Bool) :
    (∏ v : Vertex l r, weights l r w v (Sum.elim c (Sum.elim p q) v)) =
      (∏ v, w v (c ⟨v, 0⟩)) * ((∏ j, signWeight (p j)) * ∏ j, signWeight (q j)) := by
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sigma]
  congr 2
  funext v
  rw [Fin.prod_univ_succ]
  simp [weights]

/-- Specialize the cubic graph's weights to recover the original graph sum. -/
theorem weightedSum_eq (w : V → Bool → R) :
    weightedSum (left l r) (right l r) (weights l r w) = weightedSum l r w := by
  let d := incidenceDegree l r
  let F (c : Copies d → Bool) : R :=
    if ∀ e, c (port l r (.inl e)) = true → c (port l r (.inr e)) ≠ true
    then ∏ v, w v (c ⟨v, 0⟩) else 0
  let : DecidableEq (Vertex l r) := fun a b => Classical.propDecidable (a = b)
  unfold weightedSum
  let g (b : Vertex l r → Bool) := if independent (left l r) (right l r) b then
    ∏ v, weights l r w v (b v) else 0
  calc
    _ = ∑ c : Copies d → Bool, ∑ a : Links d ⊕ Links d → Bool, g (Sum.elim c a) :=
      @sum_split (Copies d) (Links d ⊕ Links d) R _ _ _ _ g
    _ = ∑ c : Copies d → Bool, ∑ p : Links d → Bool, ∑ q : Links d → Bool,
      g (Sum.elim c (Sum.elim p q)) :=
      Finset.sum_congr rfl fun c _ =>
        @sum_split (Links d) (Links d) R _ _ _ _ (fun a => g (Sum.elim c a))
    _ = ∑ c : Copies d → Bool, ∑ p : Links d → Bool, ∑ q : Links d → Bool,
          if ∀ j, pathCompatible (c (prev j)) (p j) (q j) (c (nextCopy j)) then
            F c * (∏ j, signWeight (p j)) * ∏ j, signWeight (q j) else 0 := by
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun p _ =>
        Finset.sum_congr rfl fun q _ => ?_
      simp only [g, independent_iff, prod_weights, F]
      split_ifs <;> simp_all [mul_assoc]
      dsimp [d] at *
    _ = ∑ x : V → Bool, F (fun j => x j.1) := contract_paths d F
    _ = _ := by simp [F, independent, flagVertex]

/-- The substitution of variable pairs and constants is an integral p-projection. -/
def projection : Vertex l r × Bool → IndependentSetGraph.ProjectionAtom R (V × Bool)
  | (.inl ⟨v, i⟩, b) => if i = 0 then .inl (v,b) else .inr 1
  | (.inr _, b) => .inr (signWeight b)

theorem project_polynomial :
    IndependentSetGraph.project (projection (R := R) l r)
        (IndependentSetGraph.polynomial R (left l r) (right l r)) =
      IndependentSetGraph.polynomial R l r := by
  rw [IndependentSetGraph.project_polynomial]
  unfold IndependentSetGraph.polynomial
  convert weightedSum_eq l r (fun v b => (MvPolynomial.X (v, b) : MvPolynomial (V × Bool) R)) using 2
  funext v b
  rcases v with ⟨v, i⟩ | j
  · by_cases h : i = 0 <;> simp [projection, weights, IndependentSetGraph.atomPolynomial, h]
  · cases b <;> simp [projection, weights, signWeight, IndependentSetGraph.atomPolynomial]

end IndependentSetCubic

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.IndependentSetGraph.IndependentSetSubcubicProjection
section
/-! # Projection from a prescribed-size bipartite subcubic graph

First split the vertices, then subdivide each edge, and finally pad with isolated
row vertices. All three reductions specialize individual variables to variables
or constants.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace IndependentSetGraph
open scoped Classical

/-- A bipartite graph on precisely `N` vertices and a projection from its
homogeneous independent-set polynomial to `f`. -/
structure GridProjection (R σ : Type*) [CommRing R] (f : MvPolynomial σ R) (N : ℕ) where
  m : ℕ
  k : ℕ
  size_eq : m + k = N
  edge : Fin m → Fin k → Prop
  row_degree : ∀ i, Fintype.card {j // edge i j} ≤ 3
  col_degree : ∀ j, Fintype.card {i // edge i j} ≤ 3
  pin : ((Fin m ⊕ Fin k) × Bool) → ProjectionAtom R σ
  identity : project pin (IndependentSetGrid.polynomial edge) = f

/-- Compose the graph projection with a further variable-or-constant projection. -/
def GridProjection.project {R σ τ : Type*} [CommRing R] {f : MvPolynomial σ R} {N : ℕ}
    (G : GridProjection R σ f N) (q : σ → ProjectionAtom R τ) :
    GridProjection R τ (IndependentSetGraph.project q f) N where
  m := G.m
  k := G.k
  size_eq := G.size_eq
  edge := G.edge
  row_degree := G.row_degree
  col_degree := G.col_degree
  pin i := (G.pin i).elim q Sum.inr
  identity := by rw [← project_comp, G.identity]

private theorem padded_row_degree {m k : ℕ} (G : Fin m → Fin k → Prop) (t : ℕ)
    (h : ∀ i, Fintype.card {j // G i j} ≤ 3) (i : Fin (m+t)) :
    Fintype.card {j // IndependentSetGrid.padded G t i j} ≤ 3 := by
  induction i using Fin.addCases with
  | left i => simpa [IndependentSetGrid.padded] using h i
  | right i => simp [IndependentSetGrid.padded]

private theorem padded_column_degree {m k : ℕ} (G : Fin m → Fin k → Prop) (t : ℕ)
    (h : ∀ j, Fintype.card {i // G i j} ≤ 3) (j : Fin k) :
    Fintype.card {i // IndependentSetGrid.padded G t i j} ≤ 3 := by
  let f : {i // G i j} → {i // IndependentSetGrid.padded G t i j} :=
    fun i => ⟨i.val.castAdd t, by simpa [IndependentSetGrid.padded] using i.property⟩
  have hf : Function.Surjective f := by
    rintro ⟨i, hi⟩
    induction i using Fin.addCases with
    | left i => exact ⟨⟨i, by simpa [IndependentSetGrid.padded] using hi⟩, rfl⟩
    | right i => simp [IndependentSetGrid.padded] at hi
  exact (Fintype.card_le_of_surjective f hf).trans (h j)

/-- Every finite graph's independent-set polynomial is a projection of that of
a bipartite graph of degree at most three, at every size at least `|V| + 25|E|`. -/
theorem exists_gridProjection_of_polynomial {R V E : Type*} [CommRing R] [Fintype V] [Fintype E]
    (l r : E → V) {N : ℕ} (hN : Fintype.card V + 25 * Fintype.card E ≤ N) :
    Nonempty (GridProjection R (V × Bool) (polynomial R l r) N) := by
  let a := Fintype.card (IndependentSetCubic.Vertex l r)
  let b := Fintype.card (IndependentSetCubic.Edge l r)
  let t := N - (a + b)
  let G := numberedIncidence (IndependentSetCubic.left l r) (IndependentSetCubic.right l r)
  have hab : a + b = Fintype.card V + 25 * Fintype.card E := by
    dsimp only [a, b]
    rw [IndependentSetCubic.card_vertex, IndependentSetCubic.card_edge]
    omega
  let p := IndependentSetGrid.paddingProjection (R := R) a b t
  let q := numberedProjection (R := R) (V := IndependentSetCubic.Vertex l r)
    (E := IndependentSetCubic.Edge l r)
  let s := IndependentSetCubic.projection (R := R) l r
  refine ⟨{ m := a + t, k := b, size_eq := by dsimp [t]; omega
            edge := IndependentSetGrid.padded G t
            row_degree := padded_row_degree G t
              (row_degree_le _ _ 3 (fun v => by
                simpa only [← Nat.card_eq_fintype_card] using IndependentSetCubic.degree_le_three l r v))
            col_degree := padded_column_degree G t fun j => (column_degree_le _ _ j).trans (by decide)
            pin := fun i => ((p i).elim q Sum.inr).elim s Sum.inr
            identity := ?_ }⟩
  rw [← project_comp, ← project_comp]
  rw [show project p (IndependentSetGrid.polynomial (IndependentSetGrid.padded G t)) =
      IndependentSetGrid.polynomial G from IndependentSetGrid.project_padded_polynomial G t]
  rw [show project q (IndependentSetGrid.polynomial G) = _ from project_numbered_polynomial _ _]
  exact IndependentSetCubic.project_polynomial l r

end IndependentSetGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.IndependentSetGraph.IndependentSetCompleteGraphs
section
/-! # Bipartite subcubic projections for finite tables and Hamiltonian cycle -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace IndependentSetGraph
open scoped Classical BigOperators
noncomputable section

/-- Every finite table of signed, weighted local choices projects from a bipartite
subcubic independent-set polynomial at each sufficiently large size. -/
theorem exists_gridProjection_of_choices {R σ I : Type*} [CommRing R] {A : I → Type*}
    [Fintype I] [∀ i, Fintype (A i)] (conflict : Sigma A → Sigma A → Prop)
    (w : Sigma A → ProjectionAtom R σ) {N : ℕ}
    (hN : Fintype.card (Sigma A) + Fintype.card I +
      25 * (Fintype.card (Sigma A)^2 + Fintype.card (Sigma A)) ≤ N) :
    Nonempty (GridProjection R σ (∑ s : ∀ i, A i, if compatibleSelector conflict s then
      ∏ i, atomPolynomial (w ⟨i,s i⟩) else 0) N) := by
  have hsize : Fintype.card (ChoiceVertex A) + 25 * Fintype.card (ChoiceEdge conflict) ≤ N := by
    rw [choice_vertex_card]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left 25 (choice_edge_card_le conflict)) _).trans hN
  obtain ⟨G⟩ := exists_gridProjection_of_polynomial (R := R) (choiceLeft conflict) (choiceRight conflict) hsize
  rw [← choice_projection conflict w]
  exact ⟨G.project (markedProjection w)⟩

/-- The ordinary directed Hamiltonian-cycle polynomial projects from a
bipartite subcubic independent-set polynomial at every size above this bound. -/
theorem exists_gridProjection_of_hamiltonian (R : Type*) [CommRing R] {m N : ℕ}
    (hm : 2 ≤ m) (hN : m^3 + m + 25 * (m^6 + m^3) ≤ N) :
    Nonempty (GridProjection R (Fin m × Fin m) (hamiltonianCyclePolynomial R m) N) := by
  let : NeZero m := ⟨by omega⟩
  have hsize : Fintype.card (TourVertex m) + 25 * Fintype.card (TourEdge m) ≤ N :=
    (Nat.add_le_add (tour_vertex_card_le m) (Nat.mul_le_mul_left 25 (tour_edge_card_le m))).trans hN
  obtain ⟨G⟩ := exists_gridProjection_of_polynomial (R := R) (tourLeft m) (tourRight m) hsize
  rw [← tour_projection R hm]
  exact ⟨G.project (tourProjection R m)⟩

end
end IndependentSetGraph

end SpectralBooks
end LinearAlgebra
end OAI
end
