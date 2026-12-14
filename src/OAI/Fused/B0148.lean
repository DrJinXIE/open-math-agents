-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0120
import OAI.Fused.B0046x3
import OAI.Fused.B0056x3
import OAI.Fused.B0056x4
import OAI.Fused.B0081x1
import OAI.LinearAlgebra.SpectralBooks.BooleanChoice.BooleanNetworkChoiceTable

-- SOURCE OAI.LinearAlgebra.SpectralBooks.IndependentSetHardness
section
/-! # Stretched-exponential hardness of subcubic bipartite independent-set grids

A polynomial-size projection at every larger order transfers a border-size
exponent to the corresponding homogeneous graph polynomials. The source order
for target order `N` is the integer part of the inverse polynomial growth law.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
section
open Filter
open scoped Classical

structure SubcubicGrid (N : ℕ) where
  m : ℕ
  k : ℕ
  order : m + k = N
  edge : Fin m → Fin k → Prop
  row_degree : ∀ i, Fintype.card {j // edge i j} ≤ 3
  col_degree : ∀ j, Fintype.card {i // edge i j} ≤ 3

/-- In each sufficiently large order the degree component of the graph polynomial
has the stated border-size lower bound. -/
def HardSubcubicGrids (F : Type*) [Field F] (δ : ℝ) : Prop :=
  ∃ G : (N : ℕ) → SubcubicGrid N, ∀ᶠ N : ℕ in atTop,
    DegreeBorderSizeAtLeast N ((2:ℝ)^((N:ℝ)^δ)) (IndependentSetGrid.polynomial (R := F) (G N).edge)

namespace IndependentSetGraph

theorem GridProjection.borderSize_le {F σ : Type*} [Field F] {N : ℕ} {f : MvPolynomial σ F}
    (G : GridProjection F σ f N) (d : ℕ) :
    degreeBorderSize d f ≤ 2*(N+1)^2*degreeBorderSize N (IndependentSetGrid.polynomial (R := F) G.edge) := by
  have hh := IndependentSetGrid.polynomial_isHomogeneous (R := F) G.edge
  rw [G.size_eq] at hh
  have h := degreeBorderSize_projection_le N d G.pin _ hh
  change degreeBorderSize d (IndependentSetGraph.project G.pin _) ≤ _ at h
  simpa only [G.identity] using h

private def GridProjection.grid {R σ : Type*} [CommRing R] {N : ℕ} {f : MvPolynomial σ R}
    (G : GridProjection R σ f N) : SubcubicGrid N :=
  ⟨G.m, G.k, G.size_eq, G.edge, G.row_degree, G.col_degree⟩

private def fallbackGrid (N : ℕ) : SubcubicGrid N :=
  ⟨N, 0, Nat.add_zero _, fun _ _ => False, by simp, by simp⟩

/-- Projecting a stretched-exponentially hard family from the grids at each
larger order gives the graph lower bound at all sufficiently large orders. -/
theorem hardSubcubicGrids_of_polynomial_projections {F : Type*} [Field F] {σ : ℕ → Type*}
    (f : (n : ℕ) → MvPolynomial (σ n) F) {A b : ℕ} (hA : 0 < A) (hb : 0 < b)
    (projected : ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, A*n^b ≤ N → Nonempty (GridProjection F (σ n) (f n) N))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hgap : δ < ε / b)
    (hlower : ∀ᶠ n : ℕ in atTop, DegreeBorderSizeAtLeast n ((2:ℝ)^((n:ℝ)^ε)) (f n)) :
    HardSubcubicGrids F δ := by
  classical
  have hAr : 0 < (A:ℝ) := by exact_mod_cast hA
  have hbr : 0 < (b:ℝ) := by exact_mod_cast hb
  let n := paddingIndex (A := (A:ℝ)) (b := (b:ℝ))
  let good (N : ℕ) := Nonempty (GridProjection F (σ (n N)) (f (n N)) N)
  have eventually_good : ∀ᶠ N : ℕ in atTop, good N := by
    filter_upwards [(paddingIndex_tendsto hAr hbr).eventually projected] with N hp
    apply hp
    have bound := paddingIndex_bound hAr hbr N
    rw [Real.rpow_natCast] at bound
    exact_mod_cast bound
  let G (N : ℕ) : SubcubicGrid N := if hp : good N then hp.some.grid else fallbackGrid N
  refine ⟨G, ?_⟩
  let source (i : ℕ) := degreeBorderSize i (f i)
  let target (N : ℕ) := degreeBorderSize N (IndependentSetGrid.polynomial (R := F) (G N).edge)
  apply borderSize_lower_of_indexed_padding (source := source) (target := target) hAr hbr
    (C := 2) (by norm_num) hε hδ hgap hlower
  filter_upwards [eventually_good] with N hp
  have hbnd := (hp.some.borderSize_le (n N))
  change (degreeBorderSize (n N) (f (n N)) : ℝ) ≤ 2 * ((N:ℝ)+1)^2 *
    (1+(degreeBorderSize N (IndependentSetGrid.polynomial (R := F) (G N).edge) : ℝ))
  dsimp only [G]
  rw [dite_eq_left hp]
  exact_mod_cast hbnd.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ 1))

/-- A table needs at most `51*u²` grid vertices when its block and option
counts sum to at most the positive budget `u`. -/
theorem ChoiceTable.gridProjection {R σ : Type*} [CommRing R] (t : ChoiceTable R σ) {u N : ℕ}
    (hu : 0 < u) (ht : t.size ≤ u) (hN : 51*u^2 ≤ N) : Nonempty (GridProjection R σ t.polynomial N) := by
  apply exists_gridProjection_of_choices t.conflict t.w
  let q := Fintype.card (Sigma t.Option)
  let d := Fintype.card t.Block
  change q + d + 25*(q^2+q) ≤ N
  change d + q ≤ u at ht
  have hq : q ≤ u := by omega
  have hs : q^2 ≤ u^2 := Nat.pow_le_pow_left hq 2
  have hu2 : u ≤ u^2 := by nlinarith
  omega

/-- Flattening the local verifier to a grid squares its size bound. -/
theorem HasPolynomialChoicePresentation.gridProjections {R : Type*} [CommRing R] {σ : ℕ → Type*}
    {f : (n : ℕ) → MvPolynomial (σ n) R} (hp : HasPolynomialChoicePresentation R f) :
    ∃ A k : ℕ, 0 < A ∧ 0 < k ∧ ∀ᶠ n : ℕ in atTop,
      ∀ N : ℕ, A*n^k ≤ N → Nonempty (GridProjection R (σ n) (f n) N) := by
  obtain ⟨C,b,hC,hb, hp⟩ := hp
  refine ⟨51*C^2, 2*b, by positivity, by positivity, ?_⟩
  filter_upwards [hp, eventually_ge_atTop 1] with n ht hn
  obtain ⟨t,htf,ht⟩ := ht
  intro N hN
  rw [← htf]
  apply t.gridProjection (u := C*n^b) (Nat.mul_pos hC (pow_pos (by omega) _)) ht
  convert hN using 1
  simp [mul_pow, ← pow_mul, Nat.mul_comm b 2, Nat.mul_assoc]

theorem hardSubcubicGrids_of_choicePresentation {F : Type*} [Field F] {σ : ℕ → Type*}
    (f : (n : ℕ) → MvPolynomial (σ n) F) (hp : HasPolynomialChoicePresentation F f)
    {ε : ℝ} (hε : 0 < ε)
    (hlower : ∀ᶠ n : ℕ in atTop, DegreeBorderSizeAtLeast n ((2:ℝ)^((n:ℝ)^ε)) (f n)) :
    ∃ δ : ℝ, 0 < δ ∧ HardSubcubicGrids F δ := by
  obtain ⟨A,k,hA,hk,hp⟩ := hp.gridProjections
  have hkr : 0 < (k:ℝ) := by exact_mod_cast hk
  have hpos : 0 < ε / k := div_pos hε hkr
  exact ⟨(ε / k) / 2, by positivity, hardSubcubicGrids_of_polynomial_projections f hA hk hp
    hε (by positivity) (by linarith) hlower⟩

/-- The independent-set part of the Tree corollary from a local verifier for
the signed universal polynomial and its degree-component lower bound. -/
theorem hardSubcubicGrids_of_signedWitness {F : Type*} [Field F]
    (hp : HasPolynomialChoicePresentation F (signedWitnessPolynomial F)) {ε : ℝ}
    (hε : 0 < ε) (hard : SignedWitnessHardness F ε) :
    ∃ δ : ℝ, 0 < δ ∧ HardSubcubicGrids F δ :=
  hardSubcubicGrids_of_choicePresentation _ hp hε hard

end IndependentSetGraph
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BooleanChoice.SignedBooleanGraphHardness
section
/-! # Signed Boolean verifier circuits give hard independent-set grids -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
namespace BooleanChoice
open Filter ExactQuantumFactoring IndependentSetGraph
open scoped BigOperators

theorem choicePresentation_signedWitness {R : Type*} [CommRing R] (h : PolynomialSignedVerifier) :
    HasPolynomialChoicePresentation R (signedWitnessPolynomial R) := by
  obtain ⟨C,b,hC,hb,h⟩ := h
  refine ⟨8 * C,b,by positivity,hb,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨g,c,hsize,hs⟩ := hn
  refine ⟨choiceTable c, ?_, (choiceTable_size c).trans ?_⟩
  · rw [choiceTable_polynomial, signedWitnessPolynomial]
    apply Finset.sum_congr rfl
    intro x _
    rw [← hs, pathCoefficient, Int.cast_sum, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    simp [signedValue, apply_ite Int.cast]
  · simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 8 hsize

theorem hardSubcubicGrids_of_signedVerifier {F : Type*} [Field F]
    (verified : PolynomialSignedVerifier) {ε : ℝ} (hε : 0 < ε) (hard : SignedWitnessHardness F ε) :
    ∃ δ : ℝ, 0 < δ ∧ HardSubcubicGrids F δ :=
  hardSubcubicGrids_of_signedWitness (choicePresentation_signedWitness verified) hε hard

end BooleanChoice

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.IndependentSetGraph.HamiltonianProjectionHardness
section
/-! # Hard families obtained by projections of directed Hamiltonian cycles -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
namespace IndependentSetGraph
open Filter
open scoped Classical BigOperators

/-- At positive order the subtype of Hamiltonian permutations equals the filtered
permutation sum using the nonempty spanning-cycle convention. -/
theorem hamiltonianCyclePolynomial_eq_spanning (R : Type*) [CommSemiring R] {m : ℕ} (hm : 0 < m) :
    hamiltonianCyclePolynomial R m =
      ∑ p ∈ Finset.univ.filter (fun p : Equiv.Perm (Fin m) => 0 < m ∧ p.IsCycleOn Set.univ),
        ∏ i : Fin m, MvPolynomial.X (i,p i) := by
  exact (Finset.sum_subtype (p:=fun p : Equiv.Perm (Fin m) => p.IsCycleOn Set.univ)
    (Finset.univ.filter (fun p : Equiv.Perm (Fin m) => 0 < m ∧ p.IsCycleOn Set.univ))
    (fun _ => by simp [hm])
    (fun p : Equiv.Perm (Fin m) => ∏ i : Fin m, MvPolynomial.X (R:=R) (i,p i))).symm

/-- Composing any polynomially bounded family of Hamiltonian projections with
the signed independent-set gadgets supplies grids of every sufficiently large order. -/
theorem gridProjections_of_hamiltonian {F : Type*} [Field F] {σ : ℕ → Type*}
    (f : (n : ℕ) → MvPolynomial (σ n) F) (j : ℕ → ℕ) (hj : ∀ n, 2 ≤ j n)
    {A b : ℕ} (size : ∀ᶠ n : ℕ in atTop, j n ^ 3 + j n + 25 * (j n ^ 6 + j n ^ 3) ≤ A*n^b)
    (projection : ∀ n, ∃ p : (Fin (j n) × Fin (j n)) → ProjectionAtom F (σ n),
      project p (hamiltonianCyclePolynomial F (j n)) = f n) :
    ∃ C d : ℕ, 0 < C ∧ 0 < d ∧ ∀ᶠ n : ℕ in atTop,
      ∀ N : ℕ, C*n^d ≤ N → Nonempty (GridProjection F (σ n) (f n) N) := by
  refine ⟨A+1,b+1,Nat.succ_pos _,Nat.succ_pos _,?_⟩
  filter_upwards [size,eventually_ge_atTop 1] with n hn hpos
  intro N hN
  have hbound : A*n^b ≤ (A+1)*n^(b+1) :=
    Nat.mul_le_mul (Nat.le_succ A) (Nat.pow_le_pow_right hpos (Nat.le_succ b))
  obtain ⟨grid⟩ := exists_gridProjection_of_hamiltonian F (hj n) (hn.trans (hbound.trans hN))
  obtain ⟨p,hp⟩ := projection n
  rw [← hp]
  exact ⟨grid.project p⟩

end IndependentSetGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.IndependentSetGraph.IntegralIndependentSetFamily
section
/-! # One integral independent-set graph family in every characteristic

The graph and the variable-or-integer substitutions can be chosen over the
integers. Scalar extension preserves those substitutions and the graph itself.
Thus the order and the adjacency relation are independent of the ground field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
namespace IndependentSetGraph
open Filter
open scoped Classical
universe u

theorem map_project {R S σ τ : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p : σ → ProjectionAtom R τ) (f : MvPolynomial σ R) :
    MvPolynomial.map φ (project p f) = project (fun i => (p i).map id φ) (MvPolynomial.map φ f) := by
  simp only [project, MvPolynomial.aeval_eq_bind₁, MvPolynomial.map_bind₁]
  congr 2
  funext i
  cases h : p i <;> simp [atomPolynomial]

theorem map_gridPolynomial {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {m k : ℕ}
    (G : Fin m → Fin k → Prop) : MvPolynomial.map φ (IndependentSetGrid.polynomial G) =
      IndependentSetGrid.polynomial (R := S) G := by
  simp [IndependentSetGrid.polynomial, IndependentSetGrid.generatingSum, map_sum, apply_ite, map_prod]

/-- Scalar extension specializes the same graph and the same pins. -/
def GridProjection.map {R S σ : Type*} [CommRing R] [CommRing S] {N : ℕ} {f : MvPolynomial σ R}
    (G : GridProjection R σ f N) (φ : R →+* S) : GridProjection S σ (MvPolynomial.map φ f) N where
  m := G.m
  k := G.k
  size_eq := G.size_eq
  edge := G.edge
  row_degree := G.row_degree
  col_degree := G.col_degree
  pin i := (G.pin i).map id φ
  identity := by
    simpa only [map_project, map_gridPolynomial] using congrArg (MvPolynomial.map φ) G.identity

private def integralGrid {σ : Type*} {f : MvPolynomial σ ℤ} {N : ℕ}
    (G : GridProjection ℤ σ f N) : SubcubicGrid N :=
  ⟨G.m, G.k, G.size_eq, G.edge, G.row_degree, G.col_degree⟩

/-- The very same graphs serve every field and every source exponent. -/
theorem exists_gridFamily_of_integral_projections {σ : ℕ → Type*}
    (f : (n : ℕ) → MvPolynomial (σ n) ℤ) {A b : ℕ} (hA : 0 < A) (hb : 0 < b)
    (hproj : ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, A*n^b ≤ N → Nonempty (GridProjection ℤ (σ n) (f n) N)) :
    ∃ G : (N : ℕ) → SubcubicGrid N, ∀ (F : Type u) [Field F] {ε δ : ℝ}, 0 < ε → 0 < δ → δ < ε / b →
      (∀ᶠ n : ℕ in atTop, DegreeBorderSizeAtLeast n ((2:ℝ)^((n:ℝ)^ε))
        (MvPolynomial.map (Int.castRingHom F) (f n))) →
      ∀ᶠ N : ℕ in atTop, DegreeBorderSizeAtLeast N ((2:ℝ)^((N:ℝ)^δ))
        (IndependentSetGrid.polynomial (R := F) (G N).edge) := by
  classical
  have hAr : 0 < (A:ℝ) := by exact_mod_cast hA
  have hbr : 0 < (b:ℝ) := by exact_mod_cast hb
  let n := paddingIndex (A := (A:ℝ)) (b := (b:ℝ))
  let good (N : ℕ) := Nonempty (GridProjection ℤ (σ (n N)) (f (n N)) N)
  have hg : ∀ᶠ N : ℕ in atTop, good N := by
    filter_upwards [(paddingIndex_tendsto hAr hbr).eventually hproj] with N h
    apply h
    have bound := paddingIndex_bound hAr hbr N
    rw [Real.rpow_natCast] at bound
    exact_mod_cast bound
  let G (N : ℕ) : SubcubicGrid N := if h : good N then integralGrid h.some else
    ⟨N, 0, Nat.add_zero _, fun _ _ => False, by simp, by simp⟩
  refine ⟨G, ?_⟩
  intro F inst ε δ hε hδ hgap hlower
  let source (i : ℕ) := degreeBorderSize i (MvPolynomial.map (Int.castRingHom F) (f i))
  let target (N : ℕ) := degreeBorderSize N (IndependentSetGrid.polynomial (R := F) (G N).edge)
  apply borderSize_lower_of_indexed_padding (source := source) (target := target) hAr hbr
    (C := 2) (by norm_num) hε hδ hgap hlower
  filter_upwards [hg] with N h
  have bound := (h.some.map (Int.castRingHom F)).borderSize_le (n N)
  dsimp only [target, source, G]
  rw [dite_eq_left h]
  exact_mod_cast bound.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ 1))

/-- A polynomial-size signed Boolean verifier selects one graph per order
whose border lower bound transfers simultaneously to every characteristic. -/
theorem exists_gridFamily_of_signedVerifier (h : BooleanChoice.PolynomialSignedVerifier) :
    ∃ (b : ℕ) (G : (N : ℕ) → SubcubicGrid N), 0 < b ∧
      ∀ (F : Type u) [Field F] {ε δ : ℝ}, 0 < ε → 0 < δ → δ < ε / b → SignedWitnessHardness F ε →
        ∀ᶠ N : ℕ in atTop, DegreeBorderSizeAtLeast N ((2:ℝ)^((N:ℝ)^δ))
          (IndependentSetGrid.polynomial (R := F) (G N).edge) := by
  obtain ⟨A,b,hA,hb,hp⟩ := (BooleanChoice.choicePresentation_signedWitness (R := ℤ) h).gridProjections
  obtain ⟨G,hG⟩ := exists_gridFamily_of_integral_projections _ hA hb hp
  refine ⟨b,G,hb,?_⟩
  intro F inst ε δ hε hδ hgap hard
  apply hG F hε hδ hgap
  simpa only [map_signedWitnessPolynomial, SignedWitnessHardness] using hard

end IndependentSetGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end
