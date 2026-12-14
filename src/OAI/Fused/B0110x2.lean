-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.VPVNP.HardnessCNF
import OAI.Computability.VPVNP.HardnessQuery
import OAI.Fused.B0072x13
import OAI.Fused.B0070x4
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import OAI.Fused.B0047
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import OAI.Fused.B0073
import OAI.Computability.VPVNP.HCForwardSpanning
import OAI.Fused.B0033x4
import OAI.Fused.B0086
import OAI.Computability.VPVNP.CircuitGrammar
import Mathlib.LinearAlgebra.Matrix.Rank
import OAI.Fused.B0019x3
import OAI.Fused.B0077x1
import Mathlib.Logic.Equiv.Set

-- SOURCE OAI.Computability.VPVNP.HardnessWeights
section
/-!
# Generating polynomials of satisfying assignments

Weights may live in any commutative semiring. When each weight is a variable or
a scalar, the literal CNF test realizes this polynomial by a projection of the
universal integer family. Its source index is polynomial when the number of
Boolean variables and the total number of literals are polynomial.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace HardnessCNF

open MvPolynomial
open scoped Classical

/-- Sum of assignment weights over the satisfying assignments of a CNF. -/
noncomputable def weightedCNF {R : Type*} [CommSemiring R] {k : ℕ}
    (φ : CNF k) (weight : Fin k → R) : R :=
  ∑ x, if Satisfies φ x then ∏ i, if x i then weight i else 1 else 0

theorem weightedCNF_eq_query {R τ : Type*} [CommRing R] {k : ℕ}
    (φ : CNF k) (weight : Projection R (Fin k) τ) :
    weightedCNF φ (fun i => (weight i).elim X C) =
      weightedPredicate (fun x => (query φ).eval x (literalCount φ) (query φ).start) weight := by
  unfold weightedPredicate weightedCNF
  apply Finset.sum_congr rfl
  intro x _
  simp only [query_eval_iff φ x le_rfl]

theorem weightedCNF_PProjects {F : Type*} [Field F] {τ : ℕ → Type} {k : ℕ → ℕ}
    (φ : ∀ n, CNF (k n)) (weights : ∀ n, Projection F (Fin (k n)) (τ n))
    (hk : PolynomiallyBounded k) (hsize : PolynomiallyBounded fun n => literalCount (φ n)) :
    PProjects (fun n => weightedCNF (φ n) (fun i => (weights n i).elim X C))
      (fun n => MvPolynomial.map (Int.castRingHom F) (P n)) := by
  simp_rw [weightedCNF_eq_query]
  apply weightedQuery_PProjects (hk := hk) (hf := hsize)
  simpa only [card_state] using (PolynomiallyBounded.const 2).add hsize

end HardnessCNF

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ExactOneSize
section
/-!
# Size of the exact-one verifier

A clause with `m` occurrences has `m` selector bits and `m²` filler bits.
The selector clause has `m` literals, and each of its `m²` pair clauses has at
most three literals. Summing over the original clauses gives quadratic bounds
in the total number of literal occurrences, even in the presence of empty clauses.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ExactOne

open HardnessCNF

variable {k : ℕ}

/-- Sum of the clause lengths in their indexed presentation. -/
theorem sum_lengths (φ : CNF k) : (∑ c : Fin φ.length, φ[c].length) = literalCount φ := by
  rw [← Fin.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map φ List.length)

private theorem sum_squares_le (φ : CNF k) :
    (∑ c : Fin φ.length, φ[c].length ^ 2) ≤ literalCount φ ^ 2 := by
  calc
    _ ≤ ∑ c : Fin φ.length, φ[c].length * literalCount φ := by
      apply Finset.sum_le_sum
      intro c hc
      rw [pow_two, ← sum_lengths]
      exact Nat.mul_le_mul_left _ (Finset.single_le_sum (fun i _ => Nat.zero_le (φ[i].length)) hc)
    _ = _ := by rw [← Finset.sum_mul, sum_lengths, pow_two]

/-- The selectors and fillers use at most `L + L²` new variables. -/
theorem width_le (φ : CNF k) : width φ ≤ k + literalCount φ + literalCount φ ^ 2 := by
  simp only [width, Slot, Occ, PairOcc, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin,
    Fintype.card_prod, ← pow_two, sum_lengths, Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add_left (sum_squares_le φ) _) _

private theorem rows_length (φ : CNF k) (c : Fin φ.length) :
    (rows φ c).length = 1 + φ[c].length ^ 2 := by
  simp [rows, List.length_flatMap, pow_two, Nat.add_comm]

/-- One selector clause is retained per original clause, including empty ones. -/
theorem length_augment_le (φ : CNF k) : (augment φ).length ≤ φ.length + literalCount φ ^ 2 := by
  rw [augment, List.length_flatMap, ← Fin.sum_univ_def]
  simp only [rows_length, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
  exact Nat.add_le_add_left (sum_squares_le φ) _

private theorem literalCount_flatMap {A : Type*} (xs : List A) (f : A → CNF k) :
    literalCount (xs.flatMap f) = (xs.map fun a => literalCount (f a)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simpa [literalCount] using ih

private theorem pairClause_length_le (φ : CNF k) (c : Fin φ.length) (i j : Fin (φ[c].length)) :
    (pairClause φ c i j).length ≤ 3 := by
  by_cases h : j ≤ i <;> simp [pairClause, h]

private theorem literalCount_rows_le (φ : CNF k) (c : Fin φ.length) :
    literalCount (rows φ c) ≤ φ[c].length + 3 * φ[c].length ^ 2 := by
  change (selectorClause φ c).length + literalCount _ ≤ _
  simp only [selectorClause, List.length_map, List.length_finRange, literalCount_flatMap,
    ← Fin.sum_univ_def]
  apply Nat.add_le_add_left
  have h (i : Fin (φ[c].length)) : literalCount ((List.finRange _).map (pairClause φ c i)) ≤
      φ[c].length * 3 := by
    simp only [literalCount, List.map_map, ← Fin.sum_univ_def]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => pairClause_length_le φ c i j)
  simpa [pow_two, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

/-- A bound depending only on literal occurrences, even with arbitrarily many empty clauses. -/
theorem literalCount_augment_le (φ : CNF k) :
    literalCount (augment φ) ≤ literalCount φ + 3 * literalCount φ ^ 2 := by
  rw [augment, literalCount_flatMap, ← Fin.sum_univ_def]
  calc
    _ ≤ ∑ c : Fin φ.length, (φ[c].length + 3 * φ[c].length ^ 2) :=
      Finset.sum_le_sum (fun c _ => literalCount_rows_le φ c)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, sum_lengths, ← Finset.mul_sum]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (sum_squares_le φ)) _

/-- Polynomially bounded families of CNF verifiers retain polynomial width and literal count. -/
theorem polynomial_bounds {k : ℕ → ℕ} (φ : ∀ n, CNF (k n))
    (hk : PolynomiallyBounded k) (hL : PolynomiallyBounded fun n => literalCount (φ n)) :
    PolynomiallyBounded (fun n => width (φ n)) ∧
      PolynomiallyBounded (fun n => literalCount (augment (φ n))) :=
  ⟨((hk.add hL).add (hL.pow 2)).of_le (fun n => width_le (φ n)),
    (hL.add ((PolynomiallyBounded.const 3).mul (hL.pow 2))).of_le
      (fun n => literalCount_augment_le (φ n))⟩

end ExactOne

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ExactOneOccurrences
section
/-!
# Flattening exact-one literal occurrences for the graph reductions

The graph for Hamiltonian cycles and the graph for cycle covers have one indexed
occurrence per literal position. Each occurrence retains its variable, clause,
and polarity. Multiple occurrences of the same literal stay distinct.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ExactOne

open HardnessCNF

variable {k : ℕ}

theorem card_occ (φ : CNF k) : Fintype.card (Occ φ) = literalCount φ := by
  simp only [Occ, Fintype.card_sigma, Fintype.card_fin, sum_lengths]

/-- The graph may number occurrences by any bijection. -/
noncomputable def occurrenceIndex (φ : CNF k) : Fin (literalCount φ) ≃ Occ φ :=
  (Fintype.equivFinOfCardEq (card_occ φ)).symm

/-- The variable, clause and satisfying bit of occurrence `j`. -/
noncomputable def occurrences (φ : CNF k) (j : Fin (literalCount φ)) :
    Fin k × Fin φ.length × Bool :=
  let z := occurrenceIndex φ j
  let lit := φ[z.1][z.2]
  (lit.1, z.1, lit.2)

private theorem countP_eq_one_iff_position {A : Type*} (c : List A) (f : A → Bool) :
    c.countP f = 1 ↔ ∃! j : Fin c.length, f c[j] = true := by
  have hc : (List.finRange c.length).map (fun i : Fin c.length => c[i]) = c := by
    rw [← List.ofFn_eq_map]
    exact List.ofFn_getElem
  have h := countP_finRange_eq_one (fun i : Fin c.length => f c[i])
  have eqCount := congrArg (List.countP f) hc
  rw [List.countP_map] at eqCount
  rw [← eqCount]
  exact h

private theorem existsUnique_occ_iff (φ : CNF k) (x : Fin k → Bool) (a : Fin φ.length) :
    (∃! z : Occ φ, z.1 = a ∧ x (φ[z.1][z.2]).1 = (φ[z.1][z.2]).2) ↔
      ∃! i : Fin φ[a].length, x (φ[a][i]).1 = (φ[a][i]).2 := by
  constructor
  · rintro ⟨⟨c, i⟩, ⟨rfl, hi⟩, hu⟩
    refine ⟨i, hi, fun j hj => ?_⟩
    exact eq_of_heq (Sigma.mk.inj_iff.mp (hu ⟨c, j⟩ ⟨rfl, hj⟩)).2
  · rintro ⟨i, hi, hu⟩
    refine ⟨⟨a, i⟩, ⟨rfl, hi⟩, ?_⟩
    rintro ⟨c, j⟩ ⟨rfl, hj⟩
    exact congrArg (Sigma.mk c) (hu j hj)

/-- Exact-one satisfaction is equivalent to one true numbered occurrence in each clause. -/
theorem holds_iff_unique_occurrence (φ : CNF k) (x : Fin k → Bool) :
    Holds φ x ↔ ∀ a : Fin φ.length, ∃! j : Fin (literalCount φ),
      (occurrences φ j).2.1 = a ∧ x (occurrences φ j).1 = (occurrences φ j).2.2 := by
  simp only [Holds, List.forall_mem_iff_get]
  apply forall_congr'
  intro a
  rw [countP_eq_one_iff_position]
  simp only [beq_iff_eq]
  exact (existsUnique_occ_iff φ x a).symm.trans
    (occurrenceIndex φ).existsUnique_congr_right.symm

/-- Any family member containing an empty clause has zero satisfying assignments. -/
theorem not_holds_of_nil_mem {φ : CNF k} (h : [] ∈ φ) (x : Fin k → Bool) : ¬ Holds φ x := by
  intro hx
  simpa using hx [] h

/-- Without empty clauses the graph's number of clause vertices is at most the literal count. -/
theorem length_le_literalCount_of_nil_notMem {φ : CNF k} (h : [] ∉ φ) :
    φ.length ≤ literalCount φ := by
  rw [← sum_lengths]
  have hpos (c : Fin φ.length) : 1 ≤ φ[c].length := by
    have hc : φ[c] ≠ [] := fun he => h (he ▸ List.getElem_mem _)
    exact List.length_pos_iff.mpr hc
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun c _ => hpos c)

end ExactOne

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PermanentClauseChoices
section
/-!
# Clause choices in the cycle-cover reduction

In an exact-one assignment each clause has a unique chosen occurrence. Conversely,
matching all chosen occurrences against the active arcs of the variable rings forces
that assignment to satisfy the exact-one conditions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open HardnessCNF ExactOne

variable {k m c : ℕ}

/-- Each clause chooses an occurrence which belongs to it. -/
def ownerOK (occ : Fin m → Fin k × Fin c × Bool) (y : Fin c → Fin m) : Prop :=
  ∀ a, (occ (y a)).2.1 = a

/-- The occurrence numbered `j` is the choice of its clause. -/
def selected (occ : Fin m → Fin k × Fin c × Bool) (y : Fin c → Fin m) (j : Fin m) : Prop :=
  y (occ j).2.1 = j

private def compatible (occ : Fin m → Fin k × Fin c × Bool)
    (x : Fin k → Bool) (y : Fin c → Fin m) : Prop :=
  ownerOK occ y ∧ ∀ j, selected occ y j ↔ x (occ j).1 = (occ j).2.2

private theorem unique_in_clause (occ : Fin m → Fin k × Fin c × Bool)
    (x : Fin k → Bool) (y : Fin c → Fin m) (hy : compatible occ x y) (a : Fin c) :
    ∃! j, (occ j).2.1 = a ∧ x (occ j).1 = (occ j).2.2 := by
  refine ⟨y a, ⟨hy.1 a, (hy.2 _).mp ?_⟩, ?_⟩
  · exact congrArg y (hy.1 a)
  · rintro j ⟨hj, h⟩
    have hs := (hy.2 j).mpr h
    simpa [selected, hj] using hs.symm

private theorem unique_selection (occ : Fin m → Fin k × Fin c × Bool)
    (x : Fin k → Bool)
    (h : ∀ a, ∃! j, (occ j).2.1 = a ∧ x (occ j).1 = (occ j).2.2) :
    ∃! y, compatible occ x y := by
  classical
  choose y hy hu using h
  have hcomp : compatible occ x y := by
    refine ⟨fun a => (hy a).1, fun j => ?_⟩
    constructor
    · intro hj
      have ha := (hy (occ j).2.1).2
      rwa [hj] at ha
    · intro hj
      exact (hu (occ j).2.1 j ⟨rfl, hj⟩).symm
  refine ⟨y, hcomp, ?_⟩
  intro z hz
  funext a
  apply hu a (z a)
  exact ⟨hz.1 a, (hz.2 _).mp (congrArg z (hz.1 a))⟩

open scoped Classical in
/-- The clause selector contributes precisely one copy of a compatible weight. -/
theorem sum_clause_choices {R : Type*} [CommSemiring R]
    (φ : CNF k) (x : Fin k → Bool) (weight : R) :
    (∑ y : Fin φ.length → Fin (literalCount φ),
      if (∀ a, (occurrences φ (y a)).2.1 = a) ∧
          (∀ j, y (occurrences φ j).2.1 = j ↔ x (occurrences φ j).1 = (occurrences φ j).2.2)
      then weight else 0) = if Holds φ x then weight else 0 := by
  classical
  trans (∑ y, if compatible (occurrences φ) x y then weight else 0)
  · apply Finset.sum_congr rfl
    intro y _
    by_cases hy : compatible (occurrences φ) x y <;>
      simp only [compatible, ownerOK, selected] at hy ⊢ <;> simp [hy]
  by_cases h : Holds φ x
  · obtain ⟨y, hy, hu⟩ := unique_selection (occurrences φ) x ((holds_iff_unique_occurrence φ x).mp h)
    have eq_choice (z : Fin φ.length → Fin (literalCount φ)) :
        compatible (occurrences φ) x z ↔ z = y := ⟨hu z, fun hz => hz ▸ hy⟩
    simp [eq_choice, h]
  · have no_choice (y : Fin φ.length → Fin (literalCount φ)) :
        ¬ compatible (occurrences φ) x y := fun hy =>
      h ((holds_iff_unique_occurrence φ x).mpr (unique_in_clause _ _ y hy))
    simp [no_choice, h]

end PermanentReduction

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.CNFNormalization
section
/-!
# Bounding the number of clauses by the number of literals

A single empty clause rejects every assignment. Replacing an inconsistent
formula containing an empty clause by that clause alone controls its clause
count even when the input length bound counts only literal occurrences.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace HardnessCNF

variable {k : ℕ}

/-- Keep a single empty clause when the input contains one. -/
def normalizeClauses (φ : CNF k) : CNF k :=
  if [] ∈ φ then [[]] else φ

@[simp] theorem satisfies_normalizeClauses (φ : CNF k) (x : Fin k → Bool) :
    Satisfies (normalizeClauses φ) x ↔ Satisfies φ x := by
  by_cases h : [] ∈ φ
  · have hfalse : ¬ Satisfies φ x := fun hs => by simpa using hs [] h
    rw [iff_false_intro hfalse, normalizeClauses, ite_eq_left h]
    simp [Satisfies]
  · simp [normalizeClauses, h]

@[simp] theorem weightedCNF_normalizeClauses {R : Type*} [CommSemiring R] (φ : CNF k)
    (w : Fin k → R) : weightedCNF (normalizeClauses φ) w = weightedCNF φ w := by
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : Satisfies φ x
  · rw [ite_eq_left ((satisfies_normalizeClauses φ x).mpr hx), ite_eq_left hx]
  · rw [ite_eq_right (fun h => hx ((satisfies_normalizeClauses φ x).mp h)), ite_eq_right hx]

theorem literalCount_normalizeClauses_le (φ : CNF k) :
    literalCount (normalizeClauses φ) ≤ literalCount φ := by
  by_cases h : [] ∈ φ <;> simp [normalizeClauses, h, literalCount]

theorem length_normalizeClauses_le (φ : CNF k) :
    (normalizeClauses φ).length ≤ literalCount φ + 1 := by
  by_cases h : [] ∈ φ
  · simp [normalizeClauses, h]
  · simpa [normalizeClauses, h] using (ExactOne.length_le_literalCount_of_nil_notMem h).trans (Nat.le_succ _)

/-- For a family bounded in literal occurrences, both normalized size measures
are polynomially bounded. -/
theorem normalizeClauses_polynomial_bounds {k : ℕ → ℕ} (φ : ∀ n, CNF (k n))
    (h : PolynomiallyBounded fun n => literalCount (φ n)) :
    PolynomiallyBounded (fun n => literalCount (normalizeClauses (φ n))) ∧
      PolynomiallyBounded (fun n => (normalizeClauses (φ n)).length) :=
  ⟨h.of_le (fun n => literalCount_normalizeClauses_le (φ n)),
    (h.add (.const 1)).of_le (fun n => length_normalizeClauses_le (φ n))⟩

end HardnessCNF

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PermanentInterior
section
/-!
# The squarefree interior coefficient of a cycle-cover term

Once the directions of the ring rows and the choices of the clause rows
are fixed, each occurrence gadget sees two incoming bits. Its internal
rows cancel unless these bits agree. When they agree, the coefficient
retains the two exit columns precisely for the selected occurrence.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial
open scoped Classical

variable {k m c : ℕ} {R : Type*} [CommRing R]

theorem rowProduct_eq_expandedSum (occ : Fin m → Fin k × Fin c × Bool) (w : Fin k → R)
    (b : R) :
    sumAlgEquiv R (Interior m) (Exterior k m c) (rowProduct (graphMatrix occ w b)) =
      ∑ a : RingRow k m → Bool, ∑ y : Fin c → Fin m, expandedTerm occ w b a y := by
  rw [rowProduct_split]
  simp only [Fintype.prod_sum, Finset.mul_sum, Finset.sum_mul, expandedTerm]
  exact Finset.sum_comm

private theorem rearrange {A : Type*} [CommMonoid A] (g s d v z : A) :
    g * (s * (d * v)) * z = (s * d) * (g * v * z) := by ac_rfl

/-- Extracting the interior coefficient enforces both occurrence ownership and
agreement between the two incoming ports. -/
theorem coeff_expandedTerm (occ : Fin m → Fin k × Fin c × Bool) (w : Fin k → R)
    (b : R) (hb : -2 * b = 1) (a : RingRow k m → Bool) (y : Fin c → Fin m) :
    (expandedTerm occ w b a y).coeff (fullDegree (Interior m)) =
      if ownerOK occ y ∧
        (∀ g, a (markedPosition occ g) = (occ g).2.2 ↔ y (occ g).2.1 = g) then
        C (∏ u, ringWeight w u (a u)) *
          (directProduct occ a * ∏ g, if a (markedPosition occ g) = (occ g).2.2
            then X (ringExit occ g) * X (clauseExit occ g) else 1)
      else 0 := by
  by_cases hy : ownerOK occ y
  · let active (g : Fin m) := decide (a (markedPosition occ g) = (occ g).2.2)
    let picked (g : Fin m) := decide (y (occ g).2.1 = g)
    let scalar : MvPolynomial (Exterior k m c) R := C (∏ u, ringWeight w u (a u)) * directProduct occ a
    have hclause :
        (∏ i, if (occ (y i)).2.1 = i then X (y i, 1) else 0) =
          (∏ g, if picked g then X (g, (1 : Fin 3)) else 1 :
            MvPolynomial (Interior m) (MvPolynomial (Exterior k m c) R)) := by
      have own (i : Fin c) := hy i
      simp only [own, ite_true, picked, decide_eq_true_eq]
      exact prod_clause_ports y (fun g => (occ g).2.1) hy
        (fun g => (X (g, 1) : MvPolynomial (Interior m) (MvPolynomial (Exterior k m c) R)))
    have hweight :
        (∏ u, C (C (ringWeight w u (a u)))) =
          (C (C (∏ u, ringWeight w u (a u))) :
            MvPolynomial (Interior m) (MvPolynomial (Exterior k m c) R)) := by
      simp only [map_prod]
    have he :
        expandedTerm occ w b a y =
          C scalar * ((∏ g, rename (Prod.mk g)
            (equalityRows (C b) (X (ringExit occ g)) (X (clauseExit occ g)))) *
            (∏ g, if active g then X (g, (0 : Fin 3)) else 1) *
            (∏ g, if picked g then X (g, (1 : Fin 3)) else 1)) := by
      rw [expandedTerm, Finset.prod_mul_distrib, hweight, ringEntry_product, hclause]
      simp only [scalar, map_mul, active, decide_eq_true_eq]
      exact rearrange _ _ _ _ _
    have hb' : -2 * (C b : MvPolynomial (Exterior k m c) R) = 1 := by
      simpa [map_ofNat] using congrArg (C (σ := Exterior k m c)) hb
    have hagree : (∀ g, active g = picked g) ↔
        ∀ g, a (markedPosition occ g) = (occ g).2.2 ↔ y (occ g).2.1 = g := by
      simp [active, picked]
    rw [he, coeff_C_mul, coeff_portProduct _ hb']
    simp only [hagree, active, decide_eq_true_eq, hy, true_and, scalar]
    split_ifs <;> simp [mul_assoc]
  · have hbad : ∃ i, (occ (y i)).2.1 ≠ i := not_forall.mp hy
    obtain ⟨i, hi⟩ := hbad
    have hzero :
        (∏ j, if (occ (y j)).2.1 = j then X (y j, (1 : Fin 3)) else 0 :
            MvPolynomial (Interior m) (MvPolynomial (Exterior k m c) R)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp [expandedTerm, hzero, hy]

end PermanentReduction

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ExactOneSolutions
section
/-!
# The parsimonious conversion from CNF to exact-one constraints

For a satisfying assignment, the selector in each clause marks its first
satisfied literal. This fixes the filler of every implication. Conversely an
assignment meeting the exact-one constraints must use these same selectors
and fillers. Restricting to the input bits therefore gives a bijection.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ExactOne

open HardnessCNF

variable {k : ℕ}

private def hit (φ : CNF k) (y : Fin k → Bool) (c : Fin φ.length) (i : Fin (φ[c].length)) :
    Bool := y (φ[c][i]).1 == (φ[c][i]).2

private theorem satisfies_iff_hits (φ : CNF k) (y : Fin k → Bool) :
    Satisfies φ y ↔ ∀ c : Fin φ.length, ∃ i, hit φ y c i = true := by
  simp only [Satisfies, List.forall_mem_iff_get, List.exists_mem_iff_get, hit, beq_iff_eq]
  rfl

private theorem firstMatch_iff_needed (φ : CNF k) (y : Fin k → Bool) (c : Fin φ.length)
    (i : Fin (φ[c].length)) :
    firstMatch (hit φ y c) i = true ↔ ∀ j ≤ i, needed φ y c i j = true := by
  rw [firstMatch_iff]
  constructor
  · rintro ⟨hi, hprefix⟩ j hj
    rcases eq_or_lt_of_le hj with rfl | hlt
    · simpa [needed, hit] using hi
    · have h := hprefix j hlt
      simpa [needed, hit, hlt.ne] using h
  · intro h
    refine ⟨by simpa [needed, hit] using h i le_rfl, fun j hj => ?_⟩
    simpa [needed, hit, hj.ne] using h j hj.le

/-- The unique extension of a satisfying assignment sets the first-match selectors
and the complementary filler in each active implication. -/
private noncomputable def encode (φ : CNF k) (y : Fin k → Bool) : Fin (width φ) → Bool :=
  fun v => ((index φ).symm v).elim y (Sum.elim
    (fun ⟨c, i⟩ => firstMatch (hit φ y c) i)
    (fun ⟨c, i, j⟩ => if j ≤ i then needed φ y c i j && !(firstMatch (hit φ y c) i) else false))

@[simp] private theorem encode_data (φ : CNF k) (y : Fin k → Bool) (v : Fin k) :
    encode φ y (data φ v) = y v := by simp [encode, data]

@[simp] private theorem original_encode (φ : CNF k) (y : Fin k → Bool) :
    original φ (encode φ y) = y := by funext i; exact encode_data _ _ i

@[simp] private theorem encode_selector (φ : CNF k) (y : Fin k → Bool) (c : Fin φ.length)
    (i : Fin (φ[c].length)) : encode φ y (selector φ c i) = firstMatch (hit φ y c) i := by
  simp [encode, selector]

@[simp] private theorem encode_filler (φ : CNF k) (y : Fin k → Bool) (c : Fin φ.length)
    (i j : Fin (φ[c].length)) :
    encode φ y (filler φ c i j) =
      if j ≤ i then needed φ y c i j && !(firstMatch (hit φ y c) i) else false := by
  simp [encode, filler]

private theorem holds_encode (φ : CNF k) (y : Fin k → Bool) (hy : Satisfies φ y) :
    Holds (augment φ) (encode φ y) := by
  apply (holds_augment_iff φ _).2
  refine ⟨fun c => ?_, fun c i j => ?_⟩
  · simp only [selectedOnce, encode_selector, countP_finRange_eq_one]
    exact existsUnique_firstMatch _ ((satisfies_iff_hits φ y).1 hy c)
  · simp only [original_encode, encode_selector, encode_filler]
    by_cases hji : j ≤ i
    · simp only [hji, ite_true, and_true]
      exact fun hs => (firstMatch_iff_needed φ y c i).1 hs j hji
    · simp [hji]

private theorem selector_is_first (φ : CNF k) (x : Fin (width φ) → Bool)
    (hx : Holds (augment φ) x) (c : Fin φ.length) (i : Fin (φ[c].length)) :
    x (selector φ c i) = firstMatch (hit φ (original φ x) c) i := by
  obtain ⟨honce, hpairs⟩ := (holds_augment_iff φ x).1 hx
  have hfirst (a : Fin (φ[c].length)) (ha : x (selector φ c a) = true) :
      firstMatch (hit φ (original φ x) c) a = true := by
    apply (firstMatch_iff_needed _ _ _ _).2
    intro j hj
    have hp := hpairs c a j
    simp only [hj, ite_true] at hp
    exact hp.1 ha
  apply Bool.eq_iff_iff.mpr
  refine ⟨hfirst i, fun hi => ?_⟩
  obtain ⟨a, ha, _⟩ := (countP_finRange_eq_one _).1 (honce c)
  exact firstMatch_unique _ (hfirst a ha) hi ▸ ha

private theorem satisfies_original (φ : CNF k) (x : Fin (width φ) → Bool)
    (hx : Holds (augment φ) x) : Satisfies φ (original φ x) := by
  apply (satisfies_iff_hits _ _).2
  intro c
  obtain ⟨i, hi, _⟩ :=
    (countP_finRange_eq_one _).1 (((holds_augment_iff φ x).1 hx).1 c)
  rw [selector_is_first _ _ hx] at hi
  exact ⟨i, ((firstMatch_iff _ _).1 hi).1⟩

private theorem encode_original (φ : CNF k) (x : Fin (width φ) → Bool)
    (hx : Holds (augment φ) x) : encode φ (original φ x) = x := by
  funext v
  obtain ⟨s, rfl⟩ := (index φ).surjective v
  rcases s with v | ⟨c, i⟩ | ⟨c, i, j⟩
  · exact encode_data φ (original φ x) v
  · exact (encode_selector φ (original φ x) c i).trans (selector_is_first φ x hx c i).symm
  · change encode φ (original φ x) (filler φ c i j) = x (filler φ c i j)
    rw [encode_filler, ← selector_is_first φ x hx]
    have hf := ((holds_augment_iff φ x).1 hx).2 c i j
    by_cases hji : j ≤ i
    · simp only [hji, ite_true] at hf ⊢
      exact hf.2.symm
    · simp only [hji, ite_false] at hf ⊢
      exact hf.symm

/-- Each satisfying input has exactly one extension to the exact-one formula. -/
noncomputable def solutionsEquiv (φ : CNF k) :
    {x : Fin (width φ) → Bool // Holds (augment φ) x} ≃
      {y : Fin k → Bool // Satisfies φ y} where
  toFun x := ⟨original φ x.val, satisfies_original _ _ x.property⟩
  invFun y := ⟨encode φ y.val, holds_encode _ _ y.property⟩
  left_inv x := Subtype.ext (encode_original _ _ x.property)
  right_inv y := Subtype.ext (original_encode φ y.val)

@[simp] theorem solutionsEquiv_apply (φ : CNF k) (x) :
    (solutionsEquiv φ x).val = original φ x.val := rfl

end ExactOne

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ExactOneWeights
section
/-!
# Weighted exact-one reduction

The original variables retain their weights. Every selector and filler has
weight one, so the unique extension of an assignment preserves its contribution
over any commutative semiring.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ExactOne

open HardnessCNF MvPolynomial
open scoped Classical

variable {k : ℕ} {R : Type*}

/-- Weighted generating function of assignments meeting each clause exactly once. -/
noncomputable def weightedExactOne [CommSemiring R] (φ : CNF k) (w : Fin k → R) : R :=
  ∑ x, if Holds φ x then ∏ i, if x i then w i else 1 else 0

/-- A selector or filler receives the supplied neutral label. -/
private noncomputable def extendLabels {A : Type*} (φ : CNF k) (w : Fin k → A) (neutral : A)
    (i : Fin (width φ)) : A :=
  ((index φ).symm i).elim w (fun _ => neutral)

/-- Extend the weights to all Boolean variables of the exact-one instance. -/
noncomputable def augmentWeight [One R] (φ : CNF k) (w : Fin k → R) : Fin (width φ) → R :=
  extendLabels φ w 1

/-- The extension also preserves variable-or-constant projection labels. -/
noncomputable def augmentProjection {τ : Type*} [One R] (φ : CNF k)
    (w : Projection R (Fin k) τ) : Projection R (Fin (width φ)) τ :=
  extendLabels φ w (.inr 1)

theorem augmentProjection_eval {τ : Type*} [CommSemiring R] (φ : CNF k)
    (w : Projection R (Fin k) τ) (i : Fin (width φ)) :
    (augmentProjection φ w i).elim X C = augmentWeight φ (fun j => (w j).elim X C) i := by
  obtain ⟨s, rfl⟩ := (index φ).surjective i
  cases s <;> simp [augmentProjection, augmentWeight, extendLabels]

private theorem product_augmentWeight [CommSemiring R] (φ : CNF k)
    (w : Fin k → R) (x : Fin (width φ) → Bool) :
    (∏ i, if x i then augmentWeight φ w i else 1) =
      ∏ j, if original φ x j then w j else 1 := by
  rw [← (index φ).prod_comp (fun i => if x i then augmentWeight φ w i else 1),
    Fintype.prod_sum_type]
  simp [augmentWeight, extendLabels, original, data]
  rfl

theorem weightedExactOne_eq_sum [CommSemiring R] (φ : CNF k) (w : Fin k → R) :
    weightedExactOne φ w =
      ∑ x : {x : Fin k → Bool // Holds φ x}, ∏ i, if x.val i then w i else 1 := by
  rw [weightedExactOne, ← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

/-- The exact-one reduction preserves the entire generating polynomial. -/
theorem weightedExactOne_augment [CommSemiring R] (φ : CNF k) (w : Fin k → R) :
    weightedExactOne (augment φ) (augmentWeight φ w) = weightedCNF φ w := by
  have hcnf : weightedCNF φ w =
      ∑ y : {y : Fin k → Bool // Satisfies φ y}, ∏ j, if y.val j then w j else 1 := by
    rw [weightedCNF, ← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) _
  rw [weightedExactOne_eq_sum, hcnf]
  rw [← (solutionsEquiv φ).sum_comp (fun y => ∏ j, if y.val j then w j else 1)]
  exact Finset.sum_congr rfl fun x _ => product_augmentWeight φ w x.val

end ExactOne

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.HCWeighted
section
/-!
# Exact-one generating polynomials as Hamiltonian-cycle projections

Each satisfying assignment yields one allowed spanning cycle. Its entry arcs
record the selected variable weights. Summing the weights of these cycles
therefore gives the weighted exact-one polynomial over any commutative ring.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace HCGadget

open MvPolynomial Equiv
open scoped Classical

variable {R τ : Type*} [CommSemiring R] {k h c : ℕ}
variable (occ : Fin h → Fin k × Fin c × Bool)

/-- The entering arc records a true bit by its variable or scalar weight. All
other allowed arcs carry one. -/
def arcWeight (w : Projection R (Fin k) τ) : Vertex k h c → Vertex k h c → τ ⊕ R
  | .sep i, .endpoint _ false => w i
  | _, _ => .inr 1

theorem product_cycleOfAssignment (w : Projection R (Fin k) τ) (x : Fin k → Bool)
    (hx : Exact occ x) :
    (∏ v, (arcWeight w v (cycleOfAssignment occ x hx v)).elim X C) =
      ∏ i, if x i then (w i).elim X C else 1 := by
  classical
  let S : Finset (Vertex k h c) := Finset.univ.image Vertex.sep
  have toS : (∏ v, (arcWeight w v (cycleOfAssignment occ x hx v)).elim X C) =
      ∏ v ∈ S, (arcWeight w v (cycleOfAssignment occ x hx v)).elim X C := by
    symm
    apply Finset.prod_subset (Finset.subset_univ _)
    intro v _ hv
    cases v with
    | sep i => exact False.elim (hv (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    | endpoint | buffer | port | clause => simp [arcWeight]
  rw [toS, show S = _ from rfl, Finset.prod_image]
  · apply Finset.prod_congr rfl
    intro i _
    cases hi : x i <;> simp [nextVertex, hi, arcWeight]
  · exact fun _ _ _ _ he => Vertex.sep.inj he

/-- Spanning cycles in the exact-one gadget that follow an allowed directed edge at every
vertex. -/
abbrev Admissible (occ : Fin h → Fin k × Fin c × Bool) :=
  {π : Perm (Vertex k h c) // π.IsCycleOn Set.univ ∧ ∀ v, Allowed occ v (π v)}

/-- Turn an exact satisfying assignment into its directed spanning cycle through the variable
tracks and clause vertices. -/
noncomputable def toCycle (hk : 0 < k) (x : {x : Fin k → Bool // Exact occ x}) : Admissible occ :=
  ⟨cycleOfAssignment occ x x.2, cycleOfAssignment_spanning occ x x.2 hk, nextVertex_allowed occ x x.2⟩

/-- The weight-preserving encoding of exact-one assignments as allowed Hamiltonian tours. -/
noncomputable def assignmentsEquiv (hk : 0 < k) :
    {x : Fin k → Bool // Exact occ x} ≃ Admissible occ :=
  Equiv.ofBijective (toCycle occ hk) ⟨
    fun _ _ e => cycleOfAssignment_injective occ (congrArg Subtype.val e),
    fun π => by
      obtain ⟨x, hx, he⟩ := exists_exact_assignment π.2.1 π.2.2
      exact ⟨⟨x, hx⟩, Subtype.ext he.symm⟩⟩

section

variable {S : Type*} [CommRing S]

theorem weightedProjectionSlots (hk : 0 < k) (w : Projection S (Fin k) τ) :
    ∃ ψ : Projection S (Fin (k * (3 * h + 4) + c) × Fin (k * (3 * h + 4) + c)) τ,
      ψ.hom (hamiltonianCyclePolynomial S (k * (3 * h + 4) + c)) =
        ∑ x : {x : Fin k → Bool // Exact occ x}, ∏ i, if x.val i then (w i).elim X C else 1 := by
  classical
  let e := (Fintype.equivFinOfCardEq (card_vertex k h c)).symm
  have hm : 0 < k * (3 * h + 4) + c := Nat.add_pos_left (Nat.mul_pos hk (by omega)) _
  obtain ⟨ψ, he⟩ := hamiltonian_projection_on_allowed e hm (Allowed occ) (arcWeight w)
  refine ⟨ψ, he.trans ?_⟩
  symm
  let aweight (x : {x : Fin k → Bool // Exact occ x}) :=
    ∏ i, if x.val i then (w i).elim X C else 1
  let cweight (π : Admissible occ) := ∏ v, (arcWeight w v (π.val v)).elim X C
  refine @Fintype.sum_equiv _ _ _ ?_ ?_ _ (assignmentsEquiv occ hk) aweight cweight ?_
  intro x
  exact (product_cycleOfAssignment occ w x.val x.2).symm

/-- Projection from a Hamiltonian polynomial of explicit order for any positive-width
exact-one formula, allowing repeated literals and empty clauses. -/
theorem weighted_projection (φ : HardnessCNF.CNF k) (hk : 0 < k) (w : Projection S (Fin k) τ) :
    ∃ ψ : Projection S (Fin (k * (3 * HardnessCNF.literalCount φ + 4) + φ.length) ×
        Fin (k * (3 * HardnessCNF.literalCount φ + 4) + φ.length)) τ,
      ψ.hom (hamiltonianCyclePolynomial S (k * (3 * HardnessCNF.literalCount φ + 4) + φ.length)) =
        ExactOne.weightedExactOne φ (fun i => (w i).elim X C) := by
  obtain ⟨ψ, he⟩ := weightedProjectionSlots (ExactOne.occurrences φ) hk w
  refine ⟨ψ, he.trans ?_⟩
  rw [ExactOne.weightedExactOne_eq_sum]
  let e : {x : Fin k → Bool // Exact (ExactOne.occurrences φ) x} ≃
      {x : Fin k → Bool // ExactOne.Holds φ x} := Equiv.subtypeEquivRight (fun x => (ExactOne.holds_iff_unique_occurrence φ x).symm)
  let wt (x : Fin k → Bool) : MvPolynomial τ S := ∏ i, if x i then (w i).elim X C else 1
  exact Fintype.sum_equiv e (fun x => wt x.val) (fun x => wt x.val) fun _ => rfl

end

end HCGadget

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PermanentWeighted
section
/-!
# Weighted exact-one assignments as a projection of the permanent

The squarefree interior coefficient enforces the equality gadget for each literal.
The exterior coefficient enforces consistent orientations of the variable rings. Finally,
there is exactly one compatible choice in each clause of a satisfying assignment.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PermanentReduction

open MvPolynomial HardnessCNF ExactOne
open scoped Classical

variable {k m c : ℕ} {R : Type*} [CommRing R]

private def compatibleChoices (occ : Fin m → Fin k × Fin c × Bool) (a : RingRow k m → Bool)
    (y : Fin c → Fin m) : Prop :=
  ownerOK occ y ∧ ∀ g, a (markedPosition occ g) = (occ g).2.2 ↔ y (occ g).2.1 = g

private theorem coeff_both_blocks (occ : Fin m → Fin k × Fin c × Bool) (w : Fin k → R)
    (b : R) (hb : -2 * b = 1) (a : RingRow k m → Bool) (y : Fin c → Fin m) :
    ((expandedTerm occ w b a y).coeff (fullDegree (Interior m))).coeff
        (fullDegree (Exterior k m c)) =
      if ∀ v j, a (v, j) = a (v, 0) then
        if compatibleChoices occ a y then ∏ u, ringWeight w u (a u) else 0
      else 0 := by
  rw [coeff_expandedTerm occ w b hb]
  split
  next h =>
    rw [coeff_C_mul, coeff_exterior_matched occ a y h.1 h.2]
    have h' : compatibleChoices occ a y := h
    rw [ite_eq_left h']
    split_ifs <;> simp
  next h =>
    have h' : ¬ compatibleChoices occ a y := h
    simp [h']

/-- The weighted graph computes exactly the generating polynomial of exact-one assignments. -/
theorem permanent_graph_eq_weighted (φ : CNF k) (w : Fin k → R) (b : R) (hb : -2 * b = 1) :
    (graphMatrix (occurrences φ) w b).permanent = weightedExactOne φ w := by
  let occ := occurrences φ
  let W (a : RingRow k (literalCount φ) → Bool) := ∑ y : Fin φ.length → Fin (literalCount φ),
    if compatibleChoices occ a y then ∏ u, ringWeight w u (a u) else 0
  rw [← coeff_rowProduct, coeff_fullDegree_sum, rowProduct_eq_expandedSum]
  simp only [coeff_sum, coeff_both_blocks _ w b hb]
  calc
    _ = ∑ a : RingRow k (literalCount φ) → Bool,
        if (∑ u, Finsupp.single (ringTarget u (a u)) 1) = fullDegree (RingRow k (literalCount φ))
        then W a else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : ∀ v j, a (v, j) = a (v, 0) <;> simp [ringDegrees_eq_full_iff, h, W, occ]
    _ = ∑ x : Fin k → Bool, W (fun u => x u.1) := sum_ring_choices W
    _ = _ := by
      unfold weightedExactOne
      apply Finset.sum_congr rfl
      intro x _
      dsimp only [W]
      rw [prod_ringWeight w (fun u : RingRow k (literalCount φ) => x u.1) x (fun _ _ => rfl)]
      convert! sum_clause_choices φ x (∏ i, if x i then w i else 1) using 2
      simp only [compatibleChoices, ownerOK, occ, markedPosition, iff_comm]
      split_ifs with h
      · exact ite_eq_left h
      · exact ite_eq_right h

/-- A p-projection with literal variable-or-constant entries, valid whenever the field's
characteristic is different from two. -/
theorem weighted_projection {F σ : Type*} [Field F] (q : ℕ) [CharP F q] (hq : q ≠ 2)
    (φ : CNF k) (w : Projection F (Fin k) σ) :
    let m := literalCount φ
    let n := 3 * m + k * (m + 2) + φ.length
    ∃ ρ : Projection F (Fin n × Fin n) σ, ρ.hom (permanentPolynomial F n) =
      weightedExactOne φ (fun i => (w i).elim X C) := by
  obtain ⟨ρ, hρ⟩ := weightedLabelsProjection (occurrences φ) w (-(2 : F)⁻¹)
  exact ⟨ρ, hρ.trans (permanent_graph_eq_weighted φ _ _ (map_neg_half_normalized q hq C))⟩

end PermanentReduction

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ExactOnePadding
section
/-!
# A dummy variable for exact-one instances

The Hamiltonian graph needs at least one variable track. Adding a final variable
and a singleton negative clause gives each old assignment a unique extension
with the same weight, including when the original instance has no variables.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ExactOne

open HardnessCNF MvPolynomial
open scoped Classical

variable {k : ℕ} {R τ : Type*}

/-- Embed the old variables as the initial coordinates and force the final one to false. -/
def pad (φ : CNF k) : CNF (k + 1) :=
  [(Fin.last k, false)] :: φ.map (List.map fun l => (l.1.castSucc, l.2))

/-- The forced coordinate carries the unit label. -/
def padProjection [One R] (w : Projection R (Fin k) τ) : Projection R (Fin (k + 1)) τ :=
  Fin.snoc (α := fun _ => τ ⊕ R) w (.inr 1)

@[simp] theorem length_pad (φ : CNF k) : (pad φ).length = φ.length + 1 := by simp [pad]

@[simp] theorem literalCount_pad (φ : CNF k) : literalCount (pad φ) = literalCount φ + 1 := by
  simp [pad, literalCount, List.map_map, Function.comp_def, Nat.add_comm]

/-- The old coordinates retain all the old constraints. -/
theorem holds_pad_iff (φ : CNF k) (x : Fin (k + 1) → Bool) :
    Holds (pad φ) x ↔ x (Fin.last k) = false ∧ Holds φ (fun i => x i.castSucc) := by
  cases hx : x (Fin.last k) <;>
    simp [Holds, pad, List.countP_map, Function.comp_def, hx]

/-- The added variable has weight one in every satisfying product because it is forced false. -/
theorem weightedExactOne_pad [CommSemiring R] (φ : CNF k) (w : Fin (k + 1) → R) :
    weightedExactOne (pad φ) w = weightedExactOne φ (fun i => w i.castSucc) := by
  let e := Fin.snocEquiv (n := k) (fun _ => Bool)
  unfold weightedExactOne
  rw [← e.sum_comp (fun x => if Holds (pad φ) x then ∏ i, if x i then w i else 1 else 0),
    Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [holds_pad_iff, e, Fin.snocEquiv_apply, Fin.snoc_last, Fin.snoc_castSucc,
    Bool.true_eq_false, false_and, ite_false, Finset.sum_const_zero, zero_add, true_and]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : Holds φ x
  · simp [hx, Fin.prod_univ_castSucc, Fin.snoc_last, Fin.snoc_castSucc]
  · simp [hx]

/-- Variable-or-constant labels of the original exact-one polynomial lift to the padded graph. -/
theorem weightedExactOne_padProjection [CommSemiring R] (φ : CNF k) (w : Projection R (Fin k) τ) :
    weightedExactOne (pad φ) (fun i => (padProjection w i).elim X C) =
      weightedExactOne φ (fun i => (w i).elim X C) := by
  simp [weightedExactOne_pad, padProjection]

end ExactOne

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.BalancedCircuit
section
/-!
# Balanced rank decompositions of exact circuits

In Theorem 4.2 of *VP and VNP differ over every field*, a monomial selects one variable
at each of the `ℓ` parties. Its circuit may use arbitrary intermediate monomials. Taking
the queried coefficients of a balanced product expansion yields one matrix on each party
cut. The sum of these matrices recovers the coefficient tensor, and the number of graded
circuit states bounds every matrix rank.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial ParseGrammar

variable {I J k : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Field k] {s : ℕ}

/-- An assignment to the selected parties, viewed as an exponent of the whole polynomial. -/
noncomputable def cutExponent (S : Finset I) (a : S → J) : (I × J) →₀ ℕ :=
  ∑ i : S, Finsupp.single (i.val, a i) 1

omit [Fintype I] [DecidableEq I] [Fintype J] in
theorem cutExponent_restrict (S : Finset I) (a : I → J) :
    cutExponent S (fun i ↦ a i.val) = partyExponent S a := by
  simpa only [cutExponent, partyExponent, ← Finset.attach_eq_univ] using
    (Finset.sum_attach S fun i ↦ Finsupp.single (i, a i) (1 : ℕ))

/-- Matrix of one cut, including the factorization through a finite state index. -/
structure CutFactors (S : Finset I) (B : Type*) (J k : Type*) where
  /-- Left factor of the cut matrix, with one row per assignment of labels in `J` to the
  parties of `S` and one column per state in `B`. -/
  left : Matrix (S → J) B k
  /-- Right factor of the cut matrix, with one row per state in `B` and one column per
  assignment of labels in `J` to the complementary parties. -/
  right : Matrix B (↥(Sᶜ : Finset I) → J) k

/-- Matrix on assignments to the two sides of the cut, obtained by multiplying the factors and
summing over the shared state index `B`. -/
noncomputable def CutFactors.matrix {S : Finset I} {B : Type*} [Fintype B]
    (F : CutFactors S B J k) : Matrix (S → J) (↥(Sᶜ : Finset I) → J) k :=
  F.left * F.right

theorem CutFactors.rank_le {S : Finset I} {B : Type*} [Fintype B]
    (F : CutFactors S B J k) : F.matrix.rank ≤ Fintype.card B :=
  (Matrix.rank_mul_le_left F.left F.right).trans F.left.rank_le_card_width

/-- The finite index of all balanced states, for a circuit on party-indexed variables. -/
abbrev Circuit.BalancedStates (I J : Type*) [Fintype I] (s : ℕ) :=
  BalancedIndex (Fintype.card I) (Circuit.GrammarSlots (I × J) s) (Fintype.card I)

theorem Circuit.card_balancedStates_le (I J : Type*) [Fintype I] [Fintype J] (s : ℕ) :
    Fintype.card (Circuit.BalancedStates I J s) ≤
      Fintype.card I * (Fintype.card I * Fintype.card J + s + 1) := by
  classical
  simpa only [Fintype.card_prod, Fintype.card_fin, Circuit.card_grammarSlots] using
    (Fintype.card_subtype_le
      (fun u : Fin (Fintype.card I) × Circuit.GrammarSlots (I × J) s ↦
        Fintype.card I ≤ 3 * (u.1.val + 1) ∧ 3 * (u.1.val + 1) ≤ 2 * Fintype.card I))

/-- Every coefficient selecting one variable per party is the sum of factored
cut matrices. An unbalanced cut contributes the zero matrix, and each factorization
uses only the balanced graded states of the given circuit. -/
theorem Circuit.exists_balanced_cutFactors (c : Circuit k (I × J) s)
    (hI : 3 ≤ Fintype.card I) :
    ∃ F : (S : Finset I) → CutFactors S (Circuit.BalancedStates I J s) J k,
      (∀ a : I → J, c.polynomial.coeff (partyExponent Finset.univ a) =
        ∑ S : Finset I, (F S).matrix (fun i ↦ a i.val) (fun i ↦ a i.val)) ∧
      (∀ S, ¬ (Fintype.card I ≤ 3 * S.card ∧ 3 * S.card ≤ 2 * Fintype.card I) →
        (F S).matrix = 0) := by
  classical
  let ℓ := Fintype.card I
  let d : Fin ℓ := ⟨ℓ - 1, by dsimp [ℓ]; omega⟩
  have hd : d.val + 1 = ℓ := by dsimp [d, ℓ]; omega
  obtain ⟨G, hG⟩ := c.exists_parseGrammar ℓ
  obtain ⟨m, hm⟩ := G.exists_balanced_expansion ℓ hI d none (by rw [hd]; omega)
  let g (b : Circuit.BalancedStates I J s) := G.eval b.val.1 b.val.2
  let F (S : Finset I) : CutFactors S (Circuit.BalancedStates I J s) J k :=
    ⟨.of fun x b ↦ (g b).coeff (cutExponent S x),
     .of fun b y ↦ (m b).coeff (cutExponent Sᶜ y)⟩
  refine ⟨F, ?_, ?_⟩
  · intro a
    have hc := hG d
    rw [hd] at hc
    have hcoeff : (homogeneousComponent ℓ c.polynomial).coeff (partyExponent Finset.univ a) =
        c.polynomial.coeff (partyExponent Finset.univ a) := by
      simp only [coeff_homogeneousComponent, degree_partyExponent, Finset.card_univ, ℓ, ite_true]
    rw [← hcoeff, ← hc, hm, coeff_sum]
    simp_rw [mul_comm (m _) (G.eval _ _), coeff_mul_partyExponent]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp only [F, CutFactors.matrix, Matrix.mul_apply, Matrix.of_apply, cutExponent_restrict, g]
    rfl
  · intro S hS
    ext x y
    change ∑ b, (g b).coeff (cutExponent S x) * (m b).coeff (cutExponent Sᶜ y) = 0
    apply Finset.sum_eq_zero
    intro b _
    have hg := G.eval_isHomogeneous b.val.1 b.val.2
    have hdS : (cutExponent S x).degree = S.card := by
      simp [cutExponent, Finsupp.degree_single]
    have hn : S.card ≠ b.val.1.val + 1 := by
      intro h
      exact hS (h ▸ b.property)
    rw [show (g b).coeff (cutExponent S x) = 0 from
      IsWeightedHomogeneous.coeff_eq_zero hg _ (by
        change Finsupp.weight (fun _ : I × J ↦ (1 : ℕ)) (cutExponent S x) ≠ _
        rwa [← Finsupp.degree_eq_weight_one, hdS]),
      zero_mul]

/-- Grouping by cut gives the balanced flattening-rank estimate of Theorem 4.2. -/
theorem Circuit.exists_balanced_matrices (c : Circuit k (I × J) s) (hI : 3 ≤ Fintype.card I) :
    ∃ M : (S : Finset I) → Matrix (S → J) (↥(Sᶜ : Finset I) → J) k,
      (∀ a : I → J, c.polynomial.coeff (partyExponent Finset.univ a) =
        ∑ S : Finset I, M S (fun i ↦ a i.val) (fun i ↦ a i.val)) ∧
      (∀ S, ¬ (Fintype.card I ≤ 3 * S.card ∧ 3 * S.card ≤ 2 * Fintype.card I) → M S = 0) ∧
      ∀ S, (M S).rank ≤ Fintype.card I * (Fintype.card I * Fintype.card J + s + 1) := by
  classical
  obtain ⟨F, hcoeff, hbal⟩ := c.exists_balanced_cutFactors hI
  exact ⟨fun S ↦ (F S).matrix, hcoeff, hbal,
    fun S ↦ (F S).rank_le.trans (card_balancedStates_le I J s)⟩

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SubpartyNormalization
section
/-!
# Normalizing a spectral point on fewer parties

Lemma 2.3 of *VP and VNP differ over every field* embeds tensors on the used
parties by trivial legs outside them. Raising the old values to the reciprocal
of the embedded diagonal exponent makes their direct sums additive and thus
defines a spectral point on the smaller set.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v w

open scoped NNReal

namespace WireTensor.SpectralPoint

open RestrictionClass

variable {k : Type u} {I : Type v} {O : Type w} [Field k] [Fintype I] [Nonempty I]
  [Fintype O] (F : SpectralPoint k (I ⊕ O))

/-- The old value on trivial extensions descends to the restriction classes
on the smaller party set. -/
noncomputable def embeddedValue : RestrictionClass k I →*₀ ℝ where
  toFun := Quotient.lift (fun T ↦ (F.value (trivialExtension O T) : ℝ))
    (fun _ _ h ↦ congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) <| F.value_eq_of_mutual
      ⟨trivialExtension_restricts h.1, trivialExtension_restricts h.2⟩)
  map_one' := by
    change (F.value (trivialExtension O unit) : ℝ) = 1
    rw [F.value_eq_of_mutual trivialExtension_unit, F.value_unit, NNReal.coe_one]
  map_zero' := by
    change (F.value (trivialExtension O (diagonal (Fin 0))) : ℝ) = 0
    rw [F.value_zero, NNReal.coe_zero]
    funext c
    simp [trivialExtension, diagonal]
  map_mul' a b := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective a
    obtain ⟨U, rfl⟩ := ofTensor_surjective b
    change (F.value (trivialExtension O (tensorProduct T U)) : ℝ) =
      (F.value (trivialExtension O T) : ℝ) * (F.value (trivialExtension O U) : ℝ)
    rw [F.value_eq_of_mutual (trivialExtension_product T U), F.value_tensorProduct, NNReal.coe_mul]

@[simp] theorem embeddedValue_ofTensor (T : Tensor.{u, v, 0} k I) :
    F.embeddedValue (ofTensor T) = F.value (trivialExtension O T) := rfl

private theorem embeddedValue_nonneg (x : RestrictionClass k I) : 0 ≤ F.embeddedValue x := by
  obtain ⟨T, rfl⟩ := ofTensor_surjective x
  exact (F.value _).coe_nonneg

private theorem embeddedValue_summand (x y : RestrictionClass k I) :
    F.embeddedValue x ≤ F.embeddedValue (x + y) := by
  obtain ⟨T, rfl⟩ := ofTensor_surjective x
  obtain ⟨U, rfl⟩ := ofTensor_surjective y
  exact F.monotone (trivialExtension_restricts (directSum_restricts_left T U))

private theorem embeddedValue_add_le (x y : RestrictionClass k I) :
    F.embeddedValue (x + y) ≤ F.embeddedValue x + F.embeddedValue y := by
  obtain ⟨T, rfl⟩ := ofTensor_surjective x
  obtain ⟨U, rfl⟩ := ofTensor_surjective y
  exact_mod_cast (F.monotone (trivialExtension_directSum T U)).trans_eq (F.value_directSum _ _)

/-- Base-two logarithm of the value of the embedded two-dimensional diagonal. -/
noncomputable def subpartyExponent : ℝ := Real.log (F.embeddedValue 2) / Real.log 2

/-- The power law for local diagonal tensors on the used parties. -/
theorem embeddedValue_natCast {q : ℕ} (hq : 0 < q) :
    F.embeddedValue q = (q : ℝ) ^ F.subpartyExponent := by
  let g := F.embeddedValue.toMonoidHom.comp (Nat.castRingHom (RestrictionClass k I)).toMonoidHom
  have hg : Monotone g := by
    intro a b hab
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    change F.embeddedValue a ≤ F.embeddedValue (↑(a+c))
    simpa only [Nat.cast_add] using F.embeddedValue_summand a c
  exact monotone_dimension_power_law g hg hq

/-- The smaller-party spectral point, with the local diagonal normalized to
dimension. Its evaluations include every tensor supported on the used parties. -/
noncomputable def subpartyNormalization (hpos : 0 < F.subpartyExponent) : SpectralPoint k I where
  value T := F.value (trivialExtension O T) ^ F.subpartyExponent⁻¹
  monotone h :=
    NNReal.rpow_le_rpow (F.monotone (trivialExtension_restricts h)) (inv_nonneg.mpr hpos.le)
  value_unit := by rw [F.value_eq_of_mutual trivialExtension_unit, F.value_unit, NNReal.one_rpow]
  value_zero T hT := by
    rw [F.value_zero, NNReal.zero_rpow (inv_pos.mpr hpos).ne']
    funext c
    exact congrFun hT _
  value_tensorProduct T U := by
    rw [F.value_eq_of_mutual (trivialExtension_product T U), F.value_tensorProduct, NNReal.mul_rpow]
  value_directSum T U := by
    apply NNReal.eq
    simp only [NNReal.coe_rpow, NNReal.coe_add]
    apply Spectral.normalized_multiplicative_value_add F.embeddedValue F.embeddedValue_nonneg
      F.embeddedValue_summand F.embeddedValue_add_le hpos _ (ofTensor T) (ofTensor U)
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Real.zero_rpow hpos.ne']
    · exact F.embeddedValue_natCast hn

@[simp] theorem subpartyNormalization_value (hpos : 0 < F.subpartyExponent)
    (T : Tensor.{u, v, 0} k I) :
    (F.subpartyNormalization hpos).value T =
      F.value (trivialExtension O T) ^ F.subpartyExponent⁻¹ := rfl

omit [Nonempty I] in
/-- Keeping an old wire and adding trivial legs agrees with the same wire
between the included endpoints. -/
private theorem trivialExtension_wire (a b : I) (D : Type) [Fintype D] :
    Restricts (trivialExtension O (wire (k := k) a b D)) (wire (.inl a) (.inl b) D) ∧
    Restricts (wire (.inl a) (.inl b) D) (trivialExtension O (wire (k := k) a b D)) := by
  let e (j : I ⊕ O) :
      (wire (k := k) (Sum.inl a) (Sum.inl b) D).Basis j ≃
        (trivialExtension O (wire (k := k) a b D)).Basis j :=
    match j with
    | .inl i =>
      { toFun := fun x ↦ ⟨fun h ↦ x.1 (congrArg Sum.inl h), fun h ↦ x.2 (congrArg Sum.inl h)⟩
        invFun := fun x ↦ ⟨fun h ↦ x.1 (Sum.inl.inj h), fun h ↦ x.2 (Sum.inl.inj h)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    | .inr o =>
      { toFun := fun _ ↦ .unit
        invFun := fun _ ↦ ⟨(fun h ↦ nomatch h), (fun h ↦ nomatch h)⟩
        left_inv := fun x ↦ Prod.ext (funext fun h ↦ nomatch h) (funext fun h ↦ nomatch h)
        right_inv := fun _ ↦ rfl }
  apply restricts_of_reindex e
  intro c
  rfl

/-- Each wire on the used parties is a restriction of their local diagonal. -/
theorem wireDistance_le_subpartyExponent (a b : I) :
    F.wireDistance (.inl a) (.inl b) ≤ F.subpartyExponent := by
  have hval : F.wireDimension (.inl a) (.inl b) 2 ≤ F.embeddedValue 2 := by
    change (F.value (wire (.inl a) (.inl b) (Fin 2)) : ℝ) ≤
      F.value (trivialExtension O (diagonal (Fin 2)))
    rw [← F.value_eq_of_mutual (trivialExtension_wire a b (Fin 2))]
    exact F.monotone (trivialExtension_restricts (diagonal_restricts_wire a b (Fin 2)))
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : 1 < (2 : ℝ))).le
  exact Real.log_le_log (zero_lt_one.trans_le (F.one_le_wireDimension _ _ (by decide))) hval

/-- All wire distances are scaled by the same positive reciprocal diagonal
exponent upon passing to the smaller spectrum. -/
theorem subpartyNormalization_wireDistance (hpos : 0 < F.subpartyExponent) (a b : I) :
    (F.subpartyNormalization hpos).wireDistance a b =
      F.wireDistance (.inl a) (.inl b) / F.subpartyExponent := by
  change Real.log ((F.subpartyNormalization hpos).value (wire a b (Fin 2))) / Real.log 2 =
    (Real.log (F.value (wire (.inl a) (.inl b) (Fin 2))) / Real.log 2) / F.subpartyExponent
  rw [subpartyNormalization_value, F.value_eq_of_mutual (trivialExtension_wire a b (Fin 2)),
    NNReal.coe_rpow, Real.log_rpow]
  · ring
  · exact zero_lt_one.trans_le (F.one_le_wireDimension _ _ (by decide : 0 < 2))

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ConfigurationClosure
section
/-! # Closure of finite wire configurations under coordinatewise limits

Any assignment of the finite label set to ambient parties factors through a
surjection onto a numbered set of used parties. Their numbering may vary, but
there are only finitely many possible numbers and maps. Separating the used
parties from their complement allows the spectrum to be normalized on them.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

open Filter Set
open scoped Topology

private abbrev PartyPattern (ι : Type*) [Fintype ι] :=
  (n : Fin (Fintype.card ι + 1)) × {f : ι → Fin n.val // Function.Surjective f}

private theorem exists_party_pattern {ι J : Type*} [Fintype ι] (f : ι → J) :
    ∃ p : PartyPattern ι, ∃ e : (Fin p.1.val ⊕ ((Set.range f)ᶜ : Set J)) ≃ J,
      ∀ i, e (.inl (p.2.1 i)) = f i := by
  classical
  let used := Set.range f
  let : Fintype used := Fintype.ofFinite used
  let e := Fintype.equivFin used
  let g := e ∘ Set.rangeFactorization f
  have hg : Function.Surjective g := e.surjective.comp Set.rangeFactorization_surjective
  have hcard : Fintype.card used ≤ Fintype.card ι :=
    Fintype.card_le_of_surjective (Set.rangeFactorization f) Set.rangeFactorization_surjective
  refine ⟨⟨⟨Fintype.card used, by omega⟩, g, hg⟩,
    (Equiv.sumCongr e.symm (Equiv.refl _)).trans (Equiv.Set.sumCompl used), ?_⟩
  intro i
  simp [g, used]

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι]

private theorem normalize_realization {d : ι → ι → ℝ} (w : WireRealization k d)
    {a b : ι} (hab : d a b ≠ 0) :
    ∃ p : PartyPattern ι, SpectralPoint.Realizes k p.2.1 (fun i ↦ d i.1 i.2) := by
  classical
  obtain ⟨p, e, he⟩ := exists_party_pattern w.label
  have : Nonempty (Fin p.1.val) := ⟨p.2.1 a⟩
  let : Fintype ((range w.label)ᶜ : Set w.Parties) := Fintype.ofFinite _
  let H := w.spectrum.relabel e
  have hwire (i j : ι) : H.wireDistance (.inl (p.2.1 i)) (.inl (p.2.1 j)) =
      w.spectrum.wireDistance (w.label i) (w.label j) := by
    rw [show H = w.spectrum.relabel e from rfl, w.spectrum.wireDistance_relabel, he, he]
  have hpos : 0 < H.subpartyExponent := by
    have hw : 0 < w.spectrum.wireDistance (w.label a) (w.label b) := by
      refine lt_of_le_of_ne (w.spectrum.wireDistance_nonneg _ _) ?_
      intro hz
      exact hab (by rw [w.distances, ← hz, mul_zero])
    rw [← hwire] at hw
    exact hw.trans_le (H.wireDistance_le_subpartyExponent _ _)
  refine ⟨p, H.subpartyNormalization hpos, w.scale * H.subpartyExponent,
    mul_pos w.scale_pos hpos, ?_⟩
  rintro ⟨i, j⟩
  dsimp only
  rw [H.subpartyNormalization_wireDistance hpos, hwire, w.distances]
  field_simp [hpos.ne']

omit [Fintype ι] in
/-- Lemma 2.3. A coordinatewise limit of realizable wire configurations on a
fixed finite label set is realizable at a common positive scale. -/
theorem RealizableUpToScale.limit [Finite ι] {d : ι → ι → ℝ} (seq : ℕ → ι → ι → ℝ)
    (hseq : ∀ m, RealizableUpToScale k (seq m))
    (hlim : ∀ i j, Tendsto (fun m ↦ seq m i j) atTop (𝓝 (d i j))) : RealizableUpToScale k d := by
  classical
  let := Fintype.ofFinite ι
  by_cases hzero : ∀ i j, d i j = 0
  · obtain ⟨w⟩ := hseq 0
    let center : w.Parties := Classical.ofNonempty
    exact ⟨{
      Parties := w.Parties
      spectrum := w.spectrum
      label := fun _ ↦ center
      scale := 1
      scale_pos := zero_lt_one
      distances := fun i j ↦ by rw [hzero, w.spectrum.wireDistance_self, mul_zero] }⟩
  obtain ⟨a, ha⟩ := not_forall.mp hzero
  obtain ⟨b, hab⟩ := not_forall.mp ha
  have : Nonempty ι := ⟨a⟩
  have hd : (fun i : ι × ι ↦ d i.1 i.2) ≠ 0 := fun h ↦ hab (congrFun h (a, b))
  have hpatterns : ∃ᶠ m in atTop, ∃ p : PartyPattern ι,
      SpectralPoint.Realizes k p.2.1 (fun i ↦ seq m i.1 i.2) := by
    apply ((hlim a b).eventually_ne hab).frequently.mono
    intro m hm
    obtain ⟨w⟩ := hseq m
    exact normalize_realization w hm
  obtain ⟨p, G, t, ht, heq⟩ := SpectralPoint.realizes_limit_of_finite_patterns
    (fun p : PartyPattern ι ↦ Fin p.1.val) (fun p ↦ p.2.1) (fun p ↦ p.2.2)
    hd (fun m i ↦ seq m i.1 i.2) hpatterns (fun i ↦ hlim i.1 i.2)
  have : Nonempty (Fin p.1.val) := ⟨p.2.1 a⟩
  have : Nontrivial (Fin p.1.val) := G.nontrivial_parties
  exact ⟨{
    Parties := Fin p.1.val
    spectrum := G
    label := p.2.1
    scale := t
    scale_pos := ht
    distances := fun i j ↦ (heq (i, j)).symm }⟩

end WireTensor

end VPVNP
end Computability
end OAI
end
