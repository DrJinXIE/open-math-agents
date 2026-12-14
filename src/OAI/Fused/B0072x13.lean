-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.VPVNP.HardnessCNF
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import OAI.Fused.B0007x4
import Mathlib.Tactic.DeriveFintype

-- SOURCE OAI.Computability.VPVNP.MatchClauses
section
/-! # Boolean flags for matching finite words

Each match flag is equivalent to a conjunction of prescribed bit values.
There is one binary implication per bit and one clause for the converse.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace HardnessCNF

open scoped Classical

variable {k : ℕ} {I : Type*} [Fintype I]

private noncomputable def indices (I : Type*) [Fintype I] : List I :=
  (List.finRange _).map (Fintype.equivFin I).symm

@[simp] private theorem mem_indices (i : I) : i ∈ indices I := by
  simp [indices]
  exact (Fintype.equivFin I).symm.surjective i

@[simp] private theorem length_indices : (indices I).length = Fintype.card I := by
  simp [indices]

/-- Conjunction over a finite index type. -/
noncomputable def meetCNF (c : I → CNF k) : CNF k := (indices I).flatMap c

theorem satisfies_meetCNF (c : I → CNF k) (x : Fin k → Bool) :
    Satisfies (meetCNF c) x ↔ ∀ i, Satisfies (c i) x := by
  simp [Satisfies, meetCNF]
  aesop

theorem literalCount_meetCNF_const (c : I → CNF k) (n : ℕ) (hc : ∀ i, literalCount (c i) = n) :
    literalCount (meetCNF c) = Fintype.card I * n := by
  have h (s : List I) : literalCount (s.flatMap c) = s.length * n := by
    induction s with
    | nil => simp [literalCount]
    | cons i s ih =>
      change literalCount (c i ++ s.flatMap c) = (s.length + 1) * n
      rw [Nat.add_mul, Nat.one_mul, ← ih, ← hc i]
      simp [literalCount, Nat.add_comm]
  simpa [meetCNF] using h (indices I)

/-- A flag is set exactly when the payload bits match the specified word. -/
noncomputable def matchClauses (flag : Fin k) (bit : I → Fin k) (target : I → Bool) : CNF k :=
  ((flag, true) :: (indices I).map (fun i => (bit i, !(target i)))) ::
    (indices I).map (fun i => [(flag, false), (bit i, target i)])

theorem satisfies_matchClauses (flag : Fin k) (bit : I → Fin k) (target : I → Bool)
    (x : Fin k → Bool) :
    Satisfies (matchClauses flag bit target) x ↔ (x flag = true ↔ ∀ i, x (bit i) = target i) := by
  have hneg (i : I) : (x (bit i) = !target i) ↔ x (bit i) ≠ target i := by
    cases x (bit i) <;> cases target i <;> decide
  simp only [Satisfies, matchClauses, List.forall_mem_cons, List.forall_mem_map,
    List.exists_mem_cons_iff, mem_indices, forall_const, List.not_mem_nil, false_and,
    exists_false, or_false]
  have hreverse : (∃ l ∈ (indices I).map (fun i => (bit i, !target i)), x l.1 = l.2) ↔
      ∃ i, x (bit i) ≠ target i := by
    constructor
    · rintro ⟨_, hm, hx⟩
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
      exact ⟨i, (hneg i).mp hx⟩
    · rintro ⟨i, hi⟩
      exact ⟨_, List.mem_map.mpr ⟨i, mem_indices _, rfl⟩, (hneg i).mpr hi⟩
  rw [hreverse]
  cases x flag <;> simp

theorem literalCount_matchClauses (flag : Fin k) (bit : I → Fin k) (target : I → Bool) :
    literalCount (matchClauses flag bit target) = 3 * Fintype.card I + 1 := by
  simp [literalCount, matchClauses, Function.comp_def, Nat.mul_comm]
  omega

end HardnessCNF

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ExactOneClauses
section
/-!
# Exact-one clauses for a CNF verifier

Each clause selects one literal occurrence. Its selector requires that occurrence
to be true and all earlier occurrences to be false. Each implication uses one
filler bit in an exact-one triple. Pairs outside the triangular part of the table
receive a singleton constraint fixing their filler to false.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ExactOne

open HardnessCNF
variable {k : ℕ}

/-- An exact-one constraint counts literal occurrences, including repetitions. -/
def Holds (φ : CNF k) (x : Fin k → Bool) : Prop :=
  ∀ c ∈ φ, c.countP (fun l => x l.1 == l.2) = 1

/-- A literal occurrence identified by its clause and its position within that clause. -/
abbrev Occ (φ : CNF k) := Σ c : Fin φ.length, Fin (φ[c].length)

/-- An ordered pair of literal occurrences in the same clause, including pairs with equal
positions. -/
abbrev PairOcc (φ : CNF k) := Σ c : Fin φ.length, Fin (φ[c].length) × Fin (φ[c].length)

/-- Variables of the exact-one encoding, partitioned into original data bits, occurrence
selectors, and pair fillers. -/
abbrev Slot (φ : CNF k) := Fin k ⊕ (Occ φ ⊕ PairOcc φ)

/-- Total number of Boolean variables in the exact-one encoding of the formula. -/
def width (φ : CNF k) := Fintype.card (Slot φ)

/-- Number the three kinds of exact-one variables by finite ordinals. -/
noncomputable def index (φ : CNF k) : Slot φ ≃ Fin (width φ) := Fintype.equivFin _

/-- Variable index in the exact-one encoding that carries the original Boolean variable `v`. -/
noncomputable def data (φ : CNF k) (v : Fin k) : Fin (width φ) := index φ (.inl v)

/-- Variable index marking occurrence `i` as the selected literal in clause `c`. -/
noncomputable def selector (φ : CNF k) (c : Fin φ.length) (i : Fin (φ[c].length)) :
    Fin (width φ) := index φ (.inr (.inl ⟨c,i⟩))

/-- Variable index for the filler attached to ordered positions `i,j` in clause `c`. -/
noncomputable def filler (φ : CNF k) (c : Fin φ.length) (i j : Fin (φ[c].length)) :
    Fin (width φ) := index φ (.inr (.inr ⟨c,i,j⟩))

/-- Recover the original assignment from an assignment to the enlarged exact-one variable set. -/
noncomputable def original (φ : CNF k) (x : Fin (width φ) → Bool) : Fin k → Bool :=
  x ∘ data φ

/-- Bit required by selector `i` when testing occurrence `j ≤ i`. -/
def needed (φ : CNF k) (y : Fin k → Bool) (c : Fin φ.length) (i j : Fin (φ[c].length)) :
    Bool :=
  let l := φ[c][j]
  if j = i then y l.1 == l.2 else !(y l.1 == l.2)

/-- Clause of positive occurrence selectors requiring exactly one selected position in the
original clause. -/
noncomputable def selectorClause (φ : CNF k) (c : Fin φ.length) : List (Literal (width φ)) :=
  (List.finRange (φ[c].length)).map fun i => (selector φ c i, true)

/-- Exact-one constraint comparing a candidate selector at `i` with occurrence `j`, with a
filler bit making the choice canonical. -/
noncomputable def pairClause (φ : CNF k) (c : Fin φ.length) (i j : Fin (φ[c].length)) :
    List (Literal (width φ)) :=
  let l := φ[c][j]
  if j ≤ i then [(selector φ c i, true), (data φ l.1, if j = i then !l.2 else l.2),
    (filler φ c i j, true)]
  else [(filler φ c i j, false)]

/-- The selector clause and all ordered-pair constraints for one clause of the original
formula. -/
noncomputable def rows (φ : CNF k) (c : Fin φ.length) : CNF (width φ) :=
  selectorClause φ c :: (List.finRange (φ[c].length)).flatMap fun i =>
    (List.finRange (φ[c].length)).map (pairClause φ c i)

/-- Polynomial-size exact-one CNF with original, selector and filler variables. -/
noncomputable def augment (φ : CNF k) : CNF (width φ) :=
  (List.finRange φ.length).flatMap (rows φ)

/-- Exactly one occurrence selector in clause `c` is true under assignment `x`. -/
noncomputable def selectedOnce (φ : CNF k) (x : Fin (width φ) → Bool) (c : Fin φ.length) : Prop :=
  (List.finRange (φ[c].length)).countP (fun i => x (selector φ c i)) = 1

private def exactlyOne {n : ℕ} (x : Fin n → Bool) (c : List (Literal n)) : Prop :=
  c.countP (fun l => x l.1 == l.2) = 1

private theorem exactlyOne_selector (φ : CNF k) (x : Fin (width φ) → Bool)
    (c : Fin φ.length) : exactlyOne x (selectorClause φ c) ↔ selectedOnce φ x c := by
  simp [exactlyOne, selectorClause, selectedOnce, List.countP_map, Function.comp_def]

private theorem triple (a b f : Bool) :
    ((if f then 1 else 0) + (if !b then 1 else 0) + (if a then 1 else 0) = 1) ↔
      (a = true → b = true) ∧ f = (b && !a) := by
  cases a <;> cases b <;> cases f <;> decide

private theorem exactlyOne_pair (φ : CNF k) (x : Fin (width φ) → Bool)
    (c : Fin φ.length) (i j : Fin (φ[c].length)) :
    exactlyOne x (pairClause φ c i j) ↔
      if j ≤ i then
        (x (selector φ c i) = true → needed φ (original φ x) c i j = true) ∧
        x (filler φ c i j) = (needed φ (original φ x) c i j && !(x (selector φ c i)))
      else x (filler φ c i j) = false := by
  by_cases hji : j ≤ i
  · have complement :
        (x (data φ (φ[c][j]).1) == (if j = i then !(φ[c][j]).2 else (φ[c][j]).2)) =
          !(needed φ (original φ x) c i j) := by
      unfold needed original
      simp only [Function.comp_apply]
      split <;> cases h : x (data φ (φ[c][j]).1) <;> cases hp : (φ[c][j]).2 <;> rfl
    simp only [exactlyOne, pairClause, ite_eq_left hji, List.countP_cons, List.countP_nil,
      Nat.zero_add, complement, beq_iff_eq]
    exact triple _ _ _
  · cases hx : x (filler φ c i j) <;> simp [exactlyOne, pairClause, hji, hx]

/-- Exact-one satisfaction determines one selector per clause, forces the tested
literal or its negation when that selector is true, and determines every filler bit. -/
theorem holds_augment_iff (φ : CNF k) (x : Fin (width φ) → Bool) :
    Holds (augment φ) x ↔ (∀ c, selectedOnce φ x c) ∧ ∀ c i j,
      if j ≤ i then
        (x (selector φ c i) = true → needed φ (original φ x) c i j = true) ∧
        x (filler φ c i j) = (needed φ (original φ x) c i j && !(x (selector φ c i)))
      else x (filler φ c i j) = false := by
  change (∀ row ∈ augment φ, exactlyOne x row) ↔ _
  have hh : (∀ row ∈ augment φ, exactlyOne x row) ↔
      ∀ c, exactlyOne x (selectorClause φ c) ∧ ∀ i j, exactlyOne x (pairClause φ c i j) := by
    simp only [augment, rows, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.mem_map, forall_exists_index, or_imp, forall_and]
    aesop
  rw [hh]
  simp only [exactlyOne_selector, exactlyOne_pair, forall_and]

end ExactOne

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeInputPorts
section
/-! # Stack registers of the length-independent physical input reader -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

/-- Input, working counters, and the four extracted data fields. Each stack
contains individual bits in head-first order. -/
inductive InputPort where
  | input | tmp | count | prefix | address | header | incident | addressCount | incidentCount | size
  deriving DecidableEq

instance : Fintype InputPort := derive_fintype% _

end RAMTape

end VPVNP
end Computability
end OAI
end
