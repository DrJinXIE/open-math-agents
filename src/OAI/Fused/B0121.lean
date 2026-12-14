-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Lemmata.FockCircuits.Families

-- SOURCE OAI.Computability.BorderVNP.CrossingSignedModes
section
/-!
# Signed witnesses for the fermionic modes

For a fixed derivative order, one witness selects creation or deletion and a mode.
Reading the choices in the order of the normally ordered recursion erases one mode from
the desired output (creation) or from the input (deletion). The integer weight records the
binomial coefficient and the signs of the interchanges. This gives an explicit signed
expansion of the finite operator matrices in Appendix A.

The proofs use the exterior-algebra basis and its creation and contraction operators from
Kirill Khoruzhii's Lemmata entry
[Crossing Decomposition for Subquadratic Noncommutative Circuits](https://github.com/ZIB-IOL/lemmata/blob/a2dd430f283febd755a6ee6932d0b0fdabfb330c/docs/crossing-decomposition/index.md),
licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open scoped BigOperators

/-- Sign for moving the mode `k` past all earlier occupied modes. -/
def insertionSign (k : ℕ) (S : Finset ℕ) : ℤ := (-1) ^ (S.filter (· < k)).card

private theorem sign_sq (k : ℕ) (S : Finset ℕ) :
    insertionSign k S * insertionSign k S = 1 := by
  simp [insertionSign, ← mul_pow]

private theorem basis_insert_min (k : ℕ) (S : Finset ℕ) (h : ∀ j ∈ S, k < j) :
    Fock.basis ℤ (insert k S) = Fock.create ℤ k (Fock.basis ℤ S) := by
  rw [Fock.basis_eq_sorted_prod, Finset.sort_insert (· ≤ ·) (fun j hj => (h j hj).le)
    (fun hk => (h k hk).false), Fock.basis_eq_sorted_prod]
  rfl

/-- Creation on an unoccupied mode, with the explicit sign in the sorted basis. -/
theorem create_basis {k : ℕ} {S : Finset ℕ} (hk : k ∉ S) :
    Fock.create ℤ k (Fock.basis ℤ S) = insertionSign k S • Fock.basis ℤ (insert k S) := by
  induction S using Finset.induction_on_min with
  | empty => simp [insertionSign]
  | insert a S ha ih =>
    have haS : a ∉ S := fun h => (ha a h).false
    have hkS : k ∉ S := fun h => hk (Finset.mem_insert_of_mem h)
    have hka : k ≠ a := fun h => hk (h ▸ Finset.mem_insert_self a S)
    by_cases h : k < a
    · have hall : ∀ j ∈ insert a S, k < j := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact h
        · exact h.trans (ha j hj)
      have hf : (insert a S).filter (· < k) = ∅ := Finset.filter_eq_empty_iff.mpr
        (fun j hj => (hall j hj).not_gt)
      rw [basis_insert_min k _ hall]
      simp [insertionSign, hf]
    · have hak : a < k := by omega
      have hsmall : ∀ j ∈ insert k S, a < j := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hak
        · exact ha j hj
      rw [basis_insert_min a S ha, eq_neg_of_add_eq_zero_left (Fock.create_anticommute ℤ k a _),
        ih hkS, map_smul, Finset.insert_comm k a, basis_insert_min a _ hsmall]
      simp [insertionSign, Finset.filter_insert, hak, haS, pow_succ, neg_smul]

/-- Deletion on an occupied mode has the same sign as its inverse creation. -/
theorem contract_basis {k : ℕ} {S : Finset ℕ} (hk : k ∈ S) :
    Fock.contract ℤ k (Fock.basis ℤ S) =
      insertionSign k (S.erase k) • Fock.basis ℤ (S.erase k) := by
  have h := create_basis (k := k) (S := S.erase k) (Finset.notMem_erase _ _)
  rw [Finset.insert_erase hk] at h
  have hinv : Fock.basis ℤ S =
      insertionSign k (S.erase k) • Fock.create ℤ k (Fock.basis ℤ (S.erase k)) := by
    rw [h, smul_smul, sign_sq, one_smul]
  rw [hinv, map_smul, Fock.contract_create, Fock.contract_basis_of_not_mem ℤ
    (Finset.notMem_erase k S)]
  simp

private theorem repr_create (x : Fock ℤ) (k : ℕ) (I : Finset ℕ) :
    (Fock.basis ℤ).repr (Fock.create ℤ k x) I =
      if k ∈ I then insertionSign k (I.erase k) * (Fock.basis ℤ).repr x (I.erase k) else 0 := by
  let coord (J : Finset ℕ) := (Finsupp.lapply J).comp (Fock.basis ℤ).repr.toLinearMap
  let lhs := (coord I).comp (Fock.create ℤ k)
  let rhs : Fock ℤ →ₗ[ℤ] ℤ :=
    if k ∈ I then insertionSign k (I.erase k) • coord (I.erase k) else 0
  have hr (y : Fock ℤ) : rhs y =
      if k ∈ I then insertionSign k (I.erase k) * (Fock.basis ℤ).repr y (I.erase k) else 0 := by
    by_cases hi : k ∈ I <;> simp [rhs, coord, hi]
  have h : lhs = rhs := by
    apply (Fock.basis ℤ).ext
    intro J
    change (Fock.basis ℤ).repr (Fock.create ℤ k (Fock.basis ℤ J)) I = rhs _
    rw [hr]
    by_cases hk : k ∈ J
    · have hn : J ≠ I.erase k := fun h => Finset.notMem_erase k I (h ▸ hk)
      rw [Fock.create_basis_of_mem ℤ hk, Module.Basis.repr_self_apply]
      simp [hn]
    · by_cases he : insert k J = I
      · subst I
        rw [create_basis hk, map_smul]
        simp [Finset.erase_insert hk]
      · have hn (hI : k ∈ I) : J ≠ I.erase k := fun h => he (h ▸ Finset.insert_erase hI)
        rw [create_basis hk, map_smul]
        by_cases hi : k ∈ I <;>
          simp [he, hi, hn]
  exact (LinearMap.congr_fun h x).trans (hr x)

/-- A word of `n` choices. Each choice takes one mode among `L`, with one bit for deletion. -/
def ModePath (L : ℕ) : ℕ → Type
  | 0 => Unit
  | n + 1 => (Bool × Fin L) × ModePath L n

instance instFintypeModePath (L : ℕ) (n : ℕ) : Fintype (ModePath L n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih => exact inferInstanceAs (Fintype ((Bool × Fin L) × ModePath L n))

/-- Integer weight of a particular path through a list of creation/deletion fields. -/
def modeWeight {L : ℕ} : (s : List ((Fin L → ℤ) × (Fin L → ℤ))) →
    ModePath L s.length → Finset ℕ → Finset ℕ → ℤ
  | [], _, I, J => if J = I then 1 else 0
  | a :: s, ((del, k), tail), I, J =>
    if del then
      if (k : ℕ) ∈ J then
        (-1 : ℤ) ^ s.length * a.2 k * insertionSign k (J.erase k) * modeWeight s tail I (J.erase k)
      else 0
    else
      if (k : ℕ) ∈ I then
        a.1 k * insertionSign k (I.erase k) * modeWeight s tail (I.erase k) J
      else 0

/-- The path sum equals the corresponding coefficient of the normally ordered operator. -/
theorem sum_modeWeight {L : ℕ} (s : List ((Fin L → ℤ) × (Fin L → ℤ))) (I J : Finset ℕ) :
    (Fock.basis ℤ).repr (Fock.normalList ℤ (plainList ℤ L s) (Fock.basis ℤ J)) I =
      ∑ p : ModePath L s.length, modeWeight s p I J := by
  induction s generalizing I J with
  | nil =>
    change _ = ∑ _ : Unit, if J = I then (1 : ℤ) else 0
    simp [plainList, Finsupp.single_apply]
  | cons a s ih =>
    change _ = ∑ p : (Bool × Fin L) × ModePath L s.length, _
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [plainList, List.map_cons, Fock.normalList_cons, List.length_map, createVector_finiteVector,
      contractVector_finiteVector, map_sum, map_add, map_smul, Finsupp.smul_apply,
      Finsupp.finsetSum_apply, Finsupp.add_apply, smul_eq_mul, repr_create]
    rw [add_comm, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro k _
      by_cases h : (k : ℕ) ∈ J
      · simp only [contract_basis h, map_smul, Finsupp.smul_apply, smul_eq_mul, modeWeight, h,
          ite_true, ← Finset.mul_sum, ← ih, plainList]
        ring
      · simp [Fock.contract_basis_of_not_mem ℤ h, modeWeight, h]
    · apply Finset.sum_congr rfl
      intro k _
      by_cases h : (k : ℕ) ∈ I
      · simp only [modeWeight, h, ite_true, Bool.false_eq_true, ite_false, ← Finset.mul_sum,
          ← ih, plainList]
        ring
      · simp [modeWeight, h]

/-- A pure derivative state gives the signed mode-path expansion of its matrix entry. -/
theorem matrix_single_paths {L : ℕ} (A I J : Index L) (c : ℤ) :
    matrix ℤ L (Pi.single A c) I J =
      c * ∑ p : ModePath L (sourceWord ℤ L A).length, modeWeight (sourceWord ℤ L A) p I.val J.val := by
  rw [matrix_single_eq_normalList, sum_modeWeight]

/-- The finite derivative field word with executable integer coefficient functions. -/
def derivativeWord {L : ℕ} (A : Index L) : List ((Fin L → ℤ) × (Fin L → ℤ)) :=
  A.val.sort.map fun m =>
    ((fun k => positiveCoefficient m k), (fun k => negativeCoefficient m k))

/-- The guessed normal word uses at most one mode choice per available derivative. -/
theorem derivativeWord_length_le {L : ℕ} (A : Index L) : (derivativeWord A).length ≤ L := by
  simpa [derivativeWord] using Finset.card_le_card (Finset.mem_powerset.mp A.property)

/-- The number of possible mode paths, before the integer multiplicity witness. -/
theorem card_modePath (L n : ℕ) : Fintype.card (ModePath L n) = (2 * L) ^ n := by
  induction n with
  | zero => change Fintype.card Unit = _; simp
  | succ n ih =>
    change Fintype.card ((Bool × Fin L) × ModePath L n) = _
    simp [ih, pow_succ, mul_comm]

/-- A bound on each path separately. Every recursive factor is consumed exactly once. -/
theorem modeWeight_bound {L : ℕ} (s : List ((Fin L → ℤ) × (Fin L → ℤ))) (d : ℕ)
    (hs : ∀ a ∈ s, ∀ k : Fin L, (a.1 k).natAbs ≤ 2 ^ d ∧ (a.2 k).natAbs ≤ 2 ^ d)
    (p : ModePath L s.length) (I J : Finset ℕ) :
    (modeWeight s p I J).natAbs ≤ 2 ^ (d * s.length) := by
  induction s generalizing I J with
  | nil => by_cases h : J = I <;> simp [modeWeight, h]
  | cons a s ih =>
    obtain ⟨⟨del, k⟩, tail⟩ := p
    have htail := ih (fun b hb => hs b (List.mem_cons_of_mem _ hb)) tail
    have h := hs a List.mem_cons_self k
    cases del <;> simp only [modeWeight, Bool.false_eq_true, ite_false, ite_true]
    · split_ifs with hk
      · simpa [insertionSign, Int.natAbs_mul, Int.natAbs_pow, List.length_cons,
          Nat.mul_succ, pow_add, Nat.mul_comm] using Nat.mul_le_mul h.1 (htail (I.erase k) J)
      · simp
    · split_ifs with hk
      · simpa [insertionSign, Int.natAbs_mul, Int.natAbs_pow, List.length_cons,
          Nat.mul_succ, pow_add, Nat.mul_comm] using Nat.mul_le_mul h.2 (htail I (J.erase k))
      · simp

/-- The integral multiplicity on a pure mode path has at most a quadratic number of bits. -/
theorem derivativeWeight_bound {L : ℕ} (A : Index L) (p : ModePath L (derivativeWord A).length)
    (I J : Finset ℕ) : (modeWeight (derivativeWord A) p I J).natAbs ≤ 2 ^ (2 * L * L) := by
  apply (modeWeight_bound _ (2 * L) ?_ p I J).trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (derivativeWord_length_le A)))
  intro a ha k
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
  have hmem : m ∈ A.val := (Finset.mem_sort _).mp hm
  have hmL := Finset.mem_range.mp ((Finset.mem_powerset.mp A.property) hmem)
  have hkL := k.isLt
  simp only [positiveCoefficient, negativeCoefficient, Int.natAbs_natCast,
    Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
  exact ⟨(Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega)),
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

/-- A single bounded binary guess replaces an integer weight by signs. -/
def signedGuess (z : ℤ) (guess : ℕ) : ℤ := if guess < z.natAbs then z.sign else 0

/-- Summing the accepting signed guesses recovers the exact integer multiplicity. -/
theorem sum_signedGuess {z : ℤ} {b : ℕ} (h : z.natAbs ≤ b) :
    ∑ x ∈ Finset.range b, signedGuess z x = z := by
  rw [← Finset.sum_subset (Finset.range_mono h)]
  · calc
      _ = ∑ _ ∈ Finset.range z.natAbs, z.sign := Finset.sum_congr rfl fun x hx =>
        ite_eq_left (Finset.mem_range.mp hx)
      _ = z := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm, Int.sign_mul_natAbs]
  · intro x _ hx
    simp [signedGuess, Finset.mem_range.mpr.mt hx]

/-- Every individual guess contributes a sign or zero. -/
theorem signedGuess_values (z : ℤ) (x : ℕ) :
    signedGuess z x = -1 ∨ signedGuess z x = 0 ∨ signedGuess z x = 1 := by
  unfold signedGuess
  split_ifs
  · rcases lt_trichotomy z 0 with h | h | h
    · exact Or.inl (Int.sign_eq_neg_one_of_neg h)
    · simp [h]
    · exact Or.inr (Or.inr (Int.sign_eq_one_of_pos h))
  · simp

/-- A signed-count formula with an explicit bit budget for the multiplicity witness. -/
theorem matrix_single_signed {L : ℕ} (A I J : Index L) :
    matrix ℤ L (Pi.single A 1) I J =
      ∑ p : ModePath L (derivativeWord A).length,
        ∑ x ∈ Finset.range (2 ^ (2 * L * L)), signedGuess (modeWeight (derivativeWord A) p I.val J.val) x := by
  rw [matrix_single_paths, one_mul]
  apply Finset.sum_congr rfl
  intro p _
  exact (sum_signedGuess (derivativeWeight_bound A p I.val J.val)).symm

end Crossing.Signed

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingDualPaths
section
/-!
# Signed paths for the dual fermion field

Appendix A replaces the factor indexed by `m` with the signed Pascal combination of all
orders at most `m`. This is the exterior action of the Pascal involution defining the
integral dual state. Evaluating its normally ordered creation factors on the vacuum gives
a finite path expansion with at most `L` choices and quadratic bit length per path weight.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open scoped BigOperators

/-- The ordered list of signed Pascal creation factors for the selected state. -/
def dualWord {L : ℕ} (A : Index L) : List ((Fin L → ℤ) × (Fin L → ℤ)) :=
  A.val.sort.map fun m => (fun k => pascalCoefficient m k, fun _ => 0)

private theorem finite_pascal {L m : ℕ} (hm : m < L) :
    finiteVector ℤ L (fun k => pascalCoefficient m k) = Fock.pascal ℤ (Finsupp.single m 1) := by
  ext j
  by_cases hj : j < L
  · exact (finiteVector_apply ℤ L _ ⟨j, hj⟩).trans (Fock.pascal_single_apply ℤ m j).symm
  · rw [Fock.pascal_single_eq_zero_of_lt ℤ (by omega)]
    simp only [finiteVector, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [ite_eq_right (show (i : ℕ) ≠ j by have := i.isLt; omega), smul_zero]

private theorem dual_vacuum {L : ℕ} (A : Index L) :
    Fock.pascalExteriorInverse ℤ (Fock.basis ℤ A.val) =
      Fock.normalList ℤ (plainList ℤ L (dualWord A)) (Fock.basis ℤ ∅) := by
  rw [Fock.pascalExteriorInverse_eq, Fock.basis_eq_sorted_prod ℤ A.val, map_list_prod,
    Fock.basis_empty, Fock.normalList_one]
  simp only [dualWord, plainList, List.map_map, Function.comp_def]
  apply congrArg List.prod
  apply List.map_congr_left
  intro m hm
  have hmL := Finset.mem_range.mp ((Finset.mem_powerset.mp A.property) ((Finset.mem_sort _).mp hm))
  rw [finite_pascal hmL]
  exact ExteriorAlgebra.map_apply_ι _ _

/-- The chosen derivative orders, including their exterior permutation signs, compute
exactly the coordinate used by the dual family in the integral crossing. -/
theorem dualState_paths {L : ℕ} (A J : Index L) :
    dualState ℤ L A.val J = ∑ p : ModePath L (dualWord A).length, modeWeight (dualWord A) p J.val ∅ := by
  unfold dualState
  rw [dual_vacuum A, sum_modeWeight]

/-- Each dual path contains at most `L` mode choices. -/
theorem dualWord_length_le {L : ℕ} (A : Index L) : (dualWord A).length ≤ L := by
  simpa [dualWord] using Finset.card_le_card (Finset.mem_powerset.mp A.property)

/-- Each signed multiplicity is representable with `L² + 1` bits. -/
theorem dualWeight_bound {L : ℕ} (A : Index L) (p : ModePath L (dualWord A).length) (J : Index L) :
    (modeWeight (dualWord A) p J.val ∅).natAbs ≤ 2 ^ (L * L) := by
  apply (modeWeight_bound _ L ?_ p J.val ∅).trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (dualWord_length_le A)))
  intro a ha k
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
  have hmL := Finset.mem_range.mp ((Finset.mem_powerset.mp A.property) ((Finset.mem_sort _).mp hm))
  simp only [pascalCoefficient, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg,
    Int.natAbs_one, one_pow, one_mul, Int.natAbs_natCast, Int.natAbs_zero, Nat.zero_le, and_true]
  exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) hmL.le)

end Crossing.Signed

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingPaddedModes
section
/-!
# Fixed-width witnesses for a variable derivative word

The order mask is input to the verifier. One fixed-width packet is reserved for every
possible derivative order. Inactive orders admit just the all-zero packet. This padding
allows a single Boolean circuit to evaluate any word while counting each witness once.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed.Padded

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open scoped BigOperators

/-- Number of bits reserved for each of the mode and multiplicity guesses. -/
abbrev width (L : ℕ) := 2 * L + 1

/-- One mode guess, deletion bit, and multiplicity guess. -/
abbrev Packet (L : ℕ) := Bool × Fin (2 ^ width L) × Fin (2 ^ width L)

/-- Unique legal padding for an unused derivative order. -/
def padding (L : ℕ) : Packet L := (false, 0, 0)

/-- Select a creation or a deletion coefficient in either the Pascal word or the derivative word. -/
def coefficient (dual del : Bool) (m k : ℕ) : ℤ :=
  if dual then (if del then 0 else pascalCoefficient m k)
  else (if del then negativeCoefficient m k else positiveCoefficient m k)

/-- Each local coefficient fits in the prescribed multiplicity width. -/
theorem coefficient_le {L m k : ℕ} (dual del : Bool) (hm : m < L) (hk : k < L) :
    (coefficient dual del m k).natAbs ≤ 2 ^ width L := by
  have hc (a b : ℕ) (ha : a ≤ width L) : a.choose b ≤ 2 ^ width L :=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) ha)
  cases dual <;> cases del <;>
    simp only [coefficient, Bool.false_eq_true, ite_true, ite_false, pascalCoefficient, negativeCoefficient,
      positiveCoefficient, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
      Int.natAbs_natCast, one_pow, one_mul, Int.natAbs_zero, Nat.zero_le]
  all_goals apply hc; unfold width; omega

/-- A packet updates the appropriate endpoint by erasing its mode if the order is active. -/
def next {L : ℕ} (active : Bool) (g : Packet L) (I J : Finset ℕ) : Finset ℕ × Finset ℕ :=
  if active then
    if g.1 then (I, J.erase g.2.1.val) else (I.erase g.2.1.val, J)
  else (I, J)

/-- Local signed acceptance of a packet, including exterior and normal-ordering signs. -/
def localWeight {L : ℕ} (dual active : Bool) (m remaining : ℕ)
    (g : Packet L) (I J : Finset ℕ) : ℤ :=
  if active then
    let k := g.2.1.val
    let S := if g.1 then J else I
    if k < L ∧ k ∈ S then
      (if g.1 then (-1 : ℤ) ^ remaining else 1) * insertionSign k (S.erase k) *
        signedGuess (coefficient dual g.1 m k) g.2.2.val
    else 0
  else if g = padding L then 1 else 0

private theorem truncate {L M : ℕ} (h : L ≤ M) (f : ℕ → ℤ) :
    (∑ k : Fin M, if k.val < L then f k.val else 0) = ∑ k : Fin L, f k.val := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Fin.sum_univ_add]
  simp [Fin.natAdd, Fin.castAdd]

private theorem sum_packet {L m : ℕ} (hm : m < L) (dual : Bool) (remaining : ℕ) (I J : Finset ℕ)
    (f : Finset ℕ → Finset ℕ → ℤ) :
    (∑ g : Packet L, localWeight dual true m remaining g I J *
      f (next true g I J).1 (next true g I J).2) =
    ∑ dk : Bool × Fin L,
      if dk.1 then
        (if dk.2.val ∈ J then (-1 : ℤ)^remaining * coefficient dual true m dk.2.val *
          insertionSign dk.2.val (J.erase dk.2.val) * f I (J.erase dk.2.val) else 0)
      else
        (if dk.2.val ∈ I then coefficient dual false m dk.2.val * insertionSign dk.2.val
          (I.erase dk.2.val) * f (I.erase dk.2.val) J else 0) := by
  have hL : L ≤ 2 ^ width L := (Nat.lt_two_pow_self).le.trans
    (Nat.pow_le_pow_right (by decide) (by unfold width; omega))
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro del _
  rw [Fintype.sum_prod_type]
  let S := if del then J else I
  let v (k : ℕ) := (if del then (-1 : ℤ)^remaining else 1) * insertionSign k (S.erase k)
  let cont (k : ℕ) := if del then f I (J.erase k) else f (I.erase k) J
  have single (k : Fin (2 ^ width L)) :
      (∑ u : Fin (2 ^ width L), localWeight dual true m remaining (del,k,u) I J *
        f (next true (del,k,u) I J).1 (next true (del,k,u) I J).2) =
      if k.val < L then (if k.val ∈ S then v k * coefficient dual del m k * cont k else 0) else 0 := by
    by_cases h : k.val < L ∧ k.val ∈ S
    · have hu : (∑ u : Fin (2 ^ width L), signedGuess (coefficient dual del m k) u.val) =
            coefficient dual del m k := by
          rw [Fin.sum_univ_eq_sum_range, sum_signedGuess (coefficient_le dual del hm h.1)]
      cases del <;> simp_all [localWeight, v, cont, S, next, ← Finset.sum_mul, ← Finset.mul_sum]
    · cases del <;> simp_all [localWeight, S]
  simp_rw [single]
  rw [truncate hL (fun k => if k ∈ S then v k * coefficient dual del m k * cont k else 0)]
  apply Finset.sum_congr rfl
  intro k _
  cases del <;> simp only [S, v, cont, Bool.false_eq_true, ite_false, ite_true, one_mul] <;>
    split_ifs <;> ring

/-- List of actual factors in the order mask, omitting all inactive orders. -/
def word {L : ℕ} (dual : Bool) (A : Finset ℕ) (ms : List ℕ) :
    List ((Fin L → ℤ) × (Fin L → ℤ)) :=
  (ms.filter (· ∈ A)).map fun m =>
    (fun k => coefficient dual false m k, fun k => coefficient dual true m k)

/-- A witness with a fixed packet at each candidate order. -/
def value {L : ℕ} (dual : Bool) (A : Finset ℕ) : (ms : List ℕ) →
    (Fin ms.length → Packet L) → Finset ℕ → Finset ℕ → ℤ
  | [], _, I, J => if J = I then 1 else 0
  | m :: ms, gs, I, J =>
    let active := decide (m ∈ A)
    let ij := next active (gs 0) I J
    localWeight dual active m (ms.filter (· ∈ A)).length (gs 0) I J *
      value dual A ms (Fin.tail gs) ij.1 ij.2

/-- Summing fixed-width signed guesses gives the same coefficient as the sparse normally ordered word. -/
theorem value_sum {L : ℕ} (dual : Bool) (A : Finset ℕ) (ms : List ℕ)
    (hms : ∀ m ∈ ms, m < L) (I J : Finset ℕ) :
    (∑ gs : Fin ms.length → Packet L, value dual A ms gs I J) =
      ∑ p : ModePath L (word (L := L) dual A ms).length, modeWeight (word dual A ms) p I J := by
  induction ms generalizing I J with
  | nil =>
    change (∑ _ : Fin 0 → Packet L, if J = I then (1 : ℤ) else 0) =
      ∑ _ : Unit, if J = I then (1 : ℤ) else 0
    simp
  | cons m ms ih =>
    have htail := ih (fun a ha => hms _ (List.mem_cons_of_mem _ ha))
    change (∑ gs : Fin (ms.length + 1) → Packet L, value dual A (m :: ms) gs I J) = _
    rw [← (Fin.consEquiv (fun _ : Fin (ms.length+1) => Packet L)).sum_comp
      (fun gs => value dual A (m::ms) gs I J), Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, value, Fin.cons_zero, Fin.tail_cons, ← Finset.mul_sum]
    by_cases ha : m ∈ A
    · simp only [ha, decide_true]
      rw [sum_packet (hms m List.mem_cons_self) dual _ I J
        (fun U V => ∑ gs : Fin ms.length → Packet L, value dual A ms gs U V)]
      let a : (Fin L → ℤ) × (Fin L → ℤ) := (fun k => coefficient dual false m k, fun k => coefficient dual true m k)
      have he : word (L := L) dual A (m :: ms) = a :: word dual A ms := by
        simp [word, ha, a]
      have hr := congrArg (fun s : List ((Fin L → ℤ) × (Fin L → ℤ)) =>
        ∑ p : ModePath L s.length, modeWeight s p I J) he
      refine Eq.trans ?_ hr.symm
      change _ = ∑ p : (Bool × Fin L) × ModePath L (word dual A ms).length, _
      conv_rhs => rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      rintro ⟨del,k⟩ _
      cases del <;> simp only [modeWeight, Bool.false_eq_true, ite_true, ite_false]
      all_goals split_ifs <;> simp [← Finset.mul_sum, htail, a, word]
    · have he : word (L := L) dual A (m :: ms) = word dual A ms := by
        simp [word, ha]
      have hr := congrArg (fun s : List ((Fin L → ℤ) × (Fin L → ℤ)) =>
        ∑ p : ModePath L s.length, modeWeight s p I J) he
      rw [← htail I J] at hr
      simpa [ha, localWeight, next] using hr.symm

end Crossing.Signed.Padded

end BorderVNP
end Computability
end OAI
end
