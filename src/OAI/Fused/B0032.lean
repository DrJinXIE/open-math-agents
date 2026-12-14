-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Size
import Mathlib.Tactic
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.CharP.Basic
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.MvPolynomial.PDeriv

-- SOURCE OAI.Computability.BorderVNP.CubePhysicalPaddingRank
section
/-! # Consecutive public cable intervals within each ordered label pair

Cables are numbered in their public order. A cable starts after the sum of
all earlier widths in its bin. The occupied positions are exactly the initial
interval of length equal to the bin's total width, including zero-width bins.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

variable {P : Type*} [DecidableEq P] {m : ℕ}

/-- Width contributed by a cable to a specified bin. -/
def binWidth (pair : Fin m → P) (width : Fin m → ℕ) (u : P) (e : Fin m) : ℕ :=
  if pair e = u then width e else 0

/-- Total live bit width in one ordered-label bin. -/
def load (pair : Fin m → P) (width : Fin m → ℕ) (u : P) : ℕ :=
  ∑ e, binWidth pair width u e

/-- Start of a cable's interval, summed in the original cable order. -/
def intervalStart (pair : Fin m → P) (width : Fin m → ℕ) (e : Fin m) : ℕ :=
  ∑ i : Fin e.val, binWidth pair width (pair e) (Fin.castLE e.isLt.le i)

private theorem has_bin (pair : Fin m → P) (width : Fin m → ℕ) (u : P) (e : Fin m)
    (j : Fin (binWidth pair width u e)) : pair e = u := by
  by_contra h
  have hj := j.isLt
  simp [binWidth,h] at hj

private def binEquiv (pair : Fin m → P) (width : Fin m → ℕ) :
    ((e : Fin m) × Fin (width e)) ≃ ((u : P) × (e : Fin m) × Fin (binWidth pair width u e)) where
  toFun x := ⟨pair x.1, x.1, ⟨x.2.val, by simp [binWidth]⟩⟩
  invFun x := ⟨x.2.1, ⟨x.2.2.val, by
    have he := has_bin pair width x.1 x.2.1 x.2.2
    simpa [binWidth, he] using x.2.2.isLt⟩⟩
  left_inv := fun _ => rfl
  right_inv := by
    rintro ⟨u,e,j⟩
    obtain rfl := has_bin pair width u e j
    rfl

/-- Assign a live bit its bin and within-bin ordinal, bijectively. -/
def liveOrdinal (pair : Fin m → P) (width : Fin m → ℕ) :
    ((e : Fin m) × Fin (width e)) ≃ ((u : P) × Fin (load pair width u)) :=
  (binEquiv pair width).trans (Equiv.sigmaCongrRight fun _ => finSigmaFinEquiv)

/-- Embed the occupied prefix of each bin into its padded physical interval. -/
def slotEmbedding (pair : Fin m → P) (width : Fin m → ℕ) (blocks bc : ℕ)
    (hload : ∀ u, load pair width u ≤ blocks*bc) :
    ((e : Fin m) × Fin (width e)) ↪ P × Fin (blocks*bc) where
  toFun x := let y := liveOrdinal pair width x
             (y.1, Fin.castLE (hload y.1) y.2)
  inj' := by
    intro x y eqn
    apply (liveOrdinal pair width).injective
    rcases hx : liveOrdinal pair width x with ⟨a,i⟩
    rcases hy : liveOrdinal pair width y with ⟨b,j⟩
    dsimp only at eqn
    rw [hx,hy] at eqn
    obtain rfl : a = b := congrArg Prod.fst eqn
    have hij : i = j := Fin.ext (congrArg (fun q => q.2.val) eqn)
    subst j
    rfl

/-- The cable interval begins at the public width prefix; its bits are consecutive. -/
theorem slotEmbedding_address (pair : Fin m → P) (width : Fin m → ℕ) (blocks bc : ℕ)
    (hload : ∀ u, load pair width u ≤ blocks*bc) (e : Fin m) (j : Fin (width e)) :
    let z := slotEmbedding pair width blocks bc hload ⟨e,j⟩
    z.1 = pair e ∧ z.2.val = intervalStart pair width e + j.val := by
  refine ⟨rfl, ?_⟩
  apply finSigmaFinEquiv_apply (n := binWidth pair width (pair e))

/-- Occupancy in every bin is exactly the initial segment of its padded slots. -/
theorem mem_range_slotEmbedding_iff (pair : Fin m → P) (width : Fin m → ℕ) (blocks bc : ℕ)
    (hload : ∀ u, load pair width u ≤ blocks*bc) (u : P) (j : Fin (blocks*bc)) :
    (u,j) ∈ Set.range (slotEmbedding pair width blocks bc hload) ↔ j.val < load pair width u := by
  constructor
  · rintro ⟨x, eqn⟩
    have hf : (liveOrdinal pair width x).1 = u := congrArg Prod.fst eqn
    have hj : (liveOrdinal pair width x).2.val = j.val := congrArg (fun y => y.2.val) eqn
    rw [← hj, ← hf]
    exact (liveOrdinal pair width x).2.isLt
  · intro h
    let y : (v : P) × Fin (load pair width v) := ⟨u, ⟨j.val,h⟩⟩
    refine ⟨(liveOrdinal pair width).symm y, ?_⟩
    apply Prod.ext
    · change (liveOrdinal pair width ((liveOrdinal pair width).symm y)).1 = u
      rw [Equiv.apply_symm_apply]
    · apply Fin.ext
      change (liveOrdinal pair width ((liveOrdinal pair width).symm y)).2.val = j.val
      rw [Equiv.apply_symm_apply]

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalPaddingZeros
section
/-! # Zero pins on padded packet slots

The live wire positions form an arbitrary embedded subset of the padded slots.
Restriction and extension by zero identify assignments on the live wires with
exactly the assignments satisfying the pins. For two independently summed ends,
the equality factors and the pins leave one common assignment per live word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open scoped BigOperators Classical

variable {A B R : Type*}

/-- Insert the live bits at their selected slots and put zero in every unused slot. -/
noncomputable def zeroExtend (e : A ↪ B) (w : A → Bool) : B → Bool :=
  Function.extend e w (fun _ => false)

/-- The extended assignment agrees with the original bit in each live slot. -/
@[simp] theorem zeroExtend_image (e : A ↪ B) (w : A → Bool) (a : A) :
    zeroExtend e w (e a) = w a := e.injective.extend_apply w _ a

/-- An unused position receives the pinned bit zero. -/
theorem zeroExtend_unused (e : A ↪ B) (w : A → Bool) {b : B} (h : b ∉ Set.range e) :
    zeroExtend e w b = false := Function.extend_apply' w _ b h

/-- Restricting the zero extension to live positions gives back the entire assignment. -/
@[simp] theorem zeroExtend_restrict (e : A ↪ B) (w : A → Bool) : zeroExtend e w ∘ e = w :=
  funext (zeroExtend_image e w)

/-- A padded assignment that satisfies all unused pins is reconstructed by restriction. -/
theorem zeroExtend_of_pinned (e : A ↪ B) (w : B → Bool)
    (h : ∀ b ∉ Set.range e, w b = false) : zeroExtend e (w ∘ e) = w := by
  funext b
  by_cases hb : b ∈ Set.range e
  · obtain ⟨a, rfl⟩ := hb
    exact zeroExtend_image e _ a
  · exact (zeroExtend_unused e _ hb).trans (h b hb).symm

/-- Boolean words on live wires are in bijection with all pinned padded words. -/
noncomputable def zeroPinnedEquiv (e : A ↪ B) :
    (A → Bool) ≃ {w : B → Bool // ∀ b ∉ Set.range e, w b = false} where
  toFun w := ⟨zeroExtend e w, fun _ h => zeroExtend_unused e w h⟩
  invFun w := w.val ∘ e
  left_inv := zeroExtend_restrict e
  right_inv w := Subtype.ext (zeroExtend_of_pinned e w.val w.property)

/-- Summing over the padded words with all unused bits pinned to zero retains
exactly one copy of each original word's weight. -/
theorem sum_pinned [Fintype A] [Fintype B] [AddCommMonoid R]
    (e : A ↪ B) (weight : (A → Bool) → R) :
    (∑ a : B → Bool, if (∀ s ∉ Set.range e, a s = false) then weight (a ∘ e) else 0) =
      ∑ y : A → Bool, weight y := by
  symm
  apply Fintype.sum_of_injective (zeroExtend e)
  · intro u v h
    simpa only [zeroExtend_restrict] using congrArg (fun w : B → Bool => w ∘ e) h
  · intro w hw
    apply ite_eq_right
    intro hp
    exact hw ⟨w ∘ e, zeroExtend_of_pinned e w hp⟩
  · intro y
    rw [ite_eq_left (fun _ h => zeroExtend_unused e y h), zeroExtend_restrict]

private theorem product_of_tests [Fintype B] [CommSemiring R] (P : B → Prop) [DecidablePred P] :
    (∏ b : B, if P b then (1 : R) else 0) = if ∀ b, P b then 1 else 0 := by
  by_cases h : ∀ b, P b
  · simp [h]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨b, hb⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ b) (ite_eq_right hb)

private theorem pins_iff (e : A ↪ B) (w : B → Bool) :
    (∀ s, s ∈ Set.range e ∨ w s = false) ↔ ∀ s ∉ Set.range e, w s = false := by
  constructor
  · intro h s hs
    exact (h s).resolve_left hs
  · intro h s
    by_cases hs : s ∈ Set.range e
    · exact Or.inl hs
    · exact Or.inr (h s hs)

/-- Independent source and destination words with an equality wire in each
slot and zero pins at both unused ends give the original single-wire sum.
The weight can depend arbitrarily on both full padded assignments. -/
theorem sum_padded_ends [Fintype A] [Fintype B] [CommSemiring R]
    (e : A ↪ B) (weight : (B → Bool) → (B → Bool) → R) :
    (∑ x : B → Bool, ∑ y : B → Bool,
      weight x y * (∏ s : B, if x s = y s then 1 else 0) *
      (∏ s : B, if s ∈ Set.range e ∨ x s = false then 1 else 0) *
      (∏ s : B, if s ∈ Set.range e ∨ y s = false then 1 else 0)) =
      ∑ w : A → Bool, weight (zeroExtend e w) (zeroExtend e w) := by
  rw [← sum_pinned e (fun w => weight (zeroExtend e w) (zeroExtend e w))]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single x]
  · rw [product_of_tests (R := R) (fun s => x s = x s), ite_eq_left (fun _ => rfl), mul_one,
      product_of_tests (R := R) (fun s => s ∈ Set.range e ∨ x s = false)]
    by_cases hx : ∀ s ∉ Set.range e, x s = false
    · rw [ite_eq_left ((pins_iff e x).mpr hx), ite_eq_left hx, mul_one, mul_one, zeroExtend_of_pinned e x hx]
    · rw [ite_eq_right (mt (pins_iff e x).mp hx), ite_eq_right hx, mul_zero]
  · intro y _ hy
    have he : ¬∀ s, x s = y s := fun h => hy (funext h).symm
    rw [product_of_tests (R := R) (fun s => x s = y s), ite_eq_right he, mul_zero, zero_mul, zero_mul]
  · simp

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedDigits
section
/-! # Inserting the fixed row symbol in a product-alphabet address

A row cursor traverses the other coordinates in little-endian order. One division
and one remainder split that address at the chosen grouping coordinate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.Owned

/-- Insert a digit at the place with weight `place`, retaining both parts of the old address. -/
def insertDigit (radix place digit tail : ℕ) : ℕ :=
  tail % place + place * (digit + radix * (tail / place))

private theorem consRank {r n : ℕ} (x : Fin r) (f : Fin n → Fin r) :
    (finFunctionFinEquiv (Fin.cons x f) : ℕ) = x.val + r * (finFunctionFinEquiv f : ℕ) := by
  rw [finFunctionFinEquiv_apply, Fin.sum_univ_succ, finFunctionFinEquiv_apply, Finset.mul_sum]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one, pow_succ']
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem insertDigit_step {r : ℕ} (x : Fin r) (place digit tail : ℕ) :
    insertDigit r (r * place) digit (x.val + r * tail) =
      x.val + r * insertDigit r place digit tail := by
  have hx := x.isLt
  have hr : 0 < r := Nat.zero_lt_of_lt hx
  have hm : (x.val + r * tail) % r = x.val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have hd : (x.val + r * tail) / r = tail := by
    rw [Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt hx, Nat.zero_add]
  unfold insertDigit
  rw [Nat.mod_mul, hm, hd, ← Nat.div_div_eq_div_mul, hd]
  ring

/-- The ordinary word-arithmetic formula is the exact `finFunctionFinEquiv` code
of the full tuple with its specified coordinate inserted. -/
theorem rank_insertNth {r n : ℕ} (i : Fin (n+1)) (digit : Fin r) (tail : Fin n → Fin r) :
    (finFunctionFinEquiv (i.insertNth (α := fun _ => Fin r) digit tail) : ℕ) =
      insertDigit r (r^i.val) digit.val (finFunctionFinEquiv tail).val := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := Fin.ext (by have := i.isLt; omega)
    rw [Fin.insertNth_zero', consRank]
    simp [insertDigit, Nat.mod_one]
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [Fin.insertNth_zero', consRank]
      simp [insertDigit, Nat.mod_one]
    | succ i =>
      rw [← Fin.cons_self_tail tail, Fin.insertNth_succ_cons, consRank, ih, consRank,
        Fin.val_succ, pow_succ', insertDigit_step]

end Cube.Physical.Owned

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelISAPassImage
section
/-! # Prefix images of the cache of conditional label means -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open scoped BigOperators

/-- Directory address and the two incident contributions for each bin ordinal. -/
structure PassBins where
  /-- Address of the current total in the shared cache. -/
  addr : ℕ → ℕ
  /-- Contribution to remove from the current total on committing a label. -/
  before : ℕ → ℕ
  /-- Contribution to add after committing the label. -/
  after : ℕ → ℕ

/-- Committing the first bins replaces their old incident contributions by the new ones. -/
def PassBins.image (b : PassBins) (m : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => m
  | i+1 => Function.update (b.image m i) (b.addr i)
      (b.image m i (b.addr i) - b.before i + b.after i)

/-- A bin pass leaves each address outside the visited prefix intact. -/
theorem PassBins.image_off (b : PassBins) (m : ℕ → ℕ) (i a : ℕ)
    (outside : ∀ j < i, a ≠ b.addr j) : b.image m i a = m a := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [PassBins.image, Function.update_of_ne (outside i (Nat.lt_succ_self _))]
    exact ih fun j hj => outside j (Nat.lt_succ_of_lt hj)

/-- On a directory of distinct addresses, every visited cache word has its new total. -/
theorem PassBins.image_at (b : PassBins) (m : ℕ → ℕ) (i j : ℕ) (hj : j < i)
    (distinct : ∀ x < i, ∀ y < i, b.addr x = b.addr y → x = y) :
    b.image m i (b.addr j) = m (b.addr j) - b.before j + b.after j := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases h : j = i
    · subst j
      rw [PassBins.image, Function.update_self, b.image_off m i (b.addr i)]
      intro k hk eq
      have := distinct i (by omega) k (by omega) eq
      omega
    · have ne : b.addr j ≠ b.addr i := fun he => h (distinct j hj i (by omega) he)
      rw [PassBins.image, Function.update_of_ne ne]
      exact ih (by omega) fun x hx y hy => distinct x (by omega) y (by omega)

/-- Sum of cached mean times the trial's new incident contribution on the visited prefix. -/
def PassBins.score (b : PassBins) (m : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, m (b.addr j) * b.after j

/-- One new score term is added by advancing the bin ordinal. -/
theorem PassBins.score_succ (b : PassBins) (m : ℕ → ℕ) (i : ℕ) :
    b.score m (i+1) = b.score m i + m (b.addr i) * b.after i := by
  simp [score, Finset.sum_range_succ]

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchIncidencePowers
section
/-!
# Division of powers by a weighted slice polynomial

For a root `a` of `G t^(r+1) + ∑ fᵢ tⁱ`, reduce the powers of `G a` to
linear combinations of `1,a,…,a^r`. This construction needs neither division
nor an inverse of `G` and consequently commutes with every specialization.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch.Incidence

open MvPolynomial

variable {r : ℕ} {A : Type*} [CommRing A]

/-- Coefficient vector of the scaled remainder of the `j`th power of a root. -/
noncomputable def rootPowerRow (f : Fin (r+1) → A) (G : A) : ℕ → Fin (r+1) → A
  | 0 => Fin.cons 1 (fun _ => 0)
  | j+1 => fun i =>
    Fin.cons (α := fun _ => A) 0 (fun k => G * rootPowerRow f G j k.castSucc) i -
      rootPowerRow f G j (Fin.last r) * f i

/-- Evaluation of one reduced power at a root. -/
theorem sum_rootPowerRow (f : Fin (r+1) → A) (G a : A)
    (ha : G * a^(r+1) + ∑ i, f i * a^i.val = 0) (j : ℕ) :
    ∑ i, rootPowerRow f G j i * a^i.val = (G*a)^j := by
  induction j with
  | zero => simp [rootPowerRow, Fin.sum_univ_succ]
  | succ j ih =>
    let v := rootPowerRow f G j
    have hs : (∑ i : Fin (r+1), (Fin.cons (α := fun _ => A) 0 (fun k => G * v k.castSucc) i) * a^i.val) =
        (G*a) * ∑ k : Fin r, v k.castSucc * a^k.val := by
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.cons_zero, zero_mul, zero_add, Fin.cons_succ, Fin.val_succ, pow_succ]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [rootPowerRow, sub_mul, Finset.sum_sub_distrib]
    change _ - ∑ i, v (Fin.last r) * f i * a^i.val = _
    rw [hs]
    have hl : ∑ i, v (Fin.last r) * f i * a^i.val = v (Fin.last r) * ∑ i, f i * a^i.val := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_assoc ..
    rw [hl, eq_neg_of_add_eq_zero_left ((add_comm ..).trans ha), mul_neg, sub_neg_eq_add]
    rw [pow_succ' (G*a), ← ih, Fin.sum_univ_castSucc]
    change _ = G*a * ((∑ k : Fin r, v k.castSucc * a^k.val) + v (Fin.last r)*a^r)
    ring

/-- Remainder coefficients commute with specialization of the input coefficients. -/
theorem map_rootPowerRow {S : Type*} [CommRing S] (g : A →+* S)
    (f : Fin (r+1) → A) (G : A) (j : ℕ) (i : Fin (r+1)) :
    g (rootPowerRow f G j i) = rootPowerRow (g ∘ f) (g G) j i := by
  induction j generalizing i with
  | zero => exact Fin.cases (by simp [rootPowerRow]) (fun k => by simp [rootPowerRow]) i
  | succ j ih =>
    refine Fin.cases ?_ (fun k => ?_) i <;> simp [rootPowerRow, ih]

/-- A `j`th remainder coefficient has total degree at most `j*d` when
each input coefficient has degree at most `d`. -/
theorem degree_rootPowerRow {σ K : Type*} [Field K] (f : Fin (r+1) → MvPolynomial σ K)
    (G : MvPolynomial σ K) (d : ℕ) (hf : ∀ i, (f i).totalDegree ≤ d) (hG : G.totalDegree ≤ d)
    (j : ℕ) (i : Fin (r+1)) : (rootPowerRow f G j i).totalDegree ≤ j*d := by
  induction j generalizing i with
  | zero => exact Fin.cases (by simp [rootPowerRow]) (fun k => by simp [rootPowerRow]) i
  | succ j ih =>
    rw [rootPowerRow, Nat.succ_mul]
    apply (totalDegree_sub ..).trans (max_le ?_ ?_)
    · refine Fin.cases (by simp) (fun k => ?_) i
      simpa only [Fin.cons_succ, Nat.add_comm (j*d) d] using
        (totalDegree_mul G _).trans (Nat.add_le_add hG (ih k.castSucc))
    · exact (totalDegree_mul ..).trans (Nat.add_le_add (ih _) (hf _))

end Branch.Incidence

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchIncidenceProducts
section
/-!
# Remainder coefficients for a tuple of roots

Multiply the reductions of the individual root powers, padding every one
to the same denominator exponent. This leaves one coefficient for each
tuple of remainder indices and works at all points of the graph stratum.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch.Incidence

open MvPolynomial

variable {h r k : ℕ} {A : Type*} [CommRing A]

/-- A slot of the power reduction of a monomial on `h` roots and one
additional coordinate `w`. Coordinate zero is the exponent of `w`. -/
noncomputable def monomialSlot (w G : A) (f : Fin (r+1) → A) (u : Fin (h+1) → Fin (k+1))
    (l : Fin h → Fin (r+1)) : A :=
  w^(u 0).val * ∏ i, G^(k-(u i.succ).val) * rootPowerRow f G (u i.succ).val (l i)

/-- These coefficient slots commute with every specialization. -/
theorem map_monomialSlot {S : Type*} [CommRing S] (g : A →+* S) (w G : A)
    (f : Fin (r+1) → A) (u : Fin (h+1) → Fin (k+1)) (l : Fin h → Fin (r+1)) :
    g (monomialSlot w G f u l) = monomialSlot (g w) (g G) (g ∘ f) u l := by
  simp [monomialSlot, map_rootPowerRow]

/-- The sum of all evaluated slots is the original monomial multiplied by
one common power `G^(h*k)`, independent of the monomial exponents. -/
theorem sum_monomialSlot (w G : A) (f : Fin (r+1) → A) (u : Fin (h+1) → Fin (k+1))
    (a : Fin h → A) (ha : ∀ i, G * (a i)^(r+1) + ∑ l, f l * (a i)^l.val = 0) :
    (∑ l : Fin h → Fin (r+1), monomialSlot w G f u l * ∏ i, (a i)^(l i).val) =
      G^(h*k) * ∏ j, (Fin.cons (α := fun _ => A) w a j)^(u j).val := by
  have hsingle (i : Fin h) :
      (∑ l, (G^(k-(u i.succ).val) * rootPowerRow f G (u i.succ).val l) * (a i)^l.val) =
        G^k * (a i)^(u i.succ).val := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [sum_rootPowerRow f G (a i) (ha i), mul_pow, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel (Nat.le_of_lt_succ (u i.succ).isLt)]
  let t (i : Fin h) (l : Fin (r+1)) := G^(k-(u i.succ).val) * rootPowerRow f G (u i.succ).val l * (a i)^l.val
  have hs (l : Fin h → Fin (r+1)) : monomialSlot w G f u l * ∏ i, (a i)^(l i).val =
      w^(u 0).val * ∏ i, t i (l i) := by
    rw [monomialSlot, mul_assoc, ← Finset.prod_mul_distrib]
  simp only [hs, ← Finset.mul_sum, ← Fintype.prod_sum]
  change w^(u 0).val * (∏ i, ∑ l, t i l) = _
  have ht (i : Fin h) : ∑ l, t i l = G^k * (a i)^(u i.succ).val := hsingle i
  simp only [ht, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [← pow_mul, Nat.mul_comm k h]
  ac_rfl

/-- If the defining graph functions are affine-linear, every coefficient slot
has total degree at most `(h+1)*k` in graph coordinates. -/
theorem degree_monomialSlot {I K : Type*} [Field K] (w G : MvPolynomial I K)
    (f : Fin (r+1) → MvPolynomial I K) (hw : w.totalDegree ≤ 1) (hG : G.totalDegree ≤ 1)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (u : Fin (h+1) → Fin (k+1)) (l : Fin h → Fin (r+1)) :
    (monomialSlot w G f u l).totalDegree ≤ (h+1)*k := by
  have hp (p : MvPolynomial I K) (b : ℕ) (hp : p.totalDegree ≤ 1) : (p^b).totalDegree ≤ b := by
    exact (totalDegree_pow p b).trans (by simpa using Nat.mul_le_mul_left b hp)
  have hterm (i : Fin h) :
      (G^(k-(u i.succ).val) * rootPowerRow f G (u i.succ).val (l i)).totalDegree ≤ k := by
    have he := (totalDegree_mul ..).trans (Nat.add_le_add (hp G (k-(u i.succ).val) hG)
      (degree_rootPowerRow f G 1 hf hG (u i.succ).val (l i)))
    simpa [Nat.sub_add_cancel (Nat.le_of_lt_succ (u i.succ).isLt)] using he
  have hprod : (∏ i, G^(k-(u i.succ).val) * rootPowerRow f G (u i.succ).val (l i)).totalDegree ≤ ∑ _ : Fin h, k := (totalDegree_finsetProd ..).trans (Finset.sum_le_sum fun i _ => hterm i)
  have he := (totalDegree_mul ..).trans (Nat.add_le_add ((hp _ _ hw).trans (Nat.le_of_lt_succ (u 0).isLt)) hprod)
  simpa [monomialSlot, Nat.succ_mul, Nat.add_comm] using he

end Branch.Incidence

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchSlice
section
/-! # The weighted slices of Proposition 9.2

The coefficient of the digit exponent records an original output equation, and the
higher powers record the affine hyperplanes. The dense output coordinates need not be
supplied to the evaluator: one evaluation of the table and one stored offset suffice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Finset

/-- Exponent of the output coordinate with multiindex `ν` in base `b`. -/
def digitExponent {k : ℕ} (b : ℕ) (ν : Fin k → ℕ) : ℕ := Nat.ofDigits b (List.ofFn ν)

/-- The digit encoding is the exponent produced by Kronecker substitution. -/
theorem digitExponent_eq_sum {k b : ℕ} (ν : Fin k → ℕ) :
    digitExponent b ν = ∑ i, b ^ i.val * ν i := by
  induction k with
  | zero => simp [digitExponent]
  | succ k ih =>
    rw [digitExponent, List.ofFn_succ, Nat.ofDigits_cons, Fin.sum_univ_succ]
    rw [← digitExponent, ih, Finset.mul_sum]
    simp [pow_succ', mul_assoc]

/-- Each digit string of length `k` gives an exponent below `b^k`. -/
theorem digitExponent_lt {k b : ℕ} (hb : 1 < b) {ν : Fin k → ℕ} (hν : ∀ i, ν i < b) :
    digitExponent b ν < b ^ k := by
  have hd : ∀ v ∈ List.ofFn ν, v < b := by simpa using hν
  simpa [digitExponent] using Nat.ofDigits_lt_base_pow_length hb hd

/-- Distinct bounded multiindices have distinct slice exponents, also with leading zero digits. -/
theorem digitExponent_inj {k b : ℕ} (hb : 1 < b) {ν μ : Fin k → ℕ}
    (hν : ∀ i, ν i < b) (hμ : ∀ i, μ i < b) (he : digitExponent b ν = digitExponent b μ) :
    ν = μ :=
  List.ofFn_inj.mp <| Nat.ofDigits_inj_of_len_eq hb (by simp)
    (by simpa using hν) (by simpa using hμ) he

/-- One-variable slice through the output residuals `p` and affine constraints `ℓ`. -/
noncomputable def slicePolynomial {R : Type*} [CommRing R] {k s : ℕ} (b : ℕ)
    (p : MvPolynomial (Fin k) R) (ℓ : Fin s → R) : Polynomial R :=
  (∑ ν ∈ p.support, Polynomial.monomial (digitExponent b ν) (p.coeff ν)) +
    ∑ j, Polynomial.monomial (b ^ k + (j.val + 1)) (ℓ j)

private theorem support_lt {R : Type*} [CommRing R] {k b : ℕ}
    {p : MvPolynomial (Fin k) R} (hd : p.totalDegree < b) {ν : Fin k →₀ ℕ}
    (hν : ν ∈ p.support) (i : Fin k) : ν i < b :=
  ((MvPolynomial.monomial_le_degreeOf i hν).trans (MvPolynomial.degreeOf_le_totalDegree p i)).trans_lt hd

/-- Reading the coefficient at a bounded output exponent recovers the output equation. -/
theorem coeff_slice_output {R : Type*} [CommRing R] {k s b : ℕ} (hb : 1 < b)
    (p : MvPolynomial (Fin k) R) (hd : p.totalDegree < b) (ℓ : Fin s → R)
    {ν : Fin k →₀ ℕ} (hν : ν ∈ p.support) :
    (slicePolynomial b p ℓ).coeff (digitExponent b ν) = p.coeff ν := by
  classical
  simp only [slicePolynomial, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial]
  have h₁ : ∀ j : Fin s, b ^ k + (j.val + 1) ≠ digitExponent b ν := by
    have := digitExponent_lt hb (support_lt hd hν)
    omega
  simp only [ite_eq_right (h₁ _), sum_const_zero, add_zero]
  rw [Finset.sum_eq_single_of_mem ν hν]
  · simp
  · intro μ hμ hne
    exact ite_eq_right (fun he ↦ hne (DFunLike.coe_injective
      (digitExponent_inj hb (support_lt hd hμ) (support_lt hd hν) he)))

/-- The disjoint high exponents recover each original affine constraint. -/
theorem coeff_slice_hyperplane {R : Type*} [CommRing R] {k s b : ℕ} (hb : 1 < b)
    (p : MvPolynomial (Fin k) R) (hd : p.totalDegree < b) (ℓ : Fin s → R) (j : Fin s) :
    (slicePolynomial b p ℓ).coeff (b ^ k + (j.val + 1)) = ℓ j := by
  classical
  simp only [slicePolynomial, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial]
  have hzero : ∀ ν ∈ p.support, digitExponent b ν ≠ b ^ k + (j.val + 1) := by
    intro ν hν
    have := digitExponent_lt hb (support_lt hd hν)
    omega
  rw [Finset.sum_eq_zero (fun ν hν ↦ ite_eq_right (hzero ν hν)), zero_add]
  simp [← Fin.ext_iff]

/-- Nonzero original equations at a point give a nonzero exclusion polynomial in the slice scalar. -/
theorem slicePolynomial_ne_zero {R : Type*} [CommRing R] {k s b : ℕ} (hb : 1 < b)
    (p : MvPolynomial (Fin k) R) (hd : p.totalDegree < b) (ℓ : Fin s → R)
    (hne : p ≠ 0 ∨ ∃ j, ℓ j ≠ 0) : slicePolynomial b p ℓ ≠ 0 := by
  intro he
  rcases hne with hp | ⟨j, hj⟩
  · obtain ⟨ν, hν⟩ := MvPolynomial.support_nonempty.mpr hp
    have h := coeff_slice_output hb p hd ℓ hν
    rw [he, Polynomial.coeff_zero] at h
    exact (MvPolynomial.mem_support_iff.mp hν) h.symm
  · have h := coeff_slice_hyperplane hb p hd ℓ j
    rw [he, Polynomial.coeff_zero] at h
    exact hj h.symm

/-- The univariate bad-locus polynomial has degree at most `b^k+s`. -/
theorem natDegree_slicePolynomial_le {R : Type*} [CommRing R] {k s b : ℕ} (hb : 1 < b)
    (p : MvPolynomial (Fin k) R) (hd : p.totalDegree < b) (ℓ : Fin s → R) :
    (slicePolynomial b p ℓ).natDegree ≤ b ^ k + s := by
  apply (Polynomial.natDegree_add_le ..).trans (max_le ?_ ?_)
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro ν hν
    exact (Polynomial.natDegree_monomial_le _).trans <|
      (digitExponent_lt hb (support_lt hd hν)).le.trans (Nat.le_add_right ..)
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.add_le_add_left j.isLt _)

/-- The weighted coordinate sum is one evaluation of the multivariate polynomial. -/
theorem eval_at_digit_powers {R : Type*} [CommRing R] {k : ℕ} (b : ℕ)
    (a : R) (p : MvPolynomial (Fin k) R) :
    MvPolynomial.eval (fun i : Fin k ↦ a ^ (b ^ i.val)) p =
      ∑ ν ∈ p.support, p.coeff ν * a ^ digitExponent b ν := by
  rw [MvPolynomial.eval_eq']
  simp only [digitExponent_eq_sum, ← pow_mul, prod_pow_eq_pow_sum]

/-- Using one offset in the advice, the weighted output residuals are evaluated by a single
homogeneous-table evaluation, plus the affine corrections. -/
theorem eval_slice_with_offset {R : Type*} [CommRing R] {k s : ℕ} (b : ℕ) (a : R)
    (table prescribed : MvPolynomial (Fin k) R) (ℓ : Fin s → R) :
    (slicePolynomial b (table - prescribed) ℓ).eval a =
      MvPolynomial.eval (fun i : Fin k ↦ a ^ (b ^ i.val)) table -
      MvPolynomial.eval (fun i : Fin k ↦ a ^ (b ^ i.val)) prescribed +
      ∑ j, ℓ j * a ^ (b ^ k + (j.val + 1)) := by
  rw [slicePolynomial, Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial]
  rw [← eval_at_digit_powers, map_sub]

/-- For the manuscript's `2n` variables, every exponent below `B` fits in `2n²` bits. -/
theorem size_exponent_le {n e : ℕ} (he : e < (n + 1) ^ (2 * n)) :
    e.size ≤ 2 * n * n := by
  rw [Nat.size_le]
  apply he.trans_le
  calc
    _ ≤ (2 ^ n) ^ (2 * n) := Nat.pow_le_pow_left n.lt_two_pow_self _
    _ = _ := by rw [← pow_mul, mul_comm n (2 * n)]

end Branch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchFiberSlices
section
/-! # Dimension descent by weighted slices

For a positive-dimensional component, the weighted polynomial in the scalar is nonzero
modulo its prime ideal if one of the original coefficients survives. This gives a
cardinality estimate on the scalars that fail to cut that component. Each cut raises
the minimum height of the remaining nonmaximal components by one.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Finset Polynomial

variable {E R : Type*} [Field E] [Fintype E] [CommRing R] [Algebra E R]

/-- At most `deg p` scalars from the advice field land in a given prime component when
some coefficient of `p` is outside that prime. -/
theorem card_bad_slice_scalars (p : Polynomial R) (P : Ideal R) [P.IsPrime]
    (hne : ∃ n, p.coeff n ∉ P) :
    ({a : E | p.eval (algebraMap E R a) ∈ P} : Set E).ncard ≤ p.natDegree := by
  classical
  let S := univ.filter fun a : E ↦ p.eval (algebraMap E R a) ∈ P
  let φ := (Ideal.Quotient.mk P).comp (algebraMap E R)
  let T := S.map ⟨φ, φ.injective⟩
  let q := p.map (Ideal.Quotient.mk P)
  have hq : q ≠ 0 := by
    obtain ⟨i, hi⟩ := hne
    intro eq
    apply hi
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa [q] using (congrArg (fun z : Polynomial (R ⧸ P) ↦ z.coeff i) eq)
  have hsub : T.val ⊆ q.roots := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_map.mp (show x ∈ T from hx)
    have hp := (mem_filter.mp ha).2
    apply (Polynomial.mem_roots hq).mpr
    change (p.map (Ideal.Quotient.mk P)).eval ((Ideal.Quotient.mk P) (algebraMap E R a)) = 0
    rw [Polynomial.eval_map_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact hp
  have hcard : S.card ≤ q.natDegree := by
    simpa [T] using Polynomial.card_le_degree_of_subset_roots hsub
  have hset : {a : E | p.eval (algebraMap E R a) ∈ P} = ↑S := by ext; simp [S]
  rw [hset, Set.ncard_coe_finset]
  exact hcard.trans Polynomial.natDegree_map_le

/-- The equations retained after choosing a list of slice scalars. -/
noncomputable def sliceIdeal (p : Polynomial R) : List E → Ideal R
  | [] => ⊥
  | a :: l => sliceIdeal p l ⊔ Ideal.span {p.eval (algebraMap E R a)}

omit [Fintype E] in
/-- Every original fiber point is retained at every stage. -/
theorem sliceIdeal_le_of_coeff_mem (p : Polynomial R) (P : Ideal R)
    (hp : ∀ n, p.coeff n ∈ P) (l : List E) : sliceIdeal p l ≤ P := by
  induction l with
  | nil => exact bot_le
  | cons a l ih =>
    refine sup_le ih (P.span_singleton_le_iff_mem.mpr ?_)
    have hz : p.map (Ideal.Quotient.mk P) = 0 := by
      ext n
      simpa using Ideal.Quotient.eq_zero_iff_mem.mpr (hp n)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← Polynomial.eval_map_apply, hz, Polynomial.eval_zero]

private theorem exists_good_cut [IsNoetherianRing R] (p : Polynomial R) (I : Ideal R)
    (hbase : ∀ P : Ideal R, P.IsPrime → (∀ n, p.coeff n ∈ P) → P.IsMaximal)
    (hsize : I.minimalPrimes.ncard * p.natDegree < Fintype.card E) :
    ∃ a : E, ∀ P ∈ I.minimalPrimes, ¬ P.IsMaximal → p.eval (algebraMap E R a) ∉ P := by
  classical
  let comps := (I.finite_minimalPrimes_of_isNoetherianRing R).toFinset.filter fun P ↦ ¬P.IsMaximal
  let bad (P : Ideal R) := univ.filter fun a : E ↦ p.eval (algebraMap E R a) ∈ P
  have hcomp : comps.card ≤ I.minimalPrimes.ncard := by
    change (Finset.filter _ _).card ≤ _
    exact (Finset.card_filter_le ..).trans (Set.ncard_eq_toFinset_card _ _).symm.le
  have hone (P : Ideal R) (hP : P ∈ comps) : (bad P).card ≤ p.natDegree := by
    have hs : P ∈ I.minimalPrimes ∧ ¬P.IsMaximal := by simpa [comps] using hP
    let := hs.1.isPrime
    have hne : ∃ n, p.coeff n ∉ P := by
      by_contra! hall
      exact hs.2 (hbase P hs.1.isPrime hall)
    have heq : {a : E | p.eval (algebraMap E R a) ∈ P} = ↑(bad P) := by ext; simp [bad]
    simpa only [heq, Set.ncard_coe_finset] using card_bad_slice_scalars (E := E) p P hne
  have hcard : (comps.biUnion bad).card < Fintype.card E := by
    apply lt_of_le_of_lt (card_biUnion_le ..) _
    apply lt_of_le_of_lt (sum_le_sum hone) _
    simpa [Nat.mul_comm] using (Nat.mul_le_mul_right p.natDegree hcomp).trans_lt hsize
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (t := Finset.univ) (by simpa using hcard)
  refine ⟨a, fun P hP hnm hin ↦ ha (mem_biUnion.mpr ⟨P, ?_, ?_⟩)⟩ <;>
    simp [comps, bad, hP, hnm, hin]

/-- Choose `h` slice scalars over the fixed grid. Once the graph chart has dimension `h`,
every prime through the final cut is maximal. The explicit grid test applies only to
partial choices of fewer than `h` scalars. -/
theorem exists_dimension_cut_slices [IsNoetherianRing R] (p : Polynomial R) (h : ℕ)
    (hdim : ringKrullDim R ≤ h)
    (hbase : ∀ P : Ideal R, P.IsPrime → (∀ n, p.coeff n ∈ P) → P.IsMaximal)
    (hgrid : ∀ l : List E, l.length < h →
      (sliceIdeal p l).minimalPrimes.ncard * p.natDegree < Fintype.card E) :
    ∃ l : List E, l.length = h ∧ ∀ P : Ideal R, P.IsPrime → sliceIdeal p l ≤ P → P.IsMaximal := by
  have build (k : ℕ) (hk : k ≤ h) : ∃ l : List E, l.length = k ∧
      ∀ P ∈ (sliceIdeal p l).minimalPrimes, ¬P.IsMaximal → (k : ℕ∞) ≤ P.height := by
    induction k with
    | zero => exact ⟨[], rfl, fun _ _ _ ↦ zero_le⟩
    | succ k ih =>
      obtain ⟨l, hlen, hold⟩ := ih (by omega)
      obtain ⟨a, ha⟩ := exists_good_cut p (sliceIdeal p l) hbase (hgrid l (by omega))
      refine ⟨a :: l, by simp [hlen], fun P hP hnm ↦ ?_⟩
      let := hP.isPrime
      obtain ⟨Q, hQ, hle⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hP.le)
      let := hQ.isPrime
      have hQnm : ¬Q.IsMaximal := fun hmax ↦ hnm ((hmax.eq_of_le hP.isPrime.ne_top hle) ▸ hmax)
      have hlt : Q < P := lt_of_le_of_ne hle (fun heq ↦ ha Q hQ hQnm (heq ▸
        hP.le (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))))
      exact (add_le_add_left (hold Q hQ hQnm) 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hlt)
  obtain ⟨l, hl, hs⟩ := build h le_rfl
  refine ⟨l, hl, fun P hP hle ↦ ?_⟩
  let := hP
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le hle
  by_contra hnm
  let := hQ.isPrime
  have hQnm : ¬Q.IsMaximal := fun hmax ↦ hnm ((hmax.eq_of_le hP.ne_top hQP) ▸ hmax)
  obtain ⟨M, hM, hPM⟩ := P.exists_le_maximal hP.ne_top
  let := hM
  have hlt : P < M := lt_of_le_of_ne hPM (fun e ↦ hnm (e ▸ hM))
  have hlo : (h : ℕ∞) + 1 ≤ M.height :=
    (add_le_add_left ((hs Q hQ hQnm).trans (Ideal.height_mono hQP)) 1).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime hlt)
  have hhi : M.height ≤ (h : ℕ∞) := WithBot.coe_le_coe.mp (M.height_le_ringKrullDim_of_isPrime.trans hdim)
  exact (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self h)).not_ge (hlo.trans hhi)

end Branch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchFiberLocus
section
/-! # Prime components of an isolated fiber

In the coordinate ring of an affine chart, the full list of output residuals and
hyperplanes has finite common zero locus. Consequently every prime containing
these residuals is maximal, which is the base-locus condition for the weighted cuts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {K σ A : Type*} [Field K] [IsAlgClosed K] [Finite σ] [CommRing A]

/-- A prime ideal of a polynomial ring over an algebraically closed field with finite
geometric zero set is a closed point. -/
theorem prime_isMaximal_of_finite_locus (P : Ideal (MvPolynomial σ K)) [hP : P.IsPrime]
    (hf : (zeroLocus K P).Finite) : P.IsMaximal := by
  classical
  let points := hf.toFinset
  let m (x : σ → K) := vanishingIdeal K {x}
  have hle : points.inf m ≤ P := by
    intro g hg
    rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := K) P]
    intro x hx
    have hx' : x ∈ points := hf.mem_toFinset.mpr hx
    exact (Finset.inf_le (f := m) hx' hg) x rfl
  obtain ⟨x, _, hx⟩ := hP.inf_le'.mp hle
  have hm : (m x).IsMaximal := inferInstanceAs (vanishingIdeal K {x}).IsMaximal
  exact (hm.eq_of_le hP.ne_top hx) ▸ hm

/-- A finite full-coefficient locus in an affine presentation gives precisely the prime
condition needed for slice descent. The ring presentation need only be surjective. -/
theorem prime_isMaximal_of_finite_coeff_locus (π : MvPolynomial σ K →+* A)
    (hπ : Function.Surjective π) (p : Polynomial A)
    (hf : (zeroLocus K ((Ideal.span (Set.range p.coeff)).comap π)).Finite)
    (P : Ideal A) (hP : P.IsPrime) (hp : ∀ n, p.coeff n ∈ P) : P.IsMaximal := by
  let := hP
  have hinc : Ideal.span (Set.range p.coeff) ≤ P := Ideal.span_le.mpr (Set.range_subset_iff.mpr hp)
  let := prime_isMaximal_of_finite_locus (P.comap π) (hf.subset
    (zeroLocus_anti_mono (Ideal.comap_mono hinc)))
  have hm : ((P.comap π).map π).IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le hπ
    (fun _ hx ↦ show _ ∈ P from hx ▸ P.zero_mem)
  simpa [Ideal.map_comap_of_surjective π hπ] using hm

end Branch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchPoleBidegree
section
/-! # Separate degree bounds for determinant eliminants

A matrix entry has bounded degree in the slice value and in the parameter, separately.
Swapping the two polynomial variables reduces both determinant estimates to the same
univariate estimate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Polynomial

/-- Swapping the two variables interchanges the two coefficient indices. -/
theorem swap_coeff_coeff {K : Type*} [CommSemiring K] (p : Polynomial (Polynomial K)) (i j : ℕ) :
    ((Bivariate.swap p).coeff i).coeff j = (p.coeff j).coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial m a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simpa [map_add, coeff_add] using congrArg₂ (· + ·) ha hb
    | monomial n a =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hm : m = j <;> by_cases hn : n = i <;> simp [coeff_monomial, hm, hn]

/-- Coefficient degree bounds are outer degree bounds after exchanging the variables. -/
theorem swap_degree_le_iff {K : Type*} [CommSemiring K] (p : Polynomial (Polynomial K)) (d : ℕ) :
    (Bivariate.swap p).natDegree ≤ d ↔ ∀ j, (p.coeff j).natDegree ≤ d := by
  simp only [natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h j i hi
    rw [← swap_coeff_coeff, h i hi, coeff_zero]
  · intro h i hi
    ext j
    rw [swap_coeff_coeff, h j i hi, coeff_zero]

/-- The outer degree of a determinant is bounded by the matrix order times the entry bound. -/
theorem natDegree_det_le {K : Type*} [CommRing K] {r d : ℕ}
    (M : Matrix (Fin r) (Fin r) (Polynomial K)) (h : ∀ i j, (M i j).natDegree ≤ d) :
    M.det.natDegree ≤ r * d := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  apply (Polynomial.natDegree_smul_le _ _).trans
  apply (Polynomial.natDegree_prod_le ..).trans
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ h (σ i) i)

/-- The parameter degrees of the determinant coefficients have the same bound. -/
theorem coeff_natDegree_det_le {K : Type*} [CommRing K] {r d : ℕ}
    (M : Matrix (Fin r) (Fin r) (Polynomial (Polynomial K)))
    (h : ∀ i j k, ((M i j).coeff k).natDegree ≤ d) (k : ℕ) :
    (M.det.coeff k).natDegree ≤ r * d := by
  apply (swap_degree_le_iff _ _).mp _ k
  rw [show Bivariate.swap M.det = (M.map Bivariate.swap).det from
    Bivariate.swap.toRingHom.map_det M]
  apply natDegree_det_le
  exact fun i j ↦ (swap_degree_le_iff _ _).mpr (h i j)

end Branch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchPoleRatio
section
/-! # Equations for the values of a rational function on a finite fiber

To bound poles in §10.2, the elimination pencil for a rational function must discard
all points where the denominator vanishes. The first extra coordinate is its inverse.
The coefficient variable `W` records the value of the function, leaving the parameter
`t` in the ground ring `Polynomial K`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {K E I : Type*} [Field K] [Field E] {h : ℕ}

/-- Insert the inverse coordinate at position zero and view coefficients as constant in W. -/
noncomputable def ratioLift (p : MvPolynomial (Fin h) (Polynomial K)) :
    MvPolynomial (Fin (h+1)) (Polynomial (Polynomial K)) :=
  map Polynomial.C (rename Fin.succ p)

/-- Equations for the graph of `A/B` on the part of the fiber where `B` is nonzero. -/
noncomputable def ratioSystem (g : I → MvPolynomial (Fin h) (Polynomial K))
    (A B : MvPolynomial (Fin h) (Polynomial K)) :
    I ⊕ Bool → MvPolynomial (Fin (h+1)) (Polynomial (Polynomial K))
  | .inl i => ratioLift (g i)
  | .inr false => X 0 * ratioLift B - 1
  | .inr true => C Polynomial.X * ratioLift B - ratioLift A

private theorem eval_ratioLift (φ : Polynomial K →+* E) (w : E) (y : Fin (h+1) → E)
    (p : MvPolynomial (Fin h) (Polynomial K)) :
    eval₂ (Polynomial.eval₂RingHom φ w) y (ratioLift p) = eval₂ φ (y ∘ Fin.succ) p := by
  rw [ratioLift, eval₂_map, Polynomial.eval₂RingHom_comp_C, eval₂_rename]

/-- The graph equations admit exactly the ratios at points where the denominator is nonzero. -/
theorem ratioSystem_solution_iff (φ : Polynomial K →+* E) (w : E)
    (g : I → MvPolynomial (Fin h) (Polynomial K)) (A B : MvPolynomial (Fin h) (Polynomial K)) :
    (∃ y : Fin (h+1) → E, ∀ i, eval₂ (Polynomial.eval₂RingHom φ w) y (ratioSystem g A B i) = 0) ↔
      ∃ x : Fin h → E, (∀ i, eval₂ φ x (g i) = 0) ∧ eval₂ φ x B ≠ 0 ∧
        w = eval₂ φ x A / eval₂ φ x B := by
  constructor
  · rintro ⟨y, hy⟩
    let x := y ∘ Fin.succ
    have hi : y 0 * eval₂ φ x B = 1 := by
      simpa [x, ratioSystem, eval₂_sub, eval₂_mul, eval_ratioLift, sub_eq_zero] using hy (.inr false)
    have hb : eval₂ φ x B ≠ 0 := fun hz => by simp [hz] at hi
    refine ⟨x, fun i => ?_, hb, (eq_div_iff hb).2 ?_⟩
    · simpa [x, ratioSystem, eval_ratioLift] using hy (.inl i)
    · simpa [x, ratioSystem, eval₂_sub, eval₂_mul, eval_ratioLift, sub_eq_zero] using hy (.inr true)
  · rintro ⟨x, hg, hb, rfl⟩
    let y := Fin.cons (α := fun _ => E) (eval₂ φ x B)⁻¹ x
    have hxy : y ∘ Fin.succ = x := by ext i; simp [y]
    refine ⟨y, fun i => ?_⟩
    rcases i with i | ( _ | _ )
    · simpa [ratioSystem, eval_ratioLift, hxy] using hg i
    · simp [ratioSystem, eval₂_sub, eval₂_mul, eval_ratioLift, hxy, y, hb]
    · simp [ratioSystem, eval₂_sub, eval₂_mul, eval_ratioLift, hxy, hb]

/-- Only finiteness of the locus where the denominator is nonzero is needed to
control the value image. -/
theorem finite_ratioSystem_parameters_of_domain (φ : Polynomial K →+* E)
    (g : I → MvPolynomial (Fin h) (Polynomial K)) (A B : MvPolynomial (Fin h) (Polynomial K))
    (hfin : {x : Fin h → E | (∀ i, eval₂ φ x (g i) = 0) ∧ eval₂ φ x B ≠ 0}.Finite) :
    {w : E | ∃ y : Fin (h+1) → E, ∀ i,
      eval₂ (Polynomial.eval₂RingHom φ w) y (ratioSystem g A B i) = 0}.Finite := by
  apply (hfin.image (fun x => eval₂ φ x A / eval₂ φ x B)).subset
  intro w hw
  obtain ⟨x, hx, hB, rfl⟩ := (ratioSystem_solution_iff φ w g A B).mp hw
  exact ⟨x, ⟨hx, hB⟩, rfl⟩

/-- A finite geometric fiber gives finitely many values of the ratio. The denominator
need only be nonzero at the selected point. -/
theorem finite_ratioSystem_parameters (φ : Polynomial K →+* E)
    (g : I → MvPolynomial (Fin h) (Polynomial K)) (A B : MvPolynomial (Fin h) (Polynomial K))
    (hfin : {x : Fin h → E | ∀ i, eval₂ φ x (g i) = 0}.Finite) :
    {w : E | ∃ y : Fin (h+1) → E, ∀ i,
      eval₂ (Polynomial.eval₂RingHom φ w) y (ratioSystem g A B i) = 0}.Finite := by
  exact finite_ratioSystem_parameters_of_domain φ g A B (hfin.subset fun _ h => h.1)

private theorem degree_ratioLift (p : MvPolynomial (Fin h) (Polynomial K)) :
    (ratioLift p).totalDegree ≤ p.totalDegree := by
  refine le_trans ?_ (totalDegree_rename_le Fin.succ p)
  apply Finset.sup_le
  intro m hm
  apply le_totalDegree
  exact support_map_subset Polynomial.C _ hm

/-- Total degree in the fiber coordinates and the inverse coordinate. -/
theorem ratioSystem_totalDegree_le {d : ℕ} (g : I → MvPolynomial (Fin h) (Polynomial K))
    (A B : MvPolynomial (Fin h) (Polynomial K)) (hg : ∀ i, (g i).totalDegree ≤ d)
    (hA : A.totalDegree ≤ d) (hB : B.totalDegree ≤ d) (i : I ⊕ Bool) :
    (ratioSystem g A B i).totalDegree ≤ d+1 := by
  rcases i with i | ( _ | _ )
  · exact (degree_ratioLift _).trans ((hg i).trans (Nat.le_succ d))
  · apply (totalDegree_sub ..).trans (max_le ?_ ?_)
    · apply (totalDegree_mul ..).trans
      rw [totalDegree_X, Nat.add_comm]
      exact Nat.add_le_add_right ((degree_ratioLift _).trans hB) _
    · simp
  · apply (totalDegree_sub ..).trans (max_le ?_ ?_)
    · apply (totalDegree_mul ..).trans
      rw [totalDegree_C, zero_add]
      exact (degree_ratioLift _).trans (hB.trans (Nat.le_succ d))
    · exact (degree_ratioLift _).trans (hA.trans (Nat.le_succ d))

private theorem coeff_ratioLift (p : MvPolynomial (Fin h) (Polynomial K))
    (m : Fin (h+1) →₀ ℕ) :
    (ratioLift p).coeff m = Polynomial.C ((rename Fin.succ p).coeff m) := by
  rw [ratioLift, coeff_map]

private theorem tdegree_renamed {e : ℕ} (p : MvPolynomial (Fin h) (Polynomial K))
    (hp : ∀ m, (p.coeff m).natDegree ≤ e) (m : Fin (h+1) →₀ ℕ) :
    ((rename Fin.succ p).coeff m).natDegree ≤ e := by
  by_cases hz : (rename Fin.succ p).coeff m = 0
  · simp [hz]
  obtain ⟨u, rfl, _⟩ := coeff_rename_ne_zero Fin.succ p m hz
  rw [coeff_rename_mapDomain _ (Fin.succ_injective h)]
  exact hp u

/-- Every coefficient of the graph equations is at most linear in the value parameter W. -/
theorem ratioSystem_Wdegree_le (g : I → MvPolynomial (Fin h) (Polynomial K))
    (A B : MvPolynomial (Fin h) (Polynomial K)) (i : I ⊕ Bool) (m : Fin (h+1) →₀ ℕ) :
    ((ratioSystem g A B i).coeff m).natDegree ≤ 1 := by
  classical
  rcases i with i | ( _ | _ )
  · simp [ratioSystem, coeff_ratioLift]
  · rw [ratioSystem, coeff_sub, coeff_X_mul', coeff_one]
    apply (Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)
    · split <;> simp [coeff_ratioLift]
    · split <;> simp
  · rw [ratioSystem, coeff_sub, coeff_C_mul, coeff_ratioLift, coeff_ratioLift]
    apply (Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_mul_le ..).trans (by simp)
    · simp

/-- Every t-coefficient retains the original t-degree bound, also after introducing W. -/
theorem ratioSystem_tdegree_le {e : ℕ} (g : I → MvPolynomial (Fin h) (Polynomial K))
    (A B : MvPolynomial (Fin h) (Polynomial K)) (hg : ∀ i m, ((g i).coeff m).natDegree ≤ e)
    (hA : ∀ m, (A.coeff m).natDegree ≤ e) (hB : ∀ m, (B.coeff m).natDegree ≤ e)
    (i : I ⊕ Bool) (m : Fin (h+1) →₀ ℕ) (j : ℕ) :
    (((ratioSystem g A B i).coeff m).coeff j).natDegree ≤ e := by
  classical
  rcases i with i | ( _ | _ )
  · rw [ratioSystem, coeff_ratioLift, Polynomial.coeff_C]
    split
    · exact tdegree_renamed _ (hg i) _
    · simp
  · rw [ratioSystem, coeff_sub, Polynomial.coeff_sub, coeff_X_mul', coeff_one]
    apply (Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)
    · split
      · rw [coeff_ratioLift, Polynomial.coeff_C]
        split
        · exact tdegree_renamed _ hB _
        · simp
      · simp
    · split
      · rw [Polynomial.coeff_one]
        split <;> simp
      · simp
  · rw [ratioSystem, coeff_sub, Polynomial.coeff_sub, coeff_C_mul, coeff_ratioLift, coeff_ratioLift,
      mul_comm Polynomial.X, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    apply (Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)
    · split
      · exact tdegree_renamed _ hB _
      · simp
    · split
      · exact tdegree_renamed _ hA _
      · simp

end Branch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueJetRing
section
/-! # Truncated parameter coordinates

The quotient by the (d+1)-st powers of the individual variables has a well-defined
coefficient of the top monomial, whose exponents all equal d. Its positive-degree
ideal annihilates that monomial. These facts also hold over rings with nilpotents.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue.JetRing

open MvPolynomial
open scoped Classical

variable (ι B : Type*) [CommRing B] (d : ℕ)

/-- The ideal truncating every individual coordinate after degree d. -/
noncomputable def truncIdeal : Ideal (MvPolynomial ι B) :=
  Ideal.span (Set.range fun i : ι => (X i : MvPolynomial ι B) ^ (d + 1))

/-- The ring of multivariate jets of degree at most d in each coordinate. -/
abbrev Carrier := MvPolynomial ι B ⧸ truncIdeal ι B d

variable {ι B}

/-- The class of a polynomial in the jet ring. -/
noncomputable abbrev mk := Ideal.Quotient.mk (truncIdeal ι B d)

/-- A nilpotent coordinate of the jet ring. -/
noncomputable def coord (i : ι) : Carrier ι B d := mk d (X i)

/-- The defining nilpotence relation. -/
theorem coord_pow (i : ι) : (coord d i : Carrier ι B d) ^ (d+1) = 0 := by
  rw [coord, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨i, rfl⟩

/-- A polynomial represents zero exactly when every monomial has an exponent
strictly greater than d. -/
theorem mem_truncIdeal (f : MvPolynomial ι B) :
    f ∈ truncIdeal ι B d ↔ ∀ m ∈ f.support, ∃ i, d < m i := by
  have h := @mem_ideal_span_monomial_image ι B _ f (Set.range fun i : ι => Finsupp.single i (d+1))
  have hs : ((fun m : ι →₀ ℕ => monomial m (1 : B)) ''
      Set.range (fun i : ι => Finsupp.single i (d+1))) =
      Set.range (fun i : ι => (X i : MvPolynomial ι B) ^ (d+1)) := by
    ext a
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, X_pow_eq_monomial⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, X_pow_eq_monomial.symm⟩
  rw [hs] at h
  rw [truncIdeal, h]
  simp only [Set.mem_range, exists_exists_eq_and, Finsupp.single_le_iff, Nat.succ_le_iff]

variable [Fintype ι]

/-- Coefficient of the top box monomial, descending from the polynomial ring. -/
noncomputable def top : Carrier ι B d →ₗ[B] B :=
  ((truncIdeal ι B d).restrictScalars B).liftQ
    (lcoeff B (Finsupp.equivFunOnFinite.symm fun _ : ι => d)) fun f hf => by
      change f.coeff _ = 0
      by_contra hn
      obtain ⟨i, hi⟩ := (mem_truncIdeal d f).mp hf _ (mem_support_iff.mpr hn)
      exact lt_irrefl d hi

/-- Coefficient on polynomial representatives. -/
theorem top_mk (f : MvPolynomial ι B) :
    top d (mk d f) = f.coeff (Finsupp.equivFunOnFinite.symm fun _ : ι => d) := rfl

private theorem prod_coord_eq_monomial (b : ι → ℕ) :
    (∏ i, coord d i ^ b i : Carrier ι B d) =
      mk d (monomial (Finsupp.equivFunOnFinite.symm b) 1) := by
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_pow]
  rfl

/-- The value of the top coefficient functional on every coordinate monomial. -/
theorem top_monomial (b : ι → ℕ) :
    top d (∏ i, coord d i ^ b i : Carrier ι B d) = if b = (fun _ => d) then 1 else 0 := by
  rw [prod_coord_eq_monomial, top_mk, coeff_monomial]
  simp

/-- Every polynomial with only terms of degree greater than the top degree is zero in the jet ring. -/
theorem high_degree_vanish {f : MvPolynomial ι B}
    (hf : f ∈ idealOfVars ι B ^ (Fintype.card ι * d + 1)) : mk d f = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_truncIdeal]
  intro m hm
  by_contra! h
  have hl := (mem_pow_idealOfVars_iff _ f).mp hf m hm
  rw [Finsupp.degree_eq_sum] at hl
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hu
  exact (Nat.not_succ_le_self _) (hl.trans (by simpa using hu))

/-- The top monomial in the jet ring. -/
noncomputable def socle : Carrier ι B d := ∏ i, coord d i ^ d

private theorem socle_rep_mem :
    (∏ i : ι, (X i : MvPolynomial ι B) ^ d) ∈ idealOfVars ι B ^ (Fintype.card ι * d) := by
  rw [prod_X_pow]
  by_cases h : (1 : B) = 0
  · simp [h]
  rw [monomial_mem_pow_idealOfVars_iff _ _ h, Finsupp.degree_eq_sum]
  simp

/-- Only the constant term of a polynomial survives multiplication by the socle. -/
theorem mul_socle (f : MvPolynomial ι B) :
    mk d f * socle (ι := ι) (B := B) d = algebraMap B _ (constantCoeff f) * socle d := by
  have h : f - C (constantCoeff f) ∈ idealOfVars ι B ^ 1 := by
    rw [mem_pow_idealOfVars_iff']
    intro m hm
    have hz : m = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
    simp [hz, constantCoeff_eq]
  have ht := Ideal.mul_mem_mul h (socle_rep_mem (ι := ι) (B := B) d)
  rw [← pow_add, Nat.add_comm 1] at ht
  have hv := high_degree_vanish d ht
  rw [map_mul, map_sub, sub_mul, sub_eq_zero] at hv
  change mk d f * (∏ i : ι, mk d (X i : MvPolynomial ι B) ^ d) =
    mk d (C (constantCoeff f)) * (∏ i : ι, mk d (X i : MvPolynomial ι B) ^ d)
  simpa only [map_prod, map_pow] using hv

end Residue.JetRing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueJetRingLinear
section
/-! # Discarding higher-order terms in the top coordinate product

In an h-dimensional box of truncation order d+1, every product of h coordinate
equations to the d-th power is determined by their linear terms when their constant
terms vanish. The proof tracks powers of the ideal of variables before quotienting.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue.JetRing

open MvPolynomial
open scoped Classical

variable {ι B : Type*} [CommRing B] [Fintype ι]

/-- The degree-one part of an equation in the jet coordinates. -/
noncomputable def linearPart (f : MvPolynomial ι B) : MvPolynomial ι B :=
  ∑ i : ι, C (f.coeff (Finsupp.single i 1)) * X i

/-- Evaluating the linear part in the jet ring uses the linear coefficients as its row. -/
theorem mk_linearPart (d : ℕ) (f : MvPolynomial ι B) :
    mk d (linearPart f) = ∑ i, algebraMap B (Carrier ι B d) (f.coeff (Finsupp.single i 1)) *
      coord d i := by
  simp only [linearPart, map_sum, map_mul]
  rfl

private theorem linearPart_coeff (f : MvPolynomial ι B) (j : ι) :
    (linearPart f).coeff (Finsupp.single j 1) = f.coeff (Finsupp.single j 1) := by
  rw [linearPart, coeff_sum, Finset.sum_eq_single j]
  · simp [coeff_C_mul, coeff_X]
  · intro i _ hij
    rw [coeff_C_mul, coeff_X, ite_eq_right, mul_zero]
    intro hs
    have hh := DFunLike.congr_fun hs i
    simp [hij.symm] at hh
  · simp

private theorem linearPart_constant (f : MvPolynomial ι B) : constantCoeff (linearPart f) = 0 := by
  simp [linearPart, map_sum]

omit [Fintype ι] in
private theorem mem_variableIdeal_of_constant_zero (f : MvPolynomial ι B) (hf : constantCoeff f = 0) :
    f ∈ idealOfVars ι B := by
  rw [← pow_one (idealOfVars ι B), mem_pow_idealOfVars_iff']
  intro m hm
  have hz := (Finsupp.degree_eq_zero_iff m).mp (show Finsupp.degree m = 0 by omega)
  simpa only [hz, ← constantCoeff_eq] using hf

private theorem quadratic_error (f : MvPolynomial ι B) (hf : constantCoeff f = 0) :
    f - linearPart f ∈ idealOfVars ι B ^ 2 := by
  rw [mem_pow_idealOfVars_iff']
  intro m hm
  rcases eq_or_ne (Finsupp.degree m) 0 with h0 | hne
  · have hz := (Finsupp.degree_eq_zero_iff m).mp h0
    simp only [hz, ← constantCoeff_eq, map_sub, hf, linearPart_constant, sub_zero]
  · have hone : m.sum (fun _ n => n) = 1 := show Finsupp.degree m = 1 by omega
    obtain ⟨j, rfl⟩ := (Finsupp.sum_eq_one_iff m).mp hone
    rw [coeff_sub, linearPart_coeff, sub_self]

private theorem pow_error {R : Type*} [CommRing R] {I : Ideal R} {a b : R}
    (ha : a ∈ I) (hb : b ∈ I) (hab : a-b ∈ I ^ 2) (d : ℕ) :
    a ^ d - b ^ d ∈ I ^ (d+1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ a, pow_succ b, show a ^ d * a - b ^ d * b =
      (a ^ d - b ^ d) * a + b ^ d * (a - b) by ring]
    apply Ideal.add_mem
    · simpa only [pow_succ] using Ideal.mul_mem_mul ih ha
    · simpa only [← pow_add] using Ideal.mul_mem_mul (Ideal.pow_mem_pow hb d) hab

omit [Fintype ι] in
private theorem product_error {R : Type*} [CommRing R] {I : Ideal R} (d : ℕ)
    (a b : ι → R) (ha : ∀ i, a i ∈ I) (hb : ∀ i, b i ∈ I)
    (hab : ∀ i, a i-b i ∈ I ^ 2) (s : Finset ι) :
    (∏ i ∈ s, a i ^ d) - (∏ i ∈ s, b i ^ d) ∈ I ^ (s.card * d + 1) := by
  have prod_mem (g : ι → R) (hg : ∀ i, g i ∈ I) (t : Finset ι) :
      (∏ i ∈ t, g i ^ d) ∈ I ^ (t.card * d) := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul,
        Nat.add_comm, pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hg i) _) ih
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    set A := ∏ j ∈ s, a j ^ d
    set B := ∏ j ∈ s, b j ^ d
    rw [show a i ^ d * A - b i ^ d * B = (a i ^ d - b i ^ d) * A + b i ^ d * (A-B) by ring]
    apply Ideal.add_mem
    · have h := Ideal.mul_mem_mul (pow_error (ha i) (hb i) (hab i) d) (prod_mem a ha s)
      rwa [← pow_add, show (d + 1) + s.card * d = (s.card + 1) * d + 1 by ring] at h
    · have h := Ideal.mul_mem_mul (Ideal.pow_mem_pow (hb i) d) ih
      rwa [← pow_add, show d + (s.card * d + 1) = (s.card + 1) * d + 1 by ring] at h

/-- The product of the full equations to power d agrees in the truncated box with
the product of their degree-one parts. -/
theorem prod_pow_eq_linear (d : ℕ) (g : ι → MvPolynomial ι B)
    (hg : ∀ i, constantCoeff (g i) = 0) :
    ∏ i, mk d (g i) ^ d = ∏ i, mk d (linearPart (g i)) ^ d := by
  have h := product_error d g (fun i => linearPart (g i))
    (fun i => mem_variableIdeal_of_constant_zero (g i) (hg i))
    (fun i => mem_variableIdeal_of_constant_zero _ (linearPart_constant (g i)))
    (fun i => quadratic_error (g i) (hg i)) Finset.univ
  rw [Finset.card_univ] at h
  have hz := high_degree_vanish d h
  rw [map_sub, sub_eq_zero, map_prod, map_prod] at hz
  simpa only [map_pow] using hz

end Residue.JetRing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueJetChange
section
/-!
# Reparametrizing the top coefficient of a differential jet

At characteristic `p` a jet substitution with zero constant coefficient
transforms the coefficient of degree `p−1` of a differential by the
`p`-th power of the linear coefficient.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open Polynomial

variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

private theorem top_monomial_change (T : K[X]) (hT : T.coeff 0 = 0) (j : ℕ) :
    (T ^ j * T.derivative).coeff (p - 1) =
      if j = p - 1 then (T.coeff 1) ^ p else 0 := by
  have hp := (Fact.out : p.Prime).pos
  have hd : p - 1 + 1 = p := Nat.sub_add_cancel hp
  rcases lt_trichotomy j (p - 1) with hj | rfl | hj
  · rw [ite_eq_right hj.ne]
    have hn : ((j+1 : ℕ) : K) ≠ 0 := by
      intro hj0
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by omega : j+1 < p)
        ((CharP.cast_eq_zero_iff K p _).mp hj0)
    have h := coeff_derivative (T ^ (j+1)) (p-1)
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, hd, CharP.cast_eq_zero K p, mul_zero, derivative_pow, Nat.add_sub_cancel,
      mul_assoc, coeff_C_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hn
  · obtain ⟨B, rfl⟩ := X_dvd_iff.mpr hT
    rw [ite_eq_left rfl, mul_pow, mul_assoc, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
    have hB : (X * B).coeff 1 = B.coeff 0 := by simp
    rw [hB, coeff_zero_eq_eval_zero, eval_mul, eval_pow, ← coeff_zero_eq_eval_zero,
      ← coeff_zero_eq_eval_zero, coeff_derivative, hB]
    simp [← pow_succ, hd]
  · obtain ⟨B, rfl⟩ := X_dvd_iff.mpr hT
    rw [ite_eq_right hj.ne', mul_pow, mul_assoc, coeff_X_pow_mul', ite_eq_right hj.not_ge]

/-- Substituting a local parameter in a differential preserves its top jet coefficient
up to the Frobenius of the Jacobian, even for a nonlinear substitution. -/
theorem top_jet_change (P T : K[X]) (hT : T.coeff 0 = 0) :
    ((P.comp T) * T.derivative).coeff (p - 1) = P.coeff (p-1) * (T.coeff 1)^p := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp [add_mul, hP, hQ]
  | monomial j a =>
    rw [monomial_comp, mul_assoc, coeff_C_mul, top_monomial_change p T hT, coeff_monomial]
    by_cases h : j = p - 1 <;> simp [h]

end Residue

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueSocle
section
/-!
# Jacobian determinant on truncated parameter jets

In characteristic `p`, a linear coordinate change multiplies the top monomial
in variables killed by `q = p^u` by its determinant to the power `q - 1`.
This is the parameter-coordinate calculation used when extracting a complete
intersection residue.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open Matrix
open scoped Matrix

variable {F R ι : Type*} [Field F] [CommRing R] [Algebra F R]
  [Fintype ι] [DecidableEq ι]

private def linearRows (A : Matrix ι ι F) (x : ι → R) (i : ι) : R :=
  ∑ j, algebraMap F R (A i j) * x j

omit [DecidableEq ι] in
private theorem linearRows_mul (A B : Matrix ι ι F) (x : ι → R) :
    linearRows (A * B) x = linearRows A (linearRows B x) := by
  funext i
  simp only [linearRows, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  exact Finset.sum_comm

private theorem nilpotent_shear (d : ℕ) (x y c : R) (hy : y ^ (d + 1) = 0) :
    (x + c * y) ^ d * y ^ d = x ^ d * y ^ d := by
  obtain ⟨b, hb⟩ := sub_dvd_pow_sub_pow (x + c * y) x d
  rw [add_sub_cancel_left] at hb
  rw [← sub_eq_zero, ← sub_mul, hb, show c * y * b * y ^ d = c * b * y ^ (d+1) by ring,
    hy, mul_zero]

/-- The top monomial of the `q`-truncated coordinate ring transforms by `det(A)^(q-1)`.
The target may be any commutative algebra with the specified nilpotent coordinates. -/
theorem socle_determinant (p u : ℕ) [ExpChar R p] (A : Matrix ι ι F)
    (x : ι → R) (hx : ∀ i, x i ^ p ^ u = 0) :
    (∏ i, (∑ j, algebraMap F R (A i j) * x j) ^ (p ^ u - 1)) =
      algebraMap F R (A.det ^ (p ^ u - 1)) * ∏ i, x i ^ (p ^ u - 1) := by
  let d := p ^ u - 1
  have hq : d + 1 = p ^ u := Nat.sub_add_cancel (expChar_pow_pos R p u)
  let P := fun B : Matrix ι ι F ↦ ∀ (y : ι → R), (∀ i, y i ^ p ^ u = 0) →
    (∏ i, (linearRows B y i) ^ d) = algebraMap F R (B.det ^ d) * ∏ i, y i ^ d
  refine Matrix.diagonal_transvection_induction P A ?_ ?_ ?_ x hx
  · intro D _ y _
    have hd (i : ι) : linearRows (diagonal D) y i = algebraMap F R (D i) * y i := by
      simp [linearRows, diagonal_apply, apply_ite, ite_mul]
    simp only [hd, mul_pow, Finset.prod_mul_distrib, Matrix.det_diagonal, map_pow, map_prod,
      Finset.prod_pow]
  · intro t y hy
    have hrow (i : ι) : linearRows t.toMatrix y i =
        if i = t.i then y i + algebraMap F R t.c * y t.j else y i := by
      by_cases hi : i = t.i
      · subst i
        simp [linearRows, TransvectionStruct.toMatrix, transvection, single_apply, one_apply,
          add_mul, Finset.sum_add_distrib]
        rw [Finset.sum_eq_single t.j]
        · simp
        · intro j _ hj
          simp [Ne.symm hj]
        · simp
      · simp [linearRows, TransvectionStruct.toMatrix, transvection, one_apply, hi, Ne.symm hi,
          apply_ite, ite_mul]
    rw [t.det, one_pow, map_one, one_mul]
    let S : Finset ι := Finset.univ.erase t.i
    have hj : t.j ∈ S := Finset.mem_erase.mpr ⟨t.hij.symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t.i),
      ← Finset.mul_prod_erase _ (fun i ↦ y i ^ d) (Finset.mem_univ t.i), hrow t.i, ite_eq_left rfl]
    have rest : (∏ i ∈ S, (linearRows t.toMatrix y i) ^ d) = ∏ i ∈ S, y i ^ d := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [hrow, ite_eq_right (Finset.mem_erase.mp hi).1]
    rw [rest, ← Finset.mul_prod_erase S (fun i ↦ y i ^ d) hj, ← mul_assoc, ← mul_assoc,
      nilpotent_shear d _ _ _ (hq ▸ hy t.j)]
  · intro A B hA hB y hy
    have hb (i : ι) : linearRows B y i ^ p ^ u = 0 := by
      change iterateFrobenius R p u (∑ j, algebraMap F R (B i j) * y j) = 0
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro j _
      change (algebraMap F R (B i j) * y j) ^ p ^ u = 0
      rw [mul_pow, hy j, mul_zero]
    dsimp only [P] at *
    rw [linearRows_mul, hA _ hb, hB _ hy, Matrix.det_mul, mul_pow, map_mul, mul_assoc]

end Residue

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueJetJacobian
section
/-! # The Jacobian of the chart equations in the parameter jet

The time variable is evaluated in the coefficient ring, while each parameter
coordinate is its branch value plus an independent nilpotent increment. The
linear row of each translated equation is its evaluated Jacobian row. Their
product to the top power has just the expected determinant coefficient.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue.JetRing

open MvPolynomial Matrix
open scoped Classical

variable {ι E B F : Type*} [CommRing E] [CommRing B]

/-- The coefficient algebra embeds in every truncated box, including the empty box. -/
theorem algebraMap_injective (d : ℕ) : Function.Injective (algebraMap B (Carrier ι B d)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro b hb
  change mk d (C b : MvPolynomial ι B) = 0 at hb
  by_contra h
  obtain ⟨i, hi⟩ := (mem_truncIdeal d (C b : MvPolynomial ι B)).mp
    (Ideal.Quotient.eq_zero_iff_mem.mp hb) 0 (mem_support_iff.mpr (by simpa using h))
  simp at hi

private noncomputable def shiftedValue (a : Option ι → B) : Option ι → MvPolynomial ι B
  | none => C (a none)
  | some i => C (a (some i)) + X i

/-- Evaluate the time variable and translate all parameter variables by their branch values. -/
noncomputable def shiftChart (φ : E →+* B) (a : Option ι → B) :
    MvPolynomial (Option ι) E →+* MvPolynomial ι B :=
  eval₂Hom (C.comp φ) (shiftedValue a)

/-- Evaluating at zero increments recovers the original evaluation. -/
theorem shiftChart_constant (φ : E →+* B) (a : Option ι → B) (f : MvPolynomial (Option ι) E) :
    constantCoeff (shiftChart φ a f) = eval₂Hom φ a f := by
  have h : (constantCoeff : MvPolynomial ι B →+* B).comp (shiftChart φ a) = eval₂Hom φ a := by
    apply ringHom_ext
    · intro c
      simp [shiftChart]
    · rintro (_ | i) <;> simp [shiftChart, shiftedValue]
  exact DFunLike.congr_fun h f

private theorem shiftChart_pderiv (φ : E →+* B) (a : Option ι → B) (i : ι)
    (f : MvPolynomial (Option ι) E) :
    pderiv i (shiftChart φ a f) = shiftChart φ a (pderiv (some i) f) := by
  have hx (j : Option ι) :
      pderiv i (shiftChart φ a (X j)) = shiftChart φ a (pderiv (some i) (X j)) := by
    rcases j with _ | j
    · simp [shiftChart, shiftedValue]
    · by_cases h : j = i
      · subst j
        simp [shiftChart, shiftedValue]
      · simp [shiftChart, shiftedValue, h]
  induction f using MvPolynomial.induction_on with
  | C c => simp [shiftChart]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f j hf => simp only [map_mul, pderiv_mul, hf, hx, map_add]

/-- The coefficient of an individual parameter increment is the evaluated partial derivative. -/
theorem shiftChart_linear_coeff (φ : E →+* B) (a : Option ι → B)
    (f : MvPolynomial (Option ι) E) (i : ι) :
    (shiftChart φ a f).coeff (Finsupp.single i 1) = eval₂Hom φ a (pderiv (some i) f) := by
  rw [← shiftChart_constant, ← shiftChart_pderiv, constantCoeff_eq, coeff_pderiv]
  simp

variable [Fintype ι] [DecidableEq ι] [Field F]

/-- The matrix of the parameter derivatives, evaluated at a branch point. -/
noncomputable def chartJacobian (φ : E →+* F) (a : Option ι → F)
    (g : ι → MvPolynomial (Option ι) E) : Matrix ι ι F :=
  fun i j => eval₂Hom φ a (pderiv (some j) (g i))

/-- The top-power product of the chart equations in the parameter jet is their
Jacobian determinant to that power times the socle monomial. The coefficient
map ψ may itself be a Taylor homomorphism into a ring with nilpotents. -/
theorem shiftChart_product (p u : ℕ) [ExpChar B p] (φ : E →+* F) (ψ : F →+* B)
    (a : Option ι → F) (g : ι → MvPolynomial (Option ι) E) (hg : ∀ i, eval₂Hom φ a (g i) = 0) :
    ∏ i, mk (p ^ u - 1) (shiftChart (ψ.comp φ) (ψ ∘ a) (g i)) ^ (p ^ u - 1) =
      algebraMap B _ (ψ ((chartJacobian φ a g).det ^ (p ^ u - 1))) *
        socle (ι := ι) (B := B) (p ^ u - 1) := by
  let d := p ^ u - 1
  let G (i : ι) := shiftChart (ψ.comp φ) (ψ ∘ a) (g i)
  have hG (i : ι) : constantCoeff (G i) = 0 := by
    dsimp only [G]
    rw [shiftChart_constant]
    exact (map_eval₂Hom φ a ψ (g i)).symm.trans ((congrArg ψ (hg i)).trans ψ.map_zero)
  have hcoeff (i j : ι) : (G i).coeff (Finsupp.single j 1) = ψ (chartJacobian φ a g i j) := by
    dsimp only [G]
    rw [shiftChart_linear_coeff]
    exact (map_eval₂Hom φ a ψ (pderiv (some j) (g i))).symm
  let Q := Carrier ι B d
  let ρ : F →+* Q := (algebraMap B Q).comp ψ
  let : Algebra F Q := ρ.toAlgebra
  have : ExpChar Q p := expChar_of_injective_ringHom (algebraMap_injective d) p
  have hx (i : ι) : (coord d i : Q) ^ p ^ u = 0 := by
    simpa only [d, Nat.sub_add_cancel (expChar_pow_pos B p u)] using coord_pow (B := B) d i
  change ∏ i, mk d (G i) ^ d = _
  rw [prod_pow_eq_linear d G hG]
  simp only [mk_linearPart, hcoeff]
  exact socle_determinant p u (chartJacobian φ a g) (fun i => (coord d i : Q)) hx

/-- A further test polynomial contributes its constant term to the Jacobian coefficient. -/
theorem top_shiftChart_product (p u : ℕ) [ExpChar B p] (φ : E →+* F) (ψ : F →+* B)
    (a : Option ι → F) (g : ι → MvPolynomial (Option ι) E) (hg : ∀ i, eval₂Hom φ a (g i) = 0)
    (f : MvPolynomial ι B) :
    top (p ^ u - 1) ((∏ i, mk (p ^ u - 1) (shiftChart (ψ.comp φ) (ψ ∘ a) (g i)) ^
      (p ^ u - 1)) * mk (p ^ u - 1) f) =
      ψ ((chartJacobian φ a g).det ^ (p ^ u - 1)) * constantCoeff f := by
  rw [shiftChart_product p u φ ψ a g hg, mul_assoc, mul_comm (socle _), mul_socle,
    ← Algebra.smul_def, map_smul, ← Algebra.smul_def, map_smul]
  simp [socle, top_monomial]

end Residue.JetRing

end BorderVNP
end Computability
end OAI
end
