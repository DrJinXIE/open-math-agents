-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Tactic.Ring
import OAI.LinearAlgebra.SpectralBooks.Crossing
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.LinearAlgebra.AffineSpace.Slope
import Mathlib.Algebra.Ring.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

-- SOURCE OAI.LinearAlgebra.SpectralBooks.BlockDiagRank
section
/-! # Ranks of matrices with two independent blocks -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- The rank of a rectangular block diagonal matrix is the sum of its block ranks. -/
theorem rank_fromBlocks_diagonal {F I J I' J' : Type*} [Field F] [Fintype J] [Fintype J']
    (A : Matrix I J F) (B : Matrix I' J' F) :
    (Matrix.fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  let e := LinearEquiv.sumArrowLequivProdArrow I I' F F
  let d := LinearEquiv.sumArrowLequivProdArrow J J' F F
  have h : (Matrix.fromBlocks A 0 0 B).mulVecLin =
      e.symm.toLinearMap ∘ₗ (A.mulVecLin.prodMap B.mulVecLin) ∘ₗ d.toLinearMap := by
    apply LinearMap.ext
    intro x
    ext (i | i) <;> simp [Matrix.fromBlocks_mulVec, e, d] <;> rfl
  rw [Matrix.rank, h, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range,
    Submodule.map_top, LinearEquiv.finrank_map_eq, LinearMap.range_prodMap,
    (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod]
  rfl

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ComparisonCatalyst
section
/-!
# Removing an additive catalyst from strict comparison

A one-unit gain in an ordered semiring can be amplified while reusing its
additive catalyst. Bounding the resulting multiplicative catalyst by a natural
number gives a uniform comparison of all positive powers.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {S : Type*} [CommSemiring S] [Preorder S] [IsOrderedAddMonoid S] [IsOrderedMonoid S]

omit [IsOrderedMonoid S] in
private theorem reuse_additive_catalyst {a b w : S} (h : a + w ≤ b + w) (n : ℕ) :
    (n : S) * a + w ≤ n * b + w := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      ((n + 1 : ℕ) : S) * a + w = a + (n * a + w) := by push_cast; ring
      _ ≤ a + (n * b + w) := add_le_add_right ih _
      _ = n * b + (a + w) := by ring
      _ ≤ n * b + (b + w) := add_le_add_right h _
      _ = ((n + 1 : ℕ) : S) * b + w := by push_cast; ring

/-- A strict additive gain yields a single natural overhead for every power. -/
theorem powerComparison_of_additiveGain
    (hzero : ∀ z : S, 0 ≤ z) (hbound : ∀ z : S, ∃ n : ℕ, z ≤ (n : S))
    {x y : S} (hy : 1 ≤ y) (gain : ∃ s w : S, 1 + s * x + w ≤ s * y + w) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → x ^ n ≤ C • y ^ n := by
  obtain ⟨s, w, hgain⟩ := gain
  obtain ⟨j, hj⟩ := hbound w
  let J : S := (j : S) + 1
  have hJ : 1 ≤ J := by
    simpa only [J, zero_add] using add_le_add_left (hzero (j : S)) 1
  have hw : w ≤ J * y := calc
    w ≤ (j : S) := hj
    _ ≤ J := by simpa only [J, add_zero] using add_le_add_right (hzero 1) (j : S)
    _ = J * 1 := (mul_one _).symm
    _ ≤ J * y := mul_le_mul_right hy J
  obtain ⟨r, hr⟩ := hbound (J * x)
  let t : S := r * s + J
  have ht : 1 ≤ t := hJ.trans (by
    simpa only [t, zero_add] using add_le_add_left (hzero ((r : S) * s)) J)
  have hxy : t * x ≤ t * y := calc
    t * x = r * s * x + J * x := by dsimp [t]; ring
    _ ≤ r * s * x + r := add_le_add_right hr _
    _ = r * (1 + s * x) + 0 := by ring
    _ ≤ r * (1 + s * x) + w := add_le_add_right (hzero w) _
    _ ≤ r * (s * y) + w := reuse_additive_catalyst hgain r
    _ ≤ r * (s * y) + J * y := add_le_add_right hw _
    _ = t * y := by dsimp [t]; ring
  have hpow (n : ℕ) : t * x ^ n ≤ t * y ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        t * x ^ (n + 1) = (t * x ^ n) * x := by rw [pow_succ, mul_assoc]
        _ ≤ (t * y ^ n) * x := mul_le_mul_left ih x
        _ = (t * x) * y ^ n := by ring
        _ ≤ (t * y) * y ^ n := mul_le_mul_left hxy _
        _ = t * y ^ (n + 1) := by ring
  obtain ⟨c, hc⟩ := hbound t
  refine ⟨c + 1, Nat.succ_pos _, fun n _ => ?_⟩
  calc
    x ^ n = 1 * x ^ n := (one_mul _).symm
    _ ≤ t * x ^ n := mul_le_mul_left ht _
    _ ≤ t * y ^ n := hpow n
    _ ≤ (c : S) * y ^ n := mul_le_mul_left hc _
    _ ≤ (c + 1) • y ^ n := by
      simpa only [succ_nsmul, nsmul_eq_mul, add_zero] using
        add_le_add_right (hzero (y ^ n)) ((c : S) * y ^ n)

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ComparisonPreorder
section
/-!
# Adjoining a reversed tensor comparison

To separate `x` from `y`, impose the comparison `y ≤ x` and allow tensor
multipliers and a common direct summand. A compression of a positive natural
number in this enlarged preorder is a trade giving a scalar gain in the
original restriction order.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {S : Type*} [CommSemiring S] [Preorder S]

/-- Compare after trading a multiple of `x` on the left for a multiple of `y`
on the right, retaining an arbitrary common summand. -/
def TradeLE (x y a b : S) : Prop := ∃ s w : S, a + s * x + w ≤ b + s * y + w

theorem TradeLE.of_le {x y a b : S} (h : a ≤ b) : TradeLE x y a b :=
  ⟨0, 0, by simpa using h⟩

theorem TradeLE.reversed (x y : S) : TradeLE x y y x :=
  ⟨1, 0, by simp [add_comm]⟩

variable [IsOrderedAddMonoid S]

theorem TradeLE.trans {x y a b c : S} (h : TradeLE x y a b) (g : TradeLE x y b c) :
    TradeLE x y a c := by
  obtain ⟨s, w, hs⟩ := h
  obtain ⟨t, v, ht⟩ := g
  refine ⟨s + t, w + v, ?_⟩
  calc
    _ = (a + s*x + w) + (t*x + v) := by ring
    _ ≤ (b + s*y + w) + (t*x + v) := add_le_add_left hs _
    _ = (s*y + w) + (b + t*x + v) := by ring
    _ ≤ (s*y + w) + (c + t*y + v) := add_le_add_right ht _
    _ = _ := by ring

theorem TradeLE.add {x y a b c d : S} (h : TradeLE x y a b) (g : TradeLE x y c d) :
    TradeLE x y (a + c) (b + d) := by
  obtain ⟨s, w, hs⟩ := h
  obtain ⟨t, v, ht⟩ := g
  refine ⟨s + t, w + v, ?_⟩
  calc
    _ = (a + s*x + w) + (c + t*x + v) := by ring
    _ ≤ (b + s*y + w) + (d + t*y + v) := add_le_add hs ht
    _ = _ := by ring

variable [IsOrderedMonoid S]

omit [IsOrderedAddMonoid S] in
theorem TradeLE.mul_left {x y a b : S} (z : S) (h : TradeLE x y a b) :
    TradeLE x y (z*a) (z*b) := by
  obtain ⟨s, w, hs⟩ := h
  refine ⟨z*s, z*w, ?_⟩
  calc
    _ = z * (a + s*x + w) := by ring
    _ ≤ z * (b + s*y + w) := mul_le_mul_right hs z
    _ = _ := by ring

/-- The enlarged preorder is installed only while extracting a separating state. -/
@[instance_reducible] def tradePreorder (x y : S) : Preorder S where
  le := TradeLE x y
  lt a b := TradeLE x y a b ∧ ¬ TradeLE x y b a
  le_refl a := TradeLE.of_le (le_refl a)
  le_trans _ _ _ := TradeLE.trans

/-- A compression in the enlarged preorder pays for all tensor powers in the
original order. -/
theorem powerComparison_of_tradeCompression (hzero : ∀ a : S, 0 ≤ a)
    (hbound : ∀ a : S, ∃ n : ℕ, a ≤ (n : S)) {x y : S} (hy : 1 ≤ y)
    {D : S} {m : ℕ} (hm : 0 < m) (h : TradeLE x y (D + m) D) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → x ^ n ≤ C • y ^ n := by
  obtain ⟨s, w, hs⟩ := h
  have hm' : (1 : S) ≤ (m : S) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    simpa using add_le_add_left (hzero (n : S)) (1 : S)
  apply powerComparison_of_additiveGain hzero hbound hy
  refine ⟨s, D + w, ?_⟩
  calc
    _ ≤ (m : S) + s*x + (D+w) := add_le_add_left (add_le_add_left hm' _) _
    _ = D + m + s*x + w := by ring
    _ ≤ D + s*y + w := hs
    _ = _ := by ring

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ComparisonExpansion
section
/-!
# From strict tensor comparison to an ordinary sum

The comparison theorem gives a restriction of `K` direct copies of
`(⊕ j, Y j)^⊗n`. In coordinates each input to those local maps carries a
copy label and a word of direct-sum tags. Keeping a fixed copy and word
gives a local image of the corresponding product of `Y`'s. Summing the
nonzero images gives the ordinary sum needed by the doubling argument.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace ComparisonExpansion

open scoped BigOperators Classical
open Crossing

noncomputable section

variable {F I : Type*} [CommSemiring F] [Fintype I]

/-- The coefficient function obtained by summing weighted coordinate basis tensors. -/
private def basisSum {A : I → Type*} {S : Type*} [Fintype S]
    (coord : S → ∀ i, A i) (weight : S → F) (x : ∀ i, A i) : F :=
  ∑ s, if x = coord s then weight s else 0

/-- A finite direct sum tags every local coordinate with the same summand index. -/
def directSum {J : Type*} [Fintype J] {A : J → I → Type*} [∀ j i, Fintype (A j i)]
    (Y : (j : J) → (∀ i, A j i) → F) : (∀ i, Σ j, A j i) → F :=
  basisSum (fun p : Σ j, ∀ i, A j i => fun i => ⟨p.1, p.2 i⟩) (fun p => Y p.1 p.2)

/-- Group corresponding coordinates at every site in the tensor product indexed by `w`. -/
def wordProduct {J P : Type*} [Fintype P] {A : J → I → Type*}
    (Y : (j : J) → (∀ i, A j i) → F) (w : P → J)
    (x : (i : I) → (t : P) → A (w t) i) : F :=
  ∏ t, Y (w t) (fun i => x i t)

/-- The corresponding grouped tensor power of a single tensor. -/
def power {A : I → Type*} (Y : (∀ i, A i) → F) (n : ℕ)
    (x : (i : I) → Fin n → A i) : F :=
  ∏ t, Y (fun i => x i t)

private theorem power_basisSum {A : I → Type*} {S : Type*} [Fintype S]
    (coord : S → ∀ i, A i) (weight : S → F) (n : ℕ) :
    power (basisSum coord weight) n =
      basisSum (fun z : Fin n → S => fun i t => coord (z t) i)
        (fun z => ∏ t, weight (z t)) := by
  funext x
  simp only [power, basisSum, Fintype.prod_sum, Fintype.prod_ite_zero]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  exact propext (by simp only [funext_iff]; exact forall_comm)

private theorem image_basisSum {A B : I → Type*} [∀ i, Fintype (A i)] {S : Type*}
    [Fintype S] (coord : S → ∀ i, A i) (weight : S → F)
    (M : ∀ i, B i → A i → F) (x : ∀ i, B i) :
    (∑ a, basisSum coord weight a * ∏ i, M i (x i) (a i)) =
      ∑ s, weight s * ∏ i, M i (x i) (coord s i) := by
  simp only [basisSum, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

private def splitTags {J P : Type*} (A : J → Type*) :
    (P → Σ j, A j) ≃ Σ w : P → J, (t : P) → A (w t) where
  toFun x := ⟨fun t => (x t).1, fun t => (x t).2⟩
  invFun p t := ⟨p.1 t, p.2 t⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Expanding the comparison restriction supplies one local image for every
pair consisting of a copy and a word. Tensor formats may vary among the `Y j`. -/
theorem restriction_directSum_power {J : Type*} [Fintype J] {A : J → I → Type*}
    [∀ j i, Fintype (A j i)] {B : I → Type*} (Y : (j : J) → (∀ i, A j i) → F)
    (X : (∀ i, B i) → F) (K n : ℕ)
    (h : IsRestriction X (directSum (fun _ : Fin K => power (directSum Y) n))) :
    ∃ Z : Fin K × (Fin n → J) → (∀ i, B i) → F,
      X = ∑ p, Z p ∧ ∀ p, IsRestriction (Z p) (wordProduct Y p.2) := by
  obtain ⟨M, hM⟩ := h
  let M' (p : Fin K × (Fin n → J)) (i : I) (x : B i) (a : (t : Fin n) → A (p.2 t) i) :=
    M i x ⟨p.1, fun t => ⟨p.2 t, a t⟩⟩
  let Z (p : Fin K × (Fin n → J)) (x : ∀ i, B i) :=
    ∑ a, wordProduct Y p.2 a * ∏ i, M' p i (x i) (a i)
  refine ⟨Z, ?_, fun p => ⟨M' p, fun _ => rfl⟩⟩
  funext x
  rw [Finset.sum_apply, hM]
  unfold directSum
  rw [image_basisSum, Fintype.sum_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [power_basisSum]
  change (∑ a : (i : I) → Fin n → Σ j, A j i, _ * ∏ i, (fun i u v => M i u ⟨k, v⟩) i (x i) (a i)) = _
  rw [image_basisSum (A := fun i => Fin n → Σ j, A j i) _ _ (fun i u v => M i u ⟨k, v⟩) x]
  let e := splitTags (P := Fin n) (fun j => ∀ i, A j i)
  trans ∑ p : (w : Fin n → J) × ((t : Fin n) → ∀ i, A (w t) i),
    (∏ t, Y (p.1 t) (p.2 t)) * ∏ i, M' (k, p.1) i (x i) (fun t => p.2 t i)
  · exact Fintype.sum_equiv e _ _ fun _ => rfl
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun w _ => ?_
  exact Fintype.sum_equiv (Equiv.piComm (fun t i => A (w t) i)) _ _ fun _ => rfl

/-- Reindex the nonzero terms of a nonzero finite sum. The map back to the
original index set retains the source of each surviving term. -/
theorem nonzero_terms_of_sum {P M : Type*} [Fintype P] [AddCommMonoid M]
    {x : M} (hx : x ≠ 0) (z : P → M) (hsum : x = ∑ p, z p) :
    ∃ L : ℕ, 0 < L ∧ L ≤ Fintype.card P ∧ ∃ idx : Fin L → P,
      (∀ l, z (idx l) ≠ 0) ∧ x = ∑ l, z (idx l) := by
  let S := {p : P // z p ≠ 0}
  let e := Fintype.equivFin S
  have hex : ∃ p, z p ≠ 0 := by
    by_contra! hz
    exact hx (hsum.trans (by simp [hz]))
  obtain ⟨p, hp⟩ := hex
  refine ⟨Fintype.card S, Fintype.card_pos_iff.mpr ⟨⟨p, hp⟩⟩, Fintype.card_subtype_le _,
    fun l => (e.symm l).1, fun l => (e.symm l).2, ?_⟩
  calc
    x = ∑ p, z p := hsum
    _ = ∑ p ∈ Finset.univ.filter (fun p => z p ≠ 0), z p := (Finset.sum_filter_ne_zero _).symm
    _ = ∑ p : S, z p.1 := Finset.sum_subtype _ (by simp) _
    _ = _ := Fintype.sum_equiv e _ _ fun p => by simp

/-- Discarding zero images gives between one and `K * J^n` actual nonzero
summands, still with a separate restriction witness for each surviving word. -/
theorem nonzero_ordinary_sum_of_comparison {J K n : ℕ} {A : Fin J → I → Type*}
    [∀ j i, Fintype (A j i)] {B : I → Type*} (Y : (j : Fin J) → (∀ i, A j i) → F)
    (X : (∀ i, B i) → F) (hX : X ≠ 0)
    (h : IsRestriction X (directSum (fun _ : Fin K => power (directSum Y) n))) :
    ∃ L : ℕ, 0 < L ∧ L ≤ K * J ^ n ∧ ∃ U : Fin L → (∀ i, B i) → F,
      X = ∑ l, U l ∧ ∀ l, U l ≠ 0 ∧ ∃ w : Fin n → Fin J, IsRestriction (U l) (wordProduct Y w) := by
  obtain ⟨Z, hsum, himage⟩ := restriction_directSum_power Y X K n h
  obtain ⟨L, hL, hcount, idx, hnz, heq⟩ := nonzero_terms_of_sum hX Z hsum
  exact ⟨L, hL, hcount.trans_eq (by simp), Z ∘ idx, heq, fun l => ⟨hnz l, (idx l).2, himage _⟩⟩

end
end ComparisonExpansion

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.TriangleAPFormat
section
/-! # The three wires and the progression support

The three edges carry the labels `i`, `j`, and `k`. At each site the two
incident labels form a local basis index. On arithmetic-progression support
those indices determine the entire term.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- A pure basis term of the wire triangle, ordered cyclically at the three sites. -/
def triangleWireTerm (q : ℕ) (s : Fin q × Fin q × Fin q) : Fin 3 → Fin q × Fin q :=
  ![(s.1, s.2.1), (s.2.1, s.2.2), (s.2.2, s.1)]

theorem triangleWireTerm_injective (q : ℕ) : Function.Injective (triangleWireTerm q) := by
  intro a b h
  have h₀ : (a.1, a.2.1) = (b.1, b.2.1) := congrFun h 0
  have h₁ : a.2 = b.2 := congrFun h 1
  exact Prod.ext (congrArg (Prod.fst : Fin q × Fin q → Fin q) h₀) h₁

/-- The tensor retaining exactly the triples whose integer labels satisfy `i + k = 2j`. -/
noncomputable def triangleAPTensor (K : Type*) [Field K] (q : ℕ)
    (x : Fin 3 → Fin q × Fin q) : K :=
  ∑ s : Fin q × Fin q × Fin q, if x = triangleWireTerm q s ∧
    (s.1.val : ℤ) - 2 * s.2.1.val + s.2.2.val = 0 then 1 else 0

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ProfileNetworkProduct
section
/-! # Parallel products of wire networks

Concatenating the wire lists lets each local table evaluate all factors on their
respective blocks. The shared strings of different factors vary independently.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators

namespace Crossing

variable {I : Type*} [Fintype I] {F : Type*} [CommSemiring F]

/-- A parallel product of networks, pulled back along a block map at each site,
is a single network whose wire cost is the sum of the costs of the factors. -/
theorem exists_parallelNetwork {B C : I → Type*} {t : ℕ} (c : Fin t → ℕ)
    (W : (r : Fin t) → Fin (c r) → Wire I)
    (T : (r : Fin t) → LocalTables (B := B) (W r) F)
    (block : ∀ i, C i → Fin t → B i) :
    ∃ (n : ℕ) (V : Fin n → Wire I) (U : LocalTables (B := C) V F),
      (∀ x, network V U x = ∏ r, network (W r) (T r) (fun i => block i (x i) r)) ∧
      ∀ length : I → I → ℝ, (∑ k, wireCost length (V k)) =
        ∑ r, ∑ k, wireCost length (W r k) := by
  classical
  let J := (r : Fin t) × Fin (c r)
  let e := (Fintype.equivFin J).symm
  let w : J → Wire I := fun p => W p.1 p.2
  let U : LocalTables (B := C) (w ∘ e) F := fun i x a =>
    ∏ r, T r i (block i x r)
      (fun k => Equiv.piCongrLeft (fun p => (w p).Leg i) e a ⟨r, k⟩)
  refine ⟨_, w ∘ e, U, ?_, ?_⟩
  · intro x
    let S := fun (p : J) => Fin (w p).width → Bool
    let assignments := (Equiv.piCongrLeft S e).trans (Equiv.piCurry fun r k => S ⟨r, k⟩)
    unfold network
    rw [Fintype.prod_sum]
    symm
    apply Fintype.sum_equiv assignments.symm
    intro s
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro i _
    dsimp [U]
    apply Finset.prod_congr rfl
    intro r _
    congr 1
    funext k
    change (w ⟨r, k⟩).basisTerm (s r k) i =
      (Equiv.piCongrLeft (fun p => (w p).Leg i) e
        (fun a => (w (e a)).basisTerm (s (e a).1 (e a).2) i)) ⟨r, k⟩
    let legs := fun (p : J) => (w p).basisTerm (s p.1 p.2) i
    exact (congrFun ((Equiv.piCongrLeft (fun p => (w p).Leg i) e).apply_symm_apply legs)
      ⟨r, k⟩).symm
  · intro length
    exact (e.sum_comp (fun p => wireCost length (w p))).trans (Fintype.sum_sigma _)

end Crossing

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ProfileSelectorCost
section
/-!
# Rounding the binary selector width in a network shortening

A strict saving with fractional selector cost persists after taking a sufficiently large
tensor power and rounding up to an integral number of bits.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- Fixed-length binary tags for the summands in a power of a sum of networks. -/
noncomputable def profileSelectorTag {A t b : ℕ} (h : A ^ t ≤ 2 ^ b) :
    Fin (A ^ t) ↪ (Fin b → Bool) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using h))

/-- A single block has an integral selector width and a positive relative saving. -/
theorem exists_profile_selector_block {A D m : ℕ} (hA : 0 < A) (hD : 0 < D) (hm : 0 < m)
    {w : ℝ} (hsave : w + 2 * D * Real.logb 2 A < 2 * D * m) :
    ∃ (t b : ℕ) (ν : ℝ), 0 < t ∧ A ^ t ≤ 2 ^ b ∧ 0 < ν ∧ ν < 1 ∧
      t * w + 2 * D * b ≤ (1 - ν) * 2 * D * (t * m : ℕ) := by
  let gap := 2 * (D : ℝ) * m - (w + 2 * D * Real.logb 2 A)
  have hgap : 0 < gap := sub_pos.mpr hsave
  obtain ⟨t, ht⟩ := exists_nat_gt (2 * D / gap)
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have htr : (0 : ℝ) < t := (div_pos (by positivity) hgap).trans ht
  have hround := (div_lt_iff₀ hgap).mp ht
  let b := ⌈(t : ℝ) * Real.logb 2 A⌉₊
  have hlog : 0 ≤ Real.logb 2 A := Real.logb_nonneg (by norm_num) (by exact_mod_cast hA)
  have hb : (b : ℝ) < t * Real.logb 2 A + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg htr.le hlog)
  have hcard : A ^ t ≤ 2 ^ b := by
    have h : Real.logb 2 ((A : ℝ) ^ t) ≤ b := by
      rw [Real.logb_pow]
      exact Nat.le_ceil _
    have h' := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
      (pow_pos (by exact_mod_cast hA) t)).mp h
    rw [Real.rpow_natCast] at h'
    exact_mod_cast h'
  let cost := t * w + 2 * D * b
  let direct := 2 * (D : ℝ) * (t * m : ℕ)
  have htpos : 0 < t := by exact_mod_cast htr
  have hdirect : 0 < direct := by
    dsimp [direct]
    positivity
  have hcost : cost < direct := by
    dsimp [cost, direct, gap] at *
    push_cast
    linarith only [hround, mul_lt_mul_of_pos_left hb (show 0 < 2 * (D : ℝ) by positivity)]
  obtain ⟨r, hrlo, hrhi⟩ := exists_between
    (max_lt ((div_lt_one hdirect).mpr hcost) zero_lt_one)
  have hratio := (div_lt_iff₀ hdirect).mp ((le_max_left _ _).trans_lt hrlo)
  refine ⟨t, b, 1 - r, htpos, hcard, sub_pos.mpr hrhi, ?_, ?_⟩
  · linarith only [(le_max_right _ _).trans_lt hrlo]
  · change cost ≤ (1 - (1 - r)) * 2 * D * (t * m : ℕ)
    simpa [direct, mul_assoc] using hratio.le

/-- Each further power retains the relative saving of the rounded block. -/
theorem profile_selector_cost_repeated {D t m b : ℕ} {w ν : ℝ}
    (h : t * w + 2 * D * b ≤ (1 - ν) * 2 * D * (t * m : ℕ)) (j : ℕ) :
    j * (t * w) + 2 * D * (j * b : ℕ) ≤ (1 - ν) * 2 * D * (j * (t * m) : ℕ) := by
  have hj := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) j)
  push_cast at hj ⊢
  linarith only [hj]

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.KroneckerRank
section
/-! # Rank of a Kronecker product

In tensor product bases the image of a Kronecker product is the tensor
product of the images. Over a field, the natural inclusion of this tensor
product into the ambient space is injective.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Kronecker

/-- Matrix rank is multiplicative for Kronecker products over every field. -/
theorem rank_kronecker {K m n p q : Type*} [Field K]
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (A : Matrix m n K) (B : Matrix p q K) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  let bm := Pi.basisFun K m
  let bn := Pi.basisFun K n
  let bp := Pi.basisFun K p
  let bq := Pi.basisFun K q
  rw [(A ⊗ₖ B).rank_eq_finrank_range_toLin (bm.tensorProduct bp) (bn.tensorProduct bq),
    Matrix.toLin_kronecker, A.rank_eq_finrank_range_toLin bm bn,
    B.rank_eq_finrank_range_toLin bp bq, TensorProduct.range_map, ← TensorProduct.range_mapIncl,
    LinearMap.finrank_range_of_inj (Module.Flat.tensorProduct_mapIncl_injective_of_right _ _),
    Module.finrank_tensorProduct]

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Cube
section
/-! # Exterior splitting of a many-index endpoint price table

Each mark has two endpoints. The gap of a coordinate is the price at its
first endpoint minus that at its second, holding the other marks fixed.
Splitting clips that gap at the midpoint of its range and preserves the
bounds on all other gaps.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

abbrev CubeTable (r : ℕ) := (Fin r → Bool) → ℝ

namespace CubeTable

open Finset Function Set
noncomputable section
variable {r : ℕ}

def gap (N : CubeTable r) (i : Fin r) (x : Fin r → Bool) : ℝ :=
  N (update x i false) - N (update x i true)

def lower (N : CubeTable r) (i : Fin r) : ℝ :=
  univ.inf' univ_nonempty (gap N i)

def upper (N : CubeTable r) (i : Fin r) : ℝ :=
  univ.sup' univ_nonempty (gap N i)

def width (N : CubeTable r) (i : Fin r) : ℝ := upper N i - lower N i

def midpoint (N : CubeTable r) (i : Fin r) : ℝ := (upper N i + lower N i) / 2

theorem gap_mem (N : CubeTable r) (i : Fin r) (x : Fin r → Bool) :
    gap N i x ∈ Icc (lower N i) (upper N i) :=
  ⟨univ.inf'_le _ (mem_univ x), univ.le_sup' _ (mem_univ x)⟩

theorem lower_le_upper (N : CubeTable r) (i : Fin r) : lower N i ≤ upper N i :=
  let h := gap_mem N i (fun _ ↦ false)
  h.1.trans h.2

theorem lower_ge_of_forall (N : CubeTable r) (i : Fin r) {l : ℝ}
    (h : ∀ x, l ≤ gap N i x) : l ≤ lower N i :=
  Finset.le_inf' _ _ (fun x _ ↦ h x)

theorem upper_le_of_forall (N : CubeTable r) (i : Fin r) {u : ℝ}
    (h : ∀ x, gap N i x ≤ u) : upper N i ≤ u :=
  Finset.sup'_le _ _ (fun x _ ↦ h x)

theorem midpoint_mem (N : CubeTable r) (i : Fin r) : midpoint N i ∈ Icc (lower N i) (upper N i) := by
  unfold midpoint
  constructor <;> linarith [lower_le_upper N i]

theorem abs_gap_sub_gap_le_width (N : CubeTable r) (i : Fin r) (x y : Fin r → Bool) :
    |gap N i x - gap N i y| ≤ width N i := by
  have hx := gap_mem N i x
  have hy := gap_mem N i y
  rw [width, abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- The false child clips the first slice downward, and the true child clips
the second slice downward. -/
def child (N : CubeTable r) (i : Fin r) (b : Bool) : CubeTable r := fun x ↦
  if x i = b then min (N x) (N (update x i (!b)) + (if b then -midpoint N i else midpoint N i))
  else N x

abbrev plus (N : CubeTable r) (i : Fin r) := child N i false
abbrev minus (N : CubeTable r) (i : Fin r) := child N i true

theorem child_le (N : CubeTable r) (i : Fin r) (b : Bool) : child N i b ≤ N := by
  intro x
  unfold child
  split_ifs <;> first | exact min_le_left _ _ | rfl

theorem gap_plus (N : CubeTable r) (i : Fin r) (x : Fin r → Bool) :
    gap (plus N i) i x = min (gap N i x) (midpoint N i) := by
  simp [gap, plus, child, ← min_sub_sub_right]

theorem gap_minus (N : CubeTable r) (i : Fin r) (x : Fin r → Bool) :
    gap (minus N i) i x = max (gap N i x) (midpoint N i) := by
  simp [gap, minus, child, ← max_sub_sub_left]

private theorem gap_child_other_mem (N : CubeTable r) (i j : Fin r) (b : Bool)
    (hji : j ≠ i) (x : Fin r → Bool) :
    gap (child N i b) j x ∈ Icc (lower N j) (upper N j) := by
  have h := gap_mem N j x
  have h' := gap_mem N j (update x i (!b))
  simp only [gap, Set.mem_Icc] at h h'
  simp only [gap, child, update_of_ne hji.symm, update_comm hji]
  split_ifs <;> grind

theorem gap_child_mem (N : CubeTable r) (i j : Fin r) (b : Bool) (x : Fin r → Bool) :
    gap (child N i b) j x ∈ Icc (lower N j) (upper N j) := by
  by_cases hji : j = i
  · subst j
    have h := gap_mem N i x
    have hc := midpoint_mem N i
    cases b
    · rw [show child N i false = plus N i from rfl, gap_plus]
      exact ⟨le_min h.1 hc.1, (min_le_left _ _).trans h.2⟩
    · rw [show child N i true = minus N i from rfl, gap_minus]
      exact ⟨h.1.trans (le_max_left _ _), max_le h.2 hc.2⟩
  · exact gap_child_other_mem N i j b hji x

theorem lower_le_child (N : CubeTable r) (i j : Fin r) (b : Bool) :
    lower N j ≤ lower (child N i b) j :=
  lower_ge_of_forall _ _ (fun x ↦ (gap_child_mem N i j b x).1)

theorem upper_child_le (N : CubeTable r) (i j : Fin r) (b : Bool) :
    upper (child N i b) j ≤ upper N j :=
  upper_le_of_forall _ _ (fun x ↦ (gap_child_mem N i j b x).2)

theorem width_child_le (N : CubeTable r) (i j : Fin r) (b : Bool) :
    width (child N i b) j ≤ width N j :=
  sub_le_sub (upper_child_le N i j b) (lower_le_child N i j b)

/-- Halving the gap interval at the chosen mark. -/
theorem width_child (N : CubeTable r) (i : Fin r) (b : Bool) :
    width (child N i b) i ≤ width N i / 2 := by
  cases b
  · have h := upper_le_of_forall (plus N i) i (u := midpoint N i)
      (fun x ↦ by rw [gap_plus]; exact min_le_right _ _)
    dsimp [plus] at h
    unfold width
    linarith [lower_le_child N i i false, show 2 * midpoint N i = upper N i + lower N i by unfold midpoint; ring]
  · have h := lower_ge_of_forall (minus N i) i (l := midpoint N i)
      (fun x ↦ by rw [gap_minus]; exact le_max_right _ _)
    dsimp [minus] at h
    unfold width
    linarith [upper_child_le N i i true, show 2 * midpoint N i = upper N i + lower N i by unfold midpoint; ring]

end
end CubeTable

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.CubeTable.CubeCost
section
/-! # Endpoint coupling costs after reducing all coordinate gap widths

A small width makes each one-coordinate change almost independent of the
other coordinates. Telescoping from the all-false corner approximates the
table by a sum of one-coordinate functions, whose mean depends only on the
one-coordinate marginals.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace CubeTable

open Finset Function
noncomputable section

variable {r : ℕ}

/-- An endpoint probability law with prescribed probabilities at the second endpoint. -/
structure IsCoupling (w : CubeTable r) (t : Fin r → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1
  marginal : ∀ i, (∑ x, if x i then w x else 0) = t i

def cost (w N : CubeTable r) : ℝ := ∑ x, w x * N x

def independent (t : Fin r → ℝ) : CubeTable r :=
  fun x ↦ ∏ i, if x i then t i else 1 - t i

theorem independent_isCoupling {t : Fin r → ℝ} (ht : ∀ i, t i ∈ Set.Icc 0 1) :
    IsCoupling (independent t) t := by
  let p (i : Fin r) (b : Bool) := if b then t i else 1 - t i
  have htotal (i : Fin r) : ∑ b : Bool, p i b = 1 := by simp [p]
  constructor
  · intro x
    exact Finset.prod_nonneg (fun i _ ↦ by
      change 0 ≤ if x i then t i else 1 - t i
      split <;> first | exact (ht i).1 | exact sub_nonneg.mpr (ht i).2)
  · change (∑ x : Fin r → Bool, ∏ i, p i (x i)) = 1
    rw [← Fintype.prod_sum]
    simp only [htotal, Finset.prod_const_one]
  · intro i
    let q (j : Fin r) (b : Bool) := if j = i ∧ b = false then 0 else p j b
    have hq (x : Fin r → Bool) : (if x i then independent t x else 0) = ∏ j, q j (x j) := by
      cases hi : x i with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [q, hi])).symm
      | true =>
        simp only [↓reduceIte]
        apply Finset.prod_congr rfl
        intro j _
        by_cases hj : j = i
        · subst j
          simp [q, p, hi]
        · simp [q, p, hj]
    simp only [hq, ← Fintype.prod_sum]
    have hj (j : Fin r) : (∑ b : Bool, q j b) = if j = i then t j else 1 := by
      by_cases h : j = i <;> simp [q, p, h]
    simp only [hj, Fintype.prod_ite_eq']

theorem cost_mono {w : CubeTable r} {t : Fin r → ℝ} (hw : IsCoupling w t)
    {N M : CubeTable r} (h : N ≤ M) : cost w N ≤ cost w M :=
  Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (h x) (hw.nonneg x)

/-- Additive approximation, normalized to agree with the price at the all-false corner. -/
def additiveApprox (N : CubeTable r) : CubeTable r := fun x ↦
  N (fun _ ↦ false) + ∑ i, if x i then -gap N i (fun _ ↦ false) else 0

theorem abs_sub_additiveApprox (N : CubeTable r) {ε : ℝ} (hε : 0 ≤ ε)
    (hwid : ∀ i, width N i ≤ ε) (x : Fin r → Bool) : |N x - additiveApprox N x| ≤ r * ε := by
  let o : Fin r → Bool := fun _ ↦ false
  let d (i : Fin r) := if x i then -gap N i o else 0
  have h (s : Finset (Fin r)) :
      |N (s.piecewise x o) - (N o + ∑ i ∈ s, d i)| ≤ s.card * ε := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      let y := s.piecewise x o
      have hy : update y i false = y := update_eq_self_iff.mpr (by simp [y, hi, o])
      have hstep : |N (update y i (x i)) - N y - d i| ≤ ε := by
        cases hx : x i with
        | false => simpa [d, hx, hy] using hε
        | true =>
          have hb := (abs_gap_sub_gap_le_width N i o y).trans (hwid i)
          simp only [gap, hy] at hb
          simp only [d, hx, ↓reduceIte, sub_neg_eq_add, gap]
          convert hb using 2
          ring
      rw [piecewise_insert, sum_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      calc
        _ = |(N (update y i (x i)) - N y - d i) + (N y - (N o + ∑ j ∈ s, d j))| := by
          congr 1
          change N (update y i (x i)) - _ = _
          ring
        _ ≤ _ := (abs_add_le _ _).trans ((add_le_add hstep ih).trans_eq (by ring))
  simpa [additiveApprox, o, d] using h univ

private theorem cost_additiveApprox {w : CubeTable r} {t : Fin r → ℝ}
    (hw : IsCoupling w t) (N : CubeTable r) :
    cost w (additiveApprox N) = N (fun _ ↦ false) + ∑ i, t i * (-gap N i (fun _ ↦ false)) := by
  simp only [cost, additiveApprox, mul_add, mul_sum, sum_add_distrib, ← sum_mul, hw.total, one_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hw.marginal i, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x i <;> simp [hx]

private theorem abs_cost_sub_of_uniform {w N M : CubeTable r} {t : Fin r → ℝ}
    (hw : IsCoupling w t) {d : ℝ} (h : ∀ x, |N x - M x| ≤ d) :
    |cost w N - cost w M| ≤ d := by
  simp only [cost, ← Finset.sum_sub_distrib, ← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x, w x * d := Finset.sum_le_sum fun x _ ↦ by
      rw [abs_mul, abs_of_nonneg (hw.nonneg x)]
      exact mul_le_mul_of_nonneg_left (h x) (hw.nonneg x)
    _ = d := by rw [← sum_mul, hw.total, one_mul]

/-- Couplings with the same marginals differ in expected cost by at most
twice the additive approximation error. -/
theorem cost_le_cost_of_width {w π : CubeTable r} {t : Fin r → ℝ}
    (hw : IsCoupling w t) (hπ : IsCoupling π t) (N : CubeTable r)
    {ε : ℝ} (hε : 0 ≤ ε) (hwid : ∀ i, width N i ≤ ε) :
    cost w N ≤ cost π N + 2 * (r : ℝ) * ε := by
  have hA := abs_sub_additiveApprox N hε hwid
  have hwA := (abs_le.mp (abs_cost_sub_of_uniform hw hA)).2
  have hπA := (abs_le.mp (abs_cost_sub_of_uniform hπ hA)).1
  rw [cost_additiveApprox hw] at hwA
  rw [cost_additiveApprox hπ] at hπA
  linarith

end
end CubeTable

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.FacetCube
section
/-! # Coordinate cubes and their upper facets

At a relative interior point of a facet, each tangent line stays in that facet
for all sufficiently small positive and negative parameters.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set
open scoped Topology InnerProductSpace

section

variable {ι : Type*} [Fintype ι]

/-- The cube `[-a,a]^ι` in Euclidean coordinates. -/
def coordinateCube (ι : Type*) (a : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ j, x j ∈ Icc (-a) a}

/-- The upper facet of the unit cube perpendicular to the indicated axis. -/
def upperUnitCubeFacet (i : ι) : Set (EuclideanSpace ℝ ι) :=
  {x | x ∈ coordinateCube ι 1 ∧ x i = 1}

/-- The common unit cube sits in the interior of the doubled cube. -/
theorem coordinateCube_one_subset_interior_two :
    coordinateCube ι 1 ⊆ interior (coordinateCube ι 2) := by
  intro p hp
  apply mem_interior_iff_mem_nhds.mpr
  change ∀ᶠ x in 𝓝 p, ∀ j, x j ∈ Icc (-2 : ℝ) 2
  apply eventually_all.mpr
  intro j
  have hc := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousAt (x := p)
  have hj := hp j
  have hmem : p j ∈ Ioo (-2 : ℝ) 2 :=
    ⟨lt_of_lt_of_le (by norm_num) hj.1, lt_of_le_of_lt hj.2 (by norm_num)⟩
  have hnear : ∀ᶠ x in 𝓝 p, x j ∈ Ioo (-2 : ℝ) 2 := hc (Ioo_mem_nhds hmem.1 hmem.2)
  exact hnear.mono fun _ hx ↦ Ioo_subset_Icc_self hx

variable [DecidableEq ι]

/-- If the charts agree on the unit facet, the distance in either chart
has the Euclidean value along each small tangent segment in that facet. -/
theorem eventually_tangent_line_facet_distance
    {C : Set (EuclideanSpace ℝ ι)} {f : EuclideanSpace ℝ ι → ℝ}
    {p : EuclideanSpace ℝ ι} {r : ℝ} {i : ι}
    (hC : coordinateCube ι 1 ⊆ C) (hn : p i = 1)
    (ht : ∀ j, j ≠ i → p j ∈ Ioo (-1 : ℝ) 1)
    (hf : ∀ x ∈ upperUnitCubeFacet i, f x = ‖x - (p + r • EuclideanSpace.single i 1)‖) :
    ∀ v : EuclideanSpace ℝ ι, ⟪v, EuclideanSpace.single i 1⟫_ℝ = 0 →
      ∀ᶠ t : ℝ in 𝓝 0, p + t • v ∈ C ∧
        f (p + t • v) = ‖(p + t • v) - (p + r • EuclideanSpace.single i 1)‖ := by
  intro v hv
  have hvi : v i = 0 := by simpa [EuclideanSpace.inner_single_right] using hv
  have normal (t : ℝ) : (p + t • v) i = 1 := by
    simp [PiLp.add_apply, PiLp.smul_apply, hvi, hn]
  have hcube : ∀ᶠ t : ℝ in 𝓝 0, p + t • v ∈ coordinateCube ι 1 := by
    apply eventually_all.mpr
    intro j
    by_cases h : j = i
    · subst j
      exact Eventually.of_forall fun t ↦ by simp [normal]
    · have hc : ContinuousAt (fun t : ℝ ↦ p j + t * v j) 0 :=
        continuous_const.continuousAt.add (continuousAt_id.mul continuousAt_const)
      have h0 : p j + 0 * v j ∈ Ioo (-1 : ℝ) 1 := by simpa using ht j h
      have hnear : ∀ᶠ t : ℝ in 𝓝 0, p j + t * v j ∈ Ioo (-1 : ℝ) 1 :=
        hc (Ioo_mem_nhds h0.1 h0.2)
      exact hnear.mono fun _ hx ↦ Ioo_subset_Icc_self hx
  filter_upwards [hcube] with t ht
  exact ⟨hC ht, hf _ ⟨ht, normal t⟩⟩

omit [Fintype ι] [DecidableEq ι] in
/-- A coordinate cube is compact in its Euclidean metric. -/
theorem isCompact_coordinateCube (a : ℝ) : IsCompact (coordinateCube ι a) := by
  have hc : IsCompact {x : ι → ℝ | ∀ j, x j ∈ Icc (-a) a} :=
    isCompact_pi_infinite fun _ ↦ isCompact_Icc
  have h := hc.image (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ))
  convert! h using 1
  ext x
  exact ⟨fun hx ↦ ⟨x.ofLp, hx, rfl⟩, fun ⟨_, hx, h⟩ ↦ h ▸ hx⟩

omit [Fintype ι] in
/-- Extending any point of the upper facet upwards by at most one stays in the
doubled cube. -/
theorem outward_tip_mem_coordinateCube_two {i : ι} {p : EuclideanSpace ℝ ι}
    (hp : p ∈ upperUnitCubeFacet i) {r : ℝ} (hr : r ∈ Icc 0 1) :
    p + r • EuclideanSpace.single i 1 ∈ coordinateCube ι 2 := by
  intro j
  have hj := hp.1 j
  by_cases heq : j = i
  · subst j
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ite_true,
      smul_eq_mul, mul_one, hp.2, mem_Icc]
    constructor <;> linarith [hr.1, hr.2]
  · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ite_eq_right_iff.mpr (fun h ↦ (heq h).elim),
      smul_zero, add_zero]
    exact Icc_subset_Icc (by norm_num) (by norm_num) hj

/-- Approximate a boundary foot by feet in the relative interior of its facet. -/
theorem exists_seq_in_facet_relative_interior {i : ι} {p : EuclideanSpace ℝ ι}
    (hp : p ∈ upperUnitCubeFacet i) :
    ∃ u : ℕ → EuclideanSpace ℝ ι, Tendsto u atTop (𝓝 p) ∧
      ∀ n, u n ∈ upperUnitCubeFacet i ∧ ∀ j, j ≠ i → u n j ∈ Ioo (-1 : ℝ) 1 := by
  let a (n : ℕ) : ℝ := 1 / (n + 1)
  let e := EuclideanSpace.single i (1 : ℝ)
  let u (n : ℕ) := a n • e + (1 - a n) • p
  have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨u, ?_, fun n ↦ ?_⟩
  · simpa [u] using (ha.smul (tendsto_const_nhds (x := e))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).sub ha |>.smul (tendsto_const_nhds (x := p)))
  · have ha0 : 0 < a n := by dsimp [a]; positivity
    have ha1 : a n ≤ 1 := by dsimp [a]; rw [div_le_one (by positivity)]; norm_cast; omega
    have normal : u n i = 1 := by
      simp [u, e, PiLp.add_apply, PiLp.smul_apply, hp.2]
    have ht j (hj : j ≠ i) : u n j ∈ Ioo (-1 : ℝ) 1 := by
      have h := hp.1 j
      simp only [u, e, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
        ite_eq_right_iff.mpr (fun h ↦ (hj h).elim), smul_eq_mul, mem_Ioo]
      constructor
      · linarith [mul_le_mul_of_nonneg_left h.1 (sub_nonneg.mpr ha1)]
      · linarith [mul_le_mul_of_nonneg_left h.2 (sub_nonneg.mpr ha1)]
    refine ⟨⟨fun j ↦ ?_, normal⟩, ht⟩
    by_cases hj : j = i
    · simp [hj, normal]
    · exact Ioo_subset_Icc_self (ht j hj)

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.FacetApproach
section
/-! # Approaching a facet through differentiability points

In the proof of the three-page book theorem the inner cube's facet is inside the
larger cube. Rademacher's theorem can thus be applied on a neighborhood on its
outward side.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set MeasureTheory Module
open scoped Topology InnerProductSpace NNReal

section

/-- A Lipschitz distance function positive at an interior point of the larger
cube has differentiability points tending to that point from the specified side
of a hyperplane. The larger cube can be replaced by any neighborhood of the point. -/
theorem exists_differentiable_seq_above_facet
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} {f : E → ℝ} {K : ℝ≥0} (hf : LipschitzOnWith K f C)
    {p e : E} (hp : p ∈ interior C) (hfp : 0 < f p) (he : ‖e‖ = 1) :
    ∃ y : ℕ → E, Tendsto y atTop (𝓝 p) ∧
      ∀ j, y j ∈ interior C ∧ 0 < ⟪y j - p, e⟫_ℝ ∧
        0 < f (y j) ∧ DifferentiableAt ℝ f (y j) := by
  obtain ⟨g, hg, hfg⟩ := hf.extend_real
  let D := {x : E | DifferentiableAt ℝ g x}
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have hd : Dense D := Measure.dense_of_ae
    (hg.ae_differentiableAt (μ := (Basis.ofVectorSpace ℝ E).addHaar))
  let H := {x : E | 0 < ⟪x - p, e⟫_ℝ}
  have ho : IsOpen H := isOpen_lt continuous_const
    ((continuous_id.sub continuous_const).inner continuous_const)
  have hc : p ∈ closure H := by
    let ray : ℝ → E := fun t ↦ p + t • e
    have hcont : Continuous ray := continuous_const.add (continuous_id.smul continuous_const)
    have h0 : (0 : ℝ) ∈ closure (Ioi 0) := by simp [closure_Ioi]
    have hr : ray '' Ioi 0 ⊆ H := by
      rintro _ ⟨t, ht, rfl⟩
      simpa [ray, H, real_inner_smul_left, real_inner_self_eq_norm_sq, he] using ht
    have := closure_mono hr (image_closure_subset_closure_image hcont (mem_image_of_mem ray h0))
    simpa [ray] using this
  let U := interior C ∩ {x : E | 0 < g x}
  have hu : IsOpen U := isOpen_interior.inter (isOpen_lt continuous_const hg.continuous)
  have hpu : p ∈ U := ⟨hp, show 0 < g p from hfg (interior_subset hp) ▸ hfp⟩
  have hcl : p ∈ closure ((U ∩ H) ∩ D) :=
    closure_minimal (hd.open_subset_closure_inter (hu.inter ho)) isClosed_closure
      (hu.inter_closure ⟨hpu, hc⟩)
  obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.mp hcl
  refine ⟨y, hlim, fun j ↦ ?_⟩
  obtain ⟨⟨⟨hj, hpos⟩, hh⟩, hdiff⟩ := hy j
  refine ⟨hj, hh, (hfg (interior_subset hj)) ▸ hpos, hdiff.congr_of_eventuallyEq ?_⟩
  exact Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hj) hfg

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.NonTripodSlope
section
/-! # A nondegenerate hinge in a non-tripod triangle

On a unit-speed side, the two reverse triangle inequalities give two affine
lower bounds for the distance to the opposite vertex. If both bounds are
strict at an interior point, the secants to the endpoints trap a derivative
strictly between minus one and one. This is the analytic step in the
non-tree-to-plane implication of the row-ordered circuit dichotomy.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set
open scoped Topology

/-- An interior defect in the tripod distance formula supplies a positive
distance with derivative of absolute value strictly less than one. -/
theorem exists_nonunit_slope {f : ℝ → ℝ} {L t : ℝ}
    (hlip : LipschitzOnWith 1 f (Icc 0 L)) (hcv : ConvexOn ℝ (Icc 0 L) f)
    (ht : t ∈ Ioo 0 L) (htpos : 0 < f t)
    (hleft : f 0 - t < f t) (hright : f L - (L - t) < f t) :
    ∃ y ∈ Ioo 0 L, 0 < f y ∧ DifferentiableAt ℝ f y ∧ |deriv f y| < 1 := by
  have hit : t ∈ interior (Icc 0 L) := by simpa only [interior_Icc] using ht
  obtain ⟨Y, hY, hprop⟩ := exists_differentiable_seq_above_facet hlip hit htpos
    (e := (1 : ℝ)) (by simp)
  have hyin (j : ℕ) : Y j ∈ Ioo 0 L := by simpa only [interior_Icc] using (hprop j).1
  have hcont := hlip.continuousOn.continuousAt (mem_interior_iff_mem_nhds.mp hit)
  have hf := hcont.tendsto.comp hY
  have hl := (tendsto_const_nhds.sub hY).eventually_lt hf hleft
  have hr := (tendsto_const_nhds.sub (tendsto_const_nhds.sub hY)).eventually_lt hf hright
  obtain ⟨j, hjl, hjr⟩ := (hl.and hr).exists
  have hy := hyin j
  have hL := (lt_trans hy.1 hy.2).le
  have hd := (hprop j).2.2.2
  refine ⟨Y j, hy, (hprop j).2.2.1, hd, abs_lt.mpr ⟨?_, ?_⟩⟩
  · apply lt_of_lt_of_le _ (hcv.slope_le_deriv (left_mem_Icc.mpr hL) (show Y j ∈ Icc 0 L from ⟨hy.1.le, hy.2.le⟩)
      hy.1 hd)
    rw [slope_def_field, sub_zero, lt_div_iff₀ hy.1]
    change f 0 - Y j < f (Y j) at hjl
    linarith
  · apply lt_of_le_of_lt (hcv.deriv_le_slope (show Y j ∈ Icc 0 L from ⟨hy.1.le, hy.2.le⟩) (right_mem_Icc.mpr hL)
      hy.2 hd) _
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hy.2)]
    change f L - (L - Y j) < f (Y j) at hjr
    linarith

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Exterior.Signs
section
/-! # Signs of exterior creation and contraction on subset coordinates -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Exterior

variable (K : Type*) [CommRing K] {Q : ℕ}

/-- Sign for inserting or removing an index in the ordered exterior monomial. -/
def sign (i : Fin Q) (S : Finset (Fin Q)) : K :=
  (-1) ^ (S.filter (· < i)).card

@[simp] theorem sign_sq (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i S * sign K i S = 1 := by
  simp [sign, ← mul_pow]

@[simp] theorem sign_erase_self (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i (S.erase i) = sign K i S := by
  simp [sign, Finset.filter_erase]

@[simp] theorem sign_insert_self (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i (insert i S) = sign K i S := by
  simp [sign, Finset.filter_insert]

theorem sign_insert (i j : Fin Q) (S : Finset (Fin Q)) (hi : i ∉ S) :
    sign K j (insert i S) = if i < j then -sign K j S else sign K j S := by
  by_cases h : i < j <;> simp [sign, Finset.filter_insert, h, hi, pow_succ]

/-- The two orders of creation at one index and contraction at another
give opposite coefficients, including in characteristic two. -/
theorem sign_cancel {i j : Fin Q} {S : Finset (Fin Q)} (hij : i ≠ j)
    (hi : i ∉ S) (hj : j ∈ S) :
    sign K i S * sign K j (insert i S) + sign K j S * sign K i (S.erase j) = 0 := by
  have he := sign_insert K j i (S.erase j) (Finset.notMem_erase j S)
  rw [Finset.insert_erase hj] at he
  rw [sign_insert K i j S hi]
  rcases lt_or_gt_of_ne hij with h | h
  · simp only [h, not_lt_of_gt h, ite_true, ite_false] at he ⊢
    rw [he]
    ring
  · simp only [h, not_lt_of_gt h, ite_true, ite_false] at he ⊢
    rw [he]
    ring

end Exterior

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Exterior.Exterior
section
/-!
# Creation and contraction in the ordered subset basis

The two orders of creation and contraction give the identity in the
wire-transport appendix, over any commutative ring.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Exterior

open scoped BigOperators

/-- Ordered exterior basis of degree `b` on `Q` generators. -/
abbrev Level (Q b : ℕ) := {S : Finset (Fin Q) // S.card = b}

theorem card_level (Q b : ℕ) : Fintype.card (Level Q b) = Q.choose b := by
  simp [Level, Fintype.card_finset_len]

variable (K : Type*) [CommRing K] {Q b : ℕ}

/-- Matrix of left exterior multiplication by the `i`th coordinate vector. -/
def create (i : Fin Q) : Matrix (Level Q (b + 1)) (Level Q b) K :=
  fun U S => if i ∉ S.val ∧ U.val = insert i S.val then sign K i S.val else 0

/-- Matrix of contraction with the `j`th dual coordinate vector. -/
def contract (j : Fin Q) : Matrix (Level Q b) (Level Q (b + 1)) K :=
  fun R S => if j ∈ S.val ∧ R.val = S.val.erase j then sign K j S.val else 0

private theorem contract_create_entry (i j : Fin Q) (R S : Level Q b) :
    (contract (b := b) K j * create (b := b) K i) R S =
      if i ∉ S.val ∧ j ∈ insert i S.val ∧ R.val = (insert i S.val).erase j then
        sign K i S.val * sign K j (insert i S.val) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : i ∈ S.val
  · simp [create, hi]
  let U : Level Q (b + 1) := ⟨insert i S.val, by simp [hi, S.property]⟩
  rw [Finset.sum_eq_single U]
  · dsimp [U, create, contract]
    split_ifs <;> simp_all [mul_comm]
  · intro V _ hV
    have hne : V.val ≠ insert i S.val := fun h => hV (Subtype.ext h)
    simp [create, hne]
  · simp

private theorem create_contract_entry (i j : Fin Q) (R S : Level Q (b + 1)) :
    (create (b := b) K i * contract (b := b) K j) R S =
      if j ∈ S.val ∧ i ∉ S.val.erase j ∧ R.val = insert i (S.val.erase j) then
        sign K j S.val * sign K i (S.val.erase j) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hj : j ∈ S.val
  · let U : Level Q b := ⟨S.val.erase j, by rw [Finset.card_erase_of_mem hj, S.property]; rfl⟩
    rw [Finset.sum_eq_single U]
    · dsimp [U, create, contract]
      split_ifs <;> simp_all [mul_comm]
    · intro V _ hV
      have hne : V.val ≠ S.val.erase j := fun h => hV (Subtype.ext h)
      simp [contract, hne]
    · simp
  · simp [contract, hj]

/-- The creation/contraction anticommutator on degree `b + 1`. Its two
summands factor through degrees `b + 2` and `b` respectively. -/
theorem anticommutator (i j : Fin Q) :
    contract K j * create K i + create K i * contract K j =
      (if i = j then 1 else 0 : Matrix (Level Q (b + 1)) (Level Q (b + 1)) K) := by
  ext R S
  rw [Matrix.add_apply, contract_create_entry, create_contract_entry]
  by_cases hij : i = j
  · subst j
    by_cases hi : i ∈ S.val
    · simp [hi, Finset.insert_erase hi, Matrix.one_apply,
        Subtype.ext_iff]
    · simp [hi, Finset.erase_insert hi, Matrix.one_apply,
        Subtype.ext_iff]
  · have hji := Ne.symm hij
    by_cases hi : i ∈ S.val <;> by_cases hj : j ∈ S.val
    all_goals simp [hij, hji, hi, hj, Finset.erase_insert_of_ne hij]
    by_cases he : R.val = insert i (S.val.erase j)
    · simpa [he] using sign_cancel K hij hi hj
    · simp [he]

/-- Splitting a marked coefficient vector into the two exterior orders
introduces a diagonal pair of basis labels. -/
theorem split_coeff (v : Fin Q → K) (i : Fin Q) (R S : Level Q (b + 1)) :
    (∑ j, (contract (b := b + 1) K j * create (b := b + 1) K i) R S * v j) +
      (∑ j, (create (b := b) K i * contract (b := b) K j) R S * v j) =
        (if R = S then 1 else 0) * v i := by
  rw [← Finset.sum_add_distrib]
  simp_rw [← add_mul, ← Matrix.add_apply]
  simp_rw [anticommutator]
  rw [Finset.sum_eq_single i]
  · simp [Matrix.one_apply]
  · intro j _ hji
    simp [Ne.symm hji]
  · simp

end Exterior

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.DepthLimit
section
/-! # The two limits in the exterior split tree

At depth `a`, the tree has `2 ^ a` leaves. The resulting factor costs
`a * log 2 / log q` in the exponent and vanishes as the wire dimension
`q` grows. The remaining width error vanishes as the split depth grows.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Real
open scoped Topology

/-- Finite logarithmic bound for a wire whose normalized leaves have common
exponent bound `b` at depth `a`. -/
theorem relocation_depth_log_bound {q d b : ℝ} (hq : 1 < q) (a : ℕ)
    (h : q ^ d ≤ (2 : ℝ) ^ a * q ^ b) :
    d ≤ b + a * log 2 / log q := by
  have hq₀ : 0 < q := zero_lt_one.trans hq
  have hl := Real.log_le_log (Real.rpow_pos_of_pos hq₀ _) h
  rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hq₀ _).ne',
    Real.log_pow, Real.log_rpow hq₀, Real.log_rpow hq₀] at hl
  have : d - b ≤ a * log 2 / log q :=
    (le_div_iff₀ (Real.log_pos hq)).2 (by linarith only [hl])
  linarith only [this]

/-- For each fixed split depth the leaf-count factor disappears as the
integer wire dimension grows. The error may depend on the depth. -/
theorem relocation_fixed_depth_bound {d b : ℝ} (a : ℕ) {err : ℕ → ℝ}
    (herr : Tendsto err atTop (𝓝 0))
    (h : ∀ᶠ q : ℕ in atTop, (q : ℝ) ^ d ≤ (2 : ℝ) ^ a * (q : ℝ) ^ (b + err q)) :
    d ≤ b := by
  have hlog : Tendsto (fun q : ℕ ↦ log (q : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hcount : Tendsto (fun q : ℕ ↦ a * log 2 / log (q : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have hlim : Tendsto (fun q : ℕ ↦ b + err q + a * log 2 / log (q : ℝ)) atTop (𝓝 b) := by
    simpa using (herr.const_add b).add hcount
  apply ge_of_tendsto hlim
  filter_upwards [h, eventually_gt_atTop 1] with q hq hq₁
  exact relocation_depth_log_bound (by exact_mod_cast hq₁) a hq

/-- For a fixed finite set of leaves, their individual exponent errors can
be replaced by one vanishing error. The sum of the normalized values then
has a prefactor equal to the number of leaves. -/
theorem relocation_leaf_sum_bound {ι : Type*} [Fintype ι] (v : ι → ℕ → ℝ) {b : ℝ}
    (h : ∀ i, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ q : ℕ in atTop, v i q ≤ (q : ℝ) ^ (b + e q)) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ q : ℕ in atTop, ∑ i, v i q ≤ Fintype.card ι * (q : ℝ) ^ (b + e q) := by
  classical
  choose err herr hleaf using h
  refine ⟨fun q ↦ ∑ i, |err i q|, ?_, ?_⟩
  · simpa using tendsto_finsetSum Finset.univ (fun i _ ↦ (herr i).abs)
  filter_upwards [eventually_all.mpr hleaf, eventually_ge_atTop 1] with q hq hq₁
  calc
    _ ≤ ∑ _i : ι, (q : ℝ) ^ (b + ∑ j, |err j q|) := by
      apply Finset.sum_le_sum
      intro i _
      have hei : err i q ≤ ∑ j, |err j q| := (le_abs_self _).trans
        (Finset.single_le_sum (fun j _ ↦ abs_nonneg (err j q)) (Finset.mem_univ i))
      exact (hq i).trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq₁)
        (add_le_add_right hei b))
    _ = _ := by simp

/-- Letting the depth grow removes the width loss from repeated halving. -/
theorem relocation_width_limit {d B w : ℝ}
    (h : ∀ a : ℕ, d ≤ B + w / (2 : ℝ) ^ a) : d ≤ B := by
  have hw : Tendsto (fun a : ℕ ↦ w / (2 : ℝ) ^ a) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  exact ge_of_tendsto' (by simpa using hw.const_add B) h

/-- A path with error at most `ε` per split loses at most `a * ε`.
This bound at every positive tolerance and depth gives the exact inequality. -/
theorem relocation_depth_slack_limit {d B w : ℝ}
    (h : ∀ (a : ℕ) (ε : ℝ), 0 < ε → d ≤ B + w / (2 : ℝ) ^ a + a * ε) : d ≤ B := by
  apply relocation_width_limit (w := w)
  intro a
  have he : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  apply ge_of_tendsto' (by simpa using (he.const_mul (a : ℝ)).const_add (B + w / (2 : ℝ) ^ a))
  intro n
  exact h a _ (by positivity)

/-- The root exponent is bounded by the coupling cost if the finite split
bounds hold at every depth, with a vanishing dimension error for each depth. -/
theorem relocation_iterated_depth_bound {d B w : ℝ}
    (h : ∀ a : ℕ, ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ q : ℕ in atTop, (q : ℝ) ^ d ≤
        (2 : ℝ) ^ a * (q : ℝ) ^ (B + w / (2 : ℝ) ^ a + err q)) :
    d ≤ B := by
  apply relocation_width_limit (w := w)
  intro a
  obtain ⟨err, herr, hq⟩ := h a
  exact relocation_fixed_depth_bound a herr hq

end SpectralBooks
end LinearAlgebra
end OAI
end
