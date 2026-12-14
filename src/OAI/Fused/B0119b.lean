-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.VPVNP.ShiftedBlocks
import OAI.Fused.B0070x0
import Mathlib.Data.Fintype.EquivFin
import OAI.Fused.B0010
import OAI.Fused.B0077x1
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.SeparationQuotient.Basic

-- SOURCE OAI.Computability.VPVNP.ShiftedCrossing
section
/-!
# Integral factorizations for the two-wire crossing tensor

The wire labels are numbered from zero, and each of the two summands has its
own number of factor coordinates. The four integer arrays can be reduced into
any field without changing either cut.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open Filter
open scoped BigOperators Topology

/-- Two integral matrix factorizations, one on each of the two cuts of the
product of the two identity wires. -/
structure IntegralCrossing (x y plus minus : ℕ) where
  /-- The integer factor indexed by the first operator index `i` and output state `α` on the
  forward cut. -/
  leftPlus : Fin plus → Fin x → Fin y → ℤ
  /-- The integer factor indexed by the second operator index `j` and input state `β` on the
  forward cut. -/
  rightPlus : Fin plus → Fin x → Fin y → ℤ
  /-- The integer factor indexed by the first operator index `i` and input state `β` on the
  reversed cut. -/
  leftMinus : Fin minus → Fin x → Fin y → ℤ
  /-- The integer factor indexed by the second operator index `j` and output state `α` on the
  reversed cut. -/
  rightMinus : Fin minus → Fin x → Fin y → ℤ
  identity : ∀ i j α β,
    ∑ k, leftPlus k i α * rightPlus k j β + ∑ k, leftMinus k i β * rightMinus k j α =
      (if i = j then 1 else 0) * (if α = β then 1 else 0)

private noncomputable def padded {K X Y : Type*} [Fintype K] (r : ℕ)
    (f : K → X → Y → ℤ) (k : Fin r) (x : X) (y : Y) : ℤ :=
  if h : k.val < Fintype.card K then f ((Fintype.equivFin K).symm ⟨k.val, h⟩) x y else 0

private theorem padded_contraction {K X Y : Type*} [Fintype K] {r : ℕ}
    (hr : Fintype.card K ≤ r) (f g : K → X → Y → ℤ) (i j : X) (α β : Y) :
    ∑ k, padded r f k i α * padded r g k j β = ∑ k, f k i α * g k j β := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Fin.sum_trunc (hf := fun k => by simp [padded, Fin.natAdd])]
  simpa [padded] using (Fintype.equivFin K).symm.sum_comp (fun k => f k i α * g k j β)

/-- Convert the state and factor indices of an integral crossing to numbered
wires, padding each cut independently to its prescribed bound. -/
theorem integralCrossing_of_factors {X Y K L : Type*}
    [Fintype X] [Fintype Y] [Fintype K] [Fintype L] [DecidableEq X] [DecidableEq Y]
    {x y plus minus : ℕ} (hx : Fintype.card X = x) (hy : Fintype.card Y = y)
    (hk : Fintype.card K ≤ plus) (hl : Fintype.card L ≤ minus)
    (a b : K → X → Y → ℤ) (c d : L → X → Y → ℤ)
    (h : ∀ i j α β, ∑ k, a k i α * b k j β + ∑ k, c k i β * d k j α =
      (if i = j then 1 else 0) * (if α = β then 1 else 0)) :
    Nonempty (IntegralCrossing x y plus minus) := by
  let ex := (Fintype.equivFinOfCardEq hx).symm
  let ey := (Fintype.equivFinOfCardEq hy).symm
  refine ⟨⟨fun k i α => padded _ a k (ex i) (ey α),
    fun k j β => padded _ b k (ex j) (ey β), fun k i β => padded _ c k (ex i) (ey β),
    fun k j α => padded _ d k (ex j) (ey α), ?_⟩⟩
  intro i j α β
  rw [padded_contraction hk, padded_contraction hl, h]
  simp

/-- The same four integer factors give a decomposition of the two identity
wires over every field with the indicated flattening rank bounds. The first
tensor is flattened on `(i,α)|(j,β)` and the second on `(i,β)|(j,α)`. -/
theorem IntegralCrossing.flatteningRanks {x y plus minus : ℕ}
    (f : IntegralCrossing x y plus minus) (R : Type*) [Field R] :
    ∃ P M : Matrix (Fin x × Fin y) (Fin x × Fin y) R,
      P.rank ≤ plus ∧ M.rank ≤ minus ∧ ∀ i j α β,
        P (i,α) (j,β) + M (i,β) (j,α) =
          (if i = j then 1 else 0) * (if α = β then 1 else 0) := by
  let P : Matrix (Fin x × Fin y) (Fin x × Fin y) R :=
    fun a b => (↑(∑ k, f.leftPlus k a.1 a.2 * f.rightPlus k b.1 b.2) : R)
  let M : Matrix (Fin x × Fin y) (Fin x × Fin y) R :=
    fun a b => (↑(∑ k, f.leftMinus k a.1 a.2 * f.rightMinus k b.1 b.2) : R)
  refine ⟨P, M, ?_, ?_, ?_⟩
  · simpa only [Fintype.card_fin] using
      factorization_rank (R := R) (fun k (p : Fin x × Fin y) => f.leftPlus k p.1 p.2)
        (fun k (p : Fin x × Fin y) => f.rightPlus k p.1 p.2)
  · simpa only [Fintype.card_fin] using
      factorization_rank (R := R) (fun k (p : Fin x × Fin y) => f.leftMinus k p.1 p.2)
        (fun k (p : Fin x × Fin y) => f.rightMinus k p.1 p.2)
  · intro i j α β
    dsimp only [P, M]
    rw [← Int.cast_add, f.identity]
    simp only [Int.cast_mul, apply_ite Int.cast, Int.cast_one, Int.cast_zero]


/-- Finite, integer form of the shifted crossing in doubled energy units.
The first wire omits the empty state, and the intermediate cutoffs differ by
twice the Laurent coefficient shift. -/
theorem integral_shifted_crossing (H E : ℕ) (s : ℤ) :
    Nonempty (IntegralCrossing (cutoffCount H - 1) (cutoffCount E)
      ((H+1)^4 * cutoffCount ((E : ℤ) + H + 2*s).toNat)
      ((H+1)^4 * cutoffCount ((E : ℤ) + H - 2*s).toNat)) := by
  let B := (2*(-s-1)).natAbs
  let N := E + B + H + 4
  have hs : |2*(-s-1)| ≤ (B : ℤ) := by simp [B]
  obtain ⟨a, b, c, d, hid⟩ := finiteShiftedCrossing N B H E s (by dsimp [N]; omega)
    (by dsimp [N]; omega) hs
  have bound (v : ℤ) : Fintype.card (BlockCoordinates H H (CrossingCutoff N v)) ≤
      (H+1)^4 * cutoffCount v.toNat := by
    apply (blockCoordinates_card_le H H (CrossingCutoff N v)).trans
    apply Nat.mul_le_mul _ (modeCutoff_card_le N v)
    calc
      H * (H+1)^3 ≤ (H+1) * (H+1)^3 := Nat.mul_le_mul_right _ (by omega)
      _ = (H+1)^4 := by ring
  exact integralCrossing_of_factors (crossingState_card H) (modeCutoff_card_eq N E (by dsimp [N]; omega))
    (bound _) (bound _) a b c d hid

/-- Theorem 3.1 of *VP and VNP differ over every field*. For two prescribed
wire rates and one signed shift, the same integer tensors work over every field.
The limits of the two factor bounds are distinct when the shift is nonzero.
The ordinary flattening ranks follow from `IntegralCrossing.flatteningRanks`. -/
theorem shiftedCrossing (t u δ : ℝ) (ht : 0 < t) (hu : 0 < u)
    (hlo : -(t^2+u^2) < δ) (hhi : δ < t^2+u^2) :
    ∃ x y plus minus : ℕ → ℕ,
      Tendsto (fun n : ℕ => Real.logb 2 (x n) / n) atTop (𝓝 t) ∧
      Tendsto (fun n : ℕ => Real.logb 2 (y n) / n) atTop (𝓝 u) ∧
      Tendsto (fun n : ℕ => Real.logb 2 (plus n) / n) atTop (𝓝 (Real.sqrt (t^2+u^2+δ))) ∧
      Tendsto (fun n : ℕ => Real.logb 2 (minus n) / n) atTop (𝓝 (Real.sqrt (t^2+u^2-δ))) ∧
      ∀ n, Nonempty (IntegralCrossing (x n) (y n) (plus n) (minus n)) := by
  obtain ⟨hx, hy, hr⟩ := shiftedCrossing_rates t u δ ht hu hlo hhi
  refine ⟨_, _, crossingFactorBound t u δ true, crossingFactorBound t u δ false,
    hx, hy, hr true, hr false, ?_⟩
  intro n
  simpa only [crossingFactorBound, Bool.false_eq_true, ↓reduceIte, add_comm
    (crossingEnergy t n : ℤ) (crossingEnergy u n : ℤ)] using
      integral_shifted_crossing (crossingEnergy t n) (crossingEnergy u n) (crossingShift δ n)

end Crossing

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.CrossingPlacement
section
/-!
# Placing the two crossing wires at tensor parties

The four roles in Lemma 3.2 are the positive and negative endpoints of the two
wires. An arbitrary map from roles to parties may put several endpoints at one
party. Its local basis retains a coordinate for each role at that party.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open VPVNP.WireTensor
open scoped BigOperators

/-- The two copies of `Bool` label the two wires. On either wire, `false` is
the positive endpoint and `true` is the negative endpoint. -/
abbrev Terminal := Bool ⊕ Bool

/-- Basis label carried by each terminal. -/
abbrev terminalBasis (x y : ℕ) : Terminal → Type
  | .inl _ => Fin x
  | .inr _ => Fin y

instance (x y : ℕ) (r : Terminal) : Fintype (terminalBasis x y r) := by
  cases r <;> exact inferInstanceAs (Fintype (Fin _))

variable {x y plus minus : ℕ} {J k : Type*}

/-- The first ordinary summand uses the cut pairing equal endpoint signs. -/
def plusArray (k : Type*) [Ring k] (f : IntegralCrossing x y plus minus) :
    WireTensor.Array k (terminalBasis x y) := fun z =>
  ∑ a, (f.leftPlus a (z (.inl false)) (z (.inr false)) : k) *
    (f.rightPlus a (z (.inl true)) (z (.inr true)) : k)

/-- The second ordinary summand pairs opposite endpoint signs. -/
def minusArray (k : Type*) [Ring k] (f : IntegralCrossing x y plus minus) :
    WireTensor.Array k (terminalBasis x y) := fun z =>
  ∑ a, (f.leftMinus a (z (.inl false)) (z (.inr true)) : k) *
    (f.rightMinus a (z (.inl true)) (z (.inr false)) : k)

/-- The chosen integral crossing factors sum to the product of the two
Kronecker deltas in any coefficient ring. -/
theorem plusArray_add_minusArray [Ring k] (f : IntegralCrossing x y plus minus)
    (z : (r : Terminal) → terminalBasis x y r) :
    plusArray k f z + minusArray k f z =
      (if (z (.inl false) : Fin x) = z (.inl true) then 1 else 0) *
      (if (z (.inr false) : Fin y) = z (.inr true) then 1 else 0) := by
  simpa only [plusArray, minusArray, map_add, map_mul, map_sum, apply_ite (Int.castRingHom k),
    map_one, map_zero, Int.coe_castRingHom] using congrArg (Int.castRingHom k)
    (f.identity (z (.inl false)) (z (.inl true)) (z (.inr false)) (z (.inr true)))

variable [Fintype J] [CommRing k]

/-- Product of the two identity wires at the designated parties. -/
noncomputable def terminalWires (p : Terminal → J) (x y : ℕ) : Tensor k J :=
  tensorProduct (wire (p (.inl false)) (p (.inl true)) (Fin x))
    (wire (p (.inr false)) (p (.inr true)) (Fin y))

private def terminalEquiv (p : Terminal → J) (x y : ℕ) (j : J) :
    (terminalWires (k := k) p x y).Basis j ≃
      ((r : Terminal) → j = p r → terminalBasis x y r) where
  toFun w
    | .inl false => w.1.1
    | .inl true => w.1.2
    | .inr false => w.2.1
    | .inr true => w.2.2
  invFun z := ((z (.inl false), z (.inl true)), z (.inr false), z (.inr true))
  left_inv _ := rfl
  right_inv z := by funext r; rcases r with (_ | _) | (_ | _) <;> rfl

/-- The direct sum of the two placed ordinary summands locally restricts to
the two-wire tensor. This covers arbitrary coincidences among all terminals. -/
theorem placed_crossing_restricts (p : Terminal → J) (f : IntegralCrossing x y plus minus) :
    Restricts (directSum (placedTensor p (terminalBasis x y) (plusArray k f))
      (placedTensor p (terminalBasis x y) (minusArray k f))) (terminalWires p x y) := by
  let P := placedTensor p (terminalBasis x y) (plusArray k f)
  let M := placedTensor p (terminalBasis x y) (minusArray k f)
  apply (directSum_restricts_add P.coeff M.coeff).trans
  apply (restricts_of_reindex (fun j => terminalEquiv p x y j) _).1
  intro z
  let coords : (r : Terminal) → terminalBasis x y r :=
    fun r => terminalEquiv p x y (p r) (z (p r)) r rfl
  change (terminalWires p x y).coeff z = plusArray k f coords + minusArray k f coords
  rw [plusArray_add_minusArray]
  have hxPlus : coords (.inl false) = (z (p (.inl false))).1.1 rfl := rfl
  have hxMinus : coords (.inl true) = (z (p (.inl true))).1.2 rfl := rfl
  have hyPlus : coords (.inr false) = (z (p (.inr false))).2.1 rfl := rfl
  have hyMinus : coords (.inr true) = (z (p (.inr true))).2.2 rfl := rfl
  simp only [terminalWires, tensorProduct, wire, hxPlus, hxMinus, hyPlus, hyMinus]
  split_ifs <;> simp_all

/-- Side of the two-center cut. The second cut reverses the ends of the Y wire. -/
def cutSide (flipY : Bool) : Terminal → Bool
  | .inl b => b
  | .inr b => b.xor flipY

/-- The four terminal wires to their respective centers and the wire carrying
the factorization index between the two centers. -/
noncomputable def crossingNetwork (p : Terminal → J) (center : Bool → J)
    (flipY : Bool) (x y rank : ℕ) : Tensor k J :=
  wireNetwork (cutSource p center) (cutTarget (cutSide flipY) center)
    (cutBasis (terminalBasis x y) (Fin rank))

/-- Realize the two shifted factors at independently placed pairs of centers.
A local restriction of the direct sum of the two wire networks gives the two
original identity wires at the four terminals. -/
theorem crossingNetworks_restricts (p : Terminal → J) (centerPlus centerMinus : Bool → J)
    (f : IntegralCrossing x y plus minus) :
    Restricts (directSum (crossingNetwork p centerPlus false x y plus)
      (crossingNetwork p centerMinus true x y minus)) (terminalWires (k := k) p x y) := by
  apply Restricts.trans _ (placed_crossing_restricts p f)
  apply directSum_restricts
  · exact cutFactorization_restricts p (cutSide false) centerPlus (terminalBasis x y) (Fin plus)
      (fun z a => (f.leftPlus a (z (.inl false) rfl) (z (.inr false) rfl) : k))
      (fun z a => (f.rightPlus a (z (.inl true) rfl) (z (.inr true) rfl) : k))
  · exact cutFactorization_restricts p (cutSide true) centerMinus (terminalBasis x y) (Fin minus)
      (fun z a => (f.leftMinus a (z (.inl false) rfl) (z (.inr true) rfl) : k))
      (fun z a => (f.rightMinus a (z (.inl true) rfl) (z (.inr false) rfl) : k))

end Crossing

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.CrossingSpectralBound
section
/-!
# Spectral bounds for the two shifted crossing cuts

Section 3.2 of *VP and VNP differ over every field* places four terminals and
two pairs of auxiliary centers at a single spectral point. The two cuts have
independent ranks. This file derives the numerical inequality in the wire
distances from the integral factors and local restrictions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open VPVNP.WireTensor
open scoped NNReal

variable {k J : Type*} [Field k] [Fintype J] (F : SpectralPoint k J)
variable {x y plus minus : ℕ}

/-- The sum of the spectral values of the two cut networks bounds the value
of the original wires, including when some of the wire dimensions vanish. -/
theorem crossing_value_le (p : Terminal → J) (cp cm : Bool → J)
    (f : IntegralCrossing x y plus minus) :
    F.value (terminalWires p x y) ≤ F.value (crossingNetwork p cp false x y plus) +
      F.value (crossingNetwork p cm true x y minus) :=
  (F.monotone (crossingNetworks_restricts p cp cm f)).trans_eq (F.value_directSum _ _)

private theorem card_fin_instance (n : ℕ) (inst : Fintype (Fin n)) :
    @Fintype.card (Fin n) inst = n := by
  exact (@Fintype.card_congr _ _ inst (Fin.fintype n) (Equiv.refl _)).trans (Fintype.card_fin n)

/-- The four terminal wires and one rank wire give the cost of either cut.
Reversing the second wire exchanges its assignments to the two centers. -/
theorem crossingNetwork_value (p : Terminal → J) (c : Bool → J) (flipY : Bool) {rank : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hr : 0 < rank) :
    (F.value (crossingNetwork p c flipY x y rank) : ℝ) =
      (x : ℝ) ^ (F.wireDistance (p (.inl false)) (c false) +
        F.wireDistance (p (.inl true)) (c true)) *
      (y : ℝ) ^ (F.wireDistance (p (.inr flipY)) (c false) +
        F.wireDistance (p (.inr (!flipY))) (c true)) *
      (rank : ℝ) ^ F.wireDistance (c false) (c true) := by
  have hx' : 0 < (x : ℝ) := Nat.cast_pos.mpr hx
  have hy' : 0 < (y : ℝ) := Nat.cast_pos.mpr hy
  let dims : Option Terminal → ℕ
    | none => rank
    | some (.inl _) => x
    | some (.inr _) => y
  have hcard (e : Option Terminal) :
      Fintype.card (cutBasis (terminalBasis x y) (Fin rank) e) = dims e := by
    rcases e with _ | (b | b) <;> exact card_fin_instance _ _
  unfold crossingNetwork
  rw [F.value_wireNetwork_eq_prod_rpow]
  · simp only [hcard, Fintype.prod_option, Fintype.prod_sum_type, Fintype.prod_bool]
    cases flipY <;>
      simp only [dims, cutSource, cutTarget, cutSide, Bool.xor_false, Bool.xor_true,
        Bool.not_true, Bool.not_false, Real.rpow_add hx', Real.rpow_add hy'] <;> ring
  · intro e
    rw [hcard]
    rcases e with _ | (b | b)
    · exact hr
    · exact hx
    · exact hy

/-- The spectral inequality used in the proof of norm rigidity. Both pairs
of centers and all four terminals may occupy arbitrary, even coincident,
parties at the same spectral point. The cut ranks need not agree. -/
theorem crossing_spectral_inequality (p : Terminal → J) (cp cm : Bool → J)
    (hx : 0 < x) (hy : 0 < y) (hp : 0 < plus) (hm : 0 < minus)
    (f : IntegralCrossing x y plus minus) :
    (x : ℝ) ^ F.wireDistance (p (.inl false)) (p (.inl true)) *
      (y : ℝ) ^ F.wireDistance (p (.inr false)) (p (.inr true)) ≤
    (x : ℝ) ^ (F.wireDistance (p (.inl false)) (cp false) +
      F.wireDistance (p (.inl true)) (cp true)) *
    (y : ℝ) ^ (F.wireDistance (p (.inr false)) (cp false) +
      F.wireDistance (p (.inr true)) (cp true)) *
    (plus : ℝ) ^ F.wireDistance (cp false) (cp true) +
    (x : ℝ) ^ (F.wireDistance (p (.inl false)) (cm false) +
      F.wireDistance (p (.inl true)) (cm true)) *
    (y : ℝ) ^ (F.wireDistance (p (.inr true)) (cm false) +
      F.wireDistance (p (.inr false)) (cm true)) *
    (minus : ℝ) ^ F.wireDistance (cm false) (cm true) := by
  have h := NNReal.coe_le_coe.mpr (crossing_value_le F p cp cm f)
  simpa only [terminalWires, F.value_tensorProduct, NNReal.coe_mul, NNReal.coe_add,
    F.value_wire_eq_rpow _ _ hx, F.value_wire_eq_rpow _ _ hy,
    crossingNetwork_value F p cp false hx hy hp, crossingNetwork_value F p cm true hx hy hm,
    Bool.not_true, Bool.not_false] using h

end Crossing

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.NormRigidity
section
/-!
# Norm rigidity from the shifted crossing

The two flattening bounds in Theorem 3.1 give a geometric inequality on the
cost of placing the auxiliary wire endpoints. This file derives Lemma 3.2's
inner-product conclusion from that inequality. If the dual quadratic bound
fails at smooth points, both costs strictly decrease along suitable directions.
Dense differentiability of the norm supplies supporting functionals and extends
the estimate to arbitrary vectors.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace NormRigidity

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The norm's derivative at the opposite vector is the opposite functional. -/
theorem norm_deriv_neg {y : E} {g : E →L[ℝ] ℝ} (hg : HasFDerivAt (‖·‖) g y) :
    HasFDerivAt (‖·‖) (-g) (-y) := by
  simpa using hg.hasFDerivAt_norm_smul_neg (show (-1 : ℝ) < 0 by norm_num)

private theorem normAlongMotion {x z : E} {f : E →L[ℝ] ℝ}
    (hf : HasFDerivAt (‖·‖) f x) :
    HasDerivAt (fun ε : ℝ => ‖x - ε • z‖) (-f z) 0 := by
  have hl : HasDerivAt (fun ε : ℝ => x - ε • z) (-z) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const z).const_sub x
  simpa [Function.comp_def] using hf.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)

/-- A negative derivative at zero forces a decrease for every sufficiently
small positive step, without any derivative assumptions away from zero. -/
theorem eventually_lt_of_deriv_neg {F : ℝ → ℝ} {d : ℝ}
    (hF : HasDerivAt F d 0) (hd : d < 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ε < F 0 := by
  filter_upwards [hF.tendsto_slope_zero_right.eventually (eventually_lt_nhds hd),
    self_mem_nhdsWithin] with ε hε hpos
  have hpos' : 0 < ε := hpos
  simp only [zero_add, smul_eq_mul] at hε
  by_contra! hle
  exact hε.not_ge (mul_nonneg (inv_nonneg.mpr hpos'.le) (sub_nonneg.mpr hle))

/-- A common movement of two endpoints decreases their weighted lengths even
after paying the linear cost for the new segment. -/
theorem weighted_norm_motion {x y : E} {f g : E →L[ℝ] ℝ}
    (hf : HasFDerivAt (‖·‖) f x) (hg : HasFDerivAt (‖·‖) g y)
    {t u b : ℝ} {z : E} (hlt : b * ‖z‖ < (t • f + u • g) z) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      t * ‖x - ε • z‖ + u * ‖y - ε • z‖ + ε * b * ‖z‖ < t * ‖x‖ + u * ‖y‖ := by
  have hF := (((normAlongMotion (z := z) hf).const_mul t).add
    ((normAlongMotion (z := z) hg).const_mul u)).add
    (((hasDerivAt_id' (0 : ℝ)).mul_const b).mul_const ‖z‖)
  have hd : t * (-f z) + u * (-g z) + 1 * b * ‖z‖ < 0 := by
    simp only [add_apply, smul_apply, smul_eq_mul] at hlt
    linarith
  simpa using eventually_lt_of_deriv_neg hF hd

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Norm derivatives approximate the norm from below in every direction. -/
theorem exists_norm_derivative_approx (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ (z : E) (f : E →L[ℝ] ℝ), HasFDerivAt (‖·‖) f z ∧
      f z = ‖z‖ ∧ ‖f‖ ≤ 1 ∧ ‖x‖ - ε ≤ f x := by
  obtain ⟨z, hz, hxz⟩ := (dense_differentiableAt_norm (E := E)).exists_dist_lt x (half_pos hε)
  change DifferentiableAt ℝ (‖·‖) z at hz
  let f := fderiv ℝ (fun v : E => ‖v‖) z
  have hf : ‖f‖ ≤ 1 := NNReal.coe_one ▸
    norm_fderiv_le_of_lipschitz ℝ (x₀ := z) lipschitzWith_one_norm
  refine ⟨z, f, hz.hasFDerivAt, hz.fderiv_norm_self, hf, ?_⟩
  have hfxz : f z - f x ≤ ‖z - x‖ := calc
    f z - f x = f (z - x) := (map_sub f z x).symm
    _ ≤ ‖f (z - x)‖ := _root_.le_abs_self _
    _ ≤ ‖f‖ * ‖z - x‖ := f.le_opNorm _
    _ ≤ 1 * ‖z - x‖ := mul_le_mul_of_nonneg_right hf (norm_nonneg _)
    _ = _ := one_mul _
  have hnxz : ‖x‖ - ‖z‖ ≤ ‖x - z‖ := norm_sub_norm_le x z
  rw [norm_sub_rev] at hfxz
  have hfz : f z = ‖z‖ := hz.fderiv_norm_self
  rw [dist_eq_norm] at hxz
  linarith

end

/-- The two crossing cuts use opposite partners at the terminal marked by `y`.
The central-wire costs are the two square roots in Theorem 3.1. -/
def CrossingPlacement (E : Type*) [NormedAddCommGroup E] : Prop :=
  ∀ (x y zp zm : E) (t u δ : ℝ), 0 < t → 0 < u →
    -(t^2 + u^2) < δ → δ < t^2 + u^2 →
    t * ‖x‖ + u * ‖y‖ ≤ max
      (t * ‖x - zp‖ + u * ‖y - zp‖ + Real.sqrt (t^2 + u^2 + δ) * ‖zp‖)
      (t * ‖x - zm‖ + u * ‖-y - zm‖ + Real.sqrt (t^2 + u^2 - δ) * ‖zm‖)

private theorem witness_of_lt_norm (F : E →L[ℝ] ℝ) (c : ℝ) (hc : 0 ≤ c) (hF : c < ‖F‖) :
    ∃ z : E, c * ‖z‖ < F z := by
  by_contra! hall
  apply (not_lt_of_ge (F.opNorm_le_bound hc ?_)) hF
  intro z
  rw [Real.norm_eq_abs, abs_le]
  have hn := hall (-z)
  rw [map_neg, norm_neg] at hn
  exact ⟨by linarith, hall z⟩

private theorem choose_displacement {S A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hA₂ : A^2 ≤ 2*S) (hB₂ : B^2 ≤ 2*S)
    (hbad : 2*S < A^2 + B^2) :
    ∃ δ : ℝ, -S < δ ∧ δ < S ∧ Real.sqrt (S+δ) < A ∧ Real.sqrt (S-δ) < B := by
  let δ := (A^2 - B^2) / 2
  have h₁ : -S < δ := by dsimp [δ]; linarith
  have h₂ : δ < S := by dsimp [δ]; linarith
  refine ⟨δ, h₁, h₂, ?_, ?_⟩
  · apply (Real.sqrt_lt' (by nlinarith : 0 < A)).mpr
    dsimp [δ]
    linarith
  · apply (Real.sqrt_lt' (by nlinarith : 0 < B)).mpr
    dsimp [δ]
    linarith

private theorem norm_smul_le_scalar (f : E →L[ℝ] ℝ) {t : ℝ} (ht : 0 ≤ t) (hf : ‖f‖ ≤ 1) :
    ‖t • f‖ ≤ t := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  simpa using (mul_le_mul_of_nonneg_left hf ht)

/-- A strict failure of the dual norm inequality yields simultaneous strict descent
directions for the two crossing costs. -/
theorem crossing_descent_directions (f g : E →L[ℝ] ℝ) {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1)
    (hbad : 2 * (t^2 + u^2) < ‖t • f + u • g‖^2 + ‖t • f - u • g‖^2) :
    ∃ (δ : ℝ) (zp zm : E), -(t^2+u^2) < δ ∧ δ < t^2+u^2 ∧
      Real.sqrt (t^2+u^2+δ)*‖zp‖ < (t • f + u • g) zp ∧
      Real.sqrt (t^2+u^2-δ)*‖zm‖ < (t • f - u • g) zm := by
  have hn := add_le_add (norm_smul_le_scalar f ht.le hf) (norm_smul_le_scalar g hu.le hg)
  have hquad : (t+u)^2 ≤ 2*(t^2+u^2) := by nlinarith only [sq_nonneg (t-u)]
  have hplus : ‖t • f + u • g‖ ≤ t+u := (norm_add_le _ _).trans hn
  have hminus : ‖t • f - u • g‖ ≤ t+u := (norm_sub_le _ _).trans hn
  obtain ⟨δ, hδl, hδr, hp, hm⟩ := choose_displacement (norm_nonneg _) (norm_nonneg _)
    ((pow_le_pow_left₀ (norm_nonneg _) hplus 2).trans hquad)
    ((pow_le_pow_left₀ (norm_nonneg _) hminus 2).trans hquad) hbad
  obtain ⟨zp, hzp⟩ := witness_of_lt_norm _ _ (Real.sqrt_nonneg _) hp
  obtain ⟨zm, hzm⟩ := witness_of_lt_norm _ _ (Real.sqrt_nonneg _) hm
  exact ⟨δ, zp, zm, hδl, hδr, hzp, hzm⟩

/-- A placement satisfying the crossing inequality forces the dual quadratic
estimate on any two derivatives of the norm, as in equation (3.1). -/
theorem dual_bound_of_placement (hp : CrossingPlacement E) (x y : E)
    (f g : E →L[ℝ] ℝ) (hf : HasFDerivAt (‖·‖) f x) (hg : HasFDerivAt (‖·‖) g y)
    (hf' : ‖f‖ ≤ 1) (hg' : ‖g‖ ≤ 1) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    ‖t • f + u • g‖^2 + ‖t • f - u • g‖^2 ≤ 2 * (t^2 + u^2) := by
  rcases ht.eq_or_lt with h | ht
  · subst t
    have hle := pow_le_pow_left₀ (norm_nonneg _) (norm_smul_le_scalar g hu hg') 2
    simpa only [zero_smul, zero_add, zero_sub, norm_neg, zero_pow (by decide : 2 ≠ 0), two_mul]
      using add_le_add hle hle
  rcases hu.eq_or_lt with h | hu
  · subst u
    have hle := pow_le_pow_left₀ (norm_nonneg _) (norm_smul_le_scalar f ht.le hf') 2
    simpa only [zero_smul, add_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), two_mul]
      using add_le_add hle hle
  by_contra! hbad
  obtain ⟨δ, zp, zm, hδl, hδr, hz, hw⟩ := crossing_descent_directions f g ht hu hf' hg' hbad
  have hw' : √(t^2 + u^2 - δ) * ‖zm‖ < (t • f + u • (-g)) zm := by
    simpa [sub_eq_add_neg] using hw
  have hnear : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, hplus, hminus⟩ :=
    (hnear.and ((weighted_norm_motion hf hg hz).and
      (weighted_norm_motion hf (norm_deriv_neg hg) hw'))).exists
  have hpos : 0 < ε := hε
  have hplacement := hp x y (ε • zp) (ε • zm) t u δ ht hu hδl hδr
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hpos] at hplacement
  rw [norm_neg] at hminus
  rw [le_max_iff] at hplacement
  rcases hplacement with h | h <;> linarith

section

private theorem eval_le_squares (f : E →L[ℝ] ℝ) (x : E) :
    f x ≤ ‖f‖ ^ 2 / 4 + ‖x‖ ^ 2 := by
  have h := (le_abs_self (f x)).trans (f.le_opNorm x)
  nlinarith only [h, sq_nonneg (‖f‖ - 2 * ‖x‖)]

variable (D : Set (E →L[ℝ] ℝ))
    (hD : ∀ x : E, ∀ ε : ℝ, 0 < ε → ∃ f ∈ D, ‖f‖ ≤ 1 ∧ ‖x‖ - ε ≤ f x)
    (hdual : ∀ f ∈ D, ∀ g ∈ D, ∀ t u : ℝ, 0 ≤ t → 0 ≤ u →
      ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ 2 * (t ^ 2 + u ^ 2))

include hD hdual in
/-- The two dual combinations bound the weighted evaluations at `a + b` and `a - b`.
Approximate support functionals then give the upper half of the parallelogram law. -/
theorem parallelogram_le_of_dual_bound (a b : E) :
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  let t := ‖a + b‖
  let u := ‖a - b‖
  have ht : 0 ≤ t := norm_nonneg _
  have hu : 0 ≤ u := norm_nonneg _
  change t ^ 2 + u ^ 2 ≤ _
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ := ε / (2 * (t + u) + 1)
  have hpos : 0 < 2 * (t + u) + 1 := by linarith
  have hδ : 0 < δ := div_pos hε hpos
  have hscale : δ * (2 * (t + u) + 1) = ε := div_mul_cancel₀ ε hpos.ne'
  obtain ⟨f, hf, _, hfx⟩ := hD (a + b) δ hδ
  obtain ⟨g, hg, _, hgy⟩ := hD (a - b) δ hδ
  change t - δ ≤ f (a + b) at hfx
  change u - δ ≤ g (a - b) at hgy
  have happrox := add_le_add (mul_le_mul_of_nonneg_left hfx ht)
    (mul_le_mul_of_nonneg_left hgy hu)
  have heval := add_le_add (eval_le_squares (t • f + u • g) a)
    (eval_le_squares (t • f - u • g) b)
  simp only [map_add, map_sub] at happrox
  simp only [add_apply, sub_apply,
    smul_apply, smul_eq_mul] at heval
  linarith only [happrox, heval, hdual f hf g hg t u ht hu, hscale, hδ]

include hD hdual in
/-- Applying the upper parallelogram estimate to the sum and difference gives equality. -/
theorem parallelogram_of_dual_bound (a b : E) :
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  apply le_antisymm (parallelogram_le_of_dual_bound D hD hdual a b)
  have h := parallelogram_le_of_dual_bound D hD hdual (a + b) (a - b)
  have ha : a + b + (a - b) = (2 : ℝ) • a := by rw [two_smul]; abel
  have hb : a + b - (a - b) = (2 : ℝ) • b := by rw [two_smul]; abel
  rw [ha, hb, norm_smul, norm_smul] at h
  norm_num at h
  linarith only [h]

include hD hdual in
/-- The real norm comes from an inner product whenever its approximate support
functionals satisfy the dual estimate (3.1). -/
theorem innerProduct_of_dual_bound : Nonempty (InnerProductSpace ℝ E) := by
  exact ⟨InnerProductSpace.ofNorm ℝ fun a b ↦ by
    simpa only [sq] using parallelogram_of_dual_bound D hD hdual a b⟩

end

/-- The geometric implication of Lemma 3.2. In a finite-dimensional real
space the two crossing placement costs force the given norm to be Euclidean. -/
theorem innerProduct_of_placement [FiniteDimensional ℝ E] (hp : CrossingPlacement E) :
    Nonempty (InnerProductSpace ℝ E) := by
  let D : Set (E →L[ℝ] ℝ) := {f | ‖f‖ ≤ 1 ∧ ∃ x, HasFDerivAt (‖·‖) f x}
  apply innerProduct_of_dual_bound D
  · intro v ε hε
    obtain ⟨z, f, hz, _, hf, hv⟩ := exists_norm_derivative_approx v hε
    exact ⟨f, ⟨hf, z, hz⟩, hf, hv⟩
  · rintro f ⟨hf, x, hx⟩ g ⟨hg, y, hy⟩ t u ht hu
    exact dual_bound_of_placement hp x y f g hx hy hf hg ht hu

/-- The cost of adding two tensor summands contributes at most one bit beyond
the larger base-two exponent. -/
theorem exponent_le_max_add_one {A P Q : ℝ}
    (h : (2 : ℝ)^A ≤ (2 : ℝ)^P + (2 : ℝ)^Q) : A ≤ max P Q + 1 := by
  apply (Real.rpow_le_rpow_left_iff (show (1 : ℝ) < 2 by norm_num)).mp
  calc
    (2 : ℝ)^A ≤ (2 : ℝ)^P + (2 : ℝ)^Q := h
    _ ≤ (2 : ℝ)^(max P Q) + (2 : ℝ)^(max P Q) := add_le_add
      ((Real.rpow_le_rpow_left_iff (by norm_num)).mpr (le_max_left P Q))
      ((Real.rpow_le_rpow_left_iff (by norm_num)).mpr (le_max_right P Q))
    _ = (2 : ℝ)^(max P Q + 1) := by rw [Real.rpow_add_one (by norm_num)]; ring

/-- For two exponentially scaled wire costs, subadditivity implies that the
target rate is bounded by the larger limiting cost. -/
theorem limit_le_max_of_two_powers {A P Q : ℕ → ℝ} {a p q : ℝ}
    (hA : Tendsto A atTop (𝓝 a)) (hP : Tendsto P atTop (𝓝 p)) (hQ : Tendsto Q atTop (𝓝 q))
    (h : ∀ᶠ n : ℕ in atTop, (2 : ℝ)^((n : ℝ) * A n) ≤
      (2 : ℝ)^((n : ℝ) * P n) + (2 : ℝ)^((n : ℝ) * Q n)) : a ≤ max p q := by
  have hlim : Tendsto (fun n : ℕ => max (P n) (Q n) + 1 / n) atTop (𝓝 (max p q)) := by
    simpa using (hP.max hQ).add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  apply le_of_tendsto_of_tendsto hA hlim
  filter_upwards [h, eventually_gt_atTop (0 : ℕ)] with n hn hnpos
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hnpos
  have hbound := exponent_le_max_add_one hn
  rw [← mul_max_of_nonneg _ _ hn'.le] at hbound
  apply (mul_le_mul_iff_right₀ hn').mp
  rwa [mul_add, mul_one_div_cancel hn'.ne']

private theorem pow_scaled_log_rate {n : ℕ} {d : ℝ} (hn : 0 < n) (hd : 0 < d) (c : ℝ) :
    (2 : ℝ)^((n : ℝ) * (c * (Real.logb 2 d / n))) = d^c := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [show (n : ℝ) * (c * (Real.logb 2 d / n)) = Real.logb 2 d * c by field_simp]
  rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hd]

/-- The four-terminal wire inequality at a common realization scale. The
two original wires have terminal-to-terminal lengths `2*x0` and `2*y0`. In each placement
the terminal links have lengths `xp,yp` or `xm,ym` and the two centers have
distances `2*ep` and `2*em`. The two crossing ranks may have different exponential rates. -/
theorem crossingPlacement_cost_limit {X Y Rplus Rminus : ℕ → ℕ}
    {t u rp rm σ x0 y0 ep em xp yp xm ym : ℝ} (hσ : 0 < σ)
    (hX : Tendsto (fun n : ℕ => Real.logb 2 (X n) / n) atTop (𝓝 t))
    (hY : Tendsto (fun n : ℕ => Real.logb 2 (Y n) / n) atTop (𝓝 u))
    (hp : Tendsto (fun n : ℕ => Real.logb 2 (Rplus n) / n) atTop (𝓝 rp))
    (hm : Tendsto (fun n : ℕ => Real.logb 2 (Rminus n) / n) atTop (𝓝 rm))
    (hpos : ∀ᶠ n in atTop, 0 < X n ∧ 0 < Y n ∧ 0 < Rplus n ∧ 0 < Rminus n)
    (hcost : ∀ᶠ n in atTop,
      (X n : ℝ)^(2*σ*x0) * (Y n : ℝ)^(2*σ*y0) ≤
      (X n : ℝ)^(2*σ*xp) * (Y n : ℝ)^(2*σ*yp) * (Rplus n : ℝ)^(2*σ*ep) +
      (X n : ℝ)^(2*σ*xm) * (Y n : ℝ)^(2*σ*ym) * (Rminus n : ℝ)^(2*σ*em)) :
    t * x0 + u * y0 ≤ max (t * xp + u * yp + ep * rp) (t * xm + u * ym + em * rm) := by
  have bound := limit_le_max_of_two_powers
    ((hX.const_mul (2*σ*x0)).add (hY.const_mul (2*σ*y0)))
    (((hX.const_mul (2*σ*xp)).add (hY.const_mul (2*σ*yp))).add (hp.const_mul (2*σ*ep)))
    (((hX.const_mul (2*σ*xm)).add (hY.const_mul (2*σ*ym))).add (hm.const_mul (2*σ*em))) (by
      filter_upwards [hpos, hcost, eventually_gt_atTop (0 : ℕ)] with n hn hc hnpos
      obtain ⟨hx, hy, hplus, hminus⟩ := hn
      have hx' : 0 < (X n : ℝ) := by exact_mod_cast hx
      have hy' : 0 < (Y n : ℝ) := by exact_mod_cast hy
      have hp' : 0 < (Rplus n : ℝ) := by exact_mod_cast hplus
      have hm' : 0 < (Rminus n : ℝ) := by exact_mod_cast hminus
      simpa only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, mul_add,
        Real.rpow_add (show (0 : ℝ) < 2 by norm_num), pow_scaled_log_rate hnpos hx',
        pow_scaled_log_rate hnpos hy', pow_scaled_log_rate hnpos hp', pow_scaled_log_rate hnpos hm']
        using hc)
  apply (mul_le_mul_iff_right₀ (show 0 < 2*σ by positivity)).mp
  rw [mul_max_of_nonneg _ _ (show 0 ≤ 2*σ by positivity)]
  ring_nf at bound ⊢
  exact bound

/-- The spectral inequality for the two placements of a finite, integer crossing.
The shared scale belongs to the realization of the eight points. -/
def FiniteCrossingCost (x y zp zm : E) (σ : ℝ) : Prop :=
  ∀ {X Y P M : ℕ}, 0 < X → 0 < Y → 0 < P → 0 < M →
    Crossing.IntegralCrossing X Y P M →
    (X : ℝ)^(2*σ*‖x‖) * (Y : ℝ)^(2*σ*‖y‖) ≤
      (X : ℝ)^(2*σ*‖x-zp‖) * (Y : ℝ)^(2*σ*‖y-zp‖) * (P : ℝ)^(2*σ*‖zp‖) +
      (X : ℝ)^(2*σ*‖x-zm‖) * (Y : ℝ)^(2*σ*‖-y-zm‖) * (M : ℝ)^(2*σ*‖zm‖)

private theorem eventually_pos_of_log_rate {D : ℕ → ℕ} {d : ℝ} (hd : 0 < d)
    (hD : Tendsto (fun n : ℕ => Real.logb 2 (D n) / n) atTop (𝓝 d)) :
    ∀ᶠ n in atTop, 0 < D n := by
  filter_upwards [hD.eventually_const_lt hd] with n hn
  by_contra! h
  rw [Nat.le_zero.mp h] at hn
  simp at hn

omit [NormedSpace ℝ E] in
/-- Theorem 3.1 turns the finite wire-cost inequality at one common realization
scale into the two geometric placement costs of Lemma 3.2. -/
theorem crossingPlacement_of_finiteCosts
    (hcost : ∀ x y zp zm : E, ∃ σ : ℝ, 0 < σ ∧ FiniteCrossingCost x y zp zm σ) :
    CrossingPlacement E := by
  intro x y zp zm t u δ ht hu hδl hδr
  obtain ⟨σ, hσ, hwire⟩ := hcost x y zp zm
  obtain ⟨X, Y, P, M, hX, hY, hP, hM, hfactors⟩ := Crossing.shiftedCrossing t u δ ht hu hδl hδr
  have hpos := (eventually_pos_of_log_rate ht hX).and ((eventually_pos_of_log_rate hu hY).and
    ((eventually_pos_of_log_rate (Real.sqrt_pos.mpr (by linarith)) hP).and
     (eventually_pos_of_log_rate (Real.sqrt_pos.mpr (by linarith)) hM)))
  have h := crossingPlacement_cost_limit (x0 := ‖x‖) (y0 := ‖y‖) (ep := ‖zp‖) (em := ‖zm‖)
    (xp := ‖x-zp‖) (yp := ‖y-zp‖) (xm := ‖x-zm‖) (ym := ‖-y-zm‖) hσ hX hY hP hM hpos (by
      filter_upwards [hpos] with n ⟨hx, hy, hp, hm⟩
      exact hwire hx hy hp hm (hfactors n).some)
  simpa only [mul_comm ‖zp‖, mul_comm ‖zm‖] using h

/-- A translate of one positive rescaling of a finite configuration lies
entirely in any prescribed nonempty open set. -/
theorem exists_homothety_mem {ι : Type*} [Finite ι] (p : ι → E) {U : Set E}
    (hU : IsOpen U) (hU' : U.Nonempty) :
    ∃ c : E, ∃ r : ℝ, 0 < r ∧ ∀ i, c + r • p i ∈ U := by
  obtain ⟨c, hc⟩ := hU'
  have hi (i : ι) : ∀ᶠ r in 𝓝[>] (0 : ℝ), c + r • p i ∈ U := by
    have hcont : Continuous (fun r : ℝ => c + r • p i) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hlim : Tendsto (fun r : ℝ => c + r • p i) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
      simpa [ContinuousWithinAt] using hcont.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)
    exact hlim.eventually (hU.mem_nhds hc)
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hp⟩ := (hpos.and (eventually_all.mpr hi)).exists
  exact ⟨c, r, hr, hp⟩

/-- A translated positive rescaling multiplies every pair distance by its scale. -/
theorem dist_homothety (c x y : E) {r : ℝ} (hr : 0 ≤ r) :
    dist (c + r • x) (c + r • y) = r * dist x y := by
  simp [dist_smul₀, Real.norm_of_nonneg hr]

/-- The two possible placements use eight roles. Roles 0 and 1 are the endpoints
of the first wire, 2 and 3 those of the second wire, and the last four are the
two pairs of auxiliary centers. The distances may vanish between distinct roles. -/
def EightPointCrossingCost (d : Fin 8 → Fin 8 → ℝ) : Prop :=
  ∀ {X Y P M : ℕ}, 0 < X → 0 < Y → 0 < P → 0 < M → Crossing.IntegralCrossing X Y P M →
    (X : ℝ)^(d 0 1) * (Y : ℝ)^(d 2 3) ≤
      (X : ℝ)^(d 0 4 + d 1 5) * (Y : ℝ)^(d 2 4 + d 3 5) * (P : ℝ)^(d 4 5) +
      (X : ℝ)^(d 0 6 + d 1 7) * (Y : ℝ)^(d 3 6 + d 2 7) * (M : ℝ)^(d 6 7)

private theorem dist_to_neg (x : E) : dist x (-x) = 2 * ‖x‖ := by
  rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ x, norm_smul]
  norm_num

/-- From scaled spectral costs on every finite configuration in an open set,
obtain the two placement inequalities on the whole normed space. -/
theorem placement_of_local_costs {U : Set E} (hU : IsOpen U) (hne : U.Nonempty)
    (hcost : ∀ p : Fin 8 → E, (∀ i, p i ∈ U) →
      ∃ σ : ℝ, 0 < σ ∧ EightPointCrossingCost (fun i j => σ * dist (p i) (p j))) :
    CrossingPlacement E := by
  apply crossingPlacement_of_finiteCosts
  intro x y zp zm
  let p : Fin 8 → E := ![x, -x, y, -y, zp, -zp, zm, -zm]
  obtain ⟨c, r, hr, hc⟩ := exists_homothety_mem p hU hne
  obtain ⟨σ, hσ, hp⟩ := hcost (fun i => c + r • p i) hc
  refine ⟨σ*r, mul_pos hσ hr, ?_⟩
  intro X Y P M hx hy hP hM factor
  have hh := hp hx hy hP hM factor
  simp only [dist_homothety c _ _ hr.le] at hh
  change (X : ℝ)^(σ*(r*dist x (-x))) * (Y : ℝ)^(σ*(r*dist y (-y))) ≤
    (X : ℝ)^(σ*(r*dist x zp)+σ*(r*dist (-x) (-zp))) *
      (Y : ℝ)^(σ*(r*dist y zp)+σ*(r*dist (-y) (-zp))) * (P : ℝ)^(σ*(r*dist zp (-zp))) +
    (X : ℝ)^(σ*(r*dist x zm)+σ*(r*dist (-x) (-zm))) *
      (Y : ℝ)^(σ*(r*dist (-y) zm)+σ*(r*dist y (-zm))) * (M : ℝ)^(σ*(r*dist zm (-zm))) at hh
  have hflip : dist y (-zm) = dist (-y) zm := by simpa using (dist_neg_neg y (-zm)).symm
  simp only [dist_to_neg, dist_neg_neg, hflip] at hh
  simp only [dist_eq_norm] at hh
  convert hh using 1 <;> ring_nf

/-- A finite-dimensional norm is Euclidean if some nonempty open set satisfies
the two finite crossing costs at a common scale for every eight-point configuration. -/
theorem innerProduct_of_local_costs [FiniteDimensional ℝ E] {U : Set E}
    (hU : IsOpen U) (hne : U.Nonempty)
    (hcost : ∀ p : Fin 8 → E, (∀ i, p i ∈ U) →
      ∃ σ : ℝ, 0 < σ ∧ EightPointCrossingCost (fun i j => σ * dist (p i) (p j))) :
    Nonempty (InnerProductSpace ℝ E) :=
  innerProduct_of_placement (placement_of_local_costs hU hne hcost)

/-- A spectral point bounds the finite cost at any eight labelled tensor parties. -/
theorem eightPointCost_of_spectrum {k J : Type*} [Field k] [Fintype J]
    (F : WireTensor.SpectralPoint k J) (label : Fin 8 → J) :
    EightPointCrossingCost (fun i j => F.wireDistance (label i) (label j)) := by
  intro X Y P M hx hy hp hm f
  let term : Crossing.Terminal → J :=
    Sum.elim (fun b => if b then label 1 else label 0) (fun b => if b then label 3 else label 2)
  let cp := fun b : Bool => if b then label 5 else label 4
  let cm := fun b : Bool => if b then label 7 else label 6
  exact Crossing.crossing_spectral_inequality F term cp cm hx hy hp hm f

/-- Lemma 3.2. If each finite subset of a nonempty open set in a real normed
space is realized up to scale by spectral wires over the fixed field, the
space's norm comes from an inner product. The proof works in every finite
dimension, including the real normed planes of the lemma. -/
theorem norm_rigidity (k : Type*) [Field k] [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) (hUn : U.Nonempty)
    (h : ∀ S : Finset E, (↑S : Set E) ⊆ U →
      WireTensor.RealizableUpToScale k (fun i j : S => dist i.val j.val)) :
    Nonempty (InnerProductSpace ℝ E) := by
  classical
  apply innerProduct_of_local_costs hU hUn
  intro p hp
  let S : Finset E := Finset.univ.image p
  have hSU : (↑S : Set E) ⊆ U := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hp i
  let l : Fin 8 → S := fun i => ⟨p i, Finset.mem_image_of_mem p (Finset.mem_univ _)⟩
  obtain ⟨w⟩ := (h S hSU).relabel l
  refine ⟨w.scale⁻¹, inv_pos.mpr w.scale_pos, ?_⟩
  have hd (i j : Fin 8) : w.scale⁻¹ * dist (p i) (p j) = w.spectrum.wireDistance (w.label i) (w.label j) := by
    have hd' : dist (p i) (p j) = w.scale * w.spectrum.wireDistance (w.label i) (w.label j) :=
      w.distances i j
    rw [hd', inv_mul_cancel_left₀ w.scale_pos.ne']
  simp only [hd]
  intro X Y P M hx hy hp hm f
  exact eightPointCost_of_spectrum w.spectrum w.label hx hy hp hm f

end NormRigidity

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SpectralSectorQuadratic
section
/-!
# Euclidean distances of possibly degenerate spectral sectors

Section 4.1 obtains a seminorm on the coordinate plane of a sector. Realizing
the distances on any nonempty open set forces its square to be a positive
semidefinite quadratic form, including when some directions have zero length.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

universe u

/-- The separation quotient of a finite-dimensional seminormed space inherits an
inner product if its eight-point distances are realizable by spectral wires. -/
theorem exists_normPreserving_map_of_realizable
    {E : Type u} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (k : Type*) [Field k] (p : Seminorm ℝ E)
    (h : ∀ a : Fin 8 → E,
      WireTensor.RealizableUpToScale k (fun i j => p (a i - a j))) :
    ∃ (Q : Type u) (_ : NormedAddCommGroup Q) (_ : InnerProductSpace ℝ Q) (f : E →ₗ[ℝ] Q),
      ∀ x, ‖f x‖ = p x := by
  let : SeminormedAddCommGroup E := p.toAddGroupSeminorm.toSeminormedAddCommGroup
  let : NormedSpace ℝ E := { norm_smul_le := fun a x => (map_smul_eq_mul p a x).le }
  let Q := SeparationQuotient E
  let f : E →ₗ[ℝ] Q := (SeparationQuotient.mkCLM ℝ E).toLinearMap
  have hsur : Function.Surjective f := SeparationQuotient.surjective_mk
  let : FiniteDimensional ℝ Q := FiniteDimensional.of_surjective f hsur
  have hf (x : E) : ‖f x‖ = p x := rfl
  obtain ⟨innerQ⟩ := NormRigidity.innerProduct_of_local_costs (E := Q) isOpen_univ Set.univ_nonempty (by
    intro a _
    choose x hx using fun i => hsur (a i)
    obtain ⟨w⟩ := h x
    refine ⟨w.scale⁻¹, inv_pos.mpr w.scale_pos, ?_⟩
    have hd (i j : Fin 8) : w.scale⁻¹ * dist (a i) (a j) =
        w.spectrum.wireDistance (w.label i) (w.label j) := by
      rw [dist_eq_norm, ← hx i, ← hx j, ← map_sub, hf, w.distances,
        inv_mul_cancel_left₀ w.scale_pos.ne']
    simp only [hd]
    intro X Y P M hX hY hP hM factor
    exact NormRigidity.eightPointCost_of_spectrum w.spectrum w.label hX hY hP hM factor)
  exact ⟨Q, inferInstance, innerQ, f, hf⟩

/-- The squared seminorm of a difference along two fixed directions has a
single mixed coefficient valid for every real parameter, including when one
or both directions lie in the kernel. -/
theorem seminorm_sq_smul_sub (k : Type*) [Field k] {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] (p : Seminorm ℝ V)
    (h : ∀ n (x : Fin n → V),
      WireTensor.RealizableUpToScale k (fun i j ↦ p (x i - x j))) (u v : V) :
    ∃ c : ℝ, ∀ T : ℝ, p (T • u - v) ^ 2 = T ^ 2 * p u ^ 2 + p v ^ 2 - 2 * T * c := by
  obtain ⟨Q, qnorm, qinner, q, hn⟩ := exists_normPreserving_map_of_realizable k p (h 8)
  refine ⟨inner ℝ (q u) (q v), fun T ↦ ?_⟩
  rw [← hn, map_sub, map_smul, norm_sub_sq_real, real_inner_smul_left, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, hn, hn]
  ring

end WireGeometry

namespace SpectralGeometry

open scoped InnerProductSpace
open WireTensor

private theorem realizePlaneGlobally {k : Type*} [Field k] (p : Seminorm ℝ (ℝ × ℝ))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (h : ∀ f : Fin 8 → ℝ × ℝ, (∀ i, f i ∈ U) →
      RealizableUpToScale k (fun i j => p (f i - f j))) (f : Fin 8 → ℝ × ℝ) :
    RealizableUpToScale k (fun i j => p (f i - f j)) := by
  obtain ⟨c, r, hr, hmem⟩ := NormRigidity.exists_homothety_mem f hU hne
  have hr' := (h (fun i => c + r • f i) hmem).smul (inv_pos.mpr hr)
  simpa only [add_sub_add_left_eq_sub, ← smul_sub, map_smul_eq_mul,
    Real.norm_of_nonneg hr.le, inv_mul_cancel_left₀ hr.ne'] using hr'

private theorem quadratic_of_normPreserving_map (p : Seminorm ℝ (ℝ × ℝ))
    {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    (f : (ℝ × ℝ) →ₗ[ℝ] Q) (h : ∀ x, ‖f x‖ = p x) :
    ∃ L W B : ℝ, ∀ x : ℝ × ℝ, p x ^ 2 = x.1 ^ 2 * L + x.2 ^ 2 * W + x.1 * x.2 * B := by
  let e₁ : ℝ × ℝ := (1, 0)
  let e₂ : ℝ × ℝ := (0, 1)
  refine ⟨‖f e₁‖ ^ 2, ‖f e₂‖ ^ 2, 2 * ⟪f e₁, f e₂⟫_ℝ, ?_⟩
  intro x
  have hcoord : x = x.1 • e₁ + x.2 • e₂ := by ext <;> simp [e₁, e₂]
  rw [← h, ← real_inner_self_eq_norm_sq, hcoord, map_add, map_smul, map_smul]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm (f e₂) (f e₁), e₁, e₂, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one, mul_zero,
    add_zero, zero_add]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- The square of the pullback seminorm on the coordinate plane of a spectral
sector is a quadratic form. The topology in the open-set hypothesis is the
usual topology of the coordinate plane. -/
theorem sectorSeminorm_quadratic {k : Type*} [Field k] (p : Seminorm ℝ (ℝ × ℝ))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (h : ∀ f : Fin 8 → ℝ × ℝ, (∀ i, f i ∈ U) →
      RealizableUpToScale k (fun i j => p (f i - f j))) :
    ∃ L W B : ℝ, ∀ x : ℝ × ℝ, p x ^ 2 = x.1 ^ 2 * L + x.2 ^ 2 * W + x.1 * x.2 * B := by
  obtain ⟨Q, qnorm, qinner, f, hf⟩ := WireGeometry.exists_normPreserving_map_of_realizable
    k p (realizePlaneGlobally p hU hne h)
  exact quadratic_of_normPreserving_map p f hf

end SpectralGeometry

end VPVNP
end Computability
end OAI
end
