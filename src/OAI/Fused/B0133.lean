-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0116x2
import OAI.Fused.B0059
import OAI.Fused.B0041
import OAI.Fused.B0053
import OAI.Fused.B0039
import OAI.Fused.B0051
import OAI.Fused.B0116x0
import Mathlib.Analysis.Convex.Function

-- SOURCE OAI.LinearAlgebra.SpectralBooks.MovingNode
section
/-! # The normalized log price at an exterior splitting node

The node carries the accumulated price of the exterior wires. This common
amount is subtracted at the interior and at every endpoint of the cube.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace SiteTensor.Relocation

variable {r : ℕ} {J : Type} {K : Type*} {q : Fin r → ℕ}

/-- A nonzero state together with its accumulated exterior wire price. -/
abbrev MovingNode (J : Type) (K : Type*) [Zero K] {r : ℕ} (q : Fin r → ℕ) :=
  {s : MovingTensor J K q // s.T.coeff ≠ 0} × ℝ

/-- Corrected value of an actual moving tensor at a placement. -/
def movingNodePrice [Fintype J] [Nonempty J] [Field K]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (scale : ℝ)
    (x : MovingNode J K q) (p : Fin r → J) : ℝ :=
  rawLogPrice φ scale (x.1.val.grouped p) - x.2

/-- Placement supplied by the endpoint choices in a Boolean cube. -/
def cornerAt (a b : Fin r → J) (x : Fin r → Bool) (i : Fin r) : J :=
  if x i then b i else a i

theorem cornerAt_update (a b : Fin r → J) (x : Fin r → Bool) (i : Fin r) (k : Bool) :
    cornerAt a b (Function.update x i k) =
      Function.update (cornerAt a b x) i (if k then b i else a i) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [cornerAt]
  · simp [cornerAt, Function.update_of_ne h]

end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.MovingTensorStep
section
/-! # One actual tensor step of the many-index relocation tree

At a chosen interior placement, one of the two exterior children retains the
parent price up to the ordinary sum loss. At every endpoint placement the same
child obeys both its unchanged-endpoint bound and its opposite-endpoint bound.
Subtracting the middle exterior wire cost implements the clipping of the table.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open scoped Classical
open Function Real

namespace SiteTensor.Relocation

open Exterior

variable {r : ℕ} {J : Type} {K : Type*} [Fintype J] [Nonempty J] [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))

private abbrev value {q : Fin r → ℕ} (scale : ℝ) (s : MovingTensor J K q) (p : Fin r → J) :=
  rawLogPrice φ scale (s.grouped p)

private theorem value_marked {q : Fin r → ℕ} (scale : ℝ) (s : MovingTensor J K q)
    (i : Fin r) (p : Fin r → J) :
    value φ scale s p = rawLogPrice φ scale ((marked (s.backgroundLeg i) _ (s.markedCoeff i)).group
      (placeMark (s.background i p) (p i))) := by
  simp only [value, rawLogPrice, s.ofRaw_grouped_eq_marked i p]

/-- The selected-branch property used in the finite Boolean-cube recursion,
with a real tensor at every node and the accumulated wire cost in its account. -/
theorem moving_selectedSplit {scale : ℝ} (hs : 0 ≤ scale) {n : ℕ} (hn : 0 < n)
    (a b z : Fin r → J) (N : CubeTable r) (i : Fin r)
    (hmid : |CubeTable.midpoint N i| ≤ n * rawWireDistance φ scale (a i) (b i))
    {ε : ℝ} (hε : scale ≤ ε) :
    CubeTable.SelectedSplit
      (fun (x : MovingNode J K (fun _ : Fin r ↦ 2 ^ n)) k ↦
        movingNodePrice φ scale x (cornerAt a b k))
      (fun x ↦ movingNodePrice φ scale x z) ε N i := by
  let d := rawWireDistance φ scale (a i) (b i)
  have hd : 0 ≤ d := rawLogPrice_nonneg φ hs _
  obtain ⟨l, hl, hhi, hlo⟩ := relocation_level_bounds_for_threshold hn hd hmid
  let Q := 2 ^ n
  let L (j : ℕ) := Level Q j
  let hlev (j : ℕ) (hj : j ≤ Q) : Nonempty (Level Q j) := by
    apply Fintype.card_pos_iff.mp
    rw [card_level]
    exact Nat.choose_pos hj
  have hQ : l + 2 ≤ Q := hl
  let : Nonempty (Level Q l) := hlev l (by omega)
  let : Nonempty (Level Q (l+1)) := hlev _ (by omega)
  let : Nonempty (Level Q (l+2)) := hlev _ hQ
  let cost (j : ℕ) := d * logb 2 (Fintype.card (L j))
  have hposcost : cost (l+2) - cost (l+1) ≤ CubeTable.midpoint N i := by
    simpa only [cost, L, card_level, Q, ← mul_sub] using hhi
  have hnegcost : cost l - cost (l+1) ≤ -CubeTable.midpoint N i := by
    simpa only [cost, L, card_level, Q, ← mul_sub] using hlo
  intro x σ _ hbound
  let s := x.1.val
  let T := s.markedCoeff i
  let upper := s.child i (L (l+1)) (a i) (b i)
    (plusCoeff T (create (b := l+1) K) (contract K))
  let lower := s.child i (L (l+1)) (a i) (b i)
    (minusCoeff T (contract (b := l) K) (create K))
  let childState (v : Bool) := if v then lower else upper
  let site (v : Bool) := if v then b i else a i
  have parent (p : Fin r → J) (t : J) :
      value φ scale s (update p i t) = rawLogPrice φ scale
        ((marked (s.backgroundLeg i) _ T).group (placeMark (s.background i p) t)) := by
    rw [value_marked φ scale s i, s.background_update_same, update_self]
  have upperBounds (p : Fin r → J) :
      value φ scale upper (update p i (a i)) ≤ value φ scale s (update p i (a i)) + cost (l+1) ∧
      value φ scale upper (update p i (b i)) ≤ value φ scale s (update p i (b i)) + cost (l+1) ∧
      value φ scale upper (update p i (a i)) ≤ value φ scale s (update p i (b i)) + cost (l+2) := by
    simp only [parent, upper, value, s.grouped_child, update_self, s.background_update_same]
    exact plus_endpoint_prices φ hs T (create (b := l+1) K) (contract K)
      (s.background i p) (a i) (b i)
  have lowerBounds (p : Fin r → J) :
      value φ scale lower (update p i (a i)) ≤ value φ scale s (update p i (a i)) + cost (l+1) ∧
      value φ scale lower (update p i (b i)) ≤ value φ scale s (update p i (b i)) + cost (l+1) ∧
      value φ scale lower (update p i (b i)) ≤ value φ scale s (update p i (a i)) + cost l := by
    simp only [parent, lower, value, s.grouped_child, update_self, s.background_update_same]
    exact minus_endpoint_prices φ hs T (contract (b := l) K) (create K)
      (s.background i p) (a i) (b i)
  have endpoints (v : Bool) (p : Fin r → J) (k : Bool) :
      value φ scale (childState v) (update p i (site k)) ≤ value φ scale s (update p i (site k)) + cost (l+1) := by
    cases v <;> cases k
    · exact (upperBounds p).1
    · exact (upperBounds p).2.1
    · exact (lowerBounds p).1
    · exact (lowerBounds p).2.1
  have opposite (v : Bool) (p : Fin r → J) :
      value φ scale (childState v) (update p i (site v)) ≤
        value φ scale s (update p i (site (!v))) + cost (l+1) +
          (if v then -CubeTable.midpoint N i else CubeTable.midpoint N i) := by
    cases v
    · change value φ scale upper (update p i (a i)) ≤
        value φ scale s (update p i (b i)) + cost (l+1) + CubeTable.midpoint N i
      linarith only [(upperBounds p).2.2, hposcost]
    · change value φ scale lower (update p i (b i)) ≤
        value φ scale s (update p i (a i)) + cost (l+1) + -CubeTable.midpoint N i
      linarith only [(lowerBounds p).2.2, hnegcost]
  have hsel := select_split (b := l) φ hs T (s.marked_ne_zero i x.1.property) (s.background i z)
    (z i) (a i) (b i)
  have hw : rawLogPrice φ scale (wire K (Level (2^n) (l+1)) (a i) (b i)) = cost (l+1) :=
    rawLogPrice_group_diagonal φ ![a i,b i] scale
  have winner : ∃ v : Bool, (childState v).T.coeff ≠ 0 ∧
      value φ scale s z + cost (l+1) ≤ value φ scale (childState v) z + scale := by
    rcases hsel with ⟨hnz, hb⟩ | ⟨hnz, hb⟩
    · refine ⟨false, hnz, ?_⟩
      simpa only [childState, Bool.false_eq_true, ite_false, upper, value_marked φ scale s i z,
        value, s.grouped_child, ← hw] using hb
    · refine ⟨true, hnz, ?_⟩
      simpa only [childState, ite_true, lower, value_marked φ scale s i z,
        value, s.grouped_child, ← hw] using hb
  obtain ⟨v, hnz, hv⟩ := winner
  let y : MovingNode J K (fun _ : Fin r ↦ 2^n) := (⟨childState v, hnz⟩, x.2 + cost (l+1))
  refine ⟨y, v, ?_, ?_⟩
  · change value φ scale s z - x.2 ≤ value φ scale (childState v) z - (x.2 + cost (l+1)) + ε
    linarith
  · intro k
    let p := cornerAt a b k
    have hp : update p i (site (k i)) = p := update_eq_self ..
    have h₁ := endpoints v p (k i)
    rw [hp] at h₁
    have hold := hbound k
    change value φ scale s p - x.2 ≤ N k + σ at hold
    change value φ scale (childState v) p - (x.2 + cost (l+1)) ≤ CubeTable.child N i v k + (σ+ε)
    have he : 0 ≤ ε := hs.trans hε
    simp only [CubeTable.child]
    split <;> rename_i hk
    · rw [← min_add_add_right]
      apply le_min
      · linarith
      · have h₂ := opposite v p
        rw [← hk, hp] at h₂
        have hm := hbound (update k i (!v))
        change value φ scale s (cornerAt a b (update k i (!v))) - x.2 ≤ N (update k i (!v)) + σ at hm
        rw [cornerAt_update] at hm
        change value φ scale s (update p i (site (!v))) - x.2 ≤ _ at hm
        rw [hk] at h₂
        linarith
    · linarith

end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.MovingIndependent
section
/-! # The product endpoint bound for actual exterior splitting nodes

Updating one movable slot leaves all fixed auxiliary sites in place. The
single-index wire inequality therefore applies in every background placement.
Successive relocation gives the product law; its total mass one preserves
the offset for all auxiliary wires.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
section

theorem CubeTable.IsCoupling.cost_sub_const {r : ℕ} {π : CubeTable r} {t : Fin r → ℝ}
    (h : CubeTable.IsCoupling π t) (N : CubeTable r) (C : ℝ) :
    CubeTable.cost π (fun e => N e - C) = CubeTable.cost π N - C := by
  simp only [CubeTable.cost, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h.total, one_mul]

namespace SiteTensor.Relocation
variable {r : ℕ} {q : Fin r → ℕ} {J : Type} {K : Type*}

theorem MovingTensor.placement_update (s : MovingTensor J K q) (p : Fin r → J) (i : Fin r) (v : J) :
    s.placement (Function.update p i v) = Function.update (s.placement p) (s.mark i) v := by
  funext k
  by_cases hk : k = s.mark i
  · subst k
    simp
  · rw [Function.update_of_ne hk]
    exact congrFun (s.background_update_same i p v) ⟨k,hk⟩

variable [Fintype J] [Nonempty J] [Field K]

/-- Every actual tensor node, with all auxiliary indices fixed, satisfies the
product Bernoulli endpoint estimate. -/
theorem MovingTensor.rawLogPrice_independent (s : MovingTensor J K q)
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))
    (c : ℝ) (hc : 0 ≤ c) (a b z : Fin r → J) (t : Fin r → ℝ)
    (ht : ∀ i, t i ∈ Set.Icc 0 1)
    (hza : ∀ i, rawWireDistance φ c (z i) (a i) = t i * rawWireDistance φ c (a i) (b i))
    (hzb : ∀ i, rawWireDistance φ c (z i) (b i) = (1-t i) * rawWireDistance φ c (a i) (b i)) :
    rawLogPrice φ c (s.grouped z) ≤ CubeTable.cost (CubeTable.independent t)
      (fun e => rawLogPrice φ c (s.grouped (fun i => if e i then b i else a i))) := by
  apply independent_relocation_cube (fun p => rawLogPrice φ c (s.grouped p)) a b z t ht
  intro i p
  simpa only [MovingTensor.grouped, s.placement_update] using
    rawLogPrice_relocate φ c hc s.T (s.placement p) (s.mark i) (a i) (z i) (b i)
      (t i) (ht i) (hza i) (hzb i)

/-- The product endpoint bound holds for prices corrected by the actual node's
accumulated exterior-wire costs. -/
theorem movingNodePrice_independent (x : MovingNode J K q)
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))
    (c : ℝ) (hc : 0 ≤ c) (a b z : Fin r → J) (t : Fin r → ℝ)
    (ht : ∀ i, t i ∈ Set.Icc 0 1)
    (hza : ∀ i, rawWireDistance φ c (z i) (a i) = t i * rawWireDistance φ c (a i) (b i))
    (hzb : ∀ i, rawWireDistance φ c (z i) (b i) = (1-t i) * rawWireDistance φ c (a i) (b i)) :
    movingNodePrice φ c x z ≤ CubeTable.cost (CubeTable.independent t)
      (fun e => movingNodePrice φ c x (cornerAt a b e)) := by
  unfold movingNodePrice
  rw [(CubeTable.independent_isCoupling ht).cost_sub_const]
  exact sub_le_sub_right (x.1.val.rawLogPrice_independent φ c hc a b z t ht hza hzb) _

end SiteTensor.Relocation
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.Joint
section
/-! # Joint convexity of arbitrary placed tensors

Pad the local bases to a common dyadic size, which preserves the tensor's
restriction class at every placement. The marks of every tensor power then
have the same dimension in the exterior splitting argument.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open Filter
open scoped Topology Classical

namespace SiteTensor

open Relocation

variable {J : Type} [Fintype J] [Nonempty J] {K : Type*} [Field K] {r : ℕ}

private def dyadicRoot (T : Raw.{0} (Fin r) K) (hT : T.coeff ≠ 0) (k : ℕ)
    (hcard : ∀ i, Fintype.card (T.Leg i) = 2 ^ k) (n : ℕ) :
    MovingNode J K (fun _ : Fin r => 2 ^ (k*n)) := by
  let R := MovingTensor.ofRaw (J := J) (q := fun _ : Fin r => 2 ^ (k*n)) (T.powerTensor n)
    (fun i => Fintype.equivFinOfCardEq (by
      change Fintype.card (Fin n → T.Leg i) = 2 ^ (k*n)
      simp [hcard, pow_mul]))
  exact (⟨R, T.powerTensor_ne_zero hT n⟩, 0)

private theorem dyadic_admissible
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ) (hc : 0 ≤ c)
    (T : Raw.{0} (Fin r) K) (k : ℕ) (hcard : ∀ i, Fintype.card (T.Leg i) = 2^k)
    (a b : Fin r → J) : CubeTable.AdmissibleGaps (fun i => k * rawWireDistance φ c (a i) (b i))
      (fun x => rawLogPrice φ c (T.group (cornerAt a b x))) := by
  apply CubeTable.admissibleGaps_of_transport
  intro i x
  let p := Function.update (cornerAt a b x) i (a i)
  let v := Function.update (cornerAt a b x) i (b i)
  have h := rawLogPrice_transport φ c hc T p v
  have hsum : (∑ j, rawWireDistance φ c (p j) (v j) * Real.logb 2 (Fintype.card (T.Leg j))) =
      k * rawWireDistance φ c (a i) (b i) := by
    rw [Finset.sum_eq_single i]
    · simp [p, v, hcard, Real.logb_pow, mul_comm]
    · intro j _ hji
      simp [p, v, Function.update_of_ne hji, rawWireDistance_self φ c hc]
    · simp
  rw [hsum] at h
  simpa [CubeTable.gap, cornerAt_update, p, v] using h

private theorem dyadic_coupled [NeZero r]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ) (hc : 0 ≤ c)
    (T : Raw.{0} (Fin r) K) (hT : T.coeff ≠ 0) (k : ℕ) (hk : 0 < k)
    (hcard : ∀ i, Fintype.card (T.Leg i) = 2^k) (a z b : Fin r → J)
    (t : Fin r → ℝ) (ht : ∀ i, t i ∈ Set.Icc 0 1)
    (hza : ∀ i, rawWireDistance φ c (z i) (a i) = t i * rawWireDistance φ c (a i) (b i))
    (hzb : ∀ i, rawWireDistance φ c (z i) (b i) = (1-t i) * rawWireDistance φ c (a i) (b i))
    (π : CubeTable r) (hπ : CubeTable.IsCoupling π t) :
    rawLogPrice φ c (T.group z) ≤ CubeTable.cost π
      (fun e => rawLogPrice φ c (T.group (cornerAt a b e))) := by
  let M : CubeTable r := fun e => rawLogPrice φ c (T.group (cornerAt a b e))
  let endpoint (n : ℕ) (y : MovingNode J K (fun _ : Fin r => 2^(k*n))) (e : Fin r → Bool) :=
    movingNodePrice φ (c/n) y (cornerAt a b e)
  let inside (n : ℕ) (y : MovingNode J K (fun _ : Fin r => 2^(k*n))) := movingNodePrice φ (c/n) y z
  have hw (n : ℕ) (p q : J) : rawWireDistance φ (c/n) p q = rawWireDistance φ c p q / n := by
    unfold rawWireDistance rawLogPrice
    ring
  have rootPrice (n : ℕ) (hn : 0 < n) (p : Fin r → J) :
      movingNodePrice φ (c/n) (dyadicRoot T hT k hcard n) p = rawLogPrice φ c (T.group p) := by
    change rawLogPrice φ (c/n) ((T.powerTensor n).group p) - 0 = _
    rw [sub_zero, rawLogPrice_group_powerTensor]
    unfold rawLogPrice
    field_simp
  apply CubeTable.manySiteCoupledRelocation endpoint inside (dyadicRoot T hT k hcard) M
    (fun i => k * rawWireDistance φ c (a i) (b i)) (dyadic_admissible φ c hc T k hcard a b)
    ht ?_ ?_ ?_ π hπ
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact ⟨(rootPrice n hn z).ge, fun e => (rootPrice n hn _).le⟩
  · intro ε hε N i hmid
    have hsmall := (tendsto_const_div_atTop_nhds_zero_nat c).eventually_lt_const hε
    filter_upwards [eventually_gt_atTop 0, hsmall] with n hn hsc
    refine moving_selectedSplit φ (by positivity) (Nat.mul_pos hk hn) a b z N i ?_ hsc.le
    rw [hw, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0)]
    exact hmid
  · refine .of_forall fun n y => movingNodePrice_independent y φ (c/n) (by positivity) a b z t ht ?_ ?_
    · intro i
      rw [hw, hw, hza, mul_div_assoc]
    · intro i
      rw [hw, hw, hzb, mul_div_assoc]

/-- Proposition 2.5 of the circuit dichotomy paper, at arbitrary finite spectral
points over any field. The coupling has the prescribed marginal at each mark
and the tensor may have arbitrary finite local dimensions. A mark with equal
endpoints is held fixed. -/
theorem rawLogPrice_coupled_relocation
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ) (hc : 0 ≤ c)
    (T : Raw.{0} (Fin r) K) (a z b : Fin r → J) (t : Fin r → ℝ) (ht : ∀ i, t i ∈ Set.Icc 0 1)
    (hza : ∀ i, rawWireDistance φ c (z i) (a i) = t i * rawWireDistance φ c (a i) (b i))
    (hzb : ∀ i, rawWireDistance φ c (z i) (b i) = (1-t i) * rawWireDistance φ c (a i) (b i))
    (π : CubeTable r) (hπ : CubeTable.IsCoupling π t) :
    rawLogPrice φ c (T.group z) ≤ CubeTable.cost π
      (fun e => rawLogPrice φ c (T.group (cornerAt a b e))) := by
  rcases eq_or_ne r 0 with rfl | hr
  · have he (x : Fin 0 → Bool) : cornerAt a b x = z := Subsingleton.elim _ _
    simp only [CubeTable.cost, he, ← Finset.sum_mul, hπ.total, one_mul, le_refl]
  let : NeZero r := ⟨hr⟩
  by_cases hT : T.coeff = 0
  · have hzero (p : Fin r → J) : rawLogPrice φ c (T.group p) = 0 :=
      rawLogPrice_zero φ c _ (funext fun x => congrFun hT _)
    simp [hzero, CubeTable.cost]
  obtain ⟨k,hk,U,hcard,hU⟩ := T.exists_dyadic_padding
  have he (p : Fin r → J) : rawLogPrice φ c (T.group p) = rawLogPrice φ c (U.group p) := by
    change c * Real.logb 2 (φ.val _ : ℝ) = _
    have eqClass : ofRaw (T.group p) = ofRaw (U.group p) := ofRaw_eq_iff.mpr
      ⟨Raw.group_restricts p hU.1, Raw.group_restricts p hU.2⟩
    rw [eqClass]
    rfl
  simp only [he]
  exact dyadic_coupled φ c hc U (hU.coeff_ne_zero_iff.mp hT) k hk hcard a z b t ht hza hzb π hπ

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlacedCoupledRelocation
section
/-! # Joint convexity for arbitrary tensors placed in a spectral space

Group all endpoint and intermediate positions at one finite set of labels. A
single normalized point computes the prices of all tensors on these labels,
including the wires which determine their distances.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open scoped Classical
open Set

namespace SpectralPlacementPrices
open SiteTensor Relocation

variable {K X : Type*} [Field K] [MetricSpace X] (P : SpectralPlacementPrices K X)

/-- Coupled relocation of an arbitrary tensor over a field. The marginals may
differ between marks, and the endpoint choices may be dependent. -/
theorem price_coupled_relocation {r : ℕ} (T : Raw.{0} (Fin r) K) (a z b : Fin r → X)
    (t : Fin r → ℝ) (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1)
    (hza : ∀ i, dist (z i) (a i) = t i * dist (a i) (b i))
    (hzb : ∀ i, dist (z i) (b i) = (1-t i) * dist (a i) (b i))
    (π : CubeTable r) (hπ : CubeTable.IsCoupling π t) :
    P.price T z ≤ CubeTable.cost π (fun x ↦ P.price T (fun i ↦ if x i then b i else a i)) := by
  rcases eq_or_ne r 0 with rfl | hr
  · have hc (x : Fin 0 → Bool) : (fun i ↦ if x i then b i else a i) = z := Subsingleton.elim _ _
    simp only [CubeTable.cost, hc, ← Finset.sum_mul, hπ.total, one_mul, le_rfl]
  let : NeZero r := ⟨hr⟩
  let points (v : Fin r × Fin 3) := ![a v.1, z v.1, b v.1] v.2
  let label (k : Fin 3) (i : Fin r) : Fin r × Fin 3 := (i,k)
  have his (x : Fin r → Bool) : (fun i ↦ if x i then b i else a i) = points ∘ cornerAt (label 0) (label 2) x := by
    funext i
    cases hx : x i <;> simp [cornerAt, hx, points, label]
  change P.price T (points ∘ label 1) ≤ _
  rcases P.zero_or_common_group_price points with hzero | ⟨φ,c,hc,hprice⟩
  · simp only [his, hzero, CubeTable.cost, mul_zero, Finset.sum_const_zero, le_rfl]
  · have hd (p q : Fin r × Fin 3) : rawWireDistance φ c p q = dist (points p) (points q) :=
      (hprice (Raw.diagonal (Fin 2) K (Fin 2)) ![p,q]).symm.trans (P.wire _)
    simp only [his, hprice]
    apply rawLogPrice_coupled_relocation φ c hc.le T (label 0) (label 1) (label 2) t ht _ _ π hπ
    · intro i
      rw [hd, hd]
      exact hza i
    · intro i
      rw [hd, hd]
      exact hzb i

/-- The synchronized endpoint coupling, with an arbitrary finite mark type. -/
theorem price_le_of_common_fraction {I : Type} [Fintype I] (T : Raw.{0} I K) (a z b : I → X)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (hza : ∀ i, dist (z i) (a i) = t * dist (a i) (b i))
    (hzb : ∀ i, dist (z i) (b i) = (1-t) * dist (a i) (b i)) :
    P.price T z ≤ (1-t) * P.price T a + t * P.price T b := by
  let e := Fintype.equivFin I
  let V := T.group e
  have he (p : I → X) : P.price T p = P.price V (p ∘ e.symm) := by
    have hp : (p ∘ e.symm) ∘ e = p := by funext i; simp
    simpa only [hp, V] using P.group T e (p ∘ e.symm)
  let M : CubeTable (Fintype.card I) := fun u ↦ P.price V (fun i ↦ if u i then b (e.symm i) else a (e.symm i))
  have h := CubeTable.synchronized_of_forall_couplings (M := M) ht
    (P.price_coupled_relocation V (a ∘ e.symm) (z ∘ e.symm) (b ∘ e.symm) (fun _ ↦ t)
      (fun _ ↦ ht) (fun i ↦ hza (e.symm i)) (fun i ↦ hzb (e.symm i)))
  rw [he z, he a, he b]
  exact h

end SpectralPlacementPrices

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.JointConvexity
section
/-! # Joint convexity for a finite family of marked indices

The endpoint law below is specified by its nonnegative masses and its
one-index marginals. This formulation permits any finite type of index names.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open scoped Classical

namespace SpectralPlacementPrices
open SiteTensor Relocation

/-- Joint convexity of placement, in the probability-law form of
Proposition 2.5. A fixed index is represented by equal endpoint positions. -/
theorem joint_convexity {K X : Type*} [Field K] [MetricSpace X] (P : SpectralPlacementPrices K X)
    {I : Type} [Fintype I] (T : Raw.{0} I K) (a z b : I → X) (t : I → ℝ)
    (ht : ∀ i, t i ∈ Set.Icc 0 1)
    (hza : ∀ i, dist (z i) (a i) = t i * dist (a i) (b i))
    (hzb : ∀ i, dist (z i) (b i) = (1-t i) * dist (a i) (b i))
    (μ : (I → Bool) → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (hmarg : ∀ i, (∑ x, if x i then μ x else 0) = t i) :
    P.price T z ≤ ∑ x : I → Bool, μ x * P.price T (fun i => if x i then b i else a i) := by
  let e := Fintype.equivFin I
  let f := e.arrowCongr (Equiv.refl Bool)
  let V := T.group e
  let π : CubeTable (Fintype.card I) := fun v => μ (f.symm v)
  have he (p : I → X) : P.price T p = P.price V (p ∘ e.symm) := by
    simpa [V, Function.comp_def] using P.group T e (p ∘ e.symm)
  have hπ : CubeTable.IsCoupling π (t ∘ e.symm) := by
    refine ⟨fun v => hμ (f.symm v), ?_, ?_⟩
    · exact (f.symm.sum_comp μ).trans hmass
    · intro j
      refine Eq.trans ?_ (hmarg (e.symm j))
      refine Fintype.sum_equiv f.symm _ _ fun x => ?_
      have hx : f.symm x (e.symm j) = x j := by simp [f, Equiv.arrowCongr]
      simp only [hx, π]
  have h := P.price_coupled_relocation V (a ∘ e.symm) (z ∘ e.symm) (b ∘ e.symm) (t ∘ e.symm)
    (fun j => ht (e.symm j)) (fun j => hza (e.symm j)) (fun j => hzb (e.symm j)) π hπ
  rw [he z]
  refine h.trans_eq ?_
  unfold CubeTable.cost
  refine Fintype.sum_equiv f.symm _ _ fun v => ?_
  rw [he]
  apply congrArg (μ (f.symm v) * ·)
  apply congrArg (P.price V)
  funext j
  have hx : f.symm v (e.symm j) = v j := by simp [f, Equiv.arrowCongr]
  simp only [Function.comp_apply, hx]

end SpectralPlacementPrices

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ConvexOnPrice
section
/-! # Joint convexity of tensor prices in a normed real spectral space -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open SiteTensor

/-- All placed tensor prices are jointly convex in a normed real vector space
with spectral prices. -/
theorem SpectralPlacementPrices.convexOn_price {K E : Type*} [Field K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (P : SpectralPlacementPrices K E)
    {I : Type} [Fintype I] (T : Raw.{0} I K) :
    ConvexOn ℝ Set.univ (P.price T) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have heq (u v : E) : a • u + b • v - u = b • (v-u) := by
    rw [show a = 1-b by linarith, sub_smul, one_smul, smul_sub]
    abel
  have heq' (u v : E) : a • u + b • v - v = a • (u-v) := by
    rw [show b = 1-a by linarith, sub_smul, one_smul, smul_sub]
    abel
  have h := P.price_le_of_common_fraction T x (a • x + b • y) y b
    ⟨hb, by linarith⟩ (fun i ↦ by
      rw [dist_eq_norm ((a • x + b • y) i)]
      change ‖a • x i + b • y i - x i‖ = b * dist (x i) (y i)
      rw [heq, norm_smul, Real.norm_of_nonneg hb, ← dist_eq_norm, dist_comm]) (fun i ↦ by
      rw [dist_eq_norm ((a • x + b • y) i)]
      change ‖a • x i + b • y i - y i‖ = (1-b) * dist (x i) (y i)
      rw [heq', norm_smul, Real.norm_of_nonneg ha, ← dist_eq_norm, show 1-b=a by linarith])
  simpa only [smul_eq_mul, show 1-b=a by linarith] using h

end SpectralBooks
end LinearAlgebra
end OAI
end
