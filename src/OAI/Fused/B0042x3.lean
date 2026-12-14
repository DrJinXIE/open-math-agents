-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.Topology.Algebra.SeparationQuotient.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic.Linarith

-- SOURCE OAI.LinearAlgebra.SpectralBooks.FiniteMetricModel
section
/-! # Finite metric configurations for spectral norm rigidity -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- Every finite labeled configuration of `E` occurs isometrically in `X`. -/
def FiniteMetricModel (X E : Type*) [PseudoMetricSpace X] [PseudoMetricSpace E] : Prop :=
  ∀ {I : Type} [Fintype I] (p : I → E), ∃ q : I → X, ∀ i j, dist (q i) (q j) = dist (p i) (p j)

/-- The finite-configuration form of the manuscript's norm rigidity criterion.
Translations into the sector let us use scale one here. -/
def SectorNormRigidity (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    FiniteMetricModel X E → Nonempty (InnerProductSpace ℝ E)

/-- A separate positive scale is allowed for each finite configuration. -/
def ScaledFiniteMetricModel (X E : Type*) [PseudoMetricSpace X] [PseudoMetricSpace E] : Prop :=
  ∀ {I : Type} [Fintype I] (p : I → E), ∃ c : ℝ, 0 < c ∧ ∃ q : I → X,
    ∀ i j, dist (q i) (q j) = c * dist (p i) (p j)

/-- Norm rigidity for finite configurations realized at independent positive scales. -/
def ScaledSectorNormRigidity (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    ScaledFiniteMetricModel X E → Nonempty (InnerProductSpace ℝ E)

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SectorQuadratic
section
/-!
# The Euclidean distance identity in a seminormed sector

After taking the separated quotient of the sector seminorm, every finite
configuration of this normed space can be translated into the positive
quadrant. Consequently the manuscript's finite-configuration norm rigidity
criterion applies even when the sector has a kernel.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

private theorem finite_translate_quadrant {I : Type} [Fintype I] (p : I → ℝ × ℝ) :
    ∃ k : ℝ × ℝ, ∀ i, 0 ≤ p i + k := by
  classical
  refine ⟨(∑ i, |(p i).1|, ∑ i, |(p i).2|), fun i ↦ ⟨?_, ?_⟩⟩
  · have hs : |(p i).1| ≤ ∑ j, |(p j).1| := Finset.single_le_sum
      (fun j _ ↦ abs_nonneg (p j).1) (Finset.mem_univ i)
    change 0 ≤ (p i).1 + ∑ j, |(p j).1|
    linarith [neg_le_abs (p i).1]
  · have hs : |(p i).2| ≤ ∑ j, |(p j).2| := Finset.single_le_sum
      (fun j _ ↦ abs_nonneg (p j).2) (Finset.mem_univ i)
    change 0 ≤ (p i).2 + ∑ j, |(p j).2|
    linarith [neg_le_abs (p i).2]

private theorem seminorm_sq_of_quotient_rigidity {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (N : Seminorm ℝ V)
    (hquot : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (π : V →ₗ[ℝ] E), Function.Surjective π → (∀ z, ‖π z‖ = N z) →
      Nonempty (InnerProductSpace ℝ E))
    (x y : V) (s t : ℝ) :
    N (s • x - t • y) ^ 2 = s ^ 2 * N x ^ 2 + t ^ 2 * N y ^ 2 +
      s * t * (N (x-y) ^ 2 - N x ^ 2 - N y ^ 2) := by
  classical
  let := N.toAddGroupSeminorm.toSeminormedAddCommGroup
  let : NormedSpace ℝ V := ⟨fun a z ↦ (map_smul_eq_mul N a z).le⟩
  let E := SeparationQuotient V
  let π : V →ₗ[ℝ] E := (SeparationQuotient.mkCLM ℝ V).toLinearMap
  have hπ : Function.Surjective π := SeparationQuotient.surjective_mk
  let : FiniteDimensional ℝ E := FiniteDimensional.of_surjective π hπ
  have hnorm (z : V) : ‖π z‖ = N z := rfl
  have hpar : ∀ x y : E, ‖x + y‖ * ‖x + y‖ + ‖x - y‖ * ‖x - y‖ =
      2 * (‖x‖ * ‖x‖ + ‖y‖ * ‖y‖) := by
    let : InnerProductSpace ℝ E := (hquot E π hπ hnorm).some
    exact parallelogram_law_with_norm_mul ℝ
  let : InnerProductSpace ℝ E := InnerProductSpace.ofNorm ℝ hpar
  simp only [← hnorm, map_sub, map_smul, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    real_inner_smul_left, real_inner_smul_right, mul_pow, sq_abs]
  ring

/-- Polarization of the sector seminorm. The expression at the right permits
computing the cosine coefficient from the three distances at parameter one. -/
theorem quadrant_seminorm_sq_of_rigidity {X : Type*} [MetricSpace X]
    (hX : SectorNormRigidity X) (H : ℝ × ℝ → X) (N : Seminorm ℝ (ℝ × ℝ))
    (hN : ∀ p q, 0 ≤ p → 0 ≤ q → dist (H p) (H q) = N (p - q))
    (x y : ℝ × ℝ) (s t : ℝ) :
    N (s • x - t • y) ^ 2 = s ^ 2 * N x ^ 2 + t ^ 2 * N y ^ 2 +
      s * t * (N (x-y) ^ 2 - N x ^ 2 - N y ^ 2) := by
  classical
  apply seminorm_sq_of_quotient_rigidity N _ x y s t
  intro E _ _ _ π hπ hnorm
  apply hX E
  intro I _ p
  choose v hv using fun i ↦ hπ (p i)
  obtain ⟨k, hk⟩ := finite_translate_quadrant v
  refine ⟨fun i ↦ H (v i + k), fun i j ↦ ?_⟩
  rw [hN _ _ (hk i) (hk j), add_sub_add_right_eq_sub, ← hv, ← hv, dist_eq_norm,
    ← map_sub, hnorm]

/-- Every finite set of coordinates can be moved into a patch by one translation
and positive dilation. If the pullback distances on this patch come from a seminorm,
scaled finite-configuration rigidity polarizes that seminorm on the entire plane. -/
theorem patch_seminorm_sq_of_rigidity {X : Type*} [MetricSpace X]
    (hX : ScaledSectorNormRigidity X) {C : Set (ℝ × ℝ)}
    (hfit : ∀ {I : Type} [Fintype I] (p : I → ℝ × ℝ),
      ∃ k : ℝ × ℝ, ∃ s : ℝ, 0 < s ∧ ∀ i, k + s • p i ∈ C)
    (H : ℝ × ℝ → X) (N : Seminorm ℝ (ℝ × ℝ))
    (hN : ∀ p ∈ C, ∀ q ∈ C, dist (H p) (H q) = N (p - q))
    (x y : ℝ × ℝ) (s t : ℝ) :
    N (s • x - t • y) ^ 2 = s ^ 2 * N x ^ 2 + t ^ 2 * N y ^ 2 +
      s * t * (N (x-y) ^ 2 - N x ^ 2 - N y ^ 2) := by
  classical
  apply seminorm_sq_of_quotient_rigidity N _ x y s t
  intro E _ _ _ π hπ hnorm
  apply hX E
  intro I _ p
  choose v hv using fun i ↦ hπ (p i)
  obtain ⟨k, s, hs, hk⟩ := hfit v
  refine ⟨s, hs, fun i ↦ H (k + s • v i), fun i j ↦ ?_⟩
  rw [hN _ (hk i) _ (hk j), add_sub_add_left_eq_sub, ← smul_sub, map_smul_eq_mul,
    Real.norm_of_nonneg hs.le, ← hv, ← hv, dist_eq_norm, ← map_sub, hnorm]

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Shorten
section
/-! # Moving the two crossing centers at smooth unit vectors

The shifted crossing supplies a lower bound on the larger of the two placement costs.
Testing it on small displacements gives the manuscript's squared dual norm inequality.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open Filter Topology
section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The limiting cost inequality for two shifted crossing factorizations, with arbitrary
centers on the two cuts. Each displayed cost accounts for one half of its symmetric placement. -/
def ShiftedCrossingCost (E : Type*) [NormedAddCommGroup E] : Prop :=
  ∀ (x y : E), ‖x‖ = 1 → ‖y‖ = 1 → ∀ t u δ : ℝ, 0 < t → 0 < u →
    -(t ^ 2 + u ^ 2) < δ → δ < t ^ 2 + u ^ 2 → ∀ p m : E,
    t + u ≤ max (t * ‖x - p‖ + u * ‖y - p‖ + ‖p‖ * Real.sqrt (t ^ 2 + u ^ 2 + δ))
      (t * ‖x - m‖ + u * ‖-y - m‖ + ‖m‖ * Real.sqrt (t ^ 2 + u ^ 2 - δ))

private theorem exists_positive_direction (L : E →L[ℝ] ℝ) {r : ℝ}
    (hr : 0 ≤ r) (h : r < ‖L‖) : ∃ z : E, r * ‖z‖ < L z := by
  obtain ⟨z, hz⟩ := L.exists_mul_lt_of_lt_opNorm hr h
  rw [Real.norm_eq_abs, lt_abs] at hz
  rcases hz with h | h
  · exact ⟨z, h⟩
  · exact ⟨-z, by simpa using h⟩

private theorem eventually_cost_lt {x y z : E} {f g : E →L[ℝ] ℝ} {t u r : ℝ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hf : HasFDerivAt (‖·‖) f x) (hg : HasFDerivAt (‖·‖) g y)
    (hz : r * ‖z‖ < t * f z + u * g z) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      t * ‖x - ε • z‖ + u * ‖y - ε • z‖ + ‖ε • z‖ * r < t + u := by
  let cost (ε : ℝ) := t * ‖x - ε • z‖ + u * ‖y - ε • z‖ + ε * (‖z‖ * r)
  have dx : HasDerivAt (fun ε : ℝ => ‖x - ε • z‖) (-f z) 0 := by
    simpa [HasLineDerivAt, sub_eq_add_neg] using hf.hasLineDerivAt (-z)
  have dy : HasDerivAt (fun ε : ℝ => ‖y - ε • z‖) (-g z) 0 := by
    simpa [HasLineDerivAt, sub_eq_add_neg] using hg.hasLineDerivAt (-z)
  have hd : HasDerivAt cost (t * -f z + u * -g z + ‖z‖ * r) 0 := by
    simpa [cost, Pi.add_def] using ((dx.const_mul t).add (dy.const_mul u)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (‖z‖ * r))
  have hs := hd.hasDerivWithinAt (s := Set.Ioi (0 : ℝ)) |>.limsup_slope_le'
    (Set.notMem_Ioi.mpr le_rfl) (show t * -f z + u * -g z + ‖z‖ * r < 0 by linarith)
  filter_upwards [hs, self_mem_nhdsWithin] with ε hε hpos
  have hp : 0 < ε := hpos
  rw [slope_def_field, sub_zero, div_lt_iff₀ hp, zero_mul, sub_lt_zero] at hε
  simpa [cost, norm_smul, Real.norm_eq_abs, abs_of_pos hp, mul_assoc, hx, hy] using hε

/-- Equation (crossing-dual) at the smooth unit vectors. A failed inequality provides
a single shift and directions along which both placement costs strictly decrease. -/
theorem ShiftedCrossingCost.smooth_dual {x y : E} {f g : E →L[ℝ] ℝ}
    (cost : ShiftedCrossingCost E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hf : HasFDerivAt (‖·‖) f x) (hg : HasFDerivAt (‖·‖) g y)
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ 2 * (t ^ 2 + u ^ 2) := by
  let A := ‖t • f + u • g‖
  let B := ‖t • f - u • g‖
  let S := t ^ 2 + u ^ 2
  have htf : ‖t • f‖ ≤ t := by
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos ht] using
      mul_le_mul_of_nonneg_left (hf.le_of_lipschitz lipschitzWith_one_norm) ht.le
  have hug : ‖u • g‖ ≤ u := by
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hu] using
      mul_le_mul_of_nonneg_left (hg.le_of_lipschitz lipschitzWith_one_norm) hu.le
  have hA : A ≤ t + u := (norm_add_le _ _).trans (add_le_add htf hug)
  have hB : B ≤ t + u := (norm_sub_le _ _).trans (add_le_add htf hug)
  have hA₀ : 0 ≤ A := norm_nonneg _
  have hB₀ : 0 ≤ B := norm_nonneg _
  have hA₂ : A ^ 2 ≤ 2 * S := by
    dsimp [S]; nlinarith [sq_le_sq' (by linarith : -(t + u) ≤ A) hA, sq_nonneg (t-u)]
  have hB₂ : B ^ 2 ≤ 2 * S := by
    dsimp [S]; nlinarith [sq_le_sq' (by linarith : -(t + u) ≤ B) hB, sq_nonneg (t-u)]
  change A ^ 2 + B ^ 2 ≤ 2 * S
  by_contra! hfail
  let δ := (A ^ 2 - B ^ 2) / 2
  have hmin : -S < δ := by dsimp [δ]; linarith
  have hmax : δ < S := by dsimp [δ]; linarith
  have hplus : Real.sqrt (S + δ) < A := by
    nlinarith [Real.sq_sqrt (show 0 ≤ S + δ by linarith), show S + δ < A ^ 2 by dsimp [δ]; linarith,
      Real.sqrt_nonneg (S + δ)]
  have hminus : Real.sqrt (S - δ) < B := by
    nlinarith [Real.sq_sqrt (show 0 ≤ S - δ by linarith), show S - δ < B ^ 2 by dsimp [δ]; linarith,
      Real.sqrt_nonneg (S - δ)]
  obtain ⟨p, hp⟩ := exists_positive_direction _ (Real.sqrt_nonneg _) hplus
  obtain ⟨m, hm⟩ := exists_positive_direction _ (Real.sqrt_nonneg _) hminus
  have hg' : HasFDerivAt (‖·‖) (-g) (-y) := by
    simpa using hg.hasFDerivAt_norm_smul_neg (show (-1 : ℝ) < 0 by norm_num)
  have ep := eventually_cost_lt hx hy hf hg (t := t) (u := u) (z := p) (by simpa using hp)
  have em := eventually_cost_lt hx (norm_neg y ▸ hy) hf hg' (t := t) (u := u) (z := m)
    (by simpa [sub_eq_add_neg] using hm)
  obtain ⟨ε, h₁, h₂⟩ := (ep.and em).exists
  exact (not_lt_of_ge (cost x y hx hy t u δ ht hu hmin hmax (ε • p) (ε • m)))
    (max_lt h₁ h₂)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Selector
section
/-! # Integral wire widths and the selector cost

In the missing-flat argument, a rational wire multiplicity is scaled to an
integral number of bits. A further tensor power pays for the choice among
`K * L^j` networks using the strict saving in total length.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- Scale every positive rational wire multiplicity to a positive bit width. -/
theorem exists_common_wire_width {E : Type*} [Fintype E] (w : E → ℚ) (hw : ∀ e, 0 < w e) :
    ∃ m : ℕ, 0 < m ∧ ∃ b : E → ℕ, ∀ e, 0 < b e ∧ (b e : ℚ) = m * w e := by
  classical
  let d (e : E) := (w e).den
  let rest (e : E) := ∏ i ∈ Finset.univ.erase e, d i
  refine ⟨∏ i, d i, Finset.prod_pos (fun i _ => (w i).den_pos), fun e =>
    rest e * (w e).num.toNat, ?_⟩
  intro e
  have hn := Rat.num_pos.mpr (hw e)
  have hnum : ((w e).num.toNat : ℚ) = (w e).num := by
    exact_mod_cast Int.toNat_of_nonneg hn.le
  have hd : rest e * d e = ∏ i, d i := Finset.prod_erase_mul _ _ (Finset.mem_univ e)
  refine ⟨Nat.mul_pos (Finset.prod_pos fun i _ => (w i).den_pos) (by omega), ?_⟩
  rw [← hd, Nat.cast_mul, Nat.cast_mul, hnum, mul_assoc]
  congr 1
  exact (Rat.den_mul_eq_num (w e)).symm

private theorem exists_nat_mul_gt (a : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ n : ℕ, 0 < n ∧ a < c * n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (a / c) 0)
  have hpos : (0 : ℝ) < n := (le_max_right _ _).trans_lt hn
  have hlt := (div_lt_iff₀ hc).mp ((le_max_left _ _).trans_lt hn)
  exact ⟨n, by exact_mod_cast hpos, by simpa [mul_comm] using hlt⟩

/-- Once the bit width pays for the exponential factor `L^j`, some positive
power pays for the remaining constant `K` in the number of summands. -/
theorem exists_selector_power {D m K L : ℕ} {γ : ℝ} (hK : 0 < K) (hL : 0 < L)
    (hm : 2 * (D : ℝ) * Real.logb 2 L < γ * m) :
    ∃ j : ℕ, 0 < j ∧
      (2 * (D : ℝ) - γ) * m * j + 2 * D * Real.logb 2 ((K * L ^ j : ℕ) : ℝ) <
        2 * D * m * j := by
  obtain ⟨j, hj, hpower⟩ := exists_nat_mul_gt (2 * (D : ℝ) * Real.logb 2 K) (sub_pos.mpr hm)
  refine ⟨j, hj, ?_⟩
  have hKn : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have hLn : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [Nat.cast_mul, Nat.cast_pow, Real.logb_mul hKn (pow_ne_zero _ hLn), Real.logb_pow]
  linarith only [hpower]

/-- The Euclidean cost of a scaled wire is bounded by its scaled length budget. -/
theorem scaled_wire_cost_le {w : ℚ} {b m : ℕ} {ℓ B : ℝ}
    (hb : (b : ℚ) = m * w) (hℓ : (w : ℝ) * ℓ ≤ B) : (b : ℝ) * ℓ ≤ B * m := by
  have h : (b : ℝ) = m * (w : ℝ) := by exact_mod_cast hb
  rw [h, mul_assoc, mul_comm B]
  exact mul_le_mul_of_nonneg_left hℓ (Nat.cast_nonneg _)

/-- A product of `j` wires has cost at most the sum of their common budgets. -/
theorem product_wire_cost_le {E : Type*} {b : E → ℕ} {ℓ : E → ℝ} {B : ℝ}
    (hwire : ∀ e, (b e : ℝ) * ℓ e ≤ B) {j : ℕ} (edges : Fin j → E) :
    ∑ i, (b (edges i) : ℝ) * ℓ (edges i) ≤ B * j := by
  calc
    _ ≤ ∑ _i : Fin j, B := Finset.sum_le_sum fun i _ ↦ hwire (edges i)
    _ = B * j := by simp [mul_comm]

/-- Choose the common wire scale before learning the prefactor `K` from
strict spectral comparison, as required by the shortening criterion. -/
theorem exists_selector_format {E : Type*} [Fintype E] (w : E → ℚ) (hw : ∀ e, 0 < w e)
    {D L : ℕ} (hL : 0 < L) {γ : ℝ} (hγ : 0 < γ) :
    ∃ m : ℕ, 0 < m ∧ ∃ b : E → ℕ,
      (∀ e, 0 < b e ∧ (b e : ℚ) = m * w e) ∧
      2 * (D : ℝ) * Real.logb 2 L < γ * m ∧
      ∀ K : ℕ, 0 < K → ∃ j : ℕ, 0 < j ∧
        (2 * (D : ℝ) - γ) * m * j + 2 * D * Real.logb 2 ((K * L ^ j : ℕ) : ℝ) <
          2 * D * m * j := by
  obtain ⟨q, hq, bits, hbits⟩ := exists_common_wire_width w hw
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  obtain ⟨n, hn, hbudget⟩ := exists_nat_mul_gt (2 * (D : ℝ) * Real.logb 2 L) (mul_pos hγ hq')
  have hm : 2 * (D : ℝ) * Real.logb 2 L < γ * ((n * q : ℕ) : ℝ) := by
    simpa [Nat.cast_mul, mul_left_comm, mul_comm, mul_assoc] using hbudget
  refine ⟨n * q, Nat.mul_pos hn hq, fun e ↦ n * bits e, ?_, hm, ?_⟩
  · intro e
    refine ⟨Nat.mul_pos hn (hbits e).1, ?_⟩
    simp only [Nat.cast_mul, (hbits e).2, mul_assoc]
  · exact fun _ hK ↦ exists_selector_power hK hL hm

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Alternative
section
/-!
# Rational wire widths for a missing flat

In the proof of the characteristic-wise alternative, the compact space `X` is the spectrum,
`price e` is the normalized binary price of a candidate pair, and `crossing` is the log-price of
the crossing tensor. A pair witnessing a strict comparison may vary with the spectral point.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set Filter Topology

/-- Rationally reducing every upper wire width preserves the strict covering inequality on the
entire compact spectrum. The proof takes a neighborhood of the whole spectrum at scale one. -/
theorem exists_rational_wire_widths {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    (cap : E → ℝ) (hcap : ∀ e, 0 < cap e) (price : E → X → ℝ) (crossing : X → ℝ)
    (hprice : ∀ e, Continuous (price e)) (hcrossing : Continuous crossing)
    (hnonneg : ∀ e x, 0 ≤ price e x)
    (hstrict : ∀ x, ∃ e, crossing x < cap e * price e x) :
    ∃ w : E → ℚ, (∀ e, 0 < w e ∧ (w e : ℝ) < cap e) ∧
      ∀ x, ∃ e, crossing x < w e * price e x := by
  let U : Set (ℝ × X) := ⋃ e, {p | crossing p.2 < p.1 * cap e * price e p.2}
  have hU : IsOpen U := by
    refine isOpen_iUnion fun e ↦ isOpen_lt (hcrossing.comp continuous_snd) ?_
    exact (continuous_fst.mul continuous_const).mul ((hprice e).comp continuous_snd)
  have hone : ({1} : Set ℝ) ×ˢ (univ : Set X) ⊆ U := by
    rintro ⟨t, x⟩ ⟨(rfl : t = 1), -⟩
    obtain ⟨e, he⟩ := hstrict x
    exact mem_iUnion_of_mem e (by simpa using he)
  obtain ⟨u, v, hu, _, h1, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hU hone
  have hu' : u ∈ 𝓝[<] (1 : ℝ) := nhdsWithin_le_nhds (hu.mem_nhds (h1 rfl))
  obtain ⟨t, htu, ht0, ht1⟩ := Filter.nonempty_of_mem
    (inter_mem hu' (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from zero_lt_one)))
  have hbound (e) : t * cap e < cap e := mul_lt_of_lt_one_left (hcap e) ht1
  choose w hw using fun e ↦ exists_rat_btwn (hbound e)
  refine ⟨w, fun e ↦ ⟨?_, (hw e).2⟩, ?_⟩
  · exact_mod_cast (mul_pos ht0 (hcap e)).trans (hw e).1
  · intro x
    obtain ⟨e, he⟩ := mem_iUnion.mp (huv (mk_mem_prod htu (hv (mem_univ x))))
    exact ⟨e, he.trans_le (mul_le_mul_of_nonneg_right (hw e).1.le (hnonneg e x))⟩

/-- For finitely many pairs the rational choice saves the same positive amount of Euclidean
length on every pair, while still beating the crossing at every spectral point. -/
theorem exists_wire_length_saving {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [Fintype E] [Nonempty E] {D : ℕ} (hD : 0 < D) (len : E → ℝ)
    (hlen : ∀ e, 0 < len e) (price : E → X → ℝ) (crossing : X → ℝ)
    (hprice : ∀ e, Continuous (price e)) (hcrossing : Continuous crossing)
    (hnonneg : ∀ e x, 0 ≤ price e x)
    (hstrict : ∀ x, ∃ e, crossing x < (2 * D / len e) * price e x) :
    ∃ (w : E → ℚ) (γ : ℝ), 0 < γ ∧ (∀ e, 0 < w e ∧ (w e : ℝ) * len e ≤ 2 * D - γ) ∧
      ∀ x, ∃ e, crossing x < w e * price e x := by
  obtain ⟨w, hw, hcover⟩ := exists_rational_wire_widths (fun e ↦ 2 * D / len e)
    (fun e ↦ div_pos (by positivity) (hlen e)) price crossing hprice hcrossing hnonneg hstrict
  obtain ⟨a, _, ha⟩ := Finset.univ.exists_max_image (fun e ↦ (w e : ℝ) * len e)
    Finset.univ_nonempty
  refine ⟨w, 2 * D - w a * len a, sub_pos.mpr ((lt_div_iff₀ (hlen a)).mp (hw a).2),
    fun e ↦ ⟨(hw e).1, ?_⟩, hcover⟩
  simpa using ha e (Finset.mem_univ e)

/-- Starting with the pointwise ratio obstruction, choose a single bit width and a list of
integer-width wires covering the spectrum. For every comparison prefactor `K`, some power has
strictly smaller cost than the direct diameters, even after all summand indices are broadcast. -/
theorem exists_shorter_wire_products {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [Fintype E] [Nonempty E] {D : ℕ} (hD : 0 < D) (len : E → ℝ)
    (hlen : ∀ e, 0 < len e) (price : E → X → ℝ) (crossing : X → ℝ)
    (hprice : ∀ e, Continuous (price e)) (hcrossing : Continuous crossing)
    (hnonneg : ∀ e x, 0 ≤ price e x)
    (hstrict : ∀ x, ∃ e, crossing x < (2 * D / len e) * price e x) :
    ∃ m : ℕ, 0 < m ∧ ∃ b : E → ℕ, (∀ e, 0 < b e) ∧
      (∀ x, ∃ e, m * crossing x < b e * price e x) ∧
      ∀ K : ℕ, 0 < K → ∃ j : ℕ, 0 < j ∧ ∃ budget : ℝ,
        (∀ edges : Fin j → E, ∑ i, b (edges i) * len (edges i) ≤ budget) ∧
        budget + 2 * D * Real.logb 2 ((K * Fintype.card E ^ j : ℕ) : ℝ) < 2 * D * m * j := by
  obtain ⟨w, γ, hγ, hw, hcover⟩ := exists_wire_length_saving hD len hlen price crossing
    hprice hcrossing hnonneg hstrict
  obtain ⟨m, hm, b, hb, _, hamp⟩ := exists_selector_format (D := D) w (fun e ↦ (hw e).1)
    (Fintype.card_pos (α := E)) hγ
  refine ⟨m, hm, b, fun e ↦ (hb e).1, ?_, ?_⟩
  · intro x
    obtain ⟨e, he⟩ := hcover x
    have heq : (b e : ℝ) = m * (w e : ℝ) := by exact_mod_cast (hb e).2
    refine ⟨e, ?_⟩
    rw [heq, mul_assoc]
    exact mul_lt_mul_of_pos_left he (by exact_mod_cast hm)
  · intro K hK
    obtain ⟨j, hj, hcost⟩ := hamp K hK
    refine ⟨j, hj, _, ?_, hcost⟩
    exact product_wire_cost_le (fun e ↦ scaled_wire_cost_le (hb e).2 (hw e).2)

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Width
section
/-!
# Mean width of a finite Euclidean configuration

We use the Gaussian normalization of the manuscript. The first variation when a
site leaves the origin is an integral over the directions supported at the origin.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Support function of a finite nonempty set of sites. -/
def support (S : Finset E) (hS : S.Nonempty) (u : E) : ℝ :=
  S.sup' hS (fun x ↦ ⟪u, x⟫)

theorem support_insert (S : Finset E) (hS : S.Nonempty) (v u : E) :
    support (insert v S) (Finset.insert_nonempty v S) u =
      max ⟪u, v⟫ (support S hS u) :=
  Finset.sup'_insert hS _

theorem support_smul (S : Finset E) (hS : S.Nonempty) (u : E) {a : ℝ} (ha : 0 ≤ a) :
    support (S.image (a • ·)) (hS.image _) u = a * support S hS u := by
  unfold support
  rw [Finset.sup'_image]
  simpa only [Function.comp_apply, real_inner_smul_right] using
    (Finset.apply_sup'_eq_sup'_comp hS (a * ·)
      (fun b c ↦ mul_max_of_nonneg b c ha) (f := fun x ↦ ⟪u, x⟫)).symm

theorem support_nonneg_of_zero_mem {S : Finset E} (h0 : 0 ∈ S) (u : E) :
    0 ≤ support S ⟨0, h0⟩ u := by
  simpa only [support, inner_zero_right] using S.le_sup' (fun x ↦ ⟪u, x⟫) h0

/-- Directions at which the origin supports the given configuration. -/
def normalConeAtZero (S : Finset E) : Set E :=
  {u | ∀ x ∈ S, ⟪u, x⟫ ≤ 0}

theorem mem_normalConeAtZero_iff {S : Finset E} (h0 : 0 ∈ S) (u : E) :
    u ∈ normalConeAtZero S ↔ support S ⟨0, h0⟩ u = 0 := by
  change (∀ x ∈ S, ⟪u, x⟫ ≤ 0) ↔ _
  rw [← Finset.sup'_le_iff ⟨0, h0⟩ (fun x ↦ ⟪u, x⟫)]
  exact ⟨(le_antisymm · (support_nonneg_of_zero_mem h0 u)), Eq.le⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem measurableSet_normalConeAtZero (S : Finset E) : MeasurableSet (normalConeAtZero S) := by
  have heq : normalConeAtZero S = ⋂ x ∈ (S : Set E), {u : E | ⟪u, x⟫ ≤ 0} := by
    ext
    simp [normalConeAtZero]
  rw [heq]
  exact .biInter S.countable_toSet fun x _ ↦
    measurableSet_le (f := fun u : E ↦ ⟪u, x⟫) (by fun_prop) measurable_const

/-- Gaussian mean width, normalized to give a segment its Euclidean length. -/
def meanWidth (S : Finset E) (hS : S.Nonempty) : ℝ :=
  Real.sqrt (2 * Real.pi) * ∫ u, support S hS u ∂stdGaussian E

theorem integrable_support (S : Finset E) (hS : S.Nonempty) :
    Integrable (support S hS) (stdGaussian E) := by
  have heq : support S hS = S.sup' hS (fun x u ↦ ⟪u, x⟫) := by
    funext u
    exact (Finset.sup'_apply hS (fun (x u : E) ↦ ⟪u, x⟫) u).symm
  rw [heq]
  refine Finset.sup'_induction hS _ (p := fun f : E → ℝ ↦ Integrable f (stdGaussian E))
    (fun _ hf _ hg ↦ hf.sup hg) (fun x _ ↦ ?_)
  exact (IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const x

omit [BorelSpace E] in
theorem meanWidth_smul (S : Finset E) (hS : S.Nonempty) {a : ℝ} (ha : 0 ≤ a) :
    meanWidth (S.image (a • ·)) (hS.image _) = a * meanWidth S hS := by
  simp only [meanWidth, support_smul S hS _ ha, integral_const_mul, ← mul_assoc]
  rw [mul_comm (Real.sqrt _)]

/-- The exact width increment upon adjoining a site to a dilation. -/
theorem meanWidth_insert_smul_sub (S : Finset E) (hS : S.Nonempty) (v : E)
    {a : ℝ} (ha : 0 ≤ a) :
    meanWidth (insert v (S.image (a • ·))) (Finset.insert_nonempty _ _) -
      meanWidth (S.image (a • ·)) (hS.image _) =
    Real.sqrt (2 * Real.pi) *
      ∫ u, max (⟪u, v⟫ - a * support S hS u) 0 ∂stdGaussian E := by
  unfold meanWidth
  rw [← mul_sub, ← integral_sub (integrable_support _ _) (integrable_support _ _)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  simp only [support_insert _ (hS.image _), support_smul S hS u ha]
  rcases le_total ⟪u, v⟫ (a * support S hS u) with h | h
  · simp [max_eq_right h, max_eq_right (sub_nonpos.mpr h)]
  · simp [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]

private theorem tendsto_max_sub_mul (b : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun a : ℝ ↦ max (b - a * s) 0) atTop
      (𝓝 (if s = 0 then max b 0 else 0)) := by
  by_cases h : s = 0
  · simp [h]
  · simp only [h, ite_false]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (b / s)] with a ha
    exact (max_eq_right (sub_nonpos.mpr ((div_le_iff₀ (lt_of_le_of_ne hs (Ne.symm h))).mp ha))).symm

/-- The large-dilation limit in the width-marginal formula, using the equivalent
Gaussian integral of the support function. -/
theorem tendsto_meanWidth_insert_smul_sub {S : Finset E} (h0 : 0 ∈ S) (v : E) :
    Tendsto (fun a : ℝ ↦
      meanWidth (insert v (S.image (a • ·))) (Finset.insert_nonempty _ _) -
        meanWidth (S.image (a • ·)) (Finset.Nonempty.image ⟨0, h0⟩ _)) atTop
      (𝓝 (Real.sqrt (2 * Real.pi) *
        ∫ u in normalConeAtZero S, max ⟪u, v⟫ 0 ∂stdGaussian E)) := by
  have hS : S.Nonempty := ⟨0, h0⟩
  have hv : Integrable (fun u : E ↦ ⟪u, v⟫) (stdGaussian E) :=
    (IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const v
  rw [← integral_indicator (measurableSet_normalConeAtZero S)]
  apply Filter.Tendsto.congr' _ (tendsto_const_nhds.mul
    (tendsto_integral_filter_of_dominated_convergence (fun u : E ↦ max ⟪u, v⟫ 0)
      (μ := stdGaussian E) (F := fun (a : ℝ) u ↦ max (⟪u, v⟫ - a * support S hS u) 0)
      ?_ ?_ (hv.sup (integrable_const 0)) ?_))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
    exact (meanWidth_insert_smul_sub S hS v ha).symm
  · exact .of_forall fun a ↦
      ((hv.sub ((integrable_support S hS).const_mul a)).sup (integrable_const 0)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
    refine ae_of_all _ fun u ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le_max (sub_le_self _ (mul_nonneg ha (support_nonneg_of_zero_mem h0 u))) le_rfl
  · refine ae_of_all _ fun u ↦ ?_
    simpa only [Set.indicator_apply, mem_normalConeAtZero_iff h0] using
      tendsto_max_sub_mul ⟪u, v⟫ (support_nonneg_of_zero_mem h0 u)

/-- Right derivative at the instant when the added site separates from the origin. -/
theorem hasDerivWithinAt_meanWidth_insert {S : Finset E} (h0 : 0 ∈ S) (v : E) :
    HasDerivWithinAt
      (fun h : ℝ ↦ meanWidth (insert (h • v) S) (Finset.insert_nonempty _ _))
      (Real.sqrt (2 * Real.pi) *
        ∫ u in normalConeAtZero S, max ⟪u, v⟫ 0 ∂stdGaussian E) (Set.Ioi 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi]
  apply ((tendsto_meanWidth_insert_smul_sub h0 v).comp tendsto_inv_nhdsGT_zero).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hp : (0 : ℝ) < h := hh
  have hS : S.Nonempty := ⟨0, h0⟩
  have hmove := meanWidth_smul (insert (h • v) S) (Finset.insert_nonempty _ _)
    (inv_nonneg.mpr hp.le)
  simp only [Finset.image_insert, inv_smul_smul₀ hp.ne'] at hmove
  simp only [Function.comp_apply, slope_def_field, zero_smul, Finset.insert_eq_of_mem h0,
    sub_zero, hmove, meanWidth_smul S hS (inv_nonneg.mpr hp.le)]
  ring

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.WidthLimit
section
/-! # Continuity of Gaussian mean width for finite configurations -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical

section

variable {A E : Type*} [Fintype A] [Nonempty A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Mean width converges when each site of a fixed finite configuration converges.
The limiting configuration may have coincident sites. -/
theorem tendsto_meanWidth_image [DecidableEq E] {f : ℕ → A → E} {g : A → E}
    (hf : ∀ i, Tendsto (fun n ↦ f n i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ meanWidth (Finset.univ.image (f n)) (Finset.univ_nonempty.image _))
      atTop (𝓝 (meanWidth (Finset.univ.image g) (Finset.univ_nonempty.image _))) := by
  let R := Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖g i‖ + 1
  have hR : ∀ᶠ n in atTop, ∀ i, ‖f n i‖ ≤ R := by
    apply eventually_all.mpr
    intro i
    have hi : ‖g i‖ < ‖g i‖ + 1 := lt_add_one _
    filter_upwards [(hf i).norm.eventually_lt_const hi] with n hn
    exact hn.le.trans (Finset.le_sup' (fun j ↦ ‖g j‖ + 1) (Finset.mem_univ i))
  unfold meanWidth
  apply tendsto_const_nhds.mul
  apply tendsto_integral_filter_of_dominated_convergence (fun u : E ↦ ‖u‖ * R)
  · exact .of_forall fun n ↦ (integrable_support _ _).aestronglyMeasurable
  · filter_upwards [hR] with n hn
    refine ae_of_all _ fun u ↦ ?_
    simp only [support, Finset.sup'_image, Function.comp_apply]
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ ⟪u, f n i⟫)
    rw [hi]
    exact (norm_inner_le_norm u (f n i)).trans (mul_le_mul_of_nonneg_left (hn i) (norm_nonneg u))
  · exact (IsGaussian.integrable_fun_id (μ := stdGaussian E)).norm.mul_const R
  · refine ae_of_all _ fun u ↦ ?_
    simp only [support, Finset.sup'_image, Function.comp_apply]
    exact Tendsto.finset_sup'_nhds_apply Finset.univ_nonempty
      fun i _ ↦ tendsto_const_nhds.inner (hf i)

end

end SpectralBooks
end LinearAlgebra
end OAI
end
