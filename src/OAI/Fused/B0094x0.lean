-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0062x4
import OAI.Fused.B0056x5
import OAI.Fused.B0056x3
import OAI.Fused.B0069
import OAI.Fused.B0046x3
import OAI.Fused.B0057
import OAI.Fused.B0045
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

-- SOURCE OAI.LinearAlgebra.SpectralBooks.ProfileWireCost
section
/-! # Cost of the grouped wires and selector cables of one profile -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Crossing

open scoped BigOperators
noncomputable section

/-- A block of `n` width-`b` strings carries exactly `n*b` bits. -/
def blockCable (n b : ℕ) : (Fin n → Fin b → Bool) ≃ (Fin (n*b) → Bool) :=
  (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl _))

/-- The number of cables is fixed by the one-copy configuration. Data widths are multiples of
letter counts, and each center-to-endpoint selector cable carries `j*b` bits. -/
def profileWireCost {D A : ℕ} (count : Fin A → ℕ)
    (wires : (a : Fin A) → Fin (count a) → Wire (AxisSite D)) (π : Fin A → ℕ) (j b : ℕ) : ℝ :=
  (∑ a, ∑ u, ((π a * (wires a u).width : ℕ) : ℝ) *
    dist (axisPoint (wires a u).left) (axisPoint (wires a u).right)) +
  ∑ v : Fin D × Bool, ((j * b : ℕ) : ℝ) * dist (axisPoint none) (axisPoint (some v))

theorem profileWireCost_le {D A m j b : ℕ} {budget ν : ℝ} {count : Fin A → ℕ}
    {wires : (a : Fin A) → Fin (count a) → Wire (AxisSite D)} {π : Fin A → ℕ}
    (hπ : ∑ a, π a = j)
    (hcost : ∀ a, ∑ u, wireCost (fun p q ↦ dist (axisPoint p) (axisPoint q)) (wires a u) ≤ budget)
    (hsave : budget + 2 * D * b ≤ (1 - ν) * 2 * D * m) :
    profileWireCost count wires π j b ≤ (1 - ν) * 2 * D * m * j := by
  have hunit (v : Fin D × Bool) : dist (axisPoint none) (axisPoint (some v)) = 1 := by
    rcases v with ⟨i, e⟩
    cases e <;> simp [axisPoint]
  have hc (a : Fin A) :
      ∑ u, ((π a * (wires a u).width : ℕ) : ℝ) *
          dist (axisPoint (wires a u).left) (axisPoint (wires a u).right) ≤ (π a : ℝ) * budget := by
    simpa only [wireCost, Finset.mul_sum, Nat.cast_mul, mul_assoc] using
      mul_le_mul_of_nonneg_left (hcost a) (Nat.cast_nonneg (π a))
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun a _ ↦ hc a)
  rw [← Finset.sum_mul, ← Nat.cast_sum, hπ] at hsum
  simp only [Nat.cast_mul] at hsum
  unfold profileWireCost
  simp only [hunit, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  nlinarith [mul_le_mul_of_nonneg_right hsave (Nat.cast_nonneg j)]

end
end Crossing

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ProfileShortening
section
/-! # Shortening with profiles from an exact sum of crossing networks

The finite set of term cables is reused at every power. The endpoints reorder their external
slots by the common selector. A cable of one term carries the strings of its consecutive
occurrences, ordered by their positions in the selected word.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Crossing

noncomputable section
open scoped BigOperators Classical

variable {F : Type*} [CommSemiring F] {D M A b j : ℕ} {budget : ℝ}

/-- Data assigned to all shared wires of one summand. -/
abbrev CrossingNetworkSum.Assignment (S : CrossingNetworkSum F D M A budget) (a : Fin A) :=
  (u : Fin (S.count a)) → BitString (S.wires a u).width

/-- At one vertex use its incident bits and the external data in the original word slot. -/
private def profileEntry (S : CrossingNetworkSum F D M A budget)
    (x : Fin j → (v : AxisSite D) → AxisLeg M v)
    (a : Fin A) (i : Fin j) (s : S.Assignment a) (v : AxisSite D) : F :=
  S.tables a v (x i v) (fun u ↦ (S.wires a u).basisTerm (s u) v)

/-- Local contraction for a fixed histogram. The selectors have `j*b` bits each. For each wire
of summand `a`, the corresponding block in `z` has `π a` strings of that wire's width. -/
def profileContraction (S : CrossingNetworkSum F D M A budget)
    (code : Fin A ↪ BitString b) (π : Fin A → ℕ)
    (x : Fin j → (v : AxisSite D) → AxisLeg M v) : F :=
  ∑ z : (a : Fin A) → Fin (π a) → S.Assignment a,
    selectorBroadcast (profileCode (π := π) (j := j) code) fun v w ↦
      ∏ a, ∏ k, profileEntry S x a (w.occurrence a k).val (z a k) v

/-- The original multiplicities and external slots are preserved, in every characteristic. -/
theorem profileContraction_eq (S : CrossingNetworkSum F D M A budget)
    (code : Fin A ↪ BitString b) (π : Fin A → ℕ)
    (x : Fin j → (v : AxisSite D) → AxisLeg M v) :
    profileContraction S code π x =
      ∑ w : WordsOfContent (Fin j) (Fin A) π,
        ∏ i, network (S.wires (w.val i)) (S.tables (w.val i)) (x i) := by
  simp only [profileContraction, selectorBroadcast_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [network, Fintype.prod_sum]
  symm
  apply Fintype.sum_equiv (w.assignmentEquiv S.Assignment)
  intro s
  let entry (a : Fin A) (i : Fin j) (u : S.Assignment a) := ∏ v, profileEntry S x a i u v
  change ∏ i, entry (w.val i) i (s i) = _
  rw [w.contraction_prod_blocks entry]
  dsimp [entry]
  conv_lhs =>
    congr
    · skip
    · ext a
      rw [Finset.prod_comm]
  rw [Finset.prod_comm]

/-- A fixed one-copy identity and profile shortening at every power. The same local wiring rule
and finite sets of terminals and data cables work for every histogram, and all selector cables
are included in the relative saving. -/
def HasProfileShortening (F : Type*) [CommSemiring F] (D : ℕ) : Prop :=
    ∃ (m A b : ℕ) (budget ν : ℝ) (S : CrossingNetworkSum F D m A budget)
      (code : Fin A ↪ BitString b), 0 < m ∧ 0 < A ∧ 0 < ν ∧ ν < 1 ∧
      ∀ (j : ℕ) (π : Fin A → ℕ), ∑ a, π a = j →
        profileWireCost S.count S.wires π j b ≤ (1 - ν) * 2 * D * m * j ∧
        ∀ x : Fin j → (v : AxisSite D) → AxisLeg m v,
          profileContraction S code π x =
            ∑ w : WordsOfContent (Fin j) (Fin A) π,
              ∏ i, network (S.wires (w.val i)) (S.tables (w.val i)) (x i)

/-- The exact-identity case of the companion manuscript's shortening lemma. -/
theorem ShortenedCrossing.hasProfileShortening (h : ShortenedCrossing F D M)
    (hD : 2 ≤ D) (hM : 0 < M) : HasProfileShortening F D := by
  obtain ⟨m, A, b, budget, ν, hm, hA, hν, hν', hsave, ⟨code⟩, ⟨S⟩⟩ :=
    h.exists_profile_block (by omega) hM
  exact ⟨m, A, b, budget, ν, S, code, hm, hA, hν, hν', fun j π hπ ↦
    ⟨profileWireCost_le hπ S.cost_le hsave, profileContraction_eq S code π⟩⟩

end
end Crossing

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.MatrixPower
section
/-! # Tensor powers of rectangular matrix multiplication -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation

private theorem matrixCoefficients_rankAtMost_reindex {F A B C A' B' C' : Type*}
    [Field F] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    [DecidableEq A'] [DecidableEq B'] [DecidableEq C']
    (f : A' ≃ A) (g : B' ≃ B) (j : C' ≃ C) {r : ℕ}
    (h : Tensor.RankAtMost (Tensor.matrixCoefficients (K := F) A B C) r) :
    Tensor.RankAtMost (Tensor.matrixCoefficients (K := F) A' B' C') r := by
  have h' := h.pullback (Prod.map f g) (Prod.map g j) (Prod.map j f)
  convert h' using 1
  funext x y z
  simp [Tensor.pullback, Tensor.matrixCoefficients]

/-- The `k`-fold tensor power of a matrix multiplication tensor has the same rank
as the matrix multiplication tensor with each wire dimension raised to `k`. -/
theorem tensorRank_matrixTensor_power (F : Type*) [Field F] (a b c k : ℕ) :
    tensorRank (Tensor.power (matrixTensor F a b c) k) =
      tensorRank (matrixTensor F (a ^ k) (b ^ k) (c ^ k)) := by
  let e (n : ℕ) : (Fin k → Fin n) ≃ Fin (n ^ k) := Fintype.equivFinOfCardEq (by simp)
  apply le_antisymm <;> apply tensorRank_le_of_rankAtMost
  · have h := matrixCoefficients_rankAtMost_reindex (e c) (e a) (e b)
      (rankAtMost_tensorRank (matrixTensor F (a ^ k) (b ^ k) (c ^ k)))
    have h' := h.pullback
      (fun x : Fin k → Fin c × Fin a => (fun i => (x i).1, fun i => (x i).2))
      (fun y : Fin k → Fin a × Fin b => (fun i => (y i).1, fun i => (y i).2))
      (fun z : Fin k → Fin b × Fin c => (fun i => (z i).1, fun i => (z i).2))
    convert h' using 1
    funext x y z
    exact Tensor.matrixCoefficients_power k
      (fun i => (x i).1, fun i => (x i).2)
      (fun i => (y i).1, fun i => (y i).2)
      (fun i => (z i).1, fun i => (z i).2)
  · exact matrixCoefficients_rankAtMost_reindex (e c).symm (e a).symm (e b).symm
      (matrix_power_rankAtMost F k)

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StudentHeight
section
/-! # The Student bound from the spine-ball price inequality

Conditioning on the Gaussian spine radius evaluates each expected positive
part. At the optimizing height the Laplace transform term cancels the price of
the load, and size-biasing the radius leaves a Student upper tail.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-- Expected increase of the support of the spine ball on adding a tip of height `a`. -/
def spineHinge (q : ℕ) (a : ℝ) : ℝ :=
  ∫ h : ℝ, chiDensity q h * ∫ z : ℝ, max (a * z - h) 0 ∂gaussianReal 0 1

/-- Evaluating the radial and normal integrals leaves an exponential moment
and a size-biased Gaussian upper tail. -/
theorem spineHinge_eq {q : ℕ} (hq : 0 < q) {a : ℝ} (ha : 0 < a) :
    spineHinge q a =
      (a * (Real.sqrt (2 * Real.pi))⁻¹) * (1 + a⁻¹ ^ 2) ^ (-(q : ℝ) / 2) -
      chiMean q * studentTail (q + 1) (Real.sqrt ((q : ℝ) + 1) / a) := by
  have hd : (Real.sqrt ((q : ℝ) + 1)) ≠ 0 := by positivity
  have hratio : Real.sqrt ((q : ℝ) + 1) / a / Real.sqrt (↑(q + 1 : ℕ)) = a⁻¹ := by
    push_cast
    field_simp
  have hp (h : ℝ) : chiDensity q h * (∫ z, max (a * z - h) 0 ∂gaussianReal 0 1) =
      a * (Real.sqrt (2 * Real.pi))⁻¹ * (chiDensity q h * Real.exp (-(a⁻¹ ^ 2 * h ^ 2) / 2)) -
        chiMean q * (chiDensity (q+1) h * normalTail (a⁻¹ * h)) := by
    rw [normalHinge_integral a h ha, mul_sub, ← mul_assoc (chiMean q), ← chiDensity_sizeBias hq,
      show h / a = a⁻¹ * h by ring, mul_pow]
    ring
  simp only [spineHinge, hp, studentTail, hratio]
  rw [integral_sub ((integrable_chiDensity_laplace hq (sq_nonneg a⁻¹)).const_mul _)
      ((integrable_chiDensity_mul_normalTail (Nat.succ_pos q) a⁻¹).const_mul _),
    integral_const_mul, integral_const_mul, integral_chiDensity_laplace hq (sq_nonneg a⁻¹)]

theorem spineHinge_nonneg {q : ℕ} (hq : 0 < q) (a : ℝ) : 0 ≤ spineHinge q a :=
  integral_nonneg fun h ↦ mul_nonneg (chiDensity_nonneg hq h)
    (integral_nonneg fun _ ↦ le_max_right _ _)

theorem tendsto_spineHinge_zero {q : ℕ} (hq : 0 < q) :
    Tendsto (spineHinge q) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun a : ℝ ↦ a * (Real.sqrt (2 * Real.pi))⁻¹) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuousWithinAt_id (s := Ioi 0) (x := (0 : ℝ))).tendsto.mul_const
      (Real.sqrt (2 * Real.pi))⁻¹
  apply tendsto_const_nhds.squeeze' hlim (Eventually.of_forall (spineHinge_nonneg hq))
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hap : 0 < a := ha
  rw [spineHinge_eq hq hap]
  apply (sub_le_self _ (mul_nonneg (chiMean_pos hq).le (studentTail_nonneg _ _))).trans
  exact mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg a⁻¹]) (by have := Nat.cast_nonneg (α := ℝ) q; linarith))

/-- The finite Student tail test for nonnegative loads, deduced from the
spine-ball price inequality for all positive choices of tip heights. -/
theorem student_bound_of_spine_price {ι : Type*} [Fintype ι] {q : ℕ} (hq : 0 < q)
    {L : ℝ} (hL : 0 ≤ L) {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i) (hmL : ∀ i, m i ≤ L)
    (hprice : ∀ a : ι → ℝ, (∀ i, 0 < a i) →
      ∑ i, a i * m i ≤ L * Real.sqrt (2 * Real.pi) * (chiMean q + ∑ i, spineHinge q (a i))) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < m i),
      studentTail (q + 1) (Real.sqrt (((q : ℝ) + 1) * ((L / m i) ^ (2 / (q : ℝ)) - 1))) ≤ 1 := by
  classical
  obtain rfl | hL := hL.eq_or_lt
  · have hm0 (i : ι) : m i = 0 := le_antisymm (hmL i) (hm i)
    simp [hm0]
  let k := L * Real.sqrt (2 * Real.pi)
  have hk : 0 < k := by dsimp [k]; positivity
  apply student_bound_of_height (C := k * chiMean q) (cost := fun a ↦ k * spineHinge q a)
    (tailAtLoad := fun x ↦ studentTail (q + 1)
      (Real.sqrt (((q : ℝ) + 1) * ((L / x) ^ (2 / (q : ℝ)) - 1))))
    (mul_pos hk (chiMean_pos hq)) hL hm hmL
  · simpa only [mul_add, Finset.mul_sum, k] using hprice
  · simpa using (tendsto_spineHinge_zero hq).const_mul k
  · intro x hx hxL
    obtain ⟨a, ha, hcancel, hthreshold⟩ := exists_studentHeight hq hx hxL
    refine ⟨a, ha, ?_⟩
    rw [spineHinge_eq hq ha, hthreshold]
    have hid : k * (a * (Real.sqrt (2 * Real.pi))⁻¹ * (1 + a⁻¹ ^ 2) ^ (-(q : ℝ) / 2)) =
        a * x := by
      rw [← hcancel]
      calc
        _ = a * (L * (1 + a⁻¹ ^ 2) ^ (-(q : ℝ) / 2)) *
              (Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi))⁻¹) := by dsimp [k]; ring
        _ = _ := by rw [mul_inv_cancel₀ (by positivity), mul_one]
    rw [mul_sub k, hid]
    linarith only
  · apply (studentTail_continuous (Nat.succ_pos q)).continuousAt.comp_continuousWithinAt
    exact (continuousWithinAt_const.mul
      (((continuousWithinAt_const.div continuousWithinAt_id hL.ne').rpow_const
        (Or.inl (div_ne_zero hL.ne' hL.ne'))).sub continuousWithinAt_const)).sqrt

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpineRadial
section
/-! # The Student test for a Gaussian spine

The product integral for each tip separates into an expectation over the
spine radius and one over the independent normal page coordinate.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]

/-- Express the spine-ball cost in terms of the chi mean and the radial hinge gains. -/
theorem spineBallExpectation_eq_radial {q : ℕ} (hE : Module.finrank ℝ E = q)
    (hq : 0 < q) (a : ι → ℝ) :
    spineBallExpectation E a = chiMean q + ∑ i, spineHinge q (a i) := by
  subst q
  have hr := integral_stdGaussian_norm_eq_chi_finrank E hq
  have hn : Integrable (fun w : E × ℝ ↦ ‖w.1‖) (spineGaussian E) :=
    (IsGaussian.integrable_id (μ := stdGaussian E)).norm.comp_fst _
  have hz (i : ι) : Integrable (fun w : E × ℝ ↦ a i * w.2) (spineGaussian E) :=
    ((IsGaussian.integrable_id (μ := gaussianReal 0 1)).comp_snd _).const_mul (a i)
  unfold spineBallExpectation
  congr 1
  · rw [integral_fun_fst, probReal_univ, one_smul]
    exact (hr (fun h ↦ h)).trans (by simpa [mul_comm] using integral_mul_chiDensity hq)
  · apply Finset.sum_congr rfl
    intro i _
    have hi : Integrable (fun w : E × ℝ ↦ max (a i * w.2 - ‖w.1‖) 0) (spineGaussian E) :=
      ((hz i).sub hn).sup (integrable_const 0)
    rw [integral_prod _ hi]
    exact hr (fun h ↦ ∫ z : ℝ, max (a i * z - h) 0 ∂gaussianReal 0 1)

/-- Equation `eq:student-bound` follows from the Gaussian book price inequality in
any spine of the specified positive dimension. -/
theorem student_bound_of_spineBall {q : ℕ} (hE : Module.finrank ℝ E = q) (hq : 0 < q)
    {L : ℝ} (hL : 0 ≤ L) {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i) (hmL : ∀ i, m i ≤ L)
    (hprice : ∀ a : ι → ℝ, (∀ i, 0 < a i) →
      ∑ i, a i * m i ≤ L * Real.sqrt (2 * Real.pi) * spineBallExpectation E a) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < m i),
      studentTail (q + 1) (Real.sqrt (((q : ℝ) + 1) * ((L / m i) ^ (2 / (q : ℝ)) - 1))) ≤ 1 := by
  apply student_bound_of_spine_price hq hL hm hmL
  simpa only [spineBallExpectation_eq_radial hE hq] using hprice

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StudentQuotient
section
/-! # The finite-dimensional law of the coupled Student quotient -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open ProbabilityTheory MeasureTheory Filter
open scoped Topology

section

/-- The Gaussian vector forming the denominator of the Student quotient. -/
noncomputable def studentCoordinates (d : ℕ) (x : ℕ → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ x (i.val + 1))

/-- The denominator vector is a standard Gaussian independent of the numerator. -/
theorem studentCoordinates_hasLaw (d : ℕ) :
    HasLaw (fun x ↦ (studentCoordinates d x, x 0))
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (gaussianReal 0 1)) gaussianSequence := by
  have hfin : MeasurePreserving (fun (x : ℕ → ℝ) (i : Fin (d + 1)) ↦ x i)
      gaussianSequence (Measure.pi (fun _ ↦ gaussianReal 0 1)) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianSequence, Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,
      Measure.infinitePi_eq_pi]
  have heuc : MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
      (Measure.pi (fun _ ↦ gaussianReal 0 1)) (stdGaussian _) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have hsplit := (measurePreserving_piFinSuccAbove
    (α := fun _ : Fin (d + 1) ↦ ℝ) (fun _ ↦ gaussianReal 0 1) 0).comp hfin
  have hpair := ((heuc.prod (MeasurePreserving.id (gaussianReal 0 1))).comp
      (Measure.measurePreserving_swap.comp hsplit)).hasLaw
  convert hpair using 1
  funext x
  apply Prod.ext
  · ext i
    simp [studentCoordinates, Function.comp_def, MeasurableEquiv.piFinSuccAbove, Fin.tail]
  · rfl

theorem studentVariate_eq_norm (d : ℕ) (x : ℕ → ℝ) :
    studentVariate d x = Real.sqrt d * x 0 / ‖studentCoordinates d x‖ := by
  have hnorm : ‖studentCoordinates d x‖ ^ 2 = ∑ i ∈ Finset.range d, x (i + 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, ← Fin.sum_univ_eq_sum_range]
    rfl
  rw [studentVariate, ← hnorm, Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _), div_div_eq_mul_div, mul_comm]

/-- The upper tail of the coupled quotient agrees exactly with its radial integral. -/
theorem studentVariate_tail_eq {d : ℕ} (hd : 0 < d) (s : ℝ) :
    gaussianSequence.real {x | s ≤ studentVariate d x} = studentTail d s := by
  simp_rw [studentVariate_eq_norm]
  exact ((studentCoordinates_hasLaw d).measureReal_eq
    (p := fun yz ↦ s ≤ Real.sqrt d * yz.2 / ‖yz.1‖)
    (measurableSet_le measurable_const (by fun_prop))).trans (gaussianRatio_tail hd s)

/-- The strict upper tail used in the manuscript has the same value.
Approach the threshold from above and use continuity of the radial tail. -/
theorem studentVariate_strictTail_eq {d : ℕ} (hd : 0 < d) (s : ℝ) :
    gaussianSequence.real {x | s < studentVariate d x} = studentTail d s := by
  let t (n : ℕ) := s + 1 / ((n : ℝ) + 1)
  have ht : Tendsto t atTop (𝓝 s) := by
    simpa [t] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add s
  have hprob : Tendsto (fun n ↦ gaussianSequence {x | t n ≤ studentVariate d x}) atTop
      (𝓝 (gaussianSequence {x | s < studentVariate d x})) := by
    apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
        (measurableSet_lt measurable_const (measurable_studentVariate d))
        (fun _ ↦ measurableSet_le measurable_const (measurable_studentVariate d))
    filter_upwards with x
    by_cases hx : s < studentVariate d x
    · filter_upwards [ht.eventually_lt tendsto_const_nhds hx] with n hn
      exact iff_of_true hn.le hx
    · apply Eventually.of_forall
      intro n
      have hst : s < t n := lt_add_of_pos_right s (by positivity)
      exact iff_of_false (not_le.mpr ((le_of_not_gt hx).trans_lt hst)) hx
  have htail : Tendsto (fun n ↦ gaussianSequence.real {x | t n ≤ studentVariate d x}) atTop
      (𝓝 (studentTail d s)) := by
    simp_rw [studentVariate_tail_eq hd]
    exact (studentTail_continuous hd).continuousAt.tendsto.comp ht
  exact tendsto_nhds_unique ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hprob) htail

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StudentLaw
section
/-! # Convergence of Student upper tails to the Gaussian upper tail

The denominator of the coupled Student quotient converges almost surely to one
by the strong law for squared normal coordinates. The standard normal law has
no atoms, so its upper tails are limits even when the thresholds vary.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

section

/-- Student laws converge weakly to the standard normal law. -/
theorem studentVariate_tendstoInDistribution :
    TendstoInDistribution studentVariate atTop id (fun _ ↦ gaussianSequence)
      (gaussianReal 0 1) := by
  have h := tendstoInDistribution_of_ae_tendsto (fun d ↦ (measurable_studentVariate d).aemeasurable)
    (measurable_pi_apply 0).aemeasurable studentVariate_tendsto
  refine ⟨h.forall_aemeasurable, measurable_id.aemeasurable, ?_⟩
  have hμ : (⟨gaussianSequence.map (fun x ↦ x 0), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(gaussianReal 0 1).map id, inferInstance⟩ := by
    ext1
    simpa using gaussianSequence_map_zero
  rw [← hμ]
  exact h.tendsto

/-- Student upper tails converge at moving thresholds to the standard normal upper tail. -/
theorem studentTail_tendsto {s : ℕ → ℝ} {a : ℝ} (hs : Tendsto s atTop (𝓝 a)) :
    Tendsto (fun d ↦ studentTail d (s d)) atTop (𝓝 ((gaussianReal 0 1).real (Ioi a))) := by
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [measureReal_congr (Ioi_ae_eq_Ici (μ := gaussianReal 0 1))]
  apply (studentVariate_tail_tendsto hs).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
  exact studentVariate_tail_eq hd (s d)

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Dimension
section
/-! # From unbounded flat dimensions to the Gaussian rectangular test -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter
open scoped Topology

section

/-- The finite-dimensional sum of Student upper tails in the higher-flat theorem.
The variable `d` counts degrees of freedom. -/
def StudentBound (d : ℕ) (m : Fin 3 → ℝ) (L : ℝ) : Prop :=
  ∑ i ∈ Finset.univ.filter (fun i => 0 < m i),
    studentTail d (Real.sqrt ((d : ℝ) * ((L / m i) ^ (2 / ((d : ℝ) - 1)) - 1))) ≤ 1

/-- If the Student tests hold in arbitrarily large dimensions, the Gaussian
test holds. No common probability space for the different dimensions is required. -/
theorem gaussianBound_of_frequently_studentBound {m : Fin 3 → ℝ} {L : ℝ}
    (hmL : ∀ i, m i ≤ L) (h : ∃ᶠ d : ℕ in atTop, StudentBound d m L) :
    GaussianBound m L := by
  let s := Finset.univ.filter (fun i => 0 < m i)
  have hlim := tendsto_finsetSum s fun i hi =>
    studentTail_tendsto (tendsto_studentThreshold ((Finset.mem_filter.mp hi).2) (hmL i))
  exact le_of_tendsto_of_frequently hlim h

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StudentBook
section
/-! # The finite Student test in a spectral book

The Gaussian diagonal law on each Euclidean flat of the book bounds the
price denominator of three tips. A bound on their normalized tensor price
then yields the Student test at the incident loads.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open scoped Classical NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The finite Student inequality from the flat diagonal law and the spectral
upper bound on the matrix multiplication price evaluated on the three tips. -/
theorem student_bound_of_page_law {q : ℕ} (hE : Module.finrank ℝ E = q) (hq : 0 < q)
    (δ : Finset (Book E) → ℝ) (hmono : Monotone δ) (hsub : IntersectingSubmodular δ)
    (hflat : ∀ (e : Book.Lift E → Book E), Isometry e →
      ∀ (S : Finset (Book.Lift E)) (hS : S.Nonempty), δ (S.image e) = meanWidth S hS)
    {L : ℝ} {m : Fin 3 → ℝ} (hm : ∀ i, 0 ≤ m i) (hmL : ∀ i, m i ≤ L)
    (hprice : ∀ a : Fin 3 → ℝ≥0, (∀ i, 0 < a i) →
      ∑ i, (a i : ℝ) * m i ≤ L * δ (Finset.univ.image (fun i ↦ bookPoint i (a i) (0 : E)))) :
    StudentBound (q + 1) m L := by
  have hL := (hm 0).trans (hmL 0)
  have hp (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) :
      ∑ i, a i * m i ≤ L * Real.sqrt (2 * Real.pi) * spineBallExpectation E a := by
    let b : Fin 3 → ℝ≥0 := fun i ↦ ⟨a i, (ha i).le⟩
    have hb := hprice b (fun i ↦ ha i)
    refine hb.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (book_tips_le_spineBall δ hmono hsub hflat b) hL
  simpa only [StudentBound, Nat.cast_add_one, add_sub_cancel_right] using
    student_bound_of_spineBall hE hq hL hm hmL hp

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end
