-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Algebra.Polynomial.Laurent

-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.MapType
section
/-! # Local types for the sum over rooted numbered maps -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace PortGraph

/-- Root flag and ordered list of port directions. Numbers start at zero and
`true` denotes the head port of an oriented edge. -/
structure MapType where
  degree : Fin 5
  root : Bool
  direction : Fin degree.val → Bool
  deriving DecidableEq, Fintype

end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Coupling
section
/-! # Endpoint couplings in the exterior-algebra wire decomposition

The exponent table records the four placements of two marked indices. Splitting
the first index reduces the range of the two column gaps by an exact factor
of two in each child. Consequently the independent endpoint cost at each leaf
is controlled by the cost of any coupling of the initial marginals.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

abbrev EndpointTable := Fin 2 → Fin 2 → ℝ

namespace EndpointTable

noncomputable section

/-- Endpoint masses of a point at fraction `u` along an interval. -/
def bernoulliWeight (u : ℝ) : Fin 2 → ℝ := ![1 - u, u]

/-- Product distribution of the two endpoint choices. -/
def independent (u v : ℝ) : EndpointTable := fun i j ↦ bernoulliWeight u i * bernoulliWeight v j

/-- Cost of the endpoint coupling `w` on the table `N`. -/
def cost (w N : EndpointTable) : ℝ := ∑ i, ∑ j, w i j * N i j

/-- A coupling of the two prescribed Bernoulli distributions. -/
structure IsCoupling (w : EndpointTable) (u v : ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ w i j
  row_sum : ∀ i, ∑ j, w i j = bernoulliWeight u i
  col_sum : ∀ j, ∑ i, w i j = bernoulliWeight v j

theorem independent_isCoupling {u v : ℝ} (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
    IsCoupling (independent u v) u v := by
  have hnonneg {a : ℝ} (ha : a ∈ Set.Icc 0 1) (i : Fin 2) : 0 ≤ bernoulliWeight a i := by
    fin_cases i
    · exact sub_nonneg.mpr ha.2
    · exact ha.1
  refine ⟨fun i j ↦ mul_nonneg (hnonneg hu i) (hnonneg hv j), ?_, ?_⟩
  · intro i
    change (∑ j, bernoulliWeight u i * bernoulliWeight v j) = _
    rw [← Finset.mul_sum]
    simp [Fin.sum_univ_two, bernoulliWeight]
  · intro j
    change (∑ i, bernoulliWeight u i * bernoulliWeight v j) = _
    rw [← Finset.sum_mul]
    simp [Fin.sum_univ_two, bernoulliWeight]

/-- The coupling supported on synchronized choices of endpoints. -/
def synchronized (u : ℝ) : EndpointTable := fun i j ↦ if i = j then bernoulliWeight u i else 0

theorem synchronized_isCoupling {u : ℝ} (hu : u ∈ Set.Icc 0 1) : IsCoupling (synchronized u) u u := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    unfold synchronized
    split_ifs
    · fin_cases i
      · exact sub_nonneg.mpr hu.2
      · exact hu.1
    · rfl
  · intro i
    simp [synchronized]
  · intro j
    simp [synchronized]

theorem cost_synchronized (u : ℝ) (M : EndpointTable) :
    cost (synchronized u) M = (1-u) * M 0 0 + u * M 1 1 := by
  simp [cost, Fin.sum_univ_two, synchronized, bernoulliWeight]

/-- Difference of the upper and lower entries in a column. -/
def gap (N : EndpointTable) (j : Fin 2) : ℝ := N 0 j - N 1 j

/-- Width of the two column gaps. -/
def width (N : EndpointTable) : ℝ := |gap N 0 - gap N 1|

/-- The threshold for the two exterior levels at a node. -/
def midpoint (N : EndpointTable) : ℝ := (gap N 0 + gap N 1) / 2

/-- Exponent tables of the two children in the exterior decomposition. -/
def plus (N : EndpointTable) : EndpointTable := ![fun j ↦ min (N 0 j) (N 1 j + midpoint N), N 1]

def minus (N : EndpointTable) : EndpointTable := ![N 0, fun j ↦ min (N 1 j) (N 0 j - midpoint N)]

theorem plus_le (N : EndpointTable) : plus N ≤ N := by
  intro i j
  fin_cases i
  · exact min_le_left _ _
  · rfl

theorem minus_le (N : EndpointTable) : minus N ≤ N := by
  intro i j
  fin_cases i
  · rfl
  · exact min_le_left _ _

theorem gap_plus (N : EndpointTable) (j : Fin 2) : gap (plus N) j = min (gap N j) (midpoint N) := by
  change min (N 0 j) (N 1 j + midpoint N) - N 1 j = _
  rw [← min_sub_sub_right, add_sub_cancel_left]
  rfl

theorem gap_minus (N : EndpointTable) (j : Fin 2) : gap (minus N) j = max (gap N j) (midpoint N) := by
  change N 0 j - min (N 1 j) (N 0 j - midpoint N) = _
  rw [← max_sub_sub_left, sub_sub_cancel]
  rfl

private theorem midpoint_width (x y : ℝ) :
    |min x ((x+y)/2) - min y ((x+y)/2)| = |x-y| / 2 ∧
    |max x ((x+y)/2) - max y ((x+y)/2)| = |x-y| / 2 := by
  rcases le_total x y with h | h
  · have hx : x ≤ (x+y)/2 := by linarith
    have hy : (x+y)/2 ≤ y := by linarith
    rw [min_eq_left hx, min_eq_right hy, max_eq_right hx, max_eq_left hy,
      abs_of_nonpos (sub_nonpos.mpr hx), abs_of_nonpos (sub_nonpos.mpr hy),
      abs_of_nonpos (sub_nonpos.mpr h)]
    constructor <;> ring
  · have hx : (x+y)/2 ≤ x := by linarith
    have hy : y ≤ (x+y)/2 := by linarith
    rw [min_eq_right hx, min_eq_left hy, max_eq_left hx, max_eq_right hy,
      abs_of_nonneg (sub_nonneg.mpr hx), abs_of_nonneg (sub_nonneg.mpr hy),
      abs_of_nonneg (sub_nonneg.mpr h)]
    constructor <;> ring

theorem width_plus (N : EndpointTable) : width (plus N) = width N / 2 := by
  simpa only [width, gap_plus, midpoint] using (midpoint_width (gap N 0) (gap N 1)).1

theorem width_minus (N : EndpointTable) : width (minus N) = width N / 2 := by
  simpa only [width, gap_minus, midpoint] using (midpoint_width (gap N 0) (gap N 1)).2

/-- The mixed difference is the only part of the table detected by changing
a coupling while keeping its marginals. -/
theorem cost_sub_cost {w π : EndpointTable} {u v : ℝ} (hw : IsCoupling w u v)
    (hπ : IsCoupling π u v) (N : EndpointTable) :
    cost w N - cost π N = (w 0 0 - π 0 0) * (gap N 0 - gap N 1) := by
  have hr0 := (hw.row_sum 0).trans (hπ.row_sum 0).symm
  have hr1 := (hw.row_sum 1).trans (hπ.row_sum 1).symm
  have hc0 := (hw.col_sum 0).trans (hπ.col_sum 0).symm
  simp only [Fin.sum_univ_two] at hr0 hr1 hc0
  have h01 : w 0 1 = π 0 1 - (w 0 0 - π 0 0) := by linarith
  have h10 : w 1 0 = π 1 0 - (w 0 0 - π 0 0) := by linarith
  have h11 : w 1 1 = π 1 1 + (w 0 0 - π 0 0) := by linarith
  simp only [cost, Fin.sum_univ_two, gap, h01, h10, h11]
  ring

theorem cost_le_cost_add_width {w π : EndpointTable} {u v : ℝ} (hw : IsCoupling w u v)
    (hπ : IsCoupling π u v) (hu : 0 ≤ u) (N : EndpointTable) :
    cost w N ≤ cost π N + width N := by
  have hbound {p : EndpointTable} (hp : IsCoupling p u v) : p 0 0 ≤ 1 := by
    have h := hp.row_sum 0
    simp [Fin.sum_univ_two, bernoulliWeight] at h
    linarith [hp.nonneg 0 1]
  have ha : |w 0 0 - π 0 0| ≤ 1 := abs_le.mpr
    ⟨by linarith [hw.nonneg 0 0, hbound hπ], by linarith [hπ.nonneg 0 0, hbound hw]⟩
  have h : |cost w N - cost π N| ≤ width N := by
    rw [cost_sub_cost hw hπ, abs_mul]
    exact (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans_eq (one_mul _)
  linarith [(abs_le.mp h).2]

theorem cost_mono {π : EndpointTable} {u v : ℝ} (hπ : IsCoupling π u v) {M N : EndpointTable}
    (h : M ≤ N) : cost π M ≤ cost π N :=
  Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (h i j) (hπ.nonneg i j)

/-- The largest independent endpoint cost among the leaves after `a` splits. -/
def maxLeafCost (w : EndpointTable) : ℕ → EndpointTable → ℝ
  | 0, N => cost w N
  | a+1, N => max (maxLeafCost w a (plus N)) (maxLeafCost w a (minus N))

/-- The independent endpoint bound after a finite number of splits has error
at most the original gap width divided by two at each level. -/
theorem maxLeafCost_le {w π : EndpointTable} {u v : ℝ} (hw : IsCoupling w u v)
    (hπ : IsCoupling π u v) (hu : 0 ≤ u) (a : ℕ) (N : EndpointTable) :
    maxLeafCost w a N ≤ cost π N + width N / 2^a := by
  induction a generalizing N with
  | zero => simpa [maxLeafCost] using cost_le_cost_add_width hw hπ hu N
  | succ a ih =>
    rw [maxLeafCost]
    apply max_le
    · refine (ih (plus N)).trans ?_
      rw [width_plus, pow_succ', div_div]
      exact add_le_add_left (cost_mono hπ (plus_le N)) _
    · refine (ih (minus N)).trans ?_
      rw [width_minus, pow_succ', div_div]
      exact add_le_add_left (cost_mono hπ (minus_le N)) _

theorem cost_independent (u v : ℝ) (N : EndpointTable) :
    cost (independent u v) N =
      (1-u)*(1-v)*N 0 0 + (1-u)*v*N 0 1 + u*(1-v)*N 1 0 + u*v*N 1 1 := by
  simp [Fin.sum_univ_two, cost, independent, bernoulliWeight, add_assoc]

/-- The initial gap bound follows from the two triangle inequalities for an
endpoint wire, and remains valid through all splits. -/
def GapBound (t : ℝ) (N : EndpointTable) : Prop := ∀ j, |gap N j| ≤ t

theorem GapBound.midpoint_le {N : EndpointTable} {t : ℝ} (h : GapBound t N) :
    |midpoint N| ≤ t := by
  have h0 := abs_le.mp (h 0)
  have h1 := abs_le.mp (h 1)
  unfold midpoint
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem GapBound.width_le {N : EndpointTable} {t : ℝ} (h : GapBound t N) : width N ≤ 2*t := by
  exact (abs_sub _ _).trans (by linarith [h 0, h 1])

theorem GapBound.plus {N : EndpointTable} {t : ℝ} (h : GapBound t N) : GapBound t N.plus := by
  intro j
  rw [gap_plus]
  obtain ⟨hlo, hhi⟩ := abs_le.mp (h j)
  exact abs_le.mpr ⟨le_min hlo (abs_le.mp h.midpoint_le).1, (min_le_left _ _).trans hhi⟩

theorem GapBound.minus {N : EndpointTable} {t : ℝ} (h : GapBound t N) : GapBound t N.minus := by
  intro j
  rw [gap_minus]
  obtain ⟨hlo, hhi⟩ := abs_le.mp (h j)
  exact abs_le.mpr ⟨hlo.trans (le_max_left _ _), max_le hhi (abs_le.mp h.midpoint_le).2⟩

/-- All actual endpoint exponents lie within the specified one-sided slack
of an ideal exponent table. -/
def BoundedBy (actual ideal : EndpointTable) (slack : ℝ) : Prop :=
  ∀ i j, actual i j ≤ ideal i j + slack

/-- Restrictions using the same endpoint and the opposite endpoint give the
plus table, up to accumulated error of the wire-dimension estimates. -/
theorem boundedBy_plus {P N Y : EndpointTable} {σ ε : ℝ} (hP : BoundedBy P N σ)
    (hsame : ∀ i j, Y i j ≤ P i j + ε)
    (hcross : ∀ j, Y 0 j ≤ P 1 j + N.midpoint + ε) : BoundedBy Y N.plus (σ+ε) := by
  intro i j
  fin_cases i
  · change Y 0 j ≤ min (N 0 j) (N 1 j + N.midpoint) + _
    rw [← min_add_add_right]
    exact le_min (by linarith [hP 0 j, hsame 0 j]) (by linarith [hP 1 j, hcross j])
  · change Y 1 j ≤ N 1 j + _
    linarith [hP 1 j, hsame 1 j]

/-- The second exterior restriction gives the minus table. -/
theorem boundedBy_minus {P N Y : EndpointTable} {σ ε : ℝ} (hP : BoundedBy P N σ)
    (hsame : ∀ i j, Y i j ≤ P i j + ε)
    (hcross : ∀ j, Y 1 j ≤ P 0 j - N.midpoint + ε) : BoundedBy Y N.minus (σ+ε) := by
  intro i j
  fin_cases i
  · change Y 0 j ≤ N 0 j + _
    linarith [hP 0 j, hsame 0 j]
  · change Y 1 j ≤ min (N 1 j) (N 0 j - N.midpoint) + _
    rw [← min_add_add_right]
    exact le_min (by linarith [hP 1 j, hsame 1 j]) (by linarith [hP 0 j, hcross j])

/-- Total mass one makes an additive uniform bound on entries transfer
without amplification to any endpoint coupling. -/
theorem IsCoupling.cost_le_of_boundedBy {w N M : EndpointTable} {u v σ : ℝ} (hw : IsCoupling w u v)
    (h : BoundedBy N M σ) : cost w N ≤ cost w M + σ := by
  have ht : (∑ i, ∑ j, w i j) = 1 := by simp [hw.row_sum, Fin.sum_univ_two, bernoulliWeight]
  calc
    cost w N ≤ ∑ i, ∑ j, w i j * (M i j + σ) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (h i j) (hw.nonneg i j)
    _ = cost w M + σ := by simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ht,
      one_mul, cost]

variable {X : Type*}

/-- A depth-`a` path selected by retaining a child almost as large as its parent.
The ideal tables carry exact gap widths, while the actual exponents incur
at most `ε` of error per split. -/
theorem selectedPath (endpoint : X → EndpointTable) (interior : X → ℝ)
    {t ε : ℝ} (hε : 0 ≤ ε)
    (step : ∀ x N σ, GapBound t N → 0 ≤ σ → BoundedBy (endpoint x) N σ →
      ∃ (y : X) (C : EndpointTable), (C = N.plus ∨ C = N.minus) ∧
        interior x ≤ interior y + ε ∧ BoundedBy (endpoint y) C (σ+ε))
    (root : X) (M : EndpointTable) (hM : GapBound t M) (hroot : endpoint root ≤ M) (a : ℕ) :
    ∃ y N, GapBound t N ∧ N ≤ M ∧ width N = width M / 2^a ∧
      interior root ≤ interior y + a*ε ∧ BoundedBy (endpoint y) N (a*ε) := by
  induction a with
  | zero =>
    exact ⟨root, M, hM, le_rfl, by simp, by simp,
      fun i j ↦ by simpa using hroot i j⟩
  | succ a ih =>
    obtain ⟨x, N, hN, hNM, hw, hv, hb⟩ := ih
    obtain ⟨y, C, hC, hxy, hy⟩ := step x N (a*ε) hN (by positivity) hb
    have hs : GapBound t C ∧ C ≤ N ∧ C.width = N.width / 2 := by
      rcases hC with rfl | rfl
      · exact ⟨hN.plus, plus_le _, width_plus _⟩
      · exact ⟨hN.minus, minus_le _, width_minus _⟩
    refine ⟨y, C, hs.1, hs.2.1.trans hNM, ?_, ?_, ?_⟩
    · rw [hs.2.2, hw, div_div, pow_succ]
    · push_cast
      linarith
    · simpa [Nat.cast_succ, add_mul] using hy

/-- Independent relocation at the selected leaf converts its two accumulated
errors (the interior value and the endpoint exponents) into an arbitrary
coupling bound for the root. -/
theorem selectedPath_coupling_bound (endpoint : X → EndpointTable) (interior : X → ℝ)
    {t ε u v : ℝ} (hε : 0 ≤ ε) (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1)
    (π : EndpointTable) (hπ : IsCoupling π u v)
    (hinter : ∀ y, interior y ≤ cost (independent u v) (endpoint y))
    (step : ∀ x N σ, GapBound t N → 0 ≤ σ → BoundedBy (endpoint x) N σ →
      ∃ (y : X) (C : EndpointTable), (C = N.plus ∨ C = N.minus) ∧
        interior x ≤ interior y + ε ∧ BoundedBy (endpoint y) C (σ+ε))
    (root : X) (M : EndpointTable) (hM : GapBound t M) (hroot : endpoint root ≤ M) (a : ℕ) :
    interior root ≤ cost π M + width M / 2^a + 2*a*ε := by
  obtain ⟨y, N, _, hNM, hw, hroot', hy⟩ := selectedPath endpoint interior hε step root M hM hroot a
  have hind := independent_isCoupling hu hv
  linarith [hinter y, hind.cost_le_of_boundedBy hy, cost_le_cost_add_width hind hπ hu.1 N,
    cost_mono hπ hNM]

end
end EndpointTable

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Book.BookNormal
section
/-!
# The outward increment in the three-page construction

Section `sec:book` compares two sphere integrals at an exterior differentiability
point. A strict violation at a test normal persists on a neighborhood of
positive sphere measure. Testing the entire ray of lifted normals then forces
the gradient to have norm one and nonnegative outward component.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Book

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

/-- Removing the region where `h > 0` cannot preserve the integral of a
nonnegative continuous weight at an interior point where that weight is positive. -/
private theorem le_zero_of_integral_comparison {S : Type*}
    [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : Measure S) [μ.IsOpenPosMeasure] {A : Set S} {w h : S → ℝ}
    (hw : Continuous w) (hh : Continuous h) (hw0 : ∀ n, 0 ≤ w n)
    (hI : IntegrableOn w A μ)
    (hcmp : ∫ n in A, w n ∂μ ≤ ∫ n in A ∩ {n | h n ≤ 0}, w n ∂μ)
    {n : S} (hn : A ∈ 𝓝 n) (hnw : 0 < w n) : h n ≤ 0 := by
  by_contra! hn'
  have hnear : Function.support w ∩ (A \ {n | h n ≤ 0}) ∈ 𝓝 n := by
    filter_upwards [hn, continuousAt_const.eventually_lt hw.continuousAt hnw,
      continuousAt_const.eventually_lt hh.continuousAt hn'] with x hx hxw hxh
    exact ⟨hxw.ne', hx, not_le.mpr hxh⟩
  have hpos : 0 < ∫ n in A \ {n | h n ≤ 0}, w n ∂μ :=
    (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hw0)
      (hI.mono_set sdiff_subset)).mpr (μ.measure_pos_of_mem_nhds hnear)
  have hsplit := integral_inter_add_sdiff (μ := μ) (s := A)
    (t := {n | h n ≤ 0}) (measurableSet_le hh.measurable measurable_const) hI
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Euclidean space of the tangent construction, with one extra coordinate. -/
abbrev Lift (E : Type*) := WithLp 2 (E × ℝ)

/-- The sphere on which the normal cones are measured. -/
abbrev LiftSphere (E : Type*) [NormedAddCommGroup E] := Metric.sphere (0 : Lift E) 1

/-- Embed the page in the first coordinates of the tangent construction. -/
def horizontal (v : E) : Lift E := WithLp.toLp 2 (v, 0)

/-- The Euclidean representative of the tangent direction toward the other page. -/
noncomputable def liftedDirection (g : E) (r : ℝ) : Lift E :=
  r • WithLp.toLp 2 (-g, Real.sqrt (1 - ‖g‖ ^ 2))

/-- The Euclidean side of equation `eq:book-tangent`. -/
theorem liftedDirection_dist_sq (g v : E) (r M : ℝ) (hg : ‖g‖ ≤ 1) :
    dist (M • liftedDirection g r) (horizontal v) ^ 2 =
      M ^ 2 * r ^ 2 + ‖v‖ ^ 2 + 2 * M * r * ⟪g, v⟫_ℝ := by
  have hsq : 0 ≤ 1 - ‖g‖ ^ 2 := by nlinarith [norm_nonneg g]
  let u : Lift E := WithLp.toLp 2 (-g, Real.sqrt (1 - ‖g‖ ^ 2))
  have hu : ‖u‖ ^ 2 = 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [u, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hsq]
  have hhor : ‖horizontal v‖ ^ 2 = ‖v‖ ^ 2 := by
    simp [horizontal]
  change dist (M • r • u) (horizontal v) ^ 2 = _
  rw [dist_eq_norm, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_left, mul_pow, mul_pow, hu, hhor]
  simp [u, horizontal, Real.norm_eq_abs, sq_abs]
  ring

/-- The sphere directions in which `y` dominates the common inner cube `K`. -/
def normalCone (K : Set E) (y : E) : Set (LiftSphere E) :=
  {n | ∀ z ∈ K, ⟪(n : Lift E), horizontal (z - y)⟫_ℝ ≤ 0}

/-- The outward width increment per test normal. -/
noncomputable def outwardWeight (e : E) (n : LiftSphere E) : ℝ :=
  max 0 ⟪(n : Lift E), horizontal e⟫_ℝ

/-- The sphere integral comparison in the outward-increment argument forces a
unit gradient with nonnegative component in the outward direction `e`.
Here `r` is the positive distance `f(y)` and `K` can be any compact set
lying strictly below `y` in the `e` direction. -/
theorem unit_gradient_of_outward_integral
    [FiniteDimensional ℝ E] [MeasurableSpace (LiftSphere E)] [BorelSpace (LiftSphere E)]
    (σ : Measure (LiftSphere E)) [IsFiniteMeasure σ] [σ.IsOpenPosMeasure]
    {K : Set E} (hK : IsCompact K) {y e g : E} {r : ℝ}
    (he : ‖e‖ = 1) (hr : 0 < r) (hg : ‖g‖ ≤ 1)
    (hbelow : ∀ z ∈ K, ⟪e, z - y⟫_ℝ < 0)
    (hcmp : ∫ n in normalCone K y, outwardWeight e n ∂σ ≤
      ∫ n in normalCone K y ∩ {n | ⟪(n : Lift E), liftedDirection g r⟫_ℝ ≤ 0},
        outwardWeight e n ∂σ) :
    ‖g‖ = 1 ∧ 0 ≤ ⟪e, g⟫_ℝ := by
  have hweight : Continuous (outwardWeight e) :=
    continuous_const.max (continuous_subtype_val.inner continuous_const)
  have hI := hweight.integrable_of_hasCompactSupport (μ := σ)
    (HasCompactSupport.of_compactSpace _)
  have hray (s : ℝ) :
      -⟪e, g⟫_ℝ + s * Real.sqrt (1 - ‖g‖ ^ 2) ≤ 0 := by
    let v : Lift E := WithLp.toLp 2 (e, s)
    have hv : v ≠ 0 := by
      intro hv
      have he0 : e = 0 := by simpa [v] using congrArg WithLp.fst hv
      simp [he0] at he
    let n : LiftSphere E :=
      ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hv)⟩
    have hsc : 0 < ‖v‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hv)
    have htest (z : E) :
        ⟪(n : Lift E), horizontal z⟫_ℝ = ‖v‖⁻¹ * ⟪e, z⟫_ℝ := by
      simp [n, v, horizontal, real_inner_smul_left]
    have hnK : normalCone K y ∈ 𝓝 n := by
      have hnear := hK.eventually_forall_of_forall_eventually
        (x₀ := n) (P := fun a z => ⟪(a : Lift E), horizontal (z - y)⟫_ℝ < 0)
        (fun z hz => by
          have hc : Continuous (fun p : LiftSphere E × E =>
              ⟪(p.1 : Lift E), horizontal (p.2 - y)⟫_ℝ) := by
            unfold horizontal
            fun_prop
          apply hc.continuousAt.eventually_lt continuousAt_const
          exact (htest (z - y)) ▸ mul_neg_of_pos_of_neg hsc (hbelow z hz))
      exact hnear.mono fun a ha z hz => (ha z hz).le
    have hw : 0 < outwardWeight e n := by
      apply lt_of_lt_of_le _ (le_max_right _ _)
      rw [htest, real_inner_self_eq_norm_sq, he]
      simpa using hsc
    have ht := le_zero_of_integral_comparison σ hweight
      (continuous_subtype_val.inner (continuous_const (y := liftedDirection g r)))
      (fun a => le_max_left _ _) hI.integrableOn hcmp hnK hw
    change ⟪‖v‖⁻¹ • v, r • WithLp.toLp 2 (-g, Real.sqrt (1 - ‖g‖ ^ 2))⟫_ℝ ≤ 0 at ht
    rw [real_inner_smul_left, real_inner_smul_right] at ht
    simpa [v, real_inner_comm, mul_comm] using
      (nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_right ht hsc) hr)
  have hcomponent : 0 ≤ ⟪e, g⟫_ℝ := by simpa using hray 0
  refine ⟨le_antisymm hg ?_, hcomponent⟩
  by_contra! hsmall
  have hsq : 0 < 1 - ‖g‖ ^ 2 := by nlinarith [norm_nonneg g]
  have hroot := Real.sqrt_pos.mpr hsq
  have hlarge := hray ((⟪e, g⟫_ℝ + 1) / Real.sqrt (1 - ‖g‖ ^ 2))
  rw [div_mul_cancel₀ _ hroot.ne'] at hlarge
  linarith

end Book

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.Fermion
section
/-! # The energy grading of integral fermionic states -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open Finset

abbrev State := Finset ℕ

/-- Twice the fermionic energy; each occupied mode `i` costs `2*i+1`. -/
def weight (S : State) : ℕ := ∑ i ∈ S, (2*i + 1)

theorem mode_lt_weight {S : State} {i : ℕ} (hi : i ∈ S) : i < weight S := by
  have h := Finset.single_le_sum (f := fun j : ℕ ↦ 2*j+1) (fun _ _ ↦ Nat.zero_le _) hi
  unfold weight
  omega

theorem card_le_weight (S : State) : S.card ≤ weight S := by
  simpa only [weight, sum_const, smul_eq_mul, mul_one] using
    Finset.sum_le_sum (s := S) (f := fun _ : ℕ ↦ 1) (g := fun j ↦ 2*j+1)
      (fun i _ ↦ by omega)

/-- The finite list of all states below an integer bound on doubled energy.
A negative bound gives the empty list. -/
def states (B : ℤ) : Finset State := ((range B.toNat).powerset).filter (fun S ↦ (weight S : ℤ) ≤ B)

@[simp] theorem mem_states {S : State} {B : ℤ} : S ∈ states B ↔ (weight S : ℤ) ≤ B := by
  simp only [states, mem_filter, mem_powerset, and_iff_right_iff_imp]
  intro h i hi
  apply mem_range.mpr
  exact (mode_lt_weight hi).trans_le (by omega)

abbrev Label (H : ℕ) := ↥((states H).erase ∅)

@[simp] theorem empty_mem_states_nat (H : ℕ) : ∅ ∈ states (H : ℤ) := by
  simp [weight]

theorem label_nonempty {H : ℕ} (i : Label H) : i.val.Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase i.property)

theorem label_weight_le {H : ℕ} (i : Label H) : weight i.val ≤ H := by
  have h := mem_states.mp (Finset.mem_of_mem_erase i.property)
  exact_mod_cast h

theorem card_label (H : ℕ) : Fintype.card (Label H) = (states H).card - 1 := by
  simp [Label, Finset.card_erase_of_mem (empty_mem_states_nat H)]

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.FermionFactor
section
/-!
# Factoring the coefficients of the integral crossing identity

The two orders of the field product factor through different energy cutoffs.
A shared index records the cardinality and doubled energy of the second block,
the multiplier monomial, and the intermediate state. This gives an explicit
cubic polynomial overhead.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace Fermion

open Finset
open scoped BigOperators Classical

abbrev ModeMatrix := State → ℤ → State → State → ℤ

def order (w v : ℕ) := (w+v)/2 - 1

def multiplier (L a : ℕ) : ℤ := (-1)^a * (L.choose a : ℤ)

abbrev PlusStates (H E : ℕ) (s : ℤ) := ↥(states (E+H+2*s))
abbrev MinusStates (H E : ℕ) (s : ℤ) := ↥(states (E+H-2*s))

/-- The integral coefficient of the field supercommutator, with both sums
over their allowed intermediate energies. The multiplier vanishes for `a>L`. -/
def CoefficientIdentity (C : State → State → ℤ) (Y : ModeMatrix) : Prop :=
  ∀ (H E : ℕ) (s : ℤ) (i j : Label H) (_ : i.val.card = j.val.card)
    (α β : ↥(states (E : ℤ))),
    let L := order (weight i.val) (weight j.val)
    C i.val j.val * (if α = β then 1 else 0) =
      ∑ a : Fin (H+1), multiplier L a *
        ((∑ k : PlusStates H E s,
            Y i.val (-s-1-L+a) α.val k.val * Y j.val (s-a) k.val β.val) -
          (-1)^(i.val.card*j.val.card) * ∑ k : MinusStates H E s,
            Y j.val (s-a) α.val k.val * Y i.val (-s-1-L+a) k.val β.val)

/-- A pair of integral factorizations on the two transverse flattenings. -/
structure Factors (I A P M : Type*) where
  plusLeft : I → A → P → ℤ
  plusRight : I → A → P → ℤ
  minusLeft : I → A → M → ℤ
  minusRight : I → A → M → ℤ

def Factors.entry {I A P M : Type*} [Fintype P] [Fintype M] (F : Factors I A P M)
    (i j : I) (α β : A) : ℤ :=
  (∑ k, F.plusLeft i α k * F.plusRight j β k) +
    ∑ k, F.minusLeft i β k * F.minusRight j α k

abbrev BlockTag (H : ℕ) := Fin (H+1) × Fin (H+1)

private def tag {H : ℕ} (j : Label H) : BlockTag H :=
  (⟨j.val.card, Nat.lt_succ_of_le ((card_le_weight j.val).trans (label_weight_le j))⟩,
   ⟨weight j.val, Nat.lt_succ_of_le (label_weight_le j)⟩)

abbrev Channel (H : ℕ) (K : Type*) := BlockTag H × (Fin (H+1) × K)

theorem card_channel (H : ℕ) (K : Type*) [Fintype K] :
    Fintype.card (Channel H K) = (H+1)^3 * Fintype.card K := by
  simp only [Channel, BlockTag, Fintype.card_prod, Fintype.card_fin]
  ring

private def split (Y : ModeMatrix) (H E : ℕ) (s : ℤ) :
    Factors (Label H) ↥(states (E : ℤ))
      (Channel H (PlusStates H E s)) (Channel H (MinusStates H E s)) where
  plusLeft i α k :=
    let L := order (weight i.val) k.1.2.val
    if i.val.card = k.1.1.val then
      multiplier L k.2.1 * Y i.val (-s-1-L+k.2.1) α.val k.2.2.val else 0
  plusRight j β k :=
    if k.1 = tag j then Y j.val (s-k.2.1) k.2.2.val β.val else 0
  minusLeft i β k :=
    let L := order (weight i.val) k.1.2.val
    if i.val.card = k.1.1.val then
      -multiplier L k.2.1 * (-1)^(i.val.card*k.1.1.val) *
        Y i.val (-s-1-L+k.2.1) k.2.2.val β.val else 0
  minusRight j α k :=
    if k.1 = tag j then Y j.val (s-k.2.1) α.val k.2.2.val else 0

private theorem split_entry {C : State → State → ℤ} {Y : ModeMatrix}
    (h : CoefficientIdentity C Y)
    (hzero : ∀ i j : State, i.card ≠ j.card → C i j = 0)
    {H E : ℕ} {s : ℤ} (i j : Label H) (α β : ↥(states (E : ℤ))) :
    (split Y H E s).entry i j α β = C i.val j.val * (if α = β then 1 else 0) := by
  unfold Factors.entry split
  dsimp only
  conv_lhs => simp only [Channel, mul_ite, mul_zero, Fintype.sum_prod_type, Prod.ext_iff, ite_and,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, tag]
  by_cases he : i.val.card = j.val.card
  · simp only [ite_eq_left he]
    rw [h H E s i j he α β, ← sum_add_distrib]
    refine sum_congr rfl (fun a _ ↦ ?_)
    simp only [mul_sub, mul_sum]
    congr 1
    · exact sum_congr rfl (fun _ _ ↦ by ring)
    · rw [← Finset.sum_neg_distrib]
      exact sum_congr rfl (fun _ _ ↦ by ring)
  · simp [he, hzero i.val j.val he]

/-- Multiplying in the first label removes the unimodular pairing without
altering the size of either channel. -/
def Factors.rowMap {I A P M : Type*} [Fintype I] (F : Factors I A P M) (B : Matrix I I ℤ) :
    Factors I A P M where
  plusLeft i α k := ∑ l, B i l * F.plusLeft l α k
  plusRight := F.plusRight
  minusLeft i β k := ∑ l, B i l * F.minusLeft l β k
  minusRight := F.minusRight

theorem Factors.rowMap_entry {I A P M : Type*} [Fintype I] [Fintype P] [Fintype M]
    (F : Factors I A P M) (B : Matrix I I ℤ) (i j : I) (α β : A) :
    (F.rowMap B).entry i j α β = ∑ l, B i l * F.entry l j α β := by
  simp only [Factors.rowMap, Factors.entry, sum_mul, mul_add, mul_sum, mul_assoc, sum_add_distrib]
  congr 1 <;> rw [sum_comm]

/-- Inverting the state pairing on the first leg produces the desired tensor
of two independent identities. Both shift signs use the same integer matrices. -/
theorem exists_integral_factors {C : State → State → ℤ} {Y : ModeMatrix}
    (h : CoefficientIdentity C Y)
    (hzero : ∀ i j : State, i.card ≠ j.card → C i j = 0)
    (H E : ℕ) (s : ℤ) (B : Matrix (Label H) (Label H) ℤ)
    (hB : B * (Matrix.of fun i j : Label H ↦ C i.val j.val) = 1) :
    ∃ F : Factors (Label H) ↥(states (E : ℤ)) (Channel H (PlusStates H E s))
      (Channel H (MinusStates H E s)),
      ∀ i j α β, F.entry i j α β = if i=j ∧ α=β then 1 else 0 := by
  refine ⟨(split Y H E s).rowMap B, fun i j α β ↦ ?_⟩
  rw [Factors.rowMap_entry]
  simp_rw [split_entry h hzero, ← mul_assoc]
  rw [← sum_mul]
  change ((B * (Matrix.of fun i j : Label H ↦ C i.val j.val)) i j) * _ = _
  rw [hB, Matrix.one_apply]
  split_ifs <;> simp_all

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.FermionOverhead
section
/-! # Subexponential corrections to the fermionic state count

Removing the empty state changes the logarithm of a count of at least two by
at most one bit. The logarithm of the cubic overhead in a quadratic energy
cutoff is sublinear in the scaling parameter.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open Filter Real
open scoped Topology

/-- Removing the empty state preserves the positive exponential growth rate. -/
theorem tendsto_label_log_of_states {H : ℕ → ℕ} {t : ℝ} (ht : 0 < t)
    (h : Tendsto (fun n : ℕ ↦ logb 2 ((states (H n)).card) / n) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ ↦ logb 2 (Fintype.card (Label (H n))) / n) atTop (𝓝 t) := by
  have hcount : ∀ᶠ n : ℕ in atTop, 2 ≤ (states (H n)).card := by
    filter_upwards [h.eventually (eventually_gt_nhds ht)] with n hn
    by_contra! hsmall
    interval_cases (states (H n)).card <;> simp at hn
  have hbounds : ∀ᶠ n : ℕ in atTop,
      logb 2 (states (H n)).card - 1 ≤ logb 2 (Fintype.card (Label (H n))) ∧
      logb 2 (Fintype.card (Label (H n))) ≤ logb 2 (states (H n)).card := by
    filter_upwards [hcount] with n hn
    rw [card_label]
    have hc : (2 : ℝ) ≤ (states (H n)).card := by exact_mod_cast hn
    have hp : (0 : ℝ) < (states (H n)).card - 1 := by linarith
    rw [Nat.cast_sub (by omega : 1 ≤ (states (H n)).card), Nat.cast_one]
    constructor
    · have hhalf := logb_le_logb_of_le (b := (2 : ℝ)) (by norm_num)
          (show 0 < ((states (H n)).card : ℝ) / 2 by positivity)
          (show ((states (H n)).card : ℝ) / 2 ≤ (states (H n)).card - 1 by linarith)
      simpa [logb_div (show ((states (H n)).card : ℝ) ≠ 0 by positivity) (by norm_num : (2 : ℝ) ≠ 0),
        logb_self_eq_one] using hhalf
    · exact logb_le_logb_of_le (by norm_num) hp (by linarith)
  have hlow := h.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  rw [sub_zero] at hlow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow h
  · filter_upwards [hbounds] with n hn
    simpa only [sub_div] using div_le_div_of_nonneg_right hn.1 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  · filter_upwards [hbounds] with n hn
    exact div_le_div_of_nonneg_right hn.2 (Nat.cast_nonneg n)

/-- A cubic factor in a quadratically growing cutoff has zero log growth rate. -/
theorem tendsto_logb_cube_overhead {H : ℕ → ℕ} {q : ℝ} (hq : 0 ≤ q)
    (hH : ∀ n : ℕ, (H n : ℝ) ≤ q * (n : ℝ) ^ 2) :
    Tendsto (fun n : ℕ ↦ logb 2 ((H n + 1 : ℕ) ^ 3) / n) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ logb 2 (n : ℝ) / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have hup := (tendsto_const_div_atTop_nhds_zero_nat (logb 2 (q + 1))).add (hlog.const_mul 2)
  have hupper := hup.const_mul 3
  simp only [mul_zero, add_zero] at hupper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · exact Filter.Eventually.of_forall fun n ↦ div_nonneg
      (logb_nonneg (by norm_num) (by exact_mod_cast (Nat.one_le_pow 3 _ (by omega) : 1 ≤ (H n + 1) ^ 3)))
      (Nat.cast_nonneg n)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hq' : 0 < q + 1 := by linarith
    have hm := logb_le_logb_of_le (b := (2 : ℝ)) (by norm_num)
      (show 0 < (H n : ℝ) + 1 by positivity)
      (show (H n : ℝ) + 1 ≤ (q + 1) * (n : ℝ) ^ 2 by nlinarith [hH n])
    rw [logb_mul hq'.ne' (by positivity), logb_pow] at hm
    push_cast
    rw [logb_pow]
    push_cast at hm ⊢
    have hh := div_le_div_of_nonneg_right hm (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    simpa only [add_div, mul_div_assoc] using
      mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 3)

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.WickModes
section
/-! # Integer matrix elements of the normal-ordered fermion fields

In a normal product the first differentiated field can create on the output
state, or pass through the remaining fields and delete on the input state.
This recurrence computes every coefficient using only finite sums of integers.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open Finset
open scoped BigOperators

/-- Sign for creation or deletion in the ordered basis of finite mode sets. -/
def wedgeSign (r : ℕ) (S : State) : ℤ := (-1) ^ (S.filter (· < r)).card

/-- Hasse coefficient of the negative Laurent monomial with exponent `-r-1`. -/
def negativeChoose (r j : ℕ) : ℤ := (-1) ^ j * ((r+j).choose j : ℤ)

/-- Coefficients of the normal product for an ordered list of Hasse derivatives.
The row is the output state and the column is the input state. -/
def listMode : List ℕ → ℤ → State → State → ℤ
  | [], b, α, β => if b = 0 ∧ α = β then 1 else 0
  | j :: l, b, α, β =>
      (∑ r ∈ α, (r.choose j : ℤ) * wedgeSign r α *
        listMode l (b-r+j) (α.erase r) β) +
      (-1) ^ l.length * ∑ r ∈ β, negativeChoose r j * wedgeSign r β *
        listMode l (b+r+1+j) α (β.erase r)

/-- The coefficient of `z^b` in the field indexed by the increasing mode list `I`. -/
def blockMode (I : State) := listMode (I.sort (· ≤ ·))

private theorem weight_erase_add {s : State} {r : ℕ} (hr : r ∈ s) :
    weight (s.erase r) + (2*r+1) = weight s := by
  exact Finset.sum_erase_add _ _ hr

def listWeight (l : List ℕ) := (l.map (fun r ↦ 2*r+1)).sum

/-- Every nonzero term of a normal field coefficient shifts doubled energy
by twice its Laurent exponent plus the doubled energy of its derivative list. -/
theorem weight_eq_of_listMode_ne_zero {l : List ℕ} {b : ℤ} {α β : State}
    (h : listMode l b α β ≠ 0) : (weight α : ℤ) = weight β + 2*b + listWeight l := by
  induction l generalizing b α β with
  | nil =>
    have he : b = 0 ∧ α = β := by simpa [listMode] using h
    simp [he.1, he.2, listWeight]
  | cons j l ih =>
    rw [listMode] at h
    have step {x y : ℤ} (hne : x + y ≠ 0) : x ≠ 0 ∨ y ≠ 0 := by omega
    rw [show listWeight (j :: l) = 2*j+1 + listWeight l from rfl]
    rcases step h with hc | ha
    · obtain ⟨r, hr, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
      have htail := ih ((mul_ne_zero_iff.mp hterm).2)
      have hw := weight_erase_add hr
      omega
    · obtain ⟨r, hr, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((mul_ne_zero_iff.mp ha).2)
      have htail := ih ((mul_ne_zero_iff.mp hterm).2)
      have hw := weight_erase_add hr
      omega

private theorem listWeight_sort (I : State) : listWeight (I.sort (· ≤ ·)) = weight I := by
  change (Multiset.map (fun r : ℕ ↦ 2*r+1) (I.sort (· ≤ ·) : Multiset ℕ)).sum = _
  rw [Finset.sort_eq]
  rfl

theorem weight_eq_of_blockMode_ne_zero {I α β : State} {b : ℤ}
    (h : blockMode I b α β ≠ 0) : (weight α : ℤ) = weight β + 2*b + weight I := by
  simpa only [listWeight_sort] using weight_eq_of_listMode_ne_zero h

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.EnergyStates
section
/-! # Finite fermionic energy states and their partition function

Modes have energies `i + 1/2` and may each be occupied at most once. Expanding the
product over modes gives the sum of Boltzmann weights over finite states.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Finset Real

noncomputable section

/-- Energy of a state with occupied modes `s`. -/
def fermionEnergy (s : Finset ℕ) : ℝ := ∑ i ∈ s, ((i : ℝ) + 1 / 2)

theorem fermionEnergy_nonneg (s : Finset ℕ) : 0 ≤ fermionEnergy s :=
  Finset.sum_nonneg (fun i _ ↦ by positivity)

theorem Fermion.weight_eq_twice_energy (s : State) : (weight s : ℝ) = 2 * fermionEnergy s := by
  simp only [weight, fermionEnergy, Nat.cast_sum, Finset.mul_sum, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- All the states of energy at most the real threshold `H`. -/
def fermionStates (H : ℝ) : Finset (Finset ℕ) := Fermion.states ⌊2 * H⌋

@[simp] theorem mem_fermionStates {s : Finset ℕ} {H : ℝ} :
    s ∈ fermionStates H ↔ fermionEnergy s ≤ H := by
  rw [fermionStates, Fermion.mem_states, Int.le_floor, Int.cast_natCast,
    Fermion.weight_eq_twice_energy]
  constructor <;> intro h <;> linarith

theorem Fermion.states_eq_fermionStates (B : ℤ) : states B = fermionStates ((B : ℝ) / 2) := by
  rw [fermionStates, show 2 * ((B : ℝ) / 2) = B by ring, Int.floor_intCast]

/-- The cumulative state count `D(H)` of the crossing construction. -/
def fermionCount (H : ℝ) : ℕ := (fermionStates H).card

theorem fermionCount_pos {H : ℝ} (hH : 0 ≤ H) : 0 < fermionCount H :=
  Finset.card_pos.mpr ⟨∅, mem_fermionStates.mpr (by simpa [fermionEnergy] using hH)⟩

/-- Logarithm of the partition function written as a sum over modes. -/
def fermionLogPartition (a : ℝ) : ℝ :=
  ∑' i : ℕ, Real.log (1 + Real.exp (-a * ((i : ℝ) + 1 / 2)))

private theorem summable_modeWeight {a : ℝ} (ha : 0 < a) :
    Summable (fun i : ℕ ↦ Real.exp (-a * ((i : ℝ) + 1 / 2))) :=
  Real.summable_exp_nat_mul_of_ge (neg_lt_zero.mpr ha) (fun _ ↦ by linarith)

/-- The Boltzmann weights of the states are summable at positive inverse temperature. -/
theorem summable_fermionWeight {a : ℝ} (ha : 0 < a) :
    Summable (fun s : Finset ℕ ↦ Real.exp (-a * fermionEnergy s)) := by
  simpa only [fermionEnergy, Finset.mul_sum, Real.exp_sum] using
    summable_finsetProd_of_summable_nonneg (fun i ↦ Real.exp_nonneg _) (summable_modeWeight ha)

/-- The sum over all states is the exponential of the sum of the mode logarithms. -/
theorem tsum_fermionWeight {a : ℝ} (ha : 0 < a) :
    ∑' s : Finset ℕ, Real.exp (-a * fermionEnergy s) = Real.exp (fermionLogPartition a) := by
  rw [fermionLogPartition, Real.rexp_tsum_eq_tprod (fun _ ↦ by positivity)
    (Real.summable_log_one_add_of_summable (summable_modeWeight ha)),
    tprod_one_add (summable_finsetProd_of_summable_nonneg (fun _ ↦ Real.exp_nonneg _)
      (summable_modeWeight ha))]
  simp only [fermionEnergy, Finset.mul_sum, Real.exp_sum]

/-- Exponential partition bound for the cumulative count, valid also for negative thresholds. -/
theorem fermionCount_le_exp {a : ℝ} (ha : 0 < a) (H : ℝ) :
    (fermionCount H : ℝ) ≤ Real.exp (a * H + fermionLogPartition a) := by
  have hsum := (summable_fermionWeight ha).sum_le_tsum (fermionStates H)
    (fun s _ ↦ (Real.exp_pos _).le)
  rw [tsum_fermionWeight ha] at hsum
  have hmin : ∑ s ∈ fermionStates H, Real.exp (-a * H) ≤
      ∑ s ∈ fermionStates H, Real.exp (-a * fermionEnergy s) :=
    Finset.sum_le_sum fun s hs ↦ Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (mem_fermionStates.mp hs) (by linarith))
  have h := hmin.trans hsum
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  rw [Real.exp_add]
  simpa [fermionCount, ← Real.exp_add, mul_assoc, mul_comm (Real.exp (a * H))] using
    mul_le_mul_of_nonneg_right h (Real.exp_pos (a * H)).le

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.EnergyPartition
section
/-! # The free-energy limit of the fermionic partition function

The midpoint sum on modes of energy `i + 1/2` lies between the left and right sums
for a decreasing integrable profile. Their difference is its first summand.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open MeasureTheory Real Set Filter Topology

/-- Free energy contributed by a single mode at scaled energy `x`. -/
def fermionProfile (x : ℝ) : ℝ := log (1 + exp (-x))

/-- The coefficient of the reciprocal inverse temperature in the log partition function. -/
def fermionFreeEnergy : ℝ := ∫ x in Ioi (0 : ℝ), fermionProfile x

theorem fermionProfile_pos (x : ℝ) : 0 < fermionProfile x :=
  log_pos (by simpa using exp_pos (-x))

private theorem antitone_fermionProfile : Antitone fermionProfile := by
  intro x y hxy
  exact log_le_log (by positivity) (add_le_add_right (exp_le_exp.mpr (neg_le_neg hxy)) 1)

private theorem summable_profile_nat {a : ℝ} (ha : 0 < a) :
    Summable (fun i : ℕ ↦ fermionProfile (a * i)) := by
  simpa only [fermionProfile, neg_mul] using Real.summable_log_one_add_of_summable
    (Real.summable_exp_nat_mul_of_ge (neg_lt_zero.mpr ha) (fun i : ℕ ↦ le_refl (i : ℝ)))

private theorem integrable_profile_scaled {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ fermionProfile (a * x)) (Ioi 0) :=
  (antitone_fermionProfile.comp_monotone (fun _ _ h ↦ mul_le_mul_of_nonneg_left h ha.le)).antitoneOn (Ici 0)
    |>.integrableOn_Ioi_zero_of_summable (summable_profile_nat ha) (fun x _ ↦ (fermionProfile_pos (a * x)).le)

theorem fermionFreeEnergy_pos : 0 < fermionFreeEnergy := by
  have hi : IntegrableOn fermionProfile (Ioi 0) := by
    simpa using integrable_profile_scaled zero_lt_one
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun x ↦ (fermionProfile_pos x).le) hi).mpr
  have hs : Function.support fermionProfile = univ :=
    Set.eq_univ_of_forall fun x ↦ (fermionProfile_pos x).ne'
  rw [hs, univ_inter]
  exact isOpen_Ioi.measure_pos volume nonempty_Ioi

/-- Upper and lower integral-test errors for the scaled midpoint sum. -/
theorem fermionLogPartition_integral_bounds {a : ℝ} (ha : 0 < a) :
    fermionFreeEnergy - a * fermionProfile 0 ≤ a * fermionLogPartition a ∧
    a * fermionLogPartition a ≤ fermionFreeEnergy + a * fermionProfile 0 := by
  let F (x : ℝ) := fermionProfile (a * x)
  have anti : Antitone F := antitone_fermionProfile.comp_monotone
    (fun _ _ h ↦ mul_le_mul_of_nonneg_left h ha.le)
  have nonneg (x : ℝ) : 0 ≤ F x := (fermionProfile_pos _).le
  have hs : Summable (fun i : ℕ ↦ F i) := summable_profile_nat ha
  have hm : Summable (fun i : ℕ ↦ F (i + 1 / 2)) :=
    hs.of_nonneg_of_le (fun i ↦ nonneg _) (fun i ↦ anti (by linarith))
  have hl : ∑' i : ℕ, F (i + 1 / 2) ≤ ∑' i : ℕ, F i :=
    hm.tsum_le_tsum (fun i ↦ anti (by linarith)) hs
  have hr : ∑' i : ℕ, F (i + 1 : ℕ) ≤ ∑' i : ℕ, F (i + 1 / 2) :=
    (summable_nat_add_iff 1 |>.mpr hs).tsum_le_tsum (fun i ↦ anti (by push_cast; linarith)) hm
  have h₁ := (anti.antitoneOn (Ici 0)).tsum_le_integral (integrable_profile_scaled ha) (fun x _ ↦ nonneg x)
  have h₂ := (anti.antitoneOn (Ici 0)).integral_le_tsum hs (fun x _ ↦ nonneg x)
  have heq := hs.tsum_eq_zero_add
  have hi : a * (∫ x in Ioi 0, F x) = fermionFreeEnergy := by
    simpa only [F, smul_eq_mul, mul_zero, fermionFreeEnergy] using
      integral_comp_mul_left_Ioi' fermionProfile 0 ha
  have hmEq : (∑' i : ℕ, F (i + 1 / 2)) = fermionLogPartition a := by
    simp only [F, fermionProfile, fermionLogPartition, neg_mul]
  have hF : F 0 = fermionProfile 0 := by simp [F]
  rw [← hmEq, ← hi, ← hF]
  constructor
  · rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ ha.le
    change (∑' i : ℕ, F (i : ℝ)) = F (0 : ℕ) + ∑' i : ℕ, F (i + 1 : ℕ) at heq
    norm_cast at heq
    linarith
  · rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ ha.le
    linarith

/-- The half-integer mode sum has limiting integral as the inverse temperature tends to zero. -/
theorem tendsto_fermionFreeEnergy :
    Tendsto (fun a : ℝ ↦ a * fermionLogPartition a) (𝓝[>] 0) (𝓝 fermionFreeEnergy) := by
  have h0 : Tendsto (fun a : ℝ ↦ a * fermionProfile 0) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).mul_const
      (fermionProfile 0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using h0.const_sub fermionFreeEnergy) (by simpa using h0.const_add fermionFreeEnergy)
  · filter_upwards [self_mem_nhdsWithin] with a ha using (fermionLogPartition_integral_bounds ha).1
  · filter_upwards [self_mem_nhdsWithin] with a ha using (fermionLogPartition_integral_bounds ha).2

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.EnergyAsymptotic
section
/-! # Passing from tilted state counts to the energy asymptotic

At energy `X²` the optimal upper bound uses inverse temperature `√A/X`.
The lower bounds at temperatures `√A/(qX)` approach that upper bound as
`q` increases to one.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Real
open scoped Topology

private theorem exists_tilt_near_one {s c : ℝ} (hc : c < 2 * s) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ c < s * q + s * q ^ 3 := by
  have ht : Tendsto (fun q : ℝ ↦ s * q + s * q ^ 3) (𝓝[<] 1) (𝓝 (2 * s)) := by
    have h : Continuous (fun q : ℝ ↦ s * q + s * q ^ 3) := by fun_prop
    simpa [two_mul] using h.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (1 : ℝ)) (s := Set.Iio 1))
  have hp : ∀ᶠ q : ℝ in 𝓝[<] 1, 0 < q := nhdsWithin_le_nhds (eventually_gt_nhds zero_lt_one)
  have hlt : ∀ᶠ q : ℝ in 𝓝[<] 1, q < 1 := self_mem_nhdsWithin
  exact (hp.and (hlt.and (ht.eventually (eventually_gt_nhds hc)))).exists

/-- A log partition function with `F(k/X)/X → A/k` and the tilted lower bound
determines the growth of the cumulative number of fermionic states. -/
theorem tendsto_log_fermionCount_div_sqrt_of_partition {A : ℝ} (hA : 0 < A)
    (hF : ∀ k : ℝ, 0 < k → Tendsto (fun X : ℝ ↦ fermionLogPartition (k / X) / X)
      atTop (𝓝 (A / k)))
    (hlower : ∀ q : ℝ, 0 < q → q < 1 → ∀ᶠ X : ℝ in atTop,
      fermionLogPartition ((√A / q) / X) + (√A * q ^ 3) * X - log 2 ≤
        log (fermionCount (X ^ 2))) :
    Tendsto (fun H : ℝ ↦ log (fermionCount H) / √H) atTop (𝓝 (2 * √A)) := by
  have hs : 0 < √A := sqrt_pos.mpr hA
  have hsq := sq_sqrt hA.le
  have hX : ∀ᶠ X : ℝ in atTop, 0 < X := eventually_gt_atTop 0
  have hscaled : Tendsto (fun X : ℝ ↦ log (fermionCount (X ^ 2)) / X) atTop (𝓝 (2 * √A)) := by
    apply tendsto_order.mpr
    constructor
    · intro c hc
      obtain ⟨q, hq, hq1, hqc⟩ := exists_tilt_near_one hc
      have hquot : A / (√A / q) = √A * q := by field_simp; nlinarith
      have hzero : Tendsto (fun X : ℝ ↦ log 2 / X) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have ht := ((hF (√A / q) (div_pos hs hq)).add_const (√A * q ^ 3)).sub hzero
      rw [hquot, sub_zero] at ht
      filter_upwards [ht.eventually (eventually_gt_nhds hqc), hlower q hq hq1, hX] with X h₁ h₂ hpos
      apply lt_of_lt_of_le h₁
      calc
        fermionLogPartition ((√A / q) / X) / X + √A * q ^ 3 - log 2 / X =
            (fermionLogPartition ((√A / q) / X) + (√A * q ^ 3) * X - log 2) / X := by
              field_simp
        _ ≤ _ := div_le_div_of_nonneg_right h₂ hpos.le
    · intro c hc
      have ht := (hF (√A) hs).const_add (√A)
      have heq : √A + A / √A = 2 * √A := by field_simp; nlinarith
      rw [heq] at ht
      filter_upwards [ht.eventually (eventually_lt_nhds hc), hX] with X hbound hpos
      apply lt_of_le_of_lt _ hbound
      have hcount : 0 < (fermionCount (X ^ 2) : ℝ) := by
        exact_mod_cast fermionCount_pos (sq_nonneg X)
      have hlog := (log_le_log hcount (fermionCount_le_exp (div_pos hs hpos) (X ^ 2)))
      rw [log_exp] at hlog
      calc
        log (fermionCount (X ^ 2)) / X ≤
            ((√A / X) * X ^ 2 + fermionLogPartition (√A / X)) / X :=
              div_le_div_of_nonneg_right hlog hpos.le
        _ = √A + fermionLogPartition (√A / X) / X := by field_simp
  apply (hscaled.comp Real.tendsto_sqrt_atTop).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with H hH
  simp [Function.comp_apply, sq_sqrt hH]

/-- Base-two logarithm form of the cumulative count asymptotic. -/
theorem tendsto_logb_fermionCount_div_sqrt_of_log {L : ℝ}
    (h : Tendsto (fun H : ℝ ↦ log (fermionCount H) / √H) atTop (𝓝 L)) :
    Tendsto (fun H : ℝ ↦ logb 2 (fermionCount H) / √H) atTop (𝓝 (L / log 2)) := by
  simpa only [logb, div_right_comm (log _) (log 2)] using h.div_const (log 2)

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.EnergyTails
section
/-! # Exponential control of the two energy tails

Tilting the inverse temperature on either side of its central value bounds the
Boltzmann mass outside the energy interval from `q⁴ X²` to `X²`. Each tilted
bound has a smaller exponential growth rate than the central partition sum.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Real
open scoped Topology

/-- An exponential with a strictly smaller linear growth rate is eventually
bounded by any fixed positive fraction of the larger exponential. -/
theorem eventually_exp_le_exp_div_of_rate {F G : ℝ → ℝ} {c : ℝ} (hc : c < 0)
    (h : Tendsto (fun X ↦ (F X - G X) / X) atTop (𝓝 c)) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ X in atTop, exp (F X) ≤ exp (G X) / d := by
  have hz : Tendsto (fun X : ℝ ↦ -log d / X) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (-log d)
  filter_upwards [h.eventually_lt hz hc, eventually_gt_atTop (0 : ℝ)] with X hX hpos
  have hsub := (div_lt_div_iff_of_pos_right hpos).mp hX
  rw [← exp_log hd, ← exp_sub]
  exact exp_le_exp.mpr (by linarith)

/-- An eventual tail estimate for Boltzmann weights tilted from `k / X` to `t / X`. -/
private theorem eventually_fermion_tilt {A k t w : ℝ} (hk : 0 < k) (ht : 0 < t)
    (hF : ∀ k : ℝ, 0 < k →
      Tendsto (fun X : ℝ ↦ fermionLogPartition (k / X) / X) atTop (𝓝 (A / k)))
    (hgap : (t - k) * w + A / t - A / k < 0) :
    ∀ᶠ X : ℝ in atTop, exp ((t / X - k / X) * (w * X ^ 2) + fermionLogPartition (t / X)) ≤
      exp (fermionLogPartition (k / X)) / 4 := by
  apply eventually_exp_le_exp_div_of_rate hgap _ (by norm_num)
  refine (((hF t ht).const_add ((t - k) * w)).sub (hF k hk)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  field_simp

/-- Exponentially tilting the two tails leaves at least half of the central
partition sum in the interval from `q⁴ X²` to `X²`, for all sufficiently large `X`. -/
theorem eventually_fermion_tilt_tails {A q : ℝ} (hA : 0 < A)
    (hF : ∀ k : ℝ, 0 < k →
      Tendsto (fun X : ℝ ↦ fermionLogPartition (k / X) / X) atTop (𝓝 (A / k)))
    (hq : 0 < q) (hq1 : q < 1) :
    let k := sqrt A / q
    let a := q * k
    let b := k / q
    ∀ᶠ X : ℝ in atTop, 0 < X ∧
      exp ((b / X - k / X) * (q ^ 4 * X ^ 2) + fermionLogPartition (b / X)) ≤
        exp (fermionLogPartition (k / X)) / 4 ∧
      exp ((a / X - k / X) * X ^ 2 + fermionLogPartition (a / X)) ≤
        exp (fermionLogPartition (k / X)) / 4 := by
  dsimp only
  let k := sqrt A / q
  have hk : 0 < k := div_pos (sqrt_pos.mpr hA) hq
  have hAk : A = (q * k) ^ 2 := by
    rw [show q * k = sqrt A by dsimp [k]; field_simp, sq_sqrt hA.le]
  have gap₁ : (k / q - k) * q ^ 4 + A / (k / q) - A / k < 0 := by
    rw [show (k / q - k) * q ^ 4 + A / (k / q) - A / k = -(1 - q) ^ 2 * k * q ^ 2 by
      rw [hAk]; field_simp; ring]
    have hp : 0 < (1 - q) ^ 2 * k * q ^ 2 := by positivity
    linarith
  have gap₂ : (q * k - k) * 1 + A / (q * k) - A / k < 0 := by
    rw [show (q * k - k) * 1 + A / (q * k) - A / k = -(1 - q) ^ 2 * k by
      rw [hAk]; field_simp; ring]
    have hp : 0 < (1 - q) ^ 2 * k := by positivity
    linarith
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_fermion_tilt hk (div_pos hk hq) hF gap₁,
    eventually_fermion_tilt hk (mul_pos hq hk) hF gap₂] with X hX h₁ h₂
  exact ⟨hX, h₁, by simpa only [one_mul] using h₂⟩

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.EnergyWindow
section
/-! # The fermionic partition function in an energy interval

Tilting the temperature in each direction bounds the two tails. Inside the
interval every state has weight at most the exponential of its lower energy
cutoff, and the number of states is bounded by the upper cumulative count.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Real

theorem fermionPartition_le_window {a w b : ℝ} (ha : 0 < a) (haw : a < w) (hwb : w < b)
    (L H : ℝ) : exp (fermionLogPartition w) ≤
    exp ((b - w) * L + fermionLogPartition b) + fermionCount H * exp (-w * L) +
      exp ((a - w) * H + fermionLogPartition a) := by
  classical
  let mid (s : Finset ℕ) := if s ∈ fermionStates H then exp (-w * L) else 0
  have hm : HasSum mid ((fermionCount H : ℝ) * exp (-w * L)) := by
    have h := hasSum_sum_of_ne_finset_zero (L := .unconditional _) (s := fermionStates H) (f := mid)
      (fun s hs ↦ by simp only [mid, hs, ↓reduceIte])
    have hh : ∑ s ∈ fermionStates H, mid s = (fermionCount H : ℝ) * exp (-w * L) := calc
      _ = ∑ _s ∈ fermionStates H, exp (-w * L) :=
        Finset.sum_congr rfl (fun s hs ↦ by simp only [mid, hs, ↓reduceIte])
      _ = _ := by simp [fermionCount]
    exact hh ▸ h
  have hw (c : ℝ) (hc : 0 < c) : HasSum (fun s : Finset ℕ ↦ exp (-c * fermionEnergy s))
      (exp (fermionLogPartition c)) := tsum_fermionWeight hc ▸ (summable_fermionWeight hc).hasSum
  have hb := ((hw b (ha.trans (haw.trans hwb))).mul_left (exp ((b - w) * L)))
  have hr := ((hw a ha).mul_left (exp ((a - w) * H)))
  rw [exp_add, exp_add]
  apply hasSum_le _ (hw w (ha.trans haw)) ((hb.add hm).add hr)
  intro s
  have hmid : 0 ≤ mid s := by simp only [mid]; split <;> positivity
  have hlow : 0 ≤ exp ((b - w) * L) * exp (-b * fermionEnergy s) := by positivity
  have hhigh : 0 ≤ exp ((a - w) * H) * exp (-a * fermionEnergy s) := by positivity
  rcases le_total (fermionEnergy s) L with h | h
  · have he : -w * fermionEnergy s ≤ (b - w) * L + -b * fermionEnergy s := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hwb.le) (sub_nonneg.mpr h)]
    have hh := Real.exp_le_exp.mpr he
    rw [exp_add] at hh
    linarith
  by_cases hs : fermionEnergy s ≤ H
  · have hle : exp (-w * fermionEnergy s) ≤ mid s := by
      simp only [mid, mem_fermionStates.mpr hs, ↓reduceIte]
      exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (by linarith))
    linarith
  · have he : -w * fermionEnergy s ≤ (a - w) * H + -a * fermionEnergy s := by
      nlinarith [mul_nonneg (sub_nonneg.mpr haw.le) (sub_nonneg.mpr (le_of_not_ge hs))]
    have hh := Real.exp_le_exp.mpr he
    rw [exp_add] at hh
    linarith

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Energy
section
/-! # Asymptotic count of fermionic states

The free energy controls the upper bound on the count directly. Two nearby
inverse temperatures bound the Boltzmann weight in both tails, giving the
matching lower exponential rate.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Real
open scoped Topology

private theorem tendsto_fermionLogPartition_scaled (k : ℝ) (hk : 0 < k) :
    Tendsto (fun X : ℝ ↦ fermionLogPartition (k / X) / X) atTop (𝓝 (fermionFreeEnergy / k)) := by
  have ht : Tendsto (fun X : ℝ ↦ k / X) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.const_div_atTop k, (eventually_gt_atTop (0 : ℝ)).mono
      (fun _ hx ↦ div_pos hk hx)⟩
  refine ((tendsto_fermionFreeEnergy.comp ht).div_const k).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hx
  dsimp only [Function.comp_apply]
  field_simp

private theorem eventually_fermionCount_sqrt_lower (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    ∀ᶠ X : ℝ in atTop, fermionLogPartition ((√fermionFreeEnergy / q) / X) +
      (√fermionFreeEnergy * q ^ 3) * X - log 2 ≤ log (fermionCount (X ^ 2)) := by
  let k := √fermionFreeEnergy / q
  let a := q * k
  let b := k / q
  have hk : 0 < k := div_pos (sqrt_pos.mpr fermionFreeEnergy_pos) hq
  have ha : 0 < a := mul_pos hq hk
  have haw : a < k := by dsimp [a]; nlinarith [mul_pos (sub_pos.mpr hq1) hk]
  have hwb : k < b := (lt_div_iff₀ hq).mpr (by simpa [mul_comm] using haw)
  filter_upwards [eventually_fermion_tilt_tails fermionFreeEnergy_pos
    tendsto_fermionLogPartition_scaled hq hq1] with X ⟨hX, hlow, hhigh⟩
  have hwindow := fermionPartition_le_window (div_pos ha hX)
    ((div_lt_div_iff_of_pos_right hX).mpr haw) ((div_lt_div_iff_of_pos_right hX).mpr hwb)
    (q ^ 4 * X ^ 2) (X ^ 2)
  have half : exp (fermionLogPartition (k / X)) / 2 ≤
      (fermionCount (X ^ 2) : ℝ) * exp (-(k / X) * (q ^ 4 * X ^ 2)) := by
    linarith only [hwindow, hlow, hhigh]
  have key : -(k / X) * (q ^ 4 * X ^ 2) = -((√fermionFreeEnergy * q ^ 3) * X) := by
    dsimp [k]
    field_simp
  rw [key, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)] at half
  rw [le_log_iff_exp_le (by exact_mod_cast fermionCount_pos (sq_nonneg X)), exp_sub, exp_add,
    exp_log (by norm_num : (0 : ℝ) < 2)]
  linarith only [half]

/-- The natural logarithm of the state count divided by the square root of the energy. -/
theorem tendsto_log_fermionCount_div_sqrt :
    Tendsto (fun H : ℝ ↦ log (fermionCount H) / √H) atTop (𝓝 (2 * √fermionFreeEnergy)) :=
  tendsto_log_fermionCount_div_sqrt_of_partition fermionFreeEnergy_pos
    tendsto_fermionLogPartition_scaled eventually_fermionCount_sqrt_lower

/-- The manuscript's constant in `log₂ D(H) ∼ c √H`. -/
theorem tendsto_logb_fermionCount_div_sqrt :
    Tendsto (fun H : ℝ ↦ logb 2 (fermionCount H) / √H) atTop
      (𝓝 (2 * √fermionFreeEnergy / log 2)) :=
  tendsto_logb_fermionCount_div_sqrt_of_log tendsto_log_fermionCount_div_sqrt

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.CARSign
section
/-! # Signs of the ordered fermion basis

Changing the occupation of mode `j` reverses the wedge sign at `i` exactly
when `j < i`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open Finset

theorem wedgeSign_insert (i : ℕ) {s : State} {j : ℕ} (hj : j ∉ s) :
    wedgeSign i (insert j s) = (if j < i then -1 else 1) * wedgeSign i s := by
  by_cases hji : j < i
  · simp [wedgeSign, filter_insert, hji, Finset.notMem_mono (filter_subset _ _) hj, pow_succ]
  · simp [wedgeSign, filter_insert, hji]

theorem wedgeSign_erase (i : ℕ) {s : State} {j : ℕ} (hj : j ∈ s) :
    wedgeSign i (s.erase j) = (if j < i then -1 else 1) * wedgeSign i s := by
  have h := wedgeSign_insert i (s := s.erase j) (j := j) (notMem_erase _ _)
  rw [insert_erase hj] at h
  rw [h]
  split <;> simp

theorem wedgeSign_mul_self (i : ℕ) (s : State) : wedgeSign i s * wedgeSign i s = 1 := by
  simp [wedgeSign, ← mul_pow]

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.WickKernel
section
/-! # Integral expansions of the fermionic contraction kernel

After setting `z = 1` and `w = X`, the creation-deletion contraction
is the expansion of a power of `(1-X)⁻¹`. Forward and reversed products
expand at zero and infinity respectively. Multiplication by `1-X` is the
backward difference of their integer-indexed coefficient sequences.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace Fermion
open PowerSeries
open scoped PowerSeries

/-- Numerator from differentiating the two ends of the propagator. -/
def kernelNumerator (i j : ℕ) : ℤ := (-1)^i * ((i+j).choose i : ℤ)

/-- The forward expansion of `(1-X)^(-k)`, extended by zero at negative degrees. -/
def forwardKernel (k : ℕ) : ℤ → ℤ
  | .ofNat n => coeff n (invOneSubPow ℤ k).val
  | .negSucc _ => 0

/-- The expansion at infinity of the same rational function. -/
def reverseKernel (k : ℕ) (s : ℤ) : ℤ := (-1)^k * forwardKernel k (-s-k)

theorem forwardKernel_succ_nat (k n : ℕ) :
    forwardKernel (k+1) n = ((k+n).choose k : ℤ) := by
  simp [forwardKernel, invOneSubPow_val_succ_eq_mk_add_choose]

/-- The differentiated scalar from contracting a mode `r` of the first
field with the matching mode of the second field. -/
theorem differentiated_kernel (r i j : ℕ) :
    negativeChoose r i * (r.choose j : ℤ) =
      kernelNumerator i j * forwardKernel (i+j+1) ((r : ℤ)-j) := by
  by_cases h : j ≤ r
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.cast_add, add_sub_cancel_left, forwardKernel_succ_nat]
    have hn := Nat.choose_mul (n := i+j+t) (k := i+j) (s := i) (by omega)
    have hsub : i+j+t-i = j+t := by omega
    rw [hsub, Nat.add_sub_cancel_left] at hn
    have hn' : ((j+t+i).choose i : ℤ) * (j+t).choose j =
        ((i+j).choose i : ℤ) * (i+j+t).choose (i+j) := by
      exact_mod_cast (by simpa [add_assoc, add_comm, add_left_comm, mul_comm] using hn.symm :
        (j+t+i).choose i * (j+t).choose j = (i+j).choose i * (i+j+t).choose (i+j))
    simpa only [negativeChoose, kernelNumerator, mul_assoc] using congrArg ((-1:ℤ)^i * ·) hn'
  · rw [Nat.choose_eq_zero_of_lt (by omega : r < j)]
    have he : (r : ℤ)-j = .negSucc (j-r-1) := by omega
    simp [he, forwardKernel]

/-- On coefficient sequences this is multiplication by `1-X`. -/
def kernelDifference (f : ℤ → ℤ) (s : ℤ) := f s - f (s-1)

private theorem annihilate (k : ℕ) : (1 - (X : ℤ⟦X⟧)) * (invOneSubPow ℤ (k+1)).val =
    (invOneSubPow ℤ k).val := by
  simpa using one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ℤ k 1

theorem difference_forwardKernel (k : ℕ) :
    kernelDifference (forwardKernel (k+1)) = forwardKernel k := by
  funext s
  cases s with
  | negSucc n =>
    have he : Int.negSucc n - 1 = .negSucc (n+1) := by omega
    simp [kernelDifference, forwardKernel, he]
  | ofNat n =>
    have h := congrArg (coeff n) (annihilate k)
    cases n with
    | zero =>
      change coeff 0 (invOneSubPow ℤ (k+1)).val - 0 = coeff 0 (invOneSubPow ℤ k).val
      simpa [sub_mul] using h
    | succ n =>
      unfold kernelDifference
      rw [show Int.ofNat (n+1) - 1 = Int.ofNat n by simp [Int.ofNat_eq_natCast]]
      change coeff (n+1) (invOneSubPow ℤ (k+1)).val - coeff n (invOneSubPow ℤ (k+1)).val =
        coeff (n+1) (invOneSubPow ℤ k).val
      simpa [sub_mul] using h

theorem difference_reverseKernel (k : ℕ) :
    kernelDifference (reverseKernel (k+1)) = reverseKernel k := by
  funext s
  have h := congrFun (difference_forwardKernel k) (-s-k)
  unfold kernelDifference at h
  simp only [kernelDifference, reverseKernel, Nat.cast_add, Nat.cast_one, pow_succ]
  rw [show -s - ((k : ℤ)+1) = -s-k-1 by ring,
    show -(s-1) - ((k : ℤ)+1) = -s-k by ring, ← h]
  ring

private theorem iterate_forwardKernel (n k : ℕ) :
    kernelDifference^[n] (forwardKernel (k+n)) = forwardKernel k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    change kernelDifference^[n] (kernelDifference (forwardKernel ((k+n)+1))) = _
    rw [difference_forwardKernel, ih]

private theorem iterate_reverseKernel (n k : ℕ) :
    kernelDifference^[n] (reverseKernel (k+n)) = reverseKernel k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    change kernelDifference^[n] (kernelDifference (reverseKernel ((k+n)+1))) = _
    rw [difference_reverseKernel, ih]

theorem kernel_zero_equal : forwardKernel 0 = reverseKernel 0 := by
  funext s
  unfold reverseKernel
  simp only [pow_zero, one_mul, Nat.cast_zero, sub_zero]
  rcases s with (_ | n) | n
  · rfl
  · rw [show -Int.ofNat (n+1) = Int.negSucc n by simp [Int.ofNat_eq_natCast, Int.negSucc_eq]]
    simp [forwardKernel, invOneSubPow_zero]
  · rw [show -Int.negSucc n = Int.ofNat (n+1) by simp [Int.ofNat_eq_natCast, Int.negSucc_eq]]
    simp [forwardKernel, invOneSubPow_zero]

/-- Clearing all poles gives identical coefficients in the two expansions. -/
theorem kernel_partial_cancellation (L k : ℕ) (h : k ≤ L) :
    kernelDifference^[L] (forwardKernel k) = kernelDifference^[L] (reverseKernel k) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm k n, Function.iterate_add_apply, Function.iterate_add_apply]
  rw [show kernelDifference^[k] (forwardKernel k) = forwardKernel 0 by
        simpa using iterate_forwardKernel k 0,
      show kernelDifference^[k] (reverseKernel k) = reverseKernel 0 by
        simpa using iterate_reverseKernel k 0, kernel_zero_equal]

/-- Leaving one pole produces the formal delta distribution. Every integer
degree has coefficient one. -/
theorem kernel_full_delta (L : ℕ) (s : ℤ) :
    (kernelDifference^[L] (forwardKernel (L+1))) s -
      (kernelDifference^[L] (reverseKernel (L+1))) s = 1 := by
  rw [add_comm L 1, iterate_forwardKernel, iterate_reverseKernel]
  rcases s with n | n
  · rw [reverseKernel, show -Int.ofNat n - (↑(1:ℕ) : ℤ) = Int.negSucc n by simp [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega]
    simp [forwardKernel, invOneSubPow]
  · rw [reverseKernel, show -Int.negSucc n - (↑(1:ℕ) : ℤ) = Int.ofNat n by simp [Int.ofNat_eq_natCast, Int.negSucc_eq]]
    simp [forwardKernel, invOneSubPow]

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.WickPolynomial
section
/-! # Laurent polynomial entries of mixed normal products

Evaluate the first formal variable at one and the second at the Laurent indeterminate.
For fixed input and output states, a creation at the left can use only an output mode,
and a deletion at the right can use only an input mode. The resulting Laurent polynomial
does not depend on the truncation once these two states fit inside the cutoff.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace Fermion

open LaurentPolynomial

/-- A field is labeled by the choice of variable and its divided derivative order. -/
abbrev FieldLabel := Bool × ℕ

/-- The first variable is set to one, and the second is the Laurent indeterminate. -/
def fieldExponent (side : Bool) (d : ℤ) : ℤ := if side then d else 0

def creationCoeff (f : FieldLabel) (r : ℕ) : LaurentPolynomial ℤ :=
  C (r.choose f.2 : ℤ) * T (fieldExponent f.1 ((r : ℤ) - f.2))

def annihilationCoeff (f : FieldLabel) (r : ℕ) : LaurentPolynomial ℤ :=
  C (negativeChoose r f.2) * T (fieldExponent f.1 (-(r : ℤ) - 1 - f.2))

/-- The mixed two-block normal product between basis states, as a finite polynomial. -/
def mixedNormal : List FieldLabel → State → State → LaurentPolynomial ℤ
  | [], α, β => if α = β then 1 else 0
  | f :: l, α, β =>
    (∑ r ∈ α, creationCoeff f r * C (wedgeSign r α) * mixedNormal l (α.erase r) β) +
    (-1) ^ l.length * ∑ r ∈ β,
      annihilationCoeff f r * C (wedgeSign r β) * mixedNormal l α (β.erase r)

/-- The only possible Laurent exponent of a monochromatic normal product. -/
def modeDegree (l : List ℕ) (α β : State) : ℤ :=
  ((weight α : ℤ) - weight β - listWeight l) / 2

theorem modeDegree_of_listMode_ne_zero {l : List ℕ} {α β : State} {b : ℤ}
    (h : listMode l b α β ≠ 0) : modeDegree l α β = b := by
  unfold modeDegree
  have hw := weight_eq_of_listMode_ne_zero h
  omega

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI
end
