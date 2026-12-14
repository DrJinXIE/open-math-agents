-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.VPVNP.GrassmannTypes
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.LinearAlgebra.Dimension.Constructions
import OAI.Fused.B0015x1
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Order.Monotone.Basic
import Mathlib.Data.List.Defs
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Tactic

-- SOURCE OAI.Computability.VPVNP.GrassmannMeanBounds
section
/-!
# Bounds for normalized Grassmann distance arrays

The means over ordered pairs of fixed type are continuous linear averages.
Nonnegative arrays satisfying the typewise mean bounds of Section 5 have
uniformly bounded entries. This gives a common compact box for the normalized
arrays, even when the target CAT(0) space varies.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Grassmann

theorem continuous_mean (m r : ℕ) : Continuous (fun D : Plane m → Plane m → ℝ => mean D r) := by
  unfold mean
  apply Continuous.div_const
  exact continuous_finsetSum Finset.univ fun p _ =>
    (continuous_apply p.val.2).comp (continuous_apply p.val.1)

theorem mean_smul {m : ℕ} (D : Plane m → Plane m → ℝ) (r : ℕ) (s : ℝ) :
    mean (fun a b => s * D a b) r = s * mean D r := by
  simp only [mean, ← Finset.mul_sum, mul_div_assoc]

theorem mean_nonneg {m : ℕ} {D : Plane m → Plane m → ℝ}
    (hD : ∀ a b, 0 ≤ D a b) (r : ℕ) : 0 ≤ mean D r := by
  exact div_nonneg (Finset.sum_nonneg fun p _ => hD p.val.1 p.val.2) (Nat.cast_nonneg _)

/-- Every ordered pair has type between zero and the plane dimension. -/
theorem exists_type_le {m : ℕ} (a b : Plane m) : ∃ r ≤ m, HasType r a b := by
  let U := a.val ⊔ b.val
  have hlo : m ≤ Module.finrank (ZMod 2) U := by
    exact a.property.ge.trans (Submodule.finrank_mono le_sup_left)
  have hhi : Module.finrank (ZMod 2) U ≤ 2 * m := by
    simpa only [Space, Module.finrank_pi, Fintype.card_fin] using U.finrank_le
  refine ⟨Module.finrank (ZMod 2) U - m, by omega, ?_⟩
  change Module.finrank (ZMod 2) U = m + (Module.finrank (ZMod 2) U - m)
  omega

theorem exists_coordinate_bound (m : ℕ) :
    ∃ K : ℝ, ∀ D : Plane m → Plane m → ℝ, (∀ a b, 0 ≤ D a b) →
      (∀ r ≤ m, mean D r ≤ r) → ∀ a b, D a b ≤ K := by
  refine ⟨(m : ℝ) * (Fintype.card (Plane m) : ℝ) ^ 2, ?_⟩
  intro D hD hmean a b
  obtain ⟨r, hr, ht⟩ := exists_type_le a b
  let p : Pair m r := ⟨(a, b), ht⟩
  let : Nonempty (Pair m r) := ⟨p⟩
  have hpos : 0 < (Fintype.card (Pair m r) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcard : Fintype.card (Pair m r) ≤ Fintype.card (Plane m) ^ 2 := by
    simpa only [Fintype.card_prod, pow_two] using
      Fintype.card_le_of_injective (fun x : Pair m r => x.val) Subtype.val_injective
  calc
    D a b ≤ ∑ t : Pair m r, D t.val.1 t.val.2 :=
      Finset.single_le_sum (fun (t : Pair m r) _ => hD t.val.1 t.val.2) (Finset.mem_univ p)
    _ ≤ (r : ℝ) * Fintype.card (Pair m r) := (div_le_iff₀ hpos).mp (hmean r hr)
    _ ≤ _ := mul_le_mul (by exact_mod_cast hr) (by exact_mod_cast hcard) hpos.le (Nat.cast_nonneg _)

end Grassmann

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.GrassmannCompactness
section
/-!
# Uniformity of the strict Grassmann inequality

The last paragraph of Lemma 5.3 in *VP and VNP differ over every field*
passes from rigidity of an extremal marked configuration to a strict uniform
bound. The relevant topology is the product topology on real arrays. Restricting
to a specified set of marks and taking square roots are continuous, so a cube
in a limiting squared-distance array violates uniform cube exclusion for the
original distances.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Grassmann

open Set

variable {κ V J : Type*} (X : κ → Type*) [∀ k, PseudoMetricSpace (X k)]

/-- The rescaled marked distances whose closure defines uniform exclusion. -/
def markedDistances (V : Type*) : Set (V → V → ℝ) :=
  {D | ∃ (k : κ) (s : ℝ), 0 < s ∧ ∃ x : V → X k, D = fun i j => s * dist (x i) (x j)}

/-- Rescaled squared distances. The parameter is the square of the distance scale. -/
def markedSquares (V : Type*) : Set (V → V → ℝ) :=
  {D | ∃ (k : κ) (s : ℝ), 0 < s ∧ ∃ x : V → X k, D = fun i j => s * dist (x i) (x j) ^ 2}

theorem smul_mem_markedSquares {D : V → V → ℝ} (hD : D ∈ markedSquares X V)
    {t : ℝ} (ht : 0 < t) : t • D ∈ markedSquares X V := by
  obtain ⟨k, s, hs, x, rfl⟩ := hD
  refine ⟨k, t * s, mul_pos ht hs, x, ?_⟩
  ext i j
  exact (mul_assoc _ _ _).symm

/-- Restricting a limiting squared-distance array to marked vertices yields
an ordinary distance array in the closure for those marks. -/
theorem restrict_sqrt_mem_closure_markedDistances {D : V → V → ℝ}
    (hD : D ∈ closure (markedSquares X V)) (e : J → V) :
    (fun i j => Real.sqrt (D (e i) (e j))) ∈ closure (markedDistances X J) := by
  let f := fun (A : V → V → ℝ) (i j : J) => Real.sqrt (A (e i) (e j))
  have hf : MapsTo f (markedSquares X V) (markedDistances X J) := by
    rintro _ ⟨k, s, hs, x, rfl⟩
    refine ⟨k, Real.sqrt s, Real.sqrt_pos.mpr hs, x ∘ e, ?_⟩
    ext i j
    simp [f, Real.sqrt_mul hs.le, Real.sqrt_sq dist_nonneg]
  have hc : Continuous f := by dsimp [f]; fun_prop
  exact hf.closure hc hD

/-- Uniform exclusion prevents a prescribed ordinary distance array from
appearing on any set of marks in a limiting squared-distance array. -/
theorem excluded_of_mem_closure_markedSquares {Q : J → J → ℝ}
    (hQ : Q ∉ closure (markedDistances X J)) {D : V → V → ℝ}
    (hD : D ∈ closure (markedSquares X V)) :
    ¬ ∃ e : J → V, ∀ i j, Real.sqrt (D (e i) (e j)) = Q i j := by
  rintro ⟨e, he⟩
  exact hQ ((funext fun i => funext (he i)) ▸ restrict_sqrt_mem_closure_markedDistances X hD e)

/-- On bounded normalizations of marked squared distances, a strict bound at
every point of the closure yields a common positive improvement. The case of
zero normalizing energy is handled by the non-strict homogeneous bound. -/
theorem uniform_gap_of_normalized_strict
    (adj comp : (V → V → ℝ) → ℝ) (m K : ℝ) (ha : Continuous adj) (hc : Continuous comp)
    (ha_scale : ∀ (s : ℝ) D, adj (s • D) = s * adj D)
    (hc_scale : ∀ (s : ℝ) D, comp (s • D) = s * comp D)
    (ha_nonneg : ∀ D ∈ markedSquares X V, 0 ≤ adj D)
    (hzero : ∀ D ∈ markedSquares X V, adj D = 0 → comp D ≤ 0)
    (hbounded : ∀ D ∈ markedSquares X V, adj D = 1 → ∀ i j, D i j ≤ K)
    (hstrict : ∀ D ∈ closure (markedSquares X V), adj D = 1 → comp D < m) :
    ∃ η > 0, ∀ D ∈ markedSquares X V, comp D ≤ (m - η) * adj D := by
  let S := markedSquares X V ∩ {D | adj D = 1}
  let box : Set (V → V → ℝ) := Icc 0 (fun _ _ => K)
  have hbox : IsCompact box := isCompact_Icc
  have hsub : S ⊆ box := by
    rintro D ⟨hD, hA⟩
    refine ⟨?_, hbounded D hD hA⟩
    obtain ⟨k, s, hs, x, rfl⟩ := hD
    exact fun i j => mul_nonneg hs.le (sq_nonneg _)
  have hcompact : IsCompact (closure S) :=
    hbox.of_isClosed_subset isClosed_closure (closure_minimal hsub hbox.isClosed)
  have hadj : closure S ⊆ {D | adj D = 1} :=
    closure_minimal inter_subset_right (isClosed_eq ha continuous_const)
  have hsrc : closure S ⊆ closure (markedSquares X V) := closure_mono inter_subset_left
  have hlt (D) (hD : D ∈ closure S) : comp D < m := hstrict D (hsrc hD) (hadj hD)
  obtain ⟨c, hcm, hbound⟩ : ∃ c : ℝ, c < m ∧ ∀ D ∈ closure S, comp D ≤ c :=
    hcompact.exists_forall_le' (α := ℝᵒᵈ) hc.continuousOn hlt
  refine ⟨m - c, sub_pos.mpr hcm, ?_⟩
  intro D hD
  rw [sub_sub_cancel]
  rcases (ha_nonneg D hD).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact hzero D hD h.symm
  · let t := (adj D)⁻¹
    have ht : 0 < t := inv_pos.mpr h
    have hnorm : adj (t • D) = 1 := by rw [ha_scale]; exact inv_mul_cancel₀ h.ne'
    have hnormS : t • D ∈ S := ⟨smul_mem_markedSquares X hD ht, hnorm⟩
    have hcomp := hbound _ (subset_closure hnormS)
    rw [hc_scale] at hcomp
    calc
      comp D = (t * comp D) * adj D := by dsimp [t]; field_simp
      _ ≤ c * adj D := mul_le_mul_of_nonneg_right hcomp h.le

/-- Every limiting marked array retains the four-point inequality and its
opposite-side equality case, even when the target spaces vary. -/
theorem quadBounds_of_mem_closure_markedSquares
    (hcat : ∀ k, SpectralGeometry.HasCATZeroSegments (X k)) {D : V → V → ℝ}
    (hD : D ∈ closure (markedSquares X V)) : QuadBounds D := by
  apply quadBounds_of_mem_catZeroArrays
  apply closure_minimal (t := catZeroArrays V) _ (isClosed_catZeroArrays V) hD
  rintro _ ⟨k, s, hs, x, rfl⟩
  exact scaledDistSq_mem_catZeroArrays (hcat k) x hs.le

/-- The compactness implication in Lemma 5.3 for the actual binary Grassmannian.
The inputs from the Grassmann combinatorics are the non-strict bounds on the
pair means and rigidity at equality. Uniform exclusion concerns the ordinary
distance array of the cube, while rigidity yields its squared distances. -/
theorem strict_grassmann_bound_of_rigidity (m : ℕ) (Q : J → J → ℝ)
    (hcat : ∀ k, SpectralGeometry.HasCATZeroSegments (X k))
    (hexclude : (fun i j => Real.sqrt (Q i j)) ∉ closure (markedDistances X J))
    (hB : ∀ D : Plane m → Plane m → ℝ, QuadBounds D →
      ∀ r ≤ m, mean D r ≤ (r : ℝ) * mean D 1)
    (hrigid : ∀ D : Plane m → Plane m → ℝ, QuadBounds D →
      mean D 1 = 1 → mean D m = (m : ℝ) → ∃ e : J → Plane m, ∀ i j, D (e i) (e j) = Q i j) :
    ∃ η > 0, ∀ (k : κ) (x : Plane m → X k),
      mean (fun i j => dist (x i) (x j) ^ 2) m ≤
        ((m : ℝ) - η) * mean (fun i j => dist (x i) (x j) ^ 2) 1 := by
  obtain ⟨K, hK⟩ := exists_coordinate_bound m
  have hquad {D : Plane m → Plane m → ℝ} (hD : D ∈ markedSquares X (Plane m)) :=
    quadBounds_of_mem_closure_markedSquares X hcat (subset_closure hD)
  have hstrict (D : Plane m → Plane m → ℝ) (hD : D ∈ closure (markedSquares X (Plane m)))
      (h1 : mean D 1 = 1) : mean D m < (m : ℝ) := by
    have hq := quadBounds_of_mem_closure_markedSquares X hcat hD
    have hm : mean D m ≤ (m : ℝ) := by simpa [h1] using hB D hq m le_rfl
    refine lt_of_le_of_ne hm (fun he => ?_)
    obtain ⟨e, he'⟩ := hrigid D hq h1 he
    exact excluded_of_mem_closure_markedSquares X hexclude hD
      ⟨e, fun i j => congrArg Real.sqrt (he' i j)⟩
  obtain ⟨η, hη, hgap⟩ := uniform_gap_of_normalized_strict X
    (fun D => mean D 1) (fun D => mean D m) m K (continuous_mean m 1) (continuous_mean m m)
    (fun s D => mean_smul D 1 s) (fun s D => mean_smul D m s)
    (fun _ hD => mean_nonneg (hquad hD).nonneg 1)
    (fun D hD hz => by simpa [hz] using hB D (hquad hD) m le_rfl)
    (fun D hD h1 => hK D (hquad hD).nonneg fun r hr => by simpa [h1] using hB D (hquad hD) r hr)
    hstrict
  refine ⟨η, hη, fun k x => hgap _ ⟨k, 1, one_pos, x, ?_⟩⟩
  simp

end Grassmann

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ExteriorLevelRates
section
/-!
# Adjacent exterior dimensions

Appendix A, equation (A.2), of *VP and VNP differ over every field* chooses
three adjacent exterior powers of a `Q`-dimensional space. Rounding the real
level `(Q + 1) / (1 + x)` approximates the target adjacent-dimension ratios
`x` and `1 / x` within a factor of four, including the extreme levels.
-/

namespace OAI
namespace Computability
namespace VPVNP

open Filter
open scoped Topology

namespace ExteriorLevelRates

theorem choose_up_mul (Q b : ℕ) :
    Q.choose (b + 1) * (b + 1) = (Q - b) * Q.choose b := by
  simpa only [Nat.mul_comm (Q.choose b)] using Nat.choose_succ_right_eq Q b

theorem choose_down_mul {Q b : ℕ} (hb : 0 < b) (hQ : b ≤ Q) :
    Q.choose (b - 1) * (Q - b + 1) = b * Q.choose b := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  simpa only [Nat.add_one_sub_one, show Q - (a + 1) + 1 = Q - a by omega,
    Nat.mul_comm (a + 1)] using (Nat.choose_succ_right_eq Q a).symm

/-- The exact upward dimension ratio in (A.2). -/
theorem choose_up_ratio {Q b : ℕ} (hQ : b ≤ Q) :
    (Q.choose (b + 1) : ℝ) / Q.choose b = ((Q - b : ℕ) : ℝ) / (b + 1) := by
  have h : (0 : ℝ) < Q.choose b := by exact_mod_cast Nat.choose_pos hQ
  apply (div_eq_div_iff h.ne' (by positivity)).2
  exact_mod_cast choose_up_mul Q b

/-- The exact downward dimension ratio in (A.2). -/
theorem choose_down_ratio {Q b : ℕ} (hb : 0 < b) (hQ : b ≤ Q) :
    (Q.choose (b - 1) : ℝ) / Q.choose b = (b : ℝ) / (((Q - b : ℕ) : ℝ) + 1) := by
  have h : (0 : ℝ) < Q.choose b := by exact_mod_cast Nat.choose_pos hQ
  apply (div_eq_div_iff h.ne' (by positivity)).2
  exact_mod_cast choose_down_mul hb hQ

/-- The rounded level, capped to leave room for one more generator. -/
noncomputable def level (Q : ℕ) (x : ℝ) : ℕ :=
  min ⌊((Q : ℝ) + 1) / (1 + x)⌋₊ (Q - 1)

private theorem ratio_bounds {a b y z : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hy : b ≤ y) (hy' : y ≤ b + 1) (hz : a ≤ z) (hz' : z ≤ a + 1) :
    z / y / 4 ≤ a / (b + 1) ∧ a / (b + 1) ≤ z / y := by
  constructor
  · calc
      z / y / 4 = (z / 2) / (2 * y) := by ring
      _ ≤ a / (b + 1) := div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
  · exact div_le_div₀ (by linarith) hz (by linarith) hy'

/-- Both adjacent binomial ratios attain their target to within a factor of four. -/
theorem level_bounds {Q : ℕ} {x : ℝ} (hQ : 2 ≤ Q) (hlo : 1 / Q ≤ x) (hhi : x ≤ Q) :
    let b := level Q x
    let up := (Q.choose (b + 1) : ℝ) / Q.choose b
    let down := (Q.choose (b - 1) : ℝ) / Q.choose b
    1 ≤ b ∧ b < Q ∧ (x / 4 ≤ up ∧ up ≤ x) ∧ (x⁻¹ / 4 ≤ down ∧ down ≤ x⁻¹) := by
  let b := level Q x
  let y : ℝ := (Q + 1) / (1 + x)
  let z : ℝ := Q + 1 - y
  have hQr : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hx : 0 < x := lt_of_lt_of_le (by positivity) hlo
  have hden : 0 < 1 + x := by linarith
  have hy : 1 ≤ y := (le_div_iff₀ hden).2 (by linarith)
  have hyQ : y ≤ Q := by
    have := (div_le_iff₀ (show 0 < (Q : ℝ) by linarith)).1 hlo
    exact (div_le_iff₀ hden).2 (by nlinarith)
  have hb : 1 ≤ b := le_min ((Nat.one_le_floor_iff y).2 hy) (by omega)
  have hbQ : b < Q := lt_of_le_of_lt (min_le_right _ _) (by omega)
  have hby : (b : ℝ) ≤ y := by
    exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by linarith))
  have hyb : y ≤ b + 1 := by
    by_cases h : ⌊y⌋₊ ≤ Q - 1
    · change y ≤ (min ⌊y⌋₊ (Q - 1) : ℕ) + (1 : ℝ)
      rw [min_eq_left h]
      exact (Nat.lt_floor_add_one y).le
    · change y ≤ (min ⌊y⌋₊ (Q - 1) : ℕ) + (1 : ℝ)
      rw [min_eq_right (by omega), Nat.cast_sub (by omega : 1 ≤ Q), Nat.cast_one]
      linarith
  have ha : (1 : ℝ) ≤ (Q - b : ℕ) := by exact_mod_cast (show 1 ≤ Q - b by omega)
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have haz : ((Q - b : ℕ) : ℝ) ≤ z := by
    rw [Nat.cast_sub hbQ.le]; dsimp [z]; linarith
  have hza : z ≤ ((Q - b : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hbQ.le]; dsimp [z]; linarith
  have hxy : z / y = x := by
    apply (div_eq_iff (by linarith : y ≠ 0)).2
    have h : y * (1 + x) = Q + 1 := div_mul_cancel₀ _ hden.ne'
    dsimp [z]; nlinarith
  have hinv : y / z = x⁻¹ := by rw [← hxy, inv_div]
  refine ⟨hb, hbQ, ?_, ?_⟩
  · rw [choose_up_ratio hbQ.le, ← hxy]
    exact ratio_bounds ha hb' hby hyb haz hza
  · rw [choose_down_ratio hb hbQ.le, ← hinv]
    exact ratio_bounds hb' ha haz hza hby hyb

/-- The exterior level at tensor power `n` for a marked index of dimension `q`. -/
noncomputable def powerLevel (q : ℕ) (s : ℝ) (n : ℕ) : ℕ :=
  level (q ^ n) ((q : ℝ) ^ (s * n))

private theorem log_bounds {q v r : ℝ} (hq : 1 < q) (h : q ^ v / 4 ≤ r ∧ r ≤ q ^ v) :
    v - Real.logb q 4 ≤ Real.logb q r ∧ Real.logb q r ≤ v := by
  have hq' : 0 < q := by linarith
  have hp := Real.rpow_pos_of_pos hq' v
  have hlow := Real.logb_le_logb_of_le hq (by positivity) h.1
  have hhigh := Real.logb_le_logb_of_le hq (lt_of_lt_of_le (by positivity) h.1) h.2
  rw [Real.logb_div hp.ne' (by norm_num), Real.logb_rpow hq' hq.ne'] at hlow
  rw [Real.logb_rpow hq' hq.ne'] at hhigh
  exact ⟨hlow, hhigh⟩

/-- The error in each *unnormalized* logarithm is at most `logb q 4` for every positive `n`. -/
theorem powerLevel_log_bounds {q n : ℕ} {s : ℝ} (hq : 2 ≤ q) (hn : 1 ≤ n)
    (hs₀ : -1 ≤ s) (hs₁ : s ≤ 1) :
    let Q := q ^ n
    let b := powerLevel q s n
    let up := Real.logb q ((Q.choose (b + 1) : ℝ) / Q.choose b)
    let down := Real.logb q ((Q.choose (b - 1) : ℝ) / Q.choose b)
    1 ≤ b ∧ b < Q ∧
      (s * n - Real.logb q 4 ≤ up ∧ up ≤ s * n) ∧
      ((-s) * n - Real.logb q 4 ≤ down ∧ down ≤ (-s) * n) := by
  have hQ : 2 ≤ q ^ n := hq.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < q) hn)
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q from hq)
  have hq₀ : 0 < (q : ℝ) := by linarith
  have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlo := Real.rpow_le_rpow_of_exponent_le hq'.le (by nlinarith : -(n : ℝ) ≤ s * n)
  have hhi := Real.rpow_le_rpow_of_exponent_le hq'.le (by nlinarith : s * n ≤ (n : ℝ))
  rw [Real.rpow_neg hq₀.le, Real.rpow_natCast, ← Nat.cast_pow, ← one_div] at hlo
  rw [Real.rpow_natCast, ← Nat.cast_pow] at hhi
  obtain ⟨hb, hbQ, hup, hdown⟩ := level_bounds hQ hlo hhi
  refine ⟨hb, hbQ, log_bounds hq' hup, log_bounds hq' ?_⟩
  rwa [neg_mul, Real.rpow_neg hq₀.le]

private theorem tendsto_normalized_log {u : ℕ → ℝ} {s C : ℝ}
    (hu : ∀ n : ℕ, 1 ≤ n → s * n - C ≤ u n ∧ u n ≤ s * n) :
    Tendsto (fun n : ℕ ↦ u n / n) atTop (𝓝 s) := by
  have hl : Tendsto (fun n : ℕ ↦ s - C / n) atTop (𝓝 s) := by
    simpa only [sub_zero] using (tendsto_const_div_atTop_nhds_zero_nat C).const_sub s
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl (tendsto_const_nhds (x := s))
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
    rw [le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne']
    exact (hu n hn).1
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (div_le_iff₀ (by exact_mod_cast (show 0 < n from hn))).2 (hu n hn).2

/-- Equation (A.2) along `Q = q ^ n`, simultaneously for the two adjacent dimensions. -/
theorem exists_level_rates {q : ℕ} {s : ℝ} (hq : 2 ≤ q) (hs₀ : -1 ≤ s) (hs₁ : s ≤ 1) :
    ∃ b : ℕ → ℕ, (∀ n, 1 ≤ n → 1 ≤ b n ∧ b n < q ^ n) ∧
      Tendsto (fun n ↦ Real.logb q (((q ^ n).choose (b n + 1) : ℝ) / (q ^ n).choose (b n)) / n)
        atTop (𝓝 s) ∧
      Tendsto (fun n ↦ Real.logb q (((q ^ n).choose (b n - 1) : ℝ) / (q ^ n).choose (b n)) / n)
        atTop (𝓝 (-s)) := by
  refine ⟨powerLevel q s, fun n hn ↦ ?_, ?_, ?_⟩
  · have h := powerLevel_log_bounds hq hn hs₀ hs₁
    exact ⟨h.1, h.2.1⟩
  · exact tendsto_normalized_log fun n hn ↦ (powerLevel_log_bounds hq hn hs₀ hs₁).2.2.1
  · exact tendsto_normalized_log fun n hn ↦ (powerLevel_log_bounds hq hn hs₀ hs₁).2.2.2

/-- The three exterior dimensions used in (A.2) are all positive. -/
theorem choose_adjacent_pos {Q b : ℕ} (hb : 1 ≤ b) (hbQ : b < Q) :
    0 < Q.choose b ∧ 0 < Q.choose (b + 1) ∧ 0 < Q.choose (b - 1) :=
  ⟨Nat.choose_pos hbQ.le, Nat.choose_pos hbQ, Nat.choose_pos (by omega)⟩

/-- Exponentiating a normalized base-`q` logarithmic rate gives the limit of nth roots. -/
theorem tendsto_nthRoot_of_logb_rate {q : ℕ} (hq : 2 ≤ q) {x : ℕ → ℝ} {s : ℝ}
    (hpos : ∀ᶠ n in atTop, 0 < x n)
    (hrate : Tendsto (fun n : ℕ ↦ Real.logb q (x n) / n) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ (x n) ^ (n : ℝ)⁻¹) atTop (𝓝 ((q : ℝ) ^ s)) := by
  have hq_one : (1 : ℝ) < q := by exact_mod_cast (show 1 < q from hq)
  have hq_pos := zero_lt_one.trans hq_one
  apply ((Real.continuousAt_const_rpow hq_pos.ne').tendsto.comp hrate).congr'
  filter_upwards [hpos] with n hn
  change (q : ℝ) ^ (Real.logb q (x n) / n) = (x n) ^ (n : ℝ)⁻¹
  rw [div_eq_mul_inv, Real.rpow_mul hq_pos.le, Real.rpow_logb hq_pos hq_one.ne' hn]

end ExteriorLevelRates

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.CouplingAmplification
section
/-!
# Amplification of the endpoint-coupling estimate

Appendix A.3 of *VP and VNP differ over every field* bounds a wire value by a
binary tree of exterior decompositions. The finite exterior level estimate
controls each child's table with no asymptotic error. After summing the leaves,
the wire dimension tends to infinity at fixed depth, and then the depth tends
to infinity.
-/

namespace OAI
namespace Computability
namespace VPVNP

open Filter
open scoped Topology

namespace SpectralGeometry

/-- Exterior level used for a split with wire length `t` and current endpoint exponents `N`. -/
noncomputable def couplingLevel (q : ℕ) (t : ℝ) (N : EndpointTable) : ℕ :=
  ExteriorLevelRates.level q ((q : ℝ) ^ (gapMidpoint N / t))

/-- At the chosen level both normalized crossing factors obey their target bounds for
each finite wire dimension `q ≥ 2`. -/
theorem couplingLevel_bounds {q : ℕ} (hq : 2 ≤ q) {t : ℝ} (ht : 0 < t)
    {N : EndpointTable} (hgap : ∀ j, |columnGap N j| ≤ t) :
    let b := couplingLevel q t N
    1 ≤ b ∧ b < q ∧
      ((q.choose (b + 1) : ℝ) / q.choose b) ^ t ≤ (q : ℝ) ^ gapMidpoint N ∧
      ((q.choose (b - 1) : ℝ) / q.choose b) ^ t ≤ (q : ℝ) ^ (-gapMidpoint N) := by
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hq₀ := zero_le_one.trans hq₁
  have hmid : -t ≤ gapMidpoint N ∧ gapMidpoint N ≤ t := by
    obtain ⟨h₀, h₁⟩ := abs_le.mp (hgap false)
    obtain ⟨h₂, h₃⟩ := abs_le.mp (hgap true)
    unfold gapMidpoint
    constructor <;> linarith
  have hlo := Real.rpow_le_rpow_of_exponent_le hq₁
    ((le_div_iff₀ ht).2 (by simpa only [neg_one_mul] using hmid.1) :
      (-1 : ℝ) ≤ gapMidpoint N / t)
  have hhi := Real.rpow_le_rpow_of_exponent_le hq₁
    ((div_le_iff₀ ht).2 (by simpa only [one_mul] using hmid.2) : gapMidpoint N / t ≤ 1)
  rw [Real.rpow_neg hq₀, Real.rpow_one, ← one_div] at hlo
  rw [Real.rpow_one] at hhi
  obtain ⟨hb, hbq, hu, hd⟩ := ExteriorLevelRates.level_bounds hq hlo hhi
  refine ⟨hb, hbq, ?_, ?_⟩
  · have h := Real.rpow_le_rpow (by positivity) hu.2 ht.le
    rwa [← Real.rpow_mul hq₀, div_mul_cancel₀ _ ht.ne'] at h
  · rw [← Real.rpow_neg hq₀] at hd
    have h := Real.rpow_le_rpow (by positivity) hd.2 ht.le
    rwa [← Real.rpow_mul hq₀, neg_mul, div_mul_cancel₀ _ ht.ne'] at h

/-- The normalized endpoint bounds at both children of an Appendix A.3 split. -/
theorem split_endpoint_bounds {q : ℕ} (hq : 2 ≤ q) {t : ℝ} (ht : 0 < t)
    {N F : EndpointTable} (hgap : ∀ j, |columnGap N j| ≤ t)
    (hF₀ : ∀ i j, 0 ≤ F i j) (hF : ∀ i j, F i j ≤ (q : ℝ) ^ N i j)
    {G : Bool → EndpointTable} (hG : ∀ branch i j, G branch i j ≤ F i j)
    (hplus : ∀ j, G true false j ≤
      ((q.choose (couplingLevel q t N + 1) : ℝ) / q.choose (couplingLevel q t N)) ^ t * F true j)
    (hminus : ∀ j, G false true j ≤
      ((q.choose (couplingLevel q t N - 1) : ℝ) / q.choose (couplingLevel q t N)) ^ t * F false j)
    (branch i j : Bool) : G branch i j ≤ (q : ℝ) ^ splitTable N branch i j := by
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hq₀ := zero_lt_one.trans_le hq₁
  have hm : Monotone (fun r : ℝ ↦ (q : ℝ) ^ r) :=
    fun _ _ h ↦ Real.rpow_le_rpow_of_exponent_le hq₁ h
  obtain ⟨_, _, hup, hdown⟩ := couplingLevel_bounds hq ht hgap
  have hsame := (hG branch i j).trans (hF i j)
  cases branch <;> cases i
  · exact hsame
  · change G false true j ≤ (q : ℝ) ^ min (N true j) (N false j - gapMidpoint N)
    rw [hm.map_min]
    refine le_min hsame ?_
    rw [sub_eq_add_neg, Real.rpow_add hq₀, mul_comm]
    exact (hminus j).trans (mul_le_mul hdown (hF false j) (hF₀ false j) (by positivity))
  · change G true false j ≤ (q : ℝ) ^ min (N false j) (N true j + gapMidpoint N)
    rw [hm.map_min]
    refine le_min hsame ?_
    rw [Real.rpow_add hq₀, mul_comm]
    exact (hplus j).trans (mul_le_mul hup (hF true j) (hF₀ true j) (by positivity))
  · exact hsame

/-- The cost table at an appended child agrees with one more split of the current table. -/
theorem leafTable_append_child (M : EndpointTable) (p : List Bool) (b : Bool) :
    leafTable M (p ++ [b]) = splitTable (leafTable M p) b := by
  induction p generalizing M with
  | nil => rfl
  | cons c p ih => exact ih (splitTable M c)

/-- Propagating normalized endpoint estimates from the root to any path of the given depth. -/
theorem endpoint_tree_bounds {q : ℕ} (hq : 2 ≤ q) {t : ℝ} (ht : 0 < t) (a : ℕ)
    (M : EndpointTable) (hgap : ∀ j, |columnGap M j| ≤ t) (F : List Bool → EndpointTable)
    (hF₀ : ∀ p i j, 0 ≤ F p i j) (hroot : ∀ i j, F [] i j ≤ (q : ℝ) ^ M i j)
    (hsame : ∀ p : List Bool, p.length < a → ∀ b i j, F (p ++ [b]) i j ≤ F p i j)
    (hplus : ∀ p : List Bool, p.length < a → ∀ j,
      let b := couplingLevel q t (leafTable M p)
      F (p ++ [true]) false j ≤ ((q.choose (b + 1) : ℝ) / q.choose b) ^ t * F p true j)
    (hminus : ∀ p : List Bool, p.length < a → ∀ j,
      let b := couplingLevel q t (leafTable M p)
      F (p ++ [false]) true j ≤ ((q.choose (b - 1) : ℝ) / q.choose b) ^ t * F p false j) :
    ∀ p : List Bool, p.length ≤ a → ∀ i j, F p i j ≤ (q : ℝ) ^ leafTable M p i j := by
  intro p
  induction p using List.reverseRecOn with
  | nil => exact fun _ ↦ hroot
  | append_singleton p b ih =>
    intro hp i j
    have hp' : p.length < a := by simpa using hp
    rw [leafTable_append_child]
    exact split_endpoint_bounds hq ht (leafTable_columnGap_mem M p hgap) (hF₀ p) (ih hp'.le)
      (G := fun b ↦ F (p ++ [b])) (hsame p hp') (hplus p hp') (hminus p hp') b i j

/-- The independent endpoint estimate (A.4) passes to normalized values because
its exponents sum to one. Applies to any coupling with these marginals. -/
theorem normalized_endpoint_product_bound {u v q D W : ℝ} (ρ : EndpointCoupling u v)
    {F N : EndpointTable} (hq : 0 < q) (hD : 0 < D) (hF₀ : ∀ i j, 0 ≤ F i j)
    (hW : W ≤ ∏ i, ∏ j, (F i j) ^ ρ.mass i j) (hF : ∀ i j, F i j / D ≤ q ^ N i j) :
    W / D ≤ q ^ ρ.cost N := by
  have hmass : (∑ i, ∑ j, ρ.mass i j) = 1 := by
    simp only [Fintype.sum_bool]
    linarith only [ρ.row₀, ρ.row₁]
  have hcost : (∑ i, ∑ j, N i j * ρ.mass i j) = ρ.cost N := by
    simp only [Fintype.sum_bool, EndpointCoupling.cost]; ring
  have hprod (x : ℝ) (hx : 0 < x) (p : EndpointTable) :
      (∏ i, ∏ j, x ^ p i j) = x ^ (∑ i, ∑ j, p i j) := by
    simp_rw [Real.rpow_sum_of_pos hx]
  calc W / D ≤ (∏ i, ∏ j, (F i j) ^ ρ.mass i j) / D := div_le_div_of_nonneg_right hW hD.le
       _ = ∏ i, ∏ j, (F i j / D) ^ ρ.mass i j := by
         simp_rw [Real.div_rpow (hF₀ _ _) hD.le, Finset.prod_div_distrib]
         rw [hprod D hD, hmass, Real.rpow_one]
       _ ≤ ∏ i, ∏ j, (q ^ N i j) ^ ρ.mass i j := by
         apply Finset.prod_le_prod₀
         · exact fun i _ ↦ Finset.prod_nonneg fun j _ ↦
             Real.rpow_nonneg (div_nonneg (hF₀ i j) hD.le) _
         · intro i _
           apply Finset.prod_le_prod₀
           · exact fun j _ ↦ Real.rpow_nonneg (div_nonneg (hF₀ i j) hD.le) _
           · exact fun j _ ↦ Real.rpow_le_rpow (div_nonneg (hF₀ i j) hD.le) (hF i j) (ρ.nonneg i j)
       _ = q ^ ρ.cost N := by
         simp_rw [← Real.rpow_mul hq.le]
         rw [hprod q hq, hcost]

/-- A depth-`a` tree with subadditive parent values and uniformly bounded leaf values. -/
private theorem binary_tree_bound (a : ℕ) (E : List Bool → ℝ) (B : ℝ)
    (hsplit : ∀ p : List Bool, p.length < a → E p ≤ E (p ++ [true]) + E (p ++ [false]))
    (hleaf : ∀ p : List Bool, p.length = a → E p ≤ B) : E [] ≤ (2 : ℝ) ^ a * B := by
  have descend (r : ℕ) (p : List Bool) (h : p.length + r = a) : E p ≤ (2 : ℝ) ^ r * B := by
    induction r generalizing p with
    | zero => simpa only [pow_zero, one_mul] using hleaf p (by omega)
    | succ r ih =>
      have hchild (b : Bool) : E (p ++ [b]) ≤ (2 : ℝ) ^ r * B :=
        ih _ (by simp only [List.length_append, List.length_singleton]; omega)
      calc E p ≤ E (p ++ [true]) + E (p ++ [false]) := hsplit p (by omega)
           _ ≤ (2 : ℝ) ^ r * B + 2 ^ r * B := add_le_add (hchild true) (hchild false)
           _ = (2 : ℝ) ^ (r + 1) * B := by rw [pow_succ]; ring
  exact descend a [] (by simp)

/-- The root is at most `2 ^ a` times the common coupling bound for the leaves. -/
theorem coupling_tree_bound {u v t q : ℝ} (ρ π : EndpointCoupling u v) (M : EndpointTable)
    (hgap : ∀ j, |columnGap M j| ≤ t) (hq : 1 ≤ q) (a : ℕ) (E : List Bool → ℝ)
    (hsplit : ∀ p : List Bool, p.length < a → E p ≤ E (p ++ [true]) + E (p ++ [false]))
    (hleaf : ∀ p : List Bool, p.length = a → E p ≤ q ^ ρ.cost (leafTable M p)) :
    E [] ≤ (2 : ℝ) ^ a * q ^ (π.cost M + 2 * t * (1 / 2) ^ a) := by
  apply binary_tree_bound a E _ hsplit
  intro p hp
  apply (hleaf p hp).trans (Real.rpow_le_rpow_of_exponent_le hq ?_)
  simpa only [hp] using coupling_leaf_bound ρ π M hgap p

/-- A fixed dyadic prefactor vanishes from the exponential rate as the power tends to infinity.
The remaining error tends to zero as the precision index increases. -/
theorem le_of_dyadic_amplification {d cost t : ℝ}
    (h : ∀ a n : ℕ, 1 ≤ n → ((2 : ℝ) ^ n) ^ d ≤
      (2 : ℝ) ^ a * ((2 : ℝ) ^ n) ^ (cost + 2 * t * (1 / 2) ^ a)) :
    d ≤ cost := by
  let rate (a : ℕ) := cost + 2 * t * (1 / 2 : ℝ) ^ a
  have hfixed (a : ℕ) : d ≤ rate a := by
    have hlim : Tendsto (fun n : ℕ ↦ (a : ℝ) / n + rate a) atTop (𝓝 (rate a)) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (a : ℝ)).add_const (rate a)
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
    have hpow : ((2 : ℝ) ^ n) ^ d ≤ (2 : ℝ) ^ a * ((2 : ℝ) ^ n) ^ rate a := h a n hn
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast 2 a,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_le_rpow_left_iff (by norm_num)] at hpow
    apply (mul_le_mul_iff_right₀ hn_pos).mp
    rw [mul_add, mul_comm _ (_ / _), div_mul_cancel₀ _ hn_pos.ne']
    exact hpow
  have hlim : Tendsto rate atTop (𝓝 cost) := by
    have hhalf := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    simpa [rate] using (hhalf.const_mul (2 * t)).const_add cost
  exact ge_of_tendsto' hlim hfixed

end SpectralGeometry

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.EventualBounds
section
/-!
# Transfer of eventual circuit-size bounds under polynomial projections

Section 15.1 of *VP and VNP differ over every field* uses two properties of a
complete family: its order-`j` polynomial projects from its order-`j+1`
polynomial for `j ≥ 2`, and the hard family projects from orders at most
`A * n ^ b`. Both projections preserve upper bounds on the number of binary
gates. The result below transfers the eventual lower bounds to every order.
-/

namespace OAI
namespace Computability
namespace VPVNP

/-- The all-sufficiently-large-length lower bound for each positive exponent. -/
def EventuallySuperpolynomial (size : ℕ → ℕ) : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ N : ℕ, ∀ n ≥ N, n ^ C < size n

/-- Section 15.1. For every order `m` above a fixed threshold, the floor root
of `m / A` supplies a length `n` whose projected order is at most `m` and whose
lower bound already exceeds `m ^ C`. The projection indices may have gaps. -/
theorem eventualBound_of_polynomialProjection
    {hard complete q : ℕ → ℕ} {A b n₀ : ℕ} (hA : 0 < A) (hb : 0 < b)
    (hhard : EventuallySuperpolynomial hard)
    (hproj : ∀ n ≥ n₀, 2 ≤ q n ∧ q n ≤ A * n ^ b ∧ hard n ≤ complete (q n))
    (hstep : ∀ j ≥ 2, complete j ≤ complete (j + 1)) (C : ℕ) :
    ∃ M : ℕ, ∀ m ≥ M, m ^ C < complete m := by
  obtain ⟨N, hN⟩ := hhard (b * C + 1) (Nat.le_add_left 1 _)
  let K := A * 2 ^ b
  let threshold := max (max N n₀) (max 1 (K ^ C))
  refine ⟨A * threshold ^ b, ?_⟩
  intro m hm
  let n := Nat.nthRoot b (m / A)
  have hn : threshold ≤ n := (Nat.le_nthRoot_iff hb.ne').mpr <|
    (Nat.le_div_iff_mul_le hA).mpr (by simpa [Nat.mul_comm] using hm)
  have hnN : N ≤ n := le_trans ((le_max_left ..).trans (le_max_left ..)) hn
  have hn₀ : n₀ ≤ n := le_trans ((le_max_right ..).trans (le_max_left ..)) hn
  have hn1 : 1 ≤ n := le_trans ((le_max_left ..).trans (le_max_right ..)) hn
  have hK : K ^ C ≤ n := le_trans ((le_max_right ..).trans (le_max_right ..)) hn
  obtain ⟨hq₂, hq, hred⟩ := hproj n hn₀
  have hqm : q n ≤ m := hq.trans <| by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hA).mp (Nat.pow_nthRoot_le (.inl hb.ne'))
  have hmupper : m ≤ K * n ^ b := calc
    m ≤ (n + 1) ^ b * A := ((Nat.div_lt_iff_lt_mul hA).mp
      (Nat.lt_pow_nthRoot_add_one hb.ne' (m / A))).le
    _ ≤ (2 * n) ^ b * A := Nat.mul_le_mul_right A (Nat.pow_le_pow_left (by omega) b)
    _ = K * n ^ b := by simp [K, mul_pow, Nat.mul_comm, Nat.mul_left_comm]
  calc
    m ^ C ≤ (K * n ^ b) ^ C := Nat.pow_le_pow_left hmupper C
    _ = n ^ (b * C) * K ^ C := by rw [mul_pow, pow_mul, Nat.mul_comm]
    _ ≤ n ^ (b * C + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hK
    _ < hard n := hN n hnN
    _ ≤ complete (q n) := hred
    _ ≤ complete m := monotoneOn_nat_Ici_of_le_succ hstep hq₂ (hq₂.trans hqm) hqm

/-- An eventual lower bound for each exponent excludes every polynomial size
bound, including bounds with a multiplicative constant and a length cutoff. -/
theorem EventuallySuperpolynomial.not_polynomially_bounded {size : ℕ → ℕ}
    (hsize : EventuallySuperpolynomial size) :
    ¬ ∃ A d N : ℕ, ∀ n ≥ N, size n ≤ A * n ^ d := by
  rintro ⟨A, d, N, hupper⟩
  obtain ⟨M, hlower⟩ := hsize (d + 1) (Nat.le_add_left 1 d)
  let n := max A (max M N)
  have hA : A ≤ n := le_max_left ..
  have hM : M ≤ n := (le_max_left ..).trans (le_max_right ..)
  have hN : N ≤ n := (le_max_right ..).trans (le_max_right ..)
  apply (hlower n hM).not_ge
  calc
    size n ≤ A * n ^ d := hupper n hN
    _ ≤ n * n ^ d := Nat.mul_le_mul_right _ hA
    _ = n ^ (d + 1) := by rw [pow_succ, Nat.mul_comm]

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.AdviceCircuitProgram
section
/-!
# Boolean circuit instructions for the coefficient-query interpreter

Each instruction reads unary addresses counted from the top of the valuation stack.
The newly computed gate value is prepended. A variable or a constant can be read
from the initial valuation stack, and all earlier gate values remain accessible.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace AdviceCircuit

/-- An advice instruction that computes NOT or AND from addresses counted from the top of the
current valuation stack. -/
inductive Instruction where
  | not (addr : ℕ)
  | and (left right : ℕ)
  deriving DecidableEq

/-- Encode an address as one true bit per valuation entry to skip followed by a false
terminator. -/
def unary (a : ℕ) : List Bool := List.replicate a true ++ [false]

/-- Encode a gate with a false tag for NOT or a true tag for AND, followed by one unary address
per operand. -/
def Instruction.encode : Instruction → List Bool
  | .not a => false :: unary a
  | .and a b => true :: (unary a ++ unary b)

/-- Concatenate the encodings of all instructions in execution order to form the circuit advice
stream. -/
def encode (p : List Instruction) : List Bool := p.flatMap Instruction.encode

/-- Evaluate one gate against a valuation list, returning none if any operand address falls
outside the list. -/
def Instruction.value (v : List Bool) : Instruction → Option Bool
  | .not a => v[a]?.map (!·)
  | .and a b => do return (← v[a]?) && (← v[b]?)

/-- Execute the instruction list, prepending each new gate value to the valuation used by the
remaining instructions. -/
def run : List Instruction → List Bool → Option (List Bool)
  | [], v => some v
  | a :: p, v => do run p ((← a.value v) :: v)

@[simp] theorem run_nil (v : List Bool) : run [] v = some v := rfl

theorem run_cons {a : Instruction} {p : List Instruction} {v : List Bool} {b : Bool}
    (h : a.value v = some b) : run (a :: p) v = run p (b :: v) := by simp [run, h]

theorem run_append (p q : List Instruction) (v : List Bool) :
    run (p ++ q) v = (run p v).bind (run q) := by
  induction p generalizing v with
  | nil => rfl
  | cons a p ih =>
    cases h : a.value v <;> simp [run, h, ih]

theorem length_run {p : List Instruction} {v u : List Bool} (hu : run p v = some u) :
    u.length = p.length + v.length := by
  induction p generalizing v with
  | nil => simpa [run] using congrArg (Option.map List.length) hu.symm
  | cons a p ih =>
    cases h : a.value v with
    | none => simp [run, h] at hu
    | some b =>
      rw [run_cons h] at hu
      have hh := ih hu
      simp only [List.length_cons] at *
      omega

end AdviceCircuit

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SpectralLocalizationRational
section
/-!
# Rational scalars in the localization of a spectral semiring

In characteristic zero the images of the positive natural numbers become
units when we invert the nonzero elements of the semiring. This supplies the
rational scalar action used in the algebraic separation argument. Clearing
denominators then writes each nonnegative rational as a ratio of naturals.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

/-- A commutative ring in which positive natural numbers are units is a
rational algebra by the universal property of the localization of `ℤ`. -/
@[instance_reducible]
noncomputable def ratAlgebraOfUnits (A : Type*) [CommRing A]
    (hunit : ∀ n : ℕ, n ≠ 0 → IsUnit (n : A)) : Algebra ℚ A := by
  refine (IsLocalization.lift (S := ℚ) (M := Submonoid.pos ℤ)
    (g := Int.castRingHom A) ?_).toAlgebra
  intro x
  have hx : 0 < x.val := x.property
  have hnat := hunit x.val.toNat (by omega)
  change IsUnit (x.val : A)
  rwa [← Int.cast_natCast, Int.toNat_of_nonneg hx.le] at hnat

/-- Clearing the positive denominator of a nonnegative rational in any
rational algebra gives its natural numerator. -/
theorem den_mul_algebraMap_eq_num_toNat (A : Type*) [CommRing A] [Algebra ℚ A]
    (q : ℚ) (hq : 0 ≤ q) :
    (q.den : A) * algebraMap ℚ A q = (q.num.toNat : A) := by
  have h := congrArg (algebraMap ℚ A) (Rat.den_mul_eq_num q)
  simp only [map_mul, map_natCast, map_intCast] at h
  rw [← Int.cast_natCast q.num.toNat, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)]
  exact h

end Spectral

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SpectralLocalizationCone
section
/-!
# The rational cone used for strict spectral comparison

Appendix A.1 writes a positive element as a sum of differences over nonzero
tensor denominators. Addition can be done over a common tensor denominator,
so a single ordered difference suffices. The witnesses are kept in the
original semiring so they can later be used to recover a restriction.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

/-- The order properties of restriction that enter the localization argument. -/
structure OrderBounds (S : Type*) [CommSemiring S] [Preorder S] : Prop where
  zero_le (a : S) : 0 ≤ a
  one_le {s : S} (hs : s ≠ 0) : 1 ≤ s
  bounded (a : S) : ∃ n : ℕ, a ≤ (n : S)
  add_mono {a b c d : S} : a ≤ b → c ≤ d → a + c ≤ b + d
  mul_mono (t : S) {a b : S} : a ≤ b → t * a ≤ t * b

variable {S A : Type*} [CommSemiring S] [Preorder S] [CommRing A]

/-- An ordered difference with a common nonzero denominator. -/
def FractionPositive (f : S →+* A) (x : A) : Prop :=
  ∃ a b s : S, b ≤ a ∧ s ≠ 0 ∧ x * f s = f a - f b

/-- Addition collects the two denominators and retains the numerator comparison. -/
theorem fractionPositive_add [NoZeroDivisors S] {f : S →+* A} (H : OrderBounds S) {x y : A}
    (hx : FractionPositive f x) (hy : FractionPositive f y) :
    FractionPositive f (x + y) := by
  obtain ⟨a,b,s,hab,hs,hx⟩ := hx
  obtain ⟨c,d,t,hcd,ht,hy⟩ := hy
  refine ⟨t*a+s*c, t*b+s*d, s*t, H.add_mono (H.mul_mono t hab) (H.mul_mono s hcd),
    mul_ne_zero hs ht, ?_⟩
  simp only [map_mul, map_add]
  linear_combination f t * hx + f s * hy

/-- Multiplication by a tensor fraction preserves the cone. -/
theorem fractionPositive_mul [NoZeroDivisors S] {f : S →+* A} (H : OrderBounds S) {x y : A}
    (hx : FractionPositive f x) (t u : S) (hu : u ≠ 0) (hy : y * f u = f t) :
    FractionPositive f (y * x) := by
  obtain ⟨a,b,s,hab,hs,hx⟩ := hx
  refine ⟨t*a, t*b, s*u, H.mul_mono t hab, mul_ne_zero hs hu, ?_⟩
  simp only [map_mul]
  calc
    _ = (y * f u) * (x * f s) := by ring
    _ = _ := by rw [hy, hx, mul_sub]

theorem fractionPositive_difference [Nontrivial S] {f : S →+* A} {a b : S} (hab : b ≤ a) :
    FractionPositive f (f a - f b) :=
  ⟨a, b, 1, hab, one_ne_zero, by simp⟩

theorem fractionPositive_one [Nontrivial S] (f : S →+* A) (H : OrderBounds S) :
    FractionPositive f 1 := by
  simpa using fractionPositive_difference (f := f) (H.zero_le 1)

theorem fractionPositive_bound (f : S →+* A) (H : OrderBounds S) (x : A)
    (hx : ∃ a b s : S, s ≠ 0 ∧ x * f s = f a - f b) :
    ∃ n : ℕ, FractionPositive f (n • (1 : A) + x) := by
  obtain ⟨a,b,s,hs,hx⟩ := hx
  obtain ⟨n,hn⟩ := H.bounded b
  have hn' : (n : S) ≤ (n : S)*s := by simpa using H.mul_mono (n : S) (H.one_le hs)
  refine ⟨n, (n : S)*s+a, b, s, ?_, hs, ?_⟩
  · exact (hn.trans hn').trans (by simpa using H.add_mono (le_refl ((n:S)*s)) (H.zero_le a))
  · simp only [nsmul_eq_mul, mul_one, map_add, map_mul, map_natCast, add_mul, hx]
    ring

variable [Nontrivial S] [NoZeroDivisors S] [CharZero S] [Algebra ℚ A]

/-- The order cone in the rational algebra. Positive rational multiples use
the positive denominator of the scalar and its nonnegative integer numerator. -/
def orderCone (f : S →+* A) (H : OrderBounds S) : PointedCone ℚ A where
  carrier := FractionPositive f
  zero_mem' := by
    change FractionPositive f 0
    simpa using fractionPositive_difference (f := f) (le_refl (0 : S))
  add_mem' := fractionPositive_add H
  smul_mem' q x hx := by
    obtain ⟨a,b,s,hab,hs,hx⟩ := hx
    let k := q.val.num.toNat
    have hden : (q.val.den : S) ≠ 0 := Nat.cast_ne_zero.mpr q.val.den_nz
    have hrat := den_mul_algebraMap_eq_num_toNat A q.val q.property
    refine ⟨(k:S)*a, (k:S)*b, (q.val.den:S)*s, H.mul_mono _ hab, mul_ne_zero hden hs, ?_⟩
    change (q.val • x) * _ = _
    simp only [Algebra.smul_def, map_mul, map_natCast]
    calc
      _ = ((q.val.den : A) * algebraMap ℚ A q.val) * (x * f s) := by ring
      _ = _ := by rw [hrat, hx, mul_sub]

@[simp] theorem mem_orderCone (f : S →+* A) (H : OrderBounds S) (x : A) :
    x ∈ orderCone f H ↔ FractionPositive f x := Iff.rfl

end Spectral

end VPVNP
end Computability
end OAI
end
