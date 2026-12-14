-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.RingTheory.Ideal.Height

-- SOURCE OAI.Computability.BorderVNP.CrossingRate
section
/-!
# Rate of the orthogonal-wire construction

Section 4 takes `m = ⌊c₁ log₂ n⌋` bits per wire and
`D = ⌊c₀ √m⌋` directions.  These estimates include both floor errors and
compare the resulting threshold (4.2) with the conclusion of the stretch lemma.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open Filter

/-- Width of a single antipodal wire at input length `n`. -/
noncomputable def width (c₁ : ℝ) (n : ℕ) : ℕ := ⌊c₁ * Real.logb 2 n⌋₊

/-- Number of orthogonal directions at the given wire width. -/
noncomputable def directions (c₀ : ℝ) (m : ℕ) : ℕ := ⌊c₀ * Real.sqrt m⌋₊

private theorem times_sqrt_sqrt {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    x * Real.sqrt (a * Real.sqrt x) = Real.sqrt a * x ^ (5 / 4 : ℝ) := by
  rw [Real.sqrt_mul ha, Real.sqrt_eq_rpow (Real.sqrt x), Real.sqrt_eq_rpow x, ← Real.rpow_mul hx]
  rw [show (5 / 4 : ℝ) = 1 + (1 / 2) * (1 / 2) by norm_num]
  rcases eq_or_lt_of_le hx with rfl | h
  · norm_num
  · rw [Real.rpow_add h, Real.rpow_one]
    ring

private theorem nat_floor_ge_half {x : ℝ} (hx : 2 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have h := Nat.lt_floor_add_one x
  linarith

/-- Both floors cost at most a factor of two eventually. The implied constants
in `m √D = Θ((log₂ n)^(5/4))` depend only on the two numerical parameters. -/
theorem width_sqrt_directions {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (h₁ : 0 < c₁) :
    ∀ᶠ n : ℕ in atTop,
      Real.sqrt (c₀ / 2) * (c₁ / 2) ^ (5 / 4 : ℝ) * (Real.logb 2 n) ^ (5 / 4 : ℝ) ≤
        width c₁ n * Real.sqrt (directions c₀ (width c₁ n)) ∧
      width c₁ n * Real.sqrt (directions c₀ (width c₁ n)) ≤
        Real.sqrt c₀ * c₁ ^ (5 / 4 : ℝ) * (Real.logb 2 n) ^ (5 / 4 : ℝ) := by
  have hl : Tendsto (fun n : ℕ => Real.logb 2 n) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hwidth := hl.const_mul_atTop h₁
  filter_upwards [hwidth.eventually_ge_atTop (max 2 (2 * (2 / c₀) ^ 2)),
    hl.eventually_ge_atTop 0] with n hn hx
  let x := Real.logb 2 n
  let m : ℝ := width c₁ n
  have hm : c₁ * x / 2 ≤ m := nat_floor_ge_half ((le_max_left ..).trans hn)
  have hm' : m ≤ c₁ * x := Nat.floor_le (mul_nonneg h₁.le hx)
  have hbig : (2 / c₀) ^ 2 ≤ m := by
    have h := (le_max_right ..).trans hn
    linarith
  have hD : 2 ≤ c₀ * Real.sqrt m := by
    have h := Real.sqrt_le_sqrt hbig
    rw [Real.sqrt_sq (by positivity : 0 ≤ 2 / c₀)] at h
    simpa [mul_comm] using (div_le_iff₀ h₀).mp h
  have hDlo : c₀ / 2 * Real.sqrt m ≤ (directions c₀ (width c₁ n) : ℝ) := by
    simpa [directions, m, div_mul_eq_mul_div] using nat_floor_ge_half hD
  have hDhi : (directions c₀ (width c₁ n) : ℝ) ≤ c₀ * Real.sqrt m :=
    Nat.floor_le (mul_nonneg h₀.le (Real.sqrt_nonneg _))
  have hmlo : (c₁ / 2) * x ≤ m := by linarith
  have hmnn : 0 ≤ m := Nat.cast_nonneg _
  constructor
  · calc
      _ = Real.sqrt (c₀ / 2) * ((c₁ / 2) * x) ^ (5 / 4 : ℝ) := by
        rw [Real.mul_rpow (by positivity : 0 ≤ c₁ / 2) hx]; ring
      _ ≤ Real.sqrt (c₀ / 2) * m ^ (5 / 4 : ℝ) := by gcongr
      _ = m * Real.sqrt ((c₀ / 2) * Real.sqrt m) := (times_sqrt_sqrt (by positivity) hmnn).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hDlo) hmnn
  · calc
      _ ≤ m * Real.sqrt (c₀ * Real.sqrt m) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hDhi) hmnn
      _ = Real.sqrt c₀ * m ^ (5 / 4 : ℝ) := times_sqrt_sqrt h₀.le hmnn
      _ ≤ Real.sqrt c₀ * (c₁ * x) ^ (5 / 4 : ℝ) := by gcongr
      _ = _ := by rw [Real.mul_rpow h₁.le hx]; ring

/-- A positive stretched-exponential exponent eventually dominates every
fixed multiple of the exponent in (4.2), even when the stretch depends on
the characteristic or the selected identity. -/
theorem log_rate_lt_power {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, a * (Real.logb 2 n) ^ (5 / 4 : ℝ) < (n : ℝ) ^ ε := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C := (max a 0 + 1) / (Real.log 2) ^ (5 / 4 : ℝ)
  have hC : 0 < C := div_pos (by positivity) (Real.rpow_pos_of_pos h₂ _)
  have hO := ((isLittleO_log_rpow_rpow_atTop (5 / 4 : ℝ) hε).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound (show 0 < 1 / (2 * C) by positivity)
  filter_upwards [hO, eventually_ge_atTop (1 : ℕ)] with n hn hn₁
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
  have hlog := Real.log_nonneg h1
  change ‖Real.log n ^ (5 / 4 : ℝ)‖ ≤ (1 / (2 * C)) * ‖(n : ℝ) ^ ε‖ at hn
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hn
  have h := mul_le_mul_of_nonneg_left hn hC.le
  have hh : C * (1 / (2 * C)) = 1 / 2 := by field_simp
  rw [← mul_assoc, hh] at h
  have hnpos := Real.rpow_pos_of_pos (zero_lt_one.trans_le h1) ε
  calc
    _ ≤ (max a 0 + 1) * (Real.logb 2 n) ^ (5 / 4 : ℝ) := by
      exact mul_le_mul_of_nonneg_right ((le_max_left a 0).trans (le_add_of_nonneg_right zero_le_one))
        (Real.rpow_nonneg (Real.logb_nonneg (by norm_num) h1) _)
    _ = C * Real.log n ^ (5 / 4 : ℝ) := by
      rw [Real.logb, Real.div_rpow hlog h₂.le]; dsimp [C]; ring
    _ < _ := by linarith

/-- A single exceptional large length that yields a stretch estimate rules
out infinitely many exceptional lengths. This is the quantifier step on page 14. -/
theorem eventually_large_of_stretch {s : ℕ → ℝ} {a : ℝ}
    (stretch : (∃ᶠ n : ℕ in atTop, s n < 2 ^ (a * (Real.logb 2 n) ^ (5 / 4 : ℝ))) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n : ℝ) ^ ε) ≤ s n) :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (a * (Real.logb 2 n) ^ (5 / 4 : ℝ)) ≤ s n := by
  by_contra h
  have hbad : ∃ᶠ n : ℕ in atTop, s n < 2 ^ (a * (Real.logb 2 n) ^ (5 / 4 : ℝ)) := by
    simpa only [Filter.Frequently, not_lt] using h
  obtain ⟨ε, hε, hstretch⟩ := stretch hbad
  apply h
  filter_upwards [hstretch, log_rate_lt_power hε a] with n hs hn
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hn.le).trans hs

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingSplitRate
section
/-!
# Size of a balanced cut after homogeneous projection

The first homogeneous extraction in §4.3 uses at most `2 (n+1)² s` gates. Selecting
the set-multilinear coefficients gives cut width at most `ℓ(ℓq+2(n+1)²s+1)`. The
polynomial overhead is absorbed in the difference between the exponents in (4.2) and
(4.3). Reserving one input position for each of the `ℓq` one-hot bits ensures that
both `ℓ` and `q` are at most `n` when they are positive.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open Filter

/-- Explicit number of labels sufficient for one rank wire after taking degree `n`
and projecting to a form with `ℓ` parties and `q` alternatives per party. -/
def splitWidth (n ℓ q s : ℕ) : ℕ := ℓ * (ℓ * q + 2 * (n+1)^2 * s + 1)

private theorem splitWidth_le {n ℓ q s : ℕ} {B : ℝ} (hn : 4 ≤ n) (hℓ : ℓ ≤ n) (hq : q ≤ n)
    (hs : s ≤ B) (hB : 1 ≤ B) : (splitWidth n ℓ q s : ℝ) ≤ (n : ℝ)^5 * B := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hℓ' : (ℓ : ℝ) ≤ n := by exact_mod_cast hℓ
  have hq' : (q : ℝ) ≤ n := by exact_mod_cast hq
  have hsq : ((n : ℝ)+1)^2 ≤ ((n : ℝ)*2)^2 := by gcongr; linarith
  have hsmall : 1 ≤ (n : ℝ)^2 * B := one_le_mul_of_one_le_of_one_le (by nlinarith) hB
  have hwidth : (ℓ : ℝ) * q ≤ (n : ℝ)^2 * B :=
    (mul_le_mul hℓ' hq' (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans
      (by rw [← sq]; exact le_mul_of_one_le_right (sq_nonneg _) hB)
  have hcomponent : 2 * ((n : ℝ)+1)^2 * s ≤ 8 * (n : ℝ)^2 * B := by
    calc
      _ ≤ 2 * ((n : ℝ)*2)^2 * B := by gcongr
      _ = _ := by ring
  rw [splitWidth]
  push_cast
  calc
    _ ≤ (n : ℝ) * (10 * ((n : ℝ)^2 * B)) := by
      apply mul_le_mul hℓ' _ (by positivity) (Nat.cast_nonneg _)
      linarith
    _ ≤ (n : ℝ) * ((n : ℝ)^2 * ((n : ℝ)^2 * B)) := by
      gcongr
      nlinarith
    _ = _ := by ring

private theorem log_overhead {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (h₁ : 0 < c₁) :
    ∀ᶠ n : ℕ in atTop, 500 * Real.logb 2 n ≤
      width c₁ n * Real.sqrt (directions c₀ (width c₁ n)) := by
  let A := Real.sqrt (c₀ / 2) * (c₁ / 2) ^ (5 / 4 : ℝ)
  have hA : 0 < A := by dsimp [A]; positivity
  have hl : Tendsto (fun n : ℕ => Real.logb 2 n) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hpow := (tendsto_rpow_atTop (show (0 : ℝ) < 1/4 by norm_num)).comp hl
  filter_upwards [width_sqrt_directions h₀ h₁, hl.eventually_gt_atTop 0,
    hpow.eventually_ge_atTop (500 / A)] with n hw hlpos hp
  let x := Real.logb 2 n
  have hfactor : 500 ≤ A * x ^ (1/4 : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hA).mp hp
  calc
    500 * x ≤ (A * x ^ (1/4 : ℝ)) * x := mul_le_mul_of_nonneg_right hfactor hlpos.le
    _ = A * x ^ (5/4 : ℝ) := by
      rw [show (5/4 : ℝ) = 1/4 + 1 by norm_num, Real.rpow_add hlpos, Real.rpow_one, mul_assoc]
    _ ≤ _ := hw.1

/-- With `c₂ = 1/100` in (4.2), the common rank width is bounded by
`2 ^ (0.02 m √D)` for all sufficiently large lengths, simultaneously for every side. -/
theorem eventually_splitWidth_le {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (h₁ : 0 < c₁) :
    ∀ᶠ n : ℕ in atTop, ∀ ℓ q s : ℕ, ℓ ≤ n → q ≤ n →
      let W := (width c₁ n : ℝ) * Real.sqrt (directions c₀ (width c₁ n))
      (s : ℝ) ≤ (2 : ℝ) ^ (W/100) → (splitWidth n ℓ q s : ℝ) ≤ (2 : ℝ) ^ (W/50) := by
  filter_upwards [log_overhead h₀ h₁, eventually_ge_atTop (4 : ℕ)] with n hlog hn
  intro ℓ q s hℓ hq W hs
  have hB : (1 : ℝ) ≤ 2 ^ (W/100) := Real.one_le_rpow (by norm_num) (by dsimp [W]; positivity)
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx : (n : ℝ)^5 = (2 : ℝ)^(5 * Real.logb 2 n) := by
    rw [mul_comm (5 : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) hpos]
    norm_num
  calc
    _ ≤ (n : ℝ)^5 * 2 ^ (W/100) := splitWidth_le hn hℓ hq hs hB
    _ ≤ (2 : ℝ)^(W/100) * 2 ^ (W/100) := by
      rw [hx]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      dsimp [W]
      linarith only [hlog]
    _ = _ := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingFactorBudget
section
/-! # Polynomial resource bounds for the signed crossing queries

The finite mode checker is compiled with polynomial gate and witness bounds in
the cutoff and homogeneous-slice weight. Its wrapper translates the exposed
one-hot labels to occupation masks. A single polynomial in the wire alphabet
bounds every stage of the iterated crossing.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

/-- The label and padding logic around a local mode checker preserves a uniform polynomial
bound on both the number of private choices and the number of Boolean gates. -/
theorem factorChecker_budget {q H E W gates guesses size : ℕ} (hw : W ≤ 2*H)
    (hg : gates ≤ (E+H+W+2)^100) (hu : guesses ≤ (E+H+W+2)^100)
    (hs : size ≤ gates + (W+3*(E+H)+guesses)*(2*q+1) + 2*(2*W+3)) :
    guesses ≤ (q+H+E+2)^210 ∧ size ≤ (q+H+E+2)^210 := by
  let N := q+H+E+2
  have hN : 2 ≤ N := by dsimp [N]; omega
  have hbase : E+H+W+2 ≤ N^2 := by dsimp [N]; ring_nf; omega
  have h100 := Nat.pow_le_pow_left hbase 100
  rw [← pow_mul] at h100
  have a : gates ≤ N^200 := hg.trans h100
  have b : guesses ≤ N^200 := hu.trans h100
  have c : N ≤ N^200 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0<N by omega) (show 1≤200 by decide)
  have lead : W+3*(E+H)+guesses ≤ 6*N^200 := by dsimp [N] at c ⊢; dsimp [N] at b; omega
  have mul : 2*q+1 ≤ 2*N := by dsimp [N]; omega
  have tail : 2*(2*W+3) ≤ 8*N := by dsimp [N]; omega
  have top : N^200 ≤ N^201 := Nat.pow_le_pow_right (by omega) (by decide)
  have absorb : 21 ≤ N^9 := (show 21 ≤ 2^9 by decide).trans (Nat.pow_le_pow_left hN 9)
  refine ⟨b.trans (Nat.pow_le_pow_right (by omega) (by decide : 200 ≤ 210)), ?_⟩
  change size ≤ N^210
  calc
    _ ≤ gates + (W+3*(E+H)+guesses)*(2*q+1) + 2*(2*W+3) := hs
    _ ≤ N^200 + (6*N^200)*(2*N) + 8*N := by gcongr
    _ ≤ 21*N^201 := by
      have hN' := c.trans top
      have prod : (6*N^200)*(2*N) = 12*N^201 := by
        rw [pow_succ N 200]
        change (6*N^200)*(2*N) = (6*2)*(N^200*N)
        exact mul_mul_mul_comm 6 (N^200) 2 N
      rw [prod]
      omega
    _ ≤ N^9 * N^201 := Nat.mul_le_mul_right _ absorb
    _ = N^210 := (pow_add N 9 201).symm

/-- At any of the `D ≤ m` crossing stages, `q + H + E + 2` is at most `(q+2)^2`.
Consequently a bound from the local checker applies with the same polynomial in `q`
to every stage, every orientation, and both sides. -/
theorem factorChecker_stage_budget {q H E D m s : ℕ}
    (hD : D ≤ m) (hm : m ≤ q) (hH : 2*H ≤ q) (hE : E ≤ D*H)
    (h : s ≤ (q+H+E+2)^210) : s ≤ (q+2)^420 := by
  have hE' : E ≤ q^2 := by
    rw [pow_two]
    exact hE.trans (Nat.mul_le_mul (hD.trans hm) (by omega))
  have hb : q+H+E+2 ≤ (q+2)^2 := by ring_nf; omega
  calc
    _ ≤ (q+H+E+2)^210 := h
    _ ≤ ((q+2)^2)^210 := Nat.pow_le_pow_left hb 210
    _ = (q+2)^(2*210) := (pow_mul (q+2) 2 210).symm
    _ = (q+2)^420 := congrArg (fun t : ℕ => (q+2)^t) (by decide : 2*210=420)

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DecisionDeformationCuts
section
/-! # Cutting out an isolated point with one equation per dimension

In the coordinate ring of an affine variety over an extension of an infinite
field, the linear combinations may be chosen over the smaller field. At each
cut we avoid all positive-dimensional components through the given point.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Decision

open scoped BigOperators

variable {K R O : Type*} [Field K] [Infinite K] [CommRing R] [Algebra K R]
  [IsNoetherianRing R] [Fintype O]

/-- Evaluate a ground-field linear combination of the equations in the coordinate ring. -/
def cutCombination (H : O → R) (a : O → K) : R := ∑ j, a j • H j

private theorem combination_avoids (H : O → R) {J m : Ideal R}
    (isolated : m ∈ (Ideal.span (Set.range H)).minimalPrimes) :
    ∃ a : O → K, ∀ P ∈ J.minimalPrimes, P < m → cutCombination H a ∉ P := by
  classical
  let bad := {P : Ideal R | P ∈ J.minimalPrimes ∧ P < m}
  have : Finite bad := ((Ideal.finite_minimalPrimes_of_isNoetherianRing R J).subset
    fun _ h => h.1 : bad.Finite).to_subtype
  let forbidden (P : bad) : Submodule K (O → K) :=
    { carrier := {a | cutCombination H a ∈ P.val}
      zero_mem' := by simp [cutCombination]
      add_mem' := by
        intro a b ha hb
        change cutCombination H (a + b) ∈ P.val
        simpa [cutCombination, add_smul, Finset.sum_add_distrib] using P.val.add_mem ha hb
      smul_mem' := by
        intro c a ha
        change cutCombination H (c • a) ∈ P.val
        rw [show cutCombination H (c • a) = c • cutCombination H a by
          simp [cutCombination, Finset.smul_sum, mul_smul]]
        exact P.val.smul_of_tower_mem c ha }
  have proper (P : bad) : forbidden P ≠ ⊤ := by
    intro e
    have le : Ideal.span (Set.range H) ≤ P.val := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      let δ : O → K := Pi.single (M := fun _ : O => K) j (1 : K)
      have hδ : δ ∈ forbidden P := e ▸ Submodule.mem_top
      change cutCombination H δ ∈ P.val at hδ
      simpa [cutCombination, δ, Pi.single_apply, ite_smul] using hδ
    exact P.property.2.not_ge (isolated.2 ⟨P.property.1.isPrime, le⟩ P.property.2.le)
  obtain ⟨a, ha⟩ := Submodule.exists_forall_notMem_of_forall_ne_top forbidden proper
  exact ⟨a, fun P hP hlt => ha ⟨P, hP, hlt⟩⟩

private theorem cut_height_induction (H : O → R) {m : Ideal R}
    (isolated : m ∈ (Ideal.span (Set.range H)).minimalPrimes) (k : ℕ) :
    ∃ a : Fin k → O → K, let J := Ideal.span (Set.range (fun i => cutCombination H (a i)))
      J ≤ m ∧ ∀ P ∈ J.minimalPrimes, P < m → (k : ℕ∞) ≤ P.height := by
  classical
  induction k with
  | zero =>
    exact ⟨Fin.elim0, Ideal.span_le.mpr (by rintro _ ⟨i, _⟩; exact Fin.elim0 i),
      fun _ _ _ => zero_le⟩
  | succ k ih =>
    obtain ⟨a, hJ, hheight⟩ := ih
    let J := Ideal.span (Set.range (fun i => cutCombination H (a i)))
    obtain ⟨c, hc⟩ := combination_avoids (K := K) (J := J) H isolated
    let a' : Fin (k+1) → O → K := Fin.cons (α := fun _ => O → K) c a
    let J' := Ideal.span (Set.range (fun i => cutCombination H (a' i)))
    have hJJ : J ≤ J' := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Ideal.subset_span ⟨i.succ, by simp [a']⟩
    have hcJ : cutCombination H c ∈ J' := Ideal.subset_span ⟨0, by simp [a']⟩
    refine ⟨a', ?_, ?_⟩
    · apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact m.sum_mem fun j _ => m.smul_of_tower_mem _ (isolated.le (Ideal.subset_span ⟨j, rfl⟩))
    · intro P hP hPm
      have : P.IsPrime := hP.isPrime
      obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le (hJJ.trans hP.le)
      have : Q.IsPrime := hQ.isPrime
      have hQm := hQP.trans_lt hPm
      have hlt : Q < P := lt_of_le_of_ne hQP fun e => hc Q hQ hQm (e ▸ hP.le hcJ)
      simpa only [Nat.cast_succ] using (add_le_add_left (hheight Q hQ hQm) 1).trans
        (Ideal.height_add_one_le_of_lt_of_isPrime hlt)

/-- A point isolated by a system remains isolated by precisely `d` linear
combinations of that system when its maximal ideal has height `d`. The
coefficients are in the ground field even if the equations are over an extension. -/
theorem isolate_by_linear_combinations (H : O → R) (m : Ideal R) {d : ℕ}
    (height : m.height = d) (isolated : m ∈ (Ideal.span (Set.range H)).minimalPrimes) :
    ∃ a : Fin d → O → K,
      m ∈ (Ideal.span (Set.range (fun i => cutCombination H (a i)))).minimalPrimes := by
  obtain ⟨a, hle, hheight⟩ := cut_height_induction (K := K) H isolated d
  have : m.IsPrime := isolated.isPrime
  obtain ⟨P, hP, hPm⟩ := Ideal.exists_minimalPrimes_le hle
  have : P.IsPrime := hP.isPrime
  have he : P = m := by
    by_contra hne
    have hlt := lt_of_le_of_ne hPm hne
    have low := hheight P hP hlt
    have high := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    have contra : (d : ℕ∞) + 1 ≤ d := (add_le_add_left low 1).trans (height ▸ high)
    exact (by exact_mod_cast Nat.not_succ_le_self d : ¬ (d : ℕ∞) + 1 ≤ d) contra
  exact ⟨a, he ▸ hP⟩

end Decision

end BorderVNP
end Computability
end OAI
end
