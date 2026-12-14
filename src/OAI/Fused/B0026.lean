-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Group.Action
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Finset.Sort

-- SOURCE OAI.Computability.BorderVNP.ShortenEpochConcentration
section
/-!
# Concentration of independent pack motions

In §6 a single motion moves a whole pack, so bins inside a pack may be perfectly
correlated. Independence is needed only across packs. Here the distribution of
each motion is any finite distribution, including the finite frame list followed
by a uniform deck translation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open scoped BigOperators

variable {I M B : Type*} [Fintype I] [Fintype M] [Fintype B]

/-- The mean count in one bin of one pack. -/
noncomputable def motionMean (p : I → M → ℝ) (x : I → M → B → ℝ) (i : I) (b : B) : ℝ :=
  ∑ m, p i m * x i m b

/-- The squared Euclidean norm of a bin array. -/
noncomputable def binEnergy (x : B → ℝ) : ℝ := ∑ b, (x b) ^ 2

private theorem product_moment [DecidableEq I] (p f : I → M → ℝ) :
    (∑ ω : I → M, (∏ i, p i (ω i)) * ∏ i, f i (ω i)) =
      ∏ i, ∑ m, p i m * f i m := by
  simp only [← Finset.prod_mul_distrib, Fintype.prod_sum]

/-- The expectation of a function of one coordinate in the finite product law is its marginal mean. -/
theorem single_moment [DecidableEq I] (p : I → M → ℝ) (hp : ∀ i, ∑ m, p i m = 1)
    (i : I) (f : M → ℝ) :
    (∑ ω : I → M, (∏ k, p k (ω k)) * f (ω i)) = ∑ m, p i m * f m := by
  have h (j : I) : (∑ m, p j m * (if j = i then f m else 1)) =
      if j = i then ∑ m, p j m * f m else 1 := by
    by_cases he : j = i <;> simp [he, hp]
  simpa only [Fintype.prod_ite_eq', h] using
    product_moment p (fun j m => if j = i then f m else 1)

private theorem mixed_moment [DecidableEq I] (p : I → M → ℝ)
    {i j : I} (hij : i ≠ j) (f g : M → ℝ) (hf : ∑ m, p i m * f m = 0) :
    (∑ ω : I → M, (∏ k, p k (ω k)) * (f (ω i) * g (ω j))) = 0 := by
  have h := product_moment p (fun k m =>
    (if k = i then f m else 1) * (if k = j then g m else 1))
  simp only [Finset.prod_mul_distrib, Fintype.prod_ite_eq'] at h
  rw [h]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [hij] using hf)

/-- Under the product distribution, the squared deviations of independent
centered pack counts add exactly, even if the bins within each pack are correlated. -/
theorem independent_bin_variance [DecidableEq I] (p : I → M → ℝ)
    (hp : ∀ i, ∑ m, p i m = 1) (z : I → M → B → ℝ)
    (hz : ∀ i b, ∑ m, p i m * z i m b = 0) :
    (∑ ω : I → M, (∏ i, p i (ω i)) * binEnergy (fun b => ∑ i, z i (ω i) b)) =
      ∑ i, ∑ m, p i m * binEnergy (z i m) := by
  have point (b : B) :
      (∑ ω : I → M, (∏ i, p i (ω i)) * (∑ i, z i (ω i) b) ^ 2) =
        ∑ i, ∑ m, p i m * (z i m b) ^ 2 := by
    simp_rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single i]
    · exact single_moment p hp i (fun m => z i m b * z i m b)
    · intro j _ hji
      exact mixed_moment p (Ne.symm hji) _ (fun m => z j m b) (hz i b)
    · simp
  simp_rw [binEnergy, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [point]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem weighted_energy_center (p : M → ℝ) (hp : ∑ m, p m = 1)
    (x : M → B → ℝ) :
    (∑ m, p m * binEnergy (fun b => x m b - ∑ a, p a * x a b)) =
      (∑ m, p m * binEnergy (x m)) - binEnergy (fun b => ∑ a, p a * x a b) := by
  simp_rw [binEnergy, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun m b => p m * (x m b)^2), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  let u := ∑ a, p a * x a b
  change (∑ m, p m * (x m b - u)^2) = (∑ m, p m * (x m b)^2) - u^2
  calc
    _ = ∑ m, (p m * (x m b)^2 - (p m * x m b) * (2 * u) + p m * u^2) :=
      Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
                    ← Finset.sum_mul, hp]; change _ - u * (2 * u) + 1 * u^2 = _; ring

/-- A positive-weight sample attains at most the mean of any observable on the finite law. -/
theorem exists_le_weighted (p f : M → ℝ) (hp : ∀ m, 0 ≤ p m)
    (h1 : ∑ m, p m = 1) :
    ∃ m, 0 < p m ∧ f m ≤ ∑ a, p a * f a := by
  have hpos : 0 < ∑ m, p m := by rw [h1]; norm_num
  obtain ⟨k, hk, hkpos⟩ := (Finset.sum_pos_iff_of_nonneg (fun m _ => hp m)).mp hpos
  by_contra! hn
  let v := ∑ a, p a * f a
  have hlt : (∑ a, p a * v) < ∑ a, p a * f a :=
    Finset.sum_lt_sum (fun a _ => by
      by_cases h : p a = 0
      · simp [h]
      · exact mul_le_mul_of_nonneg_left (hn a (lt_of_le_of_ne (hp a) (Ne.symm h))).le (hp a))
      ⟨k, hk, mul_lt_mul_of_pos_left (hn k hkpos) hkpos⟩
  rw [← Finset.sum_mul, h1, one_mul] at hlt
  exact lt_irrefl v hlt

/-- Conditional-expectation step used to find the motions on p. 21. Given the
sum `prior` of previously selected centered arrays, a supported motion for the
next pack incurs at most its unconditional squared-deviation budget. -/
theorem choose_next_motion (p : M → ℝ) (hp : ∀ m, 0 ≤ p m) (hp1 : ∑ m, p m = 1)
    (prior : B → ℝ) (z : M → B → ℝ) (hz : ∀ b, ∑ m, p m * z m b = 0) :
    ∃ m, 0 < p m ∧ binEnergy (fun b => prior b + z m b) ≤
      binEnergy prior + ∑ a, p a * binEnergy (z a) := by
  have h (b : B) : (∑ m, p m * (prior b + z m b)^2) =
      (prior b)^2 + ∑ m, p m * (z m b)^2 := calc
    _ = ∑ m, (p m * (prior b)^2 + (p m * z m b) * (2 * prior b) + p m * (z m b)^2) :=
      Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
                    ← Finset.sum_mul, hp1, hz]; ring
  obtain ⟨m, hm, hv⟩ := exists_le_weighted p (fun m => binEnergy (fun b => prior b + z m b)) hp hp1
  refine ⟨m, hm, hv.trans_eq ?_⟩
  simp_rw [binEnergy, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun b m => p m * (z m b)^2)]

/-- Equation (6.2). A single joint placement controls all bin errors together.
Here `tiles` is the number of output tiles and `radius` is the uniform bound
on the tile-normalized norm of one moved pack (the manuscript's `C Xmax`). -/
theorem exists_concentrated_motions [Nonempty I]
    (p : I → M → ℝ) (hp : ∀ i m, 0 ≤ p i m) (hp1 : ∀ i, ∑ m, p i m = 1)
    (x : I → M → B → ℝ) {tiles radius : ℝ} (ht : 0 ≤ tiles) (hr : 0 ≤ radius)
    (hbound : ∀ i m, tiles * binEnergy (x i m) ≤ radius ^ 2) :
    ∃ ω : I → M, Real.sqrt tiles *
        Real.sqrt (binEnergy (fun b =>
          (∑ i, x i (ω i) b) / Fintype.card I -
          (∑ i, motionMean p x i b) / Fintype.card I)) ≤ radius / Real.sqrt (Fintype.card I) := by
  classical
  let k : ℝ := Fintype.card I
  have hk : 0 < k := by
    dsimp [k]
    exact_mod_cast (Fintype.card_pos (α := I))
  let z := fun i m b => x i m b - motionMean p x i b
  have hz i b : ∑ m, p i m * z i m b = 0 := by
    simp [z, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, motionMean]
  let w := fun ω : I → M => ∏ i, p i (ω i)
  have hw : ∑ ω, w ω = 1 := by simp [w, ← Fintype.prod_sum, hp1]
  obtain ⟨ω, _, hω⟩ := exists_le_weighted w (fun ω => binEnergy (fun b => ∑ i, z i (ω i) b))
    (fun _ => Finset.prod_nonneg fun _ _ => hp _ _) hw
  change binEnergy _ ≤ ∑ ω : I → M, (∏ i, p i (ω i)) * binEnergy _ at hω
  rw [independent_bin_variance p hp1 z hz] at hω
  have hi (i : I) : tiles * (∑ m, p i m * binEnergy (z i m)) ≤ radius^2 := by
    have hc : (∑ m, p i m * binEnergy (z i m)) ≤ ∑ m, p i m * binEnergy (x i m) := by
      rw [show (∑ m, p i m * binEnergy (z i m)) = _ from
        weighted_energy_center (p i) (hp1 i) (x i)]
      exact sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    calc
      _ ≤ tiles * (∑ m, p i m * binEnergy (x i m)) := mul_le_mul_of_nonneg_left hc ht
      _ = ∑ m, p i m * (tiles * binEnergy (x i m)) := by simp only [Finset.mul_sum, mul_left_comm]
      _ ≤ ∑ m, p i m * radius ^ 2 :=
        Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hbound i m) (hp i m)
      _ = radius ^ 2 := by rw [← Finset.sum_mul, hp1, one_mul]
  let e := binEnergy (fun b => ∑ i, z i (ω i) b)
  have he : tiles * e ≤ k * radius ^ 2 := calc
    _ ≤ tiles * (∑ i, ∑ m, p i m * binEnergy (z i m)) := mul_le_mul_of_nonneg_left hω ht
    _ = _ := Finset.mul_sum ..
    _ ≤ ∑ _i : I, radius ^ 2 := Finset.sum_le_sum fun i _ => hi i
    _ = _ := by simp [k]
  refine ⟨ω, ?_⟩
  have hn : binEnergy (fun b => (∑ i, x i (ω i) b) / k - (∑ i, motionMean p x i b) / k) =
      e / k ^ 2 := by
    unfold e binEnergy
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro b _
    dsimp [z]
    rw [← sub_div, div_pow, Finset.sum_sub_distrib]
  have he0 : 0 ≤ e := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hn, Real.sqrt_div he0, Real.sqrt_sq hk.le,
    ← mul_div_assoc, ← Real.sqrt_mul ht, div_le_div_iff₀ hk (Real.sqrt_pos.2 hk)]
  have hroot := Real.sqrt_le_sqrt he
  rw [Real.sqrt_mul hk.le, Real.sqrt_sq hr] at hroot
  calc
    _ ≤ (Real.sqrt k * radius) * Real.sqrt k := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg _)
    _ = radius * k := by rw [mul_comm (Real.sqrt k) radius, mul_assoc, Real.mul_self_sqrt hk.le]

/-- Distributing tile counts to bins with at most `degree` predecessor tiles
in each bin increases the squared norm by at most that factor. An input tile
may distribute its bits across several output bins. -/
theorem binEnergy_of_local_placement {A : Type*} [Fintype A] (source : A → ℝ)
    (neighbors : B → Finset A) (flow : A → B → ℝ) {degree : ℝ}
    (hdeg : ∀ b, ((neighbors b).card : ℝ) ≤ degree) (hd : 0 ≤ degree)
    (hf : ∀ a b, 0 ≤ flow a b) (hm : ∀ a, ∑ b, flow a b ≤ source a) :
    binEnergy (fun b => ∑ a ∈ neighbors b, flow a b) ≤ degree * binEnergy source := by
  classical
  have hb (b : B) : (∑ a ∈ neighbors b, flow a b)^2 ≤ degree * (∑ a, (flow a b)^2) := calc
    _ ≤ ((neighbors b).card : ℝ) * (∑ a ∈ neighbors b, (flow a b)^2) :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ degree * (∑ a, (flow a b)^2) :=
      mul_le_mul (hdeg b) (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => sq_nonneg _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _) hd
  have ha (a : A) : (∑ b, (flow a b)^2) ≤ (source a)^2 :=
    (Finset.sum_sq_le_sq_sum_of_nonneg (fun b _ => hf a b)).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg (fun b _ => hf a b)) (hm a) 2)
  calc
    _ ≤ ∑ b, degree * (∑ a, (flow a b)^2) := Finset.sum_le_sum fun b _ => hb b
    _ = degree * (∑ a, ∑ b, (flow a b)^2) := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ha a) hd

/-- A mean count array with uniformly bounded mass per tile has normalized
Euclidean norm at most its total mass bound. -/
theorem uniform_tile_mean_norm {T : Type*} [Fintype T] [Nonempty T]
    (g : T × B → ℝ) (hg : ∀ t b, 0 ≤ g (t, b)) {mass : ℝ} (hm : 0 ≤ mass)
    (hu : ∀ t, ∑ b, g (t,b) ≤ mass / Fintype.card T) :
    Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy g) ≤ mass := by
  let k : ℝ := Fintype.card T
  have hk : 0 < k := by dsimp [k]; exact_mod_cast (Fintype.card_pos (α := T))
  have hb t : ∑ b, (g (t,b))^2 ≤ (mass / k)^2 :=
    (Finset.sum_sq_le_sq_sum_of_nonneg fun b _ => hg t b).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg fun b _ => hg t b) (hu t) 2)
  have he : binEnergy g ≤ k * (mass / k)^2 := calc
    _ = ∑ t, ∑ b, (g (t,b))^2 := Fintype.sum_prod_type _
    _ ≤ ∑ _ : T, (mass / k)^2 := Finset.sum_le_sum fun t _ => hb t
    _ = _ := by simp [k]
  rw [← Real.sqrt_mul hk.le, Real.sqrt_le_iff]
  refine ⟨hm, (mul_le_mul_of_nonneg_left he hk.le).trans_eq ?_⟩
  field_simp

/-- Cauchy–Schwarz turns the tile-normalized Euclidean estimate into a bound
on the total absolute error, with a constant depending only on the number of
relative addresses per tile. -/
theorem tile_l1_le {T : Type*} [Fintype T] (x : T × B → ℝ) :
    (∑ a, |x a|) ≤ Real.sqrt (Fintype.card B) *
      (Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy x)) := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => |x a|)
  rw [Finset.card_univ, Fintype.card_prod, Nat.cast_mul] at h
  simp only [sq_abs] at h
  have hs := Real.le_sqrt_of_sq_le h
  simpa only [binEnergy, Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
    Real.sqrt_mul (Nat.cast_nonneg _), mul_assoc, mul_left_comm] using hs

end Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochLocality
section
/-!
# Locality and rounding bounds for a shortening epoch

A moved tile has only boundedly many possible destination neighbors, and each
destination has only boundedly many source neighbors. The first estimate
below bounds the change in the spatial concentration of the wire counts
under such a move. The second controls rounding back to tile sites, when a
positive-length segment crosses a tile boundary with probability at most
a fixed constant times its length. Neither estimate requires independence
between the segments of a pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Finset

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Squared concentration of local counts after a move with bounded numbers
of source neighbors and destination neighbors. -/
theorem sum_sq_locality [DecidableEq α] (sources : β → Finset α) (old : α → ℝ) (new : β → ℝ)
    (fanIn fanOut : ℕ) (hnew : ∀ b, 0 ≤ new b)
    (hload : ∀ b, new b ≤ ∑ a ∈ sources b, old a)
    (hIn : ∀ b, (sources b).card ≤ fanIn)
    (hOut : ∀ a, (univ.filter fun b => a ∈ sources b).card ≤ fanOut) :
    ∑ b, new b ^ 2 ≤ (fanIn : ℝ) * fanOut * ∑ a, old a ^ 2 := by
  classical
  have hlocal (b : β) :
      new b ^ 2 ≤ (fanIn : ℝ) * ∑ a ∈ sources b, old a ^ 2 := by
    calc
      _ ≤ (∑ a ∈ sources b, old a) ^ 2 := by
        apply pow_le_pow_left₀ (hnew b) (hload b)
      _ ≤ ((sources b).card : ℝ) * ∑ a ∈ sources b, old a ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hIn b)
        (sum_nonneg fun a _ => sq_nonneg (old a))
  have hsum :
      (∑ b, ∑ a ∈ sources b, old a ^ 2) ≤ (fanOut : ℝ) * ∑ a, old a ^ 2 := by
    calc
      _ = ∑ b, ∑ a, if a ∈ sources b then old a ^ 2 else 0 := by
        simp_rw [← sum_filter]
        simp
      _ = ∑ a, ∑ b, if a ∈ sources b then old a ^ 2 else 0 := sum_comm
      _ ≤ ∑ a, (fanOut : ℝ) * old a ^ 2 := by
        apply sum_le_sum
        intro a _
        rw [← sum_filter]
        simpa using mul_le_mul_of_nonneg_right
          (show ((univ.filter fun b => a ∈ sources b).card : ℝ) ≤ fanOut
            by exact_mod_cast hOut a) (sq_nonneg (old a))
      _ = _ := (mul_sum _ _ _).symm
  calc
    _ ≤ ∑ b, (fanIn : ℝ) * ∑ a ∈ sources b, old a ^ 2 :=
      sum_le_sum fun b _ => hlocal b
    _ = (fanIn : ℝ) * ∑ b, ∑ a ∈ sources b, old a ^ 2 := (mul_sum _ _ _).symm
    _ ≤ _ := by rw [mul_assoc]; gcongr

/-- Some global motion leaves at most the expected upper bound on the total
nonlocal bits. The widths count multiplicities of the original segments. -/
theorem exists_site_rounding (prob : α → ℝ) (width length : β → ℝ)
    (separate : α → β → Bool) (C : ℝ) (hp : ∀ u, 0 ≤ prob u)
    (ht : ∑ u, prob u = 1) (hw : ∀ b, 0 ≤ width b)
    (hcross : ∀ b, (∑ u, if separate u b then prob u else 0) ≤ C * length b) :
    ∃ u, (∑ b, if separate u b then width b else 0) ≤ C * ∑ b, width b * length b := by
  classical
  let crossing (u : α) := ∑ b, if separate u b then width b else 0
  have hexp : ∑ u, prob u * crossing u ≤ C * ∑ b, width b * length b := by
    calc
      _ = ∑ b, width b * ∑ u, if separate u b then prob u else 0 := by
        unfold crossing
        simp_rw [mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro b _
        apply sum_congr rfl
        intro u _
        cases separate u b <;> simp [mul_comm]
      _ ≤ ∑ b, width b * (C * length b) := by
        exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hcross b) (hw b)
      _ = _ := by simp_rw [mul_left_comm (width _) C, mul_sum]
  by_contra! h
  obtain ⟨u, hu⟩ : ∃ u, 0 < prob u := by
    by_contra! hzero
    have : ∑ u, prob u ≤ 0 := sum_nonpos fun i _ => hzero i
    linarith
  have hstrict : ∑ u, prob u * (C * ∑ b, width b * length b) < ∑ u, prob u * crossing u :=
    sum_lt_sum (fun v _ => mul_le_mul_of_nonneg_left (h v).le (hp v))
      ⟨u, mem_univ u, mul_lt_mul_of_pos_left (h u) hu⟩
  rw [← sum_mul, ht, one_mul] at hstrict
  linarith

end Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochBins
section
/-!
# Finite bins for moving and matching

A compact set of positions and directions admits arbitrarily fine finite
bins with null boundaries. Taking all finite-group translates of the
membership tests makes the bins equivariant, including at boundary ties.
The expected counts for any invariant ideal law are consequently constant
along the permuted bin addresses used in Lemma 6.1.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Metric MeasureTheory Set

variable {G X : Type*} [Group G] [Fintype G] [PseudoMetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- A finite bin code carrying the action on the addresses of directions. -/
structure DirectionBins (G X : Type*) [Group G] [MulAction G X] where
  /-- Type of addresses, including empty bins. -/
  Address : Type
  finiteAddress : Fintype Address
  /-- Public address of a point, with a single outcome even on seams. -/
  code : X → Address
  /-- Action of a signed factor permutation on bin addresses. -/
  perm : G → Equiv.Perm Address
  equivariant : ∀ g x, code (g • x) = perm g (code x)

attribute [instance] DirectionBins.finiteAddress

private theorem null_frontier_finInter {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (μ : Measure Y) {κ : Type*} (s : Finset κ) (A : κ → Set Y)
    (h : ∀ i ∈ s, μ (frontier (A i)) = 0) :
    μ (frontier (⋂ i ∈ s, A i)) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.set_biInter_insert]
    exact null_frontier_inter (h _ (Finset.mem_insert_self _ _))
      (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj)))

/-- Arbitrarily small measurable bins with null boundary, permuted exactly by
the finite group. Compactness is needed only on the set of configurations
that can occur, which permits using a closed lifted tile in the full host. -/
theorem exists_directionBins (μ : Measure X) [SFinite μ] [SMulInvariantMeasure G X μ]
    {S : Set X} (hS : IsCompact S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ bins : DirectionBins G X,
      (∀ a, MeasurableSet (bins.code ⁻¹' {a}) ∧ μ (frontier (bins.code ⁻¹' {a})) = 0) ∧
      ∀ x ∈ S, ∀ y, bins.code x = bins.code y → dist x y < δ := by
  classical
  have radius (x : X) : ∃ r ∈ Ioo (0 : ℝ) (δ / 2), μ (frontier (ball x r)) = 0 := by
    simpa using exists_null_frontier_thickening μ {x} (show 0 < δ/2 by positivity)
  choose r hr hnull using radius
  obtain ⟨s, hcover⟩ := hS.elim_finite_subcover (fun x => ball x (r x))
    (fun _ => isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x, mem_ball_self (hr x).1⟩)
  let n := s.card
  let centers : Fin n → X := fun i => ((Fintype.equivFin s).symm (Fin.cast (by simp [n]) i)).val
  have hc (x : X) (hx : x ∈ S) : ∃ i, x ∈ ball (centers i) (r (centers i)) := by
    obtain ⟨c, hcs, hxc⟩ := mem_iUnion₂.mp (hcover hx)
    let i := (Fintype.equivFin s) ⟨c, hcs⟩
    exact ⟨Fin.cast (by simp [n]) i, by simpa [centers, i] using hxc⟩
  let code (x : X) : (Fin (Fintype.card G) × Fin n → Bool) := fun ji =>
    decide ((Fintype.equivFin G).symm ji.1 • x ∈ ball (centers ji.2) (r (centers ji.2)))
  let right (g : G) := (Fintype.equivFin G).symm.trans ((Equiv.mulRight g).trans (Fintype.equivFin G))
  let perm (g : G) : Equiv.Perm (Fin (Fintype.card G) × Fin n → Bool) :=
    ((right g).prodCongr (Equiv.refl (Fin n))).symm.arrowCongr (Equiv.refl Bool)
  let bins : DirectionBins G X := {
    Address := Fin (Fintype.card G) × Fin n → Bool
    finiteAddress := inferInstance
    code := code
    perm := perm
    equivariant := by
      intro g x
      funext ji
      simp [code, perm, right, mul_smul] }
  refine ⟨bins, ?_, ?_⟩
  · intro a
    let test (ji : Fin (Fintype.card G) × Fin n) : Set X :=
      (((Fintype.equivFin G).symm ji.1 • ·) : X → X) ⁻¹' ball (centers ji.2) (r (centers ji.2))
    let atom (ji : Fin (Fintype.card G) × Fin n) := if a ji then test ji else (test ji)ᶜ
    have hset : bins.code ⁻¹' {a} = ⋂ ji, atom ji := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_iInter]
      change code x = a ↔ ∀ ji, x ∈ atom ji
      rw [funext_iff]
      apply forall_congr'
      intro ji
      cases hj : a ji <;> simp [atom, test, code, hj]
    rw [hset]
    have htest (ji : Fin (Fintype.card G) × Fin n) : MeasurableSet (test ji) :=
      measurableSet_ball.preimage (continuous_const_smul _).measurable
    have hatom (ji : Fin (Fintype.card G) × Fin n) : μ (frontier (atom ji)) = 0 := by
      have hpre : μ (frontier (test ji)) = 0 :=
        measure_mono_null ((continuous_const_smul _).frontier_preimage_subset _)
          (measure_preimage_smul_null (hnull (centers ji.2)) _)
      cases hj : a ji <;> simp [atom, hj, hpre, frontier_compl]
    constructor
    · exact MeasurableSet.iInter fun ji => by cases hj : a ji <;> simp [atom, hj, htest]
    · simpa using null_frontier_finInter μ Finset.univ atom (fun i _ => hatom i)
  · intro x hx y he
    obtain ⟨i, hi⟩ := hc x hx
    have he' := congrFun he ((Fintype.equivFin G) 1, i)
    change code x _ = code y _ at he'
    simp only [code, Equiv.symm_apply_apply, one_smul, decide_eq_decide] at he'
    have hy := he'.mp hi
    change dist x (centers i) < r (centers i) at hi
    change dist y (centers i) < r (centers i) at hy
    calc
      _ ≤ dist x (centers i) + dist (centers i) y := dist_triangle _ _ _
      _ < δ := by rw [dist_comm (centers i) y]; linarith only [hi, hy, (hr (centers i)).2]

omit [Fintype G] [PseudoMetricSpace X] [BorelSpace X] [ContinuousConstSMul G X] in
/-- Invariant ideal law gives invariant bin counts, even if different bins
have different sizes. -/
theorem DirectionBins.ideal_mass (bins : DirectionBins G X) (μ : Measure X)
    [SMulInvariantMeasure G X μ] (g : G) (b : bins.Address) :
    μ (bins.code ⁻¹' {bins.perm g b}) = μ (bins.code ⁻¹' {b}) := by
  rw [← measure_preimage_smul μ g]
  congr 1
  ext x
  change bins.code (g • x) = bins.perm g b ↔ bins.code x = b
  rw [bins.equivariant, Equiv.apply_eq_iff_eq]

end Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenRecurrence
section
/-!
# Iteration of the length and concentration estimates

In Lemma 6.1 every pack in round `j` represents `K^j` original packs. Equation (6.3)
averages the lengths of its children but uses the maximum of their concentrations.
The two coordinates therefore have to be bounded separately before combining them
in the final site cost.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Filter Topology
open scoped BigOperators

/-- The packs and charged quantities in a sequence of combining rounds. -/
structure Batch (K : ℕ) where
  /-- Packs in a round, including any alternative summands that occur there. -/
  Packs : ℕ → Type*
  /-- The `K` input packs combined at a node. -/
  child : ∀ {j}, Packs (j + 1) → Fin K → Packs j
  /-- Total charged length with bit multiplicity. -/
  length : ∀ {j}, Packs j → ℝ
  /-- Tile concentration of positive-length bits. -/
  concentration : ∀ {j}, Packs j → ℝ

/-- Equation (6.3) through round `b`, with `V` a common upper bound on the tile counts. -/
def Batch.Estimates {K : ℕ} (T : Batch K) (hK : 0 < K) (b : ℕ) (r C V : ℝ) : Prop :=
  ∀ j < b, ∀ p : T.Packs (j + 1),
    let average := (∑ i, T.length (T.child p i)) / K
    let maximum := Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
      (fun i => T.concentration (T.child p i))
    T.length p / K ≤ r * average + C * (Real.sqrt K)⁻¹ * maximum + C * V ∧
    T.concentration p / K ≤ C * (average + (Real.sqrt K)⁻¹ * maximum)

/-- Componentwise majorant for per-original-input length and concentration. -/
def envelope (r C t V w x : ℝ) : ℕ → ℝ × ℝ
  | 0 => (w, x)
  | n + 1 =>
    let y := envelope r C t V w x n
    (r * y.1 + C * t * y.2 + C * V, C * (y.1 + t * y.2))

/-- Applying (6.3) to arbitrary children preserves both envelope bounds, with the
unnormalized totals at round `j` multiplied by exactly `K^j`. -/
theorem Batch.le_envelope {K b : ℕ} (T : Batch K) {hK : 0 < K} {r C V w x : ℝ}
    (hr : 0 ≤ r) (hC : 0 ≤ C) (hV : 0 ≤ V) (hstep : T.Estimates hK b r C V)
    (hinput : ∀ p : T.Packs 0, T.length p ≤ w ∧ T.concentration p ≤ x) :
    ∀ j ≤ b, ∀ p : T.Packs j,
      let y := envelope r C (Real.sqrt K)⁻¹ V w x j
      T.length p ≤ (K : ℝ)^j * y.1 ∧ T.concentration p ≤ (K : ℝ)^j * y.2 := by
  have hk : 0 < (K : ℝ) := by exact_mod_cast hK
  have hk1 : 1 ≤ (K : ℝ) := by exact_mod_cast hK
  have ht : 0 ≤ (Real.sqrt K)⁻¹ := by positivity
  intro j
  induction j with
  | zero => simpa [envelope] using fun (_ : 0 ≤ b) => hinput
  | succ j ih =>
    intro hj p
    let y := envelope r C (Real.sqrt K)⁻¹ V w x j
    let S := (K : ℝ)^j
    have inputs (i : Fin K) := ih (by omega) (T.child p i)
    have havg : (∑ i, T.length (T.child p i)) / K ≤ S * y.1 := by
      apply (div_le_iff₀ hk).2
      calc
        _ ≤ ∑ _ : Fin K, S * y.1 := Finset.sum_le_sum fun i _ => (inputs i).1
        _ = _ := by simp [mul_comm]
    have hmax : Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
        (fun i => T.concentration (T.child p i)) ≤ S * y.2 :=
      Finset.sup'_le _ _ fun i _ => (inputs i).2
    have hround : C * V ≤ S * (C * V) := le_mul_of_one_le_left (mul_nonneg hC hV)
      (one_le_pow₀ hk1)
    obtain ⟨hw, hx⟩ := hstep j (by omega) p
    have hlen := hw.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left havg hr)
      (mul_le_mul_of_nonneg_left hmax (mul_nonneg hC ht))) hround)
    have hconc := hx.trans (mul_le_mul_of_nonneg_left
      (add_le_add havg (mul_le_mul_of_nonneg_left hmax ht)) hC)
    constructor
    · calc
        _ ≤ _ := (div_le_iff₀ hk).mp hlen
        _ = _ := by change _ = (K : ℝ)^(j+1) * (r * y.1 + C * (Real.sqrt K)⁻¹ * y.2 + C * V)
                    dsimp [S]; ring
    · calc
        _ ≤ _ := (div_le_iff₀ hk).mp hconc
        _ = _ := by change _ = (K : ℝ)^(j+1) * (C * (y.1 + (Real.sqrt K)⁻¹ * y.2))
                    dsimp [S]; ring

private theorem envelope_linear (r C t V M w x : ℝ) (n : ℕ) :
    envelope r C t V (M * w) (M * x) n =
      (M * (envelope r C t 0 w x n).1 + V * (envelope r C t 1 0 0 n).1,
       M * (envelope r C t 0 w x n).2 + V * (envelope r C t 1 0 0 n).2) := by
  induction n with
  | zero => simp [envelope]
  | succ n ih => simp only [envelope, ih, Prod.mk.injEq]; constructor <;> ring

private theorem continuous_envelope (r C V w x : ℝ) (n : ℕ) :
    Continuous (fun t => envelope r C t V w x n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hf := ih.fst
    have hs := ih.snd
    change Continuous (fun t => (_, _))
    exact ((continuous_const.mul hf).add ((continuous_const.mul continuous_id).mul hs)
      |>.add continuous_const).prodMk (continuous_const.mul (hf.add (continuous_id.mul hs)))

private theorem envelope_zero_fst (r C w x : ℝ) (n : ℕ) :
    (envelope r C 0 0 w x n).1 = r^n * w := by
  induction n with
  | zero => simp [envelope]
  | succ n ih => simp [envelope, ih, pow_succ', mul_assoc]

private theorem envelope_zero_snd (r C w x : ℝ) (n : ℕ) :
    (envelope r C 0 0 w x (n+1)).2 = C * (r^n * w) := by
  simp [envelope, envelope_zero_fst]

/-- The normalized output site cost has coefficient at most `1/2` on the maximum
input cost. The number of steps is chosen before the pattern constants `C`,
`Cin` and `Cout`; the site weight is chosen before the sufficiently large
integer fan-in. Here `A` bounds nonlocal rounded bits by charged length and `L`
bounds initial length by nonlocal bits. -/
theorem exists_shortening_epoch {r L A : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hL : 0 ≤ L) (hA : 0 ≤ A) :
    ∃ b : ℕ, 0 < b ∧ ∀ C Cin Cout : ℝ, 0 ≤ C → 0 ≤ Cin → 0 ≤ Cout →
      ∃ weight : ℝ, 0 < weight ∧ ∃ E : ℝ, 0 < E ∧
        ∀ᶠ K : ℕ in atTop, ∃ hK : 0 < K, ∀ (T : Batch K) (M V : ℝ), 0 ≤ M → 0 ≤ V →
          T.Estimates hK b r C V →
          (∀ p : T.Packs 0, T.length p ≤ M * L ∧ T.concentration p ≤ M * (Cin / weight)) →
          ∀ p : T.Packs b,
            (A * T.length p + weight * Cout * T.concentration p) / (K : ℝ)^b ≤
              M / 2 + E * V := by
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul (A * L)
  have hsmall : ∀ᶠ b : ℕ in atTop, A * L * r^b < 1/8 :=
    (by simpa using hlim : Tendsto (fun b : ℕ => A * L * r^b) atTop (𝓝 0)).eventually
      (gt_mem_nhds (by norm_num))
  obtain ⟨b, hb⟩ := eventually_atTop.mp hsmall
  refine ⟨b+1, by omega, ?_⟩
  intro C Cin Cout hC _ hCout
  let D := Cout * (C * (r^b * L))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let weight := 1 / (8 * (D + 1))
  have hweight : 0 < weight := by dsimp [weight]; positivity
  have hweighted : weight * D < 1/8 := by
    dsimp [weight]; rw [one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  let cost := fun t V w x : ℝ =>
    A * (envelope r C t V w x (b+1)).1 + weight * Cout * (envelope r C t V w x (b+1)).2
  have cont (V w x : ℝ) : Continuous (fun t => cost t V w x) :=
    (continuous_const.mul (continuous_envelope _ _ _ _ _ _).fst).add
      (continuous_const.mul (continuous_envelope _ _ _ _ _ _).snd)
  have hcost : cost 0 0 L (Cin / weight) < 1/2 := by
    dsimp only [cost]
    rw [envelope_zero_fst, envelope_zero_snd]
    dsimp only [D] at hweighted
    linarith only [hb (b+1) (by omega), hweighted]
  let E := max 0 (cost 0 1 0 0) + 1
  have hE : 0 < E := by dsimp [E]; linarith [le_max_left 0 (cost 0 1 0 0)]
  have htiles : cost 0 1 0 0 < E := by dsimp [E]; linarith [le_max_right 0 (cost 0 1 0 0)]
  have ht : Tendsto (fun K : ℕ => (Real.sqrt K)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have eventual (V w x e : ℝ) (he : cost 0 V w x < e) :
      ∀ᶠ K : ℕ in atTop, cost (Real.sqrt K)⁻¹ V w x < e :=
    ((cont V w x).continuousAt.tendsto.comp ht).eventually (gt_mem_nhds he)
  refine ⟨weight, hweight, E, hE, ?_⟩
  filter_upwards [eventual 0 L (Cin / weight) _ hcost, eventual 1 0 0 E htiles,
    eventually_gt_atTop 0] with K hinputCoeff htileCoeff hK
  refine ⟨hK, ?_⟩
  intro T M V hM hV hstep hinput p
  have hk : 0 < (K : ℝ) := by exact_mod_cast hK
  obtain ⟨hw, hx⟩ := T.le_envelope hr hC hV hstep hinput _ le_rfl p
  have hbound := add_le_add (mul_le_mul_of_nonneg_left hw hA)
    (mul_le_mul_of_nonneg_left hx (mul_nonneg hweight.le hCout))
  apply (div_le_iff₀ (pow_pos hk _)).mpr
  apply hbound.trans
  rw [envelope_linear]
  calc
    _ = (M * cost (Real.sqrt K)⁻¹ 0 L (Cin / weight) + V * cost (Real.sqrt K)⁻¹ 1 0 0) *
        (K : ℝ)^(b+1) := by dsimp only [cost]; ring
    _ ≤ (M * (1/2) + V * E) * (K : ℝ)^(b+1) :=
      mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hinputCoeff.le hM)
        (mul_le_mul_of_nonneg_left htileCoeff.le hV)) (pow_nonneg hk.le _)
    _ = _ := by ring

end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenStageBounds
section
/-!
# Uniformizing the coefficients of the finitely many shortening stages

The contraction factor is fixed by the crossing before the number of
rounds is chosen. Each subsequent preparation may enlarge the other
coefficient in (6.3). Summing these nonnegative coefficients after the
rounds have been prepared gives a uniform constant before the fan-in
and starting cover depth are chosen.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Filter Topology Finset

/-- Equation (6.3) on each node, with a separate coefficient for each of
the finitely many prepared relative catalogs. -/
def Batch.StageBounds {k b : ℕ} (T : Batch k) (hk : 0 < k) (r V : ℝ)
    (C : Fin b → ℝ) : Prop :=
  ∀ i : Fin b, ∀ p : T.Packs (i.val + 1),
    let W := (∑ j, T.length (T.child p j)) / k
    let X := univ.sup' ⟨⟨0, hk⟩, mem_univ _⟩ fun j => T.concentration (T.child p j)
    T.length p / k ≤ r * W + C i * (Real.sqrt k)⁻¹ * X + C i * V ∧
    T.concentration p / k ≤ C i * (W + (Real.sqrt k)⁻¹ * X)

/-- Stage-by-stage estimates imply the hypothesis of the envelope iteration
uniformly over the children and all realized profile branches. -/
theorem Batch.estimates_of_stages {k b : ℕ} (T : Batch k) {hk : 0 < k} {r V : ℝ}
    (hV : 0 ≤ V) {C : Fin b → ℝ} (hC : ∀ i, 0 ≤ C i)
    (hpos : ∀ j < b, ∀ p : T.Packs j, 0 ≤ T.length p ∧ 0 ≤ T.concentration p)
    (hstep : T.StageBounds hk r V C) : T.Estimates hk b r (∑ i, C i) V := by
  intro j hj p
  let i : Fin b := ⟨j,hj⟩
  obtain ⟨hw,hx⟩ := hstep i p
  have hc : C i ≤ ∑ i, C i := single_le_sum (f := C) (fun i _ => hC i) (mem_univ _)
  have ht : 0 ≤ (Real.sqrt k)⁻¹ := by positivity
  have ha : 0 ≤ (∑ a, T.length (T.child p a)) / k :=
    div_nonneg (sum_nonneg fun a _ => (hpos _ hj _).1) (Nat.cast_nonneg _)
  let zero : Fin k := ⟨0,hk⟩
  have hm : 0 ≤ univ.sup' ⟨zero, mem_univ _⟩ fun a => T.concentration (T.child p a) :=
    ((hpos _ hj (T.child p zero)).2).trans (le_sup' (fun a => T.concentration (T.child p a)) (mem_univ zero))
  exact ⟨hw.trans (add_le_add (add_le_add_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc ht) hm) _)
    (mul_le_mul_of_nonneg_right hc hV)),
    hx.trans (mul_le_mul_of_nonneg_right hc (add_nonneg ha (mul_nonneg ht hm)))⟩

/-- Finite-stage version of Lemma 6.1's arithmetic. The radius and saving
from the fixed crossing determine a single contraction; the round count
is chosen before all coefficients from the relative catalogs and motions. -/
theorem exists_epoch_of_stage_bounds {ν L A : ℝ} (hν : 0 < ν) (hL : 0 ≤ L) (hA : 0 ≤ A) :
    let r := max 0 (1-(ν/2)/2)
    ∃ b : ℕ, 0 < b ∧ ∀ (C : Fin b → ℝ) (Cin Cout : ℝ),
      (∀ i, 0 ≤ C i) → 0 ≤ Cin → 0 ≤ Cout →
      ∃ weight : ℝ, 0 < weight ∧ ∃ E : ℝ, 0 < E ∧
        ∀ᶠ k : ℕ in atTop, ∃ hk : 0 < k, ∀ (T : Batch k) (M V : ℝ), 0 ≤ M → 0 ≤ V →
          (∀ j < b, ∀ p : T.Packs j, 0 ≤ T.length p ∧ 0 ≤ T.concentration p) →
          T.StageBounds hk r V C →
          (∀ p : T.Packs 0, T.length p ≤ M * L ∧ T.concentration p ≤ M * (Cin / weight)) →
          ∀ p : T.Packs b,
            (A * T.length p + weight * Cout * T.concentration p) / (k : ℝ)^b ≤
              M / 2 + E * V := by
  intro r
  have hr : 0 ≤ r := le_max_left ..
  have hr' : r < 1 := max_lt (by norm_num) (by linarith)
  obtain ⟨b,hb,bound⟩ := exists_shortening_epoch hr hr' hL hA
  refine ⟨b,hb,?_⟩
  intro C Cin Cout hC hin hout
  obtain ⟨weight,hw,E,hE,event⟩ := bound (∑ i, C i) Cin Cout (sum_nonneg fun i _ => hC i) hin hout
  refine ⟨weight,hw,E,hE,?_⟩
  filter_upwards [event] with k h
  obtain ⟨hk,h⟩ := h
  refine ⟨hk,?_⟩
  intro T M V hM hV hpos step input
  exact h T M V hM hV (T.estimates_of_stages hV hC hpos step) input

end Shortening

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCuts
section
/-! # Splitting public cable intervals into pools

At a fixed bin in Lemma 6.1, the ordered cable records cover consecutive bit intervals. Two cuts
isolate the portion belonging to the matched prefix of a direction pool. Each cut uses a constant
number of words, independently of the cable widths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

/-- Position of a bin cut within one cable's interval. -/
def cutOffset (start width cut : ℕ) : ℕ := min width (cut - start)

/-- Width selected from an interval for one matched direction pool. -/
def overlapWidth (start width lo hi : ℕ) : ℕ := cutOffset start width hi - cutOffset start width lo

/-- The old cable is the concatenation of the retained prefix, matched segment and retained suffix. -/
theorem cut_partition (start width lo hi : ℕ) (ordered : lo ≤ hi) :
    cutOffset start width lo + overlapWidth start width lo hi +
        (width - cutOffset start width hi) = width := by
  simp only [cutOffset, overlapWidth]
  omega

/-- Reindexing a bit of the selected piece gives exactly the old interval positions between the cuts. -/
theorem in_overlap_iff (start width lo hi i : ℕ) (hiw : i < width) :
    (cutOffset start width lo ≤ i ∧ i < cutOffset start width hi) ↔
      lo ≤ start + i ∧ start + i < hi := by
  unfold cutOffset
  omega

/-- The scalar scan over record widths, keeping the cumulative offset in the bin. -/
def matchedWidths (lo hi : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | start, w :: ws => overlapWidth start w lo hi :: matchedWidths lo hi (start + w) ws

/-- The scan preserves one output width per input descriptor, including zero overlaps. -/
theorem matchedWidths_length (lo hi start : ℕ) (ws : List ℕ) :
    (matchedWidths lo hi start ws).length = ws.length := by
  induction ws generalizing start with
  | nil => rfl
  | cons w ws ih => simp [matchedWidths, ih]

/-- The entire scan assigns exactly the matched width; a cut never loses a bit at a cable boundary. -/
theorem matchedWidths_sum (lo hi start : ℕ) (ws : List ℕ) (ordered : lo ≤ hi) :
    (matchedWidths lo hi start ws).sum = overlapWidth start ws.sum lo hi := by
  induction ws generalizing start with
  | nil => simp [matchedWidths, overlapWidth, cutOffset]
  | cons w ws ih =>
    simp only [matchedWidths, List.sum_cons, ih, overlapWidth, cutOffset]
    omega

/-- A matched prefix lying within the bin has exactly the selected common width in this direction. -/
theorem matchedWidths_full (ws : List ℕ) (lo width : ℕ) (fits : lo + width ≤ ws.sum) :
    (matchedWidths lo (lo + width) 0 ws).sum = width := by
  rw [matchedWidths_sum lo _ 0 ws (by omega)]
  simp only [overlapWidth, cutOffset]
  omega

end Packing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRoutes
section
/-! # Mean congestion of translated routes

In Proposition 7.2 the intermediate site is uniform in the finite tile group. For each displacement,
`path` records the sites on a chosen simple path from the identity. The two legs use the same
intermediate site. Independence between the legs is unnecessary.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Finset

variable {G W : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype W]

/-- Whether the path from `source` to `middle` visits `site`, as a natural number. -/
def legVisit (path : G → Finset G) (source site middle : G) : ℕ :=
  if source⁻¹ * site ∈ path (source⁻¹ * middle) then 1 else 0

/-- The two legs of a wire contribute separately at their common intermediate vertex. -/
def routeVisit (path : G → Finset G) (left right : W → G) (w : W) (site middle : G) : ℕ :=
  legVisit path (left w) site middle + legVisit path (right w) site middle

omit [Fintype G] [Fintype W] in
/-- A wire visits a specified site at most twice. -/
theorem routeVisit_le_two (path : G → Finset G) (left right : W → G) (w : W) (site middle : G) :
    routeVisit path left right w site middle ≤ 2 := by
  unfold routeVisit legVisit
  split <;> split <;> decide

private theorem leg_sum (path : G → Finset G) (site : G) :
    ∑ x : G, ∑ m : G, legVisit path x site m = ∑ u : G, (path u).card := by
  calc
    _ = ∑ x : G, ∑ u : G, if x⁻¹ * site ∈ path u then 1 else 0 := by
      apply sum_congr rfl
      intro x _
      exact Equiv.sum_comp (Equiv.mulLeft x⁻¹) (fun u => if x⁻¹ * site ∈ path u then (1 : ℕ) else 0)
    _ = ∑ u : G, ∑ x : G, if x⁻¹ * site ∈ path u then 1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro u _
      apply Eq.trans (((Equiv.inv G).trans (Equiv.mulRight site)).sum_comp
        (fun y => if y ∈ path u then (1 : ℕ) else 0))
      simp

omit [Group G] in
private theorem endpoint_sum_le (endpoint : W → G) (k : ℕ)
    (h : ∀ x, (univ.filter fun w => endpoint w = x).card ≤ k) (cost : G → ℕ) :
    ∑ w, cost (endpoint w) ≤ k * ∑ x, cost x := by
  classical
  rw [← univ.sum_fiberwise endpoint (fun w => cost (endpoint w)), mul_sum]
  apply sum_le_sum
  intro x _
  calc
    _ = ∑ _w ∈ univ.filter (fun w => endpoint w = x), cost x := by
      apply sum_congr rfl
      intro w hw
      rw [(mem_filter.mp hw).2]
    _ = _ * cost x := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (h x)

/-- Averaging the two translated paths gives a per-site load at most `2*k*h`.
Here `k` bounds the multiplicity of each endpoint and `h` bounds the number of sites on a path. -/
theorem routeVisit_mean_le (path : G → Finset G) (left right : W → G) (k h : ℕ)
    (hleft : ∀ x, (univ.filter fun w => left w = x).card ≤ k)
    (hright : ∀ x, (univ.filter fun w => right w = x).card ≤ k)
    (hpath : ∀ u, (path u).card ≤ h) (site : G) :
    (∑ w : W, (∑ m : G, (routeVisit path left right w site m : ℝ)) / Fintype.card G)
      ≤ (2 * k * h : ℕ) := by
  have hp : ∑ u, (path u).card ≤ Fintype.card G * h := by
    simpa using (sum_le_sum (s := univ) (fun u _ => hpath u))
  have hs (endpt : W → G) (he : ∀ x, (univ.filter fun w => endpt w = x).card ≤ k) :
      ∑ w, ∑ m, legVisit path (endpt w) site m ≤ k * (Fintype.card G * h) := by
    exact (endpoint_sum_le endpt k he (fun x => ∑ m, legVisit path x site m)).trans
      (by rw [leg_sum path site]; exact Nat.mul_le_mul_left k hp)
  have hb : ∑ w, ∑ m, routeVisit path left right w site m ≤ 2 * k * h * Fintype.card G := by
    simp only [routeVisit, sum_add_distrib]
    have hl := hs left hleft
    have hr := hs right hright
    nlinarith
  rw [← sum_div, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  exact_mod_cast hb

end Packing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCongestion
section
/-!
# Simultaneous congestion in the two-leg routing of Proposition 7.2

Each wire chooses its intermediate site uniformly and independently. A wire visits a given
site at most twice. Averaging the sum of exponential loads over all choices gives a single
routing that satisfies the logarithmic bound at every site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Finset
open scoped Classical

private theorem exp_visit_le (a : ℕ) (ha : a ≤ 2) :
    Real.exp (a : ℝ) ≤ 1 + 4 * a := by
  interval_cases a
  · simp
  · norm_num
    linarith [Real.exp_one_lt_three]
  · norm_num
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_three, Real.exp_pos 1,
      mul_self_le_mul_self (Real.exp_pos 1).le Real.exp_one_lt_three.le]

private theorem site_moment_bound {W I : Type*} [Fintype W] [Fintype I] [Nonempty I]
    (a : W → I → ℕ) (ha : ∀ w i, a w i ≤ 2) (μ : ℝ)
    (hmean : (∑ w, (∑ i, (a w i : ℝ)) / Fintype.card I) ≤ μ) :
    (∑ c : W → I, Real.exp (∑ w, (a w (c w) : ℝ))) ≤
      (Fintype.card (W → I) : ℝ) * Real.exp (4 * μ) := by
  classical
  let m (w : W) := (∑ i, (a w i : ℝ)) / Fintype.card I
  have hcard : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hm (w : W) : 0 ≤ m w := by dsimp [m]; positivity
  have hsum (w : W) :
      (∑ i, Real.exp (a w i : ℝ)) ≤ Fintype.card I * (1 + 4 * m w) := by
    calc
      _ ≤ ∑ i, (1 + 4 * (a w i : ℝ)) := sum_le_sum fun i _ ↦ exp_visit_le _ (ha w i)
      _ = _ := by
        rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
        dsimp [m]
        field_simp
  calc
    _ = ∏ w, ∑ i, Real.exp (a w i : ℝ) := by
      simp only [Real.exp_sum, Fintype.prod_sum]
    _ ≤ ∏ w, (Fintype.card I * (1 + 4 * m w)) :=
      prod_le_prod₀ (fun w _ ↦ sum_nonneg fun i _ ↦ (Real.exp_pos _).le) (fun w _ ↦ hsum w)
    _ = (Fintype.card (W → I) : ℝ) * ∏ w, (1 + 4 * m w) := by
      simp [prod_mul_distrib]
    _ ≤ (Fintype.card (W → I) : ℝ) * Real.exp (4 * μ) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply (Real.prod_one_add_le_exp_sum univ (fun w ↦ mul_nonneg (by norm_num) (hm w))).trans
      rw [← mul_sum]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmean (by norm_num))

/-- Independent intermediate choices can be fixed so all sites simultaneously have load
at most four times the largest expected load plus the natural logarithm of the site count. -/
theorem exists_low_congestion {W S I : Type*} [Fintype W] [Fintype S] [Fintype I]
    [Nonempty S] [Nonempty I] (load : W → S → I → ℕ) (μ : ℝ)
    (htwo : ∀ w s i, load w s i ≤ 2)
    (hmean : ∀ s, (∑ w, (∑ i, (load w s i : ℝ)) / Fintype.card I) ≤ μ) :
    ∃ choice : W → I, ∀ s, (∑ w, (load w s (choice w) : ℝ)) ≤
      4 * μ + Real.log (Fintype.card S) := by
  classical
  let moment (c : W → I) (s : S) := Real.exp (∑ w, (load w s (c w) : ℝ))
  let bound := (Fintype.card S : ℝ) * Real.exp (4 * μ)
  have htot : (∑ c, ∑ s, moment c s) ≤ ∑ _c : W → I, bound := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _s : S, (Fintype.card (W → I) : ℝ) * Real.exp (4 * μ) :=
        sum_le_sum fun s _ ↦ site_moment_bound (fun w i ↦ load w s i)
          (fun w i ↦ htwo w s i) μ (hmean s)
      _ = _ := by simp [bound, mul_left_comm]
  obtain ⟨choice, _, hchoice⟩ := exists_le_of_sum_le univ_nonempty htot
  refine ⟨choice, fun s ↦ Real.exp_le_exp.mp ?_⟩
  calc
    _ = moment choice s := rfl
    _ ≤ ∑ j, moment choice j := single_le_sum (f := moment choice) (fun j _ ↦ (Real.exp_pos _).le) (mem_univ s)
    _ ≤ bound := hchoice
    _ = _ := by rw [Real.exp_add, Real.exp_log (Nat.cast_pos.mpr Fintype.card_pos), mul_comm]

/-- The two translated simple paths of every wire admit a simultaneous choice of intermediate
sites. The bound uses the per-endpoint multiplicity and the maximum number of sites per leg. -/
theorem exists_low_congestion_routes {G W : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Fintype W] (path : G → Finset G) (left right : W → G) (k h : ℕ)
    (hleft : ∀ x, (univ.filter fun w ↦ left w = x).card ≤ k)
    (hright : ∀ x, (univ.filter fun w ↦ right w = x).card ≤ k)
    (hpath : ∀ u, (path u).card ≤ h) :
    ∃ middle : W → G, ∀ site : G, (∑ w, (routeVisit path left right w site (middle w) : ℝ))
      ≤ 8 * k * h + Real.log (Fintype.card G) := by
  obtain ⟨middle, hm⟩ := exists_low_congestion (routeVisit path left right) (2 * k * h : ℕ)
    (routeVisit_le_two path left right) (routeVisit_mean_le path left right k h hleft hright hpath)
  refine ⟨middle, fun site ↦ (hm site).trans_eq ?_⟩
  push_cast
  ring

end Packing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridPaths
section
/-! # Actual simple routes on the directed generator grid

Starting with a diameter bound in a symmetric generator alphabet, delete loops from the
chosen walks. Each endpoint translates the resulting simple path for its displacement to
the common intermediate tile. The ordered two-leg walk has precisely the visit bound used
in the probabilistic congestion argument.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CayleyPaths

open SimpleGraph
open scoped Classical
variable {G J : Type} [Group G] (step : J → G)
variable (invStep : ∀ j, ∃ k, step k = (step j)⁻¹)

/-- Cayley adjacency, dropping loops while keeping all nontrivial directed neighbor steps. -/
def graph : SimpleGraph G where
  Adj x y := x ≠ y ∧ ∃ j, x * step j = y
  symm := by
    constructor
    rintro x y ⟨hne,j,rfl⟩
    obtain ⟨k,hk⟩ := invStep j
    exact ⟨hne.symm,k,by simp [hk]⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A generator word determines an actual walk no longer than the word, even when a
generator acts trivially at this quotient level. -/
theorem word_walk (w : List J) (s : G) :
    ∃ p : (graph step invStep).Walk s (s * (w.map step).prod), p.length ≤ w.length := by
  induction w generalizing s with
  | nil => exact ⟨Walk.nil.copy rfl (by simp), by simp⟩
  | cons j w ih =>
    obtain ⟨p,hp⟩ := ih (s * step j)
    have last : s * step j * (w.map step).prod = s * ((j::w).map step).prod := by simp [mul_assoc]
    by_cases he : s = s * step j
    · exact ⟨p.copy he.symm last, by simpa using hp.trans (Nat.le_succ _)⟩
    · have ha : (graph step invStep).Adj s (s * step j) := ⟨he,j,rfl⟩
      exact ⟨(Walk.cons ha p).copy rfl last, by simpa using Nat.succ_le_succ hp⟩

/-- Choose simple paths from the identity for all displacements under a word-diameter bound. -/
theorem simple_paths (h : ℕ) (short : ∀ u : G, ∃ w : List J, w.length ≤ h ∧ (w.map step).prod = u) :
    ∃ path : ∀ u : G, (graph step invStep).Path 1 u,
      ∀ u, ((path u).val).length ≤ h := by
  choose w hw hp using short
  choose p hl using fun u => word_walk step invStep (w u) 1
  let target (u : G) : 1 * ((w u).map step).prod = u := by simp [hp]
  refine ⟨fun u => ((p u).copy rfl (target u)).toPath, fun u => ?_⟩
  exact ((p u).copy rfl (target u)).length_bypass_le_length.trans
    ((Walk.length_copy ..).le.trans ((hl u).trans (hw u)))

/-- Left translation carries Cayley adjacency to adjacency with the same generator. -/
def translate (x : G) : graph step invStep →g graph step invStep where
  toFun y := x * y
  map_rel' := by
    rintro y z ⟨hne,j,he⟩
    exact ⟨fun hz => hne (mul_left_cancel hz),j,by simp [mul_assoc,he]⟩

variable (path : ∀ u : G, (graph step invStep).Path 1 u)

/-- Ordered left translate of the chosen simple displacement path. -/
def leg (x m : G) : (graph step invStep).Walk x m :=
  ((path (x⁻¹*m)).val.map (translate step invStep x)).copy (mul_one x) (mul_inv_cancel_left ..)

/-- The support of the chosen displacement path, as used by the mean congestion calculation. -/
noncomputable def sites (u : G) : Finset G := (path u).val.support.toFinset

/-- Simplicity of the translated leg identifies its ordered visit multiplicity with the
Boolean visit in the congestion bound. -/
theorem count_leg (x m g : G) :
    (leg step invStep path x m).support.count g = legVisit (sites step invStep path) x g m := by
  let p := path (x⁻¹*m)
  have hs : (leg step invStep path x m).support = p.val.support.map (fun s => x*s) := by
    simp [leg,p,translate]
  have hd := p.nodup_support.map (Equiv.mulLeft x).injective
  have hm : g ∈ p.val.support.map (fun s => x*s) ↔ x⁻¹*g ∈ p.val.support := by
    rw [List.mem_map]
    constructor
    · rintro ⟨s,hs,hg⟩
      simpa [← hg] using hs
    · exact fun h => ⟨_,h,mul_inv_cancel_left ..⟩
  rw [hs]
  unfold legVisit sites
  by_cases h : x⁻¹*g ∈ p.val.support
  · rw [ite_eq_left (List.mem_toFinset.mpr h)]
    exact List.count_eq_one_of_mem hd (hm.mpr h)
  · rw [ite_eq_right (fun hf => h (List.mem_toFinset.mp hf))]
    exact List.count_eq_zero.mpr (fun hh => h (hm.mp hh))

/-- Concatenate the first translated leg with the reverse of the second one. -/
def route (x y m : G) : (graph step invStep).Walk x y :=
  (leg step invStep path x m).append (leg step invStep path y m).reverse

/-- Counting the middle tile on both legs only enlarges the actual ordered visit count. -/
theorem count_route {W : Type*} (left right : W → G) (w : W) (m g : G) :
    (route step invStep path (left w) (right w) m).support.count g ≤
      routeVisit (sites step invStep path) left right w g m := by
  unfold route routeVisit
  rw [Walk.support_append, List.count_append, ← count_leg, ← count_leg]
  apply Nat.add_le_add_left
  rw [Walk.support_reverse, ← List.count_reverse (l := (leg step invStep path (right w) m).support)]
  exact List.Sublist.count_le g (List.tail_sublist _)

/-- The uniform translated routes with the specified endpoints can be fixed so their
actual ordered visits satisfy the simultaneous bound of Proposition 7.2. -/
theorem exists_walks [Fintype G] {W : Type*} [Fintype W] (left right : W → G) (k h : ℕ)
    (hleft : ∀ g, (Finset.univ.filter fun w => left w = g).card ≤ k)
    (hright : ∀ g, (Finset.univ.filter fun w => right w = g).card ≤ k)
    (short : ∀ u : G, ∃ w : List J, w.length ≤ h ∧ (w.map step).prod = u) :
    ∃ walk : ∀ w, (graph step invStep).Walk (left w) (right w),
      ∀ g : G, (∑ w, ((walk w).support.count g : ℝ)) ≤
        8*k*(h+1) + Real.log (Fintype.card G) := by
  obtain ⟨p,hp⟩ := simple_paths step invStep h short
  have hs (u : G) : (sites step invStep p u).card ≤ h+1 := by
    rw [sites,List.toFinset_card_of_nodup (p u).nodup_support,(p u).val.length_support]
    exact Nat.succ_le_succ (hp u)
  obtain ⟨mid,hm⟩ := exists_low_congestion_routes (sites step invStep p) left right k (h+1) hleft hright hs
  refine ⟨fun e => route step invStep p (left e) (right e) (mid e), fun g => ?_⟩
  exact (Finset.sum_le_sum fun e _ => Nat.cast_le.mpr (count_route step invStep p left right e (mid e) g)).trans
    (by simpa using hm g)

end Packing.CayleyPaths

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInitialLayout
section
/-! # Public grid of initial boxes in Proposition 7.2

Leaves occupy successive blocks in processor/field/position order. Internal vertices cycle
through the sites. This placement bounds the number of port incidences before a private
intermediate site is chosen for each wire.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Finset
open scoped Classical

/-- The integral public block length for storing `count` items over `sites` cells. -/
def blockWidth (count sites : ℕ) : ℕ := count ⌈/⌉ sites

private theorem le_total_width {sites : ℕ} (hs : 0 < sites) (count : ℕ) :
    count ≤ sites * blockWidth count sites := (ceilDiv_le_iff_le_mul hs).mp le_rfl

/-- The row-major address of a leaf. In the linear input order, the site changes only after a
whole block of width `⌈leaves / sites⌉` has been consumed. -/
def leafSlot {sites : ℕ} (hs : 0 < sites) (leaves : ℕ) :
    Fin leaves ↪ Fin sites × Fin (blockWidth leaves sites) :=
  (Fin.castLEEmb (le_total_width hs leaves)).trans finProdFinEquiv.symm.toEmbedding

/-- Internal vertices cycle through the sites before taking a second slot in any site. -/
def internalSlot {sites : ℕ} (hs : 0 < sites) (other : ℕ) :
    Fin other ↪ Fin sites × Fin (blockWidth other sites) :=
  ((Fin.castLEEmb ((le_total_width hs other).trans_eq (Nat.mul_comm ..))).trans
    finProdFinEquiv.symm.toEmbedding).trans (Equiv.prodComm _ _).toEmbedding

/-- The full address distinguishes a leaf from an internal vertex even if their local slot
numbers coincide. -/
def initialAddress {sites : ℕ} (hs : 0 < sites) (leaves other : ℕ) :
    (Fin leaves ⊕ Fin other) ↪ Fin sites × (Fin (blockWidth leaves sites) ⊕ Fin (blockWidth other sites)) where
  toFun
    | .inl i => ((leafSlot hs leaves i).1, .inl (leafSlot hs leaves i).2)
    | .inr j => ((internalSlot hs other j).1, .inr (internalSlot hs other j).2)
  inj' := by
    rintro (i | i) (j | j) h <;> simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, and_false] at h
    · exact congrArg Sum.inl ((leafSlot hs leaves).injective (Prod.ext h.1 h.2))
    · exact congrArg Sum.inr ((internalSlot hs other).injective (Prod.ext h.1 h.2))

/-- The number of vertices at any initial site, with both public block widths rounded up. -/
theorem initial_occupancy {sites : ℕ} (hs : 0 < sites) (leaves other : ℕ) (s : Fin sites) :
    (univ.filter fun v => (initialAddress hs leaves other v).1 = s).card ≤
      blockWidth leaves sites + blockWidth other sites := by
  let e := initialAddress hs leaves other
  let slot (v : {v // (e v).1 = s}) := (e v.val).2
  have hinj : Function.Injective slot := by
    intro i j h
    exact Subtype.ext (e.injective (Prod.ext (i.property.trans j.property.symm) h))
  simpa [Fintype.card_subtype] using Fintype.card_le_of_injective slot hinj

private theorem placed_endpoints_le {G V W : Type*} [DecidableEq G] [DecidableEq V] [Fintype V] [Fintype W]
    (place : V → G) (endpt : W → V) {occupancy degree : ℕ} (g : G)
    (ho : (univ.filter fun v => place v = g).card ≤ occupancy)
    (hd : ∀ v, (univ.filter fun e => endpt e = v).card ≤ degree) :
    (univ.filter fun e => place (endpt e) = g).card ≤ degree * occupancy := by
  classical
  let atSite := univ.filter fun v => place v = g
  calc
    _ = ∑ v ∈ atSite, (univ.filter fun e => endpt e = v).card := by
      simpa [atSite] using (sum_card_fiberwise_eq_card_filter univ atSite endpt).symm
    _ ≤ ∑ _ ∈ atSite, degree := sum_le_sum (fun v _ => hd v)
    _ ≤ _ := by simpa [mul_comm] using Nat.mul_le_mul_left degree ho

/-- The private routes for a degree-three bit network can all be chosen after the public leaf
and internal-vertex layout has been fixed. The bound depends only on the numbers of vertices,
sites and path length, independently of the contents of the local tables. -/
theorem exists_initial_routing {G W : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype W]
    (order : Fin (Fintype.card G) ≃ G) {leaves other h : ℕ} (path : G → Finset G)
    (left right : W → Fin leaves ⊕ Fin other)
    (degree : ∀ v, (univ.filter fun w => left w = v).card +
      (univ.filter fun w => right w = v).card ≤ 3)
    (hpath : ∀ g, (path g).card ≤ h) :
    let place := fun v => order ((initialAddress (Fintype.card_pos (α := G)) leaves other v).1)
    let m := blockWidth leaves (Fintype.card G) + blockWidth other (Fintype.card G)
    ∃ middle : W → G, ∀ s : G,
      (∑ w : W, (routeVisit path (place ∘ left) (place ∘ right) w s (middle w) : ℝ)) ≤
        8 * (3 * m : ℕ) * h + Real.log (Fintype.card G) := by
  classical
  let a := initialAddress (Fintype.card_pos (α := G)) leaves other
  let place := fun v => order (a v).1
  let m := blockWidth leaves (Fintype.card G) + blockWidth other (Fintype.card G)
  have ho (g : G) : (univ.filter fun v => place v = g).card ≤ m := by
    simp only [place, ← Equiv.eq_symm_apply]
    exact initial_occupancy (Fintype.card_pos (α := G)) leaves other _
  have hl (g : G) := placed_endpoints_le (degree := 3) place left g (ho g)
    (fun v => by have := degree v; omega)
  have hr (g : G) := placed_endpoints_le (degree := 3) place right g (ho g)
    (fun v => by have := degree v; omega)
  exact exists_low_congestion_routes path (place ∘ left) (place ∘ right) (3 * m) h hl hr hpath

end Packing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDeliveries
section
/-!
# Consecutive private strings and public deliveries in Proposition 7.2

The public directory lists the initial sites of each bottom bundle in row-major order.
A string's offset is the sum of preceding string lengths. The consecutive processor tails
supply the storage, and the directory addresses every destination once, independently of the
strings' contents.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

/-- Every index in an interval of length at most one block lies in its first or second block. -/
theorem interval_two_blocks (start len block : ℕ) (hlen : len ≤ block) (i : Fin len) :
    (start + i) / block = start / block ∨ (start + i) / block = start / block + 1 := by
  have hlo := Nat.div_le_div_right (c := block) (Nat.le_add_right start i)
  have hhi : (start + i) / block ≤ start / block + 1 := by
    rw [← Nat.add_div_right start (Nat.zero_lt_of_lt (i.isLt.trans_le hlen))]
    exact Nat.div_le_div_right (Nat.add_le_add_left (i.isLt.le.trans hlen) start)
  omega

/-- If two variable-width fields meet a half-open site block, at most one boundary separates
them when each field is at least the width of that site block. -/
theorem intersected_fields_adjacent (boundary : ℕ → ℕ) (ordered : Monotone boundary)
    (start width i j : ℕ) (wide : ∀ k, boundary k + width ≤ boundary (k + 1))
    (leftHit : start < boundary (i + 1)) (rightHit : boundary j < start + width) :
    j ≤ i + 1 := by
  by_contra! h
  have := (wide (i + 1)).trans (ordered (show i + 1 + 1 ≤ j by omega))
  omega

/-- The processor and position within its reserved tail for every bit in the public directory.
The capacity inequality is exactly the one for concatenating all the site strings. -/
def tailAddress {entries processors tail : ℕ} (width : Fin entries → ℕ)
    (fits : ∑ j, width j ≤ processors * tail) :
    ((j : Fin entries) × Fin (width j)) ↪ Fin processors × Fin tail :=
  (finSigmaFinEquiv.toEmbedding.trans (Fin.castLEEmb fits)).trans finProdFinEquiv.symm.toEmbedding

/-- Concatenation places a bit at its string's prefix offset plus its local position. -/
theorem tailAddress_linear {entries processors tail : ℕ} (width : Fin entries → ℕ)
    (fits : ∑ j, width j ≤ processors * tail) (j : Fin entries) (bit : Fin (width j)) :
    (finProdFinEquiv (tailAddress width fits ⟨j, bit⟩) : ℕ) =
      (∑ i : Fin j, width (Fin.castLE j.isLt.le i)) + bit := by
  change (finProdFinEquiv (finProdFinEquiv.symm _) : ℕ) = _
  rw [Equiv.apply_symm_apply]
  exact finSigmaFinEquiv_apply _

/-- The nonempty pieces of each short string come from at most two adjacent processor tails. -/
theorem private_string_two_tails {entries processors tail : ℕ} (width : Fin entries → ℕ)
    (fits : ∑ j, width j ≤ processors * tail) (j : Fin entries) (short : width j ≤ tail) :
    ∃ first : ℕ, ∀ bit : Fin (width j), ((tailAddress width fits ⟨j, bit⟩).1 : ℕ) = first ∨
      ((tailAddress width fits ⟨j, bit⟩).1 : ℕ) = first + 1 := by
  let start := ∑ i : Fin j, width (Fin.castLE j.isLt.le i)
  refine ⟨start / tail, fun bit ↦ ?_⟩
  change (finSigmaFinEquiv ⟨j, bit⟩ : ℕ) / tail = _ ∨ (finSigmaFinEquiv ⟨j, bit⟩ : ℕ) / tail = _
  simp only [finSigmaFinEquiv_apply]
  exact interval_two_blocks start _ tail short bit

/-- Fill occupied positions from the public directory and unused positions with zero. -/
def storeTails {entries processors tail : ℕ} (width : Fin entries → ℕ)
    (strings : (j : Fin entries) → Fin (width j) → Bool)
    (address : Fin processors × Fin tail) : Bool :=
  let flat := finProdFinEquiv address
  if h : flat.val < ∑ j, width j then
    let bit := finSigmaFinEquiv.symm ⟨flat.val, h⟩
    strings bit.1 bit.2
  else false

/-- Reading the assigned tail position recovers the original private bit. -/
theorem read_stored_bit {entries processors tail : ℕ} (width : Fin entries → ℕ)
    (fits : ∑ j, width j ≤ processors * tail)
    (strings : (j : Fin entries) → Fin (width j) → Bool) (bit : (j : Fin entries) × Fin (width j)) :
    storeTails width strings (tailAddress width fits bit) = strings bit.1 bit.2 := by
  have hflat : finProdFinEquiv (tailAddress width fits bit) = Fin.castLE fits (finSigmaFinEquiv bit) :=
    Equiv.apply_symm_apply finProdFinEquiv _
  unfold storeTails
  rw [hflat]
  simp only [Fin.val_castLE, Fin.is_lt, dite_true]
  exact congrArg (fun b : (j : Fin entries) × Fin (width j) ↦ strings b.1 b.2)
    (finSigmaFinEquiv.symm_apply_apply bit)

/-- Record of one public demand. Each bundle/site pair is numbered once regardless of how many
copies share its private string at the destination cell. -/
def privateDemand {bundles sites : ℕ} {Cell : Type*}
    (cell : Fin bundles × Fin sites → Cell) (j : Fin (bundles * sites)) :
    (Fin bundles × Fin sites) × Cell :=
  let key := finProdFinEquiv.symm j
  (key, cell key)

/-- The public order has exactly one record delivering the full private string of each bundle
and site to its assigned cell. All reads in that record return the intended bits. -/
theorem private_delivery_once {bundles sites processors tail : ℕ} {Cell : Type*}
    (cell : Fin bundles × Fin sites → Cell) (width : Fin (bundles * sites) → ℕ)
    (fits : ∑ j, width j ≤ processors * tail) (strings : ∀ j, Fin (width j) → Bool)
    (key : Fin bundles × Fin sites) :
    ∃! j : Fin (bundles * sites), privateDemand cell j = (key, cell key) ∧
      ∀ bit : Fin (width j), storeTails width strings (tailAddress width fits ⟨j, bit⟩) = strings j bit := by
  refine ⟨finProdFinEquiv key, ⟨by simp [privateDemand], fun bit ↦ read_stored_bit ..⟩, ?_⟩
  intro j hj
  exact finProdFinEquiv.symm.injective ((congrArg Prod.fst hj.1).trans
    (finProdFinEquiv.symm_apply_apply key).symm)

/-- A team's private deliveries originate at distinct processor/bit addresses in its reserved
tails. This gives the required per-team bound even for uneven string lengths. -/
theorem private_origins_per_team {entries teams processors tail : ℕ} (width : Fin entries → ℕ)
    (fits : ∑ j, width j ≤ teams * processors * tail) (team : Fin teams) :
    Fintype.card {bit : (j : Fin entries) × Fin (width j) //
      (finProdFinEquiv.symm ((tailAddress width fits bit).1)).1 = team} ≤ processors * tail := by
  let addr := tailAddress width fits
  let decode : Fin (teams * processors) × Fin tail ≃ (Fin teams × Fin processors) × Fin tail :=
    finProdFinEquiv.symm.prodCongr (Equiv.refl _)
  let e := addr.trans decode.toEmbedding
  let localAddr (bit : {bit : (j : Fin entries) × Fin (width j) //
      (finProdFinEquiv.symm ((tailAddress width fits bit).1)).1 = team}) : Fin processors × Fin tail :=
    ((e bit.val).1.2, (e bit.val).2)
  have inj : Function.Injective localAddr := by
    intro x y heq
    apply Subtype.ext
    apply e.injective
    have hl := congrArg (fun p : Fin processors × Fin tail ↦ p.1) heq
    have hr := congrArg (fun p : Fin processors × Fin tail ↦ p.2) heq
    exact Prod.ext (Prod.ext (x.property.trans y.property.symm) hl) hr
  simpa using Fintype.card_le_of_injective localAddr inj

/-- Adding the actual literal of every processor to the private requests costs at most twice
the total literal width of a team, as in Proposition 7.2(iii). -/
theorem private_and_literal_source_bound {entries teams processors tail literal : ℕ}
    (width : Fin entries → ℕ) (fits : ∑ j, width j ≤ teams * processors * tail)
    (tail_le : tail ≤ literal) (team : Fin teams) :
    Fintype.card {bit : (j : Fin entries) × Fin (width j) //
      (finProdFinEquiv.symm ((tailAddress width fits bit).1)).1 = team} +
        processors * literal ≤ 2 * (processors * literal) := by
  have h := (private_origins_per_team width fits team).trans (Nat.mul_le_mul_left processors tail_le)
  omega

end Packing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDirectory
section
/-! # Public interval directory for the deliveries in Proposition 7.2

One row describes a positive-width intersection of a public field with a block. The private
directory crosses blocks of reserved processor-tail bits. The literal and additional-pin
directories cross blocks of consecutive slots at the initial sites.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- Half-open intersection of the field starting at `start` with one block. The first
coordinate is the absolute start, and the second is the number of occupied bits. -/
def slice (start len block step : ℕ) : ℕ × ℕ :=
  let left := (start / block + step) * block
  let beginAt := max start left
  (beginAt, min (start + len) (left + block) - beginAt)

/-- The actual occupied positions are exactly the positions common to field and block. -/
theorem mem_slice_iff (start len block step i : ℕ) :
    let p := slice start len block step
    (p.1 ≤ i ∧ i < p.1 + p.2) ↔
      (start ≤ i ∧ i < start + len ∧
        (start / block + step)*block ≤ i ∧ i < (start / block + step)*block + block) := by
  dsimp [slice]
  omega

/-- Each field bit belongs to a unique intersecting block. At most `len / block + 2`
candidate intervals must be examined. -/
theorem slice_cover {start len block : ℕ} (hb : 0 < block) (i : Fin len) :
    ∃! k : Fin (len / block + 2), let p := slice start len block k
      p.1 ≤ start + i ∧ start + i < p.1 + p.2 := by
  have hstart := Nat.div_le_div_right (c := block) (Nat.le_add_right start i)
  have ha := Nat.mod_add_div start block
  have hx := Nat.mod_add_div (start+i) block
  have hl := Nat.mod_add_div len block
  have h1 := Nat.mod_lt start hb
  have h2 := Nat.mod_lt (start+i) hb
  have h3 := Nat.mod_lt len hb
  have h4 : (start+i)/block < start/block + len/block + 2 := by
    apply (Nat.div_lt_iff_lt_mul hb).mpr
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm (start/block), Nat.mul_comm (len/block)]
    omega
  let k : Fin (len / block + 2) := ⟨(start+i)/block - start/block, by omega⟩
  have hk : start/block + k.val = (start+i)/block := Nat.add_sub_of_le hstart
  refine ⟨k, (mem_slice_iff ..).mpr ?_, fun j hj ↦ ?_⟩
  · rw [hk, Nat.mul_comm]
    have := i.isLt
    omega
  · have h := (mem_slice_iff ..).mp hj
    have hi : (start+i)/block = start/block + j.val := by
      apply Nat.le_antisymm
      · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hb).mpr (by simpa [Nat.succ_mul] using h.2.2.2))
      · exact (Nat.le_div_iff_mul_le hb).mpr h.2.2.1
    exact Fin.ext (by omega)

/-- With one padded string at most as long as a processor tail, the third candidate is
unnecessary, even for a string beginning at the last bit of its tail. -/
theorem short_slice_cover {start len block : ℕ} (hb : 0 < block) (hs : len ≤ block) (i : Fin len) :
    ∃! k : Fin 2, let p := slice start len block k
      p.1 ≤ start + i ∧ start + i < p.1 + p.2 := by
  obtain ⟨k,hk,hu⟩ := slice_cover (start := start) hb i
  have hin := (mem_slice_iff ..).mp hk
  have lo := (Nat.le_div_iff_mul_le hb).mpr hin.2.2.1
  have hi := interval_two_blocks start len block hs i
  have small : k.val < 2 := by omega
  refine ⟨⟨k.val,small⟩,hk,fun j hj => ?_⟩
  have hj2 : j.val < len / block + 2 := lt_of_lt_of_le j.isLt (Nat.le_add_left 2 _)
  have h := hu ⟨j.val,hj2⟩ hj
  exact Fin.ext (congrArg (fun a : Fin (len / block + 2) => a.val) h)

/-- The fields fixed in the public placement frame. `fields` is one for ordinary literal
pins and two when the additional pinned field is also present. -/
structure Layout where
  /-- Number of teams. -/
  teams : ℕ
  /-- Number of processors per team. -/
  processors : ℕ
  /-- Width of a processor's literal field. -/
  literal : ℕ
  /-- Width of one exterior field in a processor's slots. -/
  link : ℕ
  /-- Number of initial sites per copy of the batch network. -/
  sites : ℕ
  /-- Number of raw slots in a site block. -/
  block : ℕ
  /-- Padded length of one private site description. -/
  description : ℕ
  /-- Number of bottom bundle/site pairs. -/
  entries : ℕ
  /-- Literal and optional extra pin fields per processor. -/
  fields : ℕ

/-- Seven public words consumed by the routing table builder. -/
structure Row where
  /-- Team supplying the live value. -/
  team : ℕ
  /-- Processor within that team. -/
  processor : ℕ
  /-- Zero for a literal, one for an additional pinned field. -/
  field : ℕ
  /-- First bit within the source field. -/
  offset : ℕ
  /-- Final cell receiving the data. -/
  cell : ℕ
  /-- First receiving slot within the chosen cell's bank. -/
  slot : ℕ
  /-- Number of consecutive bits copied. -/
  width : ℕ
  deriving DecidableEq

/-- Order used by the wire router's seven-word ABI. -/
def Row.words (row : Row) : List ℕ :=
  [row.team, row.processor, row.field, row.offset, row.cell, row.slot, row.width]

/-- Consecutive initial slots between the starts of successive processors' literal fields. -/
def Layout.stride (d : Layout) : ℕ := d.fields*d.literal + (d.teams-1)*d.link

/-- Padded descriptions are enumerated by bundle, site, and then tail piece. -/
def Layout.privateRow (d : Layout) (placed : ℕ → ℕ × ℕ) (j step : ℕ) : Row :=
  let tail := d.literal/2
  let start := j*d.description
  let p := slice start d.description tail step
  let processor := start/tail + step
  ⟨processor/d.processors, processor%d.processors, 0,
    d.literal-tail + (p.1-processor*tail), (placed j).1, (placed j).2+(p.1-start), p.2⟩

/-- Live deliveries are enumerated by team, processor, field and intersected site block.
The slot within the cell's bank advances by the bit's offset inside that site block. -/
def Layout.liveRow (d : Layout) (placed : ℕ → ℕ × ℕ) (team proc field step : ℕ) : Row :=
  let start := proc*d.stride + field*(d.literal+(d.teams-1)*d.link)
  let p := slice start d.literal d.block step
  let site := start/d.block + step
  let dest := placed (team*d.sites + site)
  ⟨team, proc, field, p.1-start, dest.1, dest.2+(p.1-site*d.block), p.2⟩

/-- Row-major candidate counts. Empty intersections are omitted by the writer. -/
def Layout.candidates (d : Layout) : ℕ :=
  2*d.entries + d.teams*d.processors*d.fields*(d.literal/d.block+2)

/-- Decode one candidate in directory order. The private placements are indexed by
bottom bundle and site and the live placements by team and initial site. -/
def Layout.row (d : Layout) (privatePlace livePlace : ℕ → ℕ × ℕ) (i : ℕ) : Row :=
  if i < 2*d.entries then d.privateRow privatePlace (i/2) (i%2)
  else
    let j := i-2*d.entries
    let k := d.literal/d.block+2
    let slot := j/k
    let proc := slot/d.fields
    d.liveRow livePlace (proc/d.processors) (proc%d.processors) (slot%d.fields) (j%k)

/-- Reading the actual rows in order visits exactly the positive intersections. -/
def Layout.directory (d : Layout) (privatePlace livePlace : ℕ → ℕ × ℕ) : List Row :=
  ((List.range d.candidates).map (d.row privatePlace livePlace)).filter (fun r => 0 < r.width)

/-- Sparse output never exceeds the number of candidates. -/
theorem Layout.directory_length_le (d : Layout) (p l : ℕ → ℕ × ℕ) :
    (d.directory p l).length ≤ d.candidates := by
  unfold directory
  simpa only [List.length_map, List.length_range] using List.length_filter_le _ ((List.range d.candidates).map (d.row p l))

end Packing.Directory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewIntervals
section
/-! # Ordered intervals shared by a pair of exterior fields

At offset `j`, the two ends may fall in different blocks of their respective
teams. A public cable is one nonempty intersection with a block at each end.
Its bits retain their original order in the field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Finset
open scoped Classical

variable {F : Type} {link : ℕ} (start : F → Bool → ℕ) (g : ℕ)

/-- The two site blocks containing offset `j` of a paired field. -/
def blockPair (f : F) (j : Fin link) : ℕ × ℕ :=
  ((start f false + j.val) / g, (start f true + j.val) / g)

/-- Only occupied pairs of site blocks receive a cable. -/
def Pieces (link : ℕ) := Σ f : F, ↥(Finset.univ.image (blockPair (link := link) start g f))

instance [Fintype F] : Fintype (Pieces start g link) :=
  inferInstanceAs (Fintype (Σ f : F, ↥(Finset.univ.image (blockPair (link := link) start g f))))

/-- Offsets in one cable, measured in the original ordered link field. -/
def pieceOffsets (c : Pieces start g link) : Finset (Fin link) :=
  univ.filter fun j => blockPair start g c.1 j = c.2.val

/-- Number of actual bit wires represented by one public cable. -/
def pieceWidth (c : Pieces start g link) : ℕ := (pieceOffsets start g c).card

/-- Every public cable contains at least one bit. -/
theorem pieceWidth_pos (c : Pieces start g link) : 0 < pieceWidth start g c := by
  obtain ⟨j, _, hj⟩ := mem_image.mp c.2.property
  exact card_pos.mpr ⟨j, by simp [pieceOffsets,hj]⟩

/-- Original ordered offset of a particular cable bit. -/
def pieceOffset (c : Pieces start g link) (j : Fin (pieceWidth start g c)) : Fin link :=
  ((pieceOffsets start g c).orderIsoOfFin rfl j).val

/-- Both ends agree on the original order of the bits in a cable. -/
theorem pieceOffset_strictMono (c : Pieces start g link) : StrictMono (pieceOffset start g c) :=
  fun _ _ h => ((pieceOffsets start g c).orderIsoOfFin rfl).strictMono h

/-- Both block addresses are constant throughout an ordered cable. -/
theorem pieceOffset_blocks (c : Pieces start g link) (j : Fin (pieceWidth start g c)) :
    blockPair start g c.1 (pieceOffset start g c j) = c.2.val :=
  (mem_filter.mp (((pieceOffsets start g c).orderIsoOfFin rfl j).property)).2

/-- Grouping by both endpoint blocks preserves every bit of every field exactly once. -/
noncomputable def pieceBits : (Σ c : Pieces start g link, Fin (pieceWidth start g c)) ≃ F × Fin link where
  toFun x := (x.1.1, pieceOffset start g x.1 x.2)
  invFun x :=
    let c : Pieces start g link := ⟨x.1, ⟨blockPair start g x.1 x.2, mem_image_of_mem _ (mem_univ _)⟩⟩
    ⟨c, ((pieceOffsets start g c).orderIsoOfFin rfl).symm ⟨x.2, by simp [pieceOffsets,c]⟩⟩
  left_inv := by
    rintro ⟨⟨f,⟨p,hp⟩⟩,j⟩
    have he := pieceOffset_blocks start g (⟨f,⟨p,hp⟩⟩ : Pieces start g link) j
    dsimp only at he ⊢
    generalize hz : pieceOffset start g (⟨f,⟨p,hp⟩⟩ : Pieces start g link) j = z at he ⊢
    subst p
    congr 1
    apply ((pieceOffsets start g _).orderIsoOfFin rfl).injective
    rw [OrderIso.apply_symm_apply]
    exact Subtype.ext hz.symm
  right_inv := by
    rintro ⟨f,j⟩
    simp [pieceOffset]

/-- The cable contains all offsets between any two of its offsets. -/
theorem pieceOffsets_between (c : Pieces start g link) {i j k : Fin link}
    (hi : i ∈ pieceOffsets start g c) (hk : k ∈ pieceOffsets start g c) (hij : i ≤ j) (hjk : j ≤ k) :
    j ∈ pieceOffsets start g c := by
  have h₁ := (mem_filter.mp hi).2
  have h₂ := (mem_filter.mp hk).2
  have ht (s : Bool) : (start c.1 s + i.val)/g = (start c.1 s + j.val)/g := by
    apply Nat.le_antisymm (Nat.div_le_div_right (Nat.add_le_add_left hij _))
    apply (Nat.div_le_div_right (Nat.add_le_add_left hjk _)).trans_eq
    cases s
    · exact congrArg Prod.fst (h₂.trans h₁.symm)
    · exact congrArg Prod.snd (h₂.trans h₁.symm)
  exact mem_filter.mpr ⟨mem_univ _, (Prod.ext (ht false).symm (ht true).symm).trans h₁⟩

/-- All wires meeting one source block fit in its `g` bit slots. -/
theorem pieceWidth_le (hg : 0 < g) (c : Pieces start g link) : pieceWidth start g c ≤ g := by
  let off (j : Fin (pieceWidth start g c)) : Fin g :=
    ⟨(start c.1 false + (pieceOffset start g c j).val) % g, Nat.mod_lt _ hg⟩
  have hinj : Function.Injective off := by
    intro i j h
    have hi := congrArg Prod.fst (pieceOffset_blocks start g c i)
    have hj := congrArg Prod.fst (pieceOffset_blocks start g c j)
    have hdiv := hi.trans hj.symm
    change (start c.1 false + (pieceOffset start g c i).val)/g =
      (start c.1 false + (pieceOffset start g c j).val)/g at hdiv
    have hmod := congrArg Fin.val h
    dsimp [off] at hmod
    have h₁ := Nat.div_add_mod' (start c.1 false + (pieceOffset start g c i).val) g
    have h₂ := Nat.div_add_mod' (start c.1 false + (pieceOffset start g c j).val) g
    rw [hdiv,hmod] at h₁
    exact (pieceOffset_strictMono start g c).injective (Fin.ext (by omega))
  simpa using Fintype.card_le_of_injective off hinj

/-- Clipped field-relative start and exclusive end for a pair of block records. -/
def pieceBounds (c : Pieces start g link) : ℕ × ℕ :=
  let a := c.2.val.1 * g
  let b := c.2.val.2 * g
  (max (a - start c.1 false) (b - start c.1 true),
    min link (min (a + g - start c.1 false) (b + g - start c.1 true)))

/-- The two endpoint block numbers determine the interval by elementary address
arithmetic, including partial blocks at both ends. -/
theorem mem_pieceBounds (hg : 0 < g) (c : Pieces start g link) (j : Fin link) :
    j ∈ pieceOffsets start g c ↔ (pieceBounds start g c).1 ≤ j.val ∧ j.val < (pieceBounds start g c).2 := by
  simp only [pieceOffsets,mem_filter,mem_univ,true_and,blockPair,Prod.ext_iff,
    Nat.div_eq_iff hg,pieceBounds, max_le_iff,lt_min_iff]
  have := j.isLt
  omega

private def intervalBit (c : Pieces start g link) (j : Fin ((pieceBounds start g c).2 - (pieceBounds start g c).1)) :
    Fin link :=
  ⟨(pieceBounds start g c).1+j.val, by
    have hj := j.isLt
    have h : (pieceBounds start g c).2 ≤ link := Nat.min_le_left _ _
    omega⟩

/-- The public interval width is the difference of its two clipped endpoints. -/
theorem pieceWidth_eq_bounds (hg : 0 < g) (c : Pieces start g link) :
    pieceWidth start g c = (pieceBounds start g c).2 - (pieceBounds start g c).1 := by
  let lo := (pieceBounds start g c).1
  let hi := (pieceBounds start g c).2
  let E : Fin (hi-lo) ≃ ↥(pieceOffsets start g c) := {
    toFun j := ⟨intervalBit start g c j,(mem_pieceBounds _ _ hg _ _).mpr (by
      change lo ≤ lo+j.val ∧ lo+j.val < hi
      have := j.isLt
      omega)⟩
    invFun j := ⟨j.val.val-lo,by
      have h := (mem_pieceBounds _ _ hg _ _).mp j.property
      change lo ≤ j.val.val ∧ j.val.val < hi at h
      omega⟩
    left_inv j := Fin.ext (by change lo+j.val-lo = j.val; omega)
    right_inv j := Subtype.ext (Fin.ext (by
      have h := (mem_pieceBounds _ _ hg _ _).mp j.property
      change lo ≤ j.val.val ∧ _ at h
      change lo + (j.val.val-lo) = j.val.val
      omega)) }
  simpa only [pieceWidth,Fintype.card_fin,Fintype.card_coe] using (Fintype.card_congr E).symm

/-- The `j`th shared bit is located by a single addition to the clipped start. -/
theorem pieceOffset_eq_start_add (hg : 0 < g) (c : Pieces start g link) (j : Fin (pieceWidth start g c)) :
    (pieceOffset start g c j).val = (pieceBounds start g c).1 + j.val := by
  let next (i : Fin (pieceWidth start g c)) := intervalBit start g c (Fin.cast (pieceWidth_eq_bounds _ _ hg c) i)
  have belongs (i : Fin (pieceWidth start g c)) : next i ∈ pieceOffsets start g c := by
    apply (mem_pieceBounds _ _ hg _ _).mpr
    change (pieceBounds start g c).1 ≤ (pieceBounds start g c).1+i.val ∧
      (pieceBounds start g c).1+i.val < (pieceBounds start g c).2
    have hi := i.isLt
    have he := pieceWidth_eq_bounds start g hg c
    omega
  have mono : StrictMono next := fun _ _ h => Nat.add_lt_add_left h _
  have he := Finset.orderEmbOfFin_unique (s := pieceOffsets start g c) rfl belongs mono
  exact congrArg Fin.val (congrFun he j).symm

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end
