-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import OAI.Fused.B0045
import OAI.Fused.B0044
import Mathlib.Tactic
import Mathlib.Analysis.Normed.Module.Basic
import OAI.Fused.B0043x0
import Mathlib.Analysis.Normed.Affine.Isometry
import OAI.Fused.B0042x3
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import OAI.Fused.B0046x1
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic.Linarith
import OAI.Fused.B0040
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

-- SOURCE OAI.LinearAlgebra.SpectralBooks.PermutationCover
section
/-! # Covering ordered pairs by permutations

The counting argument in the permutation-stretch lemma applies to any finite
transitive action. We count lists missing each prescribed ordered pair and
take a union bound before retaining the distinct entries of a successful list.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Finset

variable (G X : Type*) [Group G] [Fintype G] [Fintype X] [MulAction G X]
    [MulAction.IsPretransitive G X]

/-- The number of group elements sending a fixed point to a given target
times the size of the homogeneous space is the order of the group. -/
theorem card_smul_fiber_mul_card (x y : X) [DecidableEq X] :
    Fintype.card {g : G // g • x = y} * Fintype.card X = Fintype.card G := by
  classical
  have h (z : X) :
      Fintype.card {g : G // g • x = z} = Fintype.card {g : G // g • x = y} := by
    obtain ⟨t, ht⟩ := MulAction.exists_smul_eq G z y
    exact Fintype.card_congr ((Equiv.mulLeft t).subtypeEquiv (fun g => by
      change g • x = z ↔ (t * g) • x = y
      rw [mul_smul, ← ht]
      exact (MulAction.injective t).eq_iff.symm))
  have hsum := Fintype.card_congr (Equiv.sigmaFiberEquiv (fun g : G => g • x))
  rw [Fintype.card_sigma] at hsum
  simpa [h, mul_comm] using hsum

/-- If the union bound for lists of length `M` is strictly less than one,
there is a set of at most `M` group elements carrying every point to every
other point. -/
theorem exists_action_cover_of_missedPairs_lt_one [Nonempty X] (M : ℕ)
    (hM : (Fintype.card X : ℝ)^2 * (1 - 1 / (Fintype.card X : ℝ))^M < 1) :
    ∃ P : Finset G, P.card ≤ M ∧ ∀ x y : X, ∃ g ∈ P, g • x = y := by
  classical
  let N : ℝ := Fintype.card X
  let Q : ℝ := Fintype.card G
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (Fintype.card_pos (α := X))
  have hQ : 0 < Q := by dsimp [Q]; exact_mod_cast (Fintype.card_pos (α := G))
  let misses (p : X × X) : Finset G := univ.filter (fun g => g • p.1 ≠ p.2)
  have hmisses (p : X × X) : ((misses p).card : ℝ) = Q * (1 - 1 / N) := by
    let good := Fintype.card {g : G // g • p.1 = p.2}
    have hgood : (good : ℝ) * N = Q := by
      dsimp [good, N, Q]
      exact_mod_cast card_smul_fiber_mul_card G X p.1 p.2
    have htotal : good + (misses p).card = Fintype.card G := by
      simpa [good, misses, Fintype.card_subtype] using
        (card_filter_add_card_filter_not (s := univ) (fun g : G => g • p.1 = p.2))
    have ht : (good : ℝ) + (misses p).card = Q := by dsimp [Q]; exact_mod_cast htotal
    field_simp [hN.ne']
    nlinarith [congrArg (fun t : ℝ => t * N) ht]
  let bad (p : X × X) : Finset (Fin M → G) := Fintype.piFinset (fun _ => misses p)
  have hbad (p : X × X) : ((bad p).card : ℝ) = (Q * (1 - 1 / N))^M := by
    rw [show (bad p).card = (misses p).card ^ M from Fintype.card_piFinset_const _ _, Nat.cast_pow,
      hmisses]
  have hcount : (((univ.biUnion bad).card : ℕ) : ℝ) ≤ N^2 * (Q * (1 - 1 / N))^M := by
    calc
      _ ≤ ((∑ p, (bad p).card : ℕ) : ℝ) := by exact_mod_cast card_biUnion_le
      _ = _ := by simp [Nat.cast_sum, hbad, Fintype.card_prod, N, pow_two]
  have hall : (univ.biUnion bad).card < Fintype.card (Fin M → G) := by
    have hp : 0 < Q^M := pow_pos hQ _
    change N^2 * (1 - 1 / N)^M < 1 at hM
    have hlt : (((univ.biUnion bad).card : ℕ) : ℝ) < Q^M := calc
      _ ≤ _ := hcount
      _ = (N^2 * (1 - 1 / N)^M) * Q^M := by rw [mul_pow]; ring
      _ < Q^M := by simpa using mul_lt_mul_of_pos_right hM hp
    rw [Fintype.card_pi_const]
    dsimp [Q] at hlt
    exact_mod_cast hlt
  obtain ⟨f, hf⟩ : ∃ f, f ∉ univ.biUnion bad := by
    by_contra! h
    exact (card_lt_iff_ne_univ _).mp hall (eq_univ_of_forall h)
  refine ⟨univ.image f, ?_, fun x y => ?_⟩
  · simpa using card_image_le (s := univ) (f := f)
  · have hxy : f ∉ bad (x,y) := fun h => hf (mem_biUnion.mpr ⟨(x,y), mem_univ _, h⟩)
    have hex : ∃ j, f j • x = y := by
      by_contra! h
      exact hxy (Fintype.mem_piFinset.mpr (fun i => mem_filter.mpr ⟨mem_univ _, h i⟩))
    obtain ⟨j, hj⟩ := hex
    exact ⟨f j, mem_image_of_mem f (mem_univ _), hj⟩

/-- The cover size in the proof of the permutation-stretch lemma, with the
manuscript's base-two logarithm. -/
theorem exists_small_action_cover [Nonempty X] :
    ∃ P : Finset G,
      P.card ≤ ⌈3 * (Fintype.card X : ℝ) * Real.logb 2 (2 * (Fintype.card X : ℝ))⌉₊ ∧
      ∀ x y : X, ∃ g ∈ P, g • x = y :=
  exists_action_cover_of_missedPairs_lt_one G X _ (missedPairs_lt_one _ Fintype.card_pos)

/-- The small cover consists of actual coordinate permutations of a prescribed
word type. Constant letter counts give the balanced words of the manuscript. -/
theorem exists_word_permutation_cover (ι α : Type*) [Fintype ι] [Fintype α] [DecidableEq α]
    (counts : α → ℕ) [Nonempty (WordsOfContent ι α counts)] :
    let N := Fintype.card (WordsOfContent ι α counts)
    ∃ P : Finset (Equiv.Perm ι), P.card ≤ ⌈3 * (N : ℝ) * Real.logb 2 (2 * (N : ℝ))⌉₊ ∧
      ∀ x y : WordsOfContent ι α counts, ∃ π ∈ P, ∀ i, x.1 (π.symm i) = y.1 i := by
  classical
  obtain ⟨P, hc, h⟩ := exists_small_action_cover (Equiv.Perm ι) (WordsOfContent ι α counts)
  refine ⟨P, hc, fun x y => ?_⟩
  obtain ⟨π, hπ, hxy⟩ := h x y
  exact ⟨π, hπ, fun i => congrArg (fun w : WordsOfContent ι α counts => w.1 i) hxy⟩

open Filter
open scoped Topology

/-- The balanced-word permutation covers in the stretch argument. Along the
multiples `m = R * k`, their base-two logarithms divided by `m` tend to
`log₂ R`. The covering equation has the orientation used in the restriction
at the common site. -/
theorem exists_balanced_permutation_covers {R : ℕ} (hR : 0 < R) :
    ∃ P : (k : ℕ) → Finset (Equiv.Perm (Fin (R * k))),
      (∀ k (i j : BalancedWords R k), ∃ π ∈ P k, j.1 ∘ π = i.1) ∧
      Tendsto (fun k : ℕ => Real.logb 2 (P k).card / ((R : ℝ) * k)) atTop (𝓝 (Real.logb 2 R)) := by
  classical
  let W := BalancedWords R
  have hpos (k : ℕ) : 0 < Fintype.card (W k) := Nat.pos_of_mul_pos_right
    ((card_balancedWords_mul_factorial R k) ▸ Nat.factorial_pos _)
  let (k : ℕ) : Nonempty (W k) := Fintype.card_pos_iff.mp (hpos k)
  choose P hsize hcover using
    (fun k : ℕ => exists_small_action_cover (Equiv.Perm (Fin (R * k))) (W k))
  refine ⟨P, ?_, ?_⟩
  · intro k i j
    obtain ⟨π, hπ, eq⟩ := hcover k i j
    refine ⟨π, hπ, funext fun t => ?_⟩
    have ht := (congrArg (fun w : W k => w.1 (π t)) eq).symm
    change j.1 (π t) = i.1 (π.symm (π t)) at ht
    simpa using ht
  · have hlo (k : ℕ) : Fintype.card (W k) ≤ (P k).card := by
      let x : W k := Classical.choice (Fintype.card_pos_iff.mp (hpos k))
      have hsurj : Function.Surjective (fun p : P k => p.1 • x) := by
        intro y
        obtain ⟨p, hp, h⟩ := hcover k x y
        exact ⟨⟨p, hp⟩, h⟩
      simpa using Fintype.card_le_of_surjective _ hsurj
    have htop : Tendsto (fun k : ℕ => R * k) atTop atTop := by
      exact tendsto_atTop_mono (f := fun k : ℕ => k) (fun k => Nat.le_mul_of_pos_left k hR) tendsto_id
    have herr := (tendsto_permutationCover_error R).comp htop
    let A : ℝ := Real.logb 2 (4 * (1 + Real.logb 2 R))
    have hupper : Tendsto (fun k : ℕ => Real.logb 2 R +
        (A + Real.logb 2 (R * k : ℕ)) / (R * k : ℕ)) atTop (𝓝 (Real.logb 2 R)) := by
      simpa [A, Function.comp_def] using (tendsto_const_nhds (x := Real.logb 2 R)).add herr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_logb_card_balancedWords_div_length hR) hupper
    · filter_upwards with k
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hpos k)
        (by exact_mod_cast hlo k)
    · filter_upwards [eventually_gt_atTop 0] with k hk
      have hlen : 0 < (R : ℝ) * (k : ℝ) := by positivity
      have h := permutationCover_logb_le hR (Nat.mul_pos hR hk) (hpos k)
        ((hpos k).trans_le (hlo k)) (card_balancedWords_le R k) (hsize k)
      apply (div_le_iff₀ hlen).mpr
      push_cast at h ⊢
      dsimp only [A]
      field_simp
      linarith

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StretchLimit
section
/-! # Passing to the limit in the permutation stretch

The two upper bounds on the selected summand apply to the same word. After
adding the first with weight `λ` to the second, the sum of the prices of the
letters is bounded by length times the highest letter price. This makes the
bound uniform in the choice of word and permits the limit in Lemma `stretch`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Real
open scoped BigOperators Topology

/-- The selected summand estimates of the permutation stretch imply the
ordinary-sum bound for the combined price `λ a + b + c`. Here `bc` is `b+c`,
`N` is the balanced-word count, and `M` counts the covering permutations.
The word length runs through the multiples `R * k` of the alphabet size. -/
theorem permutationStretch_sum_bound {R L : ℕ} (hR : 0 < R) (hL : 0 < L)
    {lam D E aX bcX : ℝ} (hlam : 0 ≤ lam)
    (a bc : Fin L → ℝ) (N M : ℕ → ℕ)
    (hincrement : bcX = aX + E * logb 2 R)
    (hN : Tendsto (fun k : ℕ ↦ logb 2 (N k) / ((R : ℝ) * k)) atTop (𝓝 (logb 2 R)))
    (hM : Tendsto (fun k : ℕ ↦ logb 2 (M k) / ((R : ℝ) * k)) atTop (𝓝 (logb 2 R)))
    (hselect : ∀ k : ℕ, 0 < k → ∃ (w : Fin (R * k) → Fin L) (z : ℝ),
      (R : ℝ) * k * (aX - D * logb 2 R) + (D + E) * logb 2 (N k) ≤
        z + D * ((R : ℝ) * k) * logb 2 L ∧
      z ≤ (∑ j, a (w j)) + E * logb 2 (M k) ∧
      z ≤ (∑ j, bc (w j)) + E * ((R : ℝ) * k) * logb 2 L) :
    ∃ i : Fin L, lam * aX + bcX ≤ lam * a i + bc i + ((lam + 1) * D + E) * logb 2 L := by
  classical
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun l => lam * a l + bc l)
    Finset.univ_nonempty
  refine ⟨i, ?_⟩
  let P := aX - D * logb 2 R
  let bound (k : ℕ) := (lam + 1) *
      (P + (D + E) * (logb 2 (N k) / ((R : ℝ) * k)) - D * logb 2 L) -
      lam * E * (logb 2 (M k) / ((R : ℝ) * k)) - E * logb 2 L
  have hbound : ∀ᶠ k : ℕ in atTop, bound k ≤ lam * a i + bc i := by
    filter_upwards [eventually_gt_atTop 0] with k hk
    obtain ⟨w, z, hlow, ha, hbc⟩ := hselect k hk
    have hlength : 0 < (R : ℝ) * k := by positivity
    have hwords : lam * (∑ j, a (w j)) + (∑ j, bc (w j)) ≤
        ((R : ℝ) * k) * (lam * a i + bc i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      calc
        _ ≤ ∑ _j : Fin (R * k), (lam * a i + bc i) :=
          Finset.sum_le_sum fun j _ => hi (w j) (Finset.mem_univ _)
        _ = _ := by simp [mul_add]
    change (R : ℝ) * k * P + _ ≤ _ at hlow
    apply (mul_le_mul_iff_right₀ hlength).mp
    dsimp only [bound]
    have hcancel : (logb 2 (N k) / ((R : ℝ) * k)) * ((R : ℝ) * k) = logb 2 (N k) :=
      div_mul_cancel₀ _ hlength.ne'
    linarith only [hwords, hbc, mul_le_mul_of_nonneg_left ha hlam,
      mul_le_mul_of_nonneg_left hlow (show 0 ≤ lam + 1 by positivity),
      congrArg (fun x => lam * E * x) (div_mul_cancel₀ (logb 2 (M k)) hlength.ne'),
      congrArg (fun x => (lam + 1) * (D + E) * x) hcancel]
  have hlim : Tendsto bound atTop (𝓝 ((lam + 1) * (P + (D + E) * logb 2 R - D * logb 2 L) -
      lam * E * logb 2 R - E * logb 2 L)) := by
    dsimp only [bound]
    exact (((((hN.const_mul (D + E)).const_add P).sub_const (D * logb 2 L)).const_mul
      (lam + 1)).sub (hM.const_mul (lam * E))).sub_const _
  have hfinal := le_of_tendsto hlim hbound
  dsimp only [P] at hfinal
  linarith only [hfinal, hincrement]

/-- Apply the stretch limit to the actual balanced words and their coordinate
permutation covers. For every cover it suffices to establish the three finite
price estimates for one common product word. -/
theorem permutationStretch_sum_bound_of_covers {R L : ℕ} (hR : 0 < R) (hL : 0 < L)
    {lam D E aX bcX : ℝ} (hlam : 0 ≤ lam) (a bc : Fin L → ℝ)
    (hincrement : bcX = aX + E * logb 2 R)
    (hselect : ∀ k : ℕ, 0 < k → ∀ P : Finset (Equiv.Perm (Fin (R * k))),
      (∀ i j : BalancedWords R k, ∃ perm ∈ P, j.1 ∘ perm = i.1) →
      ∃ (w : Fin (R * k) → Fin L) (z : ℝ),
        (R : ℝ) * k * (aX - D * logb 2 R) +
            (D + E) * logb 2 (Fintype.card (BalancedWords R k)) ≤
          z + D * ((R : ℝ) * k) * logb 2 L ∧
        z ≤ (∑ j, a (w j)) + E * logb 2 P.card ∧
        z ≤ (∑ j, bc (w j)) + E * ((R : ℝ) * k) * logb 2 L) :
    ∃ i : Fin L, lam * aX + bcX ≤ lam * a i + bc i + ((lam + 1) * D + E) * logb 2 L := by
  obtain ⟨P, hcover, hlimit⟩ := exists_balanced_permutation_covers hR
  exact permutationStretch_sum_bound hR hL hlam a bc
    (fun k => Fintype.card (BalancedWords R k)) (fun k => (P k).card) hincrement
    (tendsto_logb_card_balancedWords_div_length hR) hlimit
    (fun k hk => hselect k hk (P k) (hcover k))

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PatchPrice
section
/-! # Prices on a Euclidean patch and their infinitesimal limits

The synchronized convexity inequality can be used within a bounded patch.
At an interior point every fixed finite configuration lies in the patch
after a sufficiently small dilation.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter Set
open scoped Classical Topology

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Joint convexity of placed prices when all the endpoints belong to a patch. -/
def JointlyConvexPriceOn (C : Set E) (δ : Finset E → ℝ) : Prop :=
  ∀ (P : Finset (E × E)), P.Nonempty → (∀ p ∈ P, p.1 ∈ C ∧ p.2 ∈ C) →
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      δ (P.image fun p ↦ a • p.1 + b • p.2) ≤
        a * δ (P.image Prod.fst) + b * δ (P.image Prod.snd)

/-- All rescaled finite prices at the same point have the specified limits. -/
def IsTangentPriceAt (δ : Finset E → ℝ) (y : E) (D : Finset E → ℝ) : Prop :=
  ∀ S : Finset E, S.Nonempty → Tendsto (fun h : ℝ ↦ δ (S.image (fun w ↦ y + h • w)) / h)
    (𝓝[>] 0) (𝓝 (D S))

theorem eventually_patch_image_subset {C : Set E} {y : E} (hy : y ∈ interior C) (S : Finset E) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), (S.image (fun w ↦ y + h • w) : Set E) ⊆ C := by
  have hx (x : E) : Tendsto (fun h : ℝ ↦ y + h • x) (𝓝[>] (0 : ℝ)) (𝓝 y) := by
    have hc : Continuous (fun h : ℝ ↦ y + h • x) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [(eventually_all_finset S).mpr fun x _ ↦ (hx x) (mem_interior_iff_mem_nhds.mp hy)]
    with h hh
  intro z hz
  obtain ⟨x, hx', rfl⟩ := Finset.mem_image.mp hz
  exact hh x hx'

/-- Synchronized interpolation specializes to convexity in the dilation parameter
on any interval for which the dilated sites stay in the patch. -/
theorem JointlyConvexPriceOn.convexOn_dilation {C : Set E} {δ : Finset E → ℝ}
    (hc : JointlyConvexPriceOn C δ) (S : Finset E) (hS : S.Nonempty) (y : E) {I : Set ℝ}
    (hI : Convex ℝ I) (hloc : ∀ t ∈ I, ∀ x ∈ S, y + t • x ∈ C) :
    ConvexOn ℝ I (fun t ↦ δ (S.image (fun x ↦ y + t • x))) := by
  refine ⟨hI, ?_⟩
  intro t ht s hs a b ha hb hab
  let P := S.image (fun x ↦ (y + t • x, y + s • x))
  have hP : ∀ p ∈ P, p.1 ∈ C ∧ p.2 ∈ C := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨hloc t ht x hx, hloc s hs x hx⟩
  have h := hc P (hS.image _) hP a b ha hb hab
  have haff (x : E) : a • (y + t • x) + b • (y + s • x) = y + (a * t + b * s) • x := by
    rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul,
      hab, one_smul, add_smul]
  simpa only [P, Finset.image_image, Function.comp_def, haff, smul_eq_mul] using h

/-- The tangent price exists simultaneously on all finite configurations at an
interior point. Nonnegativity bounds the convex secant slopes from below. -/
theorem exists_tangentPriceAt {C : Set E} {δ : Finset E → ℝ} (hc : JointlyConvexPriceOn C δ)
    {y : E} (hy : y ∈ interior C) (hy0 : δ {y} = 0)
    (hnonneg : ∀ (S : Finset E), S.Nonempty → (S : Set E) ⊆ C → 0 ≤ δ S) :
    ∃ D : Finset E → ℝ, IsTangentPriceAt δ y D := by
  have hex (S : Finset E) (hS : S.Nonempty) :
      ∃ l : ℝ, 0 ≤ l ∧ Tendsto (fun h : ℝ ↦ δ (S.image (fun w ↦ y + h • w)) / h)
        (𝓝[>] 0) (𝓝 l) := by
    obtain ⟨R, hR, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (eventually_patch_image_subset hy S)
    have hI (t : ℝ) (ht : t ∈ Icc 0 R) : (S.image (fun x ↦ y + t • x) : Set E) ⊆ C := by
      rcases ht.1.eq_or_lt with h | h
      · subst t
        simpa [Finset.image_const hS] using interior_subset hy
      · exact hsub ⟨h, ht.2⟩
    apply exists_tangentPrice hR (hc.convexOn_dilation S hS y (convex_Icc _ _)
      (fun t ht x hx ↦ hI t ht (Finset.mem_image_of_mem _ hx)))
    · simpa [Finset.image_const hS] using hy0
    · exact fun t ht ↦ hnonneg _ (hS.image _) (hI t ht)
  refine ⟨fun S ↦ if hS : S.Nonempty then (hex S hS).choose else 0, ?_⟩
  intro S hS
  simpa [hS] using (hex S hS).choose_spec.2

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.TangentProperties
section
/-! # Structural properties of tangent diagonal prices

Blowing up a patch at an interior point preserves its finite price
inequalities and makes the limiting price homogeneous.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open Filter
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    {δ D : Finset E → ℝ} {y : E}

theorem IsTangentPriceAt.monotone (ht : IsTangentPriceAt δ y D) (hy : y ∈ interior C)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → (T : Set E) ⊆ C → δ S ≤ δ T)
    ⦃S T : Finset E⦄ (hS : S.Nonempty) (hST : S ⊆ T) : D S ≤ D T := by
  apply le_of_tendsto_of_tendsto (ht S hS) (ht T (hS.mono hST))
  filter_upwards [self_mem_nhdsWithin, eventually_patch_image_subset hy T] with h (hh : 0 < h) hTC
  apply div_le_div_of_nonneg_right _ hh.le
  exact hmono (hS.image _) (Finset.image_subset_image hST) hTC

theorem IsTangentPriceAt.intersectingSubmodular (ht : IsTangentPriceAt δ y D)
    (hy : y ∈ interior C)
    (hsubmod : ∀ ⦃A B : Finset E⦄, (A : Set E) ⊆ C → (B : Set E) ⊆ C → (A ∩ B).Nonempty →
      δ (A ∪ B) + δ (A ∩ B) ≤ δ A + δ B) :
    IntersectingSubmodular D := by
  intro A B hI
  have hA := hI.mono Finset.inter_subset_left
  have hB := hI.mono Finset.inter_subset_right
  have hU := hA.mono (Finset.subset_union_left (s₂ := B))
  apply le_of_tendsto_of_tendsto ((ht _ hU).add (ht _ hI)) ((ht _ hA).add (ht _ hB))
  filter_upwards [self_mem_nhdsWithin, eventually_patch_image_subset hy A,
    eventually_patch_image_subset hy B] with h (hh : 0 < h) hAC hBC
  let g := fun x : E ↦ y + h • x
  have hinj : Function.Injective g := (add_right_injective y).comp (smul_right_injective E hh.ne')
  have heq := Finset.image_inter A B hinj
  have hsub := hsubmod hAC hBC (heq ▸ hI.image g)
  simp only [← add_div]
  apply div_le_div_of_nonneg_right _ hh.le
  change δ ((A ∪ B).image g) + δ ((A ∩ B).image g) ≤ _
  rw [Finset.image_union, heq]
  exact hsub

theorem IsTangentPriceAt.jointlyConvex (ht : IsTangentPriceAt δ y D)
    (hy : y ∈ interior C) (hj : JointlyConvexPriceOn C δ) : JointlyConvexPrice D := by
  intro P hP a b ha hb hab
  let M (p : E × E) := a • p.1 + b • p.2
  apply le_of_tendsto_of_tendsto (ht (P.image M) (hP.image _))
    (((ht (P.image Prod.fst) (hP.image _)).const_mul a).add
      ((ht (P.image Prod.snd) (hP.image _)).const_mul b))
  filter_upwards [self_mem_nhdsWithin, eventually_patch_image_subset hy (P.image Prod.fst),
    eventually_patch_image_subset hy (P.image Prod.snd)] with h (hh : 0 < h) h₁ h₂
  let g := fun x : E ↦ y + h • x
  let mapPair := fun p : E × E ↦ (g p.1, g p.2)
  have hin : ∀ p ∈ P.image mapPair, p.1 ∈ C ∧ p.2 ∈ C := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨h₁ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hq)),
      h₂ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hq))⟩
  have hineq := hj (P.image mapPair) (hP.image _) hin a b ha hb hab
  have hmap (p : E × E) : a • (g p.1) + b • (g p.2) = g (M p) := by
    dsimp [g, M]
    rw [smul_add, smul_add, smul_add, smul_comm a h, smul_comm b h]
    calc
      _ = (a • y + b • y) + (h • a • p.1 + h • b • p.2) := by abel
      _ = _ := by rw [← add_smul, hab, one_smul]
  simp only [Finset.image_image, Function.comp_def, mapPair, hmap] at hineq
  change δ ((P.image M).image g) / _ ≤ a * (δ ((P.image Prod.fst).image g) / _) +
    b * (δ ((P.image Prod.snd).image g) / _)
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ hh.le
  simpa only [Finset.image_image, Function.comp_def] using hineq

theorem IsTangentPriceAt.homogeneous (ht : IsTangentPriceAt δ y D)
    (S : Finset E) (hS : S.Nonempty) (t : ℝ) (htpos : 0 < t) :
    D (S.image (t • ·)) = t * D S := by
  have hlim := tangentPrice_rescale (f := fun h : ℝ ↦ δ (S.image fun x ↦ y + h • x))
    (ht S hS) htpos
  apply tendsto_nhds_unique (ht _ (hS.image _))
  simpa only [Finset.image_image, Function.comp_def, smul_smul, mul_comm t] using hlim

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PatchHull
section
/-! # Finite convex hulls inside a patch

Keeping all occupied sites fixed and moving one extra index along a straight
segment yields the convexity of its price sublevel within the patch.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    {δ : Finset E → ℝ}

theorem JointlyConvexPriceOn.price_insert_of_mem_convexHull (hj : JointlyConvexPriceOn C δ)
    (hc : Convex ℝ C)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → (T : Set E) ⊆ C → δ S ≤ δ T)
    (S : Finset E) (hS : S.Nonempty) (hSC : (S : Set E) ⊆ C)
    {z : E} (hz : z ∈ convexHull ℝ (S : Set E)) : δ (insert z S) = δ S := by
  have hzC := convexHull_min hSC hc hz
  have hsub : (↑(insert z S) : Set E) ⊆ C := by
    rw [Finset.coe_insert]
    exact Set.insert_subset hzC hSC
  refine le_antisymm ?_ (hmono hS (Finset.subset_insert _ _) hsub)
  let L := {w : E | δ (insert w S) ≤ δ S}
  have hSL : (S : Set E) ⊆ C ∩ L := fun x hx ↦ ⟨hSC hx, by simp [L, Finset.insert_eq_of_mem hx]⟩
  suffices hCL : Convex ℝ (C ∩ L) from (convexHull_min hSL hCL hz).2
  intro x hx y hy a b ha hb hab
  refine ⟨hc hx.1 hy.1 ha hb hab, ?_⟩
  let P := S.image (fun s ↦ (s, s))
  have hin : ∀ p ∈ insert (x,y) P, p.1 ∈ C ∧ p.2 ∈ C := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨hx.1, hy.1⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨hSC hs, hSC hs⟩
  have h := hj (insert (x,y) P) (Finset.insert_nonempty _ _) hin a b ha hb hab
  have hid (s : E) : a • s + b • s = s := by rw [← add_smul, hab, one_smul]
  simp [P, Finset.image_image, Function.comp_def, hid] at h
  change δ (insert (a • x + b • y) S) ≤ δ S
  calc
    _ ≤ a * δ (insert x S) + b * δ (insert y S) := h
    _ ≤ a * δ S + b * δ S := add_le_add
      (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
    _ = _ := by rw [← add_mul, hab, one_mul]

theorem JointlyConvexPriceOn.price_union_of_subset_convexHull (hj : JointlyConvexPriceOn C δ)
    (hc : Convex ℝ C)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → (T : Set E) ⊆ C → δ S ≤ δ T)
    (S T : Finset E) (hS : S.Nonempty) (hSC : (S : Set E) ⊆ C)
    (hT : (T : Set E) ⊆ convexHull ℝ (S : Set E)) : δ (S ∪ T) = δ S := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert z T hz ih =>
    have hT' : (T : Set E) ⊆ convexHull ℝ (S : Set E) :=
      fun _ hy ↦ hT (Finset.mem_insert_of_mem hy)
    have hsub : (S : Set E) ⊆ ↑(S ∪ T) := Finset.subset_union_left
    have hUC : (↑(S ∪ T) : Set E) ⊆ C := by
      simpa only [Finset.coe_union] using Set.union_subset hSC (hT'.trans (convexHull_min hSC hc))
    rw [Finset.union_insert, hj.price_insert_of_mem_convexHull hc hmono _
      (hS.mono Finset.subset_union_left) hUC (convexHull_mono hsub (hT (Finset.mem_insert_self z T))),
      ih hT']

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.EuclideanPrice
section
/-! # Diagonal price inequalities on an embedded Euclidean patch

These properties are the inputs to the geometric part of the flat
diagonal law. Joint convexity and the metric bounds are only needed within
the embedded patch. Monotonicity and intersecting submodularity are properties
of the price on finite collections of sites.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open scoped Classical

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure DiagonalPriceLawsOn (C : Set E) (δ : Finset E → ℝ) : Prop where
  monotone : Monotone δ
  submodular : IntersectingSubmodular δ
  jointlyConvex : JointlyConvexPriceOn C δ
  wire : ∀ a ∈ C, ∀ b ∈ C, δ {a, b} = dist a b
  triangle_le : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, δ {a, b, c} ≤
    (dist a b + dist b c + dist c a) / 2

namespace DiagonalPriceLawsOn

variable {C : Set E} {δ : Finset E → ℝ} (H : DiagonalPriceLawsOn C δ)

include H

theorem mono_patch {C' : Set E} (h : C' ⊆ C) : DiagonalPriceLawsOn C' δ where
  monotone := H.monotone
  submodular := H.submodular
  jointlyConvex P hP hPC := H.jointlyConvex P hP fun p hp ↦ ⟨h (hPC p hp).1, h (hPC p hp).2⟩
  wire a ha b hb := H.wire a (h ha) b (h hb)
  triangle_le a ha b hb c hc := H.triangle_le a (h ha) b (h hb) c (h hc)

theorem singleton {a : E} (ha : a ∈ C) : δ {a} = 0 := by
  simpa using H.wire a ha a ha

theorem pair {a b : E} (ha : a ∈ C) (hb : b ∈ C) : δ {a,b} = dist a b := by
  exact H.wire a ha b hb

theorem nonneg (S : Finset E) (hS : S.Nonempty) (hSC : (S : Set E) ⊆ C) : 0 ≤ δ S := by
  obtain ⟨x, hx⟩ := hS
  exact (H.singleton (hSC hx)).symm.le.trans (H.monotone (Finset.singleton_subset_iff.mpr hx))

end DiagonalPriceLawsOn

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PatchPullback
section
/-! # Restricting finite prices to an affine subspace -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open scoped Classical

/-- Intersecting submodularity pulls back along an injection of sites. -/
theorem IntersectingSubmodular.pullback {E F : Type*} [DecidableEq E] [DecidableEq F]
    {δ : Finset F → ℝ} (h : IntersectingSubmodular δ) (f : E → F) (hf : Function.Injective f) :
    IntersectingSubmodular (fun S ↦ δ (S.image f)) := by
  intro A B hI
  simpa only [Finset.image_union, Finset.image_inter A B hf] using
    h (A := A.image f) (B := B.image f) (Finset.image_inter A B hf ▸ hI.image f)

/-- Monotonicity of prices is preserved under a relabeling or an identification of sites. -/
theorem monotone_price_image {E F : Type*} [DecidableEq F] {δ : Finset F → ℝ}
    (h : Monotone δ) (f : E → F) : Monotone (fun S : Finset E ↦ δ (S.image f)) :=
  fun _ _ hST ↦ h (Finset.image_subset_image hST)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Joint convexity pulls back by any affine map carrying the source patch into
the target patch. In particular this applies to an affine isometry onto the
affine span of a finite configuration. -/
theorem JointlyConvexPriceOn.pullback {C : Set E} {C' : Set F} {δ : Finset F → ℝ}
    (hj : JointlyConvexPriceOn C' δ) (f : E →ᵃ[ℝ] F) (hf : Set.MapsTo f C C') :
    JointlyConvexPriceOn C (fun S ↦ δ (S.image f)) := by
  intro P hP hPC a b ha hb hab
  let pair := fun p : E × E ↦ (f p.1, f p.2)
  have hmap : ∀ p ∈ P.image pair, p.1 ∈ C' ∧ p.2 ∈ C' := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨hf (hPC q hq).1, hf (hPC q hq).2⟩
  have h := hj (P.image pair) (hP.image _) hmap a b ha hb hab
  have hcomb (p : E × E) : f (a • p.1 + b • p.2) = a • f p.1 + b • f p.2 := by
    rw [show a = 1-b by linarith, ← AffineMap.lineMap_apply_module, ← AffineMap.lineMap_apply_module]
    exact f.apply_lineMap _ _ _
  simpa only [pair, Finset.image_image, Function.comp_def, hcomb] using h

/-- Restrict all the diagonal price laws along an affine isometric embedding. -/
theorem DiagonalPriceLawsOn.comp_affineIsometry {C : Set F} {δ : Finset F → ℝ}
    (H : DiagonalPriceLawsOn C δ) (f : E →ᵃⁱ[ℝ] F) :
    DiagonalPriceLawsOn (f ⁻¹' C) (fun S ↦ δ (S.image f)) where
  monotone := monotone_price_image H.monotone f
  submodular := H.submodular.pullback f f.injective
  jointlyConvex := H.jointlyConvex.pullback f.toAffineMap (fun _ hx ↦ hx)
  wire a ha b hb := by simpa using H.wire (f a) ha (f b) hb
  triangle_le := by
    intro a ha b hb c hc
    simpa using H.triangle_le (f a) ha (f b) hb (f c) hc

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PriceContinuity
section
/-! # Uniform support bounds control polytope prices

A fixed polytope containing the unit ball absorbs errors in support values.
Separation of a point from a finite convex hull detects inclusion by testing
against unit vectors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open scoped RealInnerProductSpace Classical Pointwise
open Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem mem_hull_of_forall_unit (T : Finset E) (hT : T.Nonempty) (x : E)
    (h : ∀ u : E, ‖u‖ = 1 → ∃ y ∈ convexHull ℝ (T : Set E), ⟪u, x⟫ ≤ ⟪u, y⟫) :
    x ∈ convexHull ℝ (T : Set E) := by
  by_contra hx
  obtain ⟨f, c, hf, hfx⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (T.finite_toSet.isClosed_convexHull ℝ) hx
  let w := (InnerProductSpace.toDual ℝ E).symm f
  have hw (y : E) : ⟪w, y⟫ = f y := InnerProductSpace.toDual_symm_apply
  have hpos : 0 < ‖w‖ := by
    by_contra! hn
    have hw0 := norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
    have hz (y : E) : f y = 0 := by simpa [hw0] using (hw y).symm
    obtain ⟨t, ht⟩ := hT
    exact (lt_irrefl (0 : ℝ)) (by simpa [hz] using (hf t (subset_convexHull ℝ _ ht)).trans hfx)
  obtain ⟨y, hy, hxy⟩ := h (‖w‖⁻¹ • w) (by simp [norm_smul, hpos.ne'])
  simp only [real_inner_smul_left, hw] at hxy
  exact (not_le.mpr ((hf y hy).trans hfx)) (le_of_mul_le_mul_left hxy (inv_pos.mpr hpos))

private theorem subset_hull_add_of_support_le (S T Q : Finset E) (hS : S.Nonempty)
    (hT : T.Nonempty) (hQ : Q.Nonempty)
    (hball : closedBall (0 : E) 1 ⊆ convexHull ℝ (Q : Set E))
    (ε : ℝ)
    (h : ∀ u ∈ sphere (0 : E) 1, support S hS u ≤ support T hT u + ε) :
    (S : Set E) ⊆ convexHull ℝ ((T + Q.image (ε • ·) : Finset E) : Set E) := by
  intro x hx
  apply mem_hull_of_forall_unit _ (hT.add (hQ.image _))
  intro u hu
  have hus : u ∈ sphere (0 : E) 1 := by simpa using hu
  obtain ⟨y, hy, hsup⟩ := T.exists_mem_eq_sup' hT (fun y ↦ ⟪u, y⟫)
  refine ⟨y + ε • u, ?_, ?_⟩
  · rw [Finset.coe_add, Finset.coe_image, convexHull_add]
    have hscale : ε • u ∈ convexHull ℝ ((fun y : E ↦ ε • y) '' (Q : Set E)) := by
      change ε • u ∈ convexHull ℝ (ε • (Q : Set E))
      rw [convexHull_smul]
      exact Set.smul_mem_smul_set (hball (sphere_subset_closedBall hus))
    exact Set.add_mem_add (subset_convexHull ℝ (T : Set E) hy) hscale
  · have hl : ⟪u, x⟫ ≤ support S hS u := S.le_sup' _ hx
    have hr : support T hT u = ⟪u, y⟫ := hsup
    simpa only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu,
      one_pow, mul_one, hr] using hl.trans (h u hus)

/-- Uniform support approximation on the unit sphere bounds the price error by
the same error times the price of a fixed polytope containing the unit ball. -/
theorem exists_price_lipschitz_of_jointConvex (δ : Finset E → ℝ)
    (hjoint : JointlyConvexPrice δ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hscale : ∀ (S : Finset E), S.Nonempty → ∀ r : ℝ, 0 < r →
      δ (S.image (r • ·)) = r * δ S) :
    ∃ C : ℝ, ∀ ε > 0, ∀ S T : Finset E, ∀ hS : S.Nonempty, ∀ hT : T.Nonempty,
      (∀ u ∈ sphere (0 : E) 1, |support S hS u - support T hT u| ≤ ε) →
          |δ S - δ T| ≤ C * ε := by
  obtain ⟨Q, hQball, _⟩ := (convex_closedBall (0 : E) 1).exists_subset_interior_convexHull_finset_of_isCompact
    (isCompact_closedBall _ _) (t := Set.univ) Filter.univ_mem
  have hball := hQball.trans interior_subset
  have hQ : Q.Nonempty := by
    by_contra! h
    subst Q
    simpa using hball (show (0 : E) ∈ closedBall 0 1 by simp)
  refine ⟨δ Q, ?_⟩
  intro ε he S T hS hT h
  have hdir (A B : Finset E) (hA : A.Nonempty) (hB : B.Nonempty)
      (hAB : ∀ u ∈ sphere (0 : E) 1, support A hA u ≤ support B hB u + ε) :
      δ A ≤ δ B + ε * δ Q := by
    let P := B + Q.image (ε • ·)
    have hP : P.Nonempty := hB.add (hQ.image _)
    have hsub := subset_hull_add_of_support_le A B Q hA hB hQ hball ε hAB
    calc
      δ A ≤ δ (P ∪ A) := hmono hA Finset.subset_union_right
      _ = δ P := price_union_of_subset_convexHull δ hjoint hmono P A hP hsub
      _ ≤ δ B + δ (Q.image (ε • ·)) := price_add_le_of_jointConvex δ hjoint hscale
        B _ hB (hQ.image _)
      _ = _ := by rw [hscale Q hQ ε he]
  have hST := hdir S T hS hT (fun u hu ↦ by linarith [(abs_le.mp (h u hu)).2])
  have hTS := hdir T S hT hS (fun u hu ↦ by linarith [(abs_le.mp (h u hu)).1])
  rw [mul_comm]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.WidthPartition
section
/-! # Splitting mean width over the maximizing sites

The normal cones cover all directions and have Gaussian-null pairwise overlaps.
This yields the sum of the marginal integrals at the end of the flat diagonal law.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Translate the sites so that the specified vertex is the origin. -/
def centeredSites (S : Finset E) (v : E) : Finset E := S.image (· - v)

theorem mem_normalConeAtZero_centeredSites (S : Finset E) (v u : E) :
    u ∈ normalConeAtZero (centeredSites S v) ↔ ∀ w ∈ S, ⟪u, w⟫ ≤ ⟪u, v⟫ := by
  simp [normalConeAtZero, centeredSites, inner_sub_right]

theorem sum_normalCone_indicators {S : Finset E} (h0 : 0 ∈ S) (u : E)
    (htie : ∀ x ∈ S, ∀ y ∈ S, ⟪u, x⟫ = ⟪u, y⟫ → x = y) :
    ∑ v ∈ S, (normalConeAtZero (centeredSites S v)).indicator (fun g ↦ max ⟪g, v⟫ 0) u =
      support S ⟨0, h0⟩ u := by
  obtain ⟨v, hv, hmax⟩ := Finset.exists_mem_eq_sup' (s := S) ⟨0, h0⟩ (fun x ↦ ⟪u, x⟫)
  change support S ⟨0, h0⟩ u = ⟪u, v⟫ at hmax
  have hu : ∀ w ∈ S, ⟪u, w⟫ ≤ ⟪u, v⟫ := fun w hw ↦
    (S.le_sup' (fun x ↦ ⟪u, x⟫) hw).trans_eq hmax
  rw [Finset.sum_eq_single_of_mem v hv]
  · rw [Set.indicator_of_mem ((mem_normalConeAtZero_centeredSites S v u).mpr hu)]
    exact (max_eq_left ((support_nonneg_of_zero_mem h0 u).trans_eq hmax)).trans hmax.symm
  · intro w hw hne
    apply Set.indicator_of_notMem
    intro h
    have hle := (mem_normalConeAtZero_centeredSites S w u).mp h v hv
    exact hne (htie w hw v hv (le_antisymm (hu w hw) hle))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Summing over all original sites gives the width exactly when the origin is
among the sites. The Gaussian hyperplanes on which the maximizer ties are null. -/
theorem sum_normalCone_marginals {S : Finset E} (h0 : 0 ∈ S) :
    ∑ v ∈ S, Real.sqrt (2 * Real.pi) *
      ∫ u in normalConeAtZero (centeredSites S v), max ⟪u, v⟫ 0 ∂stdGaussian E =
      meanWidth S ⟨0, h0⟩ := by
  rw [← Finset.mul_sum]
  unfold meanWidth
  congr 1
  simp_rw [← integral_indicator (measurableSet_normalConeAtZero _)]
  rw [← integral_finsetSum]
  · exact integral_congr_ae ((ae_no_ties S).mono fun u hu ↦ sum_normalCone_indicators h0 u hu)
  · intro v _
    exact ((IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const (𝕜 := ℝ) v |>.sup
      (integrable_const 0)).indicator (measurableSet_normalConeAtZero _)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.LocalPatch
section
/-!
# Local comparison at a site of a convex Euclidean patch

To estimate the increment when a new site separates from an old one, shrink
the configuration about the old site. The contracted points lie in its convex
hull. On dividing by the step size, the prices of the contracted configurations
converge to the tangent mean widths. Taking the dilation to infinity isolates
the directions that support the original site.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Normalized prices of translated and contracted finite configurations have
the specified Gaussian mean width as their tangent price at `y`. -/
def HasTangentMeanWidth (δ : Finset E → ℝ) (y : E) : Prop :=
  ∀ (U : Finset E) (hU : U.Nonempty),
    Tendsto (fun h : ℝ ↦ δ (U.image (fun w ↦ y + h • w)) / h)
      (𝓝[>] 0) (𝓝 (meanWidth U hU))

variable (δ : Finset E → ℝ)
  (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
  (hsub : IntersectingSubmodular δ)
  {S : Finset E}
  (hhull : ∀ T : Finset E, (T : Set E) ⊆ convexHull ℝ (S : Set E) →
    δ (S ∪ T) = δ S)

include hmono hsub hhull

omit [BorelSpace E] in
/-- At a fixed dilation `M`, the price increment at a site is bounded to
first order by the width increment of the centered dilate. -/
theorem eventually_price_increment_div_le_dilated {y : E} (hy : y ∈ S) (v : E)
    (htangent : HasTangentMeanWidth δ y) {M : ℝ} (hM : 0 < M) {ε : ℝ} (hε : 0 < ε) :
    let U := (centeredSites S y).image (M • ·)
    ∀ᶠ h in 𝓝[>] (0 : ℝ), (δ (insert (y + h • v) S) - δ S) / h ≤
      meanWidth (insert v U) (Finset.insert_nonempty _ _) -
      meanWidth U ((Finset.Nonempty.image (⟨y, hy⟩ : S.Nonempty) _).image _) + ε := by
  let U := (centeredSites S y).image (M • ·)
  have hU : U.Nonempty := (Finset.Nonempty.image (⟨y, hy⟩ : S.Nonempty) _).image _
  have hlim := (htangent (insert v U) (Finset.insert_nonempty _ _)).sub (htangent U hU)
  have happ := hlim.eventually_lt_const (lt_add_of_pos_right _ hε)
  filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr hM), happ] with h hh hbound
  let P := U.image (fun w ↦ y + h • w)
  have hPS : (P : Set E) ⊆ convexHull ℝ (S : Set E) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨w, hw, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
    rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
    rw [smul_smul]
    apply segment_subset_convexHull (s := (S : Set E)) hy ha
    rw [segment_eq_image']
    exact Set.mem_image_of_mem _ ⟨mul_nonneg hh.1.le hM.le, ((lt_div_iff₀ hM).mp hh.2).le⟩
  have hinc := price_increment_le_of_hull_patch δ hmono hsub hhull (hU.image _) hPS
    (y + h • v)
  simp only [Finset.image_insert, ← sub_div] at hbound
  exact (div_le_div_of_nonneg_right hinc hh.1.le).trans hbound.le

/-- Upper right marginal price at a site in terms of the positive part of the
motion projected onto directions supporting that site. -/
theorem eventually_price_increment_div_le_normalCone {y : E} (hy : y ∈ S)
    (v : E) (htangent : HasTangentMeanWidth δ y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), (δ (insert (y + h • v) S) - δ S) / h ≤
      Real.sqrt (2 * Real.pi) *
        (∫ u in normalConeAtZero (centeredSites S y), max ⟪u, v⟫ 0 ∂stdGaussian E) + ε := by
  have h0 : 0 ∈ centeredSites S y := Finset.mem_image.mpr ⟨y, hy, sub_self y⟩
  have hlim := tendsto_meanWidth_insert_smul_sub h0 v
  have happ := hlim.eventually_lt_const (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨M, hM, hnear⟩ := ((eventually_gt_atTop (0 : ℝ)).and happ).exists
  filter_upwards [eventually_price_increment_div_le_dilated δ hmono hsub hhull hy v htangent
    hM (half_pos hε)] with h hbound
  linarith

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.FlatPatch
section
/-! # Passing from interior tangent prices to the price of a Euclidean patch

At a positive dilation, the marginal bound at each occupied site involves its
normal cone. These cones partition the Gaussian directions up to null sets.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Dilation about the origin preserves the normal cone at the corresponding site. -/
theorem normalConeAtZero_centeredSites_smul (S : Finset E) (v : E) {t : ℝ} (ht : 0 < t) :
    normalConeAtZero (centeredSites (S.image (t • ·)) (t • v)) =
      normalConeAtZero (centeredSites S v) := by
  ext u
  simp [mem_normalConeAtZero_centeredSites, real_inner_smul_right, ht]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private def marginal (S : Finset E) (v : E) : ℝ :=
  Real.sqrt (2 * Real.pi) * ∫ u in normalConeAtZero (centeredSites S v),
    max ⟪u, v⟫ 0 ∂stdGaussian E

/-- The collective dilation increment is at most the sum of the individual
normal-cone marginals, even when several of the new sites coincide. -/
private theorem eventually_dilation_increment_div_le
    (δ : Finset E → ℝ) (hmono : Monotone δ) (hsub : IntersectingSubmodular δ)
    {S : Finset E} (h0 : 0 ∈ S) (t : ℝ)
    (hlocal : ∀ v ∈ S, ∀ ε > (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (δ (insert (t • v + h • v) (S.image (t • ·))) - δ (S.image (t • ·))) / h ≤
        marginal S v + ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (δ (S.image ((t + h) • ·)) - δ (S.image (t • ·))) / h ≤ meanWidth S ⟨0, h0⟩ + ε := by
  intro ε hε
  have hS : S.Nonempty := ⟨0, h0⟩
  have hcard : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  filter_upwards [self_mem_nhdsWithin, (eventually_all_finset S).mpr
    (fun v hv ↦ hlocal v hv (ε / S.card) (div_pos hε hcard))]
    with h (hh : 0 < h) hbound
  have hc := conditioning_image_le hmono hsub (hS.image (t • ·)) S ((t + h) • ·)
  calc
    _ ≤ (∑ v ∈ S, (δ (insert ((t + h) • v) (S.image (t • ·))) - δ (S.image (t • ·)))) / h :=
      div_le_div_of_nonneg_right (by linarith only [hc]) hh.le
    _ = ∑ v ∈ S, (δ (insert (t • v + h • v) (S.image (t • ·))) -
        δ (S.image (t • ·))) / h := by rw [Finset.sum_div]; simp_rw [add_smul]
    _ ≤ ∑ v ∈ S, (marginal S v + ε / S.card) := Finset.sum_le_sum hbound
    _ = meanWidth S ⟨0, h0⟩ + ε := by
      rw [Finset.sum_add_distrib, show ∑ v ∈ S, marginal S v = meanWidth S ⟨0, h0⟩ from
        sum_normalCone_marginals h0, Finset.sum_const, nsmul_eq_mul]
      field_simp

/-- The patch reduction of the flat diagonal law. Translate a relative interior
site to the origin and include it in `S`. The tangent hypothesis is used only at
strictly interior dilations of its vertices. The hull condition concerns the
dilated configurations inside the given patch. -/
theorem flatDiagonalLaw_of_tangentMeanWidth
    (δ : Finset E → ℝ) (hmono : Monotone δ) (hsub : IntersectingSubmodular δ)
    {S : Finset E} (h0 : 0 ∈ S) (hzero : δ {0} = 0)
    (hhull : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ T : Finset E,
      (T : Set E) ⊆ convexHull ℝ (S.image (t • ·) : Set E) →
      δ (S.image (t • ·) ∪ T) = δ (S.image (t • ·)))
    (hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ δ (S.image (t • ·))))
    (hcont : ContinuousOn (fun t : ℝ ↦ δ (S.image (t • ·))) (Icc 0 1))
    (htan : ∀ t ∈ Ico (0 : ℝ) 1, ∀ v ∈ S, HasTangentMeanWidth δ (t • v)) :
    δ S = meanWidth S ⟨0, h0⟩ := by
  have hS : S.Nonempty := ⟨0, h0⟩
  have htan₀ : HasTangentMeanWidth δ 0 := by simpa using htan 0 ⟨le_rfl, zero_lt_one⟩ 0 h0
  have h := convexPatch_price_eq_of_eventually_increment_le hconv hcont
    (by simpa [Finset.image_const hS] using hzero) (by simpa using htan₀ S hS) ?_
  · simpa using h
  · intro t ht
    apply eventually_dilation_increment_div_le δ hmono hsub h0 t
    intro v hv ε hε
    have hy := Finset.mem_image_of_mem (t • ·) hv
    have hlocal := eventually_price_increment_div_le_normalCone δ
      (fun _ _ _ h ↦ hmono h) hsub (hhull t ht) hy v
      (htan t ⟨ht.1.le, ht.2⟩ v hv) hε
    simpa only [marginal, normalConeAtZero_centeredSites_smul S v ht.1] using hlocal

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.TriangleWidth
section
/-! # Gaussian mean width of segments and triangles -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem normalized_integral_abs_inner (x : E) :
    Real.sqrt (2 * Real.pi) * ∫ u, |⟪u, x⟫| ∂(stdGaussian E) = 2 * ‖x‖ := by
  let L := innerSL ℝ x
  have hmap : (stdGaussian E).map L = (gaussianReal 0 1).map (‖x‖ * ·) := by
    rw [IsGaussian.map_eq_gaussianReal, gaussianReal_map_const_mul,
      integral_strongDual_stdGaussian, variance_dual_stdGaussian]
    simp [L, Real.toNNReal_of_nonneg (sq_nonneg ‖x‖)]
  have hi : (∫ u, |⟪u, x⟫| ∂(stdGaussian E)) =
      ‖x‖ * ∫ t : ℝ, |t| ∂(gaussianReal 0 1) := by
    calc
      _ = ∫ t : ℝ, |t| ∂((stdGaussian E).map L) := by
        rw [integral_map L.continuous.aemeasurable (by fun_prop)]
        simp only [L, innerSL_apply_apply, real_inner_comm x]
      _ = ∫ t : ℝ, |‖x‖ * t| ∂(gaussianReal 0 1) := by
        rw [hmap, integral_map (by fun_prop) (by fun_prop)]
      _ = _ := by simp [abs_mul, integral_const_mul]
  rw [hi, mul_left_comm, normalized_integral_abs_gaussianReal, mul_comm]

private theorem twice_range_of_three (a b c : ℝ) :
    2 * (max a (max b c) + max (-a) (max (-b) (-c))) =
      |a - b| + |b - c| + |c - a| := by
  grind [abs_eq_max_neg]

private theorem integral_precomp_neg (f : E → ℝ) (hf : AEStronglyMeasurable f (stdGaussian E)) :
    (∫ u, f (-u) ∂(stdGaussian E)) = ∫ u, f u ∂(stdGaussian E) := by
  let e : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have he := stdGaussian_map e
  calc
    _ = ∫ u, f u ∂((stdGaussian E).map e) :=
      (integral_map e.continuous.aemeasurable (by simpa only [he] using hf)).symm
    _ = _ := by rw [he]

/-- The Gaussian mean width of three vertices equals their half-perimeter, allowing
repeated or collinear vertices. -/
theorem meanWidth_triangle [DecidableEq E] (a b c : E) :
    meanWidth {a, b, c} (Finset.insert_nonempty _ _) =
      (dist a b + dist b c + dist c a) / 2 := by
  let f (u : E) := max ⟪u, a⟫ (max ⟪u, b⟫ ⟪u, c⟫)
  have hproj (v : E) : Integrable (fun u : E ↦ ⟪u, v⟫) (stdGaussian E) :=
    (IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const v
  have hf : Integrable f (stdGaussian E) := (hproj a).sup ((hproj b).sup (hproj c))
  have hf' : Integrable (fun u ↦ f (-u)) (stdGaussian E) := by
    simp only [f, inner_neg_left]
    exact (hproj a).neg.sup ((hproj b).neg.sup (hproj c).neg)
  have hwidth (u : E) :
      2 * (f u + f (-u)) = |⟪u, a - b⟫| + |⟪u, b - c⟫| + |⟪u, c - a⟫| := by
    simpa only [f, inner_neg_left, inner_sub_right] using
      twice_range_of_three ⟪u, a⟫ ⟪u, b⟫ ⟪u, c⟫
  have heq := congrArg (fun g : E → ℝ ↦ ∫ u, g u ∂(stdGaussian E)) (funext hwidth)
  rw [integral_const_mul, integral_add hf hf', integral_precomp_neg f hf.aestronglyMeasurable,
    integral_add ((hproj (a - b)).abs.fun_add (hproj (b - c)).abs) (hproj (c - a)).abs,
    integral_add (hproj (a - b)).abs (hproj (b - c)).abs] at heq
  have hs : support {a, b, c} (Finset.insert_nonempty _ _) = f := by
    funext u
    simp only [support, Finset.sup'_insert (Finset.insert_nonempty _ _),
      Finset.sup'_insert (Finset.singleton_nonempty _), Finset.sup'_singleton, f]
  unfold meanWidth
  rw [hs]
  simp only [dist_eq_norm]
  linarith only [congrArg (Real.sqrt (2 * Real.pi) * ·) heq,
    normalized_integral_abs_inner (a - b), normalized_integral_abs_inner (b - c),
    normalized_integral_abs_inner (c - a)]

/-- A segment has normalized mean width equal to its length. -/
theorem meanWidth_pair [DecidableEq E] (a b : E) :
    meanWidth {a, b} (Finset.insert_nonempty _ _) = dist a b := by
  simpa [dist_comm b a] using meanWidth_triangle a b b

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.MinkowskiSupport
section
/-! # Support functions of Minkowski sums and continuity of Gaussian mean width -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory Metric Filter
open scoped RealInnerProductSpace Pointwise Classical

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Support functions add under Minkowski addition of finite configurations. -/
theorem support_add (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) (u : E) :
    support (S + T) (hS.add hT) u = support S hS u + support T hT u := by
  unfold support
  apply le_antisymm
  · apply Finset.sup'_le
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    rw [inner_add_right]
    exact add_le_add (S.le_sup' (fun v ↦ ⟪u, v⟫) hx) (T.le_sup' (fun v ↦ ⟪u, v⟫) hy)
  · obtain ⟨x, hx, ex⟩ := Finset.exists_mem_eq_sup' hS (fun v ↦ ⟪u, v⟫)
    obtain ⟨y, hy, ey⟩ := Finset.exists_mem_eq_sup' hT (fun v ↦ ⟪u, v⟫)
    rw [ex, ey, ← inner_add_right]
    exact (S + T).le_sup' (fun v ↦ ⟪u, v⟫) (Finset.add_mem_add hx hy)

/-- Support function restricted to the unit sphere, with its uniform topology. -/
def sphereSupport (S : Finset E) (hS : S.Nonempty) : C(sphere (0 : E) 1, ℝ) where
  toFun u := support S hS u
  continuous_toFun := Continuous.finset_sup'_apply hS (fun _ _ ↦
    continuous_subtype_val.inner continuous_const)

/-- The continuous functions generating the triangle approximation space. -/
def triangleSupports (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Set C(sphere (0 : E) 1, ℝ) :=
  {f | ∃ a b c : E, f = sphereSupport {a, b, c} (Finset.insert_nonempty _ _)}

theorem sphereSupport_add (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) :
    sphereSupport (S + T) (hS.add hT) = sphereSupport S hS + sphereSupport T hT := by
  ext u
  exact support_add S T hS hT u

theorem sphereSupport_zero : sphereSupport ({0} : Finset E) (Finset.singleton_nonempty _) = 0 := by
  ext u
  simp [sphereSupport, support]

theorem support_smul_direction (S : Finset E) (hS : S.Nonempty) (u : E) {a : ℝ} (ha : 0 ≤ a) :
    support S hS (a • u) = a * support S hS u := by
  unfold support
  simpa only [real_inner_smul_left, Function.comp_def] using
    (Finset.apply_sup'_eq_sup'_comp hS (a * ·)
      (fun b c ↦ mul_max_of_nonneg b c ha) (f := fun x ↦ ⟪u, x⟫)).symm

/-- Adjoining sites in the convex hull preserves the support function. -/
theorem support_union_of_subset_convexHull {S T : Finset E} (hS : S.Nonempty)
    (hT : (T : Set E) ⊆ convexHull ℝ (S : Set E)) (u : E) :
    support (S ∪ T) (hS.mono Finset.subset_union_left) u = support S hS u := by
  have hc : Convex ℝ {v : E | ⟪u, v⟫ ≤ support S hS u} :=
    convex_halfSpace_le (innerSL ℝ u).toLinearMap.isLinear _
  have hbound : (S : Set E) ⊆ {v : E | ⟪u, v⟫ ≤ support S hS u} :=
    fun _ hx ↦ Finset.le_sup' (fun w : E ↦ ⟪u, w⟫) hx
  apply le_antisymm
  · apply Finset.sup'_le
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact hbound h
    · exact convexHull_min hbound hc (hT h)
  · apply Finset.sup'_le
    intro x hx
    exact Finset.le_sup' _ (Finset.mem_union_left T hx)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
/-- Adjoining finitely many points in the convex hull preserves mean width. -/
theorem meanWidth_union_of_subset_convexHull {S T : Finset E} (hS : S.Nonempty)
    (hT : (T : Set E) ⊆ convexHull ℝ (S : Set E)) :
    meanWidth (S ∪ T) (hS.mono Finset.subset_union_left) = meanWidth S hS := by
  simp only [meanWidth, funext (support_union_of_subset_convexHull hS hT)]

theorem meanWidth_add (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) :
    meanWidth (S + T) (hS.add hT) = meanWidth S hS + meanWidth T hT := by
  simp only [meanWidth, support_add S T hS hT, integral_add (integrable_support S hS) (integrable_support T hT),
    mul_add]

/-- Uniform error on unit directions bounds the error in Gaussian mean width. -/
theorem abs_meanWidth_sub_le (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) {ε : ℝ}
    (hclose : ∀ u ∈ sphere (0 : E) 1, |support S hS u - support T hT u| ≤ ε) :
    |meanWidth S hS - meanWidth T hT| ≤
      (Real.sqrt (2 * Real.pi) * ∫ u : E, ‖u‖ ∂stdGaussian E) * ε := by
  have pointwise (u : E) : |support S hS u - support T hT u| ≤ ε * ‖u‖ := by
    by_cases hu : u = 0
    · simp [hu, support]
    let w := NormedSpace.normalize u
    have hw : w ∈ sphere (0 : E) 1 := by simp [w, NormedSpace.norm_normalize hu]
    have heq : ‖u‖ • w = u := NormedSpace.norm_smul_normalize u
    calc
      _ = ‖u‖ * |support S hS w - support T hT w| := by
        conv_lhs => rw [← heq]
        rw [support_smul_direction _ _ _ (norm_nonneg u), support_smul_direction _ _ _ (norm_nonneg u),
          ← mul_sub, abs_mul, abs_norm]
      _ ≤ ε * ‖u‖ := (mul_le_mul_of_nonneg_left (hclose w hw) (norm_nonneg u)).trans_eq (mul_comm _ _)
  have integralBound := norm_integral_le_of_norm_le
    (f := fun u ↦ support S hS u - support T hT u)
    ((IsGaussian.integrable_fun_id (μ := stdGaussian E)).norm.const_mul ε)
    (Eventually.of_forall pointwise)
  simp only [Real.norm_eq_abs, integral_const_mul] at integralBound
  rw [meanWidth, meanWidth, ← mul_sub, ← integral_sub (integrable_support S hS) (integrable_support T hT),
    abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left integralBound (Real.sqrt_nonneg _)).trans_eq (by ring)

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpineBall
section
/-!
# The Gaussian cost of adjoining tips to the spine ball

The proof of the Student bound conditions on an increasing resolution of the unit
ball in the spine. A tip of height `a` changes the support in the direction
`(g,z)` from `s(g)` to `max (s(g)) (a*z)`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators

section Convergence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {ι : Type*} [Fintype ι]

/-- Dominated convergence in the spine-ball inequality. The finite supports
are nonnegative since their sets contain the origin, and bounded by the
support of the whole ball. -/
theorem tendsto_spineConditioning_integral (s : ℕ → Ω → ℝ) (H : Ω → ℝ) (tip : ι → Ω → ℝ)
    (hs : ∀ n, AEStronglyMeasurable (s n) μ) (hH : Integrable H μ)
    (htip : ∀ i, Integrable (tip i) μ)
    (hs0 : ∀ n x, 0 ≤ s n x) (hsH : ∀ n x, s n x ≤ H x)
    (hlim : ∀ x, Tendsto (fun n ↦ s n x) atTop (𝓝 (H x))) :
    Tendsto (fun n ↦ (∫ x, s n x ∂μ) +
        ∑ i, ∫ x, max (tip i x - s n x) 0 ∂μ) atTop
      (𝓝 ((∫ x, H x ∂μ) + ∑ i, ∫ x, max (tip i x - H x) 0 ∂μ)) := by
  apply Tendsto.add
  · apply tendsto_integral_of_dominated_convergence H hs hH
    · exact fun n ↦ ae_of_all μ fun x ↦ by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (hs0 n x)] using hsH n x
    · exact ae_of_all μ hlim
  · apply tendsto_finsetSum
    intro i _
    apply tendsto_integral_of_dominated_convergence (fun x ↦ ‖tip i x‖)
    · exact fun n ↦ ((htip i).aestronglyMeasurable.sub (hs n)).sup aestronglyMeasurable_const
    · exact (htip i).norm
    · refine fun n ↦ ae_of_all μ fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
      exact max_le ((sub_le_self _ (hs0 n x)).trans (le_abs_self _)) (abs_nonneg _)
    · exact ae_of_all μ fun x ↦ (tendsto_const_nhds.sub (hlim x)).max tendsto_const_nhds

/-- Adjoining one point changes the integral of the support by the expected
positive part of the difference. -/
theorem integral_max_sub_integral {s b : Ω → ℝ} (hs : Integrable s μ) (hb : Integrable b μ) :
    (∫ x, max (s x) (b x) ∂μ) - (∫ x, s x ∂μ) = ∫ x, max (b x - s x) 0 ∂μ := by
  have hm : Integrable (fun x ↦ max (s x) (b x)) μ := hs.sup hb
  rw [← integral_sub hm hs]
  apply integral_congr_ae
  exact ae_of_all μ fun x ↦ by
    change max (s x) (b x) - s x = max (b x - s x) 0
    by_cases h : s x ≤ b x
    · rw [max_eq_right h, max_eq_left (sub_nonneg.mpr h)]
    · rw [max_eq_left (le_of_not_ge h), sub_self, max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]

end Convergence

section SpineBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {X ι : Type*} [DecidableEq X] [Fintype ι]

/-- The independent Gaussian spine and page-normal coordinates, respectively. -/
noncomputable abbrev spineGaussian (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] :=
  (stdGaussian E).prod (gaussianReal 0 1)

/-- The expression in parentheses on the right side of equation `eq:spine-ball`. -/
noncomputable def spineBallExpectation (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (a : ι → ℝ) : ℝ :=
  (∫ w : E × ℝ, ‖w.1‖ ∂spineGaussian E) +
  ∑ i, ∫ w : E × ℝ, max (a i * w.2 - ‖w.1‖) 0 ∂spineGaussian E

/-- Equation `eq:spine-ball`, obtained from intersecting submodularity
and the two instances of the finite-set flat diagonal law on each page. -/
theorem diagonal_le_spineBall (δ : Finset X → ℝ) (hmono : Monotone δ)
    (hsub : IntersectingSubmodular δ) (spine : E → X) (tip : ι → X) (a : ι → ℝ)
    (hbase : ∀ B : Finset E, 0 ∈ B → (∀ x ∈ B, ‖x‖ ≤ 1) →
      δ (B.image spine) = Real.sqrt (2 * Real.pi) *
        ∫ w : E × ℝ, spineSupport B w.1 ∂spineGaussian E)
    (hpage : ∀ (i : ι) (B : Finset E), 0 ∈ B → (∀ x ∈ B, ‖x‖ ≤ 1) →
      δ (insert (tip i) (B.image spine)) = Real.sqrt (2 * Real.pi) *
        ∫ w : E × ℝ, max (spineSupport B w.1) (a i * w.2) ∂spineGaussian E) :
    δ (Finset.univ.image tip) ≤ Real.sqrt (2 * Real.pi) * spineBallExpectation E a := by
  obtain ⟨B, hzero, hball, hnet⟩ := exists_spineSupport_net E
  let s (n : ℕ) (w : E × ℝ) := spineSupport (B n) w.1
  have hs (n : ℕ) : AEStronglyMeasurable (s n) (spineGaussian E) :=
    ((continuous_spineSupport (B n)).comp continuous_fst).aestronglyMeasurable
  have hn : Integrable (fun w : E × ℝ ↦ ‖w.1‖) (spineGaussian E) :=
    (IsGaussian.integrable_id (μ := stdGaussian E)).norm.comp_fst _
  have hz (i : ι) : Integrable (fun w : E × ℝ ↦ a i * w.2) (spineGaussian E) :=
    ((IsGaussian.integrable_id (μ := gaussianReal 0 1)).comp_snd _).const_mul (a i)
  have hs0 n (w : E × ℝ) : 0 ≤ s n w := spineSupport_nonneg (B n) w.1
  have hsN n (w : E × ℝ) : s n w ≤ ‖w.1‖ := spineSupport_le_norm (hball n) w.1
  have hsi (n : ℕ) : Integrable (s n) (spineGaussian E) := by
    refine hn.mono' (hs n) (ae_of_all _ fun w ↦ ?_)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hs0 n w)] using hsN n w
  have hlim := tendsto_spineConditioning_integral s (fun w ↦ ‖w.1‖)
    (fun i w ↦ a i * w.2) hs hn hz hs0 hsN (fun w ↦ hnet w.1)
  unfold spineBallExpectation
  apply ge_of_tendsto' (tendsto_const_nhds.mul hlim)
  intro n
  calc
    δ (Finset.univ.image tip)
      ≤ δ ((B n).image spine) +
          ∑ i, (δ (insert (tip i) ((B n).image spine)) - δ ((B n).image spine)) :=
        conditioning_image_le hmono hsub (Finset.Nonempty.image ⟨0, hzero n⟩ _) Finset.univ tip
    _ = _ := by
      simp_rw [hpage _ _ (hzero n) (hball n), hbase _ (hzero n) (hball n), ← mul_sub]
      rw [mul_add, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      exact integral_max_sub_integral (hsi n) (hz i)

omit [BorelSpace E] in
/-- Price comparison for the book tips after substituting the spine-ball
estimate for the diagonal. The premise is the normalized spectral price
bound, multiplied through by the diagonal price. -/
theorem tipPrice_le_spineBall {m a : ι → ℝ} {L D : ℝ} (hL : 0 ≤ L)
    (hprice : ∑ i, a i * m i ≤ L * D)
    (hball : D ≤ Real.sqrt (2 * Real.pi) * spineBallExpectation E a) :
    ∑ i, a i * m i ≤ L * Real.sqrt (2 * Real.pi) * spineBallExpectation E a := by
  simpa only [mul_assoc] using hprice.trans (mul_le_mul_of_nonneg_left hball hL)

end SpineBall

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpinePageWidth
section
/-!
# Finite spine and page widths

The restriction of a Gaussian direction to the spine is its first coordinate.
A tip at height `a` contributes `a * z` to the maximum defining the support,
where `z` is the independent normal coordinate.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory
open scoped Classical RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The support of points embedded horizontally in the Euclidean page. -/
theorem support_spine_base {B : Finset E} (h0 : 0 ∈ B) (u : Book.Lift E) :
    support (B.image Book.horizontal) (Finset.Nonempty.image ⟨0, h0⟩ _) u =
      spineSupport B u.ofLp.1 := by
  simp only [support, Finset.sup'_image, spineSupport, Finset.insert_eq_of_mem h0,
    Function.comp_apply, Book.horizontal, WithLp.prod_inner_apply, WithLp.ofLp_toLp,
    inner_zero_right, add_zero]
  congr 1
  funext x
  simp [Book.horizontal]

/-- The support after adjoining a page-normal tip to the finite spine. -/
theorem support_spine_tip {B : Finset E} (h0 : 0 ∈ B) (a : ℝ) (u : Book.Lift E) :
    support (insert (WithLp.toLp 2 (0, a)) (B.image Book.horizontal)) (Finset.insert_nonempty _ _) u =
      max (spineSupport B u.ofLp.1) (a * u.ofLp.2) := by
  calc
    _ = max ⟪u, WithLp.toLp 2 (0, a)⟫
        (support (B.image Book.horizontal) (Finset.Nonempty.image ⟨0, h0⟩ _) u) :=
      Finset.sup'_insert (Finset.Nonempty.image ⟨0, h0⟩ Book.horizontal) _
    _ = _ := by rw [support_spine_base h0, max_comm]; simp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem meanWidth_page_integral
    (S : Finset (Book.Lift E)) (hS : S.Nonempty) :
    meanWidth S hS = Real.sqrt (2 * Real.pi) *
      ∫ w : E × ℝ, support S hS (WithLp.toLp 2 w) ∂spineGaussian E := by
  unfold meanWidth
  rw [← stdGaussian_prod_gaussianReal_map E]
  exact congrArg _ (integral_map_equiv (MeasurableEquiv.toLp 2 (E × ℝ)) (support S hS))


/-- Gaussian mean width of the finite spine alone, in the page coordinates. -/
theorem meanWidth_spine_base {B : Finset E} (h0 : 0 ∈ B) :
    meanWidth (B.image Book.horizontal) (Finset.Nonempty.image ⟨0, h0⟩ _) =
      Real.sqrt (2 * Real.pi) * ∫ w : E × ℝ, spineSupport B w.1 ∂spineGaussian E := by
  rw [meanWidth_page_integral]
  simp only [support_spine_base h0]

/-- Gaussian mean width of the finite spine together with the tip of height `a`. -/
theorem meanWidth_spine_tip {B : Finset E} (h0 : 0 ∈ B) (a : ℝ) :
    meanWidth (insert (WithLp.toLp 2 (0, a)) (B.image Book.horizontal)) (Finset.insert_nonempty _ _) =
      Real.sqrt (2 * Real.pi) * ∫ w : E × ℝ, max (spineSupport B w.1) (a * w.2)
        ∂spineGaussian E := by
  rw [meanWidth_page_integral]
  simp only [support_spine_tip h0]

/-- The spine-ball bound assuming the finite diagonal law on each of the individual pages. -/
theorem diagonal_le_spineBall_of_meanWidth {X ι : Type*} [DecidableEq X] [Fintype ι]
    (δ : Finset X → ℝ) (hmono : Monotone δ) (hsub : IntersectingSubmodular δ)
    (spine : E → X) (tip : ι → X) (a : ι → ℝ)
    (hbase : ∀ (B : Finset E) (h0 : 0 ∈ B), (∀ x ∈ B, ‖x‖ ≤ 1) →
      δ (B.image spine) = meanWidth (B.image Book.horizontal) (Finset.Nonempty.image ⟨0, h0⟩ _))
    (hpage : ∀ (i : ι) (B : Finset E), 0 ∈ B → (∀ x ∈ B, ‖x‖ ≤ 1) →
      δ (insert (tip i) (B.image spine)) =
        meanWidth (insert (WithLp.toLp 2 (0, a i)) (B.image Book.horizontal))
          (Finset.insert_nonempty _ _)) :
    δ (Finset.univ.image tip) ≤ Real.sqrt (2 * Real.pi) * spineBallExpectation E a :=
  diagonal_le_spineBall δ hmono hsub spine tip a
    (fun B h0 hB => (hbase B h0 hB).trans (meanWidth_spine_base h0))
    (fun i B h0 hB => (hpage i B h0 hB).trans (meanWidth_spine_tip h0 (a i)))

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BookSpineBall
section
/-!
# The spine-ball inequality for the three-page book

The union of a page and a second page is a full Euclidean flat. Applying
the finite flat diagonal law on each such flat supplies the two support
integrals used in the bound for the tips.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open scoped Classical NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Equation `eq:spine-ball` for actual book points, under the flat
diagonal law and the monotone, intersecting-submodular diagonal price. -/
theorem book_tips_le_spineBall (δ : Finset (Book E) → ℝ) (hmono : Monotone δ)
    (hsub : IntersectingSubmodular δ)
    (hflat : ∀ (e : Book.Lift E → Book E), Isometry e →
      ∀ (S : Finset (Book.Lift E)) (hS : S.Nonempty), δ (S.image e) = meanWidth S hS)
    (a : Fin 3 → ℝ≥0) :
    δ (Finset.univ.image (fun i ↦ bookPoint i (a i) (0 : E))) ≤
      Real.sqrt (2 * Real.pi) * spineBallExpectation E (fun i ↦ (a i : ℝ)) := by
  let spine (x : E) := bookPoint 0 0 x
  have hbaseImage (i j : Fin 3) (B : Finset E) :
      (B.image Book.horizontal).image (bookPlane i j) = B.image spine := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro p _
    exact (bookPlane_nonneg i j p 0).trans (bookPoint_zero i 0 p)
  apply diagonal_le_spineBall_of_meanWidth δ hmono hsub spine
  · intro B h0 _
    rw [← hbaseImage 0 1]
    exact hflat _ (bookPlane_isometry (by decide : (0 : Fin 3) ≠ 1)) _ _
  · intro i B h0 _
    obtain ⟨j, hji⟩ := exists_ne i
    have hp := hflat _ (bookPlane_isometry hji.symm)
      (insert (WithLp.toLp 2 (0, (a i : ℝ))) (B.image Book.horizontal)) (Finset.insert_nonempty _ _)
    simpa only [Finset.image_insert, bookPlane_nonneg, hbaseImage] using hp

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end
