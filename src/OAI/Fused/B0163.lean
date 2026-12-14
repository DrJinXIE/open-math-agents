-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib
import OAI.Fused.B0139
import OAI.Fused.B0140

-- SOURCE OAI.Geometry.HyperbolicGroups.ConditionalStar
section
namespace OAI

section
section
noncomputable section
open scoped Topology ContinuousMap
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open scoped BigOperators ENNReal
noncomputable section
noncomputable section
open Filter Topology
noncomputable section
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
open Filter Topology

namespace HyperbolicObstruction

/-- A conditional star: branches agree exactly on the named fields.
The finite law placed on it below need not be uniform. -/
def ConditionalStar {F L Ω : Type*} [DecidableEq F] (label : Ω → F → L)
    (I : Finset F) (k : ℕ) :=
  {b : Fin (k + 1) → Ω // ∀ j i, i ∈ I → label (b j) i = label (b 0) i}

namespace ConditionalStar
variable {F L Ω : Type*} [DecidableEq F] {label : Ω → F → L} {I : Finset F} {k : ℕ}
instance [Fintype Ω] [DecidableEq L] : Fintype (ConditionalStar label I k) :=
  inferInstanceAs (Fintype {branches : Fin (k + 1) → Ω //
    ∀ branch field, field ∈ I → label (branches branch) field = label (branches 0) field})

def branch (j : Fin (k + 1)) (b : ConditionalStar label I k) : Ω := b.val j

lemma agree (b : ConditionalStar label I k) (j : Fin (k + 1)) (i : F) (hi : i ∈ I) :
    label (branch j b) i = label (branch 0 b) i := b.property j i hi

end ConditionalStar

/-- Only combinatorial sampling assertions occur here, independent of the action
that may be chosen after the random tables have been exposed. This is not a
replacement for the random-table producer. -/
structure SamplingSequence (F : Type*) [DecidableEq F] (Admissible : Finset F → Prop)
    (L Ω : ℕ → Type*) [∀ n, Fintype (L n)] [∀ n, Nonempty (L n)]
    [∀ n, DecidableEq (L n)] [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
    (label : ∀ n, Ω n → F → L n) where
  singleton : ∀ e : F, Tendsto (fun n =>
    ((FiniteLaw.uniform : FiniteLaw (Ω n)).map (fun a => label n a e)).totalVariation
      FiniteLaw.uniform) atTop (𝓝 0)
  star : ∀ (I : Finset F) (e : F), e ∉ I → Admissible (insert e I) → ∀ k : ℕ,
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∃ κ : FiniteLaw (ConditionalStar (label n) I k),
        (∀ j, (κ.map (ConditionalStar.branch j)).totalVariation FiniteLaw.uniform ≤ η n) ∧
        (κ.map (fun b j => label n (ConditionalStar.branch j b) e)).totalVariation
          (FiniteLaw.uniform : FiniteLaw (Fin (k + 1) → L n)) ≤ η n

/-- Actual normalized orbit points along a symmetric finite generator list. -/
structure EnergyOrbit (L X : Type*) [Fintype L] [MetricSpace X] (M : ℝ) where
  cat : CATZero X
  base : X
  isom : L → X ≃ᵢ X
  inverse : L ≃ L
  symmetric : ∀ i, isom (inverse i) = (isom i).symm
  minimum : ∀ y : X, (∑ i, dist base (isom i base) ^ 2) ≤ ∑ i, dist y (isom i y) ^ 2
  energy : (𝔼 i, dist base (isom i base) ^ 2) = 1
  bound : ∀ i, dist base (isom i base) ≤ M

namespace EnergyOrbit
variable {L X : Type*} [Fintype L] [MetricSpace X] {M : ℝ} (O : EnergyOrbit L X M)

abbrev Cone := TangentCone O.cat O.base
abbrev cone : ConeData O.Cone := TangentCone.coneData O.cat O.base

def vector (i : L) : O.Cone := TangentCone.log O.cat O.base (O.isom i O.base)

lemma normSq_vector (i : L) : O.cone.normSq (O.vector i) = dist O.base (O.isom i O.base) ^ 2 :=
  TangentCone.normSq_log O.cat O.base _

lemma norm_vector (i : L) : dist O.cone.vertex (O.vector i) = dist O.base (O.isom i O.base) := by
  have he := O.normSq_vector i
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp he

lemma barycenter (u : O.Cone) : (𝔼 i, O.cone.pairing u (O.vector i)) ≤ 0 := by
  rw [Fintype.expect_eq_sum_div_card]
  exact div_nonpos_of_nonpos_of_nonneg
    (energy_tangent_barycenter O.cat O.isom O.inverse O.symmetric O.base O.minimum u)
    (by positivity)

lemma energy_vector : (𝔼 i, O.cone.normSq (O.vector i)) = 1 := by
  simp_rw [O.normSq_vector]
  exact O.energy

lemma barycenter_read (σ : L ≃ L) (u : O.Cone) :
    (𝔼 i, O.cone.pairing u (O.vector (σ i))) ≤ 0 := by
  rw [Fintype.expect_eq_sum_div_card, σ.sum_comp (fun i => O.cone.pairing u (O.vector i))]
  simpa only [Fintype.expect_eq_sum_div_card] using O.barycenter u

lemma energy_read (σ : L ≃ L) : (𝔼 i, O.cone.normSq (O.vector (σ i))) = 1 := by
  rw [Fintype.expect_eq_sum_div_card, σ.sum_comp (fun i => O.cone.normSq (O.vector i))]
  simpa only [Fintype.expect_eq_sum_div_card] using O.energy_vector

end EnergyOrbit

namespace SamplingSequence
universe u v w
variable {F : Type u} [DecidableEq F] {Admissible : Finset F → Prop}
  {L Ω : ℕ → Type v} [∀ n, Fintype (L n)] [∀ n, Nonempty (L n)]
  [∀ n, DecidableEq (L n)] [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
  {label : ∀ n, Ω n → F → L n} (S : SamplingSequence F Admissible L Ω label)
  {X : ℕ → Type w} [∀ n, MetricSpace (X n)] {M : ℝ}
  (O : ∀ n, EnergyOrbit (L n) (X n) M)

include S

/-- The conditional test applies to arbitrary bounded action-dependent tests,
including tests using inverses of any field labels. -/
theorem conditional {I : Finset F} {e : F} (he : e ∉ I) (hI : Admissible (insert e I))
    (σ : ∀ n, L n ≃ L n) (test : ∀ n, Ω n → (O n).Cone)
    (depends : ∀ n a b, (∀ i ∈ I, label n a i = label n b i) → test n a = test n b)
    {B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (htest : ∀ n a, dist (O n).cone.vertex (test n a) ≤ B) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (𝔼 a, (O n).cone.pairing (test n a) ((O n).vector (σ n (label n a e)))) < ε := by
  apply conditional_test_eventually
  intro k
  obtain ⟨η, hη, hκ⟩ := S.star I e he hI k
  refine ⟨η, hη, ?_⟩
  filter_upwards [hκ] with n hn
  obtain ⟨κ, hbranch, hleaf⟩ := hn
  have hh := (O n).cone.conditional_test (TangentCone.catZero (O n).cat (O n).base)
    (FiniteLaw.uniform : FiniteLaw (Ω n)) κ (fun i => (O n).vector (σ n i))
    ((O n).barycenter_read (σ n)) ((O n).energy_read (σ n))
    (test n) (fun a => label n a e) k ConditionalStar.branch
    (fun j b => depends n _ _ (fun i hi => ConditionalStar.agree b j i hi)) hM hB
    (fun i => by rw [(O n).norm_vector]; exact (O n).bound _)
    (htest n) hbranch hleaf
  rwa [FiniteLaw.expect_uniform] at hh

/-- Single-field convergence remains usable uniformly after the action has
been chosen: the displacement functions only need the uniform letter bound. -/
theorem edge_energy (e : F) (σ : ∀ n, L n ≃ L n) (hM : 0 ≤ M) :
    Tendsto (fun n => 𝔼 a, dist (O n).base ((O n).isom (σ n (label n a e)) (O n).base) ^ 2)
      atTop (𝓝 1) := by
  let η (n : ℕ) := ((FiniteLaw.uniform : FiniteLaw (Ω n)).map (fun a => label n a e)).totalVariation
    FiniteLaw.uniform
  have he : ∀ n, |(𝔼 a, dist (O n).base ((O n).isom (σ n (label n a e)) (O n).base) ^ 2) - 1| ≤
      2 * M ^ 2 * η n := by
    intro n
    have hb : ∀ i, |dist (O n).base ((O n).isom (σ n i) (O n).base) ^ 2| ≤ M ^ 2 := by
      intro i
      rw [abs_of_nonneg (sq_nonneg _)]
      exact (sq_le_sq₀ dist_nonneg hM).mpr ((O n).bound _)
    have hh := (((FiniteLaw.uniform : FiniteLaw (Ω n)).map (fun a => label n a e))).expect_sub_bound
      FiniteLaw.uniform (fun i => dist (O n).base ((O n).isom (σ n i) (O n).base) ^ 2) hb
    simp only [FiniteLaw.expect_map, FiniteLaw.expect_uniform, Fintype.expect_eq_sum_div_card,
      Function.comp_def] at hh
    rw [(σ n).sum_comp (fun i => dist (O n).base ((O n).isom i (O n).base) ^ 2)] at hh
    have hn := (O n).energy
    rw [Fintype.expect_eq_sum_div_card] at hn
    rw [hn] at hh
    simpa only [Fintype.expect_eq_sum_div_card] using hh
  have ht : Tendsto (fun n => 2 * M ^ 2 * η n) atTop (𝓝 0) := by
    simpa using (S.singleton e).const_mul (2 * M ^ 2)
  have hz : Tendsto (fun n => (𝔼 a, dist (O n).base ((O n).isom (σ n (label n a e)) (O n).base) ^ 2) - 1) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ ht
    filter_upwards [] with n
    simpa only [Real.norm_eq_abs] using he n
  have hh := hz.add_const 1
  simpa only [sub_add_cancel, zero_add] using hh

end SamplingSequence
end HyperbolicObstruction


noncomputable section
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace EnergyOrbit

/-- Six-letter relative counts provide the bound M=8 for the rescaled genuine
geometric action; no bound on the action is assumed before sampling. -/
theorem exists_of_geometric {L G X : Type*} [Fintype L] [Nonempty L] [Group G]
    [Infinite G] [MetricSpace X] [Nonempty X] [ProperSpace X]
    (hX : CATZero X) (A : GeometricAction G X) (letter : L → G) (inv : L ≃ L)
    (hinv : ∀ i, letter (inv i) = (letter i)⁻¹)
    (hgen : Subgroup.closure (Set.range letter) = ⊤)
    (Row : L → Type*) [∀ i, Fintype (Row i)] (κ : ∀ i, FiniteLaw (Row i))
    (row : ∀ i, Row i → Fin 5 → L)
    (hrow : ∀ i b, (List.ofFn (letter ∘ row i b)).prod = (letter i)⁻¹)
    (hmarg : ∀ i j a, ((κ i).map (fun b => row i b j)).mass a ≤ 2 / Fintype.card L) :
    ∃ r : ℝ, ∃ hr : 0 < r, ∃ O : EnergyOrbit L (MetricScale.Space r hr X) 8,
      ∀ i, O.isom i = MetricScale.action A.act (letter i) := by
  obtain ⟨r, hr, o, hen, hmin⟩ := IsometricAction.normalized_minimum A letter hgen
  refine ⟨r, hr, ⟨MetricScale.catZero hX, o, fun i => MetricScale.action A.act (letter i),
    inv, ?_, hmin, hen, ?_⟩, fun _ => rfl⟩
  · intro i
    rw [hinv, map_inv]
    rfl
  · intro i
    have hh := IsometricAction.six_letter_displacement_bound
      (MetricScale.action A.act) o letter hen (letter i) (κ i) (row i) (hrow i) (hmarg i)
    nlinarith [dist_nonneg (x := o) (y := MetricScale.action A.act (letter i) o)]

end EnergyOrbit

namespace IsometricAction
variable {G X : Type*} [Group G] [MetricSpace X]

lemma displacement_mul_dist (A : G →* (X ≃ᵢ X)) (o : X) (g k : G) :
    dist o (A (g * k) o) = dist (A g⁻¹ o) (A k o) := by
  have hh := (A g).isometry.dist_eq (A g⁻¹ o) (A k o)
  have hg : A g (A g⁻¹ o) = o := by
    rw [← IsometryEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [hg, ← IsometryEquiv.mul_apply, ← map_mul] at hh
  exact hh

end IsometricAction

namespace OrbitWord
variable {F L Ω G X : Type*} [Group G]

def word (label : Ω → F → L) (σ : F → L ≃ L) (letter : L → G) (a : Ω) (w : List F) : G :=
  (w.map (fun e => letter (σ e (label a e)))).prod

lemma nil (label : Ω → F → L) (σ : F → L ≃ L) (letter : L → G) (a : Ω) :
    word label σ letter a [] = 1 := rfl

lemma cons (label : Ω → F → L) (σ : F → L ≃ L) (letter : L → G) (a : Ω) (e : F) (w : List F) :
    word label σ letter a (e :: w) = letter (σ e (label a e)) * word label σ letter a w := rfl

lemma depends (label : Ω → F → L) (σ : F → L ≃ L) (letter : L → G) (a b : Ω) (w : List F)
    (he : ∀ i ∈ w, label a i = label b i) : word label σ letter a w = word label σ letter b w := by
  unfold word
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [he i hi]

lemma bound [MetricSpace X] (A : G →* (X ≃ᵢ X)) (o : X) (label : Ω → F → L)
    (σ : F → L ≃ L) (letter : L → G) {M : ℝ}
    (hb : ∀ i, dist o (A (letter i) o) ≤ M) (a : Ω) (w : List F) :
    dist o (A (word label σ letter a w) o) ≤ w.length * M := by
  induction w with
  | nil => simp [nil]
  | cons e w ih =>
    rw [cons]
    have hh := (IsometricAction.displacement_mul_le A o (letter (σ e (label a e))) _).trans (add_le_add (hb (σ e (label a e))) ih)
    simpa only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm M] using hh

end OrbitWord

namespace SamplingSequence
universe u v w z
variable {F : Type u} [DecidableEq F] {Admissible : Finset F → Prop}
  {L Ω : ℕ → Type v} [∀ n, Fintype (L n)] [∀ n, Nonempty (L n)]
  [∀ n, DecidableEq (L n)] [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
  {label : ∀ n, Ω n → F → L n} (S : SamplingSequence F Admissible L Ω label)
  {X : ℕ → Type w} [∀ n, MetricSpace (X n)] {M : ℝ}
  (O : ∀ n, EnergyOrbit (L n) (X n) M)
  {G : ℕ → Type z} [∀ n, Group (G n)]
  (A : ∀ n, G n →* (X n ≃ᵢ X n)) (letter : ∀ n, L n → G n)
  (hact : ∀ n i, A n (letter n i) = (O n).isom i)
include S hact

/-- Path lower bounds are produced from the sampling assertions and the action,
not postulated as a limiting configuration. The proof uses only finite sums and
one-sided vanishing errors, so the spaces/actions can vary with n. -/
theorem word_lower (down : ∀ I J, I ⊆ J → Admissible J → Admissible I)
    (σ : ∀ n, F → L n ≃ L n) (hM : 0 ≤ M) (w : List F) (hw : w.Nodup)
    (hadm : Admissible w.toFinset) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (w.length : ℝ) - ε ≤
        𝔼 a, dist (O n).base (A n (OrbitWord.word (label n) (σ n) (letter n) a w) (O n).base) ^ 2 := by
  induction w with
  | nil =>
    intro ε hε
    filter_upwards [] with n
    simpa [OrbitWord.nil] using hε.le
  | cons e w ih =>
    have hnot : e ∉ w.toFinset := by simpa using (List.nodup_cons.mp hw).1
    have hadm' : Admissible w.toFinset := down _ _ (by simp) hadm
    have hw' := (List.nodup_cons.mp hw).2
    let test (n : ℕ) (a : Ω n) : (O n).Cone := TangentCone.log (O n).cat (O n).base
      (A n (OrbitWord.word (label n) (σ n) (letter n) a w) (O n).base)
    let σ' (n : ℕ) : L n ≃ L n := (σ n e).trans (O n).inverse
    have htest : ∀ n a, dist (O n).cone.vertex (test n a) ≤ w.length * M := by
      intro n a
      change dist (TangentCone.vertex (O n).cat (O n).base) (test n a) ≤ _
      rw [TangentCone.dist_vertex_log]
      exact OrbitWord.bound (A n) (O n).base (label n) (σ n) (letter n)
        (fun i => by rw [hact]; exact (O n).bound i) a w
    have hc := S.conditional O hnot (by simpa using hadm) σ' test
      (fun n a b hab => by
        dsimp only [test]
        rw [OrbitWord.depends (label n) (σ n) (letter n) a b w
          (fun i hi => hab i (by simpa using hi))])
      hM (mul_nonneg (by positivity) hM) htest
    have hedge := S.edge_energy O e σ' hM
    have hineq (n : ℕ) :
        (𝔼 a, dist (O n).base (A n (OrbitWord.word (label n) (σ n) (letter n) a w) (O n).base) ^ 2) +
        (𝔼 a, dist (O n).base ((O n).isom (σ' n (label n a e)) (O n).base) ^ 2) -
        2 * (𝔼 a, (O n).cone.pairing (test n a) ((O n).vector (σ' n (label n a e)))) ≤
        𝔼 a, dist (O n).base (A n (OrbitWord.word (label n) (σ n) (letter n) a (e :: w)) (O n).base) ^ 2 := by
      rw [← Finset.expect_add_distrib, Finset.mul_expect, ← Finset.expect_sub_distrib]
      apply Finset.expect_le_expect
      intro a _
      have he : (O n).isom (σ' n (label n a e)) = (A n (letter n (σ n e (label n a e)))).symm := by
        simpa only [σ', Equiv.trans_apply, hact] using (O n).symmetric (σ n e (label n a e))
      have hp := TangentCone.pairing_log_ge (O n).cat (O n).base
        (A n (OrbitWord.word (label n) (σ n) (letter n) a w) (O n).base)
        ((O n).isom (σ' n (label n a e)) (O n).base)
      have hd : dist (O n).base (A n (OrbitWord.word (label n) (σ n) (letter n) a (e :: w)) (O n).base) =
          dist (A n (OrbitWord.word (label n) (σ n) (letter n) a w) (O n).base)
            ((O n).isom (σ' n (label n a e)) (O n).base) := by
        rw [OrbitWord.cons, IsometricAction.displacement_mul_dist, dist_comm, he, map_inv]
        rfl
      rw [hd]
      change _ - 2 * (O n).cone.pairing
        (TangentCone.log (O n).cat (O n).base _) (TangentCone.log (O n).cat (O n).base _) ≤ _
      linarith
    intro ε hε
    have h1 := ih hw' hadm' (ε / 3) (by positivity)
    have h2 := hedge.eventually (lt_mem_nhds (show 1 - ε / 3 < (1 : ℝ) by linarith))
    have h3 := hc (ε / 6) (by positivity)
    filter_upwards [h1, h2, h3] with n hn₁ hn₂ hn₃
    have hh := hineq n
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

end SamplingSequence
end HyperbolicObstruction

noncomputable section
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace CATZero
variable {X : Type*} [MetricSpace X]

lemma isometry_segment (h : CATZero X) (e : X ≃ᵢ X) (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    e (segment h x y t) = segment h (e x) (e y) t :=
  map_segment_of_dist h h e (fun a b => (e.isometry.dist_eq a b).le) x y
    (e.isometry.dist_eq x y) ht

/-- Comparison at fixed fractions is taken before forming the ultralimit. -/
lemma fractional_log_comparison (h : CATZero X) (o x y : X) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    a ^ 2 * dist o x ^ 2 + b ^ 2 * dist o y ^ 2 -
      2 * a * b * (TangentCone.coneData h o).pairing
        (TangentCone.log h o x) (TangentCone.log h o y) ≤
      dist (segment h o x a) (segment h o y b) ^ 2 := by
  have hh := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr
    (TangentCone.dist_log_le h o (segment h o x a) (segment h o y b))
  rw [TangentCone.log_radial h o x ha, TangentCone.log_radial h o y hb,
    (TangentCone.coneData h o).dist_sq,
    (TangentCone.coneData h o).normSq_scale ha.1,
    (TangentCone.coneData h o).normSq_scale hb.1,
    (TangentCone.coneData h o).pairing_scale ha.1 hb.1,
    TangentCone.normSq_log, TangentCone.normSq_log] at hh
  nlinarith only [hh]

end CATZero

namespace SamplingSequence
universe u v w
variable {F : Type u} [DecidableEq F] {Admissible : Finset F → Prop}
  {L Ω : ℕ → Type v} [∀ n, Fintype (L n)] [∀ n, Nonempty (L n)]
  [∀ n, DecidableEq (L n)] [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
  {label : ∀ n, Ω n → F → L n} (S : SamplingSequence F Admissible L Ω label)
  {X : ℕ → Type w} [∀ n, MetricSpace (X n)] {M : ℝ}
  (O : ∀ n, EnergyOrbit (L n) (X n) M)
include S

/-- Uniform fractional-distance comparison for any bounded point function of
I, after translations depending on the whole match. -/
theorem fractional_error {I : Finset F} {e : F} (he : e ∉ I)
    (hI : Admissible (insert e I)) (σ : ∀ n, L n ≃ L n)
    (test : ∀ n, Ω n → X n)
    (depends : ∀ n a b, (∀ i ∈ I, label n a i = label n b i) → test n a = test n b)
    {B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) (htest : ∀ n a, dist (O n).base (test n a) ≤ B)
    (frame : ∀ n, Ω n → X n ≃ᵢ X n) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      a ^ 2 * (𝔼 m, dist (frame n m (O n).base) (frame n m (test n m)) ^ 2) +
        b ^ 2 * (𝔼 m, dist (frame n m (O n).base)
          (frame n m ((O n).isom (σ n (label n m e)) (O n).base)) ^ 2) - ε ≤
      𝔼 m, dist
        (CATZero.segment (O n).cat (frame n m (O n).base) (frame n m (test n m)) a)
        (CATZero.segment (O n).cat (frame n m (O n).base)
          (frame n m ((O n).isom (σ n (label n m e)) (O n).base)) b) ^ 2 := by
  let logTest (n : ℕ) (m : Ω n) := TangentCone.log (O n).cat (O n).base (test n m)
  have hc := S.conditional O he hI σ logTest
    (fun n m k hh => by simp only [logTest, depends n m k hh]) hM hB
    (fun n m => by
      change dist (TangentCone.vertex _ _) _ ≤ B
      rw [TangentCone.dist_vertex_log]
      exact htest n m)
  intro ε hε
  filter_upwards [hc (ε / 2) (by positivity)] with n hn
  have hi := Finset.expect_le_expect (s := Finset.univ)
    (fun (m : Ω n) _ => CATZero.fractional_log_comparison (O n).cat (O n).base
      (test n m) ((O n).isom (σ n (label n m e)) (O n).base) ha hb)
  simp only [Finset.expect_sub_distrib, Finset.expect_add_distrib, ← Finset.mul_expect] at hi
  simp only [(frame n _).isometry.dist_eq, ← CATZero.isometry_segment (O n).cat (frame n _) _ _ ha,
    ← CATZero.isometry_segment (O n).cat (frame n _) _ _ hb] 
  have hab : 0 ≤ 2 * a * b := mul_nonneg (mul_nonneg (by norm_num) ha.1) hb.1
  have hab' : 2 * a * b ≤ 2 := by nlinarith [mul_le_mul ha.2 hb.2 hb.1 (by norm_num : (0:ℝ) ≤ 1)]
  have he' := mul_le_mul_of_nonneg_left hn.le hab
  change 2 * a * b * (𝔼 m, (O n).cone.pairing
    (TangentCone.log (O n).cat (O n).base (test n m))
    (TangentCone.log (O n).cat (O n).base ((O n).isom (σ n (label n m e)) (O n).base))) ≤ _ at he'
  nlinarith

end SamplingSequence
end HyperbolicObstruction
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.OrbitLimit
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace OrbitLimit
universe u v
variable {L Ω : ℕ → Type u} [∀ n, Fintype (L n)]
  [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
  {X : ℕ → Type v} [∀ n, MetricSpace (X n)] {M : ℝ}
  (O : ∀ n, EnergyOrbit (L n) (X n) M)

/-- Actual orbit-coordinate arrays with a uniform bound from the minimizing
basepoints, before taking any product or limiting metric. -/
@[ext] structure Array where
  val : ∀ n, Ω n → X n
  bound : ∃ R : ℝ, 0 ≤ R ∧ ∀ n m, dist (O n).base (val n m) ≤ R

abbrev Product (n : ℕ) := MeanProduct.Space (Ω n) (fun _ => X n)
def origin (n : ℕ) : Product (Ω := Ω) (X := X) n :=
  MeanProduct.ofFn _ _ (fun _ => (O n).base)
include O in
theorem productCat (n : ℕ) : CATZero (Product (Ω := Ω) (X := X) n) :=
  MeanProduct.catZero (fun _ => (O n).cat)

variable (U : Ultrafilter ℕ)
def boundedSection (x : Array (Ω := Ω) O) : MetricLimit.Bounded U _ (origin (Ω := Ω) O) :=
  ⟨fun n => MeanProduct.ofFn _ _ (x.val n), by
    obtain ⟨R, hR, hx⟩ := x.bound
    exact ⟨R, fun n => MeanProduct.dist_le_of_forall _ _ hR (hx n)⟩⟩

abbrev Space := MetricLimit.Space (U := U) (X := Product (Ω := Ω) (X := X))
  (o := origin (Ω := Ω) O)
def point (x : Array (Ω := Ω) O) : Space (Ω := Ω) O U := MetricLimit.point (boundedSection O U x)
theorem catZero : CATZero (Space (Ω := Ω) O U) := MetricLimit.catZero (productCat (Ω := Ω) O)

variable {O U}
lemma tendsto_dist_sq (x y : Array (Ω := Ω) O) :
    Tendsto (fun n => 𝔼 m, dist (x.val n m) (y.val n m) ^ 2) U
      (𝓝 (dist (point O U x) (point O U y) ^ 2)) := by
  convert MetricLimit.tendsto_point_dist_sq (boundedSection O U x) (boundedSection O U y) using 1
  · funext n
    exact (MeanProduct.dist_sq ((boundedSection O U x).val n) ((boundedSection O U y).val n)).symm
  · rfl

lemma dist_sq_eq (hU : (U : Filter ℕ) ≤ atTop) (x y : Array (Ω := Ω) O) {a : ℝ}
    (h : Tendsto (fun n => 𝔼 m, dist (x.val n m) (y.val n m) ^ 2) atTop (𝓝 a)) :
    dist (point O U x) (point O U y) ^ 2 = a :=
  tendsto_nhds_unique (tendsto_dist_sq x y) (h.mono_left hU)

lemma dist_sq_lower (hU : (U : Filter ℕ) ≤ atTop) (x y : Array (Ω := Ω) O) {a : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      a - ε ≤ 𝔼 m, dist (x.val n m) (y.val n m) ^ 2) :
    a ≤ dist (point O U x) (point O U y) ^ 2 := by
  apply MetricLimit.lower_of_eventually hU (boundedSection O U x) (boundedSection O U y)
  intro ε hε
  simpa only [boundedSection, MeanProduct.dist_sq, MeanProduct.ofFn_apply] using h ε hε

/-- Coordinate segments stay uniformly bounded. -/
def segment (x y : Array (Ω := Ω) O) (t : ℝ) : Array (Ω := Ω) O :=
  if ht : t ∈ Set.Icc (0 : ℝ) 1 then
    ⟨fun n m => CATZero.segment (O n).cat (x.val n m) (y.val n m) t, by
      obtain ⟨R, hR, hx⟩ := x.bound
      obtain ⟨S, hS, hy⟩ := y.bound
      refine ⟨2 * R + S, by positivity, fun n m => ?_⟩
      have hd : dist (x.val n m) (y.val n m) ≤ R + S := by
        calc
          _ ≤ dist (x.val n m) (O n).base + dist (O n).base (y.val n m) := dist_triangle _ _ _
          _ ≤ R + S := by rw [dist_comm (x.val n m)]; exact add_le_add (hx n m) (hy n m)
      calc
        _ ≤ dist (O n).base (x.val n m) + dist (x.val n m)
          (CATZero.segment (O n).cat (x.val n m) (y.val n m) t) := dist_triangle _ _ _
        _ = dist (O n).base (x.val n m) + t * dist (x.val n m) (y.val n m) := by
          rw [CATZero.segment_left (O n).cat _ _ ht]
        _ ≤ R + dist (x.val n m) (y.val n m) := add_le_add (hx n m)
          (mul_le_of_le_one_left dist_nonneg ht.2)
        _ ≤ 2 * R + S := by linarith⟩
  else x

omit [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)] in
lemma segment_val (x y : Array (Ω := Ω) O) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (m : Ω n) :
    (segment x y t).val n m = CATZero.segment (O n).cat (x.val n m) (y.val n m) t := by
  simp only [segment, dite_eq_left ht]

lemma section_segment (x y : Array (Ω := Ω) O) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    boundedSection O U (segment x y t) =
      MetricLimit.segment (productCat (Ω := Ω) O) (boundedSection O U x) (boundedSection O U y) t := by
  apply MetricLimit.Bounded.ext
  funext n
  rw [MetricLimit.segment_val _ _ _ ht]
  apply MetricScale.Space.ext
  apply PiLp.ext
  intro m
  change (segment x y t).val n m = MeanProduct.apply
    (CATZero.segment (productCat (Ω := Ω) O n) _ _ t) m
  rw [segment_val x y ht, MeanProduct.apply_segment (fun _ => (O n).cat) _ _ ht]
  rfl

lemma point_segment (x y : Array (Ω := Ω) O) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    point O U (segment x y t) = CATZero.segment (catZero O U) (point O U x) (point O U y) t := by
  unfold point
  rw [section_segment x y ht]
  exact MetricLimit.point_segment _ _ _ ht

end OrbitLimit
end HyperbolicObstruction

noncomputable section
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace SamplingSequence
open OrbitLimit
universe u v w z
variable {F : Type u} [DecidableEq F] {Admissible : Finset F → Prop}
  {L Ω : ℕ → Type v} [∀ n, Fintype (L n)] [∀ n, Nonempty (L n)]
  [∀ n, DecidableEq (L n)] [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
  {label : ∀ n, Ω n → F → L n} (S : SamplingSequence F Admissible L Ω label)
  {X : ℕ → Type w} [∀ n, MetricSpace (X n)] {M : ℝ}
  (O : ∀ n, EnergyOrbit (L n) (X n) M)
  {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
include S hU

/-- Every actual labelled edge has unit limiting squared length, including
edges whose orientation is read backwards. -/
lemma limit_edge (x y : OrbitLimit.Array (Ω := Ω) O) (e : F)
    (σ : ∀ n, L n ≃ L n) (hM : 0 ≤ M)
    (hxy : ∀ n m, dist (x.val n m) (y.val n m) =
      dist (O n).base ((O n).isom (σ n (label n m e)) (O n).base)) :
    dist (point O U x) (point O U y) ^ 2 = 1 := by
  apply dist_sq_eq hU
  simpa only [hxy] using S.edge_energy O e σ hM

/-- The full distinct-field path estimate in the genuine mean-product
ultralimit. -/
lemma limit_path {G : ℕ → Type z} [∀ n, Group (G n)]
    (A : ∀ n, G n →* (X n ≃ᵢ X n)) (letter : ∀ n, L n → G n)
    (hact : ∀ n i, A n (letter n i) = (O n).isom i)
    (down : ∀ I J, I ⊆ J → Admissible J → Admissible I)
    (x y : OrbitLimit.Array (Ω := Ω) O) (σ : ∀ n, F → L n ≃ L n) (hM : 0 ≤ M)
    (w : List F) (hw : w.Nodup) (hadm : Admissible w.toFinset)
    (hxy : ∀ n m, dist (x.val n m) (y.val n m) =
      dist (O n).base (A n (OrbitWord.word (label n) (σ n) (letter n) m w) (O n).base)) :
    (w.length : ℝ) ≤ dist (point O U x) (point O U y) ^ 2 := by
  apply dist_sq_lower hU
  simpa only [hxy] using S.word_lower O A letter hact down σ hM w hw hadm

/-- Fixed-fraction points pass through the product ultralimit before making
any angle assertion. This is the precise exceptional ternary test. -/
lemma limit_fractional {I : Finset F} {e : F} (he : e ∉ I)
    (hI : Admissible (insert e I)) (σ : ∀ n, L n ≃ L n)
    (test : ∀ n, Ω n → X n)
    (depends : ∀ n a b, (∀ i ∈ I, label n a i = label n b i) → test n a = test n b)
    {B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) (htest : ∀ n m, dist (O n).base (test n m) ≤ B)
    (frame : ∀ n, Ω n → X n ≃ᵢ X n)
    (o x y : OrbitLimit.Array (Ω := Ω) O)
    (ho : ∀ n m, o.val n m = frame n m (O n).base)
    (hx : ∀ n m, x.val n m = frame n m (test n m))
    (hy : ∀ n m, y.val n m = frame n m ((O n).isom (σ n (label n m e)) (O n).base))
    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    a ^ 2 * dist (point O U o) (point O U x) ^ 2 +
      b ^ 2 * dist (point O U o) (point O U y) ^ 2 ≤
      dist (CATZero.segment (catZero O U) (point O U o) (point O U x) a)
        (CATZero.segment (catZero O U) (point O U o) (point O U y) b) ^ 2 := by
  rw [← point_segment o x ha, ← point_segment o y hb]
  apply le_of_forall_pos_le_add
  intro ε hε
  have he' := S.fractional_error O he hI σ test depends hM hB htest frame ha hb ε hε
  have hh : ∀ᶠ n in (U : Filter ℕ),
      a ^ 2 * (𝔼 m, dist (o.val n m) (x.val n m) ^ 2) +
        b ^ 2 * (𝔼 m, dist (o.val n m) (y.val n m) ^ 2) - ε ≤
      𝔼 m, dist ((OrbitLimit.segment o x a).val n m) ((OrbitLimit.segment o y b).val n m) ^ 2 := by
    filter_upwards [hU he'] with n hn
    simpa only [OrbitLimit.segment_val _ _ ha, OrbitLimit.segment_val _ _ hb, ho, hx, hy] using hn
  have ht := le_of_tendsto_of_tendsto
    ((((tendsto_dist_sq o x).const_mul (a ^ 2)).add ((tendsto_dist_sq o y).const_mul (b ^ 2))).sub_const ε)
    (tendsto_dist_sq (OrbitLimit.segment o x a) (OrbitLimit.segment o y b)) hh
  linarith

end SamplingSequence
end HyperbolicObstruction
end
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.Graph
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction
namespace MasterGraph
open IncidenceTemplate
abbrev Vertex := CoreGeometry.Vertex ⊕ TwoPath

def left (τ : TwoPath) : CoreGeometry.Vertex :=
  if τ.val.1.val.1 = τ.val.2.val.1 then .inr τ.val.1.val.2 else .inl τ.val.1.val.1
def middle (τ : TwoPath) : CoreGeometry.Vertex :=
  if τ.val.1.val.1 = τ.val.2.val.1 then .inl τ.val.1.val.1 else .inr τ.val.1.val.2
def right (τ : TwoPath) : CoreGeometry.Vertex :=
  if τ.val.1.val.1 = τ.val.2.val.1 then .inr τ.val.2.val.2 else .inl τ.val.2.val.1

def source : Field → Vertex
  | .inl e => .inl (.inl e.val.1)
  | .inr (τ, j) => if j = 0 then .inl (right τ) else .inr τ

def target : Field → Vertex
  | .inl e => .inl (.inr e.val.2)
  | .inr (τ, j) => if j = 0 then .inr τ else .inl (left τ)

/-- An oriented traversal of one of the fixed master fields. -/
structure Step (a b : Vertex) where
  field : Field
  forward : Bool
  endpoints : if forward then source field = a ∧ target field = b
    else target field = a ∧ source field = b

namespace Step

def pos (f : Field) : Step (source f) (target f) := ⟨f, true, by simp⟩
def neg (f : Field) : Step (target f) (source f) := ⟨f, false, by simp⟩
def symm {a b : Vertex} (s : Step a b) : Step b a :=
  ⟨s.field, !s.forward, by
    have hs := s.endpoints
    cases h : s.forward <;> simp only [h, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte] at hs ⊢ <;> exact hs.symm⟩

variable {a b : Vertex}
lemma endpoints_pos (s : Step a b) (h : s.forward = true) : source s.field = a ∧ target s.field = b := by
  simpa only [h, Bool.true_eq, ↓reduceIte] using s.endpoints
lemma endpoints_neg (s : Step a b) (h : s.forward = false) : target s.field = a ∧ source s.field = b := by
  simpa only [h, Bool.false_eq_true, ↓reduceIte] using s.endpoints
end Step

/-- Finite paths, with edges carrying their actual named fields. -/
inductive Path : Vertex → Vertex → Type
  | nil (a : Vertex) : Path a a
  | cons {a b c : Vertex} (s : Step a b) (p : Path b c) : Path a c

namespace Path
variable {a b c : Vertex}
def length : {a b : Vertex} → Path a b → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ p => p.length + 1

def fields : {a b : Vertex} → Path a b → List Field
  | _, _, .nil _ => []
  | _, _, .cons s p => s.field :: p.fields

lemma fields_length (p : Path a b) : p.fields.length = p.length := by
  induction p with
  | nil => rfl
  | cons s p ih => simp only [fields, List.length_cons, length, ih]

def append : {a b c : Vertex} → Path a b → Path b c → Path a c
  | _, _, _, .nil _, q => q
  | _, _, _, .cons s p, q => .cons s (append p q)

def symm : {a b : Vertex} → Path a b → Path b a
  | _, _, .nil a => .nil a
  | _, _, .cons s p => p.symm.append (.cons s.symm (.nil _))
end Path

/-- Core adjacency corresponds to the unique actual core field. -/
def coreStep {a b : CoreGeometry.Vertex} (h : CoreGeometry.Adjacent a b) : Step (.inl a) (.inl b) := by
  cases a with
  | inl r =>
    cases b with
    | inl r' => exact h.elim
    | inr l => exact Step.pos (.inl ⟨(r,l), h⟩)
  | inr l =>
    cases b with
    | inl r => exact Step.neg (.inl ⟨(r,l), h⟩)
    | inr l' => exact h.elim

/-- The unoriented field of a core adjacency. -/
def coreEdge {a b : CoreGeometry.Vertex} (h : CoreGeometry.Adjacent a b) : Edge := by
  cases a with
  | inl r =>
    cases b with
    | inl _ => exact h.elim
    | inr l => exact ⟨(r,l), h⟩
  | inr l =>
    cases b with
    | inl r => exact ⟨(r,l), h⟩
    | inr _ => exact h.elim

lemma coreStep_field {a b : CoreGeometry.Vertex} (h : CoreGeometry.Adjacent a b) :
    (coreStep h).field = .inl (coreEdge h) := by
  cases a <;> cases b <;> first | exact h.elim | rfl

lemma core_adj_ne {a b : CoreGeometry.Vertex} (h : CoreGeometry.Adjacent a b) : a ≠ b := by
  cases a <;> cases b <;> first | exact h.elim | exact Sum.inl_ne_inr | exact Sum.inr_ne_inl

lemma coreEdge_eq {a b c d : CoreGeometry.Vertex} (h : CoreGeometry.Adjacent a b)
    (h' : CoreGeometry.Adjacent c d) (he : coreEdge h = coreEdge h') :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    first | exact h.elim | exact h'.elim |
      (have hv := congrArg Subtype.val he;
        simp only [coreEdge, Prod.mk.injEq] at hv; aesop)

lemma coreEdge_fan {a b : CoreGeometry.Vertex} (h : CoreGeometry.Adjacent a b) (i : Fin 7) :
    coreEdge h ∈ fan i ↔ CoreGeometry.InFan i a b := by
  cases a <;> cases b <;> first | exact h.elim |
    (unfold fan; rw [Finset.mem_filter]; simp [coreEdge, isLoose, CoreGeometry.InFan])

lemma coreEdge_ne_consecutive {a b c : CoreGeometry.Vertex} (h : CoreGeometry.Adjacent a b)
    (h' : CoreGeometry.Adjacent b c) (hne : a ≠ c) : coreEdge h ≠ coreEdge h' := by
  intro he
  rcases coreEdge_eq h h' he with hh | hh
  · exact core_adj_ne h hh.1
  · exact hne hh.1

lemma coreEdge_ne_third {a b c d : CoreGeometry.Vertex} (h : CoreGeometry.Adjacent a b)
    (h' : CoreGeometry.Adjacent b c) (h'' : CoreGeometry.Adjacent c d) (hne : a ≠ c) :
    coreEdge h ≠ coreEdge h'' := by
  intro he
  rcases coreEdge_eq h h'' he with hh | hh
  · exact hne hh.1
  · exact core_adj_ne h' hh.2

lemma corePath_three_nodup {a b c d : CoreGeometry.Vertex} (h : CoreGeometry.Adjacent a b)
    (h' : CoreGeometry.Adjacent b c) (h'' : CoreGeometry.Adjacent c d)
    (hac : a ≠ c) (hbd : b ≠ d) :
    [(.inl (coreEdge h) : Field), .inl (coreEdge h'), .inl (coreEdge h'')].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq,
    not_or, List.nodup_nil, and_true, not_false_eq_true]
  exact ⟨⟨coreEdge_ne_consecutive h h' hac, coreEdge_ne_third h h' h'' hac⟩,
    coreEdge_ne_consecutive h' h'' hbd⟩

/-- The actual two core sides of a decoration. -/
def first (τ : TwoPath) : Step (.inl (left τ)) (.inl (middle τ)) :=
  ⟨.inl τ.val.1, if τ.val.1.val.1 = τ.val.2.val.1 then false else true, by
    by_cases h : τ.val.1.val.1 = τ.val.2.val.1 <;>
      simp [h, source, target, left, middle]⟩

def second (τ : TwoPath) : Step (.inl (middle τ)) (.inl (right τ)) :=
  ⟨.inl τ.val.2, if τ.val.1.val.1 = τ.val.2.val.1 then true else false, by
    by_cases h : τ.val.1.val.1 = τ.val.2.val.1
    · simp [h, source, target, middle, right]
    · have he := τ.property.2.resolve_left h
      simp [h, he, source, target, middle, right]⟩

lemma first_field (τ : TwoPath) : (first τ).field = .inl τ.val.1 := rfl
lemma second_field (τ : TwoPath) : (second τ).field = .inl τ.val.2 := rfl

/-- A fixed anchor and genuine paths in the finite literal core graph. -/
def root : Vertex := .inl (.inl 0)

theorem corePath_nonempty (v : CoreGeometry.Vertex) : Nonempty (Path root (.inl v)) := by
  rcases v with r | l
  · fin_cases r
    · exact ⟨(.nil _)⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 2)) (by decide)) (.cons (coreStep (a := (.inr 2)) (b := (.inl 1)) (by decide)) (.nil _)))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 1)) (by decide)) (.cons (coreStep (a := (.inr 1)) (b := (.inl 2)) (by decide)) (.nil _)))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 6)) (by decide)) (.cons (coreStep (a := (.inr 6)) (b := (.inl 3)) (by decide)) (.nil _)))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 2)) (by decide)) (.cons (coreStep (a := (.inr 2)) (b := (.inl 4)) (by decide)) (.nil _)))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 1)) (by decide)) (.cons (coreStep (a := (.inr 1)) (b := (.inl 5)) (by decide)) (.nil _)))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 6)) (by decide)) (.cons (coreStep (a := (.inr 6)) (b := (.inl 6)) (by decide)) (.nil _)))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 1)) (by decide)) (.cons (coreStep (a := (.inr 1)) (b := (.inl 7)) (by decide)) (.nil _)))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 2)) (by decide)) (.cons (coreStep (a := (.inr 2)) (b := (.inl 8)) (by decide)) (.nil _)))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 1)) (by decide)) (.cons (coreStep (a := (.inr 1)) (b := (.inl 9)) (by decide)) (.nil _)))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 6)) (by decide)) (.cons (coreStep (a := (.inr 6)) (b := (.inl 10)) (by decide)) (.nil _)))⟩
  · fin_cases l
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 1)) (by decide)) (.cons (coreStep (a := (.inr 1)) (b := (.inl 2)) (by decide)) (.cons (coreStep (a := (.inl 2)) (b := (.inr 0)) (by decide)) (.nil _))))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 1)) (by decide)) (.nil _))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 2)) (by decide)) (.nil _))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 1)) (by decide)) (.cons (coreStep (a := (.inr 1)) (b := (.inl 5)) (by decide)) (.cons (coreStep (a := (.inl 5)) (b := (.inr 3)) (by decide)) (.nil _))))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 1)) (by decide)) (.cons (coreStep (a := (.inr 1)) (b := (.inl 2)) (by decide)) (.cons (coreStep (a := (.inl 2)) (b := (.inr 4)) (by decide)) (.nil _))))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 1)) (by decide)) (.cons (coreStep (a := (.inr 1)) (b := (.inl 5)) (by decide)) (.cons (coreStep (a := (.inl 5)) (b := (.inr 5)) (by decide)) (.nil _))))⟩
    · exact ⟨(.cons (coreStep (a := (.inl 0)) (b := (.inr 6)) (by decide)) (.nil _))⟩


def corePath (v : CoreGeometry.Vertex) : Path root (.inl v) := Classical.choice (corePath_nonempty v)

def route (v : Vertex) : Path root v :=
  match v with
  | .inl v => corePath v
  | .inr τ => (corePath (right τ)).append (.cons (Step.pos (.inr (τ,0))) (.nil _))

lemma admissible_down (I J : Finset Field) (hIJ : I ⊆ J) (hJ : Admissible J) : Admissible I := by
  rcases hJ with ⟨hzero, hcard, hfan⟩ | ⟨τ, hτ, hc⟩
  · left
    refine ⟨Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => ?_), ?_, ?_⟩
    · have hh := Finset.toRight_subset_toRight hIJ hx
      rw [hzero] at hh
      exact Finset.notMem_empty _ hh
    · exact (Finset.card_le_card (Finset.toLeft_subset_toLeft hIJ)).trans hcard
    · intro i
      exact (Finset.card_le_card (Finset.inter_subset_inter (Finset.toLeft_subset_toLeft hIJ)
        (Finset.Subset.refl _))).trans (hfan i)
  · exact Or.inr ⟨τ, hIJ.trans hτ, (Finset.card_le_card hIJ).trans hc⟩

lemma admissible_core_triple (e f g : Edge)
    (hq : ∀ i, ¬(e ∈ fan i ∧ f ∈ fan i ∧ g ∈ fan i)) :
    Admissible {(.inl e : Field), .inl f, .inl g} := by
  left
  refine ⟨by ext x; simp, ?_⟩
  have hleft : ({(.inl e : Field), .inl f, .inl g} : Finset Field).toLeft = {e,f,g} := by
    ext x
    simp
  rw [hleft]
  refine ⟨Finset.card_le_three, fun i => ?_⟩
  unfold fanCount
  have hpair (a b : Edge) : ({a,b} : Finset Edge).card ≤ 2 := Finset.card_le_two
  by_cases he : e ∈ fan i
  · by_cases hf : f ∈ fan i
    · have hg : g ∉ fan i := fun hg => hq i ⟨he, hf, hg⟩
      apply (Finset.card_le_card (show {e,f,g} ∩ fan i ⊆ {e,f} from ?_)).trans (hpair e f)
      intro x hx
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx.1 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (hg (h ▸ hx.2)).elim
    · apply (Finset.card_le_card (show {e,f,g} ∩ fan i ⊆ {e,g} from ?_)).trans (hpair e g)
      intro x hx
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx.1 with h | h | h
      · exact Or.inl h
      · exact (hf (h ▸ hx.2)).elim
      · exact Or.inr h
  · apply (Finset.card_le_card (show {e,f,g} ∩ fan i ⊆ {f,g} from ?_)).trans (hpair f g)
    intro x hx
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx.1 with h | h | h
    · exact (he (h ▸ hx.2)).elim
    · exact Or.inl h
    · exact Or.inr h

lemma corePath_three_admissible {a b c d : CoreGeometry.Vertex} (h : CoreGeometry.Adjacent a b)
    (h' : CoreGeometry.Adjacent b c) (h'' : CoreGeometry.Adjacent c d)
    (hq : CoreGeometry.ThreeQuota a b c d) :
    Admissible [(.inl (coreEdge h) : Field), .inl (coreEdge h'), .inl (coreEdge h'')].toFinset := by
  simp only [List.toFinset_cons, List.toFinset_nil, Finset.insert_empty]
  apply admissible_core_triple
  intro i hi
  exact hq i ⟨(coreEdge_fan h i).mp hi.1, (coreEdge_fan h' i).mp hi.2.1,
    (coreEdge_fan h'' i).mp hi.2.2⟩

end MasterGraph
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.GraphAction
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction
namespace MasterGraph
open IncidenceTemplate

namespace Step
variable {G L : Type*} [Group G]
def value {a b : Vertex} (s : Step a b) (label : Field → L) (letter : L → G) : G :=
  if s.forward then letter (label s.field) else (letter (label s.field))⁻¹

lemma value_symm {a b : Vertex} (s : Step a b) (label : Field → L) (letter : L → G) :
    s.symm.value label letter = (s.value label letter)⁻¹ := by
  cases h : s.forward <;> simp [value, symm, h]
end Step

namespace Path
variable {G L : Type*} [Group G] {a b c : Vertex}
def eval (label : Field → L) (letter : L → G) : {a b : Vertex} → Path a b → G
  | _, _, .nil _ => 1
  | _, _, .cons s p => s.value label letter * p.eval label letter

lemma eval_append (label : Field → L) (letter : L → G) (p : Path a b) (q : Path b c) :
    (p.append q).eval label letter = p.eval label letter * q.eval label letter := by
  induction p with
  | nil => simp [append, eval]
  | cons s p ih => simp only [append, eval, ih, mul_assoc]

lemma eval_symm (label : Field → L) (letter : L → G) (p : Path a b) :
    p.symm.eval label letter = (p.eval label letter)⁻¹ := by
  induction p with
  | nil => simp [symm, eval]
  | cons s p ih => simp [symm, eval_append, eval, ih, Step.value_symm]

/-- A field-sign map is compatible with each actual edge traversal. -/
def Compatible (σ : Field → Bool) : {a b : Vertex} → Path a b → Prop
  | _, _, .nil _ => True
  | _, _, .cons s p => σ s.field = s.forward ∧ p.Compatible σ

lemma compatible_congr (p : Path a b) {σ τ : Field → Bool}
    (h : ∀ f ∈ p.fields, σ f = τ f) (hp : p.Compatible σ) : p.Compatible τ := by
  induction p with
  | nil => trivial
  | cons s p ih =>
    exact ⟨(h s.field (by simp [fields])).symm.trans hp.1,
      ih (fun f hf => h f (by simp [fields, hf])) hp.2⟩

lemma exists_compatible (p : Path a b) (h : p.fields.Nodup) : ∃ σ, p.Compatible σ := by
  classical
  induction p with
  | nil => exact ⟨fun _ => true, trivial⟩
  | cons s p ih =>
    obtain ⟨σ, hσ⟩ := ih (List.nodup_cons.mp h).2
    refine ⟨Function.update σ s.field s.forward, ?_, ?_⟩
    · simp
    · apply p.compatible_congr (σ := σ) _ hσ
      intro f hf
      rw [Function.update_of_ne]
      intro he
      exact (List.nodup_cons.mp h).1 (he ▸ hf)

def read (inv : L ≃ L) (σ : Field → Bool) (f : Field) : L ≃ L :=
  if σ f then Equiv.refl L else inv

lemma eval_word (p : Path a b) {σ : Field → Bool} (hσ : p.Compatible σ)
    (label : Field → L) (letter : L → G) (inv : L ≃ L)
    (hinv : ∀ i, letter (inv i) = (letter i)⁻¹) :
    p.eval label letter = OrbitWord.word (fun _ : Unit => label) (read inv σ) letter () p.fields := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    simp only [eval, fields, OrbitWord.cons, ih hσ.2]
    congr 1
    cases hs : s.forward <;> simp [Step.value, read, hσ.1, hs, hinv]

lemma bound {X : Type*} [MetricSpace X] (A : G →* (X ≃ᵢ X)) (o : X)
    (label : Field → L) (letter : L → G) {M : ℝ}
    (hb : ∀ i, dist o (A (letter i) o) ≤ M) (p : Path a b) :
    dist o (A (p.eval label letter) o) ≤ p.length * M := by
  induction p with
  | nil => simp [eval, length]
  | cons s p ih =>
    have hs : dist o (A (s.value label letter) o) ≤ M := by
      cases h : s.forward
      · simpa only [Step.value, h, Bool.false_eq_true, ↓reduceIte,
          IsometricAction.displacement_inv] using hb (label s.field)
      · simpa only [Step.value, h, ↓reduceIte] using hb (label s.field)
    have hh := (IsometricAction.displacement_mul_le A o _ _).trans (add_le_add hs ih)
    simpa [eval, length, add_mul, add_comm M] using hh
end Path

/-- Actual consistency of the labelled graph in a group, not a metric
configuration or a conclusion of the sampling argument. -/
structure Potential {L G : Type*} [Group G] (label : Field → L) (letter : L → G) where
  val : Vertex → G
  root_one : val root = 1
  edge : ∀ f, val (target f) = val (source f) * letter (label f)

namespace Potential
variable {L G : Type*} [Group G] {label : Field → L} {letter : L → G}
  (g : Potential label letter)

lemma step {a b : Vertex} (s : Step a b) : g.val b = g.val a * s.value label letter := by
  cases h : s.forward
  · obtain ⟨ha,hb⟩ := s.endpoints_neg h
    simp only [Step.value, h, Bool.false_eq_true, ↓reduceIte]
    have hh := g.edge s.field
    simp only [ha,hb] at hh
    rw [hh, mul_assoc, mul_inv_cancel, mul_one]
  · obtain ⟨ha,hb⟩ := s.endpoints_pos h
    simp only [Step.value, h, ↓reduceIte]
    simpa only [ha,hb] using g.edge s.field

lemma path {a b : Vertex} (p : Path a b) : g.val b = g.val a * p.eval label letter := by
  induction p with
  | nil => simp [Path.eval]
  | cons s p ih => rw [ih, g.step s, mul_assoc]; rfl

lemma route (v : Vertex) : g.val v = (MasterGraph.route v).eval label letter := by
  simpa only [g.root_one, one_mul] using g.path (MasterGraph.route v)

lemma orbit_path {X : Type*} [MetricSpace X] (A : G →* (X ≃ᵢ X)) (o : X)
    {a b : Vertex} (p : Path a b) :
    dist (A (g.val a) o) (A (g.val b) o) = dist o (A (p.eval label letter) o) := by
  rw [g.path p, map_mul, IsometryEquiv.mul_apply]
  exact (A (g.val a)).isometry.dist_eq _ _

/-- Rooted potentials are provided by the actual cycle relators on fixed routes. -/
def of_relators (label : Field → L) (letter : L → G)
    (hroot : (MasterGraph.route root).eval label letter = 1)
    (hloop : ∀ f, ((MasterGraph.route (source f)).append
      (.cons (Step.pos f) (MasterGraph.route (target f)).symm)).eval label letter = 1) :
    Potential label letter where
  val v := (MasterGraph.route v).eval label letter
  root_one := hroot
  edge f := by
    have hh := hloop f
    simp only [Path.eval_append, Path.eval, Step.value, Step.pos, ↓reduceIte,
      Path.eval_symm] at hh
    exact (eq_of_mul_inv_eq_one (by simpa only [← mul_assoc] using hh)).symm

end Potential
end MasterGraph
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.GraphSquares
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction
namespace MasterGraph
open IncidenceTemplate

lemma code_injective : Function.Injective code := by
  intro e f hh
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext
  all_goals
    have he := e.val.2.isLt
    have hf := f.val.2.isLt
    unfold code at hh
    omega

/-- Every literal nonbacktracking core two-path is one of the ninety
square slots, up to reversal. -/
lemma twoPath_complete {a b c : CoreGeometry.Vertex}
    (hab : CoreGeometry.Adjacent a b) (hbc : CoreGeometry.Adjacent b c) (hac : a ≠ c) :
    ∃ τ : TwoPath, (left τ = a ∧ middle τ = b ∧ right τ = c) ∨
      (left τ = c ∧ middle τ = b ∧ right τ = a) := by
  rcases a with r | l <;> rcases b with r' | l' <;> rcases c with r'' | l''
  all_goals first | exact hab.elim | exact hbc.elim | skip
  · have hne : r ≠ r'' := fun he => hac (congrArg Sum.inl he)
    let e : Edge := ⟨(r,l'), hab⟩
    let f : Edge := ⟨(r'',l'), hbc⟩
    have hcode : code e ≠ code f := fun he => hne (congrArg (fun e : Edge => e.val.1) (code_injective he))
    by_cases hlt : code e < code f
    · refine ⟨⟨(e,f), hlt, Or.inr rfl⟩, Or.inl ?_⟩
      simp [left, middle, right, e, f, hne]
    · refine ⟨⟨(f,e), lt_of_le_of_ne (Nat.le_of_not_gt hlt) (Ne.symm hcode), Or.inr rfl⟩, Or.inr ?_⟩
      simp [left, middle, right, e, f, Ne.symm hne]
  · have hne : l ≠ l'' := fun he => hac (congrArg Sum.inr he)
    let e : Edge := ⟨(r',l), hab⟩
    let f : Edge := ⟨(r',l''), hbc⟩
    have hcode : code e ≠ code f := fun he => hne (congrArg (fun e : Edge => e.val.2) (code_injective he))
    by_cases hlt : code e < code f
    · refine ⟨⟨(e,f), hlt, Or.inl rfl⟩, Or.inl ?_⟩
      simp [left, middle, right, e, f]
    · refine ⟨⟨(f,e), lt_of_le_of_ne (Nat.le_of_not_gt hlt) (Ne.symm hcode), Or.inl rfl⟩, Or.inr ?_⟩
      simp [left, middle, right, e, f]

lemma square_core_ne (τ : TwoPath) : τ.val.1 ≠ τ.val.2 := by
  intro he
  have hh := τ.property.1
  rw [he] at hh
  exact (lt_irrefl _ hh)

lemma admissible_square_pair (τ : TwoPath) (e f : Field)
    (he : e ∈ squareSupport τ) (hf : f ∈ squareSupport τ) : Admissible {e,f} := by
  exact Or.inr ⟨τ, by simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro he hf,
    Finset.card_le_two⟩

lemma first_mem_square (τ : TwoPath) : (first τ).field ∈ squareSupport τ := by
  simp [first_field, squareSupport]
lemma second_mem_square (τ : TwoPath) : (second τ).field ∈ squareSupport τ := by
  simp [second_field, squareSupport]
lemma fresh_mem_square (τ : TwoPath) (j : Fin 2) : (.inr (τ,j) : Field) ∈ squareSupport τ := by
  fin_cases j <;> simp [squareSupport]

end MasterGraph
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.GraphLimit
section
namespace OAI

section
section


noncomputable section
open scoped BigOperators
open Filter Topology
namespace HyperbolicObstruction
namespace MasterGraph
open IncidenceTemplate OrbitLimit
universe u v w
variable {L Ω : ℕ → Type u} [∀ n, Fintype (L n)] [∀ n, Nonempty (L n)]
  [∀ n, DecidableEq (L n)] [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
  {label : ∀ n, Ω n → Field → L n}
  {X : ℕ → Type v} [∀ n, MetricSpace (X n)] {M : ℝ}
  (O : ∀ n, EnergyOrbit (L n) (X n) M)
  {G : ℕ → Type w} [∀ n, Group (G n)]
  (A : ∀ n, G n →* (X n ≃ᵢ X n)) (letter : ∀ n, L n → G n)
  (hact : ∀ n i, A n (letter n i) = (O n).isom i)
  (g : ∀ n m, Potential (label n m) (letter n)) (hM : 0 ≤ M)

/-- The actual graph-valued orbit array, uniformly bounded using the fixed
finite route to each vertex. -/
def array (v : Vertex) : OrbitLimit.Array (Ω := Ω) O where
  val n m := A n ((g n m).val v) (O n).base
  bound := by
    refine ⟨(route v).length * M, mul_nonneg (by positivity) hM, fun n m => ?_⟩
    rw [(g n m).route v]
    exact Path.bound (A n) (O n).base _ _
      (fun i => by rw [hact]; exact (O n).bound i) _

variable (S : SamplingSequence Field Admissible L Ω label)
  {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
  (inv : ∀ n, L n ≃ L n) (hinv : ∀ n i, letter n (inv n i) = (letter n i)⁻¹)

abbrev limit (v : Vertex) : OrbitLimit.Space (Ω := Ω) O U :=
  OrbitLimit.point O U (array O A letter hact g hM v)

include S hU in
lemma side {a b : Vertex} (s : Step a b) :
    dist (limit (U := U) O A letter hact g hM a) (limit (U := U) O A letter hact g hM b) ^ 2 = 1 := by
  apply S.limit_edge O hU _ _ s.field (fun n => Equiv.refl (L n)) hM
  intro n m
  change dist (A n ((g n m).val a) (O n).base) (A n ((g n m).val b) (O n).base) = _
  rw [(g n m).orbit_path (A n) (O n).base (.cons s (.nil _))]
  simp only [Path.eval, mul_one, Equiv.refl_apply]
  cases hs : s.forward
  · simp only [Step.value, hs, Bool.false_eq_true, ↓reduceIte,
      IsometricAction.displacement_inv, hact]
  · simp only [Step.value, hs, ↓reduceIte, hact]

include S hU hinv in
lemma path_lower {a b : Vertex} (p : Path a b) (hp : p.fields.Nodup)
    (hadm : Admissible p.fields.toFinset) :
    (p.length : ℝ) ≤ dist (limit (U := U) O A letter hact g hM a) (limit (U := U) O A letter hact g hM b) ^ 2 := by
  obtain ⟨σ,hσ⟩ := p.exists_compatible hp
  rw [← p.fields_length]
  apply S.limit_path O hU A letter hact admissible_down _ _
    (fun n => Path.read (inv n) σ) hM p.fields hp hadm
  intro n m
  change dist (A n ((g n m).val a) (O n).base) (A n ((g n m).val b) (O n).base) = _
  rw [(g n m).orbit_path (A n) (O n).base p]
  have he := p.eval_word hσ (label n m) (letter n) (inv n) (hinv n)
  simp only [he, OrbitWord.word]

include S hU hinv in
lemma square_twoStep (τ : TwoPath) :
    dist (limit (U := U) O A letter hact g hM (.inl (left τ)))
      (limit (U := U) O A letter hact g hM (.inl (right τ))) ^ 2 = 2 := by
  let a := limit (U := U) O A letter hact g hM (.inl (left τ))
  let b := limit (U := U) O A letter hact g hM (.inl (middle τ))
  let c := limit (U := U) O A letter hact g hM (.inl (right τ))
  let d := limit (U := U) O A letter hact g hM (.inr τ)
  have hab : dist a b ^ 2 = 1 := side O A letter hact g hM S hU (first τ)
  have hbc : dist b c ^ 2 = 1 := side O A letter hact g hM S hU (second τ)
  have hcd : dist c d ^ 2 = 1 := side O A letter hact g hM S hU (Step.pos (.inr (τ,0)))
  have hda : dist d a ^ 2 = 1 := by
    simpa only [source, target, show (1 : Fin 2) ≠ 0 from by decide, ↓reduceIte] using
      side O A letter hact g hM S hU (Step.pos (.inr (τ,1)))
  have hac : 2 ≤ dist a c ^ 2 := by
    let p := Path.cons (first τ) (.cons (second τ) (.nil _))
    have hp : p.fields.Nodup := by simpa [p, Path.fields, first_field, second_field] using square_core_ne τ
    have ha : Admissible p.fields.toFinset := by
      simpa only [p, Path.fields, List.toFinset_cons, List.toFinset_nil, Finset.insert_empty] using
        admissible_square_pair τ _ _ (first_mem_square τ) (second_mem_square τ)
    exact path_lower O A letter hact g hM S hU inv hinv p hp ha
  have hbd : 2 ≤ dist b d ^ 2 := by
    let p := Path.cons (second τ) (.cons (Step.pos (.inr (τ,0))) (.nil _))
    have hp : p.fields.Nodup := by simp [p, Path.fields, second_field, Step.pos]
    have ha : Admissible p.fields.toFinset := by
      simpa only [p, Path.fields, Step.pos, List.toFinset_cons, List.toFinset_nil, Finset.insert_empty] using
        admissible_square_pair τ _ _ (second_mem_square τ) (fresh_mem_square τ 0)
    exact path_lower O A letter hact g hM S hU inv hinv p hp ha
  have hq := CATZero.quadrilateral (OrbitLimit.catZero O U) a b c d
  rw [hab,hbc,hcd,hda] at hq
  nlinarith [sq_nonneg (dist (CATZero.mid (OrbitLimit.catZero O U) a c)
    (CATZero.mid (OrbitLimit.catZero O U) b d))]

include S hU hinv in
/-- Source Proposition configuration (i), constructed from matches, paths,
unit edge expectations, and decorating-square rigidity. -/
theorem metricCore : CoreGeometry.MetricCore
    (fun v => limit (U := U) O A letter hact g hM (.inl v)) := by
  constructor
  · intro a b hab
    exact side O A letter hact g hM S hU (coreStep hab)
  · intro a b c hab hbc hac
    obtain ⟨τ, hh | hh⟩ := twoPath_complete hab hbc hac
    · rw [← hh.1, ← hh.2.2]
      exact square_twoStep O A letter hact g hM S hU inv hinv τ
    · rw [← hh.1, ← hh.2.2, dist_comm]
      exact square_twoStep O A letter hact g hM S hU inv hinv τ
  · intro a b c d hab hbc hcd hac hbd hq
    let p := Path.cons (coreStep hab) (.cons (coreStep hbc) (.cons (coreStep hcd) (.nil _)))
    have hp : p.fields.Nodup := by
      simpa only [p, Path.fields, coreStep_field] using corePath_three_nodup hab hbc hcd hac hbd
    have ha : Admissible p.fields.toFinset := by
      simpa only [p, Path.fields, coreStep_field] using corePath_three_admissible hab hbc hcd hq
    exact path_lower O A letter hact g hM S hU inv hinv p hp ha

end MasterGraph
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.Exceptional
section
namespace OAI

section
section


noncomputable section
open Filter Topology
namespace HyperbolicObstruction
namespace CoreGeometry.MetricCore
variable {Y : Type*} [MetricSpace Y] {z : CoreGeometry.Vertex → Y}
  (D : CoreGeometry.MetricCore z) (h : CATZero Y)
include D

lemma exceptional_radius :
    dist (z (.inr 4)) (CATZero.mid h (z (.inl 2)) (z (.inl 9))) ^ 2 = 1 / 2 := by
  have hm := CATZero.square_mid h
    (D.side (.inl 2) (.inr 4) (by decide))
    (D.side (.inr 4) (.inl 9) (by decide))
    (D.side (.inl 9) (.inr 1) (by decide))
    (D.side (.inr 1) (.inl 2) (by decide))
    (D.twoStep (.inl 2) (.inr 4) (.inl 9) (by decide) (by decide) (by decide))
    (D.twoStep (.inr 4) (.inl 2) (.inr 1) (by decide) (by decide) (by decide))
  rw [hm, CATZero.mid, CATZero.segment_left h _ _ (by norm_num)]
  have hd := D.twoStep (.inr 4) (.inl 2) (.inr 1) (by decide) (by decide) (by decide)
  nlinarith
end CoreGeometry.MetricCore

namespace MasterGraph
open IncidenceTemplate OrbitLimit

def excC : Edge := ⟨(2,4), by decide⟩
def excY : Edge := ⟨(9,4), by decide⟩
def excD : Edge := ⟨(3,4), by decide⟩
def excI : Finset Field := { .inl excC, .inl excY }

lemma exc_not : (.inl excD : Field) ∉ excI := by decide
lemma exc_admissible : Admissible (insert (.inl excD) excI) := by
  left
  constructor
  · decide
  · unfold CoreAdmissible
    decide

universe u v w
variable {L Ω : ℕ → Type u} [∀ n, Fintype (L n)]
  {label : ∀ n, Ω n → Field → L n}
  {X : ℕ → Type v} [∀ n, MetricSpace (X n)] {M : ℝ}
  (O : ∀ n, EnergyOrbit (L n) (X n) M)
  {G : ℕ → Type w} [∀ n, Group (G n)]
  (A : ∀ n, G n →* (X n ≃ᵢ X n)) (letter : ∀ n, L n → G n)
  (hact : ∀ n i, A n (letter n i) = (O n).isom i)
  (g : ∀ n m, Potential (label n m) (letter n)) (hM : 0 ≤ M)
  (inv : ∀ n, L n ≃ L n) (hinv : ∀ n i, letter n (inv n i) = (letter n i)⁻¹)

include hinv in
lemma array_inverse (e : Edge) (n : ℕ) (m : Ω n) :
    (array O A letter hact g hM (.inl (.inl e.val.1))).val n m =
      A n ((g n m).val (.inl (.inr e.val.2)))
        ((O n).isom (inv n (label n m (.inl e))) (O n).base) := by
  have he := (g n m).step (Step.neg (.inl e))
  simp only [source, target, Step.value, Step.neg, Bool.false_eq_true, ↓reduceIte] at he
  change A n ((g n m).val (.inl (.inl e.val.1))) (O n).base = _
  rw [he, map_mul, IsometryEquiv.mul_apply, ← hinv, hact]

def excTest (n : ℕ) (m : Ω n) : X n :=
  CATZero.mid (O n).cat
    ((O n).isom (inv n (label n m (.inl excC))) (O n).base)
    ((O n).isom (inv n (label n m (.inl excY))) (O n).base)

lemma excTest_depends (n : ℕ) (a b : Ω n)
    (hab : ∀ i ∈ excI, label n a i = label n b i) :
    excTest (label := label) O inv n a = excTest (label := label) O inv n b := by
  have hc := hab (.inl excC) (by simp [excI])
  have hy := hab (.inl excY) (by simp [excI])
  simp only [excTest, hc, hy]

lemma excTest_bound (n : ℕ) (m : Ω n) : dist (O n).base (excTest (label := label) O inv n m) ≤ 2 * M := by
  let x := (O n).isom (inv n (label n m (.inl excC))) (O n).base
  let y := (O n).isom (inv n (label n m (.inl excY))) (O n).base
  have hx : dist (O n).base x ≤ M := (O n).bound _
  have hy : dist (O n).base y ≤ M := (O n).bound _
  have hxy : dist x y ≤ 2 * M := by
    have ht := dist_triangle x (O n).base y
    rw [dist_comm x (O n).base] at ht
    linarith
  have ht := dist_triangle (O n).base x (excTest (label := label) O inv n m)
  change dist (O n).base (excTest (label := label) O inv n m) ≤ _
  change dist (O n).base (excTest (label := label) O inv n m) ≤ dist (O n).base x +
    dist x (CATZero.segment (O n).cat x y (1/2)) at ht
  rw [CATZero.segment_left _ _ _ (by norm_num)] at ht
  linarith

variable [∀ index, Nonempty (L index)] [∀ index, DecidableEq (L index)]
  [∀ index, Fintype (Ω index)] [∀ index, Nonempty (Ω index)]
  (S : SamplingSequence Field Admissible L Ω label)
  {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)

include hinv S hU in
/-- The source's decisive test is applied to the two actual C fields and
loose D field; its test depends only on the indicated two labels. -/
theorem exceptionalTest : CoreGeometry.ExceptionalTest (OrbitLimit.catZero O U)
    (fun v => limit (U := U) O A letter hact g hM (.inl v)) := by
  let p := array O A letter hact g hM (.inl (.inl 2))
  let q := array O A letter hact g hM (.inl (.inl 9))
  let o := array O A letter hact g hM (.inl (.inr 4))
  let z := array O A letter hact g hM (.inl (.inl 3))
  let J := OrbitLimit.segment p q (1/2)
  let frame (n : ℕ) (m : Ω n) := A n ((g n m).val (.inl (.inr 4)))
  have hhalf : (1/2 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have hp (n : ℕ) (m : Ω n) : p.val n m =
      frame n m ((O n).isom (inv n (label n m (.inl excC))) (O n).base) :=
    array_inverse O A letter hact g hM inv hinv excC n m
  have hq (n : ℕ) (m : Ω n) : q.val n m =
      frame n m ((O n).isom (inv n (label n m (.inl excY))) (O n).base) :=
    array_inverse O A letter hact g hM inv hinv excY n m
  have hJ (n : ℕ) (m : Ω n) : J.val n m = frame n m (excTest (label := label) O inv n m) := by
    rw [OrbitLimit.segment_val p q hhalf, hp, hq]
    exact (CATZero.isometry_segment (O n).cat (frame n m) _ _ hhalf).symm
  have hz (n : ℕ) (m : Ω n) : z.val n m =
      frame n m ((O n).isom (inv n (label n m (.inl excD))) (O n).base) :=
    array_inverse O A letter hact g hM inv hinv excD n m
  have hJlim : point O U J = CATZero.mid (OrbitLimit.catZero O U) (point O U p) (point O U q) :=
    OrbitLimit.point_segment p q hhalf
  have D := metricCore O A letter hact g hM S hU inv hinv
  have hrad : dist (point O U o) (point O U J) ^ 2 = 1 / 2 := by
    rw [hJlim]
    exact D.exceptional_radius (OrbitLimit.catZero O U)
  have hside : dist (point O U o) (point O U z) ^ 2 = 1 :=
    D.side (.inr 4) (.inl 3) (by decide)
  intro t ht
  have he := S.limit_fractional O hU exc_not exc_admissible inv (excTest (label := label) O inv)
    (excTest_depends O inv) hM (show 0 ≤ 2 * M by positivity) (excTest_bound O inv) frame
    o J z (fun _ _ => rfl) hJ hz (a := t) (b := t) ⟨ht.1.le,ht.2⟩ ⟨ht.1.le,ht.2⟩
  rw [hrad, hside, hJlim] at he
  convert he using 1
  ring

include O A letter hact g hM hinv S hU in
/-- No sequence of consistent literal-master-pattern actions with the
sampling conclusions can exist. -/
theorem impossible_sequence : False :=
  (metricCore O A letter hact g hM S hU inv hinv).impossible (OrbitLimit.catZero O U)
    (exceptionalTest O A letter hact g hM inv hinv S hU)

end MasterGraph
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.Selection
section
namespace OAI

section
section


noncomputable section
open Filter Topology
namespace HyperbolicObstruction

universe a b c
/-- A genuine action on an arbitrary chosen space in the specified universe. -/
structure CATActionWitness (G : Type a) [Group G] where
  Space : Type b
  metric : MetricSpace Space
  nonempty : Nonempty Space
  proper : ProperSpace Space
  complete : CompleteSpace Space
  cat : CATZero Space
  action : GeometricAction G Space

attribute [instance] CATActionWitness.metric CATActionWitness.nonempty
  CATActionWitness.proper CATActionWitness.complete

lemma catActionWitness_iff {G : Type a} [Group G] :
    Nonempty (CATActionWitness.{a,b} G) ↔ ¬ NoGeometricCATZeroAction.{b} G := by
  classical
  constructor
  · rintro ⟨W⟩ h
    exact (h W.Space W.metric W.nonempty W.proper W.complete W.cat).false W.action
  · intro h
    simp only [NoGeometricCATZeroAction, not_forall] at h
    obtain ⟨X, m, hn, hp, hc, hcat, ha⟩ := h
    exact ⟨⟨X, m, hn, hp, hc, hcat, Classical.choice (not_isEmpty_iff.mp ha)⟩⟩

namespace SamplingSequence
variable {F : Type*} [DecidableEq F] {Adm : Finset F → Prop}
  {L Ω : ℕ → Type*} [∀ n, Fintype (L n)] [∀ n, Nonempty (L n)]
  [∀ n, DecidableEq (L n)] [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
  {label : ∀ n, Ω n → F → L n}

theorem reindex (S : SamplingSequence F Adm L Ω label) (f : ℕ → ℕ)
    (hf : Tendsto f atTop atTop) :
    @SamplingSequence F _ Adm (L ∘ f) (Ω ∘ f)
      (fun n => inferInstanceAs (Fintype (L (f n))))
      (fun n => inferInstanceAs (Nonempty (L (f n))))
      (fun n => inferInstanceAs (DecidableEq (L (f n))))
      (fun n => inferInstanceAs (Fintype (Ω (f n))))
      (fun n => inferInstanceAs (Nonempty (Ω (f n))))
      (fun n => label (f n)) := by
  let : ∀ n, Fintype ((L ∘ f) n) := fun n => inferInstanceAs (Fintype (L (f n)))
  let : ∀ n, Nonempty ((L ∘ f) n) := fun n => inferInstanceAs (Nonempty (L (f n)))
  let : ∀ n, DecidableEq ((L ∘ f) n) := fun n => inferInstanceAs (DecidableEq (L (f n)))
  let : ∀ n, Fintype ((Ω ∘ f) n) := fun n => inferInstanceAs (Fintype (Ω (f n)))
  let : ∀ n, Nonempty ((Ω ∘ f) n) := fun n => inferInstanceAs (Nonempty (Ω (f n)))
  refine ⟨fun e => (S.singleton e).comp hf, ?_⟩
  intro I e he ha k
  obtain ⟨η, hη, hh⟩ := S.star I e he ha k
  exact ⟨η ∘ f, hη.comp hf, hf.eventually hh⟩
end SamplingSequence

namespace MasterGraph
open IncidenceTemplate
variable {L Ω : ℕ → Type a} [∀ n, Fintype (L n)] [∀ n, Nonempty (L n)]
  [∀ n, DecidableEq (L n)] [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
  {label : ∀ n, Ω n → Field → L n}
  {G : ℕ → Type c} [∀ n, Group (G n)] [∀ n, Infinite (G n)]
  (letter : ∀ n, L n → G n) (inv : ∀ n, L n ≃ L n)
  (hinv : ∀ n i, letter n (inv n i) = (letter n i)⁻¹)
  (hgen : ∀ n, Subgroup.closure (Set.range (letter n)) = ⊤)
  (g : ∀ n m, Potential (label n m) (letter n))
  (S : SamplingSequence Field Admissible L Ω label)
  (Row : ∀ n, L n → Type a) [∀ n i, Fintype (Row n i)]
  (κ : ∀ n i, FiniteLaw (Row n i)) (row : ∀ n i, Row n i → Fin 5 → L n)
  (hrow : ∀ n i r, (List.ofFn (letter n ∘ row n i r)).prod = (letter n i)⁻¹)
  (hmarg : ∀ n i j l, ((κ n i).map (fun r => row n i r j)).mass l ≤ 2 / Fintype.card (L n))

include hinv hgen g S κ hrow hmarg in
/-- The geometric half of selection: any infinite-group sequence with the
literal sampling assertions and six-letter rows has a no-action member. -/
theorem exists_noAction : ∃ n, NoGeometricCATZeroAction.{b} (G n) := by
  classical
  by_contra! h
  have hw (n : ℕ) : Nonempty (CATActionWitness.{c,b} (G n)) := catActionWitness_iff.mpr (h n)
  let W n := Classical.choice (hw n)
  have hn (n : ℕ) := EnergyOrbit.exists_of_geometric (W n).cat (W n).action
    (letter n) (inv n) (hinv n) (hgen n) (Row n) (κ n) (row n) (hrow n) (hmarg n)
  choose r hr O hO using hn
  let A (n : ℕ) := MetricScale.action (W n).action.act (r := r n) (hr := hr n)
  have hact (n : ℕ) (i : L n) : A n (letter n i) = (O n).isom i := (hO n i).symm
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  exact impossible_sequence O A letter hact g (by norm_num) inv hinv S hU

include hinv hgen g S κ hrow hmarg in
/-- Eventually the groups admit no geometric CAT(0) action. -/
theorem eventually_noAction : ∀ᶠ n in atTop, NoGeometricCATZeroAction.{b} (G n) := by
  classical
  by_contra h
  obtain ⟨f, hf, hn⟩ := exists_seq_forall_of_frequently (show ∃ᶠ n in atTop,
    ¬ NoGeometricCATZeroAction.{b} (G n) from by simpa only [Filter.Frequently, not_not] using h)
  let : ∀ n, Fintype ((L ∘ f) n) := fun n => inferInstanceAs (Fintype (L (f n)))
  let : ∀ n, Nonempty ((L ∘ f) n) := fun n => inferInstanceAs (Nonempty (L (f n)))
  let : ∀ n, DecidableEq ((L ∘ f) n) := fun n => inferInstanceAs (DecidableEq (L (f n)))
  let : ∀ n, Fintype ((Ω ∘ f) n) := fun n => inferInstanceAs (Fintype (Ω (f n)))
  let : ∀ n, Nonempty ((Ω ∘ f) n) := fun n => inferInstanceAs (Nonempty (Ω (f n)))
  let : ∀ n, Group ((G ∘ f) n) := fun n => inferInstanceAs (Group (G (f n)))
  let : ∀ n, Infinite ((G ∘ f) n) := fun n => inferInstanceAs (Infinite (G (f n)))
  let R (n : ℕ) := Row (f n)
  let : ∀ n i, Fintype (R n i) := fun n i => inferInstanceAs (Fintype (Row (f n) i))
  obtain ⟨n, hh⟩ := exists_noAction (L := L ∘ f) (Ω := Ω ∘ f) (G := G ∘ f)
    (fun n => letter (f n)) (fun n => inv (f n)) (fun n => hinv (f n))
    (fun n => hgen (f n)) (fun n => g (f n)) (S.reindex f hf) R
    (fun n => κ (f n)) (fun n => row (f n)) (fun n => hrow (f n)) (fun n => hmarg (f n))
  exact hn n hh

end MasterGraph
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.CoreFan
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction
namespace CoreGeometry
open IncidenceTemplate

/-- The actual vertices of the seven fan templates. The punctured D fan has
only its two non-CD ports. All representatives of its point are retained. -/
def IsFanVertex (i : Fin 7) : Vertex → Prop
  | .inl r => pointOfRepresentative r = i
  | .inr l => Incident i l ∧ (i,l) ≠ (3,4)

instance (i : Fin 7) (v : Vertex) : Decidable (IsFanVertex i v) := by
  cases v <;> unfold IsFanVertex <;> infer_instance

abbrev FanVertex (i : Fin 7) := {v : Vertex // IsFanVertex i v}

lemma card_fanVertex : ∀ i : Fin 7, Fintype.card (FanVertex i) = ![5,5,5,4,4,4,4] i := by
  decide

lemma card_fanVertex_le (i : Fin 7) : Fintype.card (FanVertex i) ≤ 5 := by
  rw [card_fanVertex]; fin_cases i <;> decide

lemma edge_fan_vertices (e : Edge) (i : Fin 7) (h : e ∈ fan i) :
    IsFanVertex i (.inl e.val.1) ∧ IsFanVertex i (.inr e.val.2) := by
  have certificate : ∀ (e : Edge) (i : Fin 7), e ∈ fan i →
      IsFanVertex i (.inl e.val.1) ∧ IsFanVertex i (.inr e.val.2) := by decide
  exact certificate e i h

/-- The undirected fan graph is a literal simple bipartite subgraph, not its
quotient by letter labels (which need not be injective). -/
def FanAdjacent (i : Fin 7) (a b : FanVertex i) : Prop := Adjacent a.val b.val
instance (i : Fin 7) (a b : FanVertex i) : Decidable (FanAdjacent i a b) :=
  inferInstanceAs (Decidable (Adjacent _ _))

def linePart : Vertex → Bool
  | .inl _ => false
  | .inr _ => true

lemma fanAdjacent_bipartite {i : Fin 7} {a b : FanVertex i} (h : FanAdjacent i a b) :
    linePart a.val ≠ linePart b.val := by
  rcases a with ⟨a,ha⟩; rcases b with ⟨b,hb⟩
  cases a <;> cases b <;> simp_all [FanAdjacent, Adjacent, linePart]

lemma fanAdjacent_ne {i : Fin 7} {a b : FanVertex i} (h : FanAdjacent i a b) : a ≠ b := by
  intro he; subst b; exact fanAdjacent_bipartite h rfl

/-- The edge index of a fan triangle is determined by its two radial labels.
This is independent of coincident generator values in the random row. -/
lemma index_unique {e f : Edge} (h :
    ({Sum.inl e.val.1, .inr e.val.2} : Finset Vertex) =
      {Sum.inl f.val.1, .inr f.val.2}) : e = f := by
  have h₁ : (Sum.inl e.val.1 : Vertex) ∈ ({Sum.inl f.val.1,Sum.inr f.val.2} : Finset Vertex) := by
    rw [← h]; simp
  have h₂ : (Sum.inr e.val.2 : Vertex) ∈ ({Sum.inl f.val.1,Sum.inr f.val.2} : Finset Vertex) := by
    rw [← h]; simp
  simp only [Finset.mem_insert,Finset.mem_singleton,Sum.inl.injEq,Sum.inl_ne_inr,
    or_false] at h₁
  simp only [Finset.mem_insert,Finset.mem_singleton,Sum.inr.injEq,Sum.inr_ne_inl,
    false_or] at h₂
  exact Subtype.ext (Prod.ext h₁ h₂)

end CoreGeometry
end HyperbolicObstruction
end
end

section

end
end

end OAI
end


-- SOURCE OAI.Geometry.HyperbolicGroups.PictureMirror
section
namespace OAI

section
section


noncomputable section
namespace HyperbolicObstruction.PictureSwitch
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable
variable {D : Type*} [DecidableEq D] [Fintype D]

lemma cycles_inverse (p : Perm D) : cycles p⁻¹ = cycles p := by
  simp only [cycles,defect,support_inv,cycleType_inv]

lemma cycles_conjugate (p q : Perm D) : cycles (q*p*q⁻¹) = cycles p := by
  simp only [cycles,defect,card_support_conj,cycleType_conj]

namespace IsBoundary
variable {f : Perm D} {xs : List D} (h : IsBoundary f xs)
include h
omit [Fintype D] in
lemma reverse : IsBoundary f⁻¹ xs.reverse := by
  refine ⟨by simpa using h.nodup,?_⟩
  intro x hx
  rw [List.formPerm_reverse]
  have hx' : x ∈ xs := List.mem_reverse.mp hx
  have hy : xs.formPerm⁻¹ x ∈ xs := by
    apply List.mem_of_formPerm_apply_mem
    simpa only [Perm.inv_def,Equiv.apply_symm_apply] using hx'
  apply f.injective
  rw [Perm.inv_def,Equiv.apply_symm_apply,h.turn _ hy,Perm.inv_def,Equiv.apply_symm_apply]
end IsBoundary

namespace PictureMap
variable (M : PictureMap D)

/-- Reflection reverses every face orientation; side pairs are unchanged. -/
def mirror : PictureMap D where
  face := M.face⁻¹
  edge := M.edge
  edge_sq := M.edge_sq
  edge_ne := M.edge_ne

omit [DecidableEq D] in
lemma mirror_components : M.mirror.components = M.components := by
  apply le_antisymm
  · apply M.mirror.components_le
    · intro x
      exact M.face_le_components ((SameCycle.rfl (f := M.face⁻¹) (x := x)).apply_right.of_inv)
    · intro x
      exact M.edge_le_components (SameCycle.rfl (f := M.edge) (x := x)).apply_right
  · apply M.components_le
    · intro x
      exact M.mirror.face_le_components ((SameCycle.rfl (f := M.face) (x := x)).apply_right.inv)
    · intro x
      exact M.mirror.edge_le_components (SameCycle.rfl (f := M.edge) (x := x)).apply_right

lemma mirror_euler : M.mirror.euler = M.euler := by
  have hi : M.edge⁻¹ = M.edge := by
    apply inv_eq_of_mul_eq_one_left
    exact M.edge_sq
  have hv : M.mirror.vertex = M.edge * M.vertex⁻¹ * M.edge⁻¹ := by
    simp only [vertex,mirror,mul_inv_rev,hi,mul_assoc]
    rw [← mul_assoc M.edge M.edge,M.edge_sq,one_mul]
  rw [euler,euler,hv,cycles_conjugate,cycles_inverse]
  change cycles M.vertex + cycles M.face⁻¹ - _ = _
  rw [cycles_inverse]

lemma mirror_genusZero (h : M.GenusZero) : M.mirror.GenusZero := by
  change M.mirror.euler = _
  rw [M.mirror_euler,M.mirror_components]
  exact h

end PictureMap
end HyperbolicObstruction.PictureSwitch
end
end

section

end
end

end OAI
end
