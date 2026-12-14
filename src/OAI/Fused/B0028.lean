-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.FinRange
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Lemmas

-- SOURCE OAI.Computability.BorderVNP.CubeBalancing
section
/-!
# Independent cell labels and cable-count variance

For Lemma 8.2, a bit contributes to a specified count when the labels on its
incident cells take specified values. Cable bits have two distinct incident cells
and incoming data bits have one. Indicators on disjoint sets of cells are independent.
This gives a second-moment bound using only the number of bits incident at a cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Balancing

open scoped BigOperators
open Finset

variable {C L : Type*} [Fintype C] [DecidableEq C] [Fintype L] [DecidableEq L] [Nonempty L]

/-- The required labels at a finite set of cells. Values off that set are ignored. -/
structure Pattern (C L : Type*) where
  /-- Cells whose labels are prescribed. -/
  sites : Finset C
  /-- The prescribed label at each participating cell. -/
  value : C → L

/-- A bit's zero-or-one contribution at a given full labeling. -/
def hit (p : Pattern C L) (x : C → L) : ℝ := if ∀ c ∈ p.sites, x c = p.value c then 1 else 0

/-- Probability of hitting the specified labels under uniform independent sampling. -/
noncomputable def chance (p : Pattern C L) : ℝ := (Fintype.card L : ℝ)⁻¹ ^ p.sites.card

omit [Fintype L] [Nonempty L] in
private theorem hit_bounds (p : Pattern C L) (x : C → L) : 0 ≤ hit p x ∧ hit p x ≤ 1 := by
  unfold hit; split <;> norm_num

/-- A finite product with `k` prescribed labels has density `|L|^(-k)`. -/
theorem expect_hit (p : Pattern C L) : (𝔼 x, hit p x) = chance p := by
  classical
  let fibers (c : C) := if c ∈ p.sites then {p.value c} else (univ : Finset L)
  have mem (x : C → L) : x ∈ Fintype.piFinset fibers ↔ ∀ c ∈ p.sites, x c = p.value c := by
    rw [Fintype.mem_piFinset]
    constructor
    · intro h c hc; simpa [fibers,hc] using h c
    · intro h c; by_cases hc : c ∈ p.sites <;> simp [fibers,hc,h]
  have hcard : (Fintype.piFinset fibers).card = Fintype.card L ^ p.sitesᶜ.card := by
    rw [Fintype.card_piFinset]
    calc
      _ = ∏ c : C, (if c ∈ p.sitesᶜ then Fintype.card L else 1) := by
        apply prod_congr rfl
        intro c _; by_cases h : c ∈ p.sites <;> simp [fibers, h]
      _ = _ := by rw [Fintype.prod_ite_mem]; simp
  have htot : p.sitesᶜ.card + p.sites.card = Fintype.card C := by
    simp
  have hpos : (Fintype.card L : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Fintype.expect_eq_sum_div_card]
  simp only [hit, ← mem, Fintype.sum_ite_mem, sum_const, nsmul_eq_mul, mul_one, hcard,
    Fintype.card_fun, Nat.cast_pow, chance, ← htot, pow_add, inv_pow]
  field_simp
  push_cast
  rfl

/-- Independence of two bit indicators with disjoint endpoint sets. -/
theorem expect_hit_mul (p q : Pattern C L) (hd : Disjoint p.sites q.sites) :
    (𝔼 x, hit p x * hit q x) = chance p * chance q := by
  classical
  let r : Pattern C L := ⟨p.sites ∪ q.sites, fun c ↦ if c ∈ p.sites then p.value c else q.value c⟩
  have eqh (x : C → L) : hit p x * hit q x = hit r x := by
    have hr : (∀ c ∈ r.sites, x c = r.value c) ↔
        (∀ c ∈ p.sites, x c = p.value c) ∧ (∀ c ∈ q.sites, x c = q.value c) := by
      constructor
      · intro h
        exact ⟨fun c hc ↦ by simpa [r,hc] using h c (mem_union_left _ hc),
          fun c hc ↦ by simpa [r,Finset.disjoint_right.mp hd hc] using h c (mem_union_right _ hc)⟩
      · rintro ⟨hp,hq⟩ c hc
        rcases mem_union.mp hc with h | h
        · simpa [r,h] using hp c h
        · simpa [r,Finset.disjoint_right.mp hd h] using hq c h
    simp only [hit, hr]
    split_ifs <;> simp_all
  simp_rw [eqh, expect_hit]
  simp [chance, r, Finset.card_union_of_disjoint hd, pow_add]

private theorem covariance (p q : Pattern C L) :
    (𝔼 x, (hit p x - chance p) * (hit q x - chance q)) =
      (𝔼 x, hit p x * hit q x) - chance p * chance q := by
  simp_rw [sub_mul, mul_sub]
  rw [Finset.expect_sub_distrib, Finset.expect_sub_distrib, Finset.expect_sub_distrib,
    ← Finset.expect_mul, ← Finset.mul_expect, Fintype.expect_const, expect_hit, expect_hit]
  ring

variable {E : Type*} [Fintype E]

/-- Total number of bits whose prescribed cell labels match. -/
def load (p : E → Pattern C L) (x : C → L) : ℝ := ∑ i, hit (p i) x

/-- Cable or data count variance is bounded by the number of ordered pairs of bits
that have an endpoint in common. -/
theorem variance_le_overlaps (p : E → Pattern C L) :
    (𝔼 x, (load p x - ∑ i, chance (p i)) ^ 2) ≤
      ∑ i : E, ∑ j : E, if Disjoint (p i).sites (p j).sites then (0 : ℝ) else 1 := by
  classical
  have cov (i j : E) :
      (𝔼 x, (hit (p i) x - chance (p i)) * (hit (p j) x - chance (p j))) ≤
        if Disjoint (p i).sites (p j).sites then (0 : ℝ) else 1 := by
    rw [covariance]
    by_cases hd : Disjoint (p i).sites (p j).sites
    · simp [hd, expect_hit_mul _ _ hd]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hd h).elim]
      have h : (𝔼 x, hit (p i) x * hit (p j) x) ≤ 1 :=
        Finset.expect_le univ_nonempty fun x _ ↦
          (mul_le_of_le_one_left (hit_bounds _ _).1 (hit_bounds _ _).2).trans (hit_bounds _ _).2
      have hp : 0 ≤ chance (p i) * chance (p j) := by unfold chance; positivity
      linarith
  have expand (x : C → L) : (load p x - ∑ i, chance (p i)) ^ 2 =
      ∑ i, ∑ j, (hit (p i) x - chance (p i)) * (hit (p j) x - chance (p j)) := by
    rw [load, ← Finset.sum_sub_distrib, sq, Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp_rw [expand]
  rw [Finset.expect_sum_comm]
  apply sum_le_sum fun i _ ↦ ?_
  rw [Finset.expect_sum_comm]
  exact sum_le_sum fun j _ ↦ cov i j

/-- A bit with at most `r` incident cells overlaps at most `r*M` bits if at
most `M` bits meet each cell. -/
theorem variance_le_incidence (p : E → Pattern C L) (r M : ℕ)
    (hr : ∀ i, (p i).sites.card ≤ r)
    (hM : ∀ c, (univ.filter (fun i ↦ c ∈ (p i).sites)).card ≤ M) :
    (𝔼 x, (load p x - ∑ i, chance (p i))^2) ≤ Fintype.card E * (r * M : ℕ) := by
  classical
  let inc (c : C) := univ.filter (fun j ↦ c ∈ (p j).sites)
  have bound (i : E) : ∑ j : E, (if Disjoint (p i).sites (p j).sites then (0:ℝ) else 1) ≤
      (r*M : ℕ) := by
    let s := (p i).sites.biUnion inc
    have eq (j : E) : (if Disjoint (p i).sites (p j).sites then (0:ℝ) else 1) =
        if j ∈ s then 1 else 0 := by
      have h : j ∈ s ↔ ¬ Disjoint (p i).sites (p j).sites := by
        simp [s,inc, Finset.not_disjoint_iff]
      by_cases h' : Disjoint (p i).sites (p j).sites <;> simp [h,h']
    simp_rw [eq, Fintype.sum_ite_mem, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (Finset.card_biUnion_le_card_mul (p i).sites inc M
      (fun c _ ↦ hM c)).trans (Nat.mul_le_mul_right M (hr i))
  exact (variance_le_overlaps p).trans ((sum_le_sum fun i _ ↦ bound i).trans_eq (by simp))

end Cube.Balancing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabels
section
/-!
# Balancing all ordered cable counts and incoming data counts

Lemma 8.2 obtains one common labeling by bounding the sum of squared deviations
from the uniform means. This module gives the finite quantitative statement,
including the `u = v` cable counts, with an explicit numerical sufficient condition.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Balancing

open scoped BigOperators
open Finset

variable {C L E A : Type*} [Fintype C] [DecidableEq C] [Fintype L] [DecidableEq L] [Nonempty L]
  [Fintype E] [Fintype A]

/-- The two endpoint prescriptions for one oriented cable bit. -/
def cable (src dst : E → C) (u v : L) (e : E) : Pattern C L :=
  ⟨{src e, dst e}, fun c ↦ if c = src e then u else v⟩

/-- The label required at the receiving cell of a single data bit. -/
def datum (recv : A → C) (u : L) (b : A) : Pattern C L := ⟨{recv b}, fun _ ↦ u⟩

/-- The sum of squared deviations over all ordered cable bins and incoming data bins. -/
noncomputable def deviation (src dst : E → C) (recv : A → C) (x : C → L) : ℝ :=
  (∑ p : L × L, (load (cable src dst p.1 p.2) x -
    Fintype.card E/(Fintype.card L : ℝ)^2)^2) +
    ∑ u : L, (load (datum recv u) x - Fintype.card A/(Fintype.card L : ℝ))^2

/-- Any labeling whose total deviation is at most the uniform mean meets all bin bounds. -/
theorem balanced_of_le_mean (src dst : E → C) (recv : A → C) (W : ℝ) (M : ℕ)
    (hne : ∀ e, src e ≠ dst e)
    (hcable : (Fintype.card E : ℝ) ≤ 2*W) (hdata : (Fintype.card A : ℝ) ≤ W)
    (hE : ∀ c, (univ.filter (fun e ↦ c ∈ ({src e,dst e} : Finset C))).card ≤ M)
    (hA : ∀ c, (univ.filter (fun b ↦ c = recv b)).card ≤ M)
    (hbudget : (Fintype.card L : ℝ)^2 * (4*W*M) + Fintype.card L * (W*M) ≤
      (W / (Fintype.card L : ℝ)^2)^2) (x : C → L)
    (hchoice : deviation src dst recv x ≤ 𝔼 y : C → L, deviation src dst recv y) :
      (∀ u v, load (cable src dst u v) x ≤ 4*W/(Fintype.card L : ℝ)^2) ∧
      (∀ u, load (datum recv u) x ≤ 4*W/Fintype.card L) := by
  classical
  let Z : ℝ := Fintype.card L
  have hZ : 1 ≤ Z := by
    change (1 : ℝ) ≤ Fintype.card L
    exact_mod_cast (show 1 ≤ Fintype.card L from Fintype.card_pos)
  have hZpos : 0 < Z := zero_lt_one.trans_le hZ
  have hW : 0 ≤ W := (Nat.cast_nonneg _).trans hdata
  let μ := (Fintype.card E : ℝ) / Z^2
  let ν := (Fintype.card A : ℝ) / Z
  let cvar (p : L × L) (x : C → L) := (load (cable src dst p.1 p.2) x - μ)^2
  let dvar (u : L) (x : C → L) := (load (datum recv u) x - ν)^2
  have hcp (u v : L) : (∑ e : E, chance (cable src dst u v e)) = μ := by
    simp [chance, cable, Finset.card_pair (hne _), μ, Z, div_eq_mul_inv, inv_pow]
  have hdp (u : L) : (∑ b : A, chance (datum recv u b)) = ν := by
    simp [chance, datum, ν, Z, div_eq_mul_inv]
  have cableBound (p : L × L) : (𝔼 x, cvar p x) ≤ 4*W*M := by
    have h := variance_le_incidence (cable src dst p.1 p.2) 2 M
      (fun e ↦ (Finset.card_pair (hne e)).le) hE
    rw [hcp] at h
    change (𝔼 x, cvar p x) ≤ _
    apply h.trans
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hcable (Nat.cast_nonneg M)]
  have dataBound (u : L) : (𝔼 x, dvar u x) ≤ W*M := by
    have h := variance_le_incidence (datum recv u) 1 M (by simp [datum])
      (fun c ↦ by simpa only [datum, Finset.mem_singleton] using hA c)
    rw [hdp] at h
    exact h.trans (by simpa using mul_le_mul_of_nonneg_right hdata (Nat.cast_nonneg M))
  let dev (x : C → L) := (∑ p : L × L, cvar p x) + ∑ u : L, dvar u x
  have meanBound : (𝔼 x, dev x) ≤ (W / Z^2)^2 := by
    unfold dev
    rw [Finset.expect_add_distrib, Finset.expect_sum_comm, Finset.expect_sum_comm]
    apply (add_le_add (sum_le_sum fun p _ ↦ cableBound p) (sum_le_sum fun u _ ↦ dataBound u)).trans
    simpa [Z, sq, mul_assoc] using hbudget
  have hx : dev x ≤ (W / Z^2)^2 := hchoice.trans meanBound
  have cnon p : 0 ≤ cvar p x := sq_nonneg _
  have dnon u : 0 ≤ dvar u x := sq_nonneg _
  have csum := Finset.sum_nonneg (s := univ) fun i _ ↦ cnon i
  have dsum := Finset.sum_nonneg (s := univ) fun i _ ↦ dnon i
  have slack : 0 ≤ W/Z^2 := div_nonneg hW (sq_nonneg _)
  have one (z m : ℝ) (h : (z-m)^2 ≤ (W/Z^2)^2) : z ≤ m + W/Z^2 := by
    have ha : |z-m| ≤ W/Z^2 := (sq_le_sq₀ (abs_nonneg _) slack).mp (by simpa using h)
    linarith only [(le_abs_self _).trans ha]
  have hzle : W/Z^2 ≤ W/Z :=
    div_le_div_of_nonneg_left hW hZpos (by nlinarith only [sq_nonneg (Z-1), hZ])
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · have hb := Finset.single_le_sum (fun p _ ↦ cnon p) (Finset.mem_univ (u,v))
    have hs : cvar (u,v) x ≤ (W/Z^2)^2 := (hb.trans (le_add_of_nonneg_right dsum)).trans hx
    have hm := div_le_div_of_nonneg_right hcable (sq_nonneg Z)
    change _ ≤ 4*W/Z^2
    have hl := one _ μ hs
    dsimp only [μ] at hl
    rw [mul_div_assoc] at hm ⊢
    linarith only [hl, hm, slack]
  · have hb := Finset.single_le_sum (fun j _ ↦ dnon j) (Finset.mem_univ u)
    have hs : dvar u x ≤ (W/Z^2)^2 := (hb.trans (le_add_of_nonneg_left csum)).trans hx
    have hm := div_le_div_of_nonneg_right hdata hZpos.le
    change _ ≤ 4*W/Z
    have hl := one _ ν hs
    dsimp only [ν] at hl
    rw [mul_div_assoc]
    linarith only [hl, hm, hzle, div_nonneg hW hZpos.le]

/-- One common labeling meets all the cable and incoming-data bounds. The final
numeric hypothesis states that the second-moment estimate fits within the squared
slack `(W/Z²)²`, where `Z` is the number of labels. -/
theorem exists_balanced_labels (src dst : E → C) (recv : A → C) (W : ℝ) (M : ℕ)
    (hne : ∀ e, src e ≠ dst e)
    (hcable : (Fintype.card E : ℝ) ≤ 2*W) (hdata : (Fintype.card A : ℝ) ≤ W)
    (hE : ∀ c, (univ.filter (fun e ↦ c ∈ ({src e,dst e} : Finset C))).card ≤ M)
    (hA : ∀ c, (univ.filter (fun b ↦ c = recv b)).card ≤ M)
    (hbudget : (Fintype.card L : ℝ)^2 * (4*W*M) + Fintype.card L * (W*M) ≤
      (W / (Fintype.card L : ℝ)^2)^2) :
    ∃ x : C → L,
      (∀ u v, load (cable src dst u v) x ≤ 4*W/(Fintype.card L : ℝ)^2) ∧
      (∀ u, load (datum recv u) x ≤ 4*W/Fintype.card L) := by
  obtain ⟨x, _, hx⟩ := Finset.exists_le_of_expect_le (f := deviation (L := L) src dst recv)
    univ_nonempty le_rfl
  exact ⟨x, balanced_of_le_mean src dst recv W M hne hcable hdata hE hA hbudget x hx⟩

end Cube.Balancing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeConditioning
section
/-!
# Conditional scores of cable and data counts

Fixing labels one cell at a time uses conditional means and covariances. A
pattern's mean reads only its own endpoint labels. A pair covariance vanishes
unless the two supports overlap, even after conditioning. Thus the conditional
score for a count has exactly the local records described in Section 8.1.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Balancing

open Finset
open scoped BigOperators

variable {C L : Type*} [Fintype C] [DecidableEq C] [Fintype L] [DecidableEq L] [Nonempty L]

/-- Keep the labels of the fixed cells and assign the free cells using `y`. -/
def fill (s : Finset C) (x y : C → L) (c : C) : L := if c ∈ s then x c else y c

/-- Conditional probability of a bit-pattern given labels on a fixed set. -/
noncomputable def pinnedChance (p : Pattern C L) (s : Finset C) (x : C → L) : ℝ :=
  if ∀ c ∈ p.sites ∩ s, x c = p.value c then
    (Fintype.card L : ℝ)⁻¹ ^ (p.sites \ s).card else 0

private def freePart (p : Pattern C L) (s : Finset C) : Pattern C L :=
  ⟨p.sites \ s, p.value⟩

omit [Fintype L] [Nonempty L] in
private theorem split_hit (p : Pattern C L) (s : Finset C) (x y : C → L) :
    hit p (fill s x y) =
      if ∀ c ∈ p.sites ∩ s, x c = p.value c then hit (freePart p s) y else 0 := by
  have iff : (∀ c ∈ p.sites, fill s x y c = p.value c) ↔
      (∀ c ∈ p.sites ∩ s, x c = p.value c) ∧ (∀ c ∈ p.sites \ s, y c = p.value c) := by
    constructor
    · intro h
      exact ⟨fun c hc ↦ by simpa [fill,(mem_inter.mp hc).2] using h c (mem_inter.mp hc).1,
        fun c hc ↦ by simpa [fill,(mem_sdiff.mp hc).2] using h c (mem_sdiff.mp hc).1⟩
    · rintro ⟨h₁,h₂⟩ c hc
      by_cases hs : c ∈ s
      · simpa [fill,hs] using h₁ c (mem_inter.mpr ⟨hc,hs⟩)
      · simpa [fill,hs] using h₂ c (mem_sdiff.mpr ⟨hc,hs⟩)
  simp only [hit, freePart, iff]; split_ifs <;> simp_all

/-- The conditional mean uses only the pattern's own cell labels and the
number of them still unfixed. -/
theorem expect_pinned_hit (p : Pattern C L) (s : Finset C) (x : C → L) :
    (𝔼 y, hit p (fill s x y)) = pinnedChance p s x := by
  simp_rw [split_hit]
  by_cases h : ∀ c ∈ p.sites ∩ s, x c = p.value c
  · simp only [pinnedChance,ite_eq_left h,expect_hit,chance,freePart]
  · simp only [pinnedChance,ite_eq_right h,Fintype.expect_const]

private def combine (p q : Pattern C L) : Pattern C L :=
  ⟨p.sites ∪ q.sites, fun c ↦ if c ∈ p.sites then p.value c else q.value c⟩

/-- Conditional joint probability for a pair of bit-patterns. -/
noncomputable def jointChance (p q : Pattern C L) (s : Finset C) (x : C → L) : ℝ :=
  if ∀ c ∈ p.sites ∩ q.sites, p.value c = q.value c then pinnedChance (combine p q) s x else 0

omit [Fintype L] [Nonempty L] in
private theorem combined_hit (p q : Pattern C L) (y : C → L) :
    hit p y * hit q y =
      if ∀ c ∈ p.sites ∩ q.sites, p.value c = q.value c then hit (combine p q) y else 0 := by
  by_cases hc : ∀ c ∈ p.sites ∩ q.sites, p.value c = q.value c
  · have iff : (∀ c ∈ (combine p q).sites, y c = (combine p q).value c) ↔
        (∀ c ∈ p.sites, y c = p.value c) ∧ (∀ c ∈ q.sites, y c = q.value c) := by
      constructor
      · intro h
        refine ⟨fun c hcp ↦ by simpa [combine,hcp] using h c (mem_union_left _ hcp), ?_⟩
        intro c hcq
        by_cases hcp : c ∈ p.sites
        · simpa [combine,hcp,hc c (mem_inter.mpr ⟨hcp,hcq⟩)] using h c (mem_union_right _ hcq)
        · simpa [combine,hcp] using h c (mem_union_right _ hcq)
      · rintro ⟨hp,hq⟩ c h
        by_cases hcp : c ∈ p.sites
        · simpa [combine,hcp] using hp c hcp
        · simpa [combine,hcp] using hq c ((mem_union.mp h).resolve_left hcp)
    simp only [hit, iff]; split_ifs <;> simp_all
  · simp only [hc, ↓reduceIte, hit]
    split_ifs with hp hq
    · exact (hc (fun c h ↦ (hp c (mem_inter.mp h).1).symm.trans (hq c (mem_inter.mp h).2))).elim
    all_goals simp

/-- The joint conditional mean reads only the union of the two endpoint sets. -/
theorem expect_pinned_product (p q : Pattern C L) (s : Finset C) (x : C → L) :
    (𝔼 y, hit p (fill s x y) * hit q (fill s x y)) = jointChance p q s x := by
  simp_rw [combined_hit]
  by_cases hc : ∀ c ∈ p.sites ∩ q.sites, p.value c = q.value c
  · simp only [jointChance,ite_eq_left hc,expect_pinned_hit]
  · simp only [jointChance,ite_eq_right hc,Fintype.expect_const]

/-- After conditioning on fixed cell labels, patterns with disjoint endpoint sets
still have zero covariance. -/
theorem pinned_independent (p q : Pattern C L) (s : Finset C) (x : C → L)
    (hd : Disjoint p.sites q.sites) :
    jointChance p q s x = pinnedChance p s x * pinnedChance q s x := by
  rw [← expect_pinned_product]
  simp_rw [split_hit]
  have hfree : Disjoint (freePart p s).sites (freePart q s).sites :=
    hd.mono sdiff_subset sdiff_subset
  by_cases hp : ∀ c ∈ p.sites ∩ s, x c = p.value c <;>
    by_cases hq : ∀ c ∈ q.sites ∩ s, x c = q.value c <;>
      unfold pinnedChance
  · simp only [ite_eq_left hp,ite_eq_left hq]
    exact expect_hit_mul _ _ hfree
  · simp only [ite_eq_right hq,mul_zero,Fintype.expect_const]
  · simp only [ite_eq_right hp,zero_mul,Fintype.expect_const]
  · simp only [ite_eq_right hp,zero_mul,Fintype.expect_const]

variable {E : Type*} [Fintype E]

/-- The conditional squared deviation uses the squared mean shift and one covariance
per ordered pair of descriptors sharing a cell. The widths are the multiplicities
of cable or data bits represented by each descriptor. -/
theorem sparse_conditional_score (p : E → Pattern C L) (w : E → ℝ) (m : ℝ)
    (s : Finset C) (x : C → L) :
    (𝔼 y, ((∑ i, w i * hit (p i) (fill s x y)) - m)^2) =
      ((∑ i, w i * pinnedChance (p i) s x) - m)^2 +
      ∑ i, ∑ j with ¬ Disjoint (p i).sites (p j).sites,
        w i * w j * (jointChance (p i) (p j) s x - pinnedChance (p i) s x * pinnedChance (p j) s x) := by
  let X (i : E) (y : C → L) := w i * hit (p i) (fill s x y)
  let M (i : E) := w i * pinnedChance (p i) s x
  have hx (i : E) : (𝔼 y, X i y) = M i := by
    dsimp [X,M]; rw [← Finset.mul_expect, expect_pinned_hit]
  have hp (i j : E) : (𝔼 y, X i y * X j y) = w i * w j * jointChance (p i) (p j) s x := by
    simp only [X, mul_mul_mul_comm (w i) _ (w j)]
    rw [← Finset.mul_expect, expect_pinned_product]
  have hm : (𝔼 y, ∑ i, X i y) = ∑ i, M i := by rw [Finset.expect_sum_comm]; simp only [hx]
  have hsq : (𝔼 y, (∑ i, X i y)^2) = ∑ i, ∑ j, w i*w j*jointChance (p i) (p j) s x := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.expect_sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.expect_sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by simpa only [mul_comm (X i _) (X j _)] using hp i j
  have localRow (i : E) :
      (∑ j with ¬ Disjoint (p i).sites (p j).sites, w i*w j *
        (jointChance (p i) (p j) s x - pinnedChance (p i) s x * pinnedChance (p j) s x)) =
      (∑ j, w i*w j * jointChance (p i) (p j) s x) - M i * ∑ j, M j := by
    rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    by_cases h : Disjoint (p i).sites (p j).sites
    · simp [h,M,pinned_independent _ _ _ _ h]; ring
    · simp [h,M]; ring
  change (𝔼 y, ((∑ i, X i y)-m)^2) = ((∑ i, M i)-m)^2 + _
  simp_rw [localRow]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  simp_rw [sub_sq]
  rw [Finset.expect_add_distrib, Finset.expect_sub_distrib, Fintype.expect_const,
    ← Finset.expect_mul, ← Finset.mul_expect, hm, hsq]
  ring

end Cube.Balancing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeGreedy
section
/-!
# Deterministic minimization of conditional label scores

Section 8.1 fixes the labels in a public order, breaking ties by label order.
An explicit finite minimum and the tower identity for one uniform coordinate
show that the completed labeling costs at most the initial mean. The conditional
scores for cable and data bins are the sparse expressions in `CubeConditioning`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

/-- Find the first minimum by scanning the finite indices in their natural order. -/
def firstMinimum {β : Type*} [LinearOrder β] {n : ℕ} (f : Fin (n+1) → β) : Fin (n+1) :=
  ((List.finRange (n+1)).argmin f).getD 0

/-- The result of the scan has value no greater than any other index. -/
theorem firstMinimum_le {β : Type*} [LinearOrder β] {n : ℕ} (f : Fin (n+1) → β)
    (i : Fin (n+1)) : f (firstMinimum f) ≤ f i := by
  cases h : (List.finRange (n+1)).argmin f with
  | none =>
    have hm := List.mem_finRange i
    rw [List.argmin_eq_none.mp h] at hm
    contradiction
  | some j =>
    simpa only [firstMinimum,h,Option.getD_some] using
      List.le_of_mem_argmin (List.mem_finRange i) (show j ∈ (List.finRange (n+1)).argmin f from h)

namespace Balancing

open scoped BigOperators
open Finset

variable {C L : Type*} [Fintype C] [DecidableEq C] [Fintype L] [Nonempty L]

/-- Conditional mean of an arbitrary score, given the current fixed labels. -/
noncomputable def conditioned (f : (C → L) → ℝ) (s : Finset C) (x : C → L) : ℝ :=
  𝔼 y, f (fill s x y)

private def coordinateSwap (c : C) : L × (C → L) ≃ (C → L) × L where
  toFun p := (Function.update p.2 c p.1,p.2 c)
  invFun p := (p.1 c,Function.update p.1 c p.2)
  left_inv p := by simp
  right_inv p := by simp

private theorem mean_product {A B : Type*} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    (𝔼 p, f p) = 𝔼 a, 𝔼 b, f (a,b) := by
  simpa using Finset.expect_product univ univ f

/-- Averaging the possible values for one fresh cell recovers the parent score. -/
theorem conditioned_insert (f : (C → L) → ℝ) (s : Finset C) (x : C → L) {c : C}
    (hc : c ∉ s) : (𝔼 v, conditioned f (insert c s) (Function.update x c v)) =
      conditioned f s x := by
  let g (p : L × (C → L)) := f (fill (insert c s) (Function.update x c p.1) p.2)
  let h (p : (C → L) × L) := f (fill s x p.1)
  have same (p : L × (C → L)) : g p = h (coordinateSwap c p) := by
    apply congrArg f; funext j
    by_cases hj : j = c
    · subst j; simp [fill,coordinateSwap,hc]
    · simp [fill,coordinateSwap,hj]
  calc
    _ = 𝔼 p, g p := (mean_product g).symm
    _ = 𝔼 p, h p := Fintype.expect_equiv (coordinateSwap c) g h same
    _ = _ := by rw [mean_product]; simp only [h,Fintype.expect_const,conditioned]

/-- Fix labels in the supplied cell order, each time using the first minimizing symbol. -/
noncomputable def chooseLabels {z : ℕ} (f : (C → Fin (z+1)) → ℝ) :
    List C → Finset C → (C → Fin (z+1)) → (C → Fin (z+1))
  | [], _, x => x
  | c :: cs, s, x =>
    if c ∈ s then chooseLabels f cs s x else
      let score v := conditioned f (insert c s) (Function.update x c v)
      chooseLabels f cs (insert c s) (Function.update x c (firstMinimum score))

/-- Conditional expected cost never increases during the greedy traversal. -/
theorem chooseLabels_bound {z : ℕ} (f : (C → Fin (z+1)) → ℝ) (cs : List C)
    (s : Finset C) (x : C → Fin (z+1)) :
    conditioned f (cs.toFinset ∪ s) (chooseLabels f cs s x) ≤ conditioned f s x := by
  induction cs generalizing s x with
  | nil => simp [chooseLabels]
  | cons c cs ih =>
    by_cases hc : c ∈ s
    · have he : (c::cs).toFinset ∪ s = cs.toFinset ∪ s := by ext; simp; grind
      simpa only [chooseLabels,ite_eq_left hc,he] using ih s x
    · let score v := conditioned f (insert c s) (Function.update x c v)
      have hmean : score (firstMinimum score) ≤ 𝔼 v, score v := by
        apply Finset.le_expect univ_nonempty; exact fun v _ ↦ firstMinimum_le score v
      have hr : (𝔼 v, score v) = conditioned f s x := conditioned_insert f s x hc
      have he : (c::cs).toFinset ∪ s = cs.toFinset ∪ insert c s := by ext; simp
      rw [chooseLabels,ite_eq_right hc,he]
      exact (ih _ _).trans (hmean.trans hr.le)

/-- After every cell has been visited, the deterministic labeling's actual score
is at most the uniform mean. The initial labels are arbitrary. -/
theorem chooseLabels_le_mean {z : ℕ} (f : (C → Fin (z+1)) → ℝ) (cs : List C)
    (hcs : cs.toFinset = univ) (x : C → Fin (z+1)) :
    f (chooseLabels f cs ∅ x) ≤ 𝔼 y, f y := by
  have h := chooseLabels_bound f cs ∅ x
  have all (x y : C → Fin (z+1)) : fill univ x y = x := by ext; simp [fill]
  have none (x y : C → Fin (z+1)) : fill ∅ x y = y := by ext; simp [fill]
  simpa [hcs,conditioned,all,none,Fintype.expect_const] using h

end Balancing
end Cube

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeSparseRecords
section
/-!
# Endpoint indexing for conditional-expectation records

In Section 8.1 the public computation processes compressed cable descriptors with
widths. Each covariance record concerns two descriptors sharing a cell and is
indexed at the at most three cells in their union. Fixing a different cell has
no effect on that record. Counting visits to these indices bounds the total work
over the traversal, without expanding the cable widths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Balancing

open Finset
open scoped BigOperators

variable {C L E : Type*} [Fintype C] [DecidableEq C] [Fintype L] [DecidableEq L]
  [Nonempty L] [Fintype E] [DecidableEq E]

/-- The list of descriptors touching a cell, before any labels have been fixed. -/
def incident (sites : E → Finset C) (c : C) := univ.filter fun i ↦ c ∈ sites i

/-- Ordered covariance records. A descriptor also has its own self-pair record. -/
def overlapRecords (sites : E → Finset C) : Finset (E × E) :=
  univ.filter fun p ↦ ¬ Disjoint (sites p.1) (sites p.2)

/-- Listing pairs in each incidence list gives a quadratic bound in the maximum
number of descriptors at a single cell. -/
theorem overlapRecords_card (sites : E → Finset C) {M : ℕ}
    (hM : ∀ c, (incident sites c).card ≤ M) :
    (overlapRecords sites).card ≤ Fintype.card C * M^2 := by
  let lists (c : C) := (incident sites c) ×ˢ (incident sites c)
  have cover : overlapRecords sites = univ.biUnion lists := by
    ext p; simp [overlapRecords,lists,incident,Finset.not_disjoint_iff]
  rw [cover]
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _c : C, M^2 := Finset.sum_le_sum fun c _ ↦ by
      simp only [lists,Finset.card_product,sq]; exact Nat.mul_le_mul (hM c) (hM c)
    _ = _ := by simp

/-- Total indexed covariance visits over the entire traversal. This counts a
record once for each of its endpoint cells, even when the same pair shares two. -/
theorem overlapRecord_visits (sites : E → Finset C) {M : ℕ}
    (hM : ∀ c, (incident sites c).card ≤ M) (hr : ∀ i, (sites i).card ≤ 2) :
    (∑ c : C, ((overlapRecords sites).filter fun p ↦ c ∈ sites p.1 ∪ sites p.2).card) ≤
      3 * Fintype.card C * M^2 := by
  have support (p : E × E) (hp : p ∈ overlapRecords sites) : (sites p.1 ∪ sites p.2).card ≤ 3 := by
    have hinter : (sites p.1 ∩ sites p.2).Nonempty := by
      obtain ⟨c,hc,hc'⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hp).2
      exact ⟨c,mem_inter.mpr ⟨hc,hc'⟩⟩
    have hc := Finset.card_union_add_card_inter (sites p.1) (sites p.2)
    have := hinter.card_pos
    have := hr p.1
    have := hr p.2
    omega
  calc
    _ = ∑ p ∈ overlapRecords sites, (sites p.1 ∪ sites p.2).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      simp only [Fintype.sum_ite_mem,Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
    _ ≤ ∑ _p ∈ overlapRecords sites, 3 := Finset.sum_le_sum support
    _ ≤ _ := by
      rw [Finset.sum_const,smul_eq_mul]
      calc
        _ ≤ (Fintype.card C * M^2) * 3 := Nat.mul_le_mul_right _ (overlapRecords_card _ hM)
        _ = _ := by ring

omit [Nonempty L] in
/-- An unaffected descriptor keeps its exact pinned chance during a trial assignment. -/
theorem pinnedChance_unchanged (p : Pattern C L) (s : Finset C) (x : C → L)
    (c : C) (hc : c ∉ p.sites) (v : L) :
    pinnedChance p (insert c s) (Function.update x c v) = pinnedChance p s x := by
  have hsites : p.sites ∩ insert c s = p.sites ∩ s := by ext; simp; grind
  have condition : (∀ i ∈ p.sites ∩ s, Function.update x c v i = p.value i) ↔
      ∀ i ∈ p.sites ∩ s, x i = p.value i := by
    have eq (i : C) (hi : i ∈ p.sites ∩ s) : Function.update x c v i = x i :=
      Function.update_of_ne (show i ≠ c from fun h ↦ hc (h ▸ (mem_inter.mp hi).1)) _ _
    exact ⟨fun h i hi ↦ (eq i hi).symm.trans (h i hi), fun h i hi ↦ (eq i hi).trans (h i hi)⟩
  simp only [pinnedChance,hsites,condition,Finset.sdiff_insert_of_notMem hc]

omit [Nonempty L] in
/-- A covariance is unchanged at every cell outside the union of its two supports. -/
theorem covariance_unchanged (p q : Pattern C L) (s : Finset C) (x : C → L)
    (c : C) (hc : c ∉ p.sites ∪ q.sites) (v : L) :
    jointChance p q (insert c s) (Function.update x c v) -
      pinnedChance p (insert c s) (Function.update x c v) *
      pinnedChance q (insert c s) (Function.update x c v) =
    jointChance p q s x - pinnedChance p s x * pinnedChance q s x := by
  rw [pinnedChance_unchanged p s x c (fun h ↦ hc (mem_union_left _ h)) v,
    pinnedChance_unchanged q s x c (fun h ↦ hc (mem_union_right _ h)) v]
  unfold jointChance
  split
  · rw [pinnedChance_unchanged _ s x c hc v]
  · rfl

end Cube.Balancing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeFirstMinimum
section
/-! # The exact public tie rule for finite coordinate and team scans

The public scan orders finite indices numerically and changes the incumbent
only for a strict improvement. The returned index is smaller than every other
index with the same minimum value.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

variable {β : Type*} [LinearOrder β] {n : ℕ}

/-- Characterization of the index returned by the public first-minimum scan,
including ties and a singleton search range. -/
theorem firstMinimum_eq_iff (f : Fin (n+1) → β) (i : Fin (n+1)) :
    firstMinimum f = i ↔ (∀ j, f i ≤ f j) ∧ ∀ j, f j ≤ f i → i ≤ j := by
  have hsome : (List.finRange (n+1)).argmin f ≠ none := by
    intro hn
    have hm := List.mem_finRange i
    rw [List.argmin_eq_none.mp hn] at hm
    contradiction
  have he : firstMinimum f = i ↔ (List.finRange (n+1)).argmin f = some i := by
    unfold firstMinimum
    cases h : (List.finRange (n+1)).argmin f <;> simp_all
  rw [he, List.argmin_eq_some_iff]
  simp only [List.mem_finRange, List.idxOf_finRange, true_implies, true_and]
  rfl

/-- Checking strict improvements before the advertised index and ordinary
minimality afterwards is equivalent to checking the exact first minimizer. -/
theorem firstMinimum_eq_iff_scan (f : Fin (n+1) → β) (i : Fin (n+1)) :
    firstMinimum f = i ↔ (∀ j < i, f i < f j) ∧ ∀ j, i < j → f i ≤ f j := by
  rw [firstMinimum_eq_iff]
  constructor
  · rintro ⟨h,hfirst⟩
    exact ⟨fun j hj => lt_of_not_ge fun hz => hj.not_ge (hfirst j hz), fun j _ => h j⟩
  · rintro ⟨hleft,hright⟩
    constructor
    · intro j
      rcases lt_trichotomy j i with h|rfl|h
      · exact (hleft j h).le
      · rfl
      · exact hright j h
    · intro j hj
      exact le_of_not_gt fun h => (hleft j h).not_ge hj

end Cube

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeDeclaration
section
/-!
# Uniqueness of the pair-length declaration

Given the selectors in Section 8.2, the label-pair row of each packet or singleton
depends on the chosen grouping coordinate. Its contributions to all coordinate cuts
are independent of that choice. Summing rows therefore recovers the same global cut
vector for every proposed grouping, forcing the least minimizing coordinate and then
each individual row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

variable {E R : Type*} [Fintype E] [Fintype R] [DecidableEq R] {n : ℕ}

/-- Pair subtotals with rows defined by the proposed coordinate. The row type
can, in particular, be the unordered pairs of alphabet symbols including repetitions. -/
def subtotals (row : Fin (n+1) → E → R) (cross : E → Fin (n+1) → ℕ)
    (i : Fin (n+1)) (r : R) (j : Fin (n+1)) :=
  ∑ e : E, if row i e = r then cross e j else 0

/-- Every packet and singleton contributes to exactly one row. -/
theorem sum_subtotals (row : Fin (n+1) → E → R) (cross : E → Fin (n+1) → ℕ)
    (i j : Fin (n+1)) : ∑ r : R, subtotals row cross i r j = ∑ e, cross e j := by
  unfold subtotals
  rw [Finset.sum_comm]
  simp

/-- A passing declaration satisfies every local row check and the public least-minimizer rule. -/
def passes (row : Fin (n+1) → E → R) (cross : E → Fin (n+1) → ℕ)
    (decl : Fin (n+1) × (R → Fin (n+1) → ℕ)) : Prop :=
  (∀ r j, decl.2 r j = subtotals row cross decl.1 r j) ∧
    decl.1 = firstMinimum (fun j ↦ ∑ r, decl.2 r j)

/-- Each tuple of valid selectors has exactly one passing coordinate and length declaration. -/
theorem existsUnique_declaration (row : Fin (n+1) → E → R) (cross : E → Fin (n+1) → ℕ) :
    ∃! decl, passes row cross decl := by
  let i := firstMinimum (fun j ↦ ∑ e, cross e j)
  refine ⟨(i,subtotals row cross i), ⟨fun _ _ ↦ rfl, ?_⟩, ?_⟩
  · simp only [sum_subtotals,i]
  · rintro ⟨k,rows⟩ ⟨hrows,hk⟩
    change (∀ r j, rows r j = subtotals row cross k r j) at hrows
    change k = firstMinimum (fun j ↦ ∑ r, rows r j) at hk
    simp_rw [hrows,sum_subtotals] at hk
    exact Prod.ext hk (by ext r j; exact (hrows r j).trans (by rw [hk]))

end Cube

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelChoice
section
/-!
# Deterministically balanced cell labels

The public greedy choice of labels realizes Lemma 8.2's two simultaneous budgets.
The statement works for any supplied visiting order covering the cells.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Balancing

open Finset

variable {C E A : Type*} [Fintype C] [DecidableEq C] [Fintype E] [Fintype A]

/-- The specific greedy output obeys the cable and incoming-data bounds simultaneously. -/
theorem chosen_labels_balanced (z : ℕ) (src dst : E → C) (recv : A → C)
    (cs : List C) (hcs : cs.toFinset = univ) (W : ℝ) (M : ℕ)
    (hne : ∀ e, src e ≠ dst e)
    (hcable : (Fintype.card E : ℝ) ≤ 2*W) (hdata : (Fintype.card A : ℝ) ≤ W)
    (hE : ∀ c, (univ.filter (fun e ↦ c ∈ ({src e,dst e} : Finset C))).card ≤ M)
    (hA : ∀ c, (univ.filter (fun b ↦ c = recv b)).card ≤ M)
    (hbudget : (z+1 : ℝ)^2 * (4*W*M) + (z+1) * (W*M) ≤ (W / (z+1 : ℝ)^2)^2) :
    let x := chooseLabels (deviation (L := Fin (z+1)) src dst recv) cs ∅ (fun _ ↦ 0)
    (∀ u v, load (cable src dst u v) x ≤ 4*W/(z+1 : ℝ)^2) ∧
      ∀ u, load (datum recv u) x ≤ 4*W/(z+1 : ℝ) := by
  simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
    balanced_of_le_mean (L := Fin (z+1)) src dst recv W M hne hcable hdata hE hA
      (by simpa using hbudget) _ (chooseLabels_le_mean _ cs hcs (fun _ ↦ 0))

end Cube.Balancing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeams
section
/-!
# Greedy assignment of symbol groups to teams

Section 8.2 assigns each group to a team of minimum current weight. We implement
the first-minimum tie rule and prove that every final weight is at most the mean
total weight plus the largest group weight. Rational weights accommodate the
raw-wire charge of one millionth.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

/-- The new load vector after assigning a group to a minimum-load team. -/
def assignGroup {r : ℕ} (x : Fin (r+1) → ℚ) (w : ℚ) : Fin (r+1) → ℚ :=
  fun j ↦ x j + if j = firstMinimum x then w else 0

/-- Traverse the group weights in the declared order. -/
def assignGroups {r : ℕ} (ws : List ℚ) (x : Fin (r+1) → ℚ) : Fin (r+1) → ℚ :=
  ws.foldl assignGroup x

private theorem total_assign {r : ℕ} (x : Fin (r+1) → ℚ) (w : ℚ) :
    (∑ j, assignGroup x w j) = (∑ j, x j) + w := by
  simp [assignGroup,Finset.sum_add_distrib]

private theorem sum_nonneg (ws : List ℚ) (hw : ∀ w ∈ ws, 0 ≤ w) : 0 ≤ ws.sum := by
  induction ws with
  | nil => simp
  | cons w ws ih => exact add_nonneg (hw w (by simp)) (ih (fun t ht ↦ hw t (by simp [ht])))

/-- Adding any list of nonnegative group weights preserves the bound on the
largest load above the mean. -/
theorem assignGroups_bound {r : ℕ} (ws : List ℚ) (x : Fin (r+1) → ℚ) (M : ℚ)
    (hw : ∀ w ∈ ws, 0 ≤ w ∧ w ≤ M)
    (hx : ∀ j, x j ≤ (∑ i, x i)/(r+1) + M) (j : Fin (r+1)) :
    assignGroups ws x j ≤ ((∑ i, x i)+ws.sum)/(r+1) + M := by
  induction ws generalizing x with
  | nil => simpa [assignGroups] using hx j
  | cons w ws ih =>
    obtain ⟨h0,hM⟩ := hw w (by simp)
    have hpos : (0 : ℚ) < r+1 := by positivity
    have hmin : x (firstMinimum x) ≤ (∑ i, x i)/(r+1) := by
      apply (le_div_iff₀ hpos).mpr
      simpa [mul_comm] using
        Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ firstMinimum_le x i)
    have step (i : Fin (r+1)) : assignGroup x w i ≤ (∑ k, assignGroup x w k)/(r+1) + M := by
      rw [total_assign,add_div]
      by_cases hi : i = firstMinimum x
      · rw [assignGroup,ite_eq_left hi,hi]
        linarith only [hmin,hM,div_nonneg h0 hpos.le]
      · rw [assignGroup,ite_eq_right hi,add_zero]
        linarith only [hx i,div_nonneg h0 hpos.le]
    have ht := ih (assignGroup x w) (fun t ht ↦ hw t (by simp [ht])) step
    simpa only [assignGroups,List.foldl_cons,List.sum_cons,total_assign,add_assoc] using ht

/-- Starting with empty teams, all final weights are at most the mean plus the
maximum admissible group weight. -/
theorem assigned_weight_le {r : ℕ} (ws : List ℚ) (M : ℚ) (hM : 0 ≤ M)
    (hw : ∀ w ∈ ws, 0 ≤ w ∧ w ≤ M) (i : Fin (r+1)) :
    assignGroups ws (fun _ ↦ 0) i ≤ ws.sum/(r+1) + M := by
  simpa using assignGroups_bound ws (fun _ : Fin (r+1) ↦ 0) M hw (by simpa using hM) i

end Cube

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScoreUpdates
section
/-!
# Updating the balancing score from incident descriptors

A trial label changes only the mean records touching that cell and the covariance
records indexed at it. One can consequently keep two running values per bin and
obtain the exact next score from the local lists. All arithmetic in the public
update is rational, including for the original integer cable widths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Balancing

open Finset
open scoped BigOperators

variable {C L E : Type*} [Fintype C] [DecidableEq C] [Fintype L] [DecidableEq L]
  [Fintype E] [DecidableEq E]

/-- Rational mean of one bit-pattern after pinning a partial labeling. -/
def probability (p : Pattern C L) (s : Finset C) (x : C → L) : ℚ :=
  if ∀ c ∈ p.sites ∩ s, x c = p.value c then
    (Fintype.card L : ℚ)⁻¹ ^ (p.sites \ s).card else 0

/-- Rational joint mean for two bit-patterns. -/
def joint (p q : Pattern C L) (s : Finset C) (x : C → L) : ℚ :=
  if ∀ c ∈ p.sites ∩ q.sites, p.value c = q.value c then
    probability ⟨p.sites ∪ q.sites, fun c ↦ if c ∈ p.sites then p.value c else q.value c⟩ s x
  else 0

/-- Rational public arithmetic gives the exact real conditional mean. -/
theorem probability_cast (p : Pattern C L) (s : Finset C) (x : C → L) :
    (probability p s x : ℝ) = pinnedChance p s x := by
  unfold probability pinnedChance
  split <;> simp

/-- Rational joint means give the actual real conditional joint means. -/
theorem joint_cast (p q : Pattern C L) (s : Finset C) (x : C → L) :
    (joint p q s x : ℝ) = jointChance p q s x := by
  unfold joint jointChance
  split
  · exact probability_cast _ _ _
  · norm_num

/-- One compressed mean record with rational multiplicity. -/
def meanRecord (p : E → Pattern C L) (w : E → ℚ) (s : Finset C) (x : C → L) (e : E) :=
  w e * probability (p e) s x

/-- One covariance record for an ordered pair of compressed descriptors. -/
def covRecord (p : E → Pattern C L) (w : E → ℚ) (s : Finset C) (x : C → L) (e : E × E) :=
  w e.1*w e.2*(joint (p e.1) (p e.2) s x -
    probability (p e.1) s x * probability (p e.2) s x)

/-- The mean and variance values maintained for one label bin. -/
def moments (p : E → Pattern C L) (w : E → ℚ) (s : Finset C) (x : C → L) : ℚ × ℚ :=
  (∑ e, meanRecord p w s x e, ∑ e ∈ overlapRecords (fun i ↦ (p i).sites), covRecord p w s x e)

/-- Exact squared-deviation score from the two cached rational values. -/
def score (m : ℚ) (v : ℚ × ℚ) := (v.1-m)^2 + v.2

omit [DecidableEq E] in
/-- The cached rational score equals the conditional mean of the squared deviation. -/
theorem score_cast [Nonempty L] (p : E → Pattern C L) (w : E → ℚ) (m : ℚ)
    (s : Finset C) (x : C → L) :
    (score m (moments p w s x) : ℝ) =
      𝔼 y, ((∑ e, (w e : ℝ)*hit (p e) (fill s x y))-(m:ℝ))^2 := by
  rw [sparse_conditional_score]
  simp only [score,moments,meanRecord,covRecord,overlapRecords,Finset.sum_filter]
  simp only [Rat.cast_add,Rat.cast_sub,Rat.cast_pow,Rat.cast_sum,Rat.cast_mul,apply_ite Rat.cast,
    Rat.cast_zero,joint_cast,probability_cast,Fintype.sum_prod_type]

private theorem sum_update {T : Type*} [DecidableEq T] (I J : Finset T) (hJ : J ⊆ I)
    (f g : T → ℚ) (hout : ∀ e ∈ I, e ∉ J → f e = g e) :
    (∑ e ∈ I, f e) + ∑ e ∈ J, (g e-f e) = ∑ e ∈ I, g e := by
  rw [← Finset.sum_sdiff hJ (f := f), ← Finset.sum_sdiff hJ (f := g),
    Finset.sum_sub_distrib]
  have eq := Finset.sum_congr (s₁ := I \ J) rfl (fun e he ↦ hout e (mem_sdiff.mp he).1 (mem_sdiff.mp he).2)
  rw [eq]; ring

/-- Update the two public cached values using only incident mean and covariance
record IDs. Both lists can be constructed from the public endpoint data in advance. -/
def updateMoments (p : E → Pattern C L) (w : E → ℚ) (s : Finset C) (x : C → L) (c : C) (v : L)
    (meanIDs : Finset E) (covIDs : Finset (E × E)) (old : ℚ × ℚ) : ℚ × ℚ :=
  let s' := insert c s
  let x' := Function.update x c v
  (old.1 + ∑ e ∈ meanIDs, (meanRecord p w s' x' e - meanRecord p w s x e),
    old.2 + ∑ e ∈ covIDs, (covRecord p w s' x' e - covRecord p w s x e))

/-- The public endpoint-indexed update agrees with recalculating the full moments. -/
theorem updateMoments_eq (p : E → Pattern C L) (w : E → ℚ) (s : Finset C) (x : C → L)
    (c : C) (v : L) :
    let meanIDs := incident (fun e ↦ (p e).sites) c
    let covIDs := (overlapRecords (fun e ↦ (p e).sites)).filter fun e ↦
      c ∈ (p e.1).sites ∪ (p e.2).sites
    updateMoments p w s x c v meanIDs covIDs (moments p w s x) =
      moments p w (insert c s) (Function.update x c v) := by
  dsimp only [moments,updateMoments]
  apply Prod.ext
  · apply sum_update _ _ (Finset.subset_univ _)
    intro e _ h
    have hc : c ∉ (p e).sites := by simpa [incident] using h
    unfold meanRecord
    congr 1
    apply Rat.cast_injective (α := ℝ)
    rw [probability_cast,probability_cast,pinnedChance_unchanged _ _ _ _ hc]
  · apply sum_update _ _ (Finset.filter_subset _ _)
    intro e he hn
    have hc : c ∉ (p e.1).sites ∪ (p e.2).sites := fun h ↦ hn (mem_filter.mpr ⟨he,h⟩)
    unfold covRecord
    congr 1
    apply Rat.cast_injective (α := ℝ)
    push_cast
    simp only [joint_cast,probability_cast,covariance_unchanged _ _ _ _ _ hc v]

end Cube.Balancing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePublicLabels
section
/-!
# Executable rational public label choice

The public algorithm caches mean and variance for each cable or data bin.
Its inputs include lists of affected record IDs indexed by cell. A trial uses
the local updates and rational comparisons. Its output agrees with greedy
minimization of the full conditional real score.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Balancing

open Finset
open scoped BigOperators

variable {C J E : Type*} [Fintype C] [DecidableEq C] [Fintype J] [Fintype E]
  [DecidableEq E] {z : ℕ}

/-- A compressed bin of weighted descriptors and its target mean. -/
structure Bin (C L E : Type*) where
  /-- Endpoint prescriptions for each public descriptor. -/
  pattern : E → Pattern C L
  /-- Width represented by the descriptor. -/
  weight : E → ℚ
  /-- Mean before any cells are pinned. -/
  target : ℚ

/-- Index lists for the trial update at one cell of one bin. -/
structure RecordIDs (E : Type*) where
  /-- Mean records incident to the cell. -/
  mean : Finset E
  /-- Overlapping descriptor pairs with the cell at an endpoint. -/
  covariance : Finset (E × E)

/-- The incidence lists determined by the public endpoints. -/
def index (b : Bin C (Fin (z+1)) E) (c : C) : RecordIDs E :=
  ⟨incident (fun e ↦ (b.pattern e).sites) c,
   (overlapRecords (fun e ↦ (b.pattern e).sites)).filter fun e ↦
     c ∈ (b.pattern e.1).sites ∪ (b.pattern e.2).sites⟩

/-- Full squared-deviation objective of a collection of bins. -/
noncomputable def binDeviation (bins : J → Bin C (Fin (z+1)) E) (x : C → Fin (z+1)) : ℝ :=
  ∑ j, ((∑ e, ((bins j).weight e : ℝ)*hit ((bins j).pattern e) x) - (bins j).target)^2

/-- Initial or reference moments for the bins under a partial labeling. -/
def initialMoments (bins : J → Bin C (Fin (z+1)) E) (s : Finset C) (x : C → Fin (z+1)) :=
  fun j ↦ moments (bins j).pattern (bins j).weight s x

/-- Update the entire array of bin moments from its cell-indexed lists. -/
def nextMoments (bins : J → Bin C (Fin (z+1)) E) (idx : J → C → RecordIDs E)
    (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) (old : J → ℚ × ℚ) :=
  fun j ↦ updateMoments (bins j).pattern (bins j).weight s x c v
    (idx j c).mean (idx j c).covariance (old j)

/-- Evaluate the objective from the bin moments, with exact rational arithmetic. -/
def totalScore (bins : J → Bin C (Fin (z+1)) E) (cache : J → ℚ × ℚ) : ℚ :=
  ∑ j, score (bins j).target (cache j)

/-- Execute one least-minimizer scan per fresh cell. The mathematical finite functions
`idx` are the incidence tables supplied by the public reconstruction. -/
def publicLabels (bins : J → Bin C (Fin (z+1)) E) (idx : J → C → RecordIDs E) :
    List C → Finset C → (C → Fin (z+1)) → (J → ℚ × ℚ) → (C → Fin (z+1))
  | [], _, x, _ => x
  | c :: cs, s, x, old =>
    if c ∈ s then publicLabels bins idx cs s x old else
      let trials v := nextMoments bins idx s x c v old
      let v := firstMinimum (fun t ↦ totalScore bins (trials t))
      publicLabels bins idx cs (insert c s) (Function.update x c v) (trials v)

private theorem firstMinimum_ratCast (f : Fin (z+1) → ℚ) :
    firstMinimum (fun i ↦ (f i : ℝ)) = firstMinimum f := by
  have eq (l : List (Fin (z+1))) : l.argmin (fun i ↦ (f i : ℝ)) = l.argmin f := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.argmin_cons,List.argmin_cons,ih]
      cases l.argmin f <;> simp
  exact congrArg (fun o : Option (Fin (z+1)) ↦ o.getD 0) (eq _)

omit [DecidableEq E] in
private theorem totalScore_cast (bins : J → Bin C (Fin (z+1)) E)
    (s : Finset C) (x : C → Fin (z+1)) :
    (totalScore bins (initialMoments bins s x) : ℝ) = conditioned (binDeviation bins) s x := by
  simp only [totalScore,initialMoments,Rat.cast_sum,score_cast,conditioned,binDeviation]
  rw [Finset.expect_sum_comm]

/-- The finite rational algorithm with the public incidence tables outputs
exactly the same labeling as the full conditional expectation scan. -/
theorem publicLabels_eq (bins : J → Bin C (Fin (z+1)) E)
    (cs : List C) (s : Finset C) (x : C → Fin (z+1)) :
    publicLabels bins (fun j ↦ index (bins j)) cs s x (initialMoments bins s x) =
      chooseLabels (binDeviation bins) cs s x := by
  induction cs generalizing s x with
  | nil => rfl
  | cons c cs ih =>
    by_cases hc : c ∈ s
    · simpa only [publicLabels,chooseLabels,ite_eq_left hc] using ih s x
    · have upd (v : Fin (z+1)) :
          nextMoments bins (fun j ↦ index (bins j)) s x c v (initialMoments bins s x) =
            initialMoments bins (insert c s) (Function.update x c v) := by
        funext j; exact updateMoments_eq _ _ _ _ _ _
      rw [publicLabels,chooseLabels,ite_eq_right hc,ite_eq_right hc]
      simp_rw [upd]
      have eq : firstMinimum (fun v ↦ conditioned (binDeviation bins) (insert c s) (Function.update x c v)) =
          firstMinimum (fun v ↦ totalScore bins (initialMoments bins (insert c s) (Function.update x c v))) := by
        simp_rw [← totalScore_cast]; exact firstMinimum_ratCast _
      rw [eq]
      exact ih _ _

end Cube.Balancing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeCableChoice
section
/-!
# Compressed cable labels and their bitwise loads

The public label scan runs on weighted descriptors. Expanding a descriptor of width
`w` into `w` bit indicators gives the identical objective. This identifies the
executable scan's output with the labeling satisfying Lemma 8.2.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Balancing

open Finset
open scoped BigOperators

variable {C E A : Type*} [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E]
  [Fintype A] [DecidableEq A] {z : ℕ}

/-- Individual bit positions of compressed public descriptors. -/
abbrev Bits {I : Type*} (w : I → ℕ) := (i : I) × Fin (w i)

/-- All ordered cable and incoming-data bins of the public label scan.
Unused descriptor kinds have zero width and empty support. -/
def labelBins (src dst : E → C) (recv : A → C) (w : E → ℕ) (v : A → ℕ) :
    (Fin (z+1) × Fin (z+1)) ⊕ Fin (z+1) → Bin C (Fin (z+1)) (E ⊕ A)
  | .inl (u,t) =>
    ⟨Sum.elim (cable src dst u t) (fun _ ↦ ⟨∅, fun _ ↦ u⟩),
     Sum.elim (fun e ↦ w e) (fun _ ↦ 0), Fintype.card (Bits w)/(z+1 : ℚ)^2⟩
  | .inr u =>
    ⟨Sum.elim (fun _ ↦ ⟨∅,fun _ ↦ u⟩) (datum recv u),
     Sum.elim (fun _ ↦ 0) (fun a ↦ v a), Fintype.card (Bits v)/(z+1 : ℚ)⟩

/-- Summing over individual bits of a descriptor is multiplication by its width. -/
theorem sum_bits {I : Type*} [Fintype I] (w : I → ℕ) (f : I → ℝ) :
    (∑ i : Bits w, f i.1) = ∑ i : I, (w i : ℝ)*f i := by
  rw [Fintype.sum_sigma]; simp

omit [DecidableEq E] [DecidableEq A] in
/-- The objective computed from compressed descriptors equals the true bitwise objective. -/
theorem labelBins_deviation (src dst : E → C) (recv : A → C) (w : E → ℕ) (v : A → ℕ) :
    binDeviation (labelBins (z := z) src dst recv w v) =
      deviation (L := Fin (z+1)) (fun b : Bits w ↦ src b.1) (fun b ↦ dst b.1)
        (fun b : Bits v ↦ recv b.1) := by
  funext x
  rw [binDeviation,deviation,Fintype.sum_sum_type]
  simp only [labelBins,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Rat.cast_natCast,
    Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero,zero_add,Rat.cast_div,Rat.cast_pow,
    Rat.cast_add,Rat.cast_one,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  congr 1
  · apply Finset.sum_congr rfl; intro p _
    rw [load]
    change ((∑ e, (w e : ℝ)*hit (cable src dst p.1 p.2 e) x)-_)^2 =
      ((∑ e : Bits w, hit (cable src dst p.1 p.2 e.1) x)-_)^2
    rw [sum_bits w (fun e ↦ hit (cable src dst p.1 p.2 e) x)]
  · apply Finset.sum_congr rfl; intro u _
    rw [load]
    change ((∑ a, (v a : ℝ)*hit (datum recv u a) x)-_)^2 =
      ((∑ a : Bits v, hit (datum recv u a.1) x)-_)^2
    rw [sum_bits v (fun a ↦ hit (datum recv u a) x)]

/-- The public executable labeling operating on weighted cable and data descriptors
meets the simultaneous bit-load bounds of Lemma 8.2. -/
theorem public_labels_balanced (src dst : E → C) (recv : A → C) (w : E → ℕ) (v : A → ℕ)
    (cs : List C) (hcs : cs.toFinset = univ) (W : ℝ) (M : ℕ)
    (hne : ∀ e, src e ≠ dst e)
    (hcable : (Fintype.card (Bits w) : ℝ) ≤ 2*W) (hdata : (Fintype.card (Bits v) : ℝ) ≤ W)
    (hE : ∀ c, (univ.filter (fun b : Bits w ↦ c ∈ ({src b.1,dst b.1} : Finset C))).card ≤ M)
    (hA : ∀ c, (univ.filter (fun b : Bits v ↦ c = recv b.1)).card ≤ M)
    (hbudget : (z+1 : ℝ)^2 * (4*W*M) + (z+1)*(W*M) ≤ (W/(z+1 : ℝ)^2)^2) :
    let bins := labelBins (z := z) src dst recv w v
    let x := publicLabels bins (fun j ↦ index (bins j)) cs ∅ (fun _ ↦ 0)
      (initialMoments bins ∅ (fun _ ↦ 0))
    (∀ u t, load (cable (fun b : Bits w ↦ src b.1) (fun b ↦ dst b.1) u t) x ≤
      4*W/(z+1 : ℝ)^2) ∧
      ∀ u, load (datum (fun b : Bits v ↦ recv b.1) u) x ≤ 4*W/(z+1 : ℝ) := by
  dsimp only
  rw [publicLabels_eq,labelBins_deviation]
  exact chosen_labels_balanced _ _ _ _ cs hcs W M (fun b ↦ hne b.1) hcable hdata hE hA hbudget

end Cube.Balancing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeMeanChoice
section
/-! # Balancing by the increments of conditional bin means

At a fresh cell choose a candidate minimizing the scalar product of its new mean loads
with the old mean loads. The scalar product of the increment with the old vector is
then nonpositive. The initial target is constant on each load group and the group totals
are conserved, so its scalar product with the increment vanishes. Each squared increment
is bounded by the squared width incident to the cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.MeanChoice

open Balancing Finset
open scoped BigOperators

variable {C J : Type*} [Fintype C] [DecidableEq C] [Fintype J] {z : ℕ}

/-- Scalar product on the list of cable and delivery bins. -/
def dot (x y : J → ℝ) : ℝ := ∑ j, x j * y j

/-- Squared distance of the conditional mean vector from its initial value. -/
def energy (x target : J → ℝ) : ℝ := ∑ j, (x j - target j)^2

/-- The vector of actual conditional means of the load in each bin. -/
noncomputable def mean (load : J → (C → Fin (z+1)) → ℝ) (s : Finset C)
    (x : C → Fin (z+1)) : J → ℝ := fun j => conditioned (load j) s x

/-- Full candidate score. Subtracting the contribution of unaffected rows preserves its
least minimizer and gives the incident-row implementation. -/
noncomputable def trial (load : J → (C → Fin (z+1)) → ℝ) (s : Finset C)
    (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) : ℝ :=
  dot (mean load s x) (mean load (insert c s) (Function.update x c v))

/-- Process cells in public order, choosing the first minimizing label at every fresh cell. -/
noncomputable def follow (load : J → (C → Fin (z+1)) → ℝ) :
    List C → Finset C → (C → Fin (z+1)) → (C → Fin (z+1))
  | [], _, x => x
  | c :: cs, s, x => if c ∈ s then follow load cs s x else
    follow load cs (insert c s) (Function.update x c (firstMinimum (trial load s x c)))

private theorem dot_expected (load : J → (C → Fin (z+1)) → ℝ) (s : Finset C)
    (x : C → Fin (z+1)) (c : C) (hc : c ∉ s) :
    (𝔼 v, trial load s x c v) = dot (mean load s x) (mean load s x) := by
  unfold trial dot mean
  rw [Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_expect, conditioned_insert _ _ _ hc]

/-- Choosing the minimum guarantees a nonpositive scalar product of the mean change with
the old loads, since averaging the candidate means gives back the old means. -/
theorem trial_le_self (load : J → (C → Fin (z+1)) → ℝ) (s : Finset C) (x : C → Fin (z+1))
    (c : C) (hc : c ∉ s) : trial load s x c (firstMinimum (trial load s x c)) ≤
      dot (mean load s x) (mean load s x) := by
  rw [← dot_expected load s x c hc]
  exact Finset.le_expect Finset.univ_nonempty fun v _ => firstMinimum_le _ v

/-- The exact algebraic change of squared distance. -/
theorem energy_change (x y target : J → ℝ) :
    energy y target = energy x target + 2*(dot x y-dot x x) -
      2*(dot target y-dot target x) + ∑ j, (y j-x j)^2 := by
  unfold energy dot
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _; ring

/-- The candidate update increases the squared error by at most the sum of squared
per-bin incidence bounds, including when a neighboring endpoint was already fixed. -/
theorem energy_step (load : J → (C → Fin (z+1)) → ℝ) (s : Finset C) (x : C → Fin (z+1))
    (c : C) (hc : c ∉ s) (target bound : J → ℝ)
    (conserve : ∀ v, dot target (mean load (insert c s) (Function.update x c v)) =
      dot target (mean load s x))
    (jump : ∀ v j, |mean load (insert c s) (Function.update x c v) j - mean load s x j| ≤ bound j) :
    let next := mean load (insert c s) (Function.update x c (firstMinimum (trial load s x c)))
    energy next target ≤ energy (mean load s x) target + ∑ j, (bound j)^2 := by
  intro next
  have hmin := trial_le_self load s x c hc
  change dot (mean load s x) next ≤ dot (mean load s x) (mean load s x) at hmin
  have htarget := conserve (firstMinimum (trial load s x c))
  change dot target next = _ at htarget
  have hsq : (∑ j, (next j-mean load s x j)^2) ≤ ∑ j, (bound j)^2 := by
    apply sum_le_sum
    intro j _
    have h := jump (firstMinimum (trial load s x c)) j
    change |next j-mean load s x j| ≤ bound j at h
    nlinarith only [sq_abs (next j-mean load s x j), mul_self_le_mul_self (abs_nonneg _) h]
  rw [energy_change (mean load s x) next target, htarget]
  linarith

/-- Accumulate the charges for each visited cell. Repeated names are skipped. -/
theorem follow_le (load : J → (C → Fin (z+1)) → ℝ) (cs : List C) (s : Finset C)
    (x : C → Fin (z+1)) (target : J → ℝ) (bound : C → J → ℝ)
    (conserve : ∀ s x c v, dot target (mean load (insert c s) (Function.update x c v)) =
      dot target (mean load s x))
    (jump : ∀ s x c v j, |mean load (insert c s) (Function.update x c v) j - mean load s x j| ≤ bound c j) :
    energy (mean load (cs.toFinset ∪ s) (follow load cs s x)) target ≤
      energy (mean load s x) target + (cs.map (fun c => ∑ j, (bound c j)^2)).sum := by
  induction cs generalizing s x with
  | nil => simp [follow]
  | cons c cs ih =>
    by_cases hc : c ∈ s
    · have he : (c::cs).toFinset ∪ s = cs.toFinset ∪ s := by ext; simp; grind
      rw [he, follow, ite_eq_left hc, List.map_cons, List.sum_cons]
      have hn : 0 ≤ ∑ j, (bound c j)^2 := Finset.sum_nonneg fun j _ => sq_nonneg _
      linarith only [ih s x, hn]
    · have he : (c::cs).toFinset ∪ s = cs.toFinset ∪ insert c s := by ext; simp
      rw [he, follow, ite_eq_right hc, List.map_cons, List.sum_cons]
      have h₁ := energy_step load s x c hc target (bound c) (conserve s x c) (jump s x c)
      have h₂ := ih (insert c s) (Function.update x c (firstMinimum (trial load s x c)))
      dsimp only at h₁
      linarith

end Cube.MeanChoice

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeMeanLoads
section
/-! # Conditional mean loads, endpoint incidence, and conserved totals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.MeanChoice

open Balancing Finset
open scoped BigOperators

variable {C E A : Type*} [Fintype C] [DecidableEq C] [Fintype E] [Fintype A] {z : ℕ}

/-- Ordered cable bins and single-symbol data-delivery bins. -/
abbrev Bins (z : ℕ) := (Fin (z+1) × Fin (z+1)) ⊕ Fin (z+1)

/-- Load functions for the two kinds of bins, on individual cable bits and data bits. -/
def loads (src dst : E → C) (recv : A → C) : Bins z → (C → Fin (z+1)) → ℝ
  | .inl (u,v) => Balancing.load (cable src dst u v)
  | .inr u => Balancing.load (datum recv u)

/-- Uniform target in each bin, before the first cell is pinned. -/
noncomputable def target (E A : Type*) [Fintype E] [Fintype A] (z : ℕ) : Bins z → ℝ
  | .inl _ => Fintype.card E/(z+1 : ℝ)^2
  | .inr _ => Fintype.card A/(z+1 : ℝ)

/-- Width of the cables or deliveries incident to the current cell. -/
def limits (src dst : E → C) (recv : A → C) (c : C) : Bins z → ℝ
  | .inl _ => (univ.filter (fun e => c ∈ ({src e,dst e} : Finset C))).card
  | .inr _ => (univ.filter (fun a => c = recv a)).card

omit [Fintype E] in
/-- A cable between distinct cells contributes precisely to the bin of the ordered pair of
its endpoint labels, also when those labels coincide. -/
theorem cable_hit {L : Type*} [DecidableEq L] (src dst : E → C) (h : ∀ e, src e ≠ dst e)
    (x : C → L) (e : E) (u v : L) :
    hit (cable src dst u v e) x = if (x (src e),x (dst e)) = (u,v) then 1 else 0 := by
  simp [hit,cable,(h e).symm, Prod.ext_iff]

omit [Fintype A] in
/-- A delivery contributes once, in the bin of its receiving cell. -/
theorem datum_hit {L : Type*} [DecidableEq L] (recv : A → C) (x : C → L) (a : A) (u : L) :
    hit (datum recv u a) x = if x (recv a) = u then 1 else 0 := by simp [hit,datum]

private theorem totals (src dst : E → C) (recv : A → C) (h : ∀ e, src e ≠ dst e)
    (x : C → Fin (z+1)) :
    (∑ j : Fin (z+1) × Fin (z+1), loads src dst recv (.inl j) x) = Fintype.card E ∧
    (∑ j : Fin (z+1), loads src dst recv (.inr j) x) = Fintype.card A := by
  constructor
  · change (∑ j : Fin (z+1) × Fin (z+1), ∑ e, hit (cable src dst j.1 j.2 e) x) = _
    rw [sum_comm]
    simp [cable_hit src dst h]
  · change (∑ j : Fin (z+1), ∑ a, hit (datum recv j a) x) = _
    rw [sum_comm]
    simp [datum_hit]

private theorem constant_target (src dst : E → C) (recv : A → C) (h : ∀ e, src e ≠ dst e)
    (x : C → Fin (z+1)) : dot (target E A z) (fun j => loads src dst recv j x) =
      (Fintype.card E/(z+1 : ℝ)^2) * Fintype.card E + (Fintype.card A/(z+1 : ℝ))* Fintype.card A := by
  obtain ⟨he, ha⟩ := totals src dst recv h x
  rw [dot,Fintype.sum_sum_type]
  dsimp only [target]
  rw [← mul_sum, ← mul_sum, he, ha]

/-- The scalar product with the uniform target stays constant under every pinning,
because each cable still has one ordered label pair and each datum one receiving label. -/
theorem conserve (src dst : E → C) (recv : A → C) (h : ∀ e, src e ≠ dst e)
    (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) :
    dot (target E A z) (mean (loads src dst recv) (insert c s) (Function.update x c v)) =
      dot (target E A z) (mean (loads src dst recv) s x) := by
  have fixed (s : Finset C) (x : C → Fin (z+1)) : dot (target E A z) (mean (loads src dst recv) s x) =
      (Fintype.card E/(z+1 : ℝ)^2)*Fintype.card E+(Fintype.card A/(z+1 : ℝ))*Fintype.card A := by
    unfold dot mean conditioned
    simp_rw [Finset.mul_expect]
    rw [← Finset.expect_sum_comm]
    change (𝔼 y, dot (target E A z) (fun j => loads src dst recv j (fill s x y))) = _
    simp_rw [constant_target src dst recv h]
    exact Fintype.expect_const _
  rw [fixed, fixed]

private theorem prob_bound {L : Type*} [Fintype L] [DecidableEq L] [Nonempty L] (p : Pattern C L) (s : Finset C)
    (x : C → L) : 0 ≤ pinnedChance p s x ∧ pinnedChance p s x ≤ 1 := by
  have hz : 1 ≤ (Fintype.card L : ℝ) := by exact_mod_cast (show 1 ≤ Fintype.card L from Fintype.card_pos)
  have hzinv : (Fintype.card L : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz
  unfold pinnedChance
  split
  · exact ⟨by positivity, pow_le_one₀ (by positivity) hzinv⟩
  · norm_num

private theorem mean_count {L : Type*} [Fintype L] [DecidableEq L] [Nonempty L] {I : Type*} [Fintype I]
    (p : I → Pattern C L) (s : Finset C) (x : C → L) :
    conditioned (Balancing.load p) s x = ∑ i, pinnedChance (p i) s x := by
  unfold conditioned Balancing.load
  rw [Finset.expect_sum_comm]; simp_rw [expect_pinned_hit]

private theorem jump_count {I : Type*} [Fintype I] (p : I → Pattern C (Fin (z+1)))
    (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) :
    |conditioned (Balancing.load p) (insert c s) (Function.update x c v) -
      conditioned (Balancing.load p) s x| ≤ (univ.filter fun i => c ∈ (p i).sites).card := by
  classical
  rw [mean_count,mean_count,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [card_filter, Nat.cast_sum]
  apply sum_le_sum
  intro i _
  by_cases hc : c ∈ (p i).sites
  · simp only [hc,ite_true,Nat.cast_one]
    have h₁ := prob_bound (p i) (insert c s) (Function.update x c v)
    have h₂ := prob_bound (p i) s x
    rw [abs_le]; constructor <;> linarith
  · simp [hc,pinnedChance_unchanged (p i) s x c hc v]

/-- Fixing one cell changes a bin by at most the total incident width. Other cells'
already pinned labels are arbitrary. -/
theorem mean_jump (src dst : E → C) (recv : A → C) (s : Finset C) (x : C → Fin (z+1))
    (c : C) (v : Fin (z+1)) (j : Bins z) :
    |mean (loads src dst recv) (insert c s) (Function.update x c v) j -
      mean (loads src dst recv) s x j| ≤ limits src dst recv c j := by
  cases j with
  | inl j => exact jump_count (cable src dst j.1 j.2) s x c v
  | inr j => simpa [mean, loads, limits, datum] using jump_count (datum recv j) s x c v

/-- With no pinned cells, the mean vector is the uniform target, also for equal-label bins. -/
theorem mean_empty (src dst : E → C) (recv : A → C) (h : ∀ e, src e ≠ dst e) (x : C → Fin (z+1)) :
    mean (loads src dst recv) ∅ x = target E A z := by
  funext j
  cases j with
  | inl p =>
    change conditioned (Balancing.load (cable src dst p.1 p.2)) ∅ x = _
    rw [mean_count]
    simp [pinnedChance,cable,target,Finset.card_pair (h _),div_eq_mul_inv,inv_pow]
  | inr u =>
    change conditioned (Balancing.load (datum recv u)) ∅ x = _
    rw [mean_count]
    simp [pinnedChance,datum,target,div_eq_mul_inv]

/-- With every cell pinned the cached mean is exactly the actual bit load. -/
theorem mean_univ (src dst : E → C) (recv : A → C) (x : C → Fin (z+1)) :
    mean (loads src dst recv) univ x = fun j => loads src dst recv j x := by
  funext j
  have hf (y : C → Fin (z+1)) : fill univ x y = x := by funext c; simp [fill]
  simp [mean,conditioned,hf]

end Cube.MeanChoice

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeMeanFactors
section
/-! # Integer numerators for conditioned cable and delivery records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.MeanChoice

open Balancing Finset
open scoped BigOperators

variable {C : Type*} [DecidableEq C] {z : ℕ}

/-- A single endpoint has probability numerator one while free and zero or the full
denominator after its label is pinned. -/
def factor (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) : ℕ :=
  if c ∈ s then if x c = v then z+1 else 0 else 1

/-- The endpoint numerator fits the common one-symbol denominator. -/
theorem factor_le (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) :
    factor s x c v ≤ z+1 := by unfold factor; split_ifs <;> omega

/-- Fixing an unrelated cell leaves this endpoint's probability unchanged. -/
theorem factor_unaffected (s : Finset C) (x : C → Fin (z+1)) (c k : C) (v t : Fin (z+1)) (hk : k ≠ c) :
    factor (insert c s) (Function.update x c v) k t = factor s x k t := by simp [factor,hk]

private theorem one_sdiff (s : Finset C) (c : C) :
    ({c} \ s : Finset C) = if c ∈ s then ∅ else {c} := by
  ext i; by_cases hc : c ∈ s <;> simp [hc] <;> aesop

variable [Fintype C]

/-- The data numerator represents exactly the conditioned one-endpoint probability. -/
theorem factor_datum (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) :
    (factor s x c v : ℝ) = (z+1 : ℝ)*pinnedChance (datum (fun _ : Unit => c) v ()) s x := by
  by_cases hc : c ∈ s <;> by_cases hv : x c = v <;>
    simp [factor,pinnedChance,datum,one_sdiff,hc,hv] <;> field_simp

/-- The two endpoint numerators represent the conditioned joint cable probability
even when the two requested labels coincide. Only the cable's cells must be distinct. -/
theorem factor_cable (s : Finset C) (x : C → Fin (z+1)) (a b : C) (u v : Fin (z+1)) (hne : a ≠ b) :
    (factor s x a u * factor s x b v : ℕ) = (z+1 : ℝ)^2*
      pinnedChance (cable (fun _ : Unit => a) (fun _ => b) u v ()) s x := by
  have dis : Disjoint (datum (fun _ : Unit => a) u ()).sites (datum (fun _ : Unit => b) v ()).sites := by
    simp [datum,hne]
  have together := pinned_independent (datum (fun _ : Unit => a) u ()) (datum (fun _ : Unit => b) v ()) s x dis
  have hit_product (y : C → Fin (z+1)) :
      hit (datum (fun _ : Unit => a) u ()) y * hit (datum (fun _ : Unit => b) v ()) y =
      hit (cable (fun _ : Unit => a) (fun _ => b) u v ()) y := by
    by_cases hu : y a = u <;> by_cases hv : y b = v <;> simp [hit,datum,cable,hne.symm,hu,hv]
  have combined : jointChance (datum (fun _ : Unit => a) u ()) (datum (fun _ : Unit => b) v ()) s x =
      pinnedChance (cable (fun _ : Unit => a) (fun _ => b) u v ()) s x := by
    rw [← expect_pinned_product,← expect_pinned_hit]; simp_rw [hit_product]
  rw [Nat.cast_mul,factor_datum s x a u,factor_datum s x b v,← combined,together]
  ring

end Cube.MeanChoice

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeMeanRows
section
/-! # Incident-row arithmetic for the public cube-label scan

Each record carries the original integer width. The public cache contains the conditional bin
means scaled by the square of the alphabet size. Recomputing an incident subtotal before and
after one pin gives an exact update using natural subtraction without underflow.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.MeanChoice

open Balancing Finset
open scoped BigOperators

/-- One publicly oriented cable or one delivered block of data. -/
inductive Traffic (C : Type*) where
  | cable (src dst : C) (width : ℕ)
  | delivery (recv : C) (width : ℕ)
  deriving DecidableEq

variable {C I : Type*} [DecidableEq C] {z : ℕ}

/-- Number of unit bits in a public record. -/
def Traffic.width : Traffic C → ℕ
  | .cable _ _ w | .delivery _ w => w

/-- Exactly the records whose conditioned contribution can change at this pin. -/
def touches (c : C) : Traffic C → Prop
  | .cable a b _ => a = c ∨ b = c
  | .delivery a _ => a = c

instance (c : C) (r : Traffic C) : Decidable (touches c r) := by
  cases r <;> unfold touches <;> infer_instance

/-- Width times the common-denominator numerator of this row's conditioned bin hit. -/
def rowNat (s : Finset C) (x : C → Fin (z+1)) : Bins z → Traffic C → ℕ
  | .inl (u,v), .cable a b w => w*factor s x a u*factor s x b v
  | .inr u, .delivery a w => w*(z+1)*factor s x a u
  | _, _ => 0

/-- Each nonnegative bin contribution is at most the width times the common denominator. -/
theorem rowNat_le (s : Finset C) (x : C → Fin (z+1)) (j : Bins z) (r : Traffic C) :
    rowNat s x j r ≤ r.width*(z+1)^2 := by
  rcases j with ⟨u,v⟩ | u
  · cases r with
    | cable a b w =>
      simpa only [rowNat,Traffic.width,pow_two,Nat.mul_assoc] using
        Nat.mul_le_mul (Nat.mul_le_mul_left w (factor_le s x a u)) (factor_le s x b v)
    | delivery a w => exact Nat.zero_le _
  · cases r with
    | cable a b w => exact Nat.zero_le _
    | delivery a w =>
      simpa only [rowNat,Traffic.width,pow_two,Nat.mul_assoc] using
        Nat.mul_le_mul_left (w*(z+1)) (factor_le s x a u)

/-- Only incident rows change, even if some other endpoint had been fixed earlier. -/
theorem rowNat_unaffected (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1))
    (j : Bins z) (r : Traffic C) (hn : ¬touches c r) :
    rowNat (insert c s) (Function.update x c v) j r = rowNat s x j r := by
  cases r with
  | cable a b w =>
    change ¬(a = c ∨ b = c) at hn
    rcases j with ⟨u,t⟩|u
    · simp only [rowNat,factor_unaffected s x c a v u (fun h => hn (.inl h)),
        factor_unaffected s x c b v t (fun h => hn (.inr h))]
    · rfl
  | delivery a w =>
    rcases j with j|u
    · rcases j with ⟨u,t⟩; rfl
    · simp only [rowNat,factor_unaffected s x c a v u hn]

variable [Fintype I]

/-- The common scaled mean of a bin, summed over all descriptors. -/
def cache (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (j : Bins z) : ℕ :=
  ∑ i, rowNat s x j (rows i)

/-- The subtotal obtained from the publicly indexed incident rows. -/
def incidentSum (rows : I → Traffic C) (c : C) (s : Finset C) (x : C → Fin (z+1)) (j : Bins z) : ℕ :=
  ∑ i ∈ univ.filter (fun i => touches c (rows i)), rowNat s x j (rows i)

private def restSum (rows : I → Traffic C) (c : C) (s : Finset C) (x : C → Fin (z+1)) (j : Bins z) : ℕ :=
  ∑ i ∈ univ.filter (fun i => ¬touches c (rows i)), rowNat s x j (rows i)

private theorem splitSum (rows : I → Traffic C) (c : C) (s : Finset C) (x : C → Fin (z+1)) (j : Bins z) :
    incidentSum rows c s x j + restSum rows c s x j = cache rows s x j :=
  Finset.sum_filter_add_sum_filter_not _ _ _

private theorem restSum_unaffected (rows : I → Traffic C) (c : C) (s : Finset C) (x : C → Fin (z+1))
    (v : Fin (z+1)) (j : Bins z) :
    restSum rows c (insert c s) (Function.update x c v) j = restSum rows c s x j :=
  sum_congr rfl fun _ hi => rowNat_unaffected _ _ _ _ _ _ (mem_filter.mp hi).2

/-- A commit updates an existing cache by replacing only the incident subtotal. -/
def commit (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1))
    (old : Bins z → ℕ) (j : Bins z) : ℕ :=
  old j - incidentSum rows c s x j + incidentSum rows c (insert c s) (Function.update x c v) j

/-- Committing a pin returns its exact new cache. -/
theorem commit_cache (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) :
    commit rows s x c v (cache rows s x) = cache rows (insert c s) (Function.update x c v) := by
  funext j
  have h := splitSum rows c s x j
  have k := splitSum rows c (insert c s) (Function.update x c v) j
  rw [restSum_unaffected] at k
  unfold commit
  omega

/-- The incident-row candidate score, computed with an already materialized mean array. -/
def candidate (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C)
    (old : Bins z → ℕ) (v : Fin (z+1)) : ℕ :=
  ∑ j, old j*incidentSum rows c (insert c s) (Function.update x c v) j

/-- The incident-row score on the exact old means. -/
def scoreNat (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C) :=
  candidate rows s x c (cache rows s x)

/-- The omitted part of the full dot product is a single constant for every trial label. -/
theorem exists_offset (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C) :
    ∃ off : ℕ, ∀ v, scoreNat rows s x c v + off =
      ∑ j, cache rows s x j * cache rows (insert c s) (Function.update x c v) j := by
  refine ⟨∑ j, cache rows s x j * restSum rows c s x j, fun v => ?_⟩
  unfold scoreNat candidate
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have h := splitSum rows c (insert c s) (Function.update x c v) j
  rw [restSum_unaffected] at h
  rw [← Nat.mul_add,h]

/-- Sum of all delivered and cable widths. -/
def totalWidth (rows : I → Traffic C) := ∑ i, (rows i).width

/-- All maintained bin registers fit this uniform cap, including every trial cache. -/
theorem cache_le (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (j : Bins z) :
    cache rows s x j ≤ totalWidth rows*(z+1)^2 := by
  unfold cache totalWidth
  rw [Finset.sum_mul]
  exact sum_le_sum fun i _ => rowNat_le _ _ _ _

/-- The nonnegative candidate fits the stated public word budget. -/
theorem scoreNat_le (rows : I → Traffic C) (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) :
    scoreNat rows s x c v ≤ 2*(z+1)^6*(totalWidth rows)^2 := by
  let sj := insert c s
  let y := Function.update x c v
  have cap (j : Bins z) : incidentSum rows c sj y j ≤ cache rows sj y j := by
    have eq := splitSum rows c sj y j
    omega
  change (∑ j, cache rows s x j * incidentSum rows c sj y j) ≤ _
  calc (∑ j, cache rows s x j * incidentSum rows c sj y j) ≤ ∑ _j : Bins z, (totalWidth rows*(z+1)^2)^2 :=
         sum_le_sum fun j _ => (Nat.mul_le_mul (cache_le rows s x j) ((cap j).trans (cache_le rows sj y j))).trans_eq
           (pow_two _).symm
       _ = ((z+1)^2+(z+1))*(totalWidth rows*(z+1)^2)^2 := by simp [Bins,pow_two]
       _ ≤ (2*(z+1)^2)*(totalWidth rows*(z+1)^2)^2 := by
         gcongr; nlinarith
       _ = _ := by ring

end Cube.MeanChoice

end BorderVNP
end Computability
end OAI
end
