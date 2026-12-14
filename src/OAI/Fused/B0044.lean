-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Lagrange
import OAI.LinearAlgebra.SpectralBooks.Crossing
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Convex.Hull
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Tactic
import Mathlib.Algebra.Group.Action.Pretransitive
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic

-- SOURCE OAI.LinearAlgebra.SpectralBooks.CrossingTensor
section
/-!
# The crossing tensor on the signed coordinate axes

A coordinate at either end of a diameter is an `m`-bit string. The tensor
`C_{D,m}` tests equality on each of the `D` diameters independently. Its
single coordinate at the center represents the trivial leg.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Crossing

open scoped BigOperators

abbrev BitString (m : ℕ) := Fin m → Bool

abbrev AxisStrings (D m : ℕ) := Fin D → BitString m

/-- The entry of one equality wire on its endpoint labels. -/
def equalityEntry (k : Type*) [Zero k] [One k] {m : ℕ} (x y : BitString m) : k :=
  if x = y then 1 else 0

/-- The manuscript's tensor `C_{D,m}` in terminal coordinates. -/
def crossingEntry (k : Type*) [CommSemiring k] {D m : ℕ} (_center : Unit)
    (minus plus : AxisStrings D m) : k :=
  ∏ i, equalityEntry k (minus i) (plus i)

theorem crossingEntry_eq_indicator (k : Type*) [CommSemiring k] {D m : ℕ}
    (c : Unit) (minus plus : AxisStrings D m) :
    crossingEntry k c minus plus = if minus = plus then 1 else 0 := by
  simp only [crossingEntry, equalityEntry, Fintype.prod_boole]
  by_cases h : minus = plus
  · simp [h]
  · simp [h, show ¬ ∀ i, minus i = plus i from fun H ↦ h (funext H)]

/-- Each internal wire label is summed once. Both endpoint tables on that
diameter identify this common label with the respective terminal string. -/
def directContraction (k : Type*) [CommSemiring k] {D m : ℕ} (_center : Unit)
    (minus plus : AxisStrings D m) : k :=
  ∑ wire : AxisStrings D m,
    ∏ i, equalityEntry k (minus i) (wire i) * equalityEntry k (wire i) (plus i)

theorem directContraction_eq_crossingEntry (k : Type*) [CommSemiring k] {D m : ℕ}
    (c : Unit) (minus plus : AxisStrings D m) :
    directContraction k c minus plus = crossingEntry k c minus plus := by
  unfold directContraction
  simp_rw [Finset.prod_mul_distrib]
  change (∑ wire, crossingEntry k c minus wire * crossingEntry k c wire plus) = _
  simp_rw [crossingEntry_eq_indicator, ite_mul, one_mul, zero_mul]
  simp

/-- Split each width-`mj` terminal into the strings carried by the `j`
copies of a width-`m` crossing, with a fixed order on the bit coordinates. -/
def stringBlock {D m j : ℕ} (x : AxisStrings D (m * j)) (a : Fin j) : AxisStrings D m :=
  fun i t ↦ x i (finProdFinEquiv (t, a))

/-- Under the bit-coordinate identification, `C_{D,mj} = C_{D,m}^{⊗j}`. -/
theorem crossingEntry_tensorPower (k : Type*) [CommSemiring k] {D m j : ℕ} (c : Unit)
    (minus plus : AxisStrings D (m * j)) :
    crossingEntry k c minus plus =
      ∏ a : Fin j, crossingEntry k c (stringBlock minus a) (stringBlock plus a) := by
  have h : (∀ a : Fin j, stringBlock minus a = stringBlock plus a) ↔ minus = plus := by
    constructor
    · intro hb
      funext i u
      obtain ⟨⟨t, a⟩, rfl⟩ := finProdFinEquiv.surjective u
      exact congrFun (congrFun (hb a) i) t
    · rintro rfl a
      rfl
  simp_rw [crossingEntry_eq_indicator]
  rw [Fintype.prod_boole]
  by_cases he : minus = plus
  · simp [he]
  · simp [he, h]

/-- The widths times the Euclidean lengths of the `D` direct wires, summed
with the actual marked points as their endpoints. -/
noncomputable def directWireCost (D m : ℕ) : ℝ :=
  ∑ i : Fin D, (m : ℝ) * dist (EuclideanSpace.single i (-1 : ℝ)) (EuclideanSpace.single i 1)

theorem directWireCost_eq (D m : ℕ) : directWireCost D m = 2 * D * m := by
  simp [directWireCost, Real.dist_eq]
  ring

end Crossing

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.AxisSites
section
/-! # The center, signed unit vectors, and unordered pairs of sites in the crossing -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Crossing

noncomputable section

/-- The center and the signed coordinate axes. -/
abbrev AxisSite (D : ℕ) := Option (Fin D × Bool)

/-- The placements of the marked sites in the unit ball. -/
def axisPoint {D : ℕ} : AxisSite D → EuclideanSpace ℝ (Fin D)
  | none => 0
  | some (i, b) => EuclideanSpace.single i (if b then 1 else -1)

theorem axisPoint_in_ball {D : ℕ} (i : AxisSite D) :
    axisPoint i ∈ Metric.closedBall 0 1 := by
  rcases i with _ | ⟨i, b⟩
  · simp [axisPoint]
  · cases b <;> simp [axisPoint, Metric.mem_closedBall]

theorem axisPoint_injective (D : ℕ) : Function.Injective (axisPoint (D := D)) := by
  intro p q h
  rcases p with _ | ⟨i, a⟩ <;> rcases q with _ | ⟨j, b⟩
  · rfl
  · have hnorm := congrArg norm h
    cases b <;> norm_num [axisPoint] at hnorm
  · have hnorm := congrArg norm h
    cases a <;> norm_num [axisPoint] at hnorm
  · have hi := congrArg (fun v : EuclideanSpace ℝ (Fin D) => v i) h
    by_cases hij : i = j
    · subst j
      cases a <;> cases b <;> first | rfl | norm_num [axisPoint, EuclideanSpace.single, PiLp.single_apply] at hi
    · cases a <;> cases b <;> norm_num [axisPoint, EuclideanSpace.single, PiLp.single_apply, hij] at hi

/-- The unordered pairs of distinct sites in the proof of the alternative. -/
abbrev AxisPair (D : ℕ) := {e : Sym2 (AxisSite D) // ¬e.IsDiag}

theorem card_axisPair (D : ℕ) : Fintype.card (AxisPair D) = (2 * D + 1).choose 2 := by
  rw [Sym2.card_subtype_not_diag]
  simp [AxisSite, mul_comm]

theorem endpoints_ne {D : ℕ} (e : AxisPair D) : e.val.out.1 ≠ e.val.out.2 := by
  intro h
  apply e.prop
  have he : Sym2.mk e.val.out.1 e.val.out.2 = e.val := by
    rw [Sym2.mk, Prod.mk.eta, e.val.out_eq]
  rw [← he, Sym2.mk_isDiag_iff]
  exact h

def axisLength {D : ℕ} (e : AxisPair D) : ℝ :=
  dist (axisPoint e.val.out.1) (axisPoint e.val.out.2)

theorem axisLength_pos {D : ℕ} (e : AxisPair D) : 0 < axisLength e :=
  dist_pos.mpr fun h => endpoints_ne e (axisPoint_injective D h)

end
end Crossing

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ChordGraph.ChordGeometry
section
/-! # Uncrossing chords of a polygon

For four cyclically ordered vertices, each adjacent matching preserves all
incident widths. Replacing the crossing by either adjacent matching strictly
decreases the sum of the chord potentials, weighted by their bit widths.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace ChordGraph

noncomputable section

/-- A chord is named in increasing order of its two vertices. -/
abbrev Chord (k : ℕ) := {p : Fin k × Fin k // p.1 < p.2}

/-- A width of zero indicates the absence of the chord. -/
abbrev Widths (k : ℕ) := Chord k →₀ ℕ

variable {k : ℕ}

def edge (i j : Fin k) (h : i < j) : Chord k := ⟨(i, j), h⟩

def unitChord (e : Chord k) : Widths k := Finsupp.single e 1

private def weightedSum (weight : Chord k → ℕ) : Widths k →+ ℕ :=
  Finsupp.liftAddHom fun e =>
    { toFun := fun w => weight e * w
      map_zero' := Nat.mul_zero _
      map_add' := Nat.mul_add _ }

private theorem weightedSum_apply (weight : Chord k → ℕ) (g : Widths k) :
    weightedSum weight g = ∑ e ∈ g.support, weight e * g e := rfl

@[simp] private theorem weightedSum_single (weight : Chord k → ℕ) (e : Chord k) (w : ℕ) :
    weightedSum weight (Finsupp.single e w) = weight e * w := by
  simp [weightedSum]

/-- The number of bit wires, counted with multiplicity. -/
def total : Widths k →+ ℕ := weightedSum (fun _ => 1)

/-- Incident width at a vertex, counting each endpoint of each chord. -/
def load (i : Fin k) : Widths k →+ ℕ :=
  weightedSum fun e => (if i = e.1.1 then 1 else 0) + (if i = e.1.2 then 1 else 0)

/-- The product of the two cyclic arc lengths between the endpoints. -/
def chordPotential (e : Chord k) : ℕ :=
  let s := e.1.2.val - e.1.1.val
  s * (k - s)

/-- The sum of the potentials of all bit wires. -/
def potential : Widths k →+ ℕ := weightedSum chordPotential

@[simp] theorem total_single (e : Chord k) (w : ℕ) :
    total (Finsupp.single e w) = w := by simp [total]

@[simp] theorem load_single (i : Fin k) (e : Chord k) (w : ℕ) :
    load i (Finsupp.single e w) =
      ((if i = e.1.1 then 1 else 0) + (if i = e.1.2 then 1 else 0)) * w := by simp [load]

@[simp] theorem potential_single (e : Chord k) (w : ℕ) :
    potential (Finsupp.single e w) = chordPotential e * w := by simp [potential]

theorem potential_le_total (g : Widths k) : potential g ≤ k * k * total g := by
  classical
  simp only [total, potential, weightedSum_apply, one_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => Nat.mul_le_mul_right _ ?_
  exact Nat.mul_le_mul (le_trans (Nat.sub_le _ _) e.1.2.isLt.le) (Nat.sub_le _ _)

variable {a b c d : Fin k}

def crossing (hab : a < b) (hbc : b < c) (hcd : c < d) : Widths k :=
  unitChord (edge a c (hab.trans hbc)) + unitChord (edge b d (hbc.trans hcd))

def parallel (hab : a < b) (_hbc : b < c) (hcd : c < d) : Widths k :=
  unitChord (edge a b hab) + unitChord (edge c d hcd)

def nested (hab : a < b) (hbc : b < c) (hcd : c < d) : Widths k :=
  unitChord (edge a d (hab.trans (hbc.trans hcd))) + unitChord (edge b c hbc)

variable (hab : a < b) (hbc : b < c) (hcd : c < d)

@[simp] theorem total_crossing : total (crossing hab hbc hcd) = 2 := by
  simp [crossing, unitChord]

@[simp] theorem total_parallel : total (parallel hab hbc hcd) = 2 := by
  simp [parallel, unitChord]

@[simp] theorem total_nested : total (nested hab hbc hcd) = 2 := by
  simp [nested, unitChord]

theorem load_parallel_eq_crossing (i : Fin k) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    load i (parallel hab hbc hcd) = load i (crossing hab hbc hcd) := by
  simp only [parallel, crossing, unitChord, map_add, load_single, edge, mul_one]
  ac_rfl

theorem load_nested_eq_crossing (i : Fin k) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    load i (nested hab hbc hcd) = load i (crossing hab hbc hcd) := by
  simp only [nested, crossing, unitChord, map_add, load_single, edge, mul_one]
  ac_rfl

/-- Both potential differences, in terms of the four cyclic gaps. -/
theorem potential_uncrossing_gaps :
    potential (crossing hab hbc hcd) = potential (parallel hab hbc hcd) +
      2 * (c.val - b.val) * (k - (d.val - a.val)) ∧
    potential (crossing hab hbc hcd) = potential (nested hab hbc hcd) +
      2 * (b.val - a.val) * (d.val - c.val) := by
  let x := b.val - a.val
  let y := c.val - b.val
  let z := d.val - c.val
  let t := k - (d.val - a.val)
  have hab' := show a.val < b.val from hab
  have hbc' := show b.val < c.val from hbc
  have hcd' := show c.val < d.val from hcd
  have hdk := d.isLt
  simp only [crossing, parallel, nested, map_add, unitChord, potential_single, mul_one,
    chordPotential, edge]
  rw [show c.val - a.val = x + y by dsimp [x, y]; omega,
      show d.val - b.val = y + z by dsimp [y, z]; omega,
      show k - (x + y) = z + t by dsimp [x, y, z, t]; omega,
      show k - (y + z) = t + x by dsimp [x, y, z, t]; omega,
      show k - (b.val - a.val) = y + z + t by dsimp [y, z, t]; omega,
      show k - (d.val - c.val) = t + x + y by dsimp [t, x, y]; omega,
      show k - (c.val - b.val) = z + t + x by dsimp [z, t, x]; omega]
  change (x + y) * (z + t) + (y + z) * (t + x) =
      x * (y + z + t) + z * (t + x + y) + 2 * y * t ∧
    (x + y) * (z + t) + (y + z) * (t + x) =
      (d.val - a.val) * t + y * (z + t + x) + 2 * x * z
  rw [show d.val - a.val = x + y + z by dsimp [x, y, z]; omega]
  constructor <;> ring

theorem potential_parallel_lt_crossing :
    potential (parallel hab hbc hcd) < potential (crossing hab hbc hcd) := by
  rw [(potential_uncrossing_gaps hab hbc hcd).1]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos
    (Nat.mul_pos (by decide) (Nat.sub_pos_of_lt (show b.val < c.val from hbc)))
    (Nat.sub_pos_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) d.isLt)))

theorem potential_nested_lt_crossing :
    potential (nested hab hbc hcd) < potential (crossing hab hbc hcd) := by
  rw [(potential_uncrossing_gaps hab hbc hcd).2]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos
    (Nat.mul_pos (by decide) (Nat.sub_pos_of_lt (show a.val < b.val from hab)))
    (Nat.sub_pos_of_lt (show c.val < d.val from hcd)))

end
end ChordGraph

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ChordGraph.ChordPeeling
section
/-! # Removing crossing bundles

In the uncrossing induction a large crossing supplies a common number of bits
on each of its two diagonals. If no such crossing exists, discarding bundles
below the threshold leaves a noncrossing graph.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace ChordGraph

variable {k : ℕ}

/-- No two diagonals with alternating endpoints both carry positive width. -/
def Noncrossing (g : Widths k) : Prop :=
  ∀ {a b c d : Fin k} (hab : a < b) (hbc : b < c) (hcd : c < d),
    g (edge a c (hab.trans hbc)) = 0 ∨ g (edge b d (hbc.trans hcd)) = 0

theorem card_chord (k : ℕ) : Fintype.card (Chord k) = k.choose 2 := by
  rw [Fintype.card_subtype]
  simpa using Fintype.card_product_filter_lt (α := Fin k)

theorem total_eq_sum (g : Widths k) : total g = ∑ e, g e := by
  conv_lhs => rw [← Finsupp.univ_sum_single g]
  simp only [map_sum, total_single]

/-- Split off the light bundles when the heavy ones do not cross. -/
theorem split_of_no_large_crossing (g : Widths k) (N : ℕ)
    (h : ∀ {a b c d : Fin k} (hab : a < b) (hbc : b < c) (hcd : c < d),
      ¬ (N ≤ g (edge a c (hab.trans hbc)) ∧ N ≤ g (edge b d (hbc.trans hcd)))) :
    ∃ s b : Widths k, g = s + b ∧ total s ≤ Fintype.card (Chord k) * N ∧
      Noncrossing b ∧ ∀ i, load i b ≤ load i g := by
  classical
  let s := g.filter (fun e => g e < N)
  let b := g.filter (fun e => ¬ g e < N)
  have hsum : g = s + b := (Finsupp.filter_add_filter_not g _).symm
  refine ⟨s, b, hsum, ?_, ?_, ?_⟩
  · rw [total_eq_sum]
    calc
      ∑ e, s e ≤ ∑ _e : Chord k, N := Finset.sum_le_sum fun e _ => by
        simp only [s, Finsupp.filter_apply]
        split <;> omega
      _ = _ := by simp
  · intro a b' c d hab hbc hcd
    by_cases hac : g (edge a c (hab.trans hbc)) < N
    · exact Or.inl (by simp [b, hac])
    · have hbd : g (edge b' d (hbc.trans hcd)) < N :=
        lt_of_not_ge fun hbd => h hab hbc hcd ⟨Nat.le_of_not_gt hac, hbd⟩
      exact Or.inr (by simp [b, hbd])
  · intro i
    have heq := congrArg (load i) hsum
    rw [map_add] at heq
    omega

/-- Remove the same number of bits from each diagonal of a crossing. -/
theorem exists_peel_crossing (g : Widths k) {a b c d : Fin k}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (j : ℕ)
    (hac : j ≤ g (edge a c (hab.trans hbc))) (hbd : j ≤ g (edge b d (hbc.trans hcd))) :
    ∃ r : Widths k, g = r + j • crossing hab hbc hcd := by
  classical
  let ac := edge a c (hab.trans hbc)
  let bd := edge b d (hbc.trans hcd)
  have hne : ac ≠ bd := fun h => hab.ne (congrArg (fun e : Chord k => e.1.1) h)
  let removed := j • crossing hab hbc hcd
  have hle (e : Chord k) : removed e ≤ g e := by
    change (j • (unitChord ac + unitChord bd)) e ≤ g e
    by_cases hea : e = ac
    · subst e
      simpa [unitChord, Finsupp.single_apply, hne.symm] using hac
    by_cases heb : e = bd
    · subst e
      simpa [unitChord, Finsupp.single_apply, hne] using hbd
    simp [unitChord, Ne.symm hea, Ne.symm heb]
  refine ⟨Finsupp.equivFunOnFinite.symm (fun e => g e - removed e), ?_⟩
  ext e
  exact (Nat.sub_add_cancel (hle e)).symm

end ChordGraph

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.RankProfileHistogram
section
/-! # Histograms of the factor indices of a tensor power -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators

/-- Counts the positions bearing each pair of a summand index and a basis index. -/
noncomputable def rankProfileHistogram {n r : ℕ} {X : Type*}
    (s : Fin n → Fin r) (x : Fin n → X) (p : Fin r × X) : Fin (n + 1) := by
  classical
  refine ⟨(Finset.univ.filter fun k => (s k, x k) = p).card, Nat.lt_succ_of_le ?_⟩
  simpa using Finset.card_filter_le Finset.univ (fun k => (s k, x k) = p)

/-- The monomial with exponent vector given by the joint histogram. -/
def rankProfileWeight {F X : Type*} [CommMonoid F] [Fintype X] {r n : ℕ}
    (L : Fin r → X → F) (a : Fin r × X → Fin (n + 1)) : F :=
  ∏ p, L p.1 p.2 ^ (a p : ℕ)

/-- Grouping the factors in a tensor-power term by their pair of indices gives its weight. -/
theorem rankProfileWeight_histogram {F X : Type*} [CommMonoid F] [Fintype X] {r n : ℕ}
    (L : Fin r → X → F) (s : Fin n → Fin r) (x : Fin n → X) :
    rankProfileWeight L (rankProfileHistogram s x) = ∏ k, L (s k) (x k) := by
  classical
  simpa only [rankProfileWeight, rankProfileHistogram, Finset.prod_const] using
    Finset.prod_fiberwise' Finset.univ (fun k => (s k, x k)) (fun p => L p.1 p.2)

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SphereProjections
section
/-! # Determining a sphere measure from half-line projections -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory Metric Set
open scoped InnerProductSpace

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "S" => sphere (0 : E) 1

/-- The projected laws on closed negative hemispheres determine a finite sphere measure.
The opposite direction recovers the positive hemisphere. -/
theorem sphereMeasure_eq_of_negative_projection (ξ η : Measure S)
    [IsFiniteMeasure ξ] [IsFiniteMeasure η]
    (h : ∀ z : E, (ξ.restrict {x : S | ⟪(x : E), z⟫_ℝ ≤ 0}).map (fun x : S ↦ ⟪(x : E), z⟫_ℝ)
      = (η.restrict {x : S | ⟪(x : E), z⟫_ℝ ≤ 0}).map (fun x : S ↦ ⟪(x : E), z⟫_ℝ)) :
    ξ = η := by
  let p (z : E) (x : S) := ⟪(x : E), z⟫_ℝ
  have hp (z : E) : Measurable (p z) := (continuous_subtype_val.inner continuous_const).measurable
  have hneg (z : E) : (ξ.map (p z)).restrict (Iic 0) = (η.map (p z)).restrict (Iic 0) := by
    rw [Measure.restrict_map (hp z) measurableSet_Iic, Measure.restrict_map (hp z) measurableSet_Iic]
    simpa [p, preimage, Iic] using h z
  have hpos (z : E) : (ξ.map (p z)).restrict (Ici 0) = (η.map (p z)).restrict (Ici 0) := by
    have H := congrArg (Measure.map (fun t : ℝ ↦ -t)) (h (-z))
    rw [Measure.map_map measurable_neg (hp (-z)), Measure.map_map measurable_neg (hp (-z))] at H
    rw [Measure.restrict_map (hp z) measurableSet_Ici, Measure.restrict_map (hp z) measurableSet_Ici]
    simpa [p, Function.comp_def, preimage, Ici] using H
  have hproj (z : E) : ξ.map (p z) = η.map (p z) := by
    have H := Measure.restrict_union_congr.mpr ⟨hneg z, hpos z⟩
    simpa using H
  apply (MeasurableEmbedding.subtype_coe (isClosed_sphere (x := (0 : E)) (ε := 1)).measurableSet).map_injective
  apply Measure.ext_of_charFun
  funext z
  rw [charFun_map_eq_charFun_map_inner_one measurable_subtype_coe.aemeasurable,
    charFun_map_eq_charFun_map_inner_one (μ := η) measurable_subtype_coe.aemeasurable]
  exact congrArg (fun μ : Measure ℝ ↦ charFun μ 1) (hproj z)

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.IntervalMoments
section
/-! # Moment determinacy for measures concentrated on a bounded interval -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

/-- Two finite measures concentrated on a bounded interval and having equal moments
in every natural degree are equal. -/
theorem measure_eq_of_moments_of_mem_Icc {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {a b : ℝ} (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b)
    (hν : ∀ᵐ x ∂ν, x ∈ Icc a b)
    (hm : ∀ n : ℕ, (∫ x, x ^ n ∂μ) = ∫ x, x ^ n ∂ν) : μ = ν := by
  have hdom (ξ : Measure ℝ) [IsFiniteMeasure ξ] (hξ : ∀ᵐ x ∂ξ, x ∈ Icc a b) :
      integrableExpSet id ξ = univ :=
    eq_univ_of_forall fun _ ↦ integrable_exp_mul_of_mem_Icc aemeasurable_id hξ
  have hhol (ξ : Measure ℝ) [IsFiniteMeasure ξ] (hξ : ∀ᵐ x ∂ξ, x ∈ Icc a b) :
      AnalyticOnNhd ℂ (complexMGF id ξ) univ := by
    simpa [hdom ξ hξ] using (analyticOnNhd_complexMGF (X := id) (μ := ξ))
  have hder (ξ : Measure ℝ) [IsFiniteMeasure ξ] (hξ : ∀ᵐ x ∂ξ, x ∈ Icc a b) (n : ℕ) :
      iteratedDeriv n (complexMGF id ξ) 0 = ((∫ x, x ^ n ∂ξ : ℝ) : ℂ) := by
    rw [iteratedDeriv_complexMGF (by simp [hdom ξ hξ])]
    simp only [id_eq, zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_pow,
      integral_complex_ofReal]
  apply Measure.ext_of_complexMGF_id_eq
  apply (hhol μ hμ).eq_of_eventuallyEq (hhol ν hν) (z₀ := 0)
  have hμseries := ((hhol μ hμ) 0 (mem_univ _)).hasFPowerSeriesAt
  have hνseries := ((hhol ν hν) 0 (mem_univ _)).hasFPowerSeriesAt
  simp_rw [hder μ hμ, hm] at hμseries
  simp_rw [hder ν hν] at hνseries
  filter_upwards [hμseries.eventually_hasSum_sub, hνseries.eventually_hasSum_sub] with z hz hz'
  exact hz.unique hz'

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.HemisphereMoments
section
/-! # Recovery of a sphere measure from even moments on hemispheres

On the negative hemisphere for a given projection, the squared projection determines
the projection by the negative square root. Its law is compactly supported, so
its moments determine its law. The scalar projections then determine the measure.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open MeasureTheory Set
open scoped RealInnerProductSpace

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem negativeProjection_eq_of_even_moments
    (ξ η : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure ξ] [IsFiniteMeasure η] (z : E)
    (hmom : ∀ j : ℕ,
      (∫ x in {x : Metric.sphere (0 : E) 1 | ⟪(x : E), z⟫ ≤ 0}, ⟪(x : E), z⟫ ^ (2 * j) ∂ξ) =
      ∫ x in {x : Metric.sphere (0 : E) 1 | ⟪(x : E), z⟫ ≤ 0}, ⟪(x : E), z⟫ ^ (2 * j) ∂η) :
    (ξ.restrict {x : Metric.sphere (0 : E) 1 | ⟪(x : E), z⟫ ≤ 0}).map (fun x : Metric.sphere (0 : E) 1 ↦ ⟪(x : E), z⟫) =
    (η.restrict {x : Metric.sphere (0 : E) 1 | ⟪(x : E), z⟫ ≤ 0}).map (fun x : Metric.sphere (0 : E) 1 ↦ ⟪(x : E), z⟫) := by
  let p (x : Metric.sphere (0 : E) 1) := ⟪(x : E), z⟫
  let H := {x | p x ≤ 0}
  let q := fun x ↦ p x ^ 2
  have hp : Measurable p := by dsimp [p]; fun_prop
  have hH : MeasurableSet H := measurableSet_le hp measurable_const
  have hq : Measurable q := hp.pow_const 2
  have hbound (μ : Measure (Metric.sphere (0 : E) 1)) :
      ∀ᵐ s ∂μ.map q, s ∈ Icc 0 (‖z‖ ^ 2) := by
    apply (ae_map_iff hq.aemeasurable measurableSet_Icc).2
    refine ae_of_all _ fun x ↦ ⟨sq_nonneg _, ?_⟩
    have hpx : |p x| ≤ ‖z‖ := by simpa [p] using abs_real_inner_le_norm (x : E) z
    simpa only [q, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hpx 2
  have heq : (ξ.restrict H).map q = (η.restrict H).map q := by
    apply measure_eq_of_moments_of_mem_Icc (hbound _) (hbound _)
    intro j
    rw [integral_map hq.aemeasurable (by fun_prop), integral_map hq.aemeasurable (by fun_prop)]
    simpa only [q, p, H, ← pow_mul] using hmom j
  have hrecover (μ : Measure (Metric.sphere (0 : E) 1)) :
      ((μ.restrict H).map q).map (fun t : ℝ ↦ - Real.sqrt t) = (μ.restrict H).map p := by
    rw [Measure.map_map (by fun_prop) hq]
    refine Measure.map_congr ((ae_restrict_mem hH).mono fun x hx ↦ ?_)
    change -Real.sqrt (p x ^ 2) = p x
    rw [Real.sqrt_sq_eq_abs, abs_of_nonpos hx, neg_neg]
  exact (hrecover ξ).symm.trans ((congrArg (Measure.map (fun t : ℝ ↦ -Real.sqrt t)) heq).trans
    (hrecover η))

/-- Even projection moments on all closed hemispheres determine a finite measure
on the sphere. -/
theorem sphereMeasure_eq_of_hemisphere_even_moments [FiniteDimensional ℝ E]
    (ξ η : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure ξ] [IsFiniteMeasure η]
    (hmom : ∀ (z v : E) (j : ℕ),
      (∫ x in {x : Metric.sphere (0 : E) 1 | ⟪(x : E), v⟫ ≤ 0}, ⟪(x : E), z⟫ ^ (2 * j) ∂ξ) =
      ∫ x in {x : Metric.sphere (0 : E) 1 | ⟪(x : E), v⟫ ≤ 0}, ⟪(x : E), z⟫ ^ (2 * j) ∂η) :
    ξ = η := by
  apply sphereMeasure_eq_of_negative_projection
  intro z
  exact negativeProjection_eq_of_even_moments ξ η z (hmom z z)

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.InterpolationSupport
section
/-!
# Integer support of the coefficient extraction

For the proof of intersecting submodularity, `k` indexes the sites of the
intersection other than its first site. At the first site the labels are `h`
and `a`, the other labels are `v`, and the newly adjoined site has label `g`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

variable {q k : ℕ}

/-- Exponent of the product of the local monomials. -/
def supportExponent (h g a : Fin q) (v : Fin k → Fin q) : ℕ :=
  (q - 1 - h.val + k * a.val) + (∑ j, (q - 1 - (v j).val)) + g.val

private theorem complement_sum_add (v : Fin k → Fin q) :
    (∑ j, (q - 1 - (v j).val)) + (∑ j, (v j).val) = k * (q - 1) := by
  rw [← Finset.sum_add_distrib]
  have h (j : Fin k) : q - 1 - (v j).val + (v j).val = q - 1 := by
    have := (v j).isLt
    omega
  simp [h]

/-- Extracting the coefficient at degree `(k + 1) * (q - 1)` selects the
specified integer equation independently of the characteristic of the field. -/
theorem supportExponent_eq_iff (h g a : Fin q) (v : Fin k → Fin q) :
    supportExponent h g a v = (k + 1) * (q - 1) ↔
      (g.val : ℤ) = h.val + (∑ j, ((v j).val : ℤ)) - (k : ℤ) * a.val := by
  rw [eq_sub_iff_add_eq]
  have heq : ((g.val + k * a.val : ℕ) : ℤ) = (g.val : ℤ) + (k : ℤ) * a.val := by
    norm_cast
  have hsum : ((h.val + ∑ j, (v j).val : ℕ) : ℤ) = (h.val : ℤ) + ∑ j, ((v j).val : ℤ) := by
    norm_cast
  rw [← heq, ← hsum, Nat.cast_inj]
  have hcomp := complement_sum_add v
  have hh := h.isLt
  simp only [supportExponent, Nat.add_mul, Nat.one_mul]
  omega

/-- The degree bound gives `2 * (k + 1) * (q - 1) + 1` evaluation points. -/
theorem supportExponent_le (h g a : Fin q) (v : Fin k → Fin q) :
    supportExponent h g a v ≤ 2 * (k + 1) * (q - 1) := by
  have ha : a.val ≤ q - 1 := by have := a.isLt; omega
  have hg : g.val ≤ q - 1 := by have := g.isLt; omega
  have hmul := Nat.mul_le_mul_left k ha
  have hcomp := complement_sum_add v
  rw [supportExponent, Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
  omega

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Interpolation
section
/-!
# Interpolation for the common-label restriction

The coefficient of a prescribed monomial of degree at most `D` is a linear
combination of evaluations at `D + 1` distinct field elements. Applying this
to the monomial obtained by multiplying the local label weights gives a
restriction from a diagonal of dimension `2r(q-1)+1`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators
open Polynomial

section

/-- The weights are independent of the monomial being tested. This allows a
single shared diagonal label to select the evaluation at all sites. -/
theorem exists_monomial_coefficient_weights (F : Type*) [Field F] [Infinite F] (D d : ℕ) :
    ∃ x : Fin (D + 1) ↪ F, ∃ w : Fin (D + 1) → F, ∀ e ≤ D,
      ∑ i, w i * x i ^ e = if e = d then 1 else 0 := by
  classical
  let x : Fin (D + 1) ↪ F := Fin.valEmbedding.trans (Infinite.natEmbedding F)
  refine ⟨x, fun i ↦ (Lagrange.basis Finset.univ x i).coeff d, ?_⟩
  intro e he
  have hdeg : (X ^ e : F[X]).degree < (Finset.univ : Finset (Fin (D + 1))).card := by
    rw [degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le he
  have h := congrArg (fun f : F[X] ↦ f.coeff d) (Lagrange.eq_interpolate x.injective.injOn hdeg)
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul, eval_pow, eval_X,
    coeff_X_pow] at h
  simpa only [mul_comm, eq_comm] using h.symm

/-- The shared evaluation label implements the equation from the proof of
intersecting submodularity. The three factors on the left are respectively
local to the first site, the other `k` sites of the intersection, and the
new site. The equation on the right is an equality of integers in every
field characteristic. -/
theorem exists_equation_restriction (F : Type*) [Field F] [Infinite F] (q k : ℕ) :
    ∃ x : Fin (2 * (k + 1) * (q - 1) + 1) ↪ F,
      ∃ w : Fin (2 * (k + 1) * (q - 1) + 1) → F,
        ∀ (h g a : Fin q) (v : Fin k → Fin q),
          ∑ l, (w l * x l ^ (q - 1 - h.val + k * a.val)) *
              (∏ j, x l ^ (q - 1 - (v j).val)) * x l ^ g.val =
            if (g.val : ℤ) = h.val + (∑ j, ((v j).val : ℤ)) - (k : ℤ) * a.val then 1 else 0 := by
  obtain ⟨x, w, hw⟩ := exists_monomial_coefficient_weights F (2 * (k + 1) * (q - 1))
    ((k + 1) * (q - 1))
  refine ⟨x, w, fun h g a v ↦ ?_⟩
  simp only [← supportExponent_eq_iff h g a v]
  rw [← hw _ (supportExponent_le h g a v)]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.prod_pow_eq_pow_sum]
  simp only [supportExponent, pow_add, mul_assoc]

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SourceRestrictions
section
/-! # Local coefficient maps for the common-label restriction

The diagonal on the original sites supplies `h`. Of these sites, `k + 1`
also receive a leg of an auxiliary diagonal, and `m` sites carry only `h`.
The final leg of the auxiliary diagonal supplies the new site with `g`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- One coordinate in the output format for the common-label construction. -/
structure IncrementCoordinate (q k m : ℕ) where
  h : Fin q
  a : Fin q
  g : Fin q
  hOther : Fin k → Fin q
  v : Fin k → Fin q
  hExtra : Fin m → Fin q

/-- Every copy of the original diagonal label agrees with the first site's copy. -/
def IncrementCoordinate.shared {q k m : ℕ} (c : IncrementCoordinate q k m) : Prop :=
  (∀ j, c.hOther j = c.h) ∧ (∀ j, c.hExtra j = c.h)

instance {q k m : ℕ} (c : IncrementCoordinate q k m) : Decidable c.shared := by
  unfold IncrementCoordinate.shared
  infer_instance

/-- Tensors obtained by choosing local coefficient maps on the legs of the
auxiliary diagonal and retaining the original common label at every old site. -/
def commonLabelRestrictions (F : Type*) [Field F] (q k m L : ℕ) :
    Set (IncrementCoordinate q k m → F) :=
  {T | ∃ (U : Fin q → Fin q → Fin L → F) (V : Fin k → Fin q → Fin q → Fin L → F)
      (Z : Fin q → Fin L → F), ∀ c, T c =
        if c.shared then ∑ l, U c.h c.a l * (∏ j, V j (c.hOther j) (c.v j) l) * Z c.g l
        else 0}

/-- Scaling each output basis by its local factors amounts to scaling the
rows of the corresponding local coefficient maps. -/
theorem localScaling_preserves_commonLabelRestrictions {F : Type*} [Field F] (q k m L : ℕ)
    (u : Fin q → Fin q → F) (b : Fin k → Fin q → Fin q → F) (z : Fin q → F) :
    Set.MapsTo (fun T c ↦ (u c.h c.a * (∏ j, b j (c.hOther j) (c.v j)) * z c.g) * T c)
      (commonLabelRestrictions F q k m L) (commonLabelRestrictions F q k m L) := by
  rintro T ⟨U, V, Z, hT⟩
  refine ⟨fun h a l ↦ u h a * U h a l, fun j h v l ↦ b j h v * V j h v l,
    fun g l ↦ z g * Z g l, fun c ↦ ?_⟩
  simp only [hT c]
  by_cases hc : c.shared
  · simp only [hc, ite_true, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.prod_mul_distrib]
    ac_rfl
  · simp [hc]

/-- The interpolation construction is a restriction by local maps at all
sites, with the same one of `2 * (k + 1) * (q - 1) + 1` evaluation labels. -/
theorem commonLabelEquation_mem_restrictions (F : Type*) [Field F] [Infinite F] (q k m : ℕ) :
    (fun c : IncrementCoordinate q k m ↦
      if c.shared ∧ (c.g.val : ℤ) = c.h.val + (∑ j, ((c.v j).val : ℤ)) - (k : ℤ) * c.a.val
      then 1 else 0) ∈ commonLabelRestrictions F q k m (2 * (k + 1) * (q - 1) + 1) := by
  obtain ⟨x, w, h⟩ := exists_equation_restriction F q k
  refine ⟨fun h a l ↦ w l * x l ^ (q - 1 - h.val + k * a.val),
    fun _ _ v l ↦ x l ^ (q - 1 - v.val), fun g l ↦ x l ^ g.val, fun c ↦ ?_⟩
  by_cases hc : c.shared
  · simpa only [hc, true_and, ite_true] using (h c.h c.g c.a c.v).symm
  · simp [hc]

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.IncrementFormat
section
/-! # Site coordinates for the one-site increment

The first summand of `IncrementSite` indexes the intersection `I`. The second
indexes the added site (`none`) and the sites of `A ∖ I` (`some j`).
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- Sites used to append a common label. -/
abbrev IncrementSite (k m : ℕ) := Fin (k + 1) ⊕ Option (Fin m)

/-- Basis indices for the tensor product of the supplied diagonals. -/
def incrementOldInput (q k m L : ℕ) : IncrementSite k m → Type
  | .inl _ => Fin q × Fin L
  | .inr none => Fin L
  | .inr (some _) => Fin q

/-- Basis indices after appending a second label on the intersection. -/
def incrementSiteOutput (q k m : ℕ) : IncrementSite k m → Type
  | .inl _ => Fin q × Fin q
  | .inr _ => Fin q

instance (q k m L : ℕ) (i : IncrementSite k m) : Fintype (incrementOldInput q k m L i) :=
  match i with
  | .inl _ => inferInstanceAs (Fintype (Fin q × Fin L))
  | .inr none => inferInstanceAs (Fintype (Fin L))
  | .inr (some _) => inferInstanceAs (Fintype (Fin q))

instance (q k m : ℕ) (i : IncrementSite k m) : Fintype (incrementSiteOutput q k m i) :=
  match i with
  | .inl _ => inferInstanceAs (Fintype (Fin q × Fin q))
  | .inr _ => inferInstanceAs (Fintype (Fin q))

/-- Grouping the individual output site indices into the label record used in
coefficient extraction and the two diagonal specializations. -/
def incrementOutputCoordinate (q k m : ℕ) :
    (∀ i, incrementSiteOutput q k m i) ≃ IncrementCoordinate q k m where
  toFun x := {
    h := (x (.inl 0)).1
    a := (x (.inl 0)).2
    g := x (.inr none)
    hOther := fun j ↦ (x (.inl j.succ)).1
    v := fun j ↦ (x (.inl j.succ)).2
    hExtra := fun j ↦ x (.inr (some j)) }
  invFun c := fun i ↦ match i with
    | .inl j => Fin.cases (c.h, c.a) (fun t ↦ (c.hOther t, c.v t)) j
    | .inr none => c.g
    | .inr (some j) => c.hExtra j
  left_inv x := by
    funext i
    rcases i with j | j
    · refine Fin.cases ?_ (fun t ↦ ?_) j <;> rfl
    · cases j <;> rfl
  right_inv c := by rfl

/-- The first diagonal has label `s.1` at every site and the second has
label `s.2` at each site of the intersection. -/
def incrementTargetBasis (q k m : ℕ) (s : Fin q × Fin q) : ∀ i, incrementSiteOutput q k m i
  | .inl _ => s
  | .inr _ => s.1

/-- A coordinate of the tensor product of the two target diagonals survives
exactly when both labels are shared on their respective sets of sites. -/
theorem incrementTargetBasis_apply (F : Type*) [Field F] (q k m : ℕ)
    (x : ∀ i, incrementSiteOutput q k m i) :
    Crossing.basisTensor (F := F) (incrementTargetBasis q k m) x =
      let c := incrementOutputCoordinate q k m x
      if c.shared ∧ c.g = c.h ∧ (∀ j, c.v j = c.a) then 1 else 0 := by
  classical
  let c := incrementOutputCoordinate q k m x
  have match_iff (s : Fin q × Fin q) : x = incrementTargetBasis q k m s ↔
      (c.shared ∧ c.g = c.h ∧ ∀ j, c.v j = c.a) ∧ s = (c.h, c.a) := by
    constructor
    · intro heq
      subst x
      exact ⟨⟨⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, rfl, fun _ ↦ rfl⟩, rfl⟩
    · rintro ⟨⟨hshare, hg, hv⟩, rfl⟩
      funext i
      rcases i with j | j
      · refine Fin.cases ?_ (fun t ↦ ?_) j
        · rfl
        · exact Prod.ext (hshare.1 t) (hv t)
      · cases j with
        | none => exact hg
        | some j => exact hshare.2 j
  unfold Crossing.basisTensor
  simp_rw [match_iff]
  by_cases hc : c.shared ∧ c.g = c.h ∧ ∀ j, c.v j = c.a <;> simp [hc, c] at *

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.FactorialEstimate
section
/-! # Size of a balanced word class

For words on `R` letters with each letter occurring `k` times, the multinomial
identity controls the loss from `R * k * log₂ R` by an explicit logarithmic
error. This gives the word-count estimate in the permutation stretch lemma.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Real Filter
open scoped Topology

private theorem log_factorial_upper {n : ℕ} (hn : 0 < n) :
    log n.factorial ≤ n * log n - n + 1 + log n / 2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := Stirling.log_stirlingSeq'_antitone (Nat.zero_le j)
  change log (Stirling.stirlingSeq (j+1)) ≤ log (Stirling.stirlingSeq 1) at h
  rw [Stirling.log_stirlingSeq_formula, Stirling.stirlingSeq_one,
      log_div (exp_pos 1).ne' (by positivity), log_exp, log_sqrt (by norm_num)] at h
  rw [log_div (by positivity) (exp_pos 1).ne', log_exp, log_mul (by norm_num) (by positivity)] at h
  linarith

/-- A balanced multinomial coefficient has at most a logarithmic loss in its
base-two logarithm compared with the number of all words. -/
theorem balanced_logb_lower {R k N : ℕ} (hR : 0 < R) (hk : 0 < k)
    (hN : N * k.factorial ^ R = (R * k).factorial) :
    (R : ℝ) * k * logb 2 R - R * (1 / log 2 + logb 2 k / 2) ≤ logb 2 N := by
  have hNpos : 0 < N := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hN
    exact Nat.factorial_ne_zero _ hN.symm
  have hreal : (N : ℝ) * (k.factorial : ℝ) ^ R = ((R*k).factorial : ℝ) := by
    exact_mod_cast hN
  have hlog := congrArg log hreal
  rw [log_mul (by positivity) (by positivity), log_pow] at hlog
  have lo := Stirling.le_log_factorial_stirling (Nat.mul_pos hR hk).ne'
  have hmk : 0 ≤ log ((R*k : ℕ) : ℝ) := log_nonneg (by exact_mod_cast Nat.mul_pos hR hk)
  have hpi : 0 ≤ log (2 * π) := log_nonneg (by linarith [Real.two_le_pi])
  have a : ((R*k : ℕ) : ℝ) * log ((R*k : ℕ) : ℝ) - ((R*k : ℕ) : ℝ) ≤
      log (N : ℝ) + (R : ℝ) * log (k.factorial : ℝ) := by linarith
  have b := mul_le_mul_of_nonneg_left (log_factorial_upper hk) (Nat.cast_nonneg (α := ℝ) R)
  push_cast at a
  rw [log_mul (by positivity) (by positivity)] at a
  have hass : (R : ℝ) * k * log R - R * (1 + log k / 2) ≤ log N := by linarith
  simpa only [logb, sub_div, mul_div_assoc, add_div, div_right_comm (log k) 2 (log 2)]
    using div_le_div_of_nonneg_right hass (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))

/-- The exponential growth rate of the number of balanced words, normalized
by word length along multiples of the alphabet size. -/
theorem tendsto_balanced_logb_div_length {R : ℕ} (hR : 0 < R) (N : ℕ → ℕ)
    (hfactorial : ∀ k, 0 < k → N k * k.factorial ^ R = (R * k).factorial)
    (hcard : ∀ k, 0 < k → N k ≤ R ^ (R * k)) :
    Tendsto (fun k : ℕ ↦ logb 2 (N k) / ((R : ℝ) * k)) atTop (𝓝 (logb 2 R)) := by
  have hlog : Tendsto (fun k : ℕ ↦ logb 2 k / k) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have herr : Tendsto (fun k : ℕ ↦ (1 / log 2) / k + (logb 2 k / k) / 2) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (1 / log 2)).add (hlog.div_const 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun k : ℕ ↦
      logb 2 R - ((1 / log 2) / k + (logb 2 k / k) / 2)) ?_ tendsto_const_nhds ?_ ?_
  · simpa using tendsto_const_nhds.sub herr
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have h := balanced_logb_lower hR hk (hfactorial k hk)
    apply (le_div_iff₀ (by positivity)).mpr
    convert h using 1
    field_simp
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have hN : 0 < N k := by
      have h := hfactorial k hk
      exact Nat.pos_of_mul_pos_right (h ▸ Nat.factorial_pos _)
    have hc : (N k : ℝ) ≤ (R : ℝ) ^ (R * k) := by exact_mod_cast hcard k hk
    have h := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hN) hc
    rw [logb_pow, Nat.cast_mul] at h
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlacementConvexity
section
/-! # Consequences of convexity of placed diagonal prices

A finite list of synchronized straight-line interpolations is recorded by its
finite set of endpoint pairs. Duplicates at an occupied site have no effect
on the diagonal price. In a homogeneous flat, the midpoint inequality for
all pairs of vertices implies subadditivity for Minkowski addition.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Pointwise

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- Joint convexity of diagonal prices along synchronized straight lines. -/
def JointlyConvexPrice (δ : Finset E → ℝ) : Prop :=
  ∀ (P : Finset (E × E)), P.Nonempty → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    δ (P.image fun p ↦ a • p.1 + b • p.2) ≤
      a * δ (P.image Prod.fst) + b * δ (P.image Prod.snd)

/-- On a homogeneous flat, interpolating a list indexed by the full product of
two vertex sets gives the subadditive inequality for their Minkowski sum. -/
theorem price_add_le_of_jointConvex (δ : Finset E → ℝ) (hjoint : JointlyConvexPrice δ)
    (hscale : ∀ (S : Finset E), S.Nonempty → ∀ r : ℝ, 0 < r →
      δ (S.image (r • ·)) = r * δ S) (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) :
    δ (S + T) ≤ δ S + δ T := by
  let r : ℝ := 1 / 2
  have hr : 0 < r := by norm_num [r]
  have h := hjoint (S ×ˢ T) (hS.product hT) r r hr.le hr.le (by norm_num [r])
  have himage : (S ×ˢ T).image (fun p ↦ r • p.1 + r • p.2) = (S + T).image (r • ·) := by
    simp only [Finset.add_def, Finset.image_image, Function.comp_def, smul_add]
  rw [himage, hscale _ (hS.add hT) r hr, Finset.product_image_fst hT,
    Finset.product_image_snd hS] at h
  dsimp [r] at h
  linarith

omit [Module ℝ E] in
/-- Adding a singleton gives a translate, and adding its negative translates back. -/
theorem price_translate_of_add_le (δ : Finset E → ℝ)
    (hsubadd : ∀ (S T : Finset E), S.Nonempty → T.Nonempty → δ (S + T) ≤ δ S + δ T)
    (hsingle : ∀ x : E, δ {x} = 0) (S : Finset E) (hS : S.Nonempty) (v : E) :
    δ (S + {v}) = δ S := by
  apply le_antisymm
  · simpa [hsingle] using hsubadd S {v} hS (Finset.singleton_nonempty _)
  · have h := hsubadd (S + {v}) {-v} (hS.add (Finset.singleton_nonempty _))
        (Finset.singleton_nonempty _)
    simpa only [add_assoc, Finset.singleton_add_singleton, add_neg_cancel, hsingle, add_zero,
      show ({0} : Finset E) = 0 by rfl] using h

/-- Adjoining a point in the convex hull leaves a monotone, jointly convex
diagonal price unchanged. -/
theorem price_insert_of_mem_convexHull (δ : Finset E → ℝ) (hjoint : JointlyConvexPrice δ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (S : Finset E) (hS : S.Nonempty) {z : E} (hz : z ∈ convexHull ℝ (S : Set E)) :
    δ (insert z S) = δ S := by
  refine le_antisymm (?_ : z ∈ {w : E | δ (insert w S) ≤ δ S})
    (hmono hS (Finset.subset_insert _ _))
  apply convexHull_min (t := {w : E | δ (insert w S) ≤ δ S}) _ _ hz
  · intro x hx
    simp [Finset.insert_eq_of_mem hx]
  · intro x hx y hy a b ha hb hab
    let P := S.image (fun s ↦ (s, s))
    have h := hjoint (insert (x, y) P) (Finset.insert_nonempty _ _) a b ha hb hab
    have hid (s : E) : a • s + b • s = s := by rw [← add_smul, hab, one_smul]
    simp [P, Finset.image_image, Function.comp_def, hid] at h
    change δ (insert (a • x + b • y) S) ≤ δ S
    change δ (insert x S) ≤ δ S at hx
    change δ (insert y S) ≤ δ S at hy
    calc
      _ ≤ a * δ (insert x S) + b * δ (insert y S) := h
      _ ≤ a * δ S + b * δ S := add_le_add
        (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = _ := by rw [← add_mul, hab, one_mul]

/-- Adjoining a finite family of points in the convex hull preserves price. -/
theorem price_union_of_subset_convexHull (δ : Finset E → ℝ) (hjoint : JointlyConvexPrice δ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (S T : Finset E) (hS : S.Nonempty) (hT : (T : Set E) ⊆ convexHull ℝ (S : Set E)) :
    δ (S ∪ T) = δ S := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert z T hz ih =>
    have hzS := hT (Finset.mem_insert_self z T)
    have hT' := fun y (hy : y ∈ T) ↦ hT (Finset.mem_insert_of_mem hy)
    have hsub : (S : Set E) ⊆ ↑(S ∪ T) := Finset.subset_union_left
    rw [Finset.union_insert, price_insert_of_mem_convexHull δ hjoint hmono _
      (hS.mono Finset.subset_union_left) (convexHull_mono hsub hzS), ih hT']

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.WordPermutations
section
/-! # Coordinate permutations of words of fixed content

The balanced words in the permutation stretch are the special case where every
letter has the same multiplicity. The coordinate permutation carrying one word
to another is assembled from bijections between their corresponding fibers.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- Words on the alphabet `α` with positions indexed by `ι` and prescribed
multiplicity for each letter. -/
def WordsOfContent (ι α : Type*) [Fintype ι] [DecidableEq α] (counts : α → ℕ) :=
  {w : ι → α // ∀ a, Fintype.card {i : ι // w i = a} = counts a}

namespace WordsOfContent

variable {ι α : Type*} [Fintype ι] [DecidableEq α] {counts : α → ℕ}

noncomputable instance [Fintype α] : Fintype (WordsOfContent ι α counts) := by
  classical
  unfold WordsOfContent
  infer_instance

/-- Move each coordinate of a word from position `i` to position `π i`. -/
def permute (π : Equiv.Perm ι) (w : WordsOfContent ι α counts) : WordsOfContent ι α counts :=
  ⟨w.1 ∘ π.symm, fun a ↦ (Fintype.card_congr
    (Equiv.subtypeEquivOfSubtype (p := fun i ↦ w.1 i = a) π.symm)).trans (w.2 a)⟩

instance : MulAction (Equiv.Perm ι) (WordsOfContent ι α counts) where
  smul := permute
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl

@[simp] theorem smul_apply (π : Equiv.Perm ι) (w : WordsOfContent ι α counts) (i : ι) :
    (π • w).1 i = w.1 (π.symm i) := rfl

/-- A bijection of each pair of letter fibers gives a permutation of all positions. -/
instance : MulAction.IsPretransitive (Equiv.Perm ι) (WordsOfContent ι α counts) where
  exists_smul_eq v w := by
    let e (a : α) : {i : ι // w.1 i = a} ≃ {i : ι // v.1 i = a} :=
      Fintype.equivOfCardEq ((w.2 a).trans (v.2 a).symm)
    exact ⟨(Equiv.ofFiberEquiv e).symm,
      Subtype.ext (funext fun i ↦ Equiv.ofFiberEquiv_map e i)⟩

end WordsOfContent

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BalancedWords
section
/-! # Counting balanced words

Numbering the positions of each letter shows that the number of words with
constant multiplicity `k` is `(R * k)! / (k!)^R`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- Balanced words of length `R * k` on `R` letters. -/
abbrev BalancedWords (R k : ℕ) := WordsOfContent (Fin (R * k)) (Fin R) (fun _ => k)

/-- Label the positions in each fiber of a word by the second coordinate of a bijection. -/
private def labelFiber {ι α β : Type*} (w : ι → α) (e : ι ≃ α × β)
    (h : ∀ i, (e i).1 = w i) (a : α) : {i // w i = a} ≃ β where
  toFun i := (e i.1).2
  invFun b := ⟨e.symm (a, b), by rw [← h, e.apply_symm_apply]⟩
  left_inv i := by
    apply Subtype.ext
    apply e.injective
    change e (e.symm (a, (e i.1).2)) = e i.1
    rw [e.apply_symm_apply]
    exact Prod.ext ((h i.1).trans i.2).symm rfl
  right_inv b := by simp

private def joinLabels {ι α β : Type*} (w : ι → α) (label : ∀ a, {i // w i = a} ≃ β) :
    ι ≃ α × β :=
  (Equiv.sigmaFiberEquiv w).symm.trans
    ((Equiv.sigmaCongrRight label).trans (Equiv.sigmaEquivProd _ _))

private def firstWord {R k : ℕ} (e : Fin (R * k) ≃ Fin R × Fin k) :
    BalancedWords R k :=
  ⟨fun i => (e i).1, fun a => (Fintype.card_congr (labelFiber _ e (fun _ => rfl) a)).trans
    (Fintype.card_fin _)⟩

private def firstWordFiberEquiv {R k : ℕ}
    (w : BalancedWords R k) :
    {e // firstWord e = w} ≃ ((a : Fin R) → {i // w.1 i = a} ≃ Fin k) where
  toFun e := labelFiber w.1 e.1 fun i => congrArg (fun w => w.1 i) e.2
  invFun label := ⟨joinLabels w.1 label, Subtype.ext rfl⟩
  left_inv e := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact Prod.ext (congrArg (fun w => w.1 i) e.2).symm rfl
  right_inv label := by
    funext a
    apply Equiv.ext
    rintro ⟨i, rfl⟩
    rfl

/-- The multinomial formula for the type with all letter counts equal to `k`. -/
theorem card_balancedWords_mul_factorial (R k : ℕ) :
    Fintype.card (BalancedWords R k) * k.factorial ^ R =
      (R * k).factorial := by
  classical
  let E := Fin (R * k) ≃ Fin R × Fin k
  have hfiber (w : BalancedWords R k) : Fintype.card {e : E // firstWord e = w} = k.factorial ^ R := by
    rw [Fintype.card_congr (firstWordFiberEquiv w), Fintype.card_pi]
    have he (a : Fin R) : Fintype.card ({i // w.1 i = a} ≃ Fin k) = k.factorial := by
      rw [Fintype.card_equiv (Fintype.equivFinOfCardEq (w.2 a)), w.2 a]
    simp [he]
  calc
    _ = ∑ _w : BalancedWords R k, k.factorial ^ R := by simp
    _ = ∑ w : BalancedWords R k, Fintype.card {e : E // firstWord e = w} := Finset.sum_congr rfl fun w _ =>
      (hfiber w).symm
    _ = Fintype.card E := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv firstWord)
    _ = _ := by
      rw [Fintype.card_equiv finProdFinEquiv.symm, Fintype.card_fin]

theorem card_balancedWords_le (R k : ℕ) :
    Fintype.card (BalancedWords R k) ≤ R ^ (R * k) := by
  simpa using Fintype.card_le_of_injective (fun w : BalancedWords R k => w.1) (fun _ _ h => Subtype.ext h)

/-- Explicit two-sided form of the balanced-word count in the permutation stretch. -/
theorem logb_card_balancedWords_bounds {R k : ℕ} (hR : 0 < R) (hk : 0 < k) :
    (R : ℝ) * k * Real.logb 2 R - R * (1 / Real.log 2 + Real.logb 2 k / 2) ≤
        Real.logb 2 (Fintype.card (BalancedWords R k)) ∧
      Real.logb 2 (Fintype.card (BalancedWords R k)) ≤ (R : ℝ) * k * Real.logb 2 R := by
  refine ⟨balanced_logb_lower hR hk (card_balancedWords_mul_factorial R k), ?_⟩
  have hpos : 0 < Fintype.card (BalancedWords R k) := Nat.pos_of_mul_pos_right
    ((card_balancedWords_mul_factorial R k) ▸ Nat.factorial_pos _)
  have hupper : (Fintype.card (BalancedWords R k) : ℝ) ≤ (R : ℝ) ^ (R * k) := by
    exact_mod_cast card_balancedWords_le R k
  simpa only [Real.logb_pow, Nat.cast_mul] using
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hpos) hupper

open Filter in
open scoped Topology in
/-- Along multiples of the alphabet size, balanced words have the same exponential
growth rate as all words. -/
theorem tendsto_logb_card_balancedWords_div_length {R : ℕ} (hR : 0 < R) :
    Tendsto (fun k : ℕ ↦ Real.logb 2 (Fintype.card (BalancedWords R k)) / ((R : ℝ) * k))
      atTop (𝓝 (Real.logb 2 R)) :=
  tendsto_balanced_logb_div_length hR _ (fun k _ => card_balancedWords_mul_factorial R k)
    (fun k _ => card_balancedWords_le R k)

end SpectralBooks
end LinearAlgebra
end OAI
end
