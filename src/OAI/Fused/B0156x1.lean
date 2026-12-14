-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0090
import OAI.Fused.B0131x3
import OAI.Computability.BorderVNP.ModelGateExtension
import OAI.Fused.B0043x0
import OAI.Fused.B0139
import OAI.Fused.B0078x0
import OAI.Fused.B0039
import OAI.Fused.B0058x1
import OAI.Fused.B0048
import OAI.Fused.B0097x1
import OAI.Fused.B0057
import OAI.Fused.B0078x1
import OAI.Fused.B0052
import OAI.Fused.B0126x0
import OAI.LinearAlgebra.SpectralBooks.WireSymmetry

-- SOURCE OAI.LinearAlgebra.SpectralBooks.CompanionBorderSize
section
/-! # Transfer of the companion degree-component circuit lower bound -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial OAI.Computability.BorderVNP.Homogenize

variable {F σ : Type*} [Field F]

/-- One shared gate list makes every original register available. Scalar and
variable registers are free references in the companion model. -/
private theorem companion_program_wires {r : ℕ} (p : Program F σ r) :
    ∃ q : OAI.Computability.VPVNP.Program F σ p.cost, ∀ i, HasWire q (registerPolynomial p i) := by
  induction p with
  | nil => exact ⟨.nil, fun i => i.elim0⟩
  | @step r p gate ih =>
    obtain ⟨q, wires⟩ := ih
    cases gate with
    | constant a => exact ⟨q, Fin.cases (hasWire_const q a) wires⟩
    | input x => exact ⟨q, Fin.cases (hasWire_var q x) wires⟩
    | add a b =>
      obtain ⟨q', old, new⟩ := append_binary q .add (wires a) (wires b)
      exact ⟨q', Fin.cases new (fun i => old _ (wires i))⟩
    | sub a b =>
      obtain ⟨q', old, new⟩ := append_binary q .sub (wires a) (wires b)
      exact ⟨q', Fin.cases new (fun i => old _ (wires i))⟩
    | mul a b =>
      obtain ⟨q', old, new⟩ := append_binary q .mul (wires a) (wires b)
      exact ⟨q', Fin.cases new (fun i => old _ (wires i))⟩

private theorem circuitCoefficientVectors_subset_companion (d s : ℕ) :
    circuitCoefficientVectors F σ d s ⊆ OAI.Computability.BorderVNP.circuitImage F σ d s := by
  rintro _ ⟨r, p, o, bound, rfl⟩
  obtain ⟨q, available⟩ := companion_program_wires p
  obtain ⟨wire, hwire⟩ := available o
  exact ⟨p.cost, bound, ⟨q,wire⟩, congrArg (OAI.Computability.BorderVNP.coeffVector d) hwire⟩

/-- Over an arbitrary field, a degree-component circuit approximation transfers
to the companion geometric model at the identical gate count and degree. -/
theorem companion_borderSize_le_degreeBorderSize (d : ℕ) (f : MvPolynomial σ F) :
    OAI.Computability.BorderVNP.borderSize d f ≤ degreeBorderSize d f := by
  apply OAI.Computability.BorderVNP.borderSize_le_iff.mpr
  exact OAI.Computability.BorderVNP.imageClosure_mono (circuitCoefficientVectors_subset_companion d _)
    ((degreeBorderSize_le_iff d _ f).mp le_rfl)

/-- The same comparison holds for the actual ground-field circuit image over
an infinite field. -/
theorem companion_groundBorderSize_le_degreeBorderSize [Infinite F] (d : ℕ) (f : MvPolynomial σ F) :
    OAI.Computability.BorderVNP.groundBorderSize d f ≤ degreeBorderSize d f := by
  rw [← OAI.Computability.BorderVNP.borderSize_eq_groundBorderSize]
  exact companion_borderSize_le_degreeBorderSize d f

/-- The companion's ground-field size bound on an infinite field gives the
same degree-component lower bound with no loss in its real threshold. -/
theorem degreeBorderSizeAtLeast_of_companion_ground [Infinite F]
    (d : ℕ) (b : ℝ) (f : MvPolynomial σ F) (lower : b ≤ (OAI.Computability.BorderVNP.groundBorderSize d f : ℝ)) :
    DegreeBorderSizeAtLeast d b f :=
  lower.trans (Nat.cast_le.mpr (companion_groundBorderSize_le_degreeBorderSize d f))

/-- A prime-field algebraic-closure bound on an integral polynomial works over
every field of that characteristic, including finite fields. -/
theorem degreeBorderSizeAtLeast_intCast_of_companion {K : Type*} [Field K]
    (p d : ℕ) [CharP K p] [CharP F p] (b : ℝ) (f : MvPolynomial σ ℤ)
    (lower : b ≤ (OAI.Computability.BorderVNP.groundBorderSize d (map (Int.castRingHom (AlgebraicClosure K)) f) : ℝ)) :
    DegreeBorderSizeAtLeast d b (map (Int.castRingHom F) f) := by
  have atClosure := degreeBorderSizeAtLeast_of_companion_ground d b _ lower
  unfold DegreeBorderSizeAtLeast at atClosure ⊢
  rw [degreeBorderSize_eq_of_charP F (AlgebraicClosure K) p d f]
  exact atClosure

/-- A degree-by-length profile bound has the same threshold lengths and
exponent after changing to the native circuit model and coefficient field. -/
theorem eventually_degreeBorderSizeAtLeast_intCast_of_companion
    {K : Type*} [Field K] (p : ℕ) [CharP K p] [CharP F p]
    {ι : ℕ → Type*} (f : ∀ n, MvPolynomial (ι n) ℤ) (bound : ℕ → ℝ)
    (lower : ∀ᶠ n in Filter.atTop, bound n ≤
      (OAI.Computability.BorderVNP.groundBorderSize n (map (Int.castRingHom (AlgebraicClosure K)) (f n)) : ℝ)) :
    ∀ᶠ n in Filter.atTop, DegreeBorderSizeAtLeast n (bound n) (map (Int.castRingHom F) (f n)) :=
  lower.mono fun n hn => degreeBorderSizeAtLeast_intCast_of_companion p n (bound n) (f n) hn

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BookDilation
section
/-!
# Blowing up a bounded three-page book

The central unit ball in the spine, together with the unit depth of each
page, suffices to realize every finite configuration after shrinking by the
same factor. At integer magnifications every fixed pair of points eventually
has exactly its original distance. Thus any isometric copy of this bounded
book gives a copy of the whole book in a pointed metric ultralimit.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open Filter HyperbolicObstruction WithLp
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Multiply all heights and horizontal coordinates by the same factor. -/
def bookDilate (c : ℝ≥0) (x : Book E) : Book E :=
  toLp 2 (⟨(c : ℝ) • x.fst.val, by
    obtain ⟨i, r, hr⟩ := x.fst.property
    refine ⟨i, c * r, ?_⟩
    rw [hr]
    apply PiLp.ext
    intro j
    by_cases hj : j = i <;> simp [hj]⟩, (c : ℝ) • x.snd)

theorem bookDilate_dist (c : ℝ≥0) (x y : Book E) :
    dist (bookDilate c x) (bookDilate c y) = (c : ℝ) * dist x y := by
  have formula (a b : Book E) : dist a b =
      Real.sqrt (dist a.fst b.fst ^ 2 + dist a.snd b.snd ^ 2) := by
    rw [WithLp.prod_dist_eq_add (by norm_num : 0 < (2 : ENNReal).toReal), Real.sqrt_eq_rpow]
    norm_num
  rw [formula, formula x y]
  change Real.sqrt (dist ((c : ℝ) • x.fst.val) ((c : ℝ) • y.fst.val) ^ 2 +
    dist ((c : ℝ) • x.snd) ((c : ℝ) • y.snd) ^ 2) = _
  rw [dist_smul₀, dist_smul₀, Real.norm_eq_abs, NNReal.abs_eq, mul_pow, mul_pow, ← mul_add,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, NNReal.abs_eq]
  rfl

/-- The unit-depth slabs over the central closed unit ball in the spine. -/
def boundedBook (E : Type*) [NormedAddCommGroup E] : Set (Book E) :=
  {x | ‖x.fst.val‖ ≤ 1 ∧ ‖x.snd‖ ≤ 1}

omit [NormedSpace ℝ E] in
theorem bookPoint_mem_boundedBook (i : Fin 3) (r : ℝ≥0) (p : E) :
    bookPoint i r p ∈ boundedBook E ↔ r ≤ 1 ∧ ‖p‖ ≤ 1 := by
  change ‖PiLp.single (β := fun _ : Fin 3 => ℝ) 1 i (r : ℝ)‖ ≤ 1 ∧ ‖p‖ ≤ 1 ↔ _
  simp

/-- The common origin of the three bounded pages. -/
def boundedBookOrigin : boundedBook E :=
  ⟨bookPoint 0 0 0, (bookPoint_mem_boundedBook _ _ _).2 (by simp)⟩

private theorem bookDilate_origin (c : ℝ≥0) :
    bookDilate c (boundedBookOrigin : boundedBook E).val = boundedBookOrigin.val := by
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · apply Subtype.ext
    apply PiLp.ext
    intro j
    change (c : ℝ) • (PiLp.single (β := fun _ : Fin 3 => ℝ) 1 0 0 j) =
      PiLp.single (β := fun _ : Fin 3 => ℝ) 1 0 0 j
    simp
  · exact smul_zero _

private def bookShrink (n : ℕ) : ℝ≥0 := ((n : ℝ≥0) + 1)⁻¹

private theorem bookShrink_cancel (n : ℕ) : ((n : ℝ) + 1) * (bookShrink n : ℝ) = 1 := by
  simp [bookShrink, show (n : ℝ) + 1 ≠ 0 by positivity]

private theorem eventually_bookDilate_mem (x : Book E) :
    ∀ᶠ n in atTop, bookDilate (bookShrink n) x ∈ boundedBook E := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max ‖x.fst.val‖ ‖x.snd‖)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hle : max ‖x.fst.val‖ ‖x.snd‖ ≤ (n : ℝ) + 1 := by
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  change ‖(bookShrink n : ℝ) • x.fst.val‖ ≤ 1 ∧ ‖(bookShrink n : ℝ) • x.snd‖ ≤ 1
  simp only [norm_smul, Real.norm_eq_abs, NNReal.abs_eq]
  simp only [bookShrink, NNReal.coe_inv,
    NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, inv_mul_eq_div]
  constructor <;> apply (div_le_one (by positivity)).2
  · exact (le_max_left _ _).trans hle
  · exact (le_max_right _ _).trans hle

/-- Every finite set of book points fits into the unit slabs after one common
positive dilation. The distance law applies simultaneously to all its pairs. -/
theorem exists_bookDilate_finset (s : Finset (Book E)) :
    ∃ c : ℝ≥0, 0 < c ∧ (∀ x ∈ s, bookDilate c x ∈ boundedBook E) ∧
      ∀ x y : Book E, dist (bookDilate c x) (bookDilate c y) = (c : ℝ) * dist x y := by
  obtain ⟨n, hn⟩ := ((s.eventually_all).2 fun x _ ↦ eventually_bookDilate_mem x).exists
  exact ⟨bookShrink n, by dsimp [bookShrink]; positivity, hn, bookDilate_dist _⟩

/-- At magnification `n+1`, use the point shrunk by `1/(n+1)` whenever it
belongs to the unit slabs. The fallback affects only finitely many indices. -/
def bookApprox (n : ℕ) (x : Book E) : boundedBook E := by
  classical
  exact if h : bookDilate (bookShrink n) x ∈ boundedBook E then ⟨_, h⟩ else boundedBookOrigin

theorem eventually_bookApprox_dist (x y : Book E) :
    ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) * dist (bookApprox n x) (bookApprox n y) = dist x y := by
  filter_upwards [eventually_bookDilate_mem x, eventually_bookDilate_mem y] with n hx hy
  simp only [bookApprox, dite_eq_left hx, dite_eq_left hy, Subtype.dist_eq, bookDilate_dist, ← mul_assoc,
    bookShrink_cancel, one_mul]

private theorem bookApprox_bound (n : ℕ) (x : Book E) :
    ((n : ℝ) + 1) * dist boundedBookOrigin (bookApprox n x) ≤ dist boundedBookOrigin.val x := by
  unfold bookApprox
  split_ifs with h
  · change ((n : ℝ) + 1) * dist boundedBookOrigin.val (bookDilate (bookShrink n) x) ≤ _
    calc
      _ = ((n : ℝ) + 1) * dist (bookDilate (bookShrink n) boundedBookOrigin.val)
          (bookDilate (bookShrink n) x) := by rw [bookDilate_origin]
      _ ≤ _ := by rw [bookDilate_dist, ← mul_assoc, bookShrink_cancel, one_mul]
  · simp

/-- The ambient pointed blowup with integer magnifications about `o`. -/
abbrev IntegerBlowup {X : Type*} [MetricSpace X] (U : Ultrafilter ℕ) (o : X) :=
  MetricLimit.Space (U := U) (X := fun n ↦ MetricScale.Space ((n : ℝ) + 1) (by positivity) X)
    (o := fun _ ↦ ⟨o⟩)

/-- An isometric bounded book in an ambient space induces an isometric copy
of the entire book in its pointed blowup at the center of the spine. -/
theorem isometry_integerBlowup_of_boundedBook {X : Type*} [MetricSpace X]
    (f : boundedBook E → X) (hf : Isometry f) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ g : Book E → IntegerBlowup U (f boundedBookOrigin), Isometry g := by
  let S (x : Book E) := (show MetricLimit.Bounded U
    (fun n ↦ MetricScale.Space ((n : ℝ) + 1) (by positivity) X)
    (fun _ ↦ ⟨f boundedBookOrigin⟩) from
    ⟨fun n ↦ ⟨f (bookApprox n x)⟩, dist boundedBookOrigin.val x, fun n ↦ by
      rw [MetricScale.dist_eq, hf.dist_eq]
      exact bookApprox_bound n x⟩)
  refine ⟨fun x ↦ MetricLimit.point (S x), Isometry.of_dist_eq fun x y ↦ ?_⟩
  apply tendsto_nhds_unique (MetricLimit.tendsto_point_dist (S x) (S y))
  apply tendsto_const_nhds.congr'
  filter_upwards [(eventually_bookApprox_dist x y).filter_mono hU] with n hn
  change dist x y = ((n : ℝ) + 1) * dist (f (bookApprox n x)) (f (bookApprox n y))
  rw [hf.dist_eq]
  exact hn.symm

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BookDilationPrices
section
/-! # Spectral prices on the whole three-page book

An isometric copy of the central bounded slabs in a spectral space over a
field induces a spectral price on the entire book over that same field.
All finite placed tensors use the same ultrafilter of integer magnifications.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open Filter Topology

variable {E X K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [PseudoMetricSpace X] [Field K]

/-- The prices are divided by this length scale at the integer magnifications. -/
private def bookScale (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private theorem bookApprox_tendsto (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (f : boundedBook E → X) (hf : Isometry f) (p q : Book E) :
    Tendsto (fun n => dist (f (bookApprox n p)) (f (bookApprox n q)) / bookScale n)
      (U : Filter ℕ) (𝓝 (dist p q)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [(eventually_bookApprox_dist p q).filter_mono hU] with n hn
  simpa only [bookScale, hf.dist_eq, div_inv_eq_mul, mul_comm] using hn.symm

/-- Rescale the prices from the bounded slabs by the same integer factors
as their distances. This computes all limiting prices over the original field. -/
def SpectralPlacementPrices.bookOfIsometry (P : SpectralPlacementPrices K X)
    (f : boundedBook E → X) (hf : Isometry f) : SpectralPlacementPrices K (Book E) :=
  P.blowup (Ultrafilter.of atTop) bookScale (fun n => by dsimp [bookScale]; positivity)
    (fun n p => f (bookApprox n p)) boundedBookOrigin.val
    (bookApprox_tendsto _ (Ultrafilter.of_le _) f hf)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BookSlabs
section
/-!
# The bounded book in a doubled cube

The common upper facet supplies the spine. Its inward slab lies in both charts,
and each chart supplies a separate outward slab. Their cross-distance formula
identifies the metric on their union with the metric on the bounded book.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open Set
open scoped NNReal

variable {ι X : Type*} [Fintype ι] [MetricSpace X]

/-- Coordinates at signed height `t` over the facet with normal axis `none`. -/
private def slabCoordinates (p : EuclideanSpace ℝ ι) (t : ℝ) : EuclideanSpace ℝ (Option ι) :=
  WithLp.toLp 2 (fun j ↦ j.elim (1 + t) p)

private theorem slabCoordinates_dist_sq (p q : EuclideanSpace ℝ ι) (r s : ℝ) :
    dist (slabCoordinates p r) (slabCoordinates q s) ^ 2 =
      (r - s) ^ 2 + dist p q ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fintype.sum_option, EuclideanSpace.dist_sq_eq]
  change dist (1 + r) (1 + s) ^ 2 + _ = _
  rw [Real.dist_eq, add_sub_add_left_eq_sub, sq_abs]
  rfl

private theorem slabCoordinates_in_cube {p : EuclideanSpace ℝ ι} (hp : ‖p‖ ≤ 1)
    {a t : ℝ} (ha : 1 ≤ a) (ht : 1 + t ∈ Icc (-a) a) :
    slabCoordinates p t ∈ coordinateCube (Option ι) a := by
  rintro (_ | j)
  · exact ht
  · have h : |p j| ≤ a := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le p j).trans (hp.trans ha)
    exact abs_le.mp h

private theorem slabCoordinates_facet {p : EuclideanSpace ℝ ι} (hp : ‖p‖ ≤ 1) :
    slabCoordinates p 0 ∈ upperUnitCubeFacet none :=
  ⟨slabCoordinates_in_cube hp le_rfl (by norm_num), by change 1 + 0 = (1 : ℝ); ring⟩

variable [DecidableEq ι]

omit [Fintype ι] in
private theorem slabCoordinates_translate (p : EuclideanSpace ℝ ι) (t : ℝ) :
    slabCoordinates p 0 + t • EuclideanSpace.single none 1 = slabCoordinates p t := by
  apply PiLp.ext
  rintro (_ | j) <;> simp [slabCoordinates, PiLp.add_apply, PiLp.smul_apply]

private def slabPage (b c : EuclideanSpace ℝ (Option ι) → X) (i : Fin 3)
    (r : ℝ≥0) (p : EuclideanSpace ℝ ι) : X :=
  if i = 0 then b (slabCoordinates p (-r)) else if i = 1 then b (slabCoordinates p r)
  else c (slabCoordinates p r)

/-- Two isometric doubled cubes agreeing on their unit cube contain a unit
three-page book whenever their outward slabs have the reflected Euclidean
cross distances. -/
theorem exists_isometry_boundedBook_of_cross_distances {b c : EuclideanSpace ℝ (Option ι) → X}
    (hb : ∀ u ∈ coordinateCube _ 2, ∀ v ∈ coordinateCube _ 2, dist (b u) (b v) = dist u v)
    (hc : ∀ u ∈ coordinateCube _ 2, ∀ v ∈ coordinateCube _ 2, dist (c u) (c v) = dist u v)
    (hbc : (coordinateCube _ 1).EqOn b c)
    (hcross : ∀ {p q : EuclideanSpace ℝ (Option ι)}, p ∈ upperUnitCubeFacet none →
      q ∈ upperUnitCubeFacet none → ∀ {r s : ℝ}, r ∈ Icc 0 1 → s ∈ Icc 0 1 →
      dist (b (p + r • EuclideanSpace.single none 1)) (c (q + s • EuclideanSpace.single none 1)) ^ 2 =
        dist p q ^ 2 + (r + s) ^ 2) :
    ∃ f : boundedBook (EuclideanSpace ℝ ι) → X, Isometry f := by
  have repr (x : boundedBook (EuclideanSpace ℝ ι)) :
      ∃ i r, bookPoint i r x.val.snd = x.val := by
    obtain ⟨i, r, hir⟩ := x.val.fst.property
    exact ⟨i, r, (WithLp.equiv 2 _).injective (Prod.ext (Subtype.ext hir.symm) rfl)⟩
  choose i r hir using repr
  have mem (x : boundedBook (EuclideanSpace ℝ ι)) :
      r x ≤ 1 ∧ ‖x.val.snd‖ ≤ 1 := by
    apply (bookPoint_mem_boundedBook _ _ _).mp
    rw [hir]
    exact x.property
  have outward (p : EuclideanSpace ℝ ι) (hp : ‖p‖ ≤ 1) (h : ℝ≥0) (hh : h ≤ 1) :
      slabCoordinates p h ∈ coordinateCube _ 2 ∧
      slabCoordinates p (-(h : ℝ)) ∈ coordinateCube _ 2 ∧
      slabCoordinates p (-(h : ℝ)) ∈ coordinateCube _ 1 := by
    have hle : (h : ℝ) ≤ 1 := hh
    have hge := h.property
    refine ⟨slabCoordinates_in_cube hp (by norm_num) ?_,
      slabCoordinates_in_cube hp (by norm_num) ?_, slabCoordinates_in_cube hp le_rfl ?_⟩ <;>
      constructor <;> linarith
  have bc (p q : EuclideanSpace ℝ ι) (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1)
      (r s : ℝ≥0) (hr : r ≤ 1) (hs : s ≤ 1) :
      dist (b (slabCoordinates p r)) (c (slabCoordinates q s)) ^ 2 =
        ((r : ℝ) + s) ^ 2 + dist p q ^ 2 := by
    have h := hcross (slabCoordinates_facet hp) (slabCoordinates_facet hq)
      (show (r : ℝ) ∈ Icc 0 1 from ⟨r.property, hr⟩)
      (show (s : ℝ) ∈ Icc 0 1 from ⟨s.property, hs⟩)
    simpa only [slabCoordinates_translate, slabCoordinates_dist_sq, sub_self, zero_pow (by decide : 2 ≠ 0),
      zero_add, add_comm] using h
  refine ⟨fun x ↦ slabPage b c (i x) (r x) x.val.snd, Isometry.of_dist_eq fun x y ↦ ?_⟩
  set p := x.val.snd
  set q := y.val.snd
  let a := r x
  let d := r y
  have hX := outward p (mem x).2 a (mem x).1
  have hY := outward q (mem y).2 d (mem y).1
  have hD : dist x y = Real.sqrt
      ((if i x = i y then |(a : ℝ) - d| else (a : ℝ) + d) ^ 2 + dist p q ^ 2) :=
    (show dist x y = dist (bookPoint (i x) a p) (bookPoint (i y) d q) by rw [hir, hir]; rfl).trans
      (book_dist _ _ _ _ _ _)
  rw [hD, ← Real.sqrt_sq (dist_nonneg (x := slabPage b c (i x) a p)
    (y := slabPage b c (i y) d q))]
  congr 1
  have hinX := hbc hX.2.2
  have hinY := hbc hY.2.2
  have hcrossXY := bc p q (mem x).2 (mem y).2 a d (mem x).1 (mem y).1
  have hcrossYX := bc q p (mem y).2 (mem x).2 d a (mem y).1 (mem x).1
  rw [dist_comm (b _), dist_comm q p, add_comm (d : ℝ)] at hcrossYX
  generalize i x = ix, i y = iy
  fin_cases ix <;> fin_cases iy <;> norm_num [slabPage, sq_abs] <;> first
    | exact hcrossXY
    | exact hcrossYX
    | rw [hb _ hX.1 _ hY.1, slabCoordinates_dist_sq]
    | rw [hc _ hX.1 _ hY.1, slabCoordinates_dist_sq]
    | rw [hb _ hX.2.1 _ hY.2.1, slabCoordinates_dist_sq]; ring
    | rw [hb _ hX.2.1 _ hY.1, slabCoordinates_dist_sq]; ring
    | rw [hb _ hX.1 _ hY.2.1, slabCoordinates_dist_sq]; ring
    | rw [hinX, hc _ hX.2.1 _ hY.1, slabCoordinates_dist_sq]; ring
    | rw [hinY, hc _ hX.1 _ hY.2.1, slabCoordinates_dist_sq]; ring

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BookConstruction
section
/-!
# A three-page Euclidean book from doubled cubes

The normal-cone integral comparison gives the reflected distance between the
outward slabs. Together with the common inward slab this realizes a bounded
book. Magnifying about its spine gives an entire Euclidean book in a pointed
ultralimit.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Book Filter MeasureTheory Set

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]

variable [MeasurableSpace (LiftSphere (EuclideanSpace ℝ (Option ι)))]
    [BorelSpace (LiftSphere (EuclideanSpace ℝ (Option ι)))]
    (σ : Measure (LiftSphere (EuclideanSpace ℝ (Option ι)))) [IsFiniteMeasure σ] [σ.IsOpenPosMeasure]
    (hX : SharpIntegralFillings.IsCAT0 X) {b c : EuclideanSpace ℝ (Option ι) → X}
    (hb : ∀ u ∈ coordinateCube _ 2, ∀ v ∈ coordinateCube _ 2, dist (b u) (b v) = dist u v)
    (hc : ∀ u ∈ coordinateCube _ 2, ∀ v ∈ coordinateCube _ 2, dist (c u) (c v) = dist u v)
    (hbc : (coordinateCube _ 1).EqOn b c)
    (hcmp : ∀ p ∈ upperUnitCubeFacet (none : Option ι),
      (∀ j, j ≠ none → p j ∈ Ioo (-1 : ℝ) 1) → ∀ r ∈ Ioc (0 : ℝ) 1,
        FacetOutwardComparison σ none (fun w ↦ dist (c w) (b (p + r • EuclideanSpace.single none 1))))

include σ hX hb hc hbc hcmp

/-- Two doubled cube charts in a CAT(0) space with the manuscript's
normal-cone comparison contain the bounded three-page book over the unit
spine ball. -/
theorem exists_boundedBook_of_outward_comparison :
    ∃ f : boundedBook (EuclideanSpace ℝ ι) → X, Isometry f := by
  apply exists_isometry_boundedBook_of_cross_distances hb hc hbc
  intro p q hp hq r s hr hs
  exact doubled_cube_cross_distance σ hX hb hc hbc hcmp hp hq hr hs

/-- Along every ultrafilter tending to infinity, magnifications of the doubled
charts about the common spine center contain an isometric copy of the entire
three-page book. -/
theorem exists_book_blowup_of_outward_comparison (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ f : boundedBook (EuclideanSpace ℝ ι) → X, Isometry f ∧
      ∃ g : Book (EuclideanSpace ℝ ι) → IntegerBlowup U (f boundedBookOrigin), Isometry g := by
  obtain ⟨f, hf⟩ := exists_boundedBook_of_outward_comparison σ hX hb hc hbc hcmp
  exact ⟨f, hf, isometry_integerBlowup_of_boundedBook f hf U hU⟩

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlanarBookConstruction
section
/-! # Spectral placement prices on the planar book

In the square case the tangent coordinate of the common facet is scalar.
The singleton orthonormal basis identifies it with the real line, preserving
the unit spine ball. The bounded book inside the two squares therefore
induces placement prices for every finite tensor on the full planar book.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open Book MeasureTheory Set

/-- Scalar coordinates on a Euclidean space with one axis. -/
private def singletonSpineEquiv (ι : Type*) [Unique ι] [Fintype ι] [DecidableEq ι] :
    ℝ ≃ᵢ EuclideanSpace ℝ ι where
  toFun := EuclideanSpace.single default
  invFun := (· default)
  left_inv x := by simp
  right_inv x := by
    apply PiLp.ext
    intro i
    rw [Unique.eq_default i]
    simp
  isometry_toFun := Isometry.of_dist_eq (PiLp.dist_single_same 2 (fun _ : ι ↦ ℝ) default)

/-- Identifying the singleton Euclidean spine with the real line leaves all
three rays and their heights fixed. -/
def planarBookEquiv (ι : Type*) [Unique ι] [Fintype ι] [DecidableEq ι] :
    Book ℝ ≃ᵢ Book (EuclideanSpace ℝ ι) :=
  IsometryEquiv.withLpProdCongr 2 (IsometryEquiv.refl Tripod)
    (singletonSpineEquiv ι)

/-- The singleton-coordinate identification carries the bounded planar book
onto the bounded Euclidean-coordinate book. -/
def boundedPlanarBookEquiv (ι : Type*) [Unique ι] [Fintype ι] [DecidableEq ι] :
    boundedBook ℝ ≃ᵢ boundedBook (EuclideanSpace ℝ ι) where
  toEquiv := (planarBookEquiv ι).toEquiv.subtypeEquiv (fun x ↦ by
    change (‖x.fst.val‖ ≤ 1 ∧ ‖x.snd‖ ≤ 1) ↔
      (‖x.fst.val‖ ≤ 1 ∧ ‖EuclideanSpace.single (ι := ι) default x.snd‖ ≤ 1)
    rw [PiLp.norm_single])
  isometry_toFun := fun x y ↦ (planarBookEquiv ι).isometry x.val y.val

/-- Spectral placement prices over the original field on the planar book,
obtained from two doubled squares obeying the normal-cone comparison. -/
theorem exists_planarBook_prices_of_outward_comparison {K ι X : Type*}
    [Field K] [Unique ι] [Fintype ι] [DecidableEq ι] [MetricSpace X]
    [MeasurableSpace (LiftSphere (EuclideanSpace ℝ (Option ι)))]
    [BorelSpace (LiftSphere (EuclideanSpace ℝ (Option ι)))]
    (σ : Measure (LiftSphere (EuclideanSpace ℝ (Option ι)))) [IsFiniteMeasure σ] [σ.IsOpenPosMeasure]
    (P : SpectralPlacementPrices K X) (hX : SharpIntegralFillings.IsCAT0 X)
    {b c : EuclideanSpace ℝ (Option ι) → X}
    (hb : ∀ u ∈ coordinateCube _ 2, ∀ v ∈ coordinateCube _ 2, dist (b u) (b v) = dist u v)
    (hc : ∀ u ∈ coordinateCube _ 2, ∀ v ∈ coordinateCube _ 2, dist (c u) (c v) = dist u v)
    (hbc : (coordinateCube _ 1).EqOn b c)
    (hcmp : ∀ p ∈ upperUnitCubeFacet (none : Option ι),
      (∀ j, j ≠ none → p j ∈ Ioo (-1 : ℝ) 1) → ∀ r ∈ Ioc (0 : ℝ) 1,
        FacetOutwardComparison σ none (fun w ↦ dist (c w) (b (p + r • EuclideanSpace.single none 1)))) :
    Nonempty (SpectralPlacementPrices K (Book ℝ)) := by
  obtain ⟨f, hf⟩ := exists_boundedBook_of_outward_comparison σ hX hb hc hbc hcmp
  exact ⟨P.bookOfIsometry (f ∘ boundedPlanarBookEquiv ι) (hf.comp (boundedPlanarBookEquiv ι).isometry)⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.DoubledCubes
section
/-! # The two doubled cubes in the pointed metric ultralimit

The input to this construction is the pair of finite grids after private wire
prices have doubled. Grid points are indexed in doubled coordinates in `[-2,2]^ι`,
so their distances within each grid are the ordinary Euclidean distances of the
indices. Every inner corner comes with a common auxiliary site whose distances
to the center and the two copies of the corresponding outer corner are bounded.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Set HyperbolicObstruction SharpIntegralFillings
open scoped Topology

section

variable {ι : Type*} [Fintype ι] {X : ℕ → Type*} [∀ n, MetricSpace (X n)]

/-- Metric data from the finite configurations produced by doubling on successively finer grids. -/
structure DoubledGridFamily (ι : Type*) [Fintype ι] {X : ℕ → Type*}
    [∀ n, MetricSpace (X n)] (o : ∀ n, X n) where
  site : ∀ n, Bool → (cubeGrid ι n) → X n
  center : ∀ n k, site n k ⟨0, zero_mem_cubeGrid ι n⟩ = o n
  wire : ∀ n k x y, dist (site n k x) (site n k y) = dist (x : EuclideanSpace ℝ ι) y
  auxiliary : ∀ n z (hz : z ∈ coordinateCubeCorners ι 1), ∃ p : X n,
    dist (o n) p ≤ ‖z‖ ∧ ∀ k, dist (site n k ⟨(2 : ℝ) • z, double_corner_mem_cubeGrid n hz⟩) p ≤ ‖z‖

namespace DoubledGridFamily

variable {o : ∀ n, X n} (G : DoubledGridFamily ι o) (U : Ultrafilter ℕ)

/-- The bounded sequence of approximating points for a fixed point of either chart. -/
noncomputable def gridSection (k : Bool) (x : EuclideanSpace ℝ ι) : MetricLimit.Bounded U X o where
  val n := G.site n k ⟨_, gridPoint_mem n x⟩
  bound := by
    obtain ⟨R, hR⟩ := (isCompact_coordinateCube (ι := ι) 2).isBounded.subset_closedBall 0
    refine ⟨R, fun n ↦ ?_⟩
    rw [← G.center n k, G.wire, dist_comm]
    exact hR (cubeGrid_subset ι n (gridPoint_mem n x))

private theorem gridSection_at_grid {n : ℕ} (k : Bool) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ cubeGrid ι n) : (G.gridSection U k x).val n = G.site n k ⟨x, hx⟩ :=
  congrArg (G.site n k) (Subtype.ext (gridPoint_eq_of_mem hx))

/-- Each chart of the doubled cube in the same pointed metric ultralimit. -/
noncomputable def chart (k : Bool) (x : EuclideanSpace ℝ ι) :
    MetricLimit.Space (U := U) (X := X) (o := o) := MetricLimit.point (G.gridSection U k x)

/-- The whole doubled cube appears isometrically, by convergence of the grid coordinates. -/
theorem chart_dist (hU : (U : Filter ℕ) ≤ atTop) (k : Bool)
    {x y : EuclideanSpace ℝ ι} (hx : x ∈ coordinateCube ι 2) (hy : y ∈ coordinateCube ι 2) :
    dist (G.chart U k x) (G.chart U k y) = dist x y := by
  apply tendsto_nhds_unique (MetricLimit.tendsto_point_dist (G.gridSection U k x) (G.gridSection U k y))
  exact (((tendsto_gridPoint hx).dist (tendsto_gridPoint hy)).mono_left hU).congr
    (fun n ↦ (G.wire n k ⟨_, gridPoint_mem n x⟩ ⟨_, gridPoint_mem n y⟩).symm)

/-- The two ultralimit charts of the doubled cube agree at every point of the inner cube. -/
theorem charts_agree (hU : (U : Filter ℕ) ≤ atTop) (hX : ∀ n, CATZero (X n)) :
    (coordinateCube ι 1).EqOn (G.chart U false) (G.chart U true) := by
  have hcat := isCAT0_of_catZero (MetricLimit.catZero (U := U) (o := o) hX)
  apply cat0_doubled_charts_agree_of_auxiliaries hcat
    (fun _ hx _ hy ↦ G.chart_dist U hU false hx hy) (fun _ hx _ hy ↦ G.chart_dist U hU true hx hy)
  · apply congrArg MetricLimit.point
    ext n
    rw [G.gridSection_at_grid U false (zero_mem_cubeGrid ι n),
      G.gridSection_at_grid U true (zero_mem_cubeGrid ι n), G.center, G.center]
  · intro z hz
    choose p hp htip using fun n ↦ G.auxiliary n z hz
    let aux : MetricLimit.Bounded U X o := ⟨p, ‖z‖, hp⟩
    refine ⟨MetricLimit.point aux, ?_, ?_⟩
    · apply le_of_tendsto' (MetricLimit.tendsto_point_dist (G.gridSection U false 0) aux)
      intro n
      rw [G.gridSection_at_grid U false (zero_mem_cubeGrid ι n), G.center]
      exact hp n
    · have h (k : Bool) : dist (G.chart U k ((2 : ℝ) • z)) (MetricLimit.point aux) ≤ ‖z‖ := by
        apply le_of_tendsto' (MetricLimit.tendsto_point_dist (G.gridSection U k _) aux)
        intro n
        rw [G.gridSection_at_grid U k (double_corner_mem_cubeGrid n hz)]
        exact htip n k
      exact ⟨h false, h true⟩

end DoubledGridFamily
end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GridCornerPrice
section
/-! # The mixed diagonal price on finite grids

Diminishing returns lets each page of a union be replaced by a nonempty
subset of equal diagonal price. For the doubled grids these subsets are the
center and outer corners, a fixed number of sites as the mesh is refined.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

section FiniteSets
variable {X : Type*} [DecidableEq X] {δ : Finset X → ℝ}

/-- Replacing two nonempty sets by larger sets of the same prices preserves
the price of their union, for a monotone intersecting-submodular price. -/
theorem union_price_eq_of_eq_on_subsets (hs : IntersectingSubmodular δ)
    (hm : ∀ ⦃S T⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    {A B C D : Finset X} (hA : A.Nonempty) (hC : C.Nonempty)
    (hAB : A ⊆ B) (hCD : C ⊆ D) (eAB : δ A = δ B) (eCD : δ C = δ D) :
    δ (A ∪ C) = δ (B ∪ D) := by
  have h₁ := intersectingSubmodular_union_increment hs hm hA
    (Finset.subset_union_left (s₂ := C)) B
  rw [Finset.union_right_comm, Finset.union_eq_right.mpr hAB, eAB] at h₁
  have h₂ := intersectingSubmodular_union_increment hs hm hC
    (Finset.subset_union_right (s₁ := B)) D
  rw [Finset.union_assoc, Finset.union_eq_right.mpr hCD, eCD] at h₂
  exact le_antisymm (hm (hA.mono Finset.subset_union_left) (Finset.union_subset_union hAB hCD))
    (by linarith)

end FiniteSets

noncomputable section

open scoped Classical

namespace DoubledGridFamily

variable {ι : Type*} [Fintype ι] {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    {o : ∀ n, X n} (G : DoubledGridFamily ι o)

/-- The complete finite grid of sites on one doubled page. -/
def gridSites (n : ℕ) (k : Bool) : Finset (X n) :=
  Finset.univ.image (G.site n k)

/-- The shared center and the outer corners of one doubled page. -/
def cornerSites (n : ℕ) (k : Bool) : Finset (X n) :=
  insert (o n) (Finset.univ.image (fun z : coordinateCubeCorners ι 1 ↦
    G.site n k ⟨(2 : ℝ) • z.val, double_corner_mem_cubeGrid n z.property⟩))

theorem center_mem_cornerSites (n : ℕ) (k : Bool) : o n ∈ G.cornerSites n k :=
  Finset.mem_insert_self ..

theorem cornerSites_subset_gridSites (n : ℕ) (k : Bool) :
    G.cornerSites n k ⊆ G.gridSites n k := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | h
  · exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, G.center n k⟩
  · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- When the individual page prices are already achieved on their corners
and center, the mixed corner configuration achieves the full grid union price. -/
theorem grid_union_price_eq_corner_union_price (n : ℕ) (δ : Finset (X n) → ℝ)
    (hs : IntersectingSubmodular δ)
    (hm : ∀ ⦃S T⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hpages : ∀ k, δ (G.cornerSites n k) = δ (G.gridSites n k)) :
    δ (G.gridSites n false ∪ G.gridSites n true) =
      δ (G.cornerSites n false ∪ G.cornerSites n true) :=
  (union_price_eq_of_eq_on_subsets hs hm
    ⟨_, G.center_mem_cornerSites n false⟩ ⟨_, G.center_mem_cornerSites n true⟩
    (G.cornerSites_subset_gridSites n false) (G.cornerSites_subset_gridSites n true)
    (hpages false) (hpages true)).symm

end DoubledGridFamily
end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GridPlacement
section
/-! # The three finite placements of the doubled-grid construction

The indices consist of one shared center, a private copy of every other grid
index on each side, and one auxiliary index for each inner corner. The shared
placement is `none` and the two private placements are `some false` and `some true`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

section

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- The private list in each copy of the grid excludes its center. -/
abbrev NoncentralGrid (ι : Type*) [Fintype ι] (n : ℕ) :=
  {x : cubeGrid ι n // (x : EuclideanSpace ℝ ι) ≠ 0}

/-- The center, the two lists of noncentral grid indices, and the corner auxiliary indices. -/
abbrev DoubledGridSite (ι : Type*) [Fintype ι] (n : ℕ) :=
  BookSite (NoncentralGrid ι n) (NoncentralGrid ι n) ⊕ (coordinateCubeCorners ι 1)

/-- The common center index. -/
abbrev gridCenter : DoubledGridSite ι n := .inl (.inl ())

/-- Use the single center index for the origin in both grids. -/
def gridLabel (k : Bool) (x : cubeGrid ι n) : DoubledGridSite ι n :=
  if hx : (x : EuclideanSpace ℝ ι) = 0 then gridCenter else
    if k then .inl (.inr (.inr ⟨x,hx⟩)) else .inl (.inr (.inl ⟨x,hx⟩))

/-- The three placements in the manuscript's original unit cube. -/
def gridPlacement (page : Option Bool) : DoubledGridSite ι n → EuclideanSpace ℝ ι
  | .inl (.inl _) => 0
  | .inl (.inr (.inl x)) =>
    if page = none ∨ page = some false then (1 / 2 : ℝ) • (x.val : EuclideanSpace ℝ ι) else 0
  | .inl (.inr (.inr x)) =>
    if page = none ∨ page = some true then (1 / 2 : ℝ) • (x.val : EuclideanSpace ℝ ι) else 0
  | .inr z => if page = none then z.val else 0

@[simp] theorem gridPlacement_gridLabel (page : Option Bool) (k : Bool) (x : cubeGrid ι n) :
    gridPlacement page (gridLabel k x) =
      if page = none ∨ page = some k then (1 / 2 : ℝ) • (x : EuclideanSpace ℝ ι) else 0 := by
  cases k <;> by_cases hx : (x : EuclideanSpace ℝ ι) = 0 <;> simp [gridLabel, gridPlacement, gridCenter, hx]

/-- The upper sum of the three wire prices before doubling. -/
def sumPlacedWires (s t : DoubledGridSite ι n) : ℝ :=
  dist (gridPlacement none s) (gridPlacement none t) +
    dist (gridPlacement (some false) s) (gridPlacement (some false) t) +
    dist (gridPlacement (some true) s) (gridPlacement (some true) t)

/-- Exactly two placements retain the original distances of a private grid. -/
theorem sumPlacedWires_gridLabel (k : Bool) (x y : cubeGrid ι n) :
    sumPlacedWires (gridLabel k x) (gridLabel k y) = dist (x : EuclideanSpace ℝ ι) y := by
  cases k <;> simp [sumPlacedWires, dist_smul₀] <;> ring

/-- The finite metric family furnished by a doubled price with the private
equalities and the global upper bound on binary wires. -/
def doubledGridFamilyOfWires {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    (p : ∀ n, DoubledGridSite ι n → X n)
    (hupper : ∀ n s t, dist (p n s) (p n t) ≤ sumPlacedWires s t)
    (hprivate : ∀ n k (x y : cubeGrid ι n), dist (p n (gridLabel k x)) (p n (gridLabel k y)) =
      sumPlacedWires (gridLabel k x) (gridLabel k y)) :
    DoubledGridFamily ι (fun n ↦ p n gridCenter) where
  site n k x := p n (gridLabel k x)
  center _ _ := by simp [gridLabel]
  wire n k x y := (hprivate n k x y).trans (sumPlacedWires_gridLabel k x y)
  auxiliary n z hz := by
    refine ⟨p n (.inr ⟨z, hz⟩), ?_, fun k ↦ ?_⟩
    · exact (hupper ..).trans (by simp [sumPlacedWires, gridPlacement])
    · apply (hupper ..).trans
      have he : (1 / 2 : ℝ) • (2 : ℝ) • z = z := by rw [smul_smul]; norm_num
      simp only [sumPlacedWires, gridPlacement_gridLabel, he]
      cases k <;> simp [gridPlacement]

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GridPlacementSum
section
/-! # The three original diagonal prices of a family of grid labels -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
open MeasureTheory

section

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- The sum `a + b + c` on a binary diagonal, computed by the flat law in the original cube. -/
def sumPlacedDiagonal (S : Finset (DoubledGridSite ι n)) (hS : S.Nonempty) : ℝ :=
  meanWidth (S.image (gridPlacement none)) (hS.image _) +
    meanWidth (S.image (gridPlacement (some false))) (hS.image _) +
    meanWidth (S.image (gridPlacement (some true))) (hS.image _)

theorem sumPlacedDiagonal_pair (x y : DoubledGridSite ι n) :
    sumPlacedDiagonal {x,y} (Finset.insert_nonempty ..) = sumPlacedWires x y := by
  simp only [sumPlacedDiagonal, Finset.image_insert, Finset.image_singleton, meanWidth_pair, sumPlacedWires]

/-- In positive dimension the original cube has strictly positive diagonal price,
as required in the doubling theorem. Its corners include two distinct endpoints. -/
theorem innerCubeWidth_pos [Nonempty ι] : 0 < innerCubeWidth ι := by
  let a : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
  let b : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hne : a ≠ b := by
    intro he
    have h := congrArg (fun x : EuclideanSpace ℝ ι ↦ x (Classical.arbitrary ι)) he
    norm_num [a, b] at h
  have hsub : ({a,b} : Finset _) ⊆ coordinateCubeCorners ι 1 := by
    apply Finset.insert_subset_iff.mpr
    exact ⟨mem_coordinateCubeCorners_iff.mpr (fun _ ↦ Or.inl rfl),
      Finset.singleton_subset_iff.mpr (mem_coordinateCubeCorners_iff.mpr (fun _ ↦ Or.inr rfl))⟩
  have hmono : meanWidth {a,b} (Finset.insert_nonempty ..) ≤ innerCubeWidth ι := by
    unfold meanWidth innerCubeWidth
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    apply integral_mono (integrable_support _ _) (integrable_support _ _)
    intro u
    exact Finset.sup'_le _ _ (fun _ hx ↦ Finset.le_sup' _ (hsub hx))
  exact (dist_pos.mpr hne).trans_le ((meanWidth_pair a b) ▸ hmono)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GridPlacementWidth
section
/-! # Mean widths of the finite doubled-grid placements

In each active grid, the corner labels attain all vertices of the unit cube,
and the remaining labels stay inside their convex hull. In an inactive grid
every label is placed at zero.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open Set
open scoped Classical

section

variable (ι : Type*) [Fintype ι]

/-- Center and private labels of a grid in the finite doubling construction. -/
def gridLabels (n : ℕ) (k : Bool) : Finset (DoubledGridSite ι n) :=
  Finset.univ.image (gridLabel k)

/-- The common center and the corner labels of a single grid. -/
def cornerLabels (n : ℕ) (k : Bool) : Finset (DoubledGridSite ι n) :=
  insert gridCenter (Finset.univ.image (fun z : coordinateCubeCorners ι 1 ↦
    gridLabel k ⟨(2 : ℝ) • z.val, double_corner_mem_cubeGrid n z.property⟩))

theorem cornerLabels_nonempty (n : ℕ) (k : Bool) : (cornerLabels ι n k).Nonempty :=
  Finset.insert_nonempty _ _

theorem cornerLabels_subset_gridLabels (n : ℕ) (k : Bool) :
    cornerLabels ι n k ⊆ gridLabels ι n k := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | h
  · exact Finset.mem_image.mpr ⟨⟨0, zero_mem_cubeGrid ι n⟩, Finset.mem_univ _, by simp [gridLabel]⟩
  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp h
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem gridLabels_nonempty (n : ℕ) (k : Bool) : (gridLabels ι n k).Nonempty :=
  (cornerLabels_nonempty ι n k).mono (cornerLabels_subset_gridLabels ι n k)

private theorem gridPlacement_grid_mem (n : ℕ) (page : Option Bool) (k : Bool)
    {s : DoubledGridSite ι n} (hs : s ∈ gridLabels ι n k) :
    gridPlacement page s ∈ coordinateCube ι 1 := by
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hs
  rw [gridPlacement_gridLabel]
  split
  · intro j
    have hj := cubeGrid_subset ι n x.property j
    change -1 ≤ 1 / 2 * (x.val j) ∧ 1 / 2 * (x.val j) ≤ 1
    constructor <;> linarith [hj.1, hj.2]
  · intro j
    norm_num

private theorem corners_subset_placed (n : ℕ) {page : Option Bool} {k : Bool}
    (hpage : page = none ∨ page = some k) :
    coordinateCubeCorners ι 1 ⊆ (cornerLabels ι n k).image (gridPlacement page) := by
  intro z hz
  let x : cubeGrid ι n := ⟨(2 : ℝ) • z, double_corner_mem_cubeGrid n hz⟩
  refine Finset.mem_image.mpr ⟨gridLabel k x, ?_, ?_⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨z, hz⟩, Finset.mem_univ _, rfl⟩)
  · simp [x, hpage, smul_smul]

private theorem placed_width_of_corners_subset (n : ℕ) (page : Option Bool)
    (S : Finset (DoubledGridSite ι n)) (hS : S.Nonempty)
    (hc : coordinateCubeCorners ι 1 ⊆ S.image (gridPlacement page))
    (hs : ∀ s ∈ S, gridPlacement page s ∈ coordinateCube ι 1) :
    meanWidth (S.image (gridPlacement page)) (hS.image _) = innerCubeWidth ι := by
  classical
  have ht : ((S.image (gridPlacement page)) : Set _) ⊆
      convexHull ℝ (coordinateCubeCorners ι 1 : Set (EuclideanSpace ℝ ι)) := by
    rw [convexHull_coordinateCubeCorners (by norm_num : 0 ≤ (1 : ℝ))]
    intro x hx
    obtain ⟨s, h, rfl⟩ := Finset.mem_image.mp hx
    exact hs s h
  have he := meanWidth_union_of_subset_convexHull (coordinateCubeCorners_nonempty ι 1) ht
  convert! he using 1
  congr 1
  have eq := (Finset.union_eq_right.mpr hc).symm
  convert! eq using 1
  congr! 3

private theorem meanWidth_grid_subset (n : ℕ) (page : Option Bool) (k : Bool)
    (S : Finset (DoubledGridSite ι n)) (hS : S.Nonempty)
    (hcorner : cornerLabels ι n k ⊆ S) (hgrid : S ⊆ gridLabels ι n k) :
    meanWidth (S.image (gridPlacement page)) (hS.image _) =
      if page = none ∨ page = some k then innerCubeWidth ι else 0 := by
  split
  next h =>
    exact placed_width_of_corners_subset ι n page S hS
      ((corners_subset_placed ι n h).trans (Finset.image_mono _ hcorner))
      (fun _ hs ↦ gridPlacement_grid_mem ι n page k (hgrid hs))
  next h =>
    have he : S.image (gridPlacement page) = {0} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      have hz : ∀ s ∈ S, gridPlacement page s = 0 := by
        intro s hs
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (hgrid hs)
        simp [h]
      obtain ⟨s, hs⟩ := hS
      refine ⟨Finset.mem_image.mpr ⟨s, hs, hz s hs⟩, ?_⟩
      intro y hy
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
      exact hz t ht
    simp [he, meanWidth, support]

theorem meanWidth_gridLabels (n : ℕ) (page : Option Bool) (k : Bool) :
    meanWidth ((gridLabels ι n k).image (gridPlacement page)) ((gridLabels_nonempty ι n k).image _) =
      if page = none ∨ page = some k then innerCubeWidth ι else 0 :=
  meanWidth_grid_subset ι n page k _ (gridLabels_nonempty ι n k) (cornerLabels_subset_gridLabels ι n k) Finset.Subset.rfl

theorem meanWidth_cornerLabels (n : ℕ) (page : Option Bool) (k : Bool) :
    meanWidth ((cornerLabels ι n k).image (gridPlacement page)) ((cornerLabels_nonempty ι n k).image _) =
      if page = none ∨ page = some k then innerCubeWidth ι else 0 :=
  meanWidth_grid_subset ι n page k _ (cornerLabels_nonempty ι n k) Finset.Subset.rfl (cornerLabels_subset_gridLabels ι n k)

theorem meanWidth_gridLabels_union (n : ℕ) (page : Option Bool) :
    meanWidth ((gridLabels ι n false ∪ gridLabels ι n true).image (gridPlacement page))
      (((gridLabels_nonempty ι n false).mono Finset.subset_union_left).image _) = innerCubeWidth ι := by
  refine placed_width_of_corners_subset ι n page (gridLabels ι n false ∪ gridLabels ι n true) ((gridLabels_nonempty ι n false).mono Finset.subset_union_left) ?_ ?_
  · obtain ⟨k, hk⟩ : ∃ k, page = none ∨ page = some k := by cases page <;> simp
    apply (corners_subset_placed ι n hk).trans
    apply Finset.image_mono
    apply (cornerLabels_subset_gridLabels ι n k).trans
    cases k
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  · intro s hs
    rcases Finset.mem_union.mp hs with h | h
    · exact gridPlacement_grid_mem ι n page false h
    · exact gridPlacement_grid_mem ι n page true h

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GridLabelSets
section
/-! # The occupied labels for the private and joint doubled-grid tensors -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped Classical

section

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- Every doubled grid in positive dimension has a private noncentral site. -/
instance noncentralGrid_nonempty [Nonempty ι] : Nonempty (NoncentralGrid ι n) := by
  let z : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hz : z ∈ coordinateCubeCorners ι 1 :=
    mem_coordinateCubeCorners_iff.mpr (fun _ ↦ Or.inr rfl)
  refine ⟨⟨⟨(2 : ℝ) • z, double_corner_mem_cubeGrid n hz⟩, ?_⟩⟩
  intro h
  have := congrArg (fun x : EuclideanSpace ℝ ι ↦ x (Classical.arbitrary ι)) h
  norm_num [PiLp.smul_apply, z] at this

@[simp] theorem gridPlacement_center (page : Option Bool) :
    gridPlacement (n := n) (ι := ι) page gridCenter = 0 := rfl

@[simp] theorem gridPlacement_left (page : Option Bool) (b : NoncentralGrid ι n) :
    gridPlacement page (.inl (.inr (.inl b)) : DoubledGridSite ι n) =
      if page = none ∨ page = some false then (1 / 2 : ℝ) • (b.val : EuclideanSpace ℝ ι) else 0 := rfl

@[simp] theorem gridPlacement_right (page : Option Bool) (c : NoncentralGrid ι n) :
    gridPlacement page (.inl (.inr (.inr c)) : DoubledGridSite ι n) =
      if page = none ∨ page = some true then (1 / 2 : ℝ) • (c.val : EuclideanSpace ℝ ι) else 0 := rfl

@[simp] theorem gridPlacement_aux (page : Option Bool) (z : coordinateCubeCorners ι 1) :
    gridPlacement (n := n) page (.inr z) = if page = none then z.val else 0 := rfl

theorem mem_gridLabels_false_iff {s : DoubledGridSite ι n} :
    s ∈ gridLabels ι n false ↔ s = gridCenter ∨ ∃ b : NoncentralGrid ι n, s = .inl (.inr (.inl b)) := by
  simp only [gridLabels, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : (x : EuclideanSpace ℝ ι) = 0
    · exact Or.inl (by simp [gridLabel, hx])
    · exact Or.inr ⟨⟨x, hx⟩, by simp [gridLabel, hx]⟩
  · rintro (rfl | ⟨b, rfl⟩)
    · exact ⟨⟨0, zero_mem_cubeGrid ι n⟩, by simp [gridLabel]⟩
    · exact ⟨b.val, by simp [gridLabel, b.property]⟩

theorem mem_gridLabels_true_iff {s : DoubledGridSite ι n} :
    s ∈ gridLabels ι n true ↔ s = gridCenter ∨ ∃ c : NoncentralGrid ι n, s = .inl (.inr (.inr c)) := by
  simp only [gridLabels, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : (x : EuclideanSpace ℝ ι) = 0
    · exact Or.inl (by simp [gridLabel, hx])
    · exact Or.inr ⟨⟨x, hx⟩, by simp [gridLabel, hx]⟩
  · rintro (rfl | ⟨c, rfl⟩)
    · exact ⟨⟨0, zero_mem_cubeGrid ι n⟩, by simp [gridLabel]⟩
    · exact ⟨c.val, by simp [gridLabel, c.property]⟩

theorem mem_gridLabels_union_iff {s : DoubledGridSite ι n} :
    s ∈ gridLabels ι n false ∪ gridLabels ι n true ↔ ∃ t, s = .inl t := by
  rw [Finset.mem_union, mem_gridLabels_false_iff, mem_gridLabels_true_iff]
  rcases s with ((⟨⟩ | (b | c)) | o) <;> simp [gridCenter]

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.DoubledGridPrices
section
/-! # The diagonal prices in the finite doubled-grid construction

The inputs are the diagonal evaluations of the price selected by the doubling
theorem, after placement in a metric space preserving its wire distances. The
three old prices are written as the widths of their Euclidean placements. From
the private and joint equalities we compute the price of the fixed number of
corners and centers in every grid.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

section

/-- The diagonal consequences of doubling at `λ = 1`, for the three concrete
placements on the grids. Local distances are the binary wire prices. -/
structure DoubledGridPrices (ι : Type*) [Fintype ι] (X : ℕ → Type*) [∀ n, MetricSpace (X n)] where
  place : ∀ n, DoubledGridSite ι n → X n
  diagonal : ∀ n, Finset (X n) → ℝ
  wire : ∀ n x y, diagonal n {x, y} = dist x y
  mono : ∀ n ⦃S T⦄, S.Nonempty → S ⊆ T → diagonal n S ≤ diagonal n T
  submod : ∀ n, IntersectingSubmodular (diagonal n)
  upper : ∀ n (S : Finset (DoubledGridSite ι n)) (hS : S.Nonempty),
    diagonal n (S.image (place n)) ≤ sumPlacedDiagonal S hS
  private_eq : ∀ n k (S : Finset (DoubledGridSite ι n)) (hS : S.Nonempty), S ⊆ gridLabels ι n k →
    diagonal n (S.image (place n)) = sumPlacedDiagonal S hS
  joint_eq : ∀ n, let S := gridLabels ι n false ∪ gridLabels ι n true
    diagonal n (S.image (place n)) = sumPlacedDiagonal S ((gridLabels_nonempty ι n false).mono Finset.subset_union_left)

namespace DoubledGridPrices

variable {ι : Type*} [Fintype ι] {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    (P : DoubledGridPrices ι X)

/-- Realize the two finite, privately doubled grids and their auxiliary midpoints. -/
def family : DoubledGridFamily ι (fun n ↦ P.place n gridCenter) :=
  doubledGridFamilyOfWires P.place (by
    intro n s t
    have h := P.upper n {s,t} (Finset.insert_nonempty ..)
    simpa only [Finset.image_insert, Finset.image_singleton, P.wire, sumPlacedDiagonal_pair] using h)
    (by
      intro n k x y
      have hsub : {gridLabel k x, gridLabel k y} ⊆ gridLabels ι n k := by
        apply Finset.insert_subset_iff.mpr
        exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
          Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
      have h := P.private_eq n k _ (Finset.insert_nonempty ..) hsub
      simpa only [Finset.image_insert, Finset.image_singleton, P.wire, sumPlacedDiagonal_pair] using h)

theorem image_gridLabels (n : ℕ) (k : Bool) :
    (gridLabels ι n k).image (P.place n) = P.family.gridSites n k := by
  simp only [gridLabels, Finset.image_image, DoubledGridFamily.gridSites]
  rfl

theorem image_cornerLabels (n : ℕ) (k : Bool) :
    (cornerLabels ι n k).image (P.place n) = P.family.cornerSites n k := by
  simp only [cornerLabels, Finset.image_insert, Finset.image_image, DoubledGridFamily.cornerSites]
  rfl

/-- Each full private grid has twice the original cube price. -/
theorem grid_price (n : ℕ) (k : Bool) : P.diagonal n (P.family.gridSites n k) = 2 * innerCubeWidth ι := by
  rw [← P.image_gridLabels, P.private_eq n k _ (gridLabels_nonempty ι n k) Finset.Subset.rfl]
  cases k <;> simp [sumPlacedDiagonal, meanWidth_gridLabels] <;> ring

/-- The price of each private grid is attained on its center and corners. -/
theorem corner_price (n : ℕ) (k : Bool) : P.diagonal n (P.family.cornerSites n k) = 2 * innerCubeWidth ι := by
  rw [← P.image_cornerLabels, P.private_eq n k _ (cornerLabels_nonempty ι n k) (cornerLabels_subset_gridLabels ι n k)]
  cases k <;> simp [sumPlacedDiagonal, meanWidth_cornerLabels] <;> ring

/-- The doubled price of all grid indices is the sum of three full cube widths. -/
theorem grid_union_price (n : ℕ) :
    P.diagonal n (P.family.gridSites n false ∪ P.family.gridSites n true) = 3 * innerCubeWidth ι := by
  have h := P.joint_eq n
  simp only [Finset.image_union, P.image_gridLabels] at h
  rw [h, sumPlacedDiagonal, meanWidth_gridLabels_union, meanWidth_gridLabels_union, meanWidth_gridLabels_union]
  ring

/-- The mixed price is already attained by the two finite sets of corners and the shared center,
with the same number of labels for every mesh. -/
theorem corner_union_price (n : ℕ) :
    P.diagonal n (P.family.cornerSites n false ∪ P.family.cornerSites n true) = 3 * innerCubeWidth ι := by
  rw [← P.family.grid_union_price_eq_corner_union_price n (P.diagonal n) (P.submod n) (P.mono n)
    (fun k ↦ (P.corner_price n k).trans (P.grid_price n k).symm)]
  exact P.grid_union_price n

end DoubledGridPrices
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GridDiagonalFormat
section
/-! # The diagonal classes on the two grids used in doubling -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

section

open SiteTensor SiteTensor.BookFactors PermutationStretch

variable (F : Type*) [Field F]

private theorem grouped_support_of_range {A J : Type} [Fintype A] [Fintype J]
    (σ : A → J) (hσ : Function.Injective σ) (S : Finset J) (hS : ∀ j, j ∈ S ↔ ∃ a, j = σ a) :
    ofRaw ((Raw.diagonal S F (Fin 2)).group Subtype.val) =
      ofRaw ((Raw.diagonal A F (Fin 2)).group σ) := by
  let f (a : A) : S := ⟨σ a, (hS _).2 ⟨a, rfl⟩⟩
  let e := Equiv.ofBijective f ⟨fun _ _ h ↦ hσ (congrArg Subtype.val h), by
    intro ⟨j, hj⟩
    obtain ⟨a, rfl⟩ := (hS j).1 hj
    exact ⟨a, rfl⟩⟩
  exact ofRaw_eq_iff.mpr (Raw.grouped_diagonal_reindex F (Fin 2) e Subtype.val)

variable (ι : Type) [Fintype ι] (n : ℕ)

/-- The joint grid labels are precisely the book sites. Auxiliary sites have scalar slots. -/
theorem ofRaw_gridLabels_union_diagonal :
    ofRaw ((Raw.diagonal ↥(gridLabels ι n false ∪ gridLabels ι n true) F (Fin 2)).group Subtype.val) =
      classOfProduct (jointDiagonal F (NoncentralGrid ι n) (NoncentralGrid ι n) (coordinateCubeCorners ι 1)) := by
  apply (grouped_support_of_range F Sum.inl Sum.inl_injective _ (fun _ ↦ mem_gridLabels_union_iff)).trans
  apply (ofRaw_eq_iff.mpr (Raw.group_inl_equivalent _ _)).trans
  exact ofRaw_eq_iff.mpr ⟨Raw.withTrivial_restricts _ bookRaw_diagAll_equivalent.2,
    Raw.withTrivial_restricts _ bookRaw_diagAll_equivalent.1⟩

private def leftIndex {B C O : Type} : Unit ⊕ B → BookSite B C ⊕ O
  | .inl u => .inl (.inl u)
  | .inr b => .inl (.inr (.inl b))

private theorem leftIndex_injective {B C O : Type} : Function.Injective (@leftIndex B C O) := by
  rintro (u | b) (v | d) h <;> simp_all [leftIndex]

private theorem ofRaw_leftIndex_diagonal {B C O : Type} [Fintype B] [Fintype C] [Fintype O] :
    ofRaw ((Raw.diagonal (Unit ⊕ B) F (Fin 2)).group (@leftIndex B C O)) =
      classOfProduct ((privateDiagonal F B).left O C) := by
  let σ := @leftIndex B C O
  let T := (Raw.diagonal (Unit ⊕ B) F (Fin 2)).group σ
  let U := Raw.withTrivial O (bookRaw (placeB C (privateDiagonal F B).coeff))
  let e (i : BookSite B C ⊕ O) : T.Leg i ≃ U.Leg i := by
    rcases i with ((u | (b | c)) | o)
    · exact fiberAtEquiv σ (fun _ ↦ Fin 2) (.inl u) (fun _ h ↦ leftIndex_injective h)
    · exact fiberAtEquiv σ (fun _ ↦ Fin 2) (.inr b) (fun _ h ↦ leftIndex_injective h)
    · exact fiberEmptyEquiv σ (fun _ ↦ Fin 2) _ (by rintro (_ | _) <;> simp [σ, leftIndex])
    · exact fiberEmptyEquiv σ (fun _ ↦ Fin 2) _ (by rintro (_ | _) <;> simp [σ, leftIndex])
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro x
  let z (i : Unit ⊕ B) : Fin 2 := x (σ i) ⟨i, rfl⟩
  change (Raw.diagonal (Unit ⊕ B) F (Fin 2)).coeff z = diagonalCoeff (z (.inl ())) (fun b ↦ z (.inr b))
  rw [Raw.diagonal_coeff_at (.inl ()), diagonalCoeff]
  have hiff : (∀ i, z i = z (.inl ())) ↔ ∀ b, z (.inr b) = z (.inl ()) := by
    constructor
    · exact fun h b ↦ h (.inr b)
    · rintro h (⟨⟩ | b)
      · rfl
      · exact h b
  by_cases h : ∀ b, z (.inr b) = z (.inl ())
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun ht ↦ h (hiff.mp ht)), ite_eq_right h]

/-- The left grid labels are the common center and the sites of the first private diagonal. -/
theorem ofRaw_gridLabels_false_diagonal :
    ofRaw ((Raw.diagonal (gridLabels ι n false) F (Fin 2)).group Subtype.val) =
      classOfProduct ((privateDiagonal F (NoncentralGrid ι n)).left (coordinateCubeCorners ι 1)
        (NoncentralGrid ι n)) := by
  apply (grouped_support_of_range F leftIndex leftIndex_injective _ ?_).trans (ofRaw_leftIndex_diagonal F)
  intro j
  rw [mem_gridLabels_false_iff]
  constructor
  · rintro (rfl | ⟨b, rfl⟩)
    · exact ⟨.inl (), rfl⟩
    · exact ⟨.inr b, rfl⟩
  · rintro ⟨(⟨⟩ | b), rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨b, rfl⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end
