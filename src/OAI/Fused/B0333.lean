-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0318
import OAI.Fused.B0319
import OAI.Fused.B0043x0
import OAI.LinearAlgebra.SpectralBooks.Norm
import OAI.Fused.B0114x4
import OAI.Fused.B0042x3
import OAI.LinearAlgebra.SpectralBooks.Fermion.FermionCrossing
import OAI.Fused.B0132x0
import OAI.LinearAlgebra.SpectralBooks.WireRecursion
import OAI.Fused.B0167
import OAI.Fused.B0164
import OAI.Fused.B0097x0
import OAI.Fused.B0170
import OAI.Fused.B0133
import OAI.LinearAlgebra.SpectralBooks.SpectralBookTheorem
import OAI.Fused.B0201
import OAI.Fused.B0093x0
import OAI.LinearAlgebra.SpectralBooks.CopyLabelGroundField
import Mathlib.Algebra.Algebra.ZMod
import OAI.Fused.B0044
import OAI.Fused.B0045
import OAI.Fused.B0059
import OAI.Fused.B0036
import OAI.Fused.B0120
import OAI.Fused.B0144x2
import OAI.Fused.B0147
import OAI.Fused.B0090

-- SOURCE OAI.LinearAlgebra.SpectralBooks.Midpoint
section
/-! # Midpoint comparison in a spectral geodesic space

The blow-up at a midpoint supplies opposite rays and a third ray. The quadratic
distance law on its two sectors gives the midpoint inequality. At equality the
two original equal-parameter separation ratios already attained their infima.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction Set CurvatureBlowup

variable {X : Type*} [MetricSpace X]

/-- The midpoint estimate and its equality case for three segments out of a
midpoint, using the quadratic sector law in its pointed blow-up. -/
theorem midpoint_comparison_of_quadratic_blowup
    (hB : RadialBusemann X) {m x y z : X} (hsec : QuadraticRaySectors (Space m))
    {a b w : ℝ → X} (ha : IsSegment a m x) (hb : IsSegment b m y) (hw : IsSegment w m z)
    (hmx : dist m x = dist x y / 2) (hmy : dist m y = dist x y / 2) :
    2 * dist z m ^ 2 + dist x y ^ 2 / 2 ≤ dist z x ^ 2 + dist z y ^ 2 ∧
    (2 * dist z m ^ 2 + dist x y ^ 2 / 2 = dist z x ^ 2 + dist z y ^ 2 →
      ∀ s ∈ Icc (0 : ℝ) 1,
        dist (a s) (w s) = s * dist x z ∧ dist (b s) (w s) = s * dist y z) := by
  obtain ⟨c, hc, hcx, hcr, hcw⟩ := dist_pair hB ha hw
  obtain ⟨d, hd, hdy, hdr, hdw⟩ := dist_pair hB hb hw
  have hop (T : ℝ) (hT : 0 < T) : dist (ray ha T) (ray hb T) = 2 * T * dist m x := by
    rw [dist_opposite ha hb (fun _ hs ↦ opposite_segment_separation ha hb (by linarith) hs) hT.le]
    rw [hmx]
    ring
  have poly {p : X} {r : ℝ → X} (hr : IsSegment r m p) {e : ℝ}
      (he : ∀ t, 0 ≤ t → dist (ray hr t) (ray hw t) = t * e) :=
    hsec (ray hr) (ray hw) (dist m p) (dist m z) e (ray_zero hr hw)
      (fun _ _ hs ht ↦ dist_same hr hs ht) (fun _ _ hs ht ↦ dist_same hw hs ht) he
  have hbpoly := poly hb hdw
  rw [show dist m y = dist m x by linarith] at hbpoly
  have hmid := midpoint_bound_of_opposite_sectors (ray ha) (ray hb) (ray hw 1)
    (dist m x) (dist m z) c d hop (poly ha hcw) hbpoly
  rw [hmx] at hmid
  rw [dist_comm z m, dist_comm z x, dist_comm z y]
  have hc₂ := (sq_le_sq₀ hc dist_nonneg).mpr hcx
  have hd₂ := (sq_le_sq₀ hd dist_nonneg).mpr hdy
  refine ⟨by linarith, ?_⟩
  intro heq s hs
  have hceq : c = dist x z := by nlinarith
  have hdeq : d = dist y z := by nlinarith
  subst c d
  rcases eq_or_lt_of_le hs.1 with rfl | hspos
  · simp [ha.1, hb.1, hw.1]
  · exact ⟨le_antisymm (hB m x z a w ha hw s hs)
        (by simpa [mul_comm] using (le_div_iff₀ hspos).mp (hcr s ⟨hspos, hs.2⟩)),
      le_antisymm (hB m y z b w hb hw s hs)
        (by simpa [mul_comm] using (le_div_iff₀ hspos).mp (hdr s ⟨hspos, hs.2⟩))⟩

/-- Quadratic sectors at every tangent midpoint give the CAT(0) inequality
on every whole geodesic segment. -/
theorem catZero_of_quadratic_blowups (g : IsGeodesic X) (hB : RadialBusemann X)
    (hsec : ∀ o : X, QuadraticRaySectors (Space o)) : CATZero X := by
  apply catZero_of_segment_midpoint g
  intro γ x y hγ z
  let m := γ (1 / 2)
  have ht : (1 / 2 : ℝ) ∈ Icc 0 1 := by norm_num
  have hmx : dist m x = dist x y / 2 := by
    rw [dist_comm]
    simpa [m, div_eq_mul_inv, mul_comm] using hγ.dist_from_source ht
  have hmy : dist m y = dist x y / 2 := by
    have h := hγ.2.2 _ ht 1 (by norm_num)
    rw [hγ.2.1] at h
    norm_num at h
    simpa [m, div_eq_mul_inv, mul_comm] using h
  obtain ⟨a, ha⟩ := g m x
  obtain ⟨b, hb⟩ := g m y
  obtain ⟨w, hw⟩ := g m z
  have h := (midpoint_comparison_of_quadratic_blowup hB (hsec m) ha hb hw hmx hmy).1
  change dist z m ^ 2 ≤ _
  linarith

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Rigidity
section
/-! # From shifted crossing costs to spectral curvature

The shifted crossing bounds imply rigidity of the norm on every finite-dimensional
spectral normed patch. Applying rigidity to tangent sectors gives CAT(0) for
a geodesic spectral space satisfying Busemann comparison together with its blow-ups.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction

/-- The two crossed placements force the norm to come from a real inner product. -/
theorem ShiftedCrossingCost.innerProductSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (cost : ShiftedCrossingCost E) :
    Nonempty (InnerProductSpace ℝ E) := by
  cases subsingleton_or_nontrivial E with
  | inl h =>
    refine ⟨InnerProductSpace.ofNorm ℝ (fun a b ↦ ?_)⟩
    simp [Subsingleton.elim a 0, Subsingleton.elim b 0]
  | inr h =>
    apply innerProductSpace_of_dualBallParallelogramLe
    exact fun t u ht hu ↦ dualBall_crossingBound_of_smooth t u
      (fun _ _ _ _ hx hy hf hg ↦ cost.smooth_dual hx hy hf hg ht hu)

/-- A common start in Busemann's four-endpoint estimate gives radial contraction. -/
theorem SectorBusemann.radial {X : Type*} [MetricSpace X]
    (hB : SectorBusemann X) : RadialBusemann X := by
  intro o x y a b ha hb t ht
  have hf {p : X} {r : ℝ → X} (hr : IsSegment r o p) : SectorFraction o p (r t) t := by
    refine ⟨hr.dist_from_source ht, ?_⟩
    have hh := hr.2.2 t ht 1 (by norm_num)
    simpa [hr.2.1, abs_of_nonpos (sub_nonpos.mpr ht.2)] using hh
  simpa using hB o x o y (a t) (b t) t ht (hf ha) (hf hb)

variable {K X : Type*} [Field K] [MetricSpace X]

/-- A positively scaled realization of each finite configuration suffices for
norm rigidity in a spectral space, given the two-cut asymptotic price comparison. -/
theorem SpectralPlacementPrices.normRigidity_of_shiftedCost
    (P : SpectralPlacementPrices K X)
    (hc : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      SpectralPlacementPrices K E → ShiftedCrossingCost E) : ScaledSectorNormRigidity X := by
  intro E _ _ _ h
  obtain ⟨Q⟩ := spectralPrices_of_finite_scaled_models h P
  exact (hc E Q).innerProductSpace

/-- Whole-segment comparison follows from the crossed-wire cost test in each normed
space and Busemann convexity both in the space and in its infinitesimal rescalings. -/
theorem SpectralPlacementPrices.catZero_of_shiftedCost (P : SpectralPlacementPrices K X)
    (g : IsGeodesic X) (hB : SectorBusemann X)
    (hB' : ∀ o : X, SectorBusemann (CurvatureBlowup.Space o))
    (hc : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      SpectralPlacementPrices K E → ShiftedCrossingCost E) : CATZero X := by
  apply catZero_of_quadratic_blowups g hB.radial
  intro o
  apply quadraticRaySectors_of_normRigidity (CurvatureBlowup.isGeodesic g o) (hB' o)
  intro E _ _ _ hE
  let Q := Book.blowupSpectralPrices CurvatureBlowup.ultrafilter CurvatureBlowup.scale_pos o P
  obtain ⟨R⟩ := hE.spectralPrices Q
  exact (hc E R).innerProductSpace

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SectorEquality
section
/-! # The equality case of the squared midpoint inequality -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open HyperbolicObstruction Set

variable {X : Type*} [MetricSpace X]

/-- The closed sector spanned by two segments of unit parameter length has
Euclidean distances, with all coefficients fixed by the distances at the vertices. -/
def EuclideanSegmentSector (g : IsGeodesic X) (a b : ℝ → X) (m x z : X) : Prop :=
  ∀ p ∈ sectorDomain (Icc 0 1), ∀ q ∈ sectorDomain (Icc 0 1),
    dist (sectorMap g a b p) (sectorMap g a b q) ^ 2 =
      (p.1-q.1)^2 * dist m x ^ 2 + (p.2-q.2)^2 * dist m z ^ 2 +
      (p.1-q.1)*(p.2-q.2)*(dist m x ^ 2 + dist m z ^ 2 - dist x z ^ 2)

/-- At equality in the squared midpoint inequality, both sectors between the
midpoint-to-endpoint segments and the segment to the third point are Euclidean.
The conclusion also covers zero-length and collinear sides. -/
theorem euclideanSegmentSectors_of_midpoint_equality (g : IsGeodesic X)
    (hB : SectorBusemann X) (hX : ScaledSectorNormRigidity X)
    {m x y z : X} (hsec : QuadraticRaySectors (CurvatureBlowup.Space m))
    {a b w : ℝ → X} (ha : IsSegment a m x) (hb : IsSegment b m y) (hw : IsSegment w m z)
    (hmx : dist m x = dist x y / 2) (hmy : dist m y = dist x y / 2)
    (hsharp : 2 * dist z m ^ 2 + dist x y ^ 2 / 2 = dist z x ^ 2 + dist z y ^ 2) :
    EuclideanSegmentSector g a w m x z ∧ EuclideanSegmentSector g b w m y z := by
  have h := (midpoint_comparison_of_quadratic_blowup hB.radial hsec ha hb hw hmx hmy).2 hsharp
  have oneSector {u : X} {r : ℝ → X} (hr : IsSegment r m u)
      (hsep : ∀ t ∈ Icc (0 : ℝ) 1, dist (r t) (w t) = t * dist u z) :
      EuclideanSegmentSector g r w m u z := by
    intro p hp q hq
    exact sectorMap_triangle_dist_sq g hB hX zero_lt_one hr.2.2 hw.2.2
      (fun t ht ↦ (hsep t ht).trans (mul_comm _ _)) hp hq
  exact ⟨oneSector ha fun t ht ↦ (h t ht).1, oneSector hb fun t ht ↦ (h t ht).2⟩

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Curvature
section
/-! # Curvature of geodesic spectral spaces from the integral crossing identity -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open HyperbolicObstruction

variable {K X : Type*} [Field K] [MetricSpace X]

/-- The two rank bounds for the shifted crossing suffice for the whole CAT(0)
comparison in any geodesic space carrying spectral prices over the field. -/
theorem SpectralPlacementPrices.catZero_of_asymptoticFactorizations
    (P : SpectralPlacementPrices K X) (g : IsGeodesic X)
    (hc : ShiftedCrossing.AsymptoticFactorizations K) : CATZero X := by
  apply P.catZero_of_shiftedCost g P.sectorBusemann _
    (fun _ _ _ _ Q ↦ hc.shiftedCrossingCost Q)
  exact fun o ↦ (Book.blowupSpectralPrices CurvatureBlowup.ultrafilter CurvatureBlowup.scale_pos o
    P).sectorBusemann

/-- Entrywise stabilization of the integral fermion identity gives CAT(0) in
every characteristic, via integral matrix factorizations on the two cuts. -/
theorem SpectralPlacementPrices.catZero_of_truncatedIdentity
    (P : SpectralPlacementPrices K X) (g : IsGeodesic X)
    (hc : Fermion.TruncatedIdentity) : CATZero X :=
  P.catZero_of_asymptoticFactorizations g (Fermion.asymptoticFactorizations_of_truncated hc K)

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpectralAxisExtension
section
/-!
# Spectral axis extensions from curvature

The finite midpoint-extension theorem realizes each normalized point in one
complete geodesic spectral space. Curvature of that space suffices for
axis rigidity. Busemann convexity holds for its wires and for rescaled wires
in each blow-up, so the shifted crossing estimate supplies that curvature.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open SiteTensor HyperbolicObstruction

/-- The geodesic extension at scale one preserves the original normalized
point on every tensor on the marked sites. -/
theorem hasSpectralAxisExtensions_of_curvature (K : Type*) [Field K]
    (curv : ∀ (X : Type) [MetricSpace X] [CompleteSpace X], SpectralPlacementPrices K X →
      IsGeodesic X → CATZero X) (D : ℕ) : HasSpectralAxisExtensions.{0} K D := by
  intro φ
  obtain ⟨X, metric, P, y, hc, hg, _, hp⟩ :=
    SpectralPlacementPrices.realize_finite_point_geodesic φ 1 zero_le_one
  let := metric
  let := hc
  refine ⟨X, metric, curv X P hg, P, y, ?_⟩
  intro T _
  have hclass := ofRaw_eq_iff.mpr (Raw.group_id_equivalent T)
  simpa only [Function.comp_id, rawLogPrice, one_mul, hclass] using hp T id

/-- Shifted crossing costs force the curvature needed by every axis
extension. The same synchronized wire estimate applies in each blow-up. -/
theorem hasSpectralAxisExtensions_of_shiftedCost (K : Type*) [Field K]
    (cost : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      SpectralPlacementPrices K E → ShiftedCrossingCost E)
    (D : ℕ) : HasSpectralAxisExtensions.{0} K D := by
  apply hasSpectralAxisExtensions_of_curvature
  intro X _ _ P hg
  apply P.catZero_of_shiftedCost hg P.sectorBusemann _ cost
  intro o
  exact (Book.blowupSpectralPrices CurvatureBlowup.ultrafilter CurvatureBlowup.scale_pos o P).sectorBusemann

universe u

/-- Reduction of the characteristic-wise conclusion to shifted crossing
cost, the Student test for spectral flats, and border stretch for profiled
shortenings. All finite-point extensions are constructed over the same field. -/
theorem characteristicAlternative_of_shiftedCost (K : Type*) [Field K] (p : ℕ) [CharP K p]
    (cost : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      SpectralPlacementPrices K E → ShiftedCrossingCost E)
    (flatTest : ∀ D : ℕ, 2 ≤ D → Nonempty (SpectralPlacementPrices K (EuclideanSpace ℝ (Fin D))) →
      StudentMatrixTest K D)
    (borderStretch : ∀ D : ℕ, 2 ≤ D → Crossing.HasProfileShortening K D →
      ∃ ε : ℝ, 0 < ε ∧ SignedWitnessHardness K ε) : CharacteristicAlternative.{u} p :=
  characteristicAlternative_of_spectral_extensions K p
    (fun D _ => hasSpectralAxisExtensions_of_shiftedCost K cost D) flatTest borderStretch

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Theorem
section
/-! # Shifted crossings, norm rigidity and spectral CAT(0) extensions -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open HyperbolicObstruction

namespace Fermion

/-- Integral shifted crossing identity on every finite state entry. -/
theorem truncatedIdentity : TruncatedIdentity :=
  truncatedIdentity_of_laurent laurentCrossingIdentity

/-- The integral factorization yields the two shifted crossing ranks over every field. -/
theorem asymptoticFactorizations (K : Type*) [Field K] : ShiftedCrossing.AsymptoticFactorizations K :=
  asymptoticFactorizations_of_truncated truncatedIdentity K

end Fermion

universe u
variable {K : Type*} [Field K] {X : Type u} [MetricSpace X]

/-- Realizing each finite subset of one nonempty open patch up to scale
forces the norm to be induced by an inner product (the manuscript's norm rigidity lemma). -/
theorem HasFiniteSpectralRealizationsOn.innerProductSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (h : HasFiniteSpectralRealizationsOn K U) (hne : U.Nonempty) (ho : IsOpen U) :
    Nonempty (InnerProductSpace ℝ E) := by
  obtain ⟨Q⟩ := (h.univ_of_open hne ho).prices
  exact ((Fermion.asymptoticFactorizations K).shiftedCrossingCost Q).innerProductSpace

/-- Each finite-dimensional normed space whose finite configurations occur up to scale
in a spectral space has a norm induced by an inner product. -/
theorem SpectralPlacementPrices.normRigidity (P : SpectralPlacementPrices K X) :
    ScaledSectorNormRigidity X :=
  P.normRigidity_of_shiftedCost (fun _ _ _ _ Q ↦ (Fermion.asymptoticFactorizations K).shiftedCrossingCost Q)

/-- The squared midpoint inequality and its whole-segment CAT(0) consequence
hold in any geodesic spectral space over an arbitrary field. -/
theorem SpectralPlacementPrices.catZero (P : SpectralPlacementPrices K X) (g : IsGeodesic X) :
    CATZero X :=
  P.catZero_of_truncatedIdentity g Fermion.truncatedIdentity

/-- Equality in the squared midpoint inequality forces both sectors in the
original spectral space to have the distances of their Euclidean models. -/
theorem SpectralPlacementPrices.sectors_of_midpoint_equality (P : SpectralPlacementPrices K X)
    (g : IsGeodesic X) {m x y z : X} {a b w : ℝ → X}
    (ha : IsSegment a m x) (hb : IsSegment b m y) (hw : IsSegment w m z)
    (hmx : dist m x = dist x y / 2) (hmy : dist m y = dist x y / 2)
    (hsharp : 2 * dist z m ^ 2 + dist x y ^ 2 / 2 = dist z x ^ 2 + dist z y ^ 2) :
    EuclideanSegmentSector g a w m x z ∧ EuclideanSegmentSector g b w m y z := by
  let Q := Book.blowupSpectralPrices CurvatureBlowup.ultrafilter CurvatureBlowup.scale_pos m P
  apply euclideanSegmentSectors_of_midpoint_equality g P.sectorBusemann P.normRigidity _
    ha hb hw hmx hmy hsharp
  apply quadraticRaySectors_of_normRigidity (CurvatureBlowup.isGeodesic g m) Q.sectorBusemann
  intro E _ _ _ model
  obtain ⟨R⟩ := model.spectralPrices Q
  exact ((Fermion.asymptoticFactorizations K).shiftedCrossingCost R).innerProductSpace

/-- A spectral space has a complete CAT(0) extension preserving all its placement prices. -/
theorem SpectralPlacementPrices.exists_complete_catZero_extension (P : SpectralPlacementPrices K X) :
    ∃ (Y : Type u) (_ : MetricSpace Y) (Q : SpectralPlacementPrices K Y),
      Nonempty (PriceEmbedding P Q) ∧ CompleteSpace Y ∧ CATZero Y := by
  obtain ⟨Y, met, Q, e, hY, hg⟩ := P.exists_complete_geodesic_extension_unpointed
  exact ⟨Y, met, Q, e, hY, Q.catZero hg⟩

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.FinitePlaneCriterion
section
/-!
# The plane side of the spectral tree-or-plane alternative

The four-point defect is measured at an actual normalized point of the
finite-party tensor spectrum. Its complete geodesic realization is CAT(0).
The geometric non-tree implication produces a Euclidean spectral plane, and
the price of every fixed tensor is convex in the tuple of all its positions.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open SiteTensor

/-- A characteristic is on the plane side when some finite tensor spectrum in
that characteristic violates the four-point condition of a tree metric. -/
def HasNonTreeWireMetric (K : Type*) [Field K] : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J)
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (a b z w : J),
    let d := rawWireDistance φ 1
    max (d a z + d b w) (d a w + d b z) < d a b + d z w

/-- A single finite non-tree wire metric gives a jointly convex spectral
price system on the whole Euclidean plane, over its original field. -/
theorem exists_jointly_convex_spectral_plane {K : Type*} [Field K]
    (h : HasNonTreeWireMetric K) :
    ∃ P : SpectralPlacementPrices K (EuclideanSpace ℝ (Fin 2)),
      ∀ {I : Type} [Fintype I] (T : Raw.{0} I K), ConvexOn ℝ Set.univ (P.price T) := by
  obtain ⟨J, _, _, φ, a, b, z, w, hbad⟩ := h
  obtain ⟨Y, _, P, p, _, hg, hdist, _⟩ :=
    SpectralPlacementPrices.realize_finite_point_geodesic φ 1 zero_le_one
  obtain ⟨Q⟩ := spectralPlane_of_fourPointDefect P (P.catZero hg) (p a) (p b) (p z) (p w)
    (by simpa only [hdist] using hbad)
  exact ⟨Q, fun T ↦ Q.convexOn_price T⟩

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StudentTestFromFlat
section
/-! # The characteristic alternative from spectral curvature and border stretch -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open HyperbolicObstruction

/-- The finite Student matrix inequality in dimension `D` follows from a
spectral Euclidean `D`-flat using curvature in the doubled-space construction. -/
theorem studentMatrixTest_of_spectral_flat (K : Type) [Field K]
    (hCN : ∀ (X : Type) [MetricSpace X] [CompleteSpace X], SpectralPlacementPrices K X →
      IsGeodesic X → CATZero X)
    {D : ℕ} (hD : 2 ≤ D) (flat : Nonempty (SpectralPlacementPrices K (EuclideanSpace ℝ (Fin D)))) :
    StudentMatrixTest K D := by
  obtain _ | q := D
  · omega
  obtain ⟨P⟩ := flat
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSuccEquiv q).symm
  obtain ⟨Q⟩ := exists_book_prices_of_flat (P.pullback e e.isometry) hCN
  exact studentMatrixTest_of_spectral_book K (by omega) Q

universe u

/-- The complete geodesic extension supplies the missing-flat branch, while
a spectral flat supplies the finite Student inequality. Border stretch is
used on exactly the field and profiled shorter crossing produced here. -/
theorem characteristicAlternative_of_spectral_curvature (K : Type) [Field K] (p : ℕ)
    [CharP K p]
    (hCN : ∀ (X : Type) [MetricSpace X] [CompleteSpace X], SpectralPlacementPrices K X →
      IsGeodesic X → CATZero X)
    (borderStretch : ∀ D : ℕ, 2 ≤ D → Crossing.HasProfileShortening K D →
      ∃ ε : ℝ, 0 < ε ∧ SignedWitnessHardness K ε) : CharacteristicAlternative.{u} p :=
  characteristicAlternative_of_spectral_extensions K p
    (fun D _ => hasSpectralAxisExtensions_of_curvature K hCN D)
    (fun _ hD => studentMatrixTest_of_spectral_flat K hCN hD) borderStretch

/-- The integral truncated crossing identity and border stretch for profiled
shortenings suffice over every characteristic. -/
theorem characteristicAlternative_of_truncatedIdentity (K : Type) [Field K] (p : ℕ)
    [CharP K p] (hcross : Fermion.TruncatedIdentity)
    (borderStretch : ∀ D : ℕ, 2 ≤ D → Crossing.HasProfileShortening K D →
      ∃ ε : ℝ, 0 < ε ∧ SignedWitnessHardness K ε) : CharacteristicAlternative.{u} p :=
  characteristicAlternative_of_spectral_curvature K p
    (fun _ _ _ Q hg => Q.catZero_of_truncatedIdentity hg hcross) borderStretch

/-- The companion's border stretch theorem is sufficient for the characteristic-wise
alternative. The finite spectral geometry, Student test, profiled shortening and transfer from
one reference field to all fields of the characteristic are included in the reduction. -/
theorem characteristicAlternative_of_borderStretch (K : Type) [Field K] (p : ℕ) [CharP K p]
    (borderStretch : ∀ D : ℕ, 2 ≤ D → Crossing.HasProfileShortening K D →
      ∃ ε : ℝ, 0 < ε ∧ SignedWitnessHardness K ε) : CharacteristicAlternative.{u} p :=
  characteristicAlternative_of_truncatedIdentity K p Fermion.truncatedIdentity borderStretch

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.TreeProfileShortening
section
/-! # Profile shortening in the tree case

The four corners of a unit square violate the tree four-point inequality.
The diagonal normalization transfers this strict inequality to a single
finite spectral point. Consequently the tree case lacks a spectral plane
and gives a profile shortening of the two-dimensional crossing.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open SiteTensor

noncomputable section

/-- A square of a spectral plane gives a finite non-tree wire metric over the same field. -/
theorem hasNonTreeWireMetric_of_spectralPlane {K : Type*} [Field K]
    (P : SpectralPlacementPrices K (EuclideanSpace ℝ (Fin 2))) : HasNonTreeWireMetric K := by
  let p : Fin 2 × Fin 2 ↪ EuclideanSpace ℝ (Fin 2) :=
    ⟨fun x ↦ WithLp.toLp 2 ![(x.1 : ℝ), (x.2 : ℝ)], by
      intro x y h
      apply Prod.ext <;> apply Fin.ext
      · have hx : (x.1 : ℝ) = (y.1 : ℝ) := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
        exact_mod_cast hx
      · have hx : (x.2 : ℝ) = (y.2 : ℝ) := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
        exact_mod_cast hx⟩
  obtain ⟨φ, hpos, hprice⟩ := P.normalized_group p
  let c := P.price (Raw.diagonal (Fin 2 × Fin 2) K (Fin 2)) p
  have hc : 0 < c := hpos
  let W := Raw.diagonal (Fin 2) K (Fin 2)
  have hW : W.coeff ≠ 0 := by
    intro h
    have h0 := congrFun h (fun _ ↦ (0 : Fin 2))
    change (Raw.diagonal (Fin 2) K (Fin 2)).coeff (fun _ ↦ (0 : Fin 2)) = (0 : K) at h0
    rw [Raw.diagonal_coeff_at (0 : Fin 2)] at h0
    simp at h0
  have hdist (i j : Fin 2 × Fin 2) : c * rawWireDistance φ 1 i j = dist (p i) (p j) := by
    have h := (hprice ![i, j] W hW).symm.trans (P.wire (p ∘ ![i, j]))
    simpa only [rawWireDistance, rawLogPrice, one_mul, c, W, Function.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using h
  refine ⟨Fin 2 × Fin 2, inferInstance, inferInstance, φ, (0, 0), (1, 1), (0, 1), (1, 0), ?_⟩
  dsimp only
  apply (mul_lt_mul_iff_of_pos_left hc).mp
  rw [mul_max_of_nonneg _ _ hc.le]
  simp only [mul_add, hdist, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  have hx (i : Fin 2 × Fin 2) : (p i).ofLp 0 = (i.1 : ℝ) := rfl
  have hy (i : Fin 2 × Fin 2) : (p i).ofLp 1 = (i.2 : ℝ) := rfl
  norm_num [hx, hy, Real.dist_eq]
  nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num), Real.sqrt_nonneg 2]

/-- A field with exclusively tree wire metrics admits profile shortening in dimension two. -/
theorem hasProfileShortening_of_tree {K : Type*} [Field K] (tree : ¬ HasNonTreeWireMetric K) :
    Crossing.HasProfileShortening K 2 := by
  obtain ⟨m, hm, h⟩ := shortenedCrossing_of_no_flat K (D := 2) (by norm_num)
    (hasSpectralAxisExtensions_of_curvature K (fun _ _ _ P hg ↦ P.catZero hg) 2)
    (fun ⟨P⟩ ↦ tree (hasNonTreeWireMetric_of_spectralPlane P))
  exact h.hasProfileShortening (by norm_num) hm

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.TreeFourPoint
section
/-! # The four-point condition for finite wire prices

A violation at a normalized point persists in its geodesic spectral
realization. Curvature then produces a spectral Euclidean plane.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SiteTensor

variable {K : Type*} [Field K] {I : Type} [Fintype I] [Nonempty I]

/-- On the tree side, the sum on the two crossing pairs is at most the
larger of the sums on the two side matchings. -/
theorem rawWireDistance_fourPoint_of_tree (tree : ¬ HasNonTreeWireMetric K)
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop)) (a b c d : I) :
    rawWireDistance φ 1 a c + rawWireDistance φ 1 b d ≤
      max (rawWireDistance φ 1 a b + rawWireDistance φ 1 c d)
          (rawWireDistance φ 1 a d + rawWireDistance φ 1 b c) := by
  apply le_of_not_gt
  intro h
  apply tree
  refine ⟨I, inferInstance, inferInstance, φ, a, c, b, d, ?_⟩
  simpa only [rawWireDistance_symm φ 1 c b] using h

/-- Over a field admitting no spectral Euclidean plane, the binary wire
distances of each finite normalized point satisfy the tree four-point inequality. -/
theorem rawWireDistance_fourPoint_of_no_plane
    (noPlane : ¬ Nonempty (SpectralPlacementPrices K (EuclideanSpace ℝ (Fin 2))))
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop)) (a b c d : I) :
    rawWireDistance φ 1 a c + rawWireDistance φ 1 b d ≤
      max (rawWireDistance φ 1 a b + rawWireDistance φ 1 c d)
          (rawWireDistance φ 1 a d + rawWireDistance φ 1 b c) := by
  exact rawWireDistance_fourPoint_of_tree
    (fun h ↦ noPlane ⟨(exists_jointly_convex_spectral_plane h).choose⟩) φ a b c d

/-- Absence of a spectral plane gives ordinary tree straightening of a packet
of parallel crossing bits, at every positive tolerance. -/
theorem exists_wire_packet_of_no_plane
    (noPlane : ¬ Nonempty (SpectralPlacementPrices K (EuclideanSpace ℝ (Fin 2))))
    (a b c d : I) {σ : ℝ} (hσ : 0 < σ) : HasWirePacket K a b c d σ :=
  exists_tree_wire_packet K a b c d
    (fun φ ↦ rawWireDistance_fourPoint_of_no_plane noPlane φ a b c d) hσ

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.WireMetricBaseChange
section
/-! # Characteristic invariance of the tree four-point condition

Restriction and extension of a spectral point preserve its entire matrix of
binary wire distances. In particular a witness over the algebraic closure of
the prime field gives a witness over each field of that characteristic.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open SiteTensor

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Pullback along the field map preserves every binary wire distance. -/
theorem rawWireDistance_pullbackSpectrum {J : Type} [Fintype J] [Nonempty J]
    (ψ : normalizedSpectrum (S := TensorClass.{0} J L) (· ≤ ·)) (c : ℝ) (s t : J) :
    rawWireDistance (pullbackSpectrum (algebraMap K L) ψ) c s t = rawWireDistance ψ c s t := by
  simp only [rawWireDistance, rawLogPrice, pullbackSpectrum_apply, mapScalars_ofRaw,
    Raw.mapScalars_group_diagonal]

/-- A non-tree witness exists over the extension precisely when one exists
over the ground field. Both directions keep the same finite set of sites. -/
theorem hasNonTreeWireMetric_baseChange (K L : Type*) [Field K] [Field L] [Algebra K L] :
    HasNonTreeWireMetric K ↔ HasNonTreeWireMetric L := by
  constructor
  · rintro ⟨J, _, _, φ, a, b, z, w, h⟩
    obtain ⟨ψ, hψ⟩ := exists_spectrum_mapScalars (K := L) φ
    have heq : pullbackSpectrum (algebraMap K L) ψ = φ := Subtype.ext (funext hψ)
    refine ⟨J, inferInstance, inferInstance, ψ, a, b, z, w, ?_⟩
    simpa only [← heq, rawWireDistance_pullbackSpectrum] using h
  · rintro ⟨J, _, _, ψ, a, b, z, w, h⟩
    refine ⟨J, inferInstance, inferInstance, pullbackSpectrum (algebraMap K L) ψ, a, b, z, w, ?_⟩
    simpa only [rawWireDistance_pullbackSpectrum] using h

/-- The tree four-point condition on normalized spectral points is a property
of the characteristic, including in characteristic zero. -/
theorem hasNonTreeWireMetric_iff_of_ringChar_eq {K L : Type*} [Field K] [Field L]
    (hchar : ringChar K = ringChar L) : HasNonTreeWireMetric K ↔ HasNonTreeWireMetric L := by
  by_cases hzero : ringChar K = 0
  · let : CharZero K := (CharP.ringChar_zero_iff_CharZero K).mp hzero
    let : CharZero L := (CharP.ringChar_zero_iff_CharZero L).mp (hchar.symm.trans hzero)
    exact (hasNonTreeWireMetric_baseChange ℚ K).symm.trans (hasNonTreeWireMetric_baseChange ℚ L)
  · let : Fact (ringChar K).Prime :=
      ⟨(CharP.char_is_prime_or_zero K (ringChar K)).resolve_right hzero⟩
    let : CharP L (ringChar K) := ringChar.eq_iff.mp hchar.symm
    let : Algebra (ZMod (ringChar K)) K := ZMod.algebra _ _
    let : Algebra (ZMod (ringChar K)) L := ZMod.algebra _ _
    exact (hasNonTreeWireMetric_baseChange (ZMod (ringChar K)) K).symm.trans
      (hasNonTreeWireMetric_baseChange (ZMod (ringChar K)) L)

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ChordGraph.NoPlaneChordPacket
section
/-! # Uncrossing graph tensors over a field with no spectral plane -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace ChordGraph

open SiteTensor
open scoped BigOperators

variable {k : ℕ} (K : Type*) [Field K] [Nonempty (Fin k)] {a b c d : Fin k}

/-- Absence of a spectral plane supplies a graph uncrossing packet with
arbitrarily small overhead per bit. -/
theorem exists_chord_packet_of_no_plane
    (noPlane : ¬ Nonempty (SpectralPlacementPrices K (EuclideanSpace ℝ (Fin 2))))
    (hab : a < b) (hbc : b < c) (hcd : c < d) {σ : ℝ} (hσ : 0 < σ) :
    ∃ m : ℕ, 0 < m ∧ ∃ L : ℕ, (L : ℝ) ≤ (2 : ℝ) ^ (σ * m) ∧
      ∃ u v : Fin L → ℕ, (∀ l, u l + v l = m) ∧
        graphClass K (m • crossing hab hbc hcd) ≤
          ∑ l, graphClass K (u l • parallel hab hbc hcd + v l • nested hab hbc hcd) :=
  chord_packet_of_wire_packet K hab hbc hcd (exists_wire_packet_of_no_plane noPlane a b c d hσ)

end ChordGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ChordGraph.ChordStraightening
section
/-!
# Straightening a graph of wires in cyclic order

Choose a packet width for each of the finitely many alternating quadruples.
While two crossing chords carry a packet, straighten it. The sum of the two
cyclic arc lengths' products, weighted by the bit widths, drops by at least
the packet width in each branch. Expanding the bounded-width remainder
costs a constant depending only on the number of sites and the tolerance.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped BigOperators Classical
noncomputable section

namespace ChordGraph

open SiteTensor

variable {k : ℕ} {K : Type*} [Field K] [Nonempty (Fin k)]

/-- Four distinct polygon vertices listed in cyclic order. -/
abbrev Quad (k : ℕ) :=
  {p : Fin k × Fin k × Fin k × Fin k // p.1 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2}

/-- The direct-sum class comparison for an arbitrary integer-width wiring.
The exponent has the specified slope for *every* graph, with an additive
constant independent of its widths. -/
theorem straighten_classes (hpacket : ∀ (q : Quad k) (σ : ℝ), 0 < σ →
      HasWirePacket K q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 σ)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℕ, ∀ g : Widths k, ∃ (L : ℕ) (terms : Fin L → Widths k),
      (L:ℝ) ≤ (2:ℝ)^(η * total g + C) ∧
      (∀ l, Noncrossing (terms l) ∧ ∀ i, load i (terms l) ≤ load i g) ∧
      graphClass K g ≤ ∑ l, graphClass K (terms l) := by
  classical
  let M : ℕ := k*k+1
  let σ := η / M
  have hM : (0:ℝ) < (M:ℝ) := by dsimp [M]; positivity
  have hσ : 0 < σ := div_pos hη hM
  choose m hm L hL u v huv hcomp using fun q : Quad k =>
    chord_packet_of_wire_packet K q.property.1 q.property.2.1 q.property.2.2 (hpacket q σ hσ)
  let B := ∑ q, m q
  let C := Fintype.card (Chord k) * B
  refine ⟨C, fun g => ?_⟩
  let bounded (y x : Widths k) := ∀ i, load i y ≤ load i x
  have expand (x : Widths k) :
      (∃ (L : ℕ) (t : Fin L → Widths k), (L:ℝ) ≤ (2:ℝ)^(C:ℝ) ∧
        (∀ j, Noncrossing (t j) ∧ bounded (t j) x) ∧ graphClass K x ≤ ∑ i, graphClass K (t i)) ∨
      (∃ d : ℕ, 0 < d ∧ ∃ (L : ℕ) (t : Fin L → Widths k), (L:ℝ) ≤ (2:ℝ)^(σ*d) ∧
        (∀ j, potential (t j) + d ≤ potential x ∧ bounded (t j) x) ∧
        graphClass K x ≤ ∑ i, graphClass K (t i)) := by
    by_cases done : ∀ {a b c d : Fin k} (hab : a < b) (hbc : b < c) (hcd : c < d),
        ¬(B ≤ x (edge a c (hab.trans hbc)) ∧ B ≤ x (edge b d (hbc.trans hcd)))
    · left
      obtain ⟨s,b,hx,hsmall,hgood,hload⟩ := split_of_no_large_crossing x B done
      refine ⟨2^total s, fun _ => b, ?_, fun _ => ⟨hgood, hload⟩, ?_⟩
      · rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
        exact pow_le_pow_right₀ (by norm_num) hsmall
      · rw [hx, graphClass_add]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
          Nat.cast_ofNat]
        apply mul_mono _ le_rfl
        simpa using graphClass_le K s
    · right
      push Not at done
      obtain ⟨a,b,c,d,hab,hbc,hcd,hac,hbd⟩ := done
      let q : Quad k := ⟨(a,b,c,d),hab,hbc,hcd⟩
      have hwidth : m q ≤ B := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ q)
      obtain ⟨r, hr⟩ := exists_peel_crossing x hab hbc hcd (m q)
        (hwidth.trans hac) (hwidth.trans hbd)
      let child (j : Fin (L q)) := r + (u q j • parallel hab hbc hcd + v q j • nested hab hbc hcd)
      refine ⟨m q, hm q, L q, child, hL q, fun j => ⟨?_, ?_⟩, ?_⟩
      · have hu := Nat.mul_le_mul_left (u q j) (potential_parallel_lt_crossing hab hbc hcd)
        have hv := Nat.mul_le_mul_left (v q j) (potential_nested_lt_crossing hab hbc hcd)
        rw [hr]
        simp only [child, map_add, map_nsmul, nsmul_eq_mul]
        rw [← huv q j]
        nlinarith only [hu,hv]
      · intro i
        rw [hr]
        simp only [child, map_add, map_nsmul, nsmul_eq_mul, load_parallel_eq_crossing,
          load_nested_eq_crossing, ← huv q j]
        simp [add_mul]
      · rw [hr, graphClass_add]
        calc
          _ ≤ graphClass K r * ∑ j, graphClass K
              (u q j • parallel hab hbc hcd + v q j • nested hab hbc hcd) :=
            mul_mono le_rfl (hcomp q)
          _ = _ := by simp [Finset.mul_sum, child]
  obtain ⟨n, terms, hn, hgood, hc⟩ := straightening_count_of_steps (graphClass K) potential
    Noncrossing bounded (fun h g i => (h i).trans (g i)) hσ.le expand g
  refine ⟨n, terms, hn.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_), hgood, hc⟩
  apply add_le_add_left
  calc
    σ * (potential g : ℝ) ≤ σ * ((M:ℝ) * (total g:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hσ.le
      exact_mod_cast (potential_le_total g).trans (Nat.mul_le_mul_right (total g) (by dsimp [M]; omega))
    _ = _ := by dsimp [σ]; field_simp

/-- Apply the local restricting maps to obtain the actual ordinary coefficient
sum in any given representative. No local coordinate outside the polygon
may be changed jointly with another site. -/
theorem straighten_in_format (hpacket : ∀ (q : Quad k) (σ : ℝ), 0 < σ →
      HasWirePacket K q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 σ)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℕ, ∀ (g : Widths k) (R : Raw.{0} (Fin k) K), ofRaw R = graphClass K g →
      ∃ (L : ℕ) (terms : Fin L → Widths k) (z : Fin L → (∀ i, R.Leg i) → K),
        (L:ℝ) ≤ (2:ℝ)^(η * total g + C) ∧ R.coeff = ∑ l, z l ∧
        ∀ l, Noncrossing (terms l) ∧ (∀ i, load i (terms l) ≤ load i g) ∧
          ofRaw {R with coeff := z l} ≤ graphClass K (terms l) := by
  obtain ⟨C, hC⟩ := straighten_classes hpacket hη
  refine ⟨C, fun g R hR => ?_⟩
  obtain ⟨L, terms, hL, hterms, hsum⟩ := hC g
  obtain ⟨z, hz, hle⟩ := images_of_le_sum R _ (hR.le.trans hsum)
  exact ⟨L, terms, z, hL, hz, fun l => ⟨(hterms l).1, (hterms l).2, hle l⟩⟩

/-- Tree-side straightening over the ground field, stated with the actual
ordinary sum in the chosen local coordinate spaces. -/
theorem straighten_of_no_plane
    (noPlane : ¬ Nonempty (SpectralPlacementPrices K (EuclideanSpace ℝ (Fin 2)))) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℕ, ∀ (g : Widths k) (R : Raw.{0} (Fin k) K), ofRaw R = graphClass K g →
      ∃ (L : ℕ) (terms : Fin L → Widths k) (z : Fin L → (∀ i, R.Leg i) → K),
        (L:ℝ) ≤ (2:ℝ)^(η * total g + C) ∧ R.coeff = ∑ l, z l ∧
        ∀ l, Noncrossing (terms l) ∧ (∀ i, load i (terms l) ≤ load i g) ∧
          ofRaw {R with coeff := z l} ≤ graphClass K (terms l) :=
  straighten_in_format (fun q _ hσ =>
    exists_wire_packet_of_no_plane noPlane q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 hσ) hη

end ChordGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BoundedPatchReplacementMaps
section
/-! # Uniform straightening maps for a bounded patch

The field matrices in a straightening identity are chosen before the entries of the
patch are supplied. Transposing a matrix into a corner table preserves its physical
label. The entries after transposition are linear formulas in the original entries.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

section

open SiteTensor

/-- Apply given local matrices by transposition at the table pairing. -/
theorem tablePairing_transpose {V F R : Type*} [Fintype V] [CommSemiring F] [CommSemiring R]
    (h : F →+* R) {A B : V → Type*} [∀ v, Fintype (A v)] [∀ v, Fintype (B v)]
    (Y : (∀ v, B v) → F) (X : (∀ v, A v) → F) (M : ∀ v, B v → A v → F)
    (hM : ∀ x, Y x = ∑ a, X a * ∏ i, M i (x i) (a i)) (U : ∀ v, B v → R) :
    tablePairing h Y U = tablePairing h X (fun v a => ∑ b, h (M v b a) * U v b) := by
  simp only [tablePairing, hM, map_sum, map_mul, map_prod, Finset.sum_mul, Fintype.prod_sum,
    Finset.prod_mul_distrib, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem tablePairing_sum {V T F R : Type*} [Fintype V] [Fintype T] [CommSemiring F] [CommSemiring R]
    (h : F →+* R) {A : V → Type*} [∀ v, Fintype (A v)] (z : T → (∀ v, A v) → F)
    (U : ∀ v, A v → R) : tablePairing h (∑ t, z t) U = ∑ t, tablePairing h (z t) U := by
  simp only [tablePairing, Finset.sum_apply, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

namespace ChordGraph

/-- A common choice of maps for every specialization of the corner tables. The constant
in the term count is uniform over all polygon sizes up to `5*K`. -/
theorem bounded_patch_maps {F : Type*} [Field F]
    (noPlane : ¬ Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2))))
    (K : ℕ) (hK : 0 < K) :
    ∃ c : ℕ, ∀ (n : ℕ), n+1 ≤ 5*K → ∀ (w : ℕ) (g : Widths (n+1)), total g ≤ 4*K*w →
      ∀ (R : Raw.{0} (Fin (n+1)) F), ofRaw R = graphClass F g →
      ∀ S : Widths (n+1) → Raw.{0} (Fin (n+1)) F, (∀ a, ofRaw (S a) = graphClass F a) →
      ∃ (L : ℕ) (t : Fin L → Widths (n+1))
        (M : ∀ j i, R.Leg i → (S (t j)).Leg i → F),
        L ≤ 2^(w+c) ∧ (∀ j, Noncrossing (t j) ∧ ∀ i, load i (t j) ≤ load i g) ∧
        ∀ x, R.coeff x = ∑ j, ∑ a, (S (t j)).coeff a * ∏ i, M j i (x i) (a i) := by
  let η := 1 / (4 * (K : ℝ))
  have hη : 0 < η := by dsimp [η]; positivity
  choose C hC using fun n : ℕ => straighten_of_no_plane (k := n+1) noPlane hη
  let c := ∑ n ∈ Finset.range (5*K), C n
  refine ⟨c, fun n hn w g hg R hR S hS => ?_⟩
  obtain ⟨L,t,z,hL,hz,ht⟩ := hC n g R hR
  have hres (j : Fin L) : Crossing.IsRestriction (z j) (S (t j)).coeff := by
    apply (ofRaw_le_iff (X := {R with coeff := z j}) (Y := S (t j))).mp
    rw [hS]
    exact (ht j).2.2
  choose M hM using hres
  refine ⟨L,t,M,?_,fun j => ⟨(ht j).1,(ht j).2.1⟩,fun x => ?_⟩
  · have hC' : C n ≤ c := Finset.single_le_sum (f := C) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    have hwidth : η * total g ≤ w := by
      dsimp only [η]
      rw [one_div, inv_mul_eq_div]
      apply (div_le_iff₀ (by positivity)).2
      have h : (total g : ℝ) ≤ 4 * (K : ℝ) * w := by exact_mod_cast hg
      linarith
    have bound := hL.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (add_le_add hwidth (by exact_mod_cast hC' : (C n : ℝ) ≤ c)))
    rw [← Nat.cast_add, Real.rpow_natCast] at bound
    exact_mod_cast bound
  · rw [hz, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    exact (hM j x).trans (Finset.sum_congr (by ext; simp) (fun _ _ => rfl))

end ChordGraph

namespace PlanarPatch

open MvPolynomial

theorem HasFormula.fintypeSum {F I A : Type*} [Field F] [Fintype A] {C : ℕ}
    {p : A → MvPolynomial I F} (hC : 1 ≤ C) (hp : ∀ a, HasFormula C (p a)) :
    HasFormula ((Fintype.card A + 1) * C) (∑ a, p a) := by
  let e := (Fintype.equivFin A).symm
  rw [← e.sum_comp p]
  exact HasFormula.finSum hC (fun i => hp (e i))

namespace CornerTable

/-- Apply the transpose of a local restriction while retaining a corner's free leg. -/
def transpose {R A B V : Type*} [CommSemiring R] [Fintype A] {d : V → ℕ}
    (U : CornerTable R d A) (M : A → B → R) : CornerTable R d B :=
  match U with
  | .scalar u => .scalar (fun b => ∑ a, M a b * u a)
  | .stub v u => .stub v (fun b r => ∑ a, M a b * u a r)

@[simp] theorem label_transpose {R A B V : Type*} [CommSemiring R] [Fintype A] {d : V → ℕ}
    (U : CornerTable R d A) (M : A → B → R) : (U.transpose M).label = U.label := by
  cases U <;> rfl

@[simp] theorem value_transpose {R A B V : Type*} [CommSemiring R] [Fintype A] {d : V → ℕ}
    (U : CornerTable R d A) (M : A → B → R) (x : ∀ v, Fin (d v)) (b : B) :
    (U.transpose M).value x b = ∑ a, M a b * U.value x a := by
  cases U <;> rfl

theorem transpose_formulaBound {F I A B V : Type*} [Field F] [Fintype A] {d : V → ℕ}
    (U : CornerTable (MvPolynomial I F) d A) (M : A → B → F) {W : ℕ} (hU : U.FormulaBound W) :
    (U.transpose (fun a b => C (M a b))).FormulaBound ((Fintype.card A + 1) * (1 + W)) := by
  cases U with
  | scalar u => exact fun _ => HasFormula.fintypeSum (by omega) (fun a => (HasFormula.const _).mul (hU a))
  | stub v u => exact fun _ c => HasFormula.fintypeSum (by omega) (fun a => (HasFormula.const _).mul (hU a c))

end CornerTable
end PlanarPatch
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ChordGraph.BoundedPatchReplacement
section
/-! # Replacing a bounded polygon patch by an ordinary sum of ordered trees

The straightening matrices depend only on the coordinate wiring. The entries of
the corner tables can in particular be independent polynomial indeterminates.
One division-free arithmetic program computes every entry of every pruned tree.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace ChordGraph

open SiteTensor PlanarPatch Arithmetic

private theorem transformed_cost (w : ℕ) : (2^(4*w)+1)*2+1 ≤ 2^(7*(w+1)) := by
  have h : 1 ≤ 2^(4*w) := Nat.one_le_pow _ _ (by decide)
  calc
    _ ≤ 2^(4*w)*2^3 := by omega
    _ = 2^(4*w+3) := (pow_add 2 _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- The uniform bound holds for all polynomial inputs in a finite local format
representing the wiring. The final polygon site carries the distinguished output
stub, and each of the other stubs appears in the polygon order. -/
theorem bounded_replacement_in_format {F : Type*} [Field F]
    (noPlane : ¬ Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2))))
    (K : ℕ) (hK : 0 < K) :
    ∃ c : ℕ, ∀ {n w : ℕ}, 0 < n → n+1 ≤ 5*K → ∀ (g : Widths (n+1)),
      total g ≤ 4*K*w → (∀ i, load i g ≤ 4*w) →
      ∀ R : Raw.{0} (Fin (n+1)) F, ofRaw R = graphClass F g →
      (∀ i, Fintype.card (R.Leg i) ≤ 2^(4*w)) →
      ∀ {V I : Type} {d : V → ℕ} (U : ∀ i, CornerTable (MvPolynomial I F) d (R.Leg i))
        (v : V), (U (Fin.last n)).label = some v →
      (∀ i b, (U i).label = some b → d b ≤ 2^(8*w)) → (∀ i, (U i).FormulaBound 1) →
      let labels := (List.finRange n).filterMap (fun i => (U i.castSucc).label)
      2 ≤ labels.length →
      ∃ (L : ℕ) (u : Fin L → TrivalentTree (MvPolynomial I F) d (d v)),
        L ≤ 2^(w+c) ∧
        (∀ j, (u j).labels = labels ∧ (u j).Bounded (2^(8*w)) ∧
          (u j).vertices + 2 = labels.length + 1) ∧
        (∀ j, (u j).FormulaBound (2^((20*(2*(5*K)+1)+7)*(w+1)))) ∧
        (∀ x, tablePairing MvPolynomial.C R.coeff (fun i => (U i).value x) =
          ∑ j, (u j).eval x (x v)) ∧
        ∃ (r : ℕ) (p : Program F I r) (out : (j : Fin L) → (u j).Entry → Fin r),
          (∀ j e, registerPolynomial p (out j e) = (u j).entry e) ∧
          p.cost ≤ 2^((c+1+5*K+24+20*(2*(5*K)+1)+7)*(w+1)) := by
  obtain ⟨c,hc⟩ := bounded_patch_maps noPlane K hK
  refine ⟨c,?_⟩
  intro n w hn hnk g hg hload R hR hcard V I d U v hv hlabel hform labels hlen
  obtain ⟨L,t,M,hL,hterms,heq⟩ := hc n hnk w g hg R hR (raw F) (ofRaw_raw F)
  let U' (j : Fin L) (i : Fin (n+1)) := (U i).transpose (fun b a => MvPolynomial.C (M j i b a))
  have hlabel' (j i) : (U' j i).label = (U i).label := CornerTable.label_transpose _ _
  have hf (j i) : (U' j i).FormulaBound ((2^(4*w)+1)*2) := by
    have h := (U i).transpose_formulaBound (M j i) (hform i)
    cases hU : U i with
    | scalar f =>
      simp only [U', hU, CornerTable.transpose, CornerTable.FormulaBound] at *
      exact fun b => (h b).mono (by gcongr; exact hcard i)
    | stub s f =>
      simp only [U', hU, CornerTable.transpose, CornerTable.FormulaBound] at *
      exact fun b o => (h b o).mono (by gcongr; exact hcard i)
  choose trees hlabels hb hh hf' heval using fun j => noncrossing_term_tree hn (t j)
    (hterms j).1 (fun i => ((hterms j).2 i).trans (hload i)) (U' j) v
    ((hlabel' j _).trans hv) (fun i b h => hlabel i b ((hlabel' j i).symm.trans h)) (hf j)
  have hl (j) : (trees j).labels = labels := by
    simpa only [hlabel', labels] using hlabels j
  have hln : labels.length ≤ n := by
    exact (List.length_filterMap_le _ _).trans_eq List.length_finRange
  obtain ⟨u,hu,hformulas,r,p,out,he,hcost⟩ := compile_pruned_patch_with_formulas (w := w) (D := 2^(8*w)) (C := (2^(4*w)+1)*2+1) (c := c) (a := 7) (H := 5*K)
    (n := 5*K) trees (by simpa only [Fintype.card_fin] using hL) le_rfl (Nat.le_add_left 1 _) (transformed_cost w) hb hf'
    (fun j => (hh j).trans (Nat.le_trans (Nat.le_succ n) hnk)) (fun j => (hl j).symm ▸ hlen)
    (fun j => by rw [hl]; exact hln.trans ((Nat.le_succ _).trans (hnk.trans (Nat.le_succ _))))
  refine ⟨L,u,hL,fun j => ⟨(hu j).1.trans (hl j),(hu j).2.1,by rw [(hu j).2.2.1, hl]⟩,
    hformulas,?_,r,p,out,he,hcost⟩
  let z (j : Fin L) (b : ∀ i, R.Leg i) :=
    ∑ a, (raw F (t j)).coeff a * ∏ i, M j i (b i) (a i)
  have hz : R.coeff = ∑ j, z j := by
    ext x
    rw [Finset.sum_apply]
    exact heq x
  intro x
  rw [hz, tablePairing_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [congrFun ((hu j).2.2.2 x) (x v), heval]
  rw [tablePairing_transpose MvPolynomial.C (z j) (raw F (t j)).coeff (M j) (fun _ => Finset.sum_congr (by ext; simp) (fun _ _ => rfl))]
  congr 1
  funext i a
  exact ((U i).value_transpose (fun b s => MvPolynomial.C (M j i b s)) x a).symm

end ChordGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BoundedPatchReplacementSmall
section
/-! # Direct replacement of a bounded patch with at most three stubs

The open tensor itself is a single vertex table with the prescribed boundary
ports and no internal wires. A single arithmetic program computes its whole table.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

section

open PlanarPatch Arithmetic

private theorem prod_inputs {F I V : Type*} [Field F] [Fintype V]
    (p : V → MvPolynomial I F) (hp : ∀ v, HasFormula 1 (p v)) :
    HasFormula (Fintype.card V + 1) (∏ v, p v) := by
  have h (s : Finset V) : HasFormula (s.card + 1) (∏ v ∈ s, p v) := by
    induction s using Finset.induction_on with
    | empty => simpa using HasFormula.const (I := I) (1 : F)
    | insert a s ha ih =>
      simpa [ha, Nat.add_comm, Nat.add_left_comm] using (hp a).mul ih
  simpa using h Finset.univ

/-- Formula weight for a single entry of the direct contraction. -/
theorem PortGraph.small_stub_formula {V E B F I : Type*} [Fintype V] [Fintype E] [Field F]
    (G : PortGraph V E) (attach : B → V) (q : ℕ)
    (U : G.StubTable attach (Fin q) (MvPolynomial I F)) (hU : ∀ v a s, HasFormula 1 (U v a s))
    (x : B → Fin q) :
    HasFormula ((Fintype.card (E → Fin q) + 1) * (Fintype.card V + 1)) (G.openValue attach U x) :=
  HasFormula.fintypeSum (by omega) (fun y => prod_inputs _ (fun v => hU v _ _))

/-- When there are at most three stubs, the single table produced by direct contraction
is a tree of maximum degree three. The program takes the original entries as inputs. -/
theorem PortGraph.small_stub_program {V E B F I : Type*} [Fintype V] [Fintype E] [Fintype B]
    [Field F] (G : PortGraph V E) (attach : B → V) {K w : ℕ} (hK : Fintype.card V ≤ K)
    (hdeg : ∀ v, Fintype.card (G.Port v) + Fintype.card {b // attach b = v} ≤ 4)
    (hsmall : Fintype.card B ≤ 3)
    (U : G.StubTable attach (Fin (2^w)) (MvPolynomial I F)) (hU : ∀ v a s, HasFormula 1 (U v a s)) :
    ∃ (r : ℕ) (p : Program F I r) (out : (B → Fin (2^w)) → Fin r),
      (∀ x, registerPolynomial p (out x) = G.openValue attach U x) ∧
      p.cost ≤ 2^((5*K+5)*(w+1)) := by
  have he : Fintype.card E ≤ 4*K := by
    have h := (G.closed_size_bounds attach hK hdeg).2
    rw [Fintype.card_sum] at h
    omega
  have hf (x : B → Fin (2^w)) : HasFormula
      ((Fintype.card (E → Fin (2^w)) + 1) * (Fintype.card V + 1)) (G.openValue attach U x) := by
    exact G.small_stub_formula attach _ U hU x
  choose e hval hcost using hf
  let p := Expression.compileFamily e
  refine ⟨p.registers, p.program, p.output, fun x => (registerPolynomial_compileFamily e x).trans
    (hval x),?_⟩
  rw [p.cost_eq]
  calc
    _ ≤ ∑ _ : B → Fin (2^w), (Fintype.card (E → Fin (2^w)) + 1) * (Fintype.card V + 1) :=
      Finset.sum_le_sum (fun x _ => (Nat.le_succ _).trans (hcost x))
    _ = (2^w)^Fintype.card B * (((2^w)^Fintype.card E + 1) * (Fintype.card V+1)) := by simp
    _ ≤ (2^w)^3 * (((2^w)^(4*K) + 1) * (K+1)) := by gcongr
    _ ≤ 2^(w*3) * (2^(w*(4*K)+1) * 2^(K+1)) := by
      rw [← pow_mul, ← pow_mul, pow_succ 2 (w*(4*K))]
      gcongr
      · have := Nat.one_le_pow (w*(4*K)) 2 (by decide); omega
      · exact Nat.lt_two_pow_self.le
    _ ≤ _ := by
      rw [← pow_add, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      nlinarith

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end
