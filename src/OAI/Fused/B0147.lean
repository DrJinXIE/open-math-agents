-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0120
import OAI.Fused.B0043x0
import OAI.Fused.B0094x3
import OAI.Fused.B0069
import OAI.Fused.B0094x0
import OAI.Fused.B0053
import OAI.LinearAlgebra.SpectralBooks.PriceOrdinary
import OAI.Fused.B0039
import OAI.Fused.B0114x3
import OAI.Fused.B0079x1
import OAI.Fused.B0044
import OAI.Fused.B0093x0
import OAI.LinearAlgebra.SpectralBooks.AbsoluteTensorRank
import OAI.Fused.B0118x0
import OAI.Fused.B0090
import OAI.Fused.B0046x4

-- SOURCE OAI.LinearAlgebra.SpectralBooks.BookRank
section
/-! # The finite rank theorem from a spectral book

The input to the reduction is price data on the *metric* book. It consists
of a monotone, intersecting-submodular diagonal price, the half-perimeter upper bound for each page triangle, and normalized tensor
evaluations pricing the three wires by their lengths. Constructing these
data over a field is the geometric part of the manuscript.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped NNReal

section

/-- The wire evaluations of a spectral point in a placement of three sites.
The factor `d` is the price of the common binary diagonal at the three sites. -/
structure PlacedWires (F : Type*) [Field F] {X : Type*} [PseudoMetricSpace X]
    (p : Fin 3 → X) (d : ℝ) where
  point : RankFunctional F
  nonneg : 0 ≤ d
  price12 (n : ℕ) (hn : 0 < n) :
    d * Real.logb 2 (point.value (wire12 F n)) = dist (p 0) (p 1) * Real.logb 2 n
  price23 (n : ℕ) (hn : 0 < n) :
    d * Real.logb 2 (point.value (wire23 F n)) = dist (p 1) (p 2) * Real.logb 2 n
  price31 (n : ℕ) (hn : 0 < n) :
    d * Real.logb 2 (point.value (wire31 F n)) = dist (p 2) (p 0) * Real.logb 2 n

/-- Multiplying the wires and comparing their evaluation to asymptotic
rank gives the rank bound at any placement. -/
theorem PlacedWires.wireSum_le {F : Type*} [Field F] {X : Type*} [PseudoMetricSpace X]
    {p : Fin 3 → X} {d : ℝ} (w : PlacedWires F p d)
    {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    dist (p 0) (p 1) * Real.logb 2 x + dist (p 1) (p 2) * Real.logb 2 y +
        dist (p 2) (p 0) * Real.logb 2 z ≤
      d * Real.logb 2 (asymptoticRank (matrixTensor F x y z)) := by
  let φ := w.point
  let T := matrixTensor F x y z
  have e : φ.value T = φ.value (wire12 F x) * φ.value (wire23 F y) * φ.value (wire31 F z) := by
    dsimp only [T]
    rw [matrixTensor_eq_wireProduct, φ.pullback_equiv, φ.product, φ.product]
  have hreal {a : ℝ≥0} (h : 1 ≤ a) : 0 < (a : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one h)
  have h12 : 0 < (φ.value (wire12 F x) : ℝ) := hreal (φ.one_le_of_entry_one
    (x := (⟨0,hx⟩ : Fin x)) (y := ⟨0,hx⟩) (z := ()) (by simp [wire12]))
  have h23 : 0 < (φ.value (wire23 F y) : ℝ) := hreal (φ.one_le_of_entry_one
    (x := ()) (y := (⟨0,hy⟩ : Fin y)) (z := ⟨0,hy⟩) (by simp [wire23]))
  have h31 : 0 < (φ.value (wire31 F z) : ℝ) := hreal (φ.one_le_of_entry_one
    (x := (⟨0,hz⟩ : Fin z)) (y := ()) (z := ⟨0,hz⟩) (by simp [wire31]))
  have hT : 0 < (φ.value T : ℝ) := by rw [e]; push_cast; positivity
  have h := mul_le_mul_of_nonneg_left
    (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hT (φ.le_asymptoticRank T)) w.nonneg
  rw [e, NNReal.coe_mul, NNReal.coe_mul, Real.logb_mul (mul_pos h12 h23).ne' h31.ne',
    Real.logb_mul h12.ne' h23.ne', mul_add, mul_add] at h
  exact (show _ from (w.price12 x hx ▸ w.price23 y hy ▸ w.price31 z hz ▸ h))

/-- The geometric data used from the spectral book and its pages in the
finite rectangular theorem. The quantified evaluations act on tensors over
the specified ground field. -/
structure PlanarBookPrices (F : Type*) [Field F] where
  diagonal : Finset (Book ℝ) → ℝ
  monotone : Monotone diagonal
  submodular : IntersectingSubmodular diagonal
  base : diagonal bookBase = 2
  triangle (r : Fin 3 → ℝ≥0) (i : Fin 3) : diagonal (insert (bookTip r i) bookBase) ≤
    (dist (bookSpine (-1)) (bookSpine 1) + dist (bookSpine 1) (bookTip r i) +
      dist (bookTip r i) (bookSpine (-1))) / 2
  wires (r : Fin 3 → ℝ≥0) (hr : ∀ i, 0 < r i) :
    PlacedWires F (bookTip r) (diagonal (Finset.univ.image (bookTip r)))

variable {F : Type*} [Field F]

/-- Inequality (height-bound) for the actual asymptotic tensor rank. -/
theorem PlanarBookPrices.heightTest (B : PlanarBookPrices F) {x y z : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    HeightTest (loads (Real.logb 2 x) (Real.logb 2 y) (Real.logb 2 z))
      (Real.logb 2 (asymptoticRank (matrixTensor F x y z))) := by
  classical
  intro a ha
  let r (i : Fin 3) : ℝ≥0 := ⟨a i, (ha i).le⟩
  let w := B.wires r (fun i => ha i)
  have h := w.wireSum_le hx hy hz
  rw [bookTip_dist r (by decide : (0 : Fin 3) ≠ 1),
    bookTip_dist r (by decide : (1 : Fin 3) ≠ 2),
    bookTip_dist r (by decide : (2 : Fin 3) ≠ 0)] at h
  have hb := bookTip_price_le_of_triangle_le B.monotone B.submodular r B.base (B.triangle r)
  have hflat := matrix_flattening_le_asymptoticRank F hx hy hz
  have hone : 1 ≤ max (z * x) (max (x * y) (y * z)) :=
    le_trans (Nat.mul_pos hz hx) (le_max_left _ _)
  have hL := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    ((Nat.one_le_cast.mpr hone).trans hflat)
  calc
    _ = ((r 0 : ℝ) + r 1) * Real.logb 2 x + ((r 1 : ℝ) + r 2) * Real.logb 2 y +
          ((r 2 : ℝ) + r 0) * Real.logb 2 z := by
      change _ = (a 0 + a 1) * Real.logb 2 x + (a 1 + a 2) * Real.logb 2 y +
        (a 2 + a 0) * Real.logb 2 z
      simp [Fin.sum_univ_three, loads]
      ring
    _ ≤ _ := h
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hb hL

/-- The conclusion of the paper's rectangular rank theorem over a fixed field. -/
def RectangularRankBound (F : Type*) [Field F] : Prop :=
  ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z →
    let T := matrixTensor F x y z
    let m := loads (Real.logb 2 x) (Real.logb 2 y) (Real.logb 2 z)
    RadicalTest m (Real.logb 2 (asymptoticRank T)) ∧
      RadicalTest m (Real.logb 2 (geometricBorderRank T)) ∧
      RadicalTest m (Real.logb 2 (tensorRank T))

theorem PlanarBookPrices.rectangularRankBound (B : PlanarBookPrices F) : RectangularRankBound F := by
  intro x y z hx hy hz
  dsimp only
  have h := B.heightTest hx hy hz
  have hlog (q : ℕ) (hq : 0 < q) := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    (Nat.one_le_cast.mpr hq)
  have hm := loads_nonneg (hlog x hx) (hlog y hy) (hlog z hz)
  have hl := matrix_flattening_le_asymptoticRank F hx hy hz
  have hn : 0 < max (z * x) (max (x * y) (y * z)) :=
    lt_of_lt_of_le (Nat.mul_pos hz hx) (le_max_left _ _)
  have hpos := lt_of_lt_of_le (Nat.cast_pos.mpr hn) hl
  have cmp := asymptoticRank_le_geometricBorderRank (matrixTensor F x y z)
  have hborder := h.mono (Real.logb_le_logb_of_le (by norm_num) hpos cmp)
  exact ⟨h.radicalTest hm, hborder.radicalTest hm, (hborder.mono
    (Real.logb_le_logb_of_le (by norm_num) (hpos.trans_le cmp)
      (Nat.cast_le.mpr (geometricBorderRank_le_tensorRank _)))).radicalTest hm⟩

/-- The stated square arithmetic bound follows over a field admitting the
price data. All circuit equalities in `formalOmega` are formal identities. -/
theorem PlanarBookPrices.square_exponent (B : PlanarBookPrices F) :
    3 / Real.sqrt 2 ≤ formalOmega F 1 1 1 :=
  formalOmega_square_lower_bound_of_rank_bound
    (fun x y z hx hy hz => (B.rectangularRankBound x y z hx hy hz).2.2)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BinaryWirePlacement
section
/-! # Recovering placed wires from binary distances

The metric is specified by the price of a binary wire. The dimension law
extends each of these identities to all positive wire dimensions.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
section

/-- It suffices to identify the three binary wire prices with the three
distances in a placement. -/
def PlacedWires.ofBinary {F : Type*} [Field F] {X : Type*} [PseudoMetricSpace X]
    {p : Fin 3 → X} {d : ℝ} (φ : RankFunctional F) (hd : 0 ≤ d)
    (h12 : d * Real.logb 2 (φ.value (wire12 F 2)) = dist (p 0) (p 1))
    (h23 : d * Real.logb 2 (φ.value (wire23 F 2)) = dist (p 1) (p 2))
    (h31 : d * Real.logb 2 (φ.value (wire31 F 2)) = dist (p 2) (p 0)) :
    PlacedWires F p d where
  point := φ
  nonneg := hd
  price12 n hn := by
    have h := φ.logb_wireValue 0 hn
    change Real.logb 2 (φ.value (wire12 F n)) = Real.logb 2 (φ.value (wire12 F 2)) * _ at h
    rw [h, ← mul_assoc, h12]
  price23 n hn := by
    have h := φ.logb_wireValue 1 hn
    change Real.logb 2 (φ.value (wire23 F n)) = Real.logb 2 (φ.value (wire23 F 2)) * _ at h
    rw [h, ← mul_assoc, h23]
  price31 n hn := by
    have h := φ.logb_wireValue 2 hn
    change Real.logb 2 (φ.value (wire31 F n)) = Real.logb 2 (φ.value (wire31 F 2)) * _ at h
    rw [h, ← mul_assoc, h31]

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StudentMatrixRank
section
/-! # Matrix rank and the higher-dimensional book

The field enters through the normalized spectral evaluation on each placement
of the three wires. Multiplicativity evaluates the matrix multiplication tensor
and the flattenings give each individual load bound.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section

open scoped NNReal Classical

variable (F : Type*) [Field F] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The individual loads in the finite Student theorem are bounded by the base-two
logarithm of asymptotic rank over the original field. -/
theorem matrix_load_le_log_asymptoticRank {x y z : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (i : Fin 3) :
    loads (Real.logb 2 x) (Real.logb 2 y) (Real.logb 2 z) i ≤
      Real.logb 2 (asymptoticRank (matrixTensor F x y z)) := by
  have hlog {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
      (hprod : ((a*b : ℕ) : ℝ) ≤ asymptoticRank (matrixTensor F x y z)) :
      Real.logb 2 a + Real.logb 2 b ≤ Real.logb 2 (asymptoticRank (matrixTensor F x y z)) := by
    rw [← Real.logb_mul (by positivity : (a : ℝ) ≠ 0) (by positivity : (b : ℝ) ≠ 0)]
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    simpa using hprod
  have hh := matrix_flattening_le_asymptoticRank F hx hy hz
  push_cast at hh
  obtain ⟨h₁, h₂, h₃⟩ := (max_le_iff.mp hh).imp_right max_le_iff.mp
  fin_cases i
  · exact hlog hz hx (by simpa using h₁)
  · exact hlog hx hy (by simpa using h₂)
  · exact hlog hy hz (by simpa using h₃)

/-- The finite higher-dimensional theorem on a book whose diagonal has the flat
law and whose three tips admit a normalized spectral evaluation pricing each wire. -/
theorem matrix_student_bound_of_book {q : ℕ} (hE : Module.finrank ℝ E = q) (hq : 0 < q)
    (δ : Finset (Book E) → ℝ) (hmono : Monotone δ) (hsub : IntersectingSubmodular δ)
    (hflat : ∀ (e : Book.Lift E → Book E), Isometry e →
      ∀ (S : Finset (Book.Lift E)) (hS : S.Nonempty), δ (S.image e) = meanWidth S hS)
    (wires : ∀ (a : Fin 3 → ℝ≥0), (∀ i, 0 < a i) →
      let p := fun i ↦ bookPoint i (a i) (0 : E)
      PlacedWires F p (δ (Finset.univ.image p)))
    {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    let m := loads (Real.logb 2 x) (Real.logb 2 y) (Real.logb 2 z)
    let L := Real.logb 2 (asymptoticRank (matrixTensor F x y z))
    (∀ i, m i ≤ L) ∧ StudentBound (q + 1) m L := by
  dsimp only
  have hlog (n : ℕ) (hn : 0 < n) := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    (by exact_mod_cast hn : 1 ≤ (n : ℝ))
  have hm := loads_nonneg (hlog x hx) (hlog y hy) (hlog z hz)
  have hmL := matrix_load_le_log_asymptoticRank F hx hy hz
  refine ⟨hmL, student_bound_of_page_law hE hq δ hmono hsub hflat hm hmL ?_⟩
  intro a ha
  have hw := (wires a ha).wireSum_le hx hy hz
  simp only [book_dist_distinct_tips (by decide : (0 : Fin 3) ≠ 1),
    book_dist_distinct_tips (by decide : (1 : Fin 3) ≠ 2),
    book_dist_distinct_tips (by decide : (2 : Fin 3) ≠ 0)] at hw
  rw [mul_comm]
  refine le_trans (le_of_eq ?_) hw
  simp [Fin.sum_univ_three, loads]
  ring

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlacedSpectralWires
section
/-! # Matrix multiplication wires at an injective placement

All three edge prices and the full diagonal price are evaluated at the same
three-site spectral point. This converts the binary metric-price law of a
spectral space into wire evaluations in every positive dimension.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped Classical NNReal
noncomputable section

section

open SiteTensor

/-- When every site is occupied, the masked diagonal is the full diagonal. -/
theorem SiteTensor.ofRaw_maskDiagonal_univ {I F : Type*} [Fintype I] [Field F]
    (α : Type) [Fintype α] :
    ofRaw (Raw.maskDiagonal F (Finset.univ : Finset I) α) = ofRaw (Raw.diagonal I F α) := by
  let e (i : I) : MaskLeg Finset.univ α i ≃ α :=
    { toFun := fun g => g (Finset.mem_univ i)
      invFun := fun a _ => a
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro x
  simp only [Raw.maskDiagonal, Crossing.basisTensor, Raw.diagonal]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  apply propext
  constructor
  · rintro rfl
    rfl
  · exact fun h => funext (fun i => funext (fun _ => congrFun h i))

section
variable {F X : Type*} [Field F] [PseudoMetricSpace X]

private theorem wire_scale {P : SpectralPlacementPrices F X} {e : Fin 3 ↪ X}
    {φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) F → _ → Prop)} {c : ℝ}
    (hm : ∀ S : Finset (Fin 3), S.Nonempty → P.diagonal (S.map e) =
      c * Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal F S (Fin 2))) : ℝ)) :
    P.diagonal (Finset.univ.image e) = c := by
  have h := hm Finset.univ Finset.univ_nonempty
  have he := map_natCast (normalizedSpectrum.toRingHom φ) 2
  change φ.val (2 : TensorClass.{0} (Fin 3) F) = 2 at he
  rw [ofRaw_maskDiagonal_univ, ofRaw_diagonal_fin_eq_natCast] at h
  simpa [Finset.map_eq_image, he, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h

/-- The three binary wire distances in a spectral placement provide the
normalized functional for all positive matrix multiplication wire sizes. -/
def SpectralPlacementPrices.placedWires (P : SpectralPlacementPrices F X) (e : Fin 3 ↪ X) :
    PlacedWires F e (P.diagonal (Finset.univ.image e)) := by
  apply Classical.choice
  let d := P.diagonal (Finset.univ.image e)
  obtain ⟨φ, c, _, hm⟩ := P.exists_point_diagonal_map e
  have hdc : d = c := wire_scale hm
  have hpair (i j : Fin 3) : d * Real.logb 2
      (φ.val (ofRaw (Raw.maskDiagonal F {i,j} (Fin 2))) : ℝ) = dist (e i) (e j) := by
    rw [hdc, ← hm {i,j} (by simp), Finset.map_insert, Finset.map_singleton, P.diagonal_pair]
  refine ⟨PlacedWires.ofBinary (rankFunctionalOfSpectrum φ) (P.diagonal_nonneg _) ?_ ?_ ?_⟩
  · change d * Real.logb 2 (φ.val (ofRaw (ofThree (wire12 F 2))) : ℝ) = _
    rw [ofRaw_ofThree_wire12]
    exact hpair 0 1
  · change d * Real.logb 2 (φ.val (ofRaw (ofThree (wire23 F 2))) : ℝ) = _
    rw [ofRaw_ofThree_wire23]
    exact hpair 1 2
  · change d * Real.logb 2 (φ.val (ofRaw (ofThree (wire31 F 2))) : ℝ) = _
    rw [ofRaw_ofThree_wire31]
    exact hpair 2 0

end
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.TriangleWirePrice
section
/-! # The price of a three-wire tensor

The cyclic basis presentation of the three wires is matrix multiplication in
the same three pairs of coordinates. Its spectral value factors into the
values on its three edges. A quadratic lower bound on its subrank therefore
bounds the price of the full diagonal by half the perimeter.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open SiteTensor Foundation
open scoped NNReal Classical

/-- The cyclic three-wire basis tensor in the fixed pair-coordinate format is
the matrix multiplication tensor. -/
theorem triangleWire_class (K : Type*) [Field K] (q : ℕ) :
    ofCoeffs (Crossing.basisTensor (F := K) (triangleWireTerm q)) =
      ofRaw (ofThree (matrixTensor K q q q)) := by
  classical
  let e : ∀ i : Fin 3, (Fin q × Fin q) ≃ (ofThree (matrixTensor K q q q)).Leg i :=
    Fin.cons (Equiv.refl _) (Fin.cons (Equiv.refl _) (Fin.cons (Equiv.refl _) (fun i ↦ i.elim0)))
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro x
  refine Eq.trans ?_ (show
    (if (x 0).2 = (x 1).1 ∧ (x 1).2 = (x 2).1 ∧ (x 2).2 = (x 0).1
     then (1 : K) else 0) = _ from ?_)
  swap
  · unfold ofThree matrixTensor Tensor.matrixCoefficients
    congr 1
  simp only [Crossing.basisTensor]
  let s := ((x 0).1, (x 0).2, (x 1).2)
  have he (t : Fin q × Fin q × Fin q) : x = triangleWireTerm q t ↔
      (x 0).2 = (x 1).1 ∧ (x 1).2 = (x 2).1 ∧ (x 2).2 = (x 0).1 ∧ t = s := by
    constructor
    · intro h
      subst x
      exact ⟨rfl,rfl,rfl,rfl⟩
    · rintro ⟨h₁, h₂, h₃, rfl⟩
      funext i
      fin_cases i
      · rfl
      · exact Prod.ext h₁.symm rfl
      · exact Prod.ext h₂.symm h₃
  simp_rw [he]
  by_cases h₁ : (x 0).2 = (x 1).1 <;> by_cases h₂ : (x 1).2 = (x 2).1 <;>
    by_cases h₃ : (x 2).2 = (x 0).1 <;> simp [h₁, h₂, h₃]

/-- Evaluating the cyclic basis tensor is multiplication of all three wire values. -/
theorem triangleWire_value (K : Type*) [Field K] (q : ℕ)
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop)) :
    coeffValue φ (Crossing.basisTensor (F := K) (triangleWireTerm q)) =
      φ.val (ofRaw (Raw.maskDiagonal K {0,1} (Fin q))) *
        φ.val (ofRaw (Raw.maskDiagonal K {1,2} (Fin q))) *
        φ.val (ofRaw (Raw.maskDiagonal K {2,0} (Fin q))) := by
  rw [coeffValue, triangleWire_class, ← ofRaw_ofThree_wire12, ← ofRaw_ofThree_wire23,
    ← ofRaw_ofThree_wire31]
  let ψ := rankFunctionalOfSpectrum φ
  change ψ.value (matrixTensor K q q q) = ψ.value (wire12 K q) * ψ.value (wire23 K q) *
    ψ.value (wire31 K q)
  rw [matrixTensor_eq_wireProduct, ψ.pullback_equiv, ψ.product, ψ.product]

/-- If the three-wire tensor of order `2r` yields a diagonal of dimension
`r²` geometrically, its three binary edge log prices sum to at least two. -/
theorem two_le_sum_binary_wire_logs {K : Type*} [Field K]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop))
    (hbound : ∀ r : ℕ, (r : ℝ≥0) ^ 2 ≤
      coeffValue φ (Crossing.basisTensor (F := K) (triangleWireTerm (2 * r)))) :
    let D (i j : Fin 3) := Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal K {i,j} (Fin 2))) : ℝ)
    2 ≤ D 0 1 + D 1 2 + D 2 0 := by
  let D (i j : Fin 3) (q : ℕ) := (φ.val (ofRaw (Raw.maskDiagonal K {i,j} (Fin q))) : ℝ)
  let b := Real.logb 2 (D 0 1 2) + Real.logb 2 (D 1 2 2) + Real.logb 2 (D 2 0 2)
  change 2 ≤ b
  have hb (n : ℕ) : 2 * (n : ℝ) ≤ b * (n+1) := by
    let r := 2 ^ n
    let q := 2 * r
    have hr : 0 < r := by positivity
    have hq : 0 < q := by positivity
    have h := hbound r
    rw [triangleWire_value] at h
    have h' : (r : ℝ)^2 ≤ D 0 1 q * D 1 2 q * D 2 0 q := by exact_mod_cast h
    have hpos (i j : Fin 3) : 0 < D i j q := by
      let : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
      have hne := Raw.maskDiagonal_ne_zero (K := K) {i,j} (Finset.insert_nonempty _ _) (Fin q)
      have hone := φ.property.2.2.2.2 _ _ (show (1 : TensorClass.{0} (Fin 3) K) ≤ ofRaw (Raw.maskDiagonal K {i,j} (Fin q)) from
        Raw.one_restricts_of_nonzero _ hne)
      rw [φ.property.2.1] at hone
      exact_mod_cast zero_lt_one.trans_le hone
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) h'
    have logr : Real.logb 2 r = n := by simp [r, Real.logb_pow]
    have logq : Real.logb 2 q = n+1 := by
      simp [q, Nat.cast_mul, Real.logb_mul, hr.ne', logr, add_comm]
    have scale (i j : Fin 3) : Real.logb 2 (D i j q) = Real.logb 2 (D i j 2) * (n+1) := by
      rw [← logq]
      exact maskDiagonal_log_price φ {i,j} (Finset.insert_nonempty _ _) hq
    rw [Real.logb_pow, logr, Real.logb_mul (mul_pos (hpos 0 1) (hpos 1 2)).ne' (hpos 2 0).ne',
      Real.logb_mul (hpos 0 1).ne' (hpos 1 2).ne', scale, scale, scale] at hlog
    simpa only [b, add_mul, Nat.cast_ofNat] using hlog
  by_contra! hsmall
  obtain ⟨n, hn⟩ := exists_nat_gt (b / (2-b))
  have := (div_lt_iff₀ (sub_pos.mpr hsmall)).mp hn
  linarith [hb n]

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.TriangleSemiperimeter
section
/-! # The triangle diagonal is bounded above by its semiperimeter

A common-label diagonal of dimension `r²` is geometrically extractable
from the three wires of dimension `2r`. Evaluating at the point of a
placement and letting the label dimension grow gives the inequality for
every field and all three points, including repeated points.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped Classical NNReal

section

open SiteTensor

/-- The three wire prices in a normalized point sum to at least two. -/
theorem two_le_sum_wire_logs (K : Type*) [Field K]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Fin 3) K → _ → Prop)) :
    let D (i j : Fin 3) := Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal K {i,j} (Fin 2))) : ℝ)
    2 ≤ D 0 1 + D 1 2 + D 2 0 := by
  apply two_le_sum_binary_wire_logs φ
  intro r
  have h := triangleDiagonal_value_le K r φ
  change φ.val (ofRaw (Raw.diagonal (Fin 3) K (Fin r × Fin r))) ≤ _ at h
  rw [ofRaw_diagonal_eq_natCast] at h
  change normalizedSpectrum.toRingHom φ _ ≤ _ at h
  simpa [map_natCast, pow_two] using h

/-- The price of a triangle diagonal in any spectral space is at most half
the sum of its three wire distances. -/
theorem SpectralPlacementPrices.diagonal_triangle_le_half_perimeter {K X : Type*}
    [Field K] [PseudoMetricSpace X] (P : SpectralPlacementPrices K X) (a b c : X) :
    P.diagonal {a, b, c} ≤ (dist a b + dist b c + dist c a) / 2 := by
  classical
  by_cases hab : a = b
  · subst b
    simp [P.diagonal_pair, dist_comm c a]
  by_cases hbc : b = c
  · subst c
    simp [P.diagonal_pair, dist_comm b a]
  by_cases hca : c = a
  · subst c
    rw [show ({a, b, a} : Finset X) = {a,b} by ext; simp; tauto, P.diagonal_pair]
    rw [dist_self, dist_comm b a]
    linarith
  let p : Fin 3 → X := ![a,b,c]
  have hp : Function.Injective p := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (simp [p] at h; grind)
  let e : Fin 3 ↪ X := ⟨p,hp⟩
  obtain ⟨φ,d,hd,h⟩ := P.exists_point_diagonal_map e
  have hfull : P.diagonal {a,b,c} = d := by
    have hu : (Finset.univ : Finset (Fin 3)) = {0,1,2} := by decide
    have he := h Finset.univ Finset.univ_nonempty
    rw [ofRaw_maskDiagonal_univ, ofRaw_diagonal_fin_eq_natCast] at he
    have hv := map_natCast (normalizedSpectrum.toRingHom φ) 2
    change φ.val (2 : TensorClass.{0} (Fin 3) K) = 2 at hv
    simpa [hu, Finset.map_insert, e, p, hv] using he
  have hedge (i j : Fin 3) :
      d * Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal K {i,j} (Fin 2))) : ℝ) =
        dist (p i) (p j) := by
    rw [← h {i,j} (by simp), Finset.map_insert, Finset.map_singleton, P.diagonal_pair]
    rfl
  have hm := mul_le_mul_of_nonneg_left (two_le_sum_wire_logs K φ) hd
  dsimp only at hm
  rw [mul_add, mul_add, hedge, hedge, hedge] at hm
  rw [hfull]
  change d * 2 ≤ dist a b + dist b c + dist c a at hm
  linarith

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.BoundedPatchReplacementClosure
section
/-! # Closing the named stubs of a patch

Each stub acquires its own polygon vertex carrying an identity matrix. The
old vertices and the stub vertices can occupy any prescribed polygon sites.
Closing the stubs this way does not change the value for any boundary indices.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped Classical BigOperators
noncomputable section

namespace PortGraph

open PlanarPatch

variable {V E B J : Type*} (G : PortGraph V E) (attach : B → V) (order : V ⊕ B ≃ J)

/-- The closed incidence graph, with a new wire leading to each named stub. -/
def closeStubs : PortGraph J (E ⊕ B) where
  tail := Sum.elim (fun e => order (.inl (G.tail e))) (fun b => order (.inl (attach b)))
  head := Sum.elim (fun e => order (.inl (G.head e))) (fun b => order (.inr b))

@[simp] theorem closeStubs_vertex_inl (e : E) (b : Bool) :
    (G.closeStubs attach order).vertex (.inl e) b = order (.inl (G.vertex e b)) := by cases b <;> rfl

/-- Local ports of the closed graph correspond exactly to the old internal ports and stubs. -/
def closeOriginalPorts (v : V) : G.Port v ⊕ {b // attach b = v} ≃
    (G.closeStubs attach order).Port (order (.inl v)) where
  toFun
    | .inl p => ⟨(.inl p.1.1, p.1.2), by simp [p.2]⟩
    | .inr b => ⟨(.inr b.1, false), congrArg (fun t => order (.inl t)) b.2⟩
  invFun p := by
    obtain ⟨⟨e,b⟩,h⟩ := p
    rcases e with e | s
    · exact .inl ⟨(e,b), by simpa using h⟩
    · cases b with
      | false => exact .inr ⟨s, Sum.inl.inj (order.injective h)⟩
      | true => cases order.injective h
  left_inv p := by rcases p with ⟨⟨e,b⟩,h⟩ | ⟨s,h⟩ <;> rfl
  right_inv p := by
    obtain ⟨⟨e,b⟩,h⟩ := p
    rcases e with e | s
    · rfl
    · cases b with
      | false => rfl
      | true => cases order.injective h

def closeStubPort (b : B) : (G.closeStubs attach order).Port (order (.inr b)) :=
  ⟨(.inr b, true),rfl⟩

theorem eq_closeStubPort (b : B) (p : (G.closeStubs attach order).Port (order (.inr b))) :
    p = G.closeStubPort attach order b := by
  obtain ⟨⟨e,t⟩,h⟩ := p
  rcases e with e | s
  · simp at h
  · cases t with
    | false => cases order.injective h
    | true =>
      have := Sum.inr.inj (order.injective h)
      subst s
      rfl

/-- Tables with homogeneous internal and free indices. -/
abbrev StubTable (D R : Type*) :=
  (v : V) → (G.Port v → D) → ({b : B // attach b = v} → D) → R

/-- Sum the internal indices of a patch, holding its named exterior indices fixed. -/
def openValue {D R : Type*} [Fintype E] [Fintype V] [Fintype D] [CommSemiring R]
    (u : G.StubTable attach D R) (x : B → D) : R :=
  ∑ y : E → D, ∏ v, u v (G.atVertex y v) (fun b => x b.1)

def closedCorners {R : Type*} [CommSemiring R] {q : ℕ} (u : G.StubTable attach (Fin q) R)
    (i : J) : CornerTable R (fun _ : B => q) ((G.closeStubs attach order).Port i → Fin q) :=
  Equiv.piCongrLeft (fun i => CornerTable R (fun _ : B => q)
    ((G.closeStubs attach order).Port i → Fin q)) order
    (fun vb => match vb with
      | .inl v => .scalar (fun a => u v (fun p => a (G.closeOriginalPorts attach order v (.inl p)))
          (fun b => a (G.closeOriginalPorts attach order v (.inr b))))
      | .inr b => .stub b (fun a c => if a (G.closeStubPort attach order b) = c then 1 else 0)) i

@[simp] theorem closedCorners_inl {R : Type*} [CommSemiring R] {q : ℕ}
    (u : G.StubTable attach (Fin q) R) (v : V) :
    G.closedCorners attach order u (order (.inl v)) =
    .scalar (fun a => u v (fun p => a (G.closeOriginalPorts attach order v (.inl p)))
      (fun b => a (G.closeOriginalPorts attach order v (.inr b)))) := by
  apply Equiv.piCongrLeft_apply_apply

@[simp] theorem closedCorners_inr {R : Type*} [CommSemiring R] {q : ℕ}
    (u : G.StubTable attach (Fin q) R) (b : B) :
    G.closedCorners attach order u (order (.inr b)) =
    .stub b (fun a c => if a (G.closeStubPort attach order b) = c then 1 else 0) := by
  apply Equiv.piCongrLeft_apply_apply

/-- The identity at each new vertex pins exactly one wire. This applies to loops
and parallel edges in the original graph without changing their multiplicity. -/
theorem openValue_eq_closed {R : Type*} [CommSemiring R] [Fintype E] [Fintype V] [Fintype B]
    [Fintype J] {q : ℕ} (u : G.StubTable attach (Fin q) R) (x : B → Fin q) :
    G.openValue attach u x = (G.closeStubs attach order).contraction (A := fun _ => Fin q)
      (fun i => (G.closedCorners attach order u i).value x) := by
  unfold openValue contraction
  symm
  let T (a : E ⊕ B → Fin q) := ∏ i, (G.closedCorners attach order u i).value x
    ((G.closeStubs attach order).atVertex a i)
  trans ∑ a, T a
  · exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)
  trans ∑ yz : (E → Fin q) × (B → Fin q), T (Sum.elim yz.1 yz.2)
  · exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow E B (Fin q)) _ _ (fun a => by
      congr 1
      funext i
      cases i <;> rfl)
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  have split (z : B → Fin q) :
      (∏ v, (G.closedCorners attach order u v).value x
        ((G.closeStubs attach order).atVertex (Sum.elim y z) v)) =
      (∏ v, u v (G.atVertex y v) (fun b => z b.1)) *
      ∏ b, (if z b = x b then (1:R) else 0) := by
    rw [← order.prod_comp (fun v => (G.closedCorners attach order u v).value x
      ((G.closeStubs attach order).atVertex (Sum.elim y z) v)), Fintype.prod_sum_type]
    simp only [closedCorners_inl, closedCorners_inr, CornerTable.value]
    rfl
  change ∑ z : B → Fin q, (∏ v, (G.closedCorners attach order u v).value x
      ((G.closeStubs attach order).atVertex (Sum.elim y z) v)) = _
  simp_rw [split, Fintype.prod_boole, ← funext_iff]
  simp

/-- The cyclic polygon order lists precisely the named stubs, skipping ordinary vertices. -/
def stubLabel (order : V ⊕ B ≃ J) (i : J) : Option B :=
  (order.symm i).elim (fun _ => none) some

theorem closedCorners_label {R : Type*} [CommSemiring R] {q : ℕ}
    (u : G.StubTable attach (Fin q) R) (i : J) :
    (G.closedCorners attach order u i).label = stubLabel order i := by
  obtain ⟨v,rfl⟩ := order.surjective i
  cases v <;> simp [stubLabel, CornerTable.label]

theorem closedCorners_formula {F I : Type*} [Field F] {q : ℕ}
    (u : G.StubTable attach (Fin q) (MvPolynomial I F))
    (hu : ∀ v a s, HasFormula 1 (u v a s)) (i : J) :
    (G.closedCorners attach order u i).FormulaBound 1 := by
  obtain ⟨v,rfl⟩ := order.surjective i
  cases v with
  | inl v => rw [closedCorners_inl]; exact fun a => hu _ _ _
  | inr b =>
    rw [closedCorners_inr]
    intro a c
    dsimp only
    split
    · simpa using HasFormula.const (I := I) (1 : F)
    · simpa using HasFormula.const (I := I) (0 : F)

variable [Fintype V] [Fintype B] [Fintype E]

/-- All original ports, including two per loop and one per boundary stub. -/
theorem total_ports_with_stubs :
    ∑ v, (Fintype.card (G.Port v) + Fintype.card {b // attach b = v}) =
      Fintype.card E * 2 + Fintype.card B := by
  rw [Finset.sum_add_distrib, ← Fintype.card_sigma, ← Fintype.card_sigma,
    Fintype.card_congr (Equiv.sigmaFiberEquiv fun t : E × Bool => G.vertex t.1 t.2),
    Fintype.card_congr (Equiv.sigmaFiberEquiv attach), Fintype.card_prod, Fintype.card_bool]

theorem closed_size_bounds {K : ℕ} (hK : Fintype.card V ≤ K)
    (hdeg : ∀ v, Fintype.card (G.Port v) + Fintype.card {b // attach b = v} ≤ 4) :
    Fintype.card (V ⊕ B) ≤ 5*K ∧ Fintype.card (E ⊕ B) ≤ 4*K := by
  have hp := G.total_ports_with_stubs attach
  have h := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hdeg v)
  rw [hp] at h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  change Fintype.card E * 2 + Fintype.card B ≤ Fintype.card V * 4 at h
  simp only [Fintype.card_sum]
  omega

omit [Fintype V] in
theorem closed_degree_le (hdeg : ∀ v, Fintype.card (G.Port v) + Fintype.card {b // attach b = v} ≤ 4)
    (i : J) : Fintype.card ((G.closeStubs attach order).Port i) ≤ 4 := by
  obtain ⟨v,rfl⟩ := order.surjective i
  cases v with
  | inl v =>
    rw [← Fintype.card_congr (G.closeOriginalPorts attach order v), Fintype.card_sum]
    exact hdeg v
  | inr b =>
    let : Unique ((G.closeStubs attach order).Port (order (.inr b))) :=
      { default := G.closeStubPort attach order b, uniq := G.eq_closeStubPort attach order b }
    rw [Fintype.card_unique]
    decide

omit [Fintype V] [Fintype E] in
/-- Reading once around the polygon sees every stub exactly once. -/
theorem stubOrder_complete {n : ℕ} (order : V ⊕ B ≃ Fin n) :
    let l := (List.finRange n).filterMap (stubLabel order)
    l.Nodup ∧ (∀ b, b ∈ l) ∧ l.length = Fintype.card B := by
  intro l
  have inv {i : Fin n} {b : B} (h : b ∈ stubLabel order i) : i = order (.inr b) := by
    obtain ⟨v,rfl⟩ := order.surjective i
    cases v with
    | inl a => simp [stubLabel] at h
    | inr c =>
      have : c = b := by simpa [stubLabel, eq_comm] using h
      rw [this]
  have hn : l.Nodup := (List.nodup_finRange n).filterMap
    (fun i j b hi hj => (inv hi).trans (inv hj).symm)
  have hmem (b : B) : b ∈ l := List.mem_filterMap.mpr
    ⟨order (.inr b), List.mem_finRange _, by simp [stubLabel]⟩
  refine ⟨hn,hmem,?_⟩
  rw [← List.toFinset_card_of_nodup hn, show l.toFinset = Finset.univ by ext b; simp [hmem], Finset.card_univ]

omit [Fintype V] [Fintype E] in
theorem nonroot_stub_count {n : ℕ} (order : V ⊕ B ≃ Fin (n+1)) {b : B}
    (hb : order (.inr b) = Fin.last n) :
    ((List.finRange n).filterMap (fun i => stubLabel order i.castSucc)).length + 1 = Fintype.card B := by
  have h := (stubOrder_complete order).2.2
  rw [List.finRange_succ_last, List.filterMap_append, List.filterMap_map] at h
  have hlabel : stubLabel order (Fin.last n) = some b := by simp [← hb,stubLabel]
  simpa only [List.filterMap_cons, hlabel, Function.comp_def,
    List.filterMap_nil, List.length_append, List.length_cons, List.length_nil] using h

end PortGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PortGraph.BoundedPatchReplacementOrder
section
/-! # Realizing a prescribed stub order by a polygon numbering -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace PortGraph

variable {V B : Type*} {m b : ℕ}

def polygonOrder (old : V ≃ Fin m) (stubs : B ≃ Fin (b+1)) :
    V ⊕ B ≃ Fin (m+b+1) := (old.sumCongr stubs).trans finSumFinEquiv

@[simp] theorem polygonOrder_root (old : V ≃ Fin m) (stubs : B ≃ Fin (b+1)) :
    polygonOrder old stubs (.inr (stubs.symm (Fin.last b))) = Fin.last (m+b) := by
  simp [polygonOrder, finSumFinEquiv_apply_right]

theorem polygonOrder_stubs (old : V ≃ Fin m) (stubs : B ≃ Fin (b+1)) :
    (List.finRange (m+b)).filterMap (fun i => stubLabel (polygonOrder old stubs) i.castSucc) =
      (List.finRange b).map (fun i => stubs.symm i.castSucc) := by
  have split : List.finRange (m+b) =
      (List.finRange m).map (Fin.castAdd b) ++ (List.finRange b).map (Fin.natAdd m) := by
    have he : (fun i : Fin m => Fin.castLE (Nat.le_add_right m b) i) = Fin.castAdd b :=
      funext (fun _ => Fin.ext rfl)
    simpa [List.ofFn_eq_map, he] using (List.ofFn_add (f := id (α := Fin (m+b))))
  rw [split,List.filterMap_append,List.filterMap_map,List.filterMap_map]
  have hl (i : Fin m) : stubLabel (polygonOrder old stubs) (i.castAdd b).castSucc = none := by
    have pos : (i.castAdd b).castSucc = polygonOrder old stubs (.inl (old.symm i)) := by
      simp [polygonOrder, finSumFinEquiv_apply_left]
      rfl
    simp [pos,stubLabel]
  have hr (i : Fin b) : stubLabel (polygonOrder old stubs) (Fin.natAdd m i).castSucc =
      some (stubs.symm i.castSucc) := by
    have pos : (Fin.natAdd m i).castSucc = polygonOrder old stubs (.inr (stubs.symm i.castSucc)) := by
      simp [polygonOrder, finSumFinEquiv_apply_right]
    simp [pos,stubLabel]
  have hnone : (List.finRange m).filterMap
      ((fun i : Fin (m+b) => stubLabel (polygonOrder old stubs) i.castSucc) ∘ Fin.castAdd b) = [] :=
    List.filterMap_eq_nil_iff.mpr (fun i _ => hl i)
  rw [hnone, List.nil_append]
  have hh : (fun i : Fin (m+b) => stubLabel (polygonOrder old stubs) i.castSucc) ∘ Fin.natAdd m =
      some ∘ (fun i : Fin b => stubs.symm i.castSucc) := funext hr
  rw [hh, List.filterMap_eq_map]

end PortGraph

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BoundedPatchReplacementTerm
section
/-! # An ordered tensor tree for a noncrossing wiring

The triangulation sums the states at the ends of its separators. Only the
positive-width wires need an edge in the triangulation. The last corner supplies
the distinguished root stub and the other stubs appear in polygon order.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open scoped Classical BigOperators

section

open PlanarPatch

namespace CornerReplacement

private def site (n i : ℕ) : Fin (n+1) := ⟨min i n, by omega⟩

private theorem site_val {n : ℕ} (i : Fin (n+1)) : site n i.val = i := by
  apply Fin.ext
  exact Nat.min_eq_left (by omega)

private theorem site_last (n : ℕ) : site n n = Fin.last n := site_val (Fin.last n)

/-- Read the distinguished boundary table as the single output of the root. -/
private theorem exists_rootTable {A V F I : Type*} [Field F] {d : V → ℕ} {v : V} {C : ℕ}
    (U : CornerTable (MvPolynomial I F) d A) (h : U.label = some v) (hc : U.FormulaBound C) :
    ∃ f : Fin (d v) → A → MvPolynomial I F, (∀ c a, HasFormula C (f c a)) ∧
      ∀ x, f (x v) = U.value x := by
  cases U with
  | scalar _ => cases h
  | stub v' u =>
    cases h
    exact ⟨fun c a => u a c, fun c a => hc a c, fun _ => rfl⟩

private theorem corner_cast {V B R : Type*} {d : V → ℕ} [CommSemiring R] {A : B → Type*}
    (U : ∀ i, CornerTable R d (A i)) (x : ∀ v, Fin (d v)) {i j : B} (h : i = j) (a : A i) :
    (U i).value x a = (U j).value x ((Equiv.cast (congrArg A h)) a) := by cases h; rfl

private theorem finRange_vals (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

/-- A port graph whose nontrivial wires lie on a polygon triangulation is computed
by a single ordered tree, uniformly in the boundary indices. -/
theorem exists_tree {F I E V : Type*} [Field F] [Fintype E] {n D C M : ℕ}
    (G : PortGraph (Fin (n+1)) E) (A : E → Type*) [∀ e, Fintype (A e)] [∀ e, Nonempty (A e)]
    [stateFinite : ∀ i, Fintype (G.State A i)]
    {d : V → ℕ} (U : ∀ i, CornerTable (MvPolynomial I F) d (G.State A i))
    (v : V) (hroot : (U (Fin.last n)).label = some v) (hn : 0 < n)
    (T : PlanarPatch.Triangulation 0 n)
    (hT : ∀ e, ¬ Subsingleton (A e) → G.sortedEnds e ∈ T.edges)
    (hstate : ∀ i, Fintype.card (G.State A i) ≤ M) (hpair : M * M ≤ D)
    (hlabel : ∀ i u, (U i).label = some u → d u ≤ D) (hformula : ∀ i, (U i).FormulaBound C) :
    ∃ t : OrderedTensorTree (MvPolynomial I F) d (d v),
      t.labels = (List.finRange n).filterMap (fun i => (U i.castSucc).label) ∧
      t.Bounded D ∧ t.height ≤ n ∧ t.FormulaBound (C+1) ∧
      ∀ x, t.eval x (x v) = tablePairing MvPolynomial.C (G.wiring (K := F) A)
        (fun i => (U i).value x) := by
  let S := fun i : ℕ => G.State A (site n i)
  let U' := fun i : ℕ => U (site n i)
  let read (i : Fin (n+1)) : S i.val ≃ G.State A i :=
    Equiv.cast (congrArg (G.State A) (site_val i))
  let edge := G.edgeFactor (K := MvPolynomial I F) A S (fun i => read i)
  have hroot' : (U' n).label = some v := by
    change (U (site n n)).label = some v
    rw [site_last]
    exact hroot
  obtain ⟨out, hcost, hout⟩ := exists_rootTable (U' n) hroot' (hformula _)
  let t := T.rootedTree S U' edge out
  refine ⟨t, ?_, ?_, ?_, ?_, ?_⟩
  · change (T.orderedTree S U' edge).labels = _
    rw [T.orderedTree_labels, Nat.sub_zero, ← List.range_eq_range', ← finRange_vals,
      List.filterMap_map]
    congr 1
    funext i
    change (U (site n i.castSucc.val)).label = _
    rw [site_val]
  · refine ⟨hlabel _ _ hroot, T.orderedTree_bounded S U' edge ?_ ?_⟩
    · intro i j _
      rw [Fintype.card_prod]
      exact (Nat.mul_le_mul (hstate _) (hstate _)).trans hpair
    · exact fun _ u _ _ h => hlabel _ u h
  · simpa using T.rootedTree_height_le S U' edge out
  · apply T.rootedTree_formulaBound S U' edge out (fun _ _ _ => hformula _) _ hcost
    intro i j _ a b
    unfold edge PortGraph.edgeFactor
    split
    · simpa using HasFormula.const (I := I) (1 : F)
    · simpa using HasFormula.const (I := I) (0 : F)
  · intro x
    rw [show t.eval x (x v) = _ from T.rootedTree_eval_partition hn S U' edge out x (x v)
      (fun j => (U' j).value x) (fun _ _ => rfl) (hout x)]
    unfold tablePairing
    let e := Equiv.piCongrRight read
    refine Finset.sum_nbij' e e.symm (fun _ _ => by simp)
      (fun _ _ => by simp) (fun a _ => e.symm_apply_apply a)
      (fun b _ => e.apply_symm_apply b) ?_
    intro a _
    have hw := G.wiring_eq_prod_edgeFactor (K := MvPolynomial I F) A S (fun i => read i) T hT
      (Triangulation.polygonState a)
    simp only [Triangulation.polygonState_fin] at hw
    change _ * _ = MvPolynomial.C (G.wiring A (e a)) * _
    rw [mul_comm, ← hw]
    apply congrArg₂ (· * ·)
    · change G.wiring A (e a) = MvPolynomial.C (G.wiring A (e a))
      unfold PortGraph.wiring
      split <;> simp_all
    · apply Finset.prod_congr (by ext; simp)
      intro i _
      exact corner_cast U x (site_val i) (a i)

end CornerReplacement

namespace ChordGraph

/-- A rooted polygon triangulation containing all positive-width chords. -/
theorem exists_support_triangulation {n : ℕ} (hn : 0 < n) (g : Widths (n+1))
    (hg : Noncrossing g) : ∃ T : PlanarPatch.Triangulation 0 n, ∀ e : Chord (n+1),
      g e ≠ 0 → (e.1.1.val, e.1.2.val) ∈ T.edges := by
  let W (a b : ℕ) := ∃ e : Chord (n+1), e.1.1.val = a ∧ e.1.2.val = b ∧ g e ≠ 0
  have hW : ∀ a b c d, W a c → W b d → a < b → b < c → c < d → False := by
    rintro _ _ _ _ ⟨⟨⟨a,c⟩,hac⟩, rfl, rfl, hp⟩ ⟨⟨⟨b,d⟩,hbd⟩,rfl,rfl,hq⟩ hab hbc hcd
    exact (hg (a := a) (b := b) (c := c) (d := d) hab hbc hcd).elim hp hq
  obtain ⟨T,hT⟩ := PlanarPatch.exists_triangulation W hW 0 n hn
  exact ⟨T, fun e he => hT _ _ (Nat.zero_le _) e.2 (by have := e.1.2.isLt; omega)
    ⟨e,rfl,rfl,he⟩⟩

set_option maxHeartbeats 600000 in
/-- The transformed tables of a straightening term admit a single ordered tree.
The load bound controls both endpoints of every separator, giving width `8*w`. -/
theorem noncrossing_term_tree {n w C : ℕ} {F I V : Type*} [Field F] {d : V → ℕ}
    (hn : 0 < n) (g : Widths (n+1)) (hg : Noncrossing g)
    (hload : ∀ i, load i g ≤ 4*w)
    (U : ∀ i, CornerTable (MvPolynomial I F) d ((raw F g).Leg i))
    (v : V) (hroot : (U (Fin.last n)).label = some v)
    (hlabel : ∀ i u, (U i).label = some u → d u ≤ 2^(8*w))
    (hformula : ∀ i, (U i).FormulaBound C) :
    ∃ t : OrderedTensorTree (MvPolynomial I F) d (d v),
      t.labels = (List.finRange n).filterMap (fun i => (U i.castSucc).label) ∧
      t.Bounded (2^(8*w)) ∧ t.height ≤ n ∧ t.FormulaBound (C+1) ∧
      ∀ x, t.eval x (x v) = tablePairing MvPolynomial.C (raw F g).coeff
        (fun i => (U i).value x) := by
  obtain ⟨T, hT⟩ := exists_support_triangulation hn g hg
  have hc := CornerReplacement.exists_tree (D := 2^(8*w)) (C := C) (M := 2^(4*w))
    (F := F) (I := I) (d := d) (stateFinite := (raw F g).finiteLeg) (portGraph (n+1)) (Index g) U v hroot hn T
  refine hc ?_ ?_ ?_ hlabel hformula
  · intro e he
    have hp : g e ≠ 0 := by
      intro hz
      apply he
      simp only [Index, hz, pow_zero]
      infer_instance
    simpa [PortGraph.sortedEnds,portGraph, Nat.min_eq_left e.2.le, Nat.max_eq_right e.2.le]
      using hT e hp
  · intro i
    exact (card_state g i).le.trans (Nat.pow_le_pow_right (by decide) (hload i))
  · rw [← pow_add, show 4*w+4*w=8*w by omega]

end ChordGraph
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SquareExponent
section
/-! # Tensor powers and the square arithmetic exponent -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation Filter
open scoped Topology

noncomputable section

/-- Polynomial rank growth at unit wire weights bounds the asymptotic rank of
each fixed square format, after taking roots along tensor powers. -/
theorem square_asymptoticRank_le_of_rank_growth (F : Type*) [Field F] {n : ℕ} (hn : 0 < n)
    {ω : ℝ} (hgrowth : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (tensorRank (matrixTensor F (wireDimension N 1) (wireDimension N 1) (wireDimension N 1)) : ℝ)
        ≤ C * (N : ℝ) ^ (ω + ε)) :
    asymptoticRank (matrixTensor F n n n) ≤ (n : ℝ) ^ ω := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hcont : Continuous fun ε : ℝ => (n : ℝ) ^ (ω + ε) :=
    (Real.continuous_const_rpow hn').comp (continuous_const.add continuous_id)
  have hlim : Tendsto (fun ε : ℝ => (n : ℝ) ^ (ω + ε)) (𝓝[>] 0) (𝓝 ((n : ℝ) ^ ω)) := by
    simpa using (hcont.continuousAt (x := 0) |>.continuousWithinAt (s := Set.Ioi 0)).tendsto
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨C, hC, hbound⟩ := hgrowth ε hε
  let r := (n : ℝ) ^ (ω + ε)
  have wd (N : ℕ) : wireDimension N 1 = N := by simp [wireDimension]
  have hr : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hroot : Tendsto (fun k : ℕ => C ^ ((k : ℝ)⁻¹)) atTop (𝓝 1) := by
    simpa only [Real.rpow_zero, Function.comp_def] using
      (Real.continuousAt_const_rpow (a := C) (b := 0) hC.ne').tendsto.comp
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  apply le_of_tendsto_of_tendsto (tendsto_tensorRank_power_root _)
    (show Tendsto (fun k : ℕ => C ^ ((k : ℝ)⁻¹) * r) atTop (𝓝 r) by simpa using hroot.mul_const r)
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with k hk
  have hg : (tensorRank (Tensor.power (matrixTensor F n n n) k) : ℝ) ≤ C * r ^ k := by
    rw [tensorRank_matrixTensor_power]
    have hb := hbound (n ^ k) (Nat.one_le_pow _ _ hn)
    rw [wd] at hb
    simpa only [Nat.cast_pow,
      ← Real.rpow_natCast_mul (Nat.cast_nonneg n), mul_comm (k : ℝ), Real.rpow_mul_natCast
      (Nat.cast_nonneg n)] using hb
  calc
    _ ≤ (C * r ^ k) ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hg (by positivity)
    _ = _ := by rw [Real.mul_rpow hC.le (pow_nonneg hr _), Real.pow_rpow_inv_natCast hr hk]

/-- Formal square circuits bound asymptotic rank over their ground field. -/
theorem square_asymptoticRank_le_rpow_formalOmega (F : Type*) [Field F] {n : ℕ} (hn : 0 < n) :
    asymptoticRank (matrixTensor F n n n) ≤ (n : ℝ) ^ formalOmega F 1 1 1 :=
  square_asymptoticRank_le_of_rank_growth F hn
    (formalOmega_admissible F (by norm_num) (by norm_num) (by norm_num)).rank_growth

/-- A uniform bound on the exponent from each finite square rank formula also holds
for the asymptotic rank, by applying it at each power of the fixed order. -/
theorem rpow_formalOmega_le_asymptoticRank (F : Type*) [Field F] {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ formalOmega F 1 1 1 ≤ asymptoticRank (matrixTensor F n n n) := by
  apply le_ciInf
  intro k
  rw [tensorRank_matrixTensor_power]
  apply (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity)
    (show 0 < (k : ℝ) + 1 by positivity)).mpr
  rw [← Nat.cast_succ, Real.rpow_natCast, Real.rpow_pow_comm (Nat.cast_nonneg n), ← Nat.cast_pow]
  apply rpow_formalOmega_le_tensorRank
  exact hn.trans (le_self_pow (by omega) (by omega))

/-- At every square order at least two, asymptotic rank equals the order
raised to the formal arithmetic exponent over the same field. -/
theorem square_asymptoticRank_eq_rpow_formalOmega (F : Type*) [Field F] {n : ℕ} (hn : 2 ≤ n) :
    asymptoticRank (matrixTensor F n n n) = (n : ℝ) ^ formalOmega F 1 1 1 :=
  le_antisymm (square_asymptoticRank_le_rpow_formalOmega F (by omega))
    (rpow_formalOmega_le_asymptoticRank F hn)

/-- The square arithmetic exponent, defined by formal identities, depends only
on the characteristic of the field. -/
theorem formalOmega_square_eq_of_ringChar_eq (F E : Type*) [Field F] [Field E]
    (hchar : ringChar F = ringChar E) : formalOmega F 1 1 1 = formalOmega E 1 1 1 := by
  have h := asymptoticRank_matrixTensor_eq_of_ringChar_eq F E hchar 2 2 2
  rw [square_asymptoticRank_eq_rpow_formalOmega F (by decide),
      square_asymptoticRank_eq_rpow_formalOmega E (by decide)] at h
  exact (Real.rpow_right_inj (by norm_num) (by norm_num)).mp h

/-- The finite asymptotic-rank radical inequality at order two alone would force
the superquadratic arithmetic lower bound over the same field. -/
theorem formalOmega_square_lower_bound_of_order_two (F : Type*) [Field F]
    (h : RadicalTest (fun _ => 2) (Real.logb 2 (asymptoticRank (matrixTensor F 2 2 2)))) :
    3 / Real.sqrt 2 ≤ formalOmega F 1 1 1 := by
  rw [square_asymptoticRank_eq_rpow_formalOmega F (by decide), Nat.cast_ofNat,
    Real.logb_rpow (by norm_num) (by norm_num)] at h
  exact square_lower_bound h

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.CircuitRankSpecialization
section
/-! # Specializing a rational matrix multiplication circuit

The decomposition extracted at the generic input satisfies the matrix tensor's
coefficient equations. These equations have a solution of the same length over
the algebraic closure of the ground field, including when that field is finite.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation

private theorem matrixTensor_map (F L : Type*) [Field F] [Field L] [Algebra F L]
    (a b c : ℕ) :
    (fun x y z => algebraMap F L (matrixTensor F a b c x y z)) = matrixTensor L a b c := by
  funext x y z
  simp [matrixTensor, Tensor.matrixCoefficients, apply_ite]

/-- The matrix tensor over the algebraic closure has rank at most its rank
over the rational function field of the input coordinates. -/
theorem matrix_tensorRank_algebraicClosure_le_fractionRing (F I : Type*) [Field F]
    (a b c : ℕ) :
    tensorRank (matrixTensor (AlgebraicClosure F) a b c) ≤
      tensorRank (matrixTensor (FractionRing (MvPolynomial I F)) a b c) := by
  let K := FractionRing (MvPolynomial I F)
  let : Algebra F K := ((algebraMap (MvPolynomial I F) K).comp MvPolynomial.C).toAlgebra
  have h : Tensor.RankAtMost (fun x y z => algebraMap F K (matrixTensor F a b c x y z))
      (tensorRank (matrixTensor K a b c)) := by
    rw [matrixTensor_map]
    exact rankAtMost_tensorRank _
  apply tensorRank_le_of_rankAtMost
  rw [← matrixTensor_map F (AlgebraicClosure F)]
  exact rankAtMost_of_extension_to_algClosed (AlgebraicClosure F) h

variable {F : Type*} [Field F] {a b c : ℕ} {P : RationalMatrixAlgorithm F a b c}

/-- Each product or quotient contributes at most two simple tensors after
specializing the generic-input decomposition to the algebraic closure. -/
theorem algebraicClosure_rank_le_twice_productQuotientCount (h : P.Correct) :
    tensorRank (matrixTensor (AlgebraicClosure F) b c a) ≤
      2 * P.program.productQuotientCount :=
  (matrix_tensorRank_algebraicClosure_le_fractionRing F (Arithmetic.MatrixInput a b c) b c a).trans
    (matrixTensor_rank_le_twice_productQuotientCount h)

/-- Ordinary rank over the algebraic closure is bounded by twice the formal
arithmetic cost, with division allowed. -/
theorem algebraicClosure_rank_le_twice_cost (h : P.Correct) :
    tensorRank (matrixTensor (AlgebraicClosure F) b c a) ≤ 2 * P.cost :=
  (algebraicClosure_rank_le_twice_productQuotientCount h).trans
    (Nat.mul_le_mul_left 2 P.program.productQuotientCount_le_cost)

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.DivisionExponent
section
/-! # The lower bound for circuits allowing division

For quotient gates, rank is controlled after extending scalars to the
algebraic closure. The finite rank bound there can therefore be used for
circuits defined over the original ground field.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

/-- Admissible arithmetic exponents when division by nonzero rational functions is allowed. -/
def DivisionAdmissibleExponent (F : Type*) [Field F] (w12 w23 w31 τ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    ∃ P : RationalMatrixAlgorithm F (wireDimension N w31) (wireDimension N w12) (wireDimension N w23),
      P.Correct ∧ (P.cost : ℝ) ≤ C * (N : ℝ) ^ (τ + ε)

/-- The arithmetic exponent with division gates. -/
def divisionOmega (F : Type*) [Field F] (w12 w23 w31 : ℝ) : ℝ :=
  sInf {τ : ℝ | DivisionAdmissibleExponent F w12 w23 w31 τ}

theorem FormalAdmissibleExponent.toDivision {F : Type*} [Field F] {w12 w23 w31 τ : ℝ}
    (hτ : FormalAdmissibleExponent F w12 w23 w31 τ) :
    DivisionAdmissibleExponent F w12 w23 w31 τ := by
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := hτ ε hε
  refine ⟨C, hC, fun N hN => ?_⟩
  obtain ⟨P, hP, hcost⟩ := hbound N hN
  exact ⟨.ofDivisionFree P, RationalMatrixAlgorithm.correct_ofDivisionFree hP, by simpa using hcost⟩

section RankBound

variable {F : Type*} [Field F]
variable (hfinite : ∀ (x y z : ℕ), 0 < x → 0 < y → 0 < z →
  RadicalTest (loads (Real.logb 2 x) (Real.logb 2 y) (Real.logb 2 z))
    (Real.logb 2 (tensorRank (matrixTensor (AlgebraicClosure F) x y z))))

theorem DivisionAdmissibleExponent.rank_growth {w12 w23 w31 τ : ℝ}
    (hτ : DivisionAdmissibleExponent F w12 w23 w31 τ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (tensorRank (matrixTensor (AlgebraicClosure F) (wireDimension N w12) (wireDimension N w23)
        (wireDimension N w31)) : ℝ) ≤ C * (N : ℝ) ^ (τ + ε) := by
  obtain ⟨C, hC, hc⟩ := hτ ε hε
  refine ⟨2 * C, by positivity, ?_⟩
  intro N hN
  obtain ⟨P, hP, hPCost⟩ := hc N hN
  calc
    _ ≤ (2 : ℝ) * P.cost := by exact_mod_cast algebraicClosure_rank_le_twice_cost hP
    _ ≤ 2 * (C * (N : ℝ) ^ (τ + ε)) := by linarith only [hPCost]
    _ = _ := by ring

include hfinite

/-- The rectangular radical test for division circuits follows from the finite rank bound
over the algebraic closure. -/
theorem divisionOmega_radicalTest_of_rank_bound {w12 w23 w31 : ℝ}
    (h12 : 0 ≤ w12) (h23 : 0 ≤ w23) (h31 : 0 ≤ w31) :
    RadicalTest (loads w12 w23 w31) (divisionOmega F w12 w23 w31) := by
  apply radicalTest_sInf_of_matrix_rank_growth hfinite h12 h23 h31
    (S := {τ | DivisionAdmissibleExponent F w12 w23 w31 τ})
    ⟨_, (formalAdmissibleExponent_naive F h12 h23 h31).toDivision⟩
  exact fun _ hτ => DivisionAdmissibleExponent.rank_growth hτ

theorem divisionOmega_square_lower_bound_of_rank_bound :
    3 / Real.sqrt 2 ≤ divisionOmega F 1 1 1 := by
  apply square_lower_bound
  simpa only [unit_weight_loads] using divisionOmega_radicalTest_of_rank_bound hfinite
    (show (0 : ℝ) ≤ 1 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)

end RankBound

/-- Division by nonzero rational functions does not change the square arithmetic
exponent over any field. A quotient circuit controls rank over the algebraic
closure. Tensor powers recover the ground-field exponent from that rank bound. -/
theorem divisionOmega_square_eq_formalOmega (F : Type*) [Field F] :
    divisionOmega F 1 1 1 = formalOmega F 1 1 1 := by
  let S := {τ : ℝ | DivisionAdmissibleExponent F 1 1 1 τ}
  have hω : DivisionAdmissibleExponent F 1 1 1 (formalOmega F 1 1 1) :=
    (formalOmega_admissible F (by norm_num) (by norm_num) (by norm_num)).toDivision
  have hlower (τ : ℝ) (hτ : τ ∈ S) : formalOmega F 1 1 1 ≤ τ := by
    apply (Real.rpow_le_rpow_left_iff (show (1 : ℝ) < 2 by norm_num)).mp
    have h := square_asymptoticRank_le_of_rank_growth (AlgebraicClosure F) (n := 2)
      (by decide) (DivisionAdmissibleExponent.rank_growth hτ)
    rw [asymptoticRank_matrixTensor_baseChange F (AlgebraicClosure F),
      square_asymptoticRank_eq_rpow_formalOmega F (by decide)] at h
    exact h
  exact le_antisymm (csInf_le (s := S) ⟨_, fun τ hτ => hlower τ hτ⟩ hω)
    (le_csInf (s := S) ⟨_, hω⟩ hlower)

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.RankFromBook
section
/-! # From a spectral book to the rank and arithmetic inequalities -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
section

open scoped Classical NNReal

/-- The rank test requires only the distances of the three pages. The universal
triangle upper bound controls each tip together with the endpoints of the spine. -/
def SpectralPlacementPrices.toPlanarBookPrices {F : Type} [Field F]
    (P : SpectralPlacementPrices F (Book ℝ)) :
    PlanarBookPrices F where
  diagonal := P.diagonal
  monotone := P.diagonal_mono
  submodular := P.intersectingSubmodular
  base := by
    have h := (P.diagonal_pair (bookSpine (-1)) (bookSpine 1)).trans bookSpine_dist
    convert h using 1
    apply congrArg P.diagonal
    ext x
    simp [bookBase]
  triangle r i := by
    have h := P.diagonal_triangle_le_half_perimeter (bookSpine (-1)) (bookSpine 1) (bookTip r i)
    convert h using 1
    apply congrArg P.diagonal
    ext x
    simp [bookBase, or_comm, or_left_comm]
  wires r hr := by
    let e : Fin 3 ↪ Book ℝ := ⟨bookTip r, by
      intro i j h
      by_contra hij
      have hd := bookTip_dist r hij
      rw [h, dist_self] at hd
      have hi : 0 < (r i : ℝ) := hr i
      have hj : 0 < (r j : ℝ) := hr j
      linarith⟩
    convert P.placedWires e using 1
    congr 2
    exact Subsingleton.elim _ _

/-- A proof of the asymptotic inequality in one field gives all three rank
bounds in *every* field of its characteristic. Only the asymptotic rank needs
to be transported between the fields. -/
theorem rectangularRankBound_of_same_characteristic {E F : Type*} [Field E] [Field F]
    (hchar : ringChar E = ringChar F)
    (h : ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z →
      RadicalTest (loads (Real.logb 2 x) (Real.logb 2 y) (Real.logb 2 z))
        (Real.logb 2 (asymptoticRank (matrixTensor E x y z)))) :
    RectangularRankBound F := by
  intro x y z hx hy hz
  dsimp only
  have ha := h x y z hx hy hz
  rw [asymptoticRank_matrixTensor_eq_of_ringChar_eq E F hchar] at ha
  have hn : 0 < max (z * x) (max (x * y) (y * z)) :=
    lt_of_lt_of_le (Nat.mul_pos hz hx) (le_max_left _ _)
  have hp := (Nat.cast_pos.mpr hn).trans_le (matrix_flattening_le_asymptoticRank F hx hy hz)
  have hlog (q : ℕ) (hq : 0 < q) := Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
    (Nat.one_le_cast.mpr hq)
  have hm := loads_nonneg (hlog x hx) (hlog y hy) (hlog z hz)
  have hcomp := asymptoticRank_le_geometricBorderRank (matrixTensor F x y z)
  have hb := (ha.heightTest hm).mono (Real.logb_le_logb_of_le (by norm_num) hp hcomp)
  exact ⟨ha, hb.radicalTest hm, (hb.mono (Real.logb_le_logb_of_le (by norm_num)
    (hp.trans_le hcomp) (Nat.cast_le.mpr (geometricBorderRank_le_tensorRank _)))).radicalTest hm⟩

theorem RectangularRankBound.of_ringChar_eq {E F : Type*} [Field E] [Field F]
    (h : RectangularRankBound E) (hchar : ringChar E = ringChar F) : RectangularRankBound F :=
  rectangularRankBound_of_same_characteristic hchar (fun x y z hx hy hz => (h x y z hx hy hz).1)

/-- Both arithmetic models satisfy the same square lower bound once the finite
rectangular theorem is known over the field. -/
theorem RectangularRankBound.square_exponents {F : Type*} [Field F] (h : RectangularRankBound F) :
    3 / Real.sqrt 2 ≤ formalOmega F 1 1 1 ∧ 3 / Real.sqrt 2 ≤ divisionOmega F 1 1 1 := by
  have hω := formalOmega_square_lower_bound_of_rank_bound
    (fun x y z hx hy hz => (h x y z hx hy hz).2.2)
  exact ⟨hω, (divisionOmega_square_eq_formalOmega F).symm ▸ hω⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ParseCircuit
section
/-! # Realizing degree components of all bounded circuits by a single parse table -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Arithmetic MvPolynomial
open scoped Classical

noncomputable section
variable {K σ : Type*} [CommRing K] [Fintype σ]

/-- One choice of parameters gives every positive-degree gate component through the cutoff. -/
theorem exists_parseForm_register {r n : ℕ} (p : Program K σ r) :
    ∃ x : ParseParameter n (Fin r) σ → K, ∀ k < n, ∀ g,
      parseForm x k g = homogeneousComponent (k+1) (registerPolynomial p g) := by
  choose lin hlin using exists_parse_linear p
  choose prod hprod using exists_parse_product p
  let x : ParseParameter n (Fin r) σ → K := Sum.elim
    (fun v ↦ lin v.1 v.2)
    (fun ⟨g, d, e, a, b⟩ ↦ if h : e.val < d.val + 1 then prod g d.val (⟨e.val,h⟩,a,b) else 0)
  refine ⟨x, ?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk g
    cases k with
    | zero => exact (parseForm_zero x g).trans (hlin g).symm
    | succ k =>
      rw [parseForm_succ, hprod g k]
      apply Finset.sum_congr rfl
      intro q _
      rcases q with ⟨e,a,b⟩
      have he := e.isLt
      have h₁ : Fin.ofNat (n+1) k = ⟨k, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
      have h₂ : Fin.ofNat (n+1) e.val = ⟨e.val, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
      dsimp only [Prod.fst, Prod.snd]
      rw [ih _ he (by omega), ih _ (Nat.lt_succ_of_le (Nat.sub_le _ _)) (by omega), h₁, h₂]
      simp only [x, Sum.elim_inr, dite_eq_left he]

/-- The fixed integral degree-`n` parse map evaluated over `F`. The output slot is zero for
every circuit with the given size budget. -/
def parseImage (F σ : Type*) [Field F] [Fintype σ] (n s : ℕ) : Set (DegreeMonomial σ n → F) :=
  Set.range fun x : ParseParameter n (Fin (3*s+3)) σ → F ↦
    fun m ↦ eval₂ (Int.castRingHom F) x (parseCoordinates n (0 : Fin (3*s+3)) m)

/-- The integral table contains every degree component attainable with the gate budget. -/
theorem circuitCoefficientVectors_subset_parseImage (F σ : Type*) [Field F] [Fintype σ]
    {n s : ℕ} (hn : 0 < n) : circuitCoefficientVectors F σ n s ⊆ parseImage F σ n s := by
  rintro v ⟨r, p, o, hs, rfl⟩
  obtain ⟨q, hq⟩ := exists_fixed_register_program p o hs
  obtain ⟨x, hx⟩ := exists_parseForm_register (n := n) q
  refine ⟨x, ?_⟩
  funext m
  change eval₂ (Int.castRingHom F) x (parseCoordinates n (0 : Fin (3*s+3)) m) = _
  rw [eval₂_parseCoordinates (0 : Fin (3*s+3)) m x, hx _ (by omega), show n - 1 + 1 = n by omega, hq]
  exact congrFun (degreeCoefficientVector_homogeneousComponent n (registerPolynomial p o)) m

/-- Small degree-component border size puts the full coefficient vector in the closure of
one polynomial map, uniformly in the circuit topology. -/
theorem DegreeBorderSizeAtMost.mem_parseClosure {F σ : Type*} [Field F] [Fintype σ]
    {n s : ℕ} {f : MvPolynomial σ F} (h : DegreeBorderSizeAtMost n s f) (hn : 0 < n) :
    degreeCoefficientVector n (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) f) ∈
      zeroLocus (AlgebraicClosure F) (vanishingIdeal (AlgebraicClosure F)
        (parseImage (AlgebraicClosure F) σ n s)) :=
  zeroLocus_anti_mono (vanishingIdeal_anti_mono (circuitCoefficientVectors_subset_parseImage _ _ hn)) h

/-- Every coefficient of the signed witness has one common parse-table border approximation. -/
theorem signedWitness_mem_parseClosure (F : Type*) [Field F] {n s : ℕ}
    (hn : 0 < n) (h : degreeBorderSize n (signedWitnessPolynomial F n) ≤ s) :
    degreeCoefficientVector n (signedWitnessPolynomial (AlgebraicClosure F) n) ∈
      zeroLocus (AlgebraicClosure F) (vanishingIdeal (AlgebraicClosure F)
        (parseImage (AlgebraicClosure F) (Fin n × Bool) n s)) := by
  have hmap : MvPolynomial.map (algebraMap F (AlgebraicClosure F)) (signedWitnessPolynomial F n) =
      signedWitnessPolynomial (AlgebraicClosure F) n := by simp [signedWitnessPolynomial]
  exact hmap ▸ ((degreeBorderSize_le_iff n s _).mp h).mem_parseClosure hn

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SignedQueries
section
/-! # Coefficient queries for the signed universal polynomial

An input word selects one variable from each pair. Projecting to the coordinates
of these monomials recovers the signed path sums, also for points in an image closure.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MvPolynomial

noncomputable section

/-- The degree-`n` monomial selecting the variable `Z_{i,x_i}` at every position. -/
def signedQueryMonomial {n : ℕ} (x : Fin n → Bool) : DegreeMonomial (Fin n × Bool) n :=
  ⟨∑ i, Finsupp.single (i, x i) 1, by simp [map_sum, Finsupp.degree_single]⟩

theorem signedQueryMonomial_apply {n : ℕ} (x : Fin n → Bool) (i : Fin n) (b : Bool) :
    (signedQueryMonomial x).val (i, b) = if x i = b then 1 else 0 := by
  classical
  simp only [signedQueryMonomial, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single i]
  · simp [Finsupp.single_apply, Prod.mk.injEq]
  · intro j _ hji
    simp [Prod.mk.injEq, hji]
  · simp

theorem signedQueryMonomial_injective (n : ℕ) :
    Function.Injective (signedQueryMonomial (n := n)) := by
  intro x y h
  funext i
  have hi := congrArg (fun m : DegreeMonomial (Fin n × Bool) n ↦ m.val (i, x i)) h
  simpa [signedQueryMonomial_apply, eq_comm] using hi

/-- The addressed coefficient is exactly the signed path count, reduced in the given ring. -/
theorem coeff_signedWitnessPolynomial (R : Type*) [CommRing R] {n : ℕ} (x : Fin n → Bool) :
    (signedWitnessPolynomial R n).coeff (signedQueryMonomial x).val = (signedWitness x : R) := by
  classical
  have term (y : Fin n → Bool) :
      C (signedWitness y : R) * ∏ i, X (i, y i) =
        monomial (signedQueryMonomial y).val (signedWitness y : R) :=
    (monomial_sum_index _ _ _).symm
  have eq {y z : Fin n → Bool} :
      (signedQueryMonomial y).val = (signedQueryMonomial z).val ↔ y = z :=
    Subtype.val_injective.eq_iff.trans (signedQueryMonomial_injective n).eq_iff
  simp only [signedWitnessPolynomial, coeff_sum, term, coeff_monomial, eq]
  simp

/-- Coordinate selection sends a point in an affine Zariski closure into the closure
of the selected coordinates of the original set. -/
theorem selectedCoordinates_mem_closure {K ι τ : Type*} [Field K] (f : τ → ι)
    {S : Set (ι → K)} {x : ι → K} (hx : x ∈ zeroLocus K (vanishingIdeal K S)) :
    x ∘ f ∈ zeroLocus K (vanishingIdeal K ((fun y : ι → K ↦ y ∘ f) '' S)) := by
  intro p hp
  change eval (x ∘ f) p = 0
  rw [← eval_rename f x p]
  apply hx
  intro y hy
  change eval y (rename f p) = 0
  rw [eval_rename]
  exact hp _ ⟨y, hy, rfl⟩

/-- Any full coefficient closure containing the witness projects to a closure containing
the vector of signed path sums. -/
theorem signedQueries_mem_closure {K : Type*} [Field K] {n : ℕ}
    {S : Set (DegreeMonomial (Fin n × Bool) n → K)}
    (h : degreeCoefficientVector n (signedWitnessPolynomial K n) ∈
      zeroLocus K (vanishingIdeal K S)) :
    (fun x : Fin n → Bool ↦ (signedWitness x : K)) ∈ zeroLocus K
      (vanishingIdeal K ((fun y ↦ y ∘ signedQueryMonomial) '' S)) := by
  simpa only [Function.comp_def, degreeCoefficientVector, coeff_signedWitnessPolynomial] using
    selectedCoordinates_mem_closure signedQueryMonomial h

/-- The integral parse-table coefficient polynomial queried by an input word. -/
def signedQueryCoordinate {n : ℕ} (s : ℕ) (x : Fin n → Bool) :
    MvPolynomial (ParseParameter n (Fin (3*s+3)) (Fin n × Bool)) ℤ :=
  parseCoordinates n (0 : Fin (3*s+3)) (signedQueryMonomial x)

/-- A small circuit in the border model places the signed path counts in the closure of
the simultaneous evaluations of the integral query polynomials. -/
theorem signedQueries_mem_parseClosure (F : Type*) [Field F] {n s : ℕ}
    (hn : 0 < n) (hs : degreeBorderSize n (signedWitnessPolynomial F n) ≤ s) :
    (fun x : Fin n → Bool ↦ (signedWitness x : AlgebraicClosure F)) ∈
      zeroLocus (AlgebraicClosure F) (vanishingIdeal (AlgebraicClosure F)
        (Set.range fun a : ParseParameter n (Fin (3*s+3)) (Fin n × Bool) → AlgebraicClosure F ↦
          fun x ↦ eval₂ (Int.castRingHom (AlgebraicClosure F)) a (signedQueryCoordinate s x))) := by
  have h := signedQueries_mem_closure (signedWitness_mem_parseClosure F hn hs)
  simpa only [parseImage, ← Set.range_comp, Function.comp_def, signedQueryCoordinate] using h

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.VNP.BorderStretchReduction
section
/-! # Reduction of the border stretch bound to effective pins and the programmed contraction

The two remaining constructions have distinct quantifiers. Descent and residue extraction supply
one bounded entry computation from membership in a parse-map image closure. Shortening has to
simulate every such computation with any specified distinguished index. The program in this
second assertion receives the index and entry routine, without access to the residue vector.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace VNP

open MvPolynomial Filter Matrix

noncomputable section

abbrev Query (n : ℕ) := Fin n → Bool
abbrev Parameter (n s : ℕ) := ParseParameter n (Fin (3*s+3)) (Fin n × Bool)

/-- The full degree-`n` coefficient vector belongs to the closure of the homogeneous parse
map. The descent construction uses all these coefficients in its finite slice equations. -/
def InParseBoundary (k : Type*) [Field k] (n s : ℕ) : Prop :=
  degreeCoefficientVector n (signedWitnessPolynomial (AlgebraicClosure k) n) ∈
    zeroLocus (AlgebraicClosure k) (vanishingIdeal (AlgebraicClosure k)
      (parseImage (AlgebraicClosure k) (Fin n × Bool) n s))

/-- Source and target for the polynomial substitution before any geometric wiring changes. -/
def queryPolynomial (E : Type*) [Field E] {n : ℕ} (s : ℕ) (x : Query n) :
    MvPolynomial (Parameter n s) E := map (Int.castRingHom E) (signedQueryCoordinate s x)

variable {k E : Type*} [Field k] [Field E] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) E]
    {σ ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A single signed counting machine and advice string compute every requested prime-field
entry. The address encoding and the bit and step budgets are fixed before a table is supplied.
The `0,1` machines of the residue-pins lemma are instances of these signed computations. -/
def EntryRoutine (address : (σ →₀ ℕ) → E → ι → ι → List Bool) (L bits steps : ℕ)
    (W : (σ →₀ ℕ) → E →ₗ[ZMod p] Matrix ι ι (ZMod p)) : Prop :=
  ∃ (program : SignedMachine.Program) (advice : List Bool), ProgramCode.WellFormed program ∧
    (ProgramCode.encode program).length + advice.length ≤ bits ∧
    ∀ μ : σ →₀ ℕ, μ.degree ≤ L → ∀ a i j,
      W μ a i j = (SignedMachine.pathSum program
        (ProgramCode.encode program ++ advice ++ address μ a i j) steps : ZMod p)

variable (E) (n s : ℕ) (ι)

/-- The arithmetic assertion furnished by the effective residue-pins construction for the
integral parse coordinates. The distinguished nonzero index is chosen only after the vector. -/
def HasEffectiveQueryPins
    (address : (Parameter n s →₀ ℕ) → E → ι → ι → List Bool) (L bits steps : ℕ) : Prop :=
  ∃ (W : (Parameter n s →₀ ℕ) → E →ₗ[ZMod p] Matrix ι ι (ZMod p)) (Ω : ι → ZMod p),
    Ω ≠ 0 ∧ EntryRoutine address L bits steps W ∧
    ∀ G : MvPolynomial (Query n) (ZMod p), (aeval (queryPolynomial E s) G).totalDegree ≤ L →
      pinMatrix W (aeval (queryPolynomial E s) G) *ᵥ Ω =
        eval (fun x => (signedWitness x : ZMod p)) G • Ω

/-- The weighted program assertion for all entry routines within the fixed budgets.
`assign i` labels precisely the retained terms in the expanded contraction for row `i`. -/
def CanProgramWeightedContraction
    (address : (Parameter n s →₀ ℕ) → E → ι → ι → List Bool) (L bits steps : ℕ) : Prop :=
  ∀ (W : (Parameter n s →₀ ℕ) → E →ₗ[ZMod p] Matrix ι ι (ZMod p)),
    EntryRoutine address L bits steps W → ∀ H : ι,
    ∃ (G : ι → MvPolynomial (Query n) (ZMod p)) (count : ι → ℕ)
      (μ : (i : ι) → Fin (count i) → Parameter n s →₀ ℕ) (a : (i : ι) → Fin (count i) → E),
      (∀ i, (aeval (queryPolynomial E s) (G i)).totalDegree ≤ L) ∧
      (∀ i, aeval (queryPolynomial E s) (G i) = ∑ e, monomial (μ i e) (a i e)) ∧
      ∀ j, eval (fun x => (signedWitness x : ZMod p)) (G j) = (if j = H then 1 else 0) +
        ∑ i, ∑ e, W (μ i e) (a i e) i j

/-- One effective residue readout rules out the corresponding universal programmed contraction. -/
theorem effectivePins_exclude_programmedContraction
    (address : (Parameter n s →₀ ℕ) → E → ι → ι → List Bool) (L bits steps : ℕ)
    (hpins : HasEffectiveQueryPins (p := p) E ι n s address L bits steps) :
    ¬ CanProgramWeightedContraction (p := p) E ι n s address L bits steps := by
  classical
  intro hprogram
  obtain ⟨W, Ω, hn, hentry, heigen⟩ := hpins
  obtain ⟨H, hH⟩ : ∃ i, Ω i ≠ 0 := by simpa [funext_iff] using hn
  obtain ⟨G, count, μ, a, hdeg, hexp, hpr⟩ := hprogram W hentry H
  exact boundary_program_impossible W Ω H hH (queryPolynomial E s) _ G L hdeg heigen _ μ a hexp hpr

/-- When descent yields effective pins from the image closure and shortening supplies the
program, the size bound fails for the actual signed witness at this length. -/
theorem signedWitness_size_gt_of_programmed_pins
    (address : (Parameter n s →₀ ℕ) → E → ι → ι → List Bool) (L bits steps : ℕ) (hn : 0 < n)
    (hdescent : InParseBoundary k n s → HasEffectiveQueryPins (p := p) E ι n s address L bits steps)
    (hprogram : CanProgramWeightedContraction (p := p) E ι n s address L bits steps) :
    s < degreeBorderSize n (signedWitnessPolynomial k n) := by
  by_contra! hs
  exact effectivePins_exclude_programmedContraction E ι n s address L bits steps
    (hdescent (signedWitness_mem_parseClosure k hn hs)) hprogram

/-- Excluding the parse boundary at the manuscript's integer budget gives the real
stretched-exponential degree-component lower bound at every sufficiently large length. -/
theorem signedWitnessHardness_of_excluded_parseBoundaries (k : Type*) [Field k] (ε : ℝ)
    (h : ∀ᶠ n : ℕ in atTop, ¬ InParseBoundary k n ⌊(2 : ℝ) ^ ((n : ℝ) ^ ε)⌋₊) :
    SignedWitnessHardness k ε := by
  filter_upwards [h, eventually_gt_atTop 0] with n h hn
  change _ ≤ (degreeBorderSize n (signedWitnessPolynomial k n) : ℝ)
  apply le_of_lt
  apply (Nat.floor_lt (by positivity)).mp
  apply lt_of_not_ge
  intro hs
  exact h (signedWitness_mem_parseClosure k hn hs)

/-- A fixed finite encoding of the reduction prime, extension-field coefficients, pin indices,
and machine resource limits. The encoding is shared by descent and the programmed simulation. -/
structure PinLayout (n s : ℕ) where
  prime : ℕ
  prime_fact : Fact prime.Prime
  extensionDegree : ℕ
  degree_pos : 0 < extensionDegree
  indices : ℕ
  degreeLimit : ℕ
  adviceBits : ℕ
  steps : ℕ
  address : (Parameter n s →₀ ℕ) → @GaloisField prime prime_fact extensionDegree →
    Fin indices → Fin indices → List Bool

namespace PinLayout

variable {n s : ℕ}

def hasPins (P : PinLayout n s) : Prop :=
  letI := P.prime_fact
  HasEffectiveQueryPins (p := P.prime) (GaloisField P.prime P.extensionDegree)
    (Fin P.indices) n s P.address P.degreeLimit P.adviceBits P.steps

def canProgram (P : PinLayout n s) : Prop :=
  letI := P.prime_fact
  CanProgramWeightedContraction (p := P.prime) (GaloisField P.prime P.extensionDegree)
    (Fin P.indices) n s P.address P.degreeLimit P.adviceBits P.steps

theorem incompatible (P : PinLayout n s) (hpins : P.hasPins) : ¬ P.canProgram := by
  let := P.prime_fact
  exact effectivePins_exclude_programmedContraction _ _ n s _ _ _ _ hpins

/-- Positive characteristic retains the original prime. In characteristic zero a different
reduction prime is allowed at each input length. -/
def carriesReducedBoundary (P : PinLayout n s) (k : Type*) [Field k] : Prop :=
  letI := P.prime_fact
  (ringChar k = 0 ∨ P.prime = ringChar k) ∧ InParseBoundary (ZMod P.prime) n s

end PinLayout

/-- The integer size cutoff in the border-stretch contradiction. -/
noncomputable def stretchBudget (ε : ℝ) (n : ℕ) : ℕ := ⌊(2 : ℝ) ^ ((n : ℝ) ^ ε)⌋₊

/-- Row simulation from the shortening, for every acceptable pin layout and every entry
routine fitting that layout. `allowed` specifies the resource bounds and the reductions of the
fixed gadget data that the simulation can use. -/
def WeightedProgramSimulation (ε : ℝ)
    (allowed : ∀ n, Set (PinLayout n (stretchBudget ε n))) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ P ∈ allowed n, P.canProgram

/-- Sections 9 and 10 must supply a common admissible prime, a reduced parse boundary, and an
effective table at each sufficiently large length satisfying the small-border hypothesis. -/
def EffectivePrimeDescent (k : Type*) [Field k] (ε : ℝ)
    (allowed : ∀ n, Set (PinLayout n (stretchBudget ε n))) : Prop :=
  ∀ᶠ n : ℕ in atTop, InParseBoundary k n (stretchBudget ε n) →
    ∃ P ∈ allowed n, P.carriesReducedBoundary k ∧ P.hasPins

/-- The analytic and algebraic constructions exclude every sufficiently large length whose
signed witness has border size at most the integer cutoff. -/
theorem signedWitnessHardness_of_prime_descent_and_simulation (k : Type*) [Field k] {ε : ℝ}
    {allowed : ∀ n, Set (PinLayout n (stretchBudget ε n))}
    (simulation : WeightedProgramSimulation ε allowed) (descent : EffectivePrimeDescent k ε allowed) :
    SignedWitnessHardness k ε := by
  apply signedWitnessHardness_of_excluded_parseBoundaries
  filter_upwards [simulation, descent] with n hsim hdesc
  intro hsmall
  obtain ⟨P, hP, _, hpin⟩ := hdesc hsmall
  exact P.incompatible hpin (hsim P hP)

/-- The profiled shortening and its fixed format are chosen before the exponent and admissible
resource bounds. The prime and advice may vary at each length. The two remaining source inputs
are weighted program simulation and effective prime descent on those same bounds. -/
theorem borderStretch_of_simulation_and_descent (k : Type*) [Field k] (D : ℕ) (hD : 2 ≤ D)
    (shortening : Crossing.HasProfileShortening k D)
    (constructions : 2 ≤ D → Crossing.HasProfileShortening k D →
      ∃ ε : ℝ, 0 < ε ∧ ∃ allowed : ∀ n, Set (PinLayout n (stretchBudget ε n)),
        WeightedProgramSimulation ε allowed ∧ EffectivePrimeDescent k ε allowed) :
    ∃ ε : ℝ, 0 < ε ∧ SignedWitnessHardness k ε := by
  obtain ⟨ε, hε, _, hs, hd⟩ := constructions hD shortening
  exact ⟨ε, hε, signedWitnessHardness_of_prime_descent_and_simulation k hs hd⟩

end
end VNP

end SpectralBooks
end LinearAlgebra
end OAI
end
