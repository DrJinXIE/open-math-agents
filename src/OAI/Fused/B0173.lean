-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0156x1
import OAI.Fused.B0164
import OAI.Fused.B0042x3
import OAI.Fused.B0053
import OAI.LinearAlgebra.SpectralBooks.DiagonalProduct
import OAI.Fused.B0151
import OAI.Fused.B0126x0
import OAI.Fused.B0114x3
import OAI.Fused.B0052

-- SOURCE OAI.LinearAlgebra.SpectralBooks.GridPrivateWidth
section
/-! # Diagonal price on an arbitrary subset of one private grid -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped Classical

section

variable {ι : Type*} [Fintype ι]

/-- In a single page the private sites are either at half scale or at zero. -/
private theorem meanWidth_private_placement (n : ℕ) (page : Option Bool) (k : Bool)
    (T : Finset (cubeGrid ι n)) (hT : T.Nonempty) :
    meanWidth ((T.image (gridLabel k)).image (gridPlacement page)) ((hT.image _).image _) =
      (if page = none ∨ page = some k then (1 / 2 : ℝ) else 0) *
        meanWidth (T.image Subtype.val) (hT.image _) := by
  let r : ℝ := if page = none ∨ page = some k then 1 / 2 else 0
  have hr : 0 ≤ r := by dsimp [r]; split <;> norm_num
  have he : (T.image (gridLabel k)).image (gridPlacement page) =
      (T.image Subtype.val).image (fun x : EuclideanSpace ℝ ι ↦ r • x) := by
    simp only [Finset.image_image]
    apply Finset.image_congr
    intro x _
    by_cases h : page = none ∨ page = some k <;> simp [r, h]
  simp only [he]
  convert! meanWidth_smul (T.image Subtype.val) (hT.image _) hr using 2
  ext x
  simp only [Finset.mem_image]

/-- Two active half-scale placements and one zero placement sum to the
Euclidean width of any nonempty subset of one private grid. -/
theorem sumPlacedDiagonal_gridLabel_image (n : ℕ) (k : Bool) (T : Finset (cubeGrid ι n))
    (hT : T.Nonempty) :
    sumPlacedDiagonal (T.image (gridLabel k)) (hT.image _) =
      meanWidth (T.image Subtype.val) (hT.image _) := by
  cases k <;> simp [sumPlacedDiagonal, meanWidth_private_placement n _ _ T hT] <;> ring

namespace DoubledGridPrices

variable {X : ℕ → Type*} [∀ n, MetricSpace (X n)] (P : DoubledGridPrices ι X)

/-- The selected price restricted to one private grid agrees with Gaussian
mean width on every nonempty subset of its Euclidean coordinates. -/
theorem private_grid_price (n : ℕ) (k : Bool) (T : Finset (cubeGrid ι n)) (hT : T.Nonempty) :
    P.diagonal n (T.image (P.family.site n k)) = meanWidth (T.image Subtype.val) (hT.image _) := by
  have h := P.private_eq n k (T.image (gridLabel k)) (hT.image _)
    (Finset.image_mono _ (Finset.subset_univ T))
  rw [sumPlacedDiagonal_gridLabel_image n k T hT, Finset.image_image] at h
  exact h

end DoubledGridPrices
end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GridPriceLimit
section
/-! # Diagonal prices in the ultralimit of the doubled grids

A placement of binary diagonal indices pays at most the sum of their displacements.
This gives a price on finite sets of points of the separated ultralimit, even when
indices with different representatives coincide in the limit. For the fixed list
of marked corners its price is exactly the price of the union of the finite grids.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open Filter HyperbolicObstruction MetricLimit
open scoped Topology Classical

section

/-- Transport of the binary diagonal, whose local dimensions are two. -/
def DiagonalTransport {Y : Type*} [MetricSpace Y] (δ : Finset Y → ℝ) : Prop :=
  ∀ (k : ℕ) (p q : Fin k → Y),
    dist (δ (Finset.univ.image p)) (δ (Finset.univ.image q)) ≤ ∑ a, dist (p a) (q a)

theorem DiagonalTransport.finite {Y A : Type*} [MetricSpace Y] [Fintype A]
    {δ : Finset Y → ℝ} (h : DiagonalTransport δ) (p q : A → Y) :
    dist (δ (Finset.univ.image p)) (δ (Finset.univ.image q)) ≤ ∑ a, dist (p a) (q a) := by
  let e := (Fintype.equivFin A).symm
  have himage (f : A → Y) : Finset.univ.image (f ∘ e) = Finset.univ.image f := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, e.surjective.exists]
  simpa only [himage, Function.comp_apply, e.sum_comp (fun a ↦ dist (p a) (q a))] using
    h _ (p ∘ e) (q ∘ e)

/-- For a diagonal, the transport bound also follows directly from the wire
law and the inequality for intersecting sets. -/
theorem diagonalTransport_of_wire {Y : Type*} [MetricSpace Y] (δ : Finset Y → ℝ)
    (hw : ∀ x y, δ {x, y} = dist x y) (hs : IntersectingSubmodular δ)
    (hm : ∀ ⦃S T⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T) : DiagonalTransport δ := by
  have hz (x : Y) : δ {x} = 0 := by simpa using hw x x
  intro k p q
  by_cases hk : Nonempty (Fin k)
  · have bound (f g : Fin k → Y) : δ (Finset.univ.image f) - δ (Finset.univ.image g) ≤
        ∑ i, dist (f i) (g i) := by
      let Q := Finset.univ.image g
      have step (T : Finset (Fin k)) :
          δ (Q ∪ T.image f) ≤ δ Q + ∑ i ∈ T, dist (f i) (g i) := by
        induction T using Finset.induction_on with
        | empty => simp
        | @insert i T hi ih =>
          have hsub : {g i} ⊆ Q ∪ T.image f :=
            Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
          have h := intersectingSubmodular_union_increment hs hm
            (Finset.singleton_nonempty (g i)) hsub {f i}
          rw [Finset.singleton_union, hw, hz, sub_zero, dist_comm (g i)] at h
          rw [Finset.image_insert, Finset.union_insert, Finset.sum_insert hi]
          rw [Finset.union_singleton] at h
          linarith
      have hh := hm (Finset.univ_nonempty.image f) (Finset.subset_union_right (s₁ := Q))
      linarith [step Finset.univ]
    rw [Real.dist_eq, abs_le]
    refine ⟨?_, bound p q⟩
    have h := bound q p
    simp_rw [dist_comm (q _) (p _)] at h
    linarith
  · have : IsEmpty (Fin k) := not_nonempty_iff.mp hk
    simp

variable {U : Ultrafilter ℕ} {X : ℕ → Type*} [∀ n, MetricSpace (X n)] {o : ∀ n, X n}

private def diagRep (x : Space (U := U) (o := o)) : Bounded U X o :=
  (SeparationQuotient.surjective_mk x).choose

private theorem point_diagRep (x : Space (U := U) (o := o)) : point (diagRep x) = x :=
  (SeparationQuotient.surjective_mk x).choose_spec

/-- The price of the binary diagonal on a finite set in the separated ultralimit. -/
def metricLimitDiagonal (δ : ∀ n, Finset (X n) → ℝ)
    (S : Finset (Space (U := U) (o := o))) : ℝ :=
  limUnder (U : Filter ℕ) fun n ↦ δ n (S.image fun x ↦ (diagRep x).val n)

/-- A finite list of bounded representatives computes the price on its set of limit sites. -/
theorem tendsto_metricLimitDiagonal {A : Type*} [Fintype A] [Nonempty A]
    (δ : ∀ n, Finset (X n) → ℝ) (hz : ∀ n x, δ n {x} = 0)
    (hm : ∀ n, DiagonalTransport (δ n)) (p : A → Bounded U X o) :
    Tendsto (fun n ↦ δ n (Finset.univ.image fun a ↦ (p a).val n)) (U : Filter ℕ)
      (𝓝 (metricLimitDiagonal δ (Finset.univ.image (point ∘ p)))) := by
  let H := fun n (x : A → X n) ↦ δ n (Finset.univ.image x)
  have hzero (n : ℕ) (x : X n) : H n (fun _ ↦ x) = 0 := by
    dsimp [H]
    rw [Finset.image_const Finset.univ_nonempty, hz]
  have hmove (n : ℕ) (x y : A → X n) :
      dist (H n x) (H n y) ≤ ∑ a, dist (x a) (y a) * 1 := by
    simpa [H] using (hm n).finite x y
  let q := diagRep ∘ point ∘ p
  have he : point ∘ q = point ∘ p := funext fun _ ↦ point_diagRep _
  have h := tendsto_metricLimitPrice (fun _ ↦ (1 : ℝ)) H hzero hmove q
  rw [he] at h
  have hq : metricLimitDiagonal δ (Finset.univ.image (point ∘ p)) =
      metricLimitPrice H (point ∘ p) := by
    simpa only [metricLimitDiagonal, Finset.image_image, H, q, Function.comp_def] using h.limUnder_eq
  rw [hq]
  exact tendsto_metricLimitPrice _ H hzero hmove p

private theorem image_subtype_univ {A B : Type*} (S : Finset A) (f : A → B) :
    Finset.univ.image (fun x : S ↦ f x.val) = S.image f := by
  ext b
  simp

private theorem tendsto_diagRep (δ : ∀ n, Finset (X n) → ℝ) (hz : ∀ n x, δ n {x} = 0)
    (hm : ∀ n, DiagonalTransport (δ n)) (S : Finset (Space (U := U) (o := o))) (hS : S.Nonempty) :
    Tendsto (fun n ↦ δ n (S.image fun x ↦ (diagRep x).val n)) (U : Filter ℕ) (𝓝 (metricLimitDiagonal δ S)) := by
  let := hS.to_subtype
  have h := tendsto_metricLimitDiagonal δ hz hm (fun x : S ↦ diagRep x.val)
  have he (n : ℕ) := image_subtype_univ S (fun x ↦ (diagRep x).val n)
  simp only [Function.comp_def, point_diagRep, he] at h
  simpa only [Finset.univ_eq_attach, Finset.attach_image_val] using h

/-- Monotonicity of diagonal prices on nonempty finite sets passes to the ultralimit. -/
theorem metricLimitDiagonal_mono (δ : ∀ n, Finset (X n) → ℝ) (hz : ∀ n x, δ n {x} = 0)
    (ht : ∀ n, DiagonalTransport (δ n))
    (hm : ∀ n ⦃S T⦄, S.Nonempty → S ⊆ T → δ n S ≤ δ n T)
    {S T : Finset (Space (U := U) (o := o))} (hS : S.Nonempty) (hST : S ⊆ T) :
    metricLimitDiagonal δ S ≤ metricLimitDiagonal δ T := by
  apply le_of_tendsto_of_tendsto' (tendsto_diagRep δ hz ht S hS) (tendsto_diagRep δ hz ht T (hS.mono hST))
  exact fun n ↦ hm n (hS.image _) (Finset.image_subset_image hST)

/-- Intersecting submodularity also passes to the separated ultralimit. -/
theorem metricLimitDiagonal_submodular (δ : ∀ n, Finset (X n) → ℝ) (hz : ∀ n x, δ n {x} = 0)
    (ht : ∀ n, DiagonalTransport (δ n))
    (hm : ∀ n ⦃S T⦄, S.Nonempty → S ⊆ T → δ n S ≤ δ n T)
    (hs : ∀ n, IntersectingSubmodular (δ n)) :
    IntersectingSubmodular (metricLimitDiagonal (U := U) (o := o) δ) := by
  intro A B hI
  have hA := hI.mono Finset.inter_subset_left
  have hB := hI.mono Finset.inter_subset_right
  have hU := hA.mono (Finset.subset_union_left (s₂ := B))
  apply le_of_tendsto_of_tendsto' ((tendsto_diagRep δ hz ht _ hU).add (tendsto_diagRep δ hz ht _ hI))
    ((tendsto_diagRep δ hz ht _ hA).add (tendsto_diagRep δ hz ht _ hB))
  intro n
  let f := fun x : Space (U := U) (o := o) ↦ (diagRep x).val n
  have hsub : (A ∩ B).image f ⊆ A.image f ∩ B.image f :=
    Finset.subset_inter (Finset.image_subset_image Finset.inter_subset_left)
      (Finset.image_subset_image Finset.inter_subset_right)
  have hi := hm n (hI.image f) hsub
  have hh := hs n ((hI.image f).mono hsub)
  change δ n ((A ∪ B).image f) + δ n ((A ∩ B).image f) ≤ δ n (A.image f) + δ n (B.image f)
  rw [Finset.image_union]
  linarith

namespace DoubledGridFamily

variable {ι : Type*} [Fintype ι] (G : DoubledGridFamily ι o)

/-- Private equality for a finite diagonal expressed in the doubled coordinates. -/
def HasPrivateDiagonalPrices (δ : ∀ n, Finset (X n) → ℝ) : Prop :=
  ∀ n k (T : Finset (cubeGrid ι n)) (hT : T.Nonempty),
    δ n (T.image (G.site n k)) = meanWidth (T.image Subtype.val) (hT.image _)

/-- A private page in the ultralimit has its Euclidean diagonal price on every
nonempty finite configuration of the doubled cube. -/
theorem chart_diagonal_price (hU : (U : Filter ℕ) ≤ atTop)
    (δ : ∀ n, Finset (X n) → ℝ) (hz : ∀ n x, δ n {x} = 0)
    (ht : ∀ n, DiagonalTransport (δ n)) (hpriv : G.HasPrivateDiagonalPrices δ)
    (k : Bool) (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty)
    (hc : (S : Set _) ⊆ coordinateCube ι 2) :
    metricLimitDiagonal δ (S.image (G.chart U k)) = meanWidth S hS := by
  let := hS.to_subtype
  let a (n : ℕ) (x : S) : cubeGrid ι n := ⟨_, gridPoint_mem n x.val⟩
  let p (x : S) := G.gridSection U k x.val
  have hl := tendsto_metricLimitDiagonal δ hz ht p
  have hw := tendsto_meanWidth_image (fun x : S ↦ tendsto_gridPoint (hc x.property))
  have he (n : ℕ) : δ n (Finset.univ.image (fun x : S ↦ (p x).val n)) =
      meanWidth (Finset.univ.image (fun x : S ↦ gridPoint n x.val)) (Finset.univ_nonempty.image _) := by
    simpa only [Finset.image_image, Function.comp_def, p, gridSection, a] using
      hpriv n k (Finset.univ.image (a n)) (Finset.univ_nonempty.image _)
  have hh := tendsto_nhds_unique hl ((hw.mono_left hU).congr fun n ↦ (he n).symm)
  change metricLimitDiagonal δ (Finset.univ.image (fun x : S ↦ G.chart U k x.val)) = _ at hh
  rw [image_subtype_univ S (G.chart U k)] at hh
  simp only [Finset.univ_eq_attach, Finset.attach_image_val] at hh
  exact hh

private theorem corners_mem_grid (n : ℕ) {z : EuclideanSpace ℝ ι}
    (hz : z ∈ coordinateCubeCorners ι 2) : z ∈ cubeGrid ι n := by
  rw [doubled_cube_corners] at hz
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
  exact double_corner_mem_cubeGrid n hv

private theorem width_cubeGrid_eq_corners (n : ℕ) :
    meanWidth (cubeGrid ι n) ⟨_, zero_mem_cubeGrid ι n⟩ =
      meanWidth (coordinateCubeCorners ι 2) (coordinateCubeCorners_nonempty ι 2) := by
  have hsub : coordinateCubeCorners ι 2 ⊆ cubeGrid ι n := fun _ hz ↦ corners_mem_grid n hz
  have h := meanWidth_union_of_subset_convexHull (coordinateCubeCorners_nonempty ι 2)
    (T := cubeGrid ι n) (by rw [convexHull_coordinateCubeCorners (by norm_num : (0 : ℝ) ≤ 2)]
                            exact cubeGrid_subset ι n)
  convert! h using 1
  congr 1
  convert! (Finset.union_eq_right.mpr hsub).symm using 1
  congr! 3

private theorem image_bool_prod {A Y : Type*} [Fintype A] (f : Bool → A → Y) :
    Finset.univ.image (fun j : Bool × A ↦ f j.1 j.2) =
      Finset.univ.image (f false) ∪ Finset.univ.image (f true) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, Prod.exists, Bool.exists_bool]

/-- The diagonal on the union of the outer corner sets in the two limiting
pages costs three times the width of the inner cube. The finite grid unions
are allowed to have unbounded cardinality. -/
theorem corner_union_limit_price
    (δ : ∀ n, Finset (X n) → ℝ) (hz : ∀ n x, δ n {x} = 0)
    (ht : ∀ n, DiagonalTransport (δ n))
    (hm : ∀ n ⦃S T⦄, S.Nonempty → S ⊆ T → δ n S ≤ δ n T)
    (hs : ∀ n, IntersectingSubmodular (δ n))
    (hpriv : G.HasPrivateDiagonalPrices δ)
    (hfull : ∀ n, δ n (G.gridSites n false ∪ G.gridSites n true) = 3 * innerCubeWidth ι) :
    metricLimitDiagonal δ ((coordinateCubeCorners ι 2).image (G.chart U false) ∪
      (coordinateCubeCorners ι 2).image (G.chart U true)) = 3 * innerCubeWidth ι := by
  let W := coordinateCubeCorners ι 2
  have hW : W.Nonempty := coordinateCubeCorners_nonempty ι 2
  let := hW.to_subtype
  let a (n : ℕ) (z : W) : cubeGrid ι n := ⟨z.val, corners_mem_grid n z.property⟩
  let p (j : Bool × W) := G.gridSection U j.1 j.2.val
  have hfix (n : ℕ) (k : Bool) (z : W) :
      (p (k,z)).val n = G.site n k (a n z) :=
    congrArg (G.site n k) (Subtype.ext (gridPoint_eq_of_mem (corners_mem_grid n z.property)))
  have hlim := tendsto_metricLimitDiagonal δ hz ht p
  have him : Finset.univ.image (point ∘ p) =
      W.image (G.chart U false) ∪ W.image (G.chart U true) := by
    change Finset.univ.image (fun j : Bool × W ↦ G.chart U j.1 j.2.val) = _
    rw [image_bool_prod (fun k (z : W) ↦ G.chart U k z.val),
      image_subtype_univ W (G.chart U false), image_subtype_univ W (G.chart U true)]
  rw [him] at hlim
  apply tendsto_nhds_unique hlim
  apply tendsto_const_nhds.congr
  intro n
  let T := Finset.univ.image (a n)
  have hT : T.Nonempty := Finset.univ_nonempty.image _
  have ha : T.image Subtype.val = W := by
    simp only [T, Finset.image_image, Function.comp_def, a, Finset.univ_eq_attach, Finset.attach_image_val]
  let : Nonempty (cubeGrid ι n) := ⟨⟨0, zero_mem_cubeGrid ι n⟩⟩
  have he (k : Bool) : δ n (T.image (G.site n k)) = δ n (G.gridSites n k) := by
    rw [hpriv n k T hT, gridSites, hpriv n k _ Finset.univ_nonempty]
    simpa only [ha, Finset.univ_eq_attach, Finset.attach_image_val, W] using
      (width_cubeGrid_eq_corners (ι := ι) n).symm
  have hi (k : Bool) : T.image (G.site n k) ⊆ G.gridSites n k :=
    Finset.image_subset_image (Finset.subset_univ _)
  have hfinite := union_price_eq_of_eq_on_subsets (hs n) (hm n) (hT.image _) (hT.image _)
    (hi false) (hi true) (he false) (he true)
  have hj : Finset.univ.image (fun j : Bool × W ↦ (p j).val n) =
      T.image (G.site n false) ∪ T.image (G.site n true) := by
    rw [image_bool_prod (fun k (z : W) ↦ (p (k,z)).val n)]
    simp only [hfix, T, Finset.image_image, Function.comp_def]
  rw [hj, hfinite, hfull]

end DoubledGridFamily

namespace DoubledGridPrices

variable {ι : Type*} [Fintype ι] (P : DoubledGridPrices ι X)

/-- The price retained on finite sets of points in the pointed ultralimit of
the doubled configurations. -/
abbrev limitDiagonal (U : Ultrafilter ℕ) :=
  metricLimitDiagonal (U := U) (o := fun n ↦ P.place n gridCenter) P.diagonal

theorem diagonal_singleton (n : ℕ) (x : X n) : P.diagonal n {x} = 0 := by
  simpa using P.wire n x x

theorem diagonal_transport (n : ℕ) : DiagonalTransport (P.diagonal n) :=
  diagonalTransport_of_wire _ (P.wire n) (P.submod n) (P.mono n)

theorem chart_width (hU : (U : Filter ℕ) ≤ atTop) (k : Bool)
    (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty) (hc : (S : Set _) ⊆ coordinateCube ι 2) :
    P.limitDiagonal U (S.image (P.family.chart U k)) = meanWidth S hS :=
  P.family.chart_diagonal_price hU _ P.diagonal_singleton P.diagonal_transport
    P.private_grid_price k S hS hc

theorem chart_corner_union_price (U : Ultrafilter ℕ) :
    P.limitDiagonal U ((coordinateCubeCorners ι 2).image (P.family.chart U false) ∪
      (coordinateCubeCorners ι 2).image (P.family.chart U true)) = 3 * innerCubeWidth ι :=
  P.family.corner_union_limit_price _ P.diagonal_singleton P.diagonal_transport
    P.mono P.submod P.private_grid_price P.grid_union_price

/-- Equation (book-independence) for the actual limit price from the finite
doubled grids in CAT(0) spaces. -/
theorem chart_independence (hU : (U : Filter ℕ) ≤ atTop) (hX : ∀ n, CATZero (X n))
    (L N : Finset (EuclideanSpace ℝ ι)) (hL : (L : Set _) ⊆ coordinateCube ι 2)
    (hN : (N : Set _) ⊆ coordinateCube ι 2) :
    let f := P.family.chart U false
    let g := P.family.chart U true
    let K := (coordinateCubeCorners ι 1).image f
    P.limitDiagonal U (K ∪ L.image f ∪ N.image g) =
      P.limitDiagonal U (K ∪ L.image f) + P.limitDiagonal U (K ∪ N.image g) - P.limitDiagonal U K :=
  doubled_cube_diagonal_independence
    (metricLimitDiagonal_submodular _ P.diagonal_singleton P.diagonal_transport P.mono P.submod)
    (fun _ _ hS hST ↦ metricLimitDiagonal_mono _ P.diagonal_singleton P.diagonal_transport P.mono hS hST)
    _ _ (P.family.charts_agree U hU hX) (P.chart_width hU false) (P.chart_width hU true)
    (P.chart_corner_union_price U) L N hL hN

end DoubledGridPrices
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpectralGridLimit
section
/-! # The spectral diagonal on the doubled-grid ultralimit

The joint ultralimit of all placed tensor prices and the finite-set
construction for the grids give the same diagonal price on every finite set.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SpectralPlacementPrices

open Filter Topology HyperbolicObstruction MetricLimit SiteTensor
open scoped Classical

variable {K : Type*} [Field K] {X : ℕ → Type*} [∀ n, MetricSpace (X n)] {o : ∀ n, X n}

/-- The binary diagonal of the full spectral structure on the metric ultralimit
agrees with the representative-based finite-set price of the grids. -/
theorem metricLimit_diagonal (U : Ultrafilter ℕ) (P : ∀ n, SpectralPlacementPrices K (X n))
    (S : Finset (Space (U := U) (o := o))) :
    (metricLimit U P).diagonal S = metricLimitDiagonal (fun n ↦ (P n).diagonal) S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [metricLimitDiagonal]
    exact tendsto_const_nhds.limUnder_eq.symm
  let z (i : Fin S.card) := (S.equivFin.symm i).val
  have : Nonempty (Fin S.card) := Fin.pos_iff_nonempty.mp (Finset.card_pos.mpr hS)
  let r (i : Fin S.card) := (SeparationQuotient.surjective_mk (z i)).choose
  have hr (i) : point (r i) = z i := (SeparationQuotient.surjective_mk (z i)).choose_spec
  have hset : Finset.univ.image (point ∘ r) = S := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, hr]
    constructor
    · rintro ⟨i, rfl⟩
      exact (S.equivFin.symm i).prop
    · intro hx
      exact ⟨S.equivFin ⟨x,hx⟩, by simp [z]⟩
  have hd := tendsto_metricLimitDiagonal (fun n ↦ (P n).diagonal)
    (fun n ↦ (P n).diagonal_singleton) (fun n _ p q ↦ (P n).diagonal_transport p q) r
  have hp := metricLimit_price_tendsto U P (Raw.diagonal (Fin S.card) K (Fin 2)) r
  simp only [price_binaryDiagonal_eq, hset] at hp hd
  exact tendsto_nhds_unique hp hd

end SpectralPlacementPrices

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GridTensorDoubling
section
/-! # From the tensor evaluations in the doubling theorem to the finite grids

All three comparison prices come from the same Euclidean spectral space. The
resulting tensor evaluations, after isometric extension, give the input to the
metric and diagonal ultralimit constructions.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
section
open SiteTensor

variable {ι : Type} [Fintype ι] {F : Type*} [Field F] {X : ℕ → Type*} [∀ n, MetricSpace (X n)]

/-- Place the binary diagonal on the specified labels, with scalar slots at all other labels. -/
def gridSupportDiagonal (F : Type*) [Field F] {n : ℕ} (S : Finset (DoubledGridSite ι n)) :
    Raw.{0} (DoubledGridSite ι n) F := (Raw.diagonal S F (Fin 2)).group Subtype.val

theorem gridSupportDiagonal_ne_zero {n : ℕ} {S : Finset (DoubledGridSite ι n)} (hS : S.Nonempty) :
    (gridSupportDiagonal F S).coeff ≠ 0 := by
  apply (Raw.group_ne_zero_iff ..).mpr
  intro he
  obtain ⟨i, hi⟩ := hS
  have h := congrFun he (fun _ ↦ (0 : Fin 2))
  rw [Raw.diagonal_coeff_at (⟨i, hi⟩ : S)] at h
  rw [ite_eq_left (fun _ ↦ rfl)] at h
  exact one_ne_zero (α := F) h

/-- A privately supported diagonal has scalar coordinate spaces outside the private grid. -/
theorem gridSupportDiagonal_private {n : ℕ} {S : Finset (DoubledGridSite ι n)} {k : Bool}
    (hs : S ⊆ gridLabels ι n k) (i : DoubledGridSite ι n) (hi : i ∉ gridLabels ι n k) :
    Subsingleton ((gridSupportDiagonal F S).Leg i) := by
  have : IsEmpty {j : S // (j : DoubledGridSite ι n) = i} :=
    ⟨fun j ↦ hi (j.property ▸ hs j.val.property)⟩
  exact inferInstanceAs (Subsingleton ({j : S // (j : DoubledGridSite ι n) = i} → Fin 2))

/-- The candidate upper price on tensors is the sum of the three original placed prices. -/
def sumGridTensorPrices (H : SpectralPlacementPrices F (EuclideanSpace ℝ ι))
    {n : ℕ} (T : Raw.{0} (DoubledGridSite ι n) F) : ℝ :=
  H.price T (gridPlacement none) + H.price T (gridPlacement (some false)) +
    H.price T (gridPlacement (some true))

/-- Tensor evaluations supplied by doubling at `λ = 1` and an extension preserving them.
The global inequality applies to all nonzero tensors. Private tensors, and the full
diagonal on the two grids with the auxiliary sites excluded, attain equality. -/
structure RealizedGridDoubling (H : SpectralPlacementPrices F (EuclideanSpace ℝ ι))
    (Q : ∀ n, SpectralPlacementPrices F (X n)) where
  place : ∀ n, DoubledGridSite ι n → X n
  upper : ∀ n (T : Raw.{0} (DoubledGridSite ι n) F), T.coeff ≠ 0 →
    (Q n).price T (place n) ≤ sumGridTensorPrices H T
  private_eq : ∀ n k (T : Raw.{0} (DoubledGridSite ι n) F), T.coeff ≠ 0 →
    (∀ i ∉ gridLabels ι n k, Subsingleton (T.Leg i)) →
    (Q n).price T (place n) = sumGridTensorPrices H T
  joint_eq : ∀ n, let T := gridSupportDiagonal F (gridLabels ι n false ∪ gridLabels ι n true)
    (Q n).price T (place n) = sumGridTensorPrices H T

/-- The grouped diagonal has the price of the occupied set, including collisions. -/
theorem gridSupport_price {n : ℕ} {Y : Type*} [MetricSpace Y] [DecidableEq Y]
    (P : SpectralPlacementPrices F Y) (S : Finset (DoubledGridSite ι n)) (hS : S.Nonempty)
    (p : DoubledGridSite ι n → Y) : P.price (gridSupportDiagonal F S) p = P.diagonal (S.image p) := by
  let : Nonempty S := hS.to_subtype
  rw [gridSupportDiagonal, ← P.group, P.price_binaryDiagonal_eq]
  congr 1
  ext t
  simp

/-- The flat law computes the target on every grid-label diagonal, including colliding placements. -/
theorem sumGridTensorPrices_gridSupport {n : ℕ} (H : SpectralPlacementPrices F (EuclideanSpace ℝ ι))
    (hflat : ∀ (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty), H.diagonal S = meanWidth S hS)
    (S : Finset (DoubledGridSite ι n)) (hS : S.Nonempty) :
    sumGridTensorPrices H (gridSupportDiagonal F S) = sumPlacedDiagonal S hS := by
  have h (p : Option Bool) : H.price (gridSupportDiagonal F S) (gridPlacement p) =
      meanWidth (S.image (gridPlacement p)) (hS.image _) :=
    by
      rw [gridSupport_price H S hS]
      exact hflat (S.image (gridPlacement p)) (hS.image (gridPlacement p))
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (h none) (h (some false))) (h (some true))

namespace RealizedGridDoubling

variable {H : SpectralPlacementPrices F (EuclideanSpace ℝ ι)} {Q : ∀ n, SpectralPlacementPrices F (X n)}

/-- After applying the Euclidean flat law, the realized tensor inequalities supply
all finite grid price hypotheses with the canonical binary diagonal of each space. -/
def gridPrices (G : RealizedGridDoubling H Q)
    (hflat : ∀ (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty), H.diagonal S = meanWidth S hS)
    (hm : ∀ n ⦃S T⦄, S.Nonempty → S ⊆ T → (Q n).diagonal S ≤ (Q n).diagonal T)
    (hs : ∀ n, IntersectingSubmodular (Q n).diagonal) : DoubledGridPrices ι X where
  place := G.place
  diagonal n := (Q n).diagonal
  wire n := (Q n).diagonal_pair
  mono := hm
  submod := hs
  upper n S hS := by
    simpa only [gridSupport_price _ S hS, sumGridTensorPrices_gridSupport H hflat S hS] using
      G.upper n _ (gridSupportDiagonal_ne_zero hS)
  private_eq n k S hS hpriv := by
    simpa only [gridSupport_price _ S hS, sumGridTensorPrices_gridSupport H hflat S hS] using
      G.private_eq n k _ (gridSupportDiagonal_ne_zero hS) (gridSupportDiagonal_private hpriv)
  joint_eq n := by
    let S := gridLabels ι n false ∪ gridLabels ι n true
    have hS : S.Nonempty := (gridLabels_nonempty ι n false).mono Finset.subset_union_left
    exact (gridSupport_price (Q n) S hS _).symm.trans
      ((G.joint_eq n).trans (sumGridTensorPrices_gridSupport H hflat S hS))

end RealizedGridDoubling
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GridPriceSelection
section
/-! # Applying tensor doubling to the three finite grids

The mean width of the original cube is positive. Its two private sides and its
joint diagonal have the same convex hull in the shared placement. This gives
the equality and positivity hypotheses for the tensor doubling theorem.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
section
open SiteTensor SiteTensor.BookFactors

variable {F : Type*} [Field F] {ι : Type} [Fintype ι]

/-- The tensor prices selected on one mesh, before the CAT(0) extension. -/
structure SelectedGridPrice (H : SpectralPlacementPrices F (EuclideanSpace ℝ ι)) (n : ℕ) where
  price : NonzeroProduct.{0} (DoubledGridSite ι n) F →+ ℝ
  spectral : IsSpectralPrice unit_le_nonzeroClass price
  upper : ∀ T : Raw.{0} (DoubledGridSite ι n) F, classPrice price (ofRaw T) ≤ sumGridTensorPrices H T
  private_eq : ∀ k (T : Raw.{0} (DoubledGridSite ι n) F), T.coeff ≠ 0 →
    (∀ i ∉ gridLabels ι n k, Subsingleton (T.Leg i)) → classPrice price (ofRaw T) = sumGridTensorPrices H T
  joint_eq : let T := gridSupportDiagonal F (gridLabels ι n false ∪ gridLabels ι n true)
    classPrice price (ofRaw T) = sumGridTensorPrices H T

private theorem price_congr_class {I : Type} [Fintype I] [Nonempty I] {X : Type*} [MetricSpace X]
    (H : SpectralPlacementPrices F X) {T V : Raw.{0} I F} (he : ofRaw T = ofRaw V) (x : I → X) :
    H.price T x = H.price V x := by
  obtain ⟨g, _, hg⟩ := H.exists_spectralPrice_of_placement x
  rw [hg, hg, he]

private theorem sumGridTensorPrices_congr {n : ℕ} (H : SpectralPlacementPrices F (EuclideanSpace ℝ ι))
    {T V : Raw.{0} (DoubledGridSite ι n) F} (h : ofRaw T = ofRaw V) : sumGridTensorPrices H T = sumGridTensorPrices H V := by
  unfold sumGridTensorPrices
  rw [price_congr_class H h, price_congr_class H h, price_congr_class H h]

/-- Apply doubling to the actual three placements in the original Euclidean spectral space. -/
theorem exists_selected_gridPrice [Nonempty ι] (H : SpectralPlacementPrices F (EuclideanSpace ℝ ι))
    (hflat : ∀ (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty), H.diagonal S = meanWidth S hS)
    (n : ℕ) : Nonempty (SelectedGridPrice H n) := by
  let B := NoncentralGrid ι n
  let O := ↥(coordinateCubeCorners ι 1)
  let S := gridLabels ι n false ∪ gridLabels ι n true
  have hS : S.Nonempty := (gridLabels_nonempty ι n false).mono Finset.subset_union_left
  have hj : ofRaw (gridSupportDiagonal F S) = ofRaw (jointRaw F B B O) :=
    ofRaw_gridLabels_union_diagonal F ι n
  have hl : ofRaw (gridSupportDiagonal F (gridLabels ι n false)) = ofRaw ((privateDiagonal F B).leftRaw O B) :=
    ofRaw_gridLabels_false_diagonal F ι n
  have hjoint : H.price (jointRaw F B B O) (gridPlacement none) = innerCubeWidth ι := by
    rw [← price_congr_class H hj, gridSupport_price _ _ hS]
    exact (hflat _ (hS.image _)).trans (meanWidth_gridLabels_union ι n none)
  have hleft : H.price ((privateDiagonal F B).leftRaw O B) (gridPlacement none) = innerCubeWidth ι := by
    rw [← price_congr_class H hl, gridSupport_price _ _ (gridLabels_nonempty ι n false)]
    exact (hflat _ ((gridLabels_nonempty ι n false).image _)).trans (by simpa using meanWidth_gridLabels ι n none false)
  obtain ⟨g, hg, hu, heB, heC, hjoint'⟩ := doubling_of_placements H
    (gridPlacement (ι := ι) (n := n) none) (gridPlacement (some false)) (gridPlacement (some true))
    rfl rfl (by simp) (by simp) (by simp) (by simp)
    (hjoint.trans hleft.symm) (hleft ▸ innerCubeWidth_pos) 1 zero_le_one
  simp only [one_mul] at hu heB heC hjoint'
  refine ⟨⟨g, hg, hu, ?_, ?_⟩⟩
  · intro k T hT hsupport
    cases k
    · obtain ⟨p, hp⟩ := exists_privateData_left_of_subsingleton T hT
        (fun c ↦ hsupport _ (by simp [mem_gridLabels_false_iff, gridCenter]))
        (fun o ↦ hsupport _ (by simp [mem_gridLabels_false_iff, gridCenter]))
      change ofRaw (p.leftRaw O B) = ofRaw T at hp
      exact (congrArg (classPrice g) hp.symm).trans ((heB p).trans (sumGridTensorPrices_congr H hp))
    · obtain ⟨p, hp⟩ := exists_privateData_right_of_subsingleton T hT
        (fun b ↦ hsupport _ (by simp [mem_gridLabels_true_iff, gridCenter]))
        (fun o ↦ hsupport _ (by simp [mem_gridLabels_true_iff, gridCenter]))
      change ofRaw (p.rightRaw O B) = ofRaw T at hp
      exact (congrArg (classPrice g) hp.symm).trans ((heC p).trans (sumGridTensorPrices_congr H hp))
  · exact (congrArg (classPrice g) hj).trans (hjoint'.trans (sumGridTensorPrices_congr H hj.symm))

/-- Any price-preserving realization of the selected finite spectral prices gives the finite
configuration required for the CAT(0) and price ultralimits. -/
def realizedGridDoublingOfSelected {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    {H : SpectralPlacementPrices F (EuclideanSpace ℝ ι)} (Q : ∀ n, SpectralPlacementPrices F (X n))
    (g : ∀ n, SelectedGridPrice H n) (p : ∀ n, DoubledGridSite ι n → X n)
    (hp : ∀ n (T : Raw.{0} (DoubledGridSite ι n) F), (Q n).price T (p n) = classPrice (g n).price (ofRaw T)) :
    RealizedGridDoubling H Q where
  place := p
  upper n T _ := (hp n T).le.trans ((g n).upper _)
  private_eq n k T ht hs := (hp n T).trans ((g n).private_eq k T ht hs)
  joint_eq n := (hp n _).trans (g n).joint_eq

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GridPriceRealization
section
/-! # Realizing the selected grid prices as metric spaces

Every selected grid price is realized on a finite metric spectral space over
the same field. A CAT(0) extension preserving all its prices then gives the
spaces and the two grids in the book construction.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open HyperbolicObstruction
section
open SiteTensor

variable {F : Type*} [Field F]

/-- The finite wire-metric quotient realizes all raw evaluations of a spectral
price on a finite set of labels, including the zero price. -/
theorem IsSpectralPrice.exists_finite_metric_realization {I : Type} [Fintype I] [Nontrivial I]
    {g : NonzeroProduct.{0} I F →+ ℝ} (hg : IsSpectralPrice unit_le_nonzeroClass g) :
    ∃ (A : FinitePriceSpace F) (p : I → A.carrier), Function.Surjective p ∧
      ∀ T : Raw.{0} I F, A.prices.price T p = classPrice g (ofRaw T) := by
  have hrep : ∃ (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I F → _ → _)) (c : ℝ),
      0 ≤ c ∧ ∀ T : Raw.{0} I F, rawLogPrice φ c T = classPrice g (ofRaw T) := by
    rcases hg with rfl | ⟨φ, c, hc, rfl⟩
    · exact ⟨(spectrum_nonempty I F).to_subtype.some, 0, le_rfl, fun _ ↦ by simp [rawLogPrice]⟩
    · exact ⟨φ, c, hc.le, fun _ ↦ (classPrice_scaled_log _ _ _).symm⟩
  obtain ⟨φ, c, hc, hφ⟩ := hrep
  obtain ⟨X, m, P, j, hj, _, he⟩ := exists_metric_price_realization φ c hc
  let A : FinitePriceSpace F := ⟨X, m, Finite.of_surjective j hj, P⟩
  refine ⟨A, j, hj, fun T ↦ ?_⟩
  have h := he T id
  rw [hφ, ofRaw_eq_iff.mpr (Raw.group_id_equivalent T)] at h
  exact h

variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- From a Euclidean spectral space satisfying the flat law, produce the
selected prices on actual finite metric spaces at every mesh. -/
theorem exists_finite_realizedGridDoubling (H : SpectralPlacementPrices F (EuclideanSpace ℝ ι))
    (hflat : ∀ (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty), H.diagonal S = meanWidth S hS) :
    ∃ (A : ℕ → FinitePriceSpace F), Nonempty (RealizedGridDoubling H (fun n ↦ (A n).prices)) := by
  let g (n : ℕ) := (exists_selected_gridPrice H hflat n).some
  have : Nonempty (coordinateCubeCorners ι 1) := (coordinateCubeCorners_nonempty ι 1).to_subtype
  choose A p _ hp using fun n ↦ (g n).spectral.exists_finite_metric_realization
  exact ⟨A, ⟨realizedGridDoublingOfSelected (fun n ↦ (A n).prices) g p hp⟩⟩

/-- A price-preserving CAT(0) enlargement of every finite spectral space gives
actual CAT(0) spaces containing the doubled grids at all mesh sizes. -/
theorem exists_catZero_realizedGridDoubling (H : SpectralPlacementPrices F (EuclideanSpace ℝ ι))
    (hflat : ∀ (S : Finset (EuclideanSpace ℝ ι)) (hS : S.Nonempty), H.diagonal S = meanWidth S hS)
    (extendPrice : ∀ (A : FinitePriceSpace F), Nonempty A.carrier →
      ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices F Y),
        CATZero Y ∧ Nonempty (PriceEmbedding A.prices Q)) :
    ∃ (X : ℕ → Type) (_ : ∀ n, MetricSpace (X n)) (Q : ∀ n, SpectralPlacementPrices F (X n)),
      (∀ n, CATZero (X n)) ∧ Nonempty (RealizedGridDoubling H Q) := by
  obtain ⟨A, ⟨G⟩⟩ := exists_finite_realizedGridDoubling H hflat
  choose X m Q hc embed using fun n ↦ extendPrice (A n) ⟨G.place n gridCenter⟩
  let e n := (embed n).some
  let p n := (e n).map ∘ G.place n
  refine ⟨X, m, Q, hc, ⟨⟨p, ?_, ?_, ?_⟩⟩⟩
  · exact fun n T ht ↦ ((e n).price T _).le.trans (G.upper n T ht)
  · exact fun n k T ht hs ↦ ((e n).price T _).trans (G.private_eq n k T ht hs)
  · exact fun n ↦ ((e n).price _ _).trans (G.joint_eq n)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end
