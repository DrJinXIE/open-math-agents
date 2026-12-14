-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.LinearAlgebra.SpectralBooks.DiagonalProduct
import OAI.LinearAlgebra.SpectralBooks.SpectralSpace
import OAI.Fused.B0049
import OAI.LinearAlgebra.SpectralBooks.TensorGroupRaw

-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.ExtensionMatrix
section
/-! # Endpoint matrices and their two wire bounds

A matrix on two occupied slots is obtained by applying its columns or its rows
to one end of an identity wire. All other tensor sites have trivial factors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical BigOperators

namespace SiteTensor.Raw

variable {I K : Type*}

/-- A matrix placed at two named slots. The equality witnesses index exactly the
local factors present at a site. -/
def endpointMatrix (a b : I) (A B : Type) [Fintype A] [Fintype B] (M : A → B → K) :
    Raw.{0} I K :=
  ⟨fun i ↦ (i = a → A) × (i = b → B), fun _ ↦ Fintype.ofFinite _,
    fun x ↦ M ((x a).1 rfl) ((x b).2 rfl)⟩

variable [Fintype I] [Field K]

private theorem grouped_diagonal_coeff_basis (a b : I) (D : Type) [Fintype D] :
    ((diagonal (Fin 2) K D).group ![a,b]).coeff =
      Crossing.basisTensor (F := K)
        (fun (d : D) (i : I) (_ : {j : Fin 2 // ![a,b] j = i}) ↦ d) := by
  funext x
  apply Finset.sum_congr rfl
  intro d _
  let z (j : Fin 2) : D := x (![a,b] j) ⟨j, rfl⟩
  have he : (z = fun _ ↦ d) ↔ x = fun _ _ ↦ d := by
    constructor
    · intro h
      funext i ⟨j, hj⟩
      subst i
      exact congrFun h j
    · rintro rfl
      rfl
  by_cases h : z = fun _ ↦ d
  · exact (ite_eq_left h).trans (ite_eq_left (he.mp h)).symm
  · exact (ite_eq_right h).trans (ite_eq_right (h ∘ he.mpr)).symm

private theorem endpointMatrix_restricts_factor (a b : I) {A B D : Type}
    [Fintype A] [Fintype B] [Fintype D] (M : A → B → K) (L : A → D → K) (R : B → D → K)
    (hM : ∀ x y, M x y = ∑ d, L x d * R y d) :
    (endpointMatrix a b A B M).Restricts ((diagonal (Fin 2) K D).group ![a,b]) := by
  unfold Restricts
  rw [grouped_diagonal_coeff_basis]
  apply (Crossing.restriction_basisTensor_iff _ _).mpr
  refine ⟨fun i x y ↦
    (if h : i = a then L (x.1 h) (y ⟨0,h.symm⟩) else 1) *
    (if h : i = b then R (x.2 h) (y ⟨1,h.symm⟩) else 1), fun x ↦ ?_⟩
  change M ((x a).1 rfl) ((x b).2 rfl) = _
  rw [hM]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_eq_single a] <;> simp_all
  · rw [Finset.prod_eq_single b] <;> simp_all

/-- The identity wire on row labels restricts to the matrix. -/
theorem endpointMatrix_restricts_leftWire (a b : I) {A B : Type} [Fintype A] [Fintype B]
    (M : A → B → K) :
    (endpointMatrix a b A B M).Restricts ((diagonal (Fin 2) K A).group ![a,b]) := by
  apply endpointMatrix_restricts_factor a b M (fun x d ↦ if d = x then 1 else 0)
    (fun y d ↦ M d y)
  intro x y
  simp [ite_mul]

/-- The identity wire on column labels restricts to the matrix. -/
theorem endpointMatrix_restricts_rightWire (a b : I) {A B : Type} [Fintype A] [Fintype B]
    (M : A → B → K) :
    (endpointMatrix a b A B M).Restricts ((diagonal (Fin 2) K B).group ![a,b]) := by
  apply endpointMatrix_restricts_factor a b M (fun x d ↦ M x d)
    (fun y d ↦ if d = y then 1 else 0)
  intro x y
  simp [mul_ite]

private def endpointLegEquiv (a b i : I) (D : Type) :
    ({j : Fin 2 // ![a,b] j = i} → D) ≃ ((i = a → D) × (i = b → D)) where
  toFun x := (fun h ↦ x ⟨0,h.symm⟩, fun h ↦ x ⟨1,h.symm⟩)
  invFun x t := by
    obtain ⟨t,ht⟩ := t
    by_cases h : t = 0
    · exact x.1 ((h ▸ ht : ![a,b] (0 : Fin 2) = i).symm)
    · have h1 : t = 1 := by omega
      exact x.2 ((h1 ▸ ht : ![a,b] (1 : Fin 2) = i).symm)
  left_inv x := by
    funext ⟨t,ht⟩
    fin_cases t <;> rfl
  right_inv x := by rfl

/-- An identity endpoint matrix is the placed two-slot diagonal. -/
theorem ofRaw_endpointMatrix_diagonal (a b : I) (A : Type) [Fintype A] :
    ofRaw (endpointMatrix a b A A (fun x y ↦ if x = y then (1 : K) else 0)) =
      ofRaw ((diagonal (Fin 2) K A).group ![a,b]) := by
  symm
  apply ofRaw_eq_iff.mpr (reindex_equivalent (fun i ↦ endpointLegEquiv a b i A) ?_)
  intro x
  let z (j : Fin 2) : A := x (![a,b] j) ⟨j,rfl⟩
  change (diagonal (Fin 2) K A).coeff z = if z 0 = z 1 then 1 else 0
  rw [diagonal_coeff_at (1 : Fin 2)]
  simp [Fin.forall_fin_two]

end SiteTensor.Raw

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GeodesicExtensionTower
section
/-! # Iterating finite midpoint extensions of spectral spaces

Starting from one-point extensions preserving all old prices, insert
midpoints for every pair of sites in a finite configuration. Iterating
these finite enlargements gives a countable system of spectral spaces.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open SiteTensor

variable {K : Type*} [Field K]

/-- An isometry that preserves the price of every finite placement. -/
structure PriceEmbedding {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (P : SpectralPlacementPrices K X) (Q : SpectralPlacementPrices K Y) where
  map : X → Y
  isometry : Isometry map
  price {I : Type} [Fintype I] (T : Raw.{0} I K) (p : I → X) :
    Q.price T (map ∘ p) = P.price T p

namespace PriceEmbedding

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
  {P : SpectralPlacementPrices K X} {Q : SpectralPlacementPrices K Y}
  {R : SpectralPlacementPrices K Z}

/-- Identity price embedding. -/
def refl (P : SpectralPlacementPrices K X) : PriceEmbedding P P :=
  ⟨id, isometry_id, fun _ _ ↦ rfl⟩

/-- Successive price-preserving embeddings. -/
def trans (f : PriceEmbedding P Q) (g : PriceEmbedding Q R) : PriceEmbedding P R :=
  ⟨g.map ∘ f.map, g.isometry.comp f.isometry, fun T p ↦
    (g.price T (f.map ∘ p)).trans (f.price T p)⟩

end PriceEmbedding

/-- The two distances prescribing an exact midpoint. -/
def IsWireMidpoint {X : Type*} [PseudoMetricSpace X] (a b m : X) : Prop :=
  dist a m = dist a b / 2 ∧ dist b m = dist a b / 2

theorem IsWireMidpoint.map {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {a b m : X} (h : IsWireMidpoint a b m) {f : X → Y} (hf : Isometry f) :
    IsWireMidpoint (f a) (f b) (f m) := by
  simpa only [IsWireMidpoint, hf.dist_eq] using h

/-- Finite metric realizations of spectral prices over the fixed field. -/
structure FinitePriceSpace (K : Type*) [Field K] where
  carrier : Type
  metric : MetricSpace carrier
  finite : Finite carrier
  prices : @SpectralPlacementPrices K _ carrier metric.toPseudoMetricSpace

attribute [instance] FinitePriceSpace.metric FinitePriceSpace.finite

/-- Finite one-new-party interpolation in a metric realization. -/
def HasFiniteMidpointExtensions (K : Type*) [Field K] : Prop :=
  ∀ (A : FinitePriceSpace K) (a b : A.carrier), ∃ (B : FinitePriceSpace K)
    (f : PriceEmbedding A.prices B.prices) (m : B.carrier), IsWireMidpoint (f.map a) (f.map b) m

private theorem insert_finite_midpoints (h : HasFiniteMidpointExtensions K) (A : FinitePriceSpace K)
    (s : Finset (A.carrier × A.carrier)) :
    ∃ (B : FinitePriceSpace K) (f : PriceEmbedding A.prices B.prices),
      ∀ p ∈ s, ∃ m, IsWireMidpoint (f.map p.1) (f.map p.2) m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨A, PriceEmbedding.refl _, by simp⟩
  | @insert p s _ ih =>
    obtain ⟨B, f, hs⟩ := ih
    obtain ⟨C, g, m, hm⟩ := h B (f.map p.1) (f.map p.2)
    refine ⟨C, f.trans g, fun q hq ↦ ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact ⟨m, hm⟩
    obtain ⟨n, hn⟩ := hs q hq
    exact ⟨g.map n, hn.map g.isometry⟩

/-- One finite enlargement inserts midpoints for every pair of old sites. -/
theorem HasFiniteMidpointExtensions.all_pairs (h : HasFiniteMidpointExtensions K)
    (A : FinitePriceSpace K) :
    ∃ (B : FinitePriceSpace K) (f : PriceEmbedding A.prices B.prices),
      ∀ a b, ∃ m, IsWireMidpoint (f.map a) (f.map b) m := by
  classical
  let := Fintype.ofFinite A.carrier
  obtain ⟨B, f, hf⟩ := insert_finite_midpoints h A Finset.univ
  exact ⟨B, f, fun a b ↦ hf (a,b) (Finset.mem_univ _)⟩

/-- A sequence in which the next finite spectral space realizes all midpoints
of the previous one. -/
structure MidpointTower (K : Type*) [Field K] where
  stage : ℕ → FinitePriceSpace K
  step n : PriceEmbedding (stage n).prices (stage (n + 1)).prices
  midpoint n (a b : (stage n).carrier) :
    ∃ m, IsWireMidpoint ((step n).map a) ((step n).map b) m

/-- Any finite spectral space starts a midpoint tower. -/
theorem HasFiniteMidpointExtensions.tower (h : HasFiniteMidpointExtensions K)
    (A : FinitePriceSpace K) :
    ∃ T : MidpointTower K, Nonempty (PriceEmbedding A.prices (T.stage 0).prices) := by
  classical
  choose next embed mid using h.all_pairs
  let stage : ℕ → FinitePriceSpace K := Nat.rec A (fun _ B ↦ next B)
  let T : MidpointTower K := ⟨stage, fun n ↦ embed (stage n), fun n ↦ mid (stage n)⟩
  exact ⟨T, ⟨PriceEmbedding.refl _⟩⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PriceMetricQuotient
section
/-! # Removing zero distances from spectral placements

The transport inequality makes finite tensor prices independent of the choice
of representatives of points of the metric separation quotient.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SpectralPlacementPrices

open SiteTensor

variable {X K : Type*} [PseudoMetricSpace X] [Field K]

private noncomputable def representative (x : SeparationQuotient X) : X :=
  (SeparationQuotient.surjective_mk x).choose

private theorem mk_representative (x : SeparationQuotient X) :
    SeparationQuotient.mk (representative x) = x :=
  (SeparationQuotient.surjective_mk x).choose_spec

private theorem isometry_representative : Isometry (representative (X := X)) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [← SeparationQuotient.dist_mk, mk_representative, mk_representative]

/-- Every pseudometric spectral placement descends to the metric quotient. -/
noncomputable def separationQuotient (P : SpectralPlacementPrices K X) :
    SpectralPlacementPrices K (SeparationQuotient X) :=
  P.pullback representative isometry_representative

/-- The quotient projection preserves the price of every finite placed tensor. -/
theorem separationQuotient_price (P : SpectralPlacementPrices K X)
    {I : Type} [Fintype I] (T : Raw.{0} I K) (x : I → X) :
    P.separationQuotient.price T (SeparationQuotient.mk ∘ x) = P.price T x := by
  let y := representative ∘ SeparationQuotient.mk ∘ x
  have hdist (i : I) : dist (y i) (x i) = 0 := by
    change dist (representative _) _ = 0
    rw [← SeparationQuotient.dist_mk, mk_representative]
    exact dist_self _
  have h := P.transport T y x
  change P.price T y = P.price T x
  simpa [hdist] using h

end SpectralPlacementPrices

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BookFiber
section
/-! # Local coordinates in singleton and empty placement fibers -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- Reading the unique occupied tensor coordinate in a placement fiber. -/
def fiberAtEquiv {I J : Type} (σ : I → J) (A : I → Type) (i : I)
    (h : ∀ k, σ k = σ i → k = i) : ((k : {k // σ k = σ i}) → A k.val) ≃ A i where
  toFun f := f ⟨i, rfl⟩
  invFun x k := (h k.val k.property).symm ▸ x
  left_inv f := by
    funext ⟨k, hk⟩
    obtain rfl := h k hk
    rfl
  right_inv _ := rfl

/-- A tensor with an empty placement fiber has a one-dimensional leg there. -/
def fiberEmptyEquiv {I J : Type} (σ : I → J) (A : I → Type) (j : J)
    (h : ∀ i, σ i ≠ j) : ((k : {k // σ k = j}) → A k.val) ≃ Unit where
  toFun _ := ()
  invFun _ k := (h k.val k.property).elim
  left_inv _ := funext fun k => (h k.val k.property).elim
  right_inv _ := rfl

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BookGroupSupport
section
/-! # Grouping a tensor inside its set of occupied sites -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

variable {I S : Type} {K : Type*} [Fintype I] [Fintype S] [CommSemiring K]

private def supportFiber (σ : I → S) (A : I → Type) (O : Type) (s : S) :
    ((k : {i // (Sum.inl (σ i) : S ⊕ O) = Sum.inl s}) → A k.val) ≃
      ((k : {i // σ i = s}) → A k.val) where
  toFun f k := f ⟨k.val, congrArg Sum.inl k.property⟩
  invFun f k := f ⟨k.val, Sum.inl.inj k.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Grouping into a summand of the entire site set gives the grouped tensor
on that summand with a one-dimensional slot at every other site. -/
theorem group_support_equivalent (T : Raw.{0} I K) (σ : I → S) (O : Type) [Fintype O] :
    (T.group (fun i => (Sum.inl (σ i) : S ⊕ O))).Equivalent (withTrivial O (T.group σ)) := by
  let e (j : S ⊕ O) : (T.group (fun i => (Sum.inl (σ i) : S ⊕ O))).Leg j ≃
      (withTrivial O (T.group σ)).Leg j := match j with
    | .inl s => supportFiber σ T.Leg O s
    | .inr o => fiberEmptyEquiv (fun i => (Sum.inl (σ i) : S ⊕ O)) T.Leg (.inr o) (fun _ => Sum.inl_ne_inr)
  exact reindex_equivalent e (fun _ => rfl)

/-- Placing the sites by inclusion into a larger set is equivalent to
extending the original tensor by trivial slots. -/
theorem group_inl_equivalent (T : Raw.{0} S K) (O : Type) [Fintype O] :
    (T.group (Sum.inl : S → S ⊕ O)).Equivalent (withTrivial O T) := by
  let e (j : S ⊕ O) : (T.group (Sum.inl : S → S ⊕ O)).Leg j ≃
      (withTrivial O T).Leg j := match j with
    | .inl s => fiberAtEquiv (Sum.inl : S → S ⊕ O) T.Leg s (fun _ => Sum.inl.inj)
    | .inr o => fiberEmptyEquiv (Sum.inl : S → S ⊕ O) T.Leg (.inr o) (fun _ => Sum.inl_ne_inr)
  exact reindex_equivalent e (fun _ => rfl)

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.CopyLabelTensor
section
/-! # Appending a shared basis label

The extra index at its receiving site is given by the fiber of a one-element
placement. This keeps the original tensor format visible even when two
designated sites coincide.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

noncomputable section
open scoped Classical

variable {I : Type} [Fintype I] {K : Type*} [CommSemiring K]

/-- Append at `s` the specified label of each old coefficient. -/
def appendLabel (T : Raw.{0} I K) (s : I) (D : Type) [Fintype D] (label : (∀ i, T.Leg i) → D) :
    Raw.{0} I K where
  Leg i := T.Leg i × ({_u : Unit // s = i} → D)
  finiteLeg _ := inferInstance
  coeff x := if (x s).2 ⟨(), rfl⟩ = label (fun i => (x i).1)
    then T.coeff (fun i => (x i).1) else 0

/-- The output of the copying degeneration: an independent equal pair of
labels at the first two sites, with a copy of the old label at the third. -/
def copyOutput (T : Raw.{0} I K) (σ : Fin 3 → I) {q : ℕ} (hA : T.Leg (σ 0) → Fin q) :
    Raw.{0} I K where
  Leg i := T.Leg i × ({r : Fin 3 // σ r = i} → Fin q)
  finiteLeg _ := inferInstance
  coeff x := T.coeff (fun i => (x i).1) *
    (if (x (σ 0)).2 ⟨0, rfl⟩ = (x (σ 1)).2 ⟨1, rfl⟩ ∧
        (x (σ 2)).2 ⟨2, rfl⟩ = hA (x (σ 0)).1 then 1 else 0)

end
end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.CopyLabelOutput
section
/-! # Factoring the output of label copying

The free equal pair of labels forms a wire. The third label augments the old
tensor at its receiving site. Separating the marked factors in each fiber
gives this factorization even when several marked sites agree.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

noncomputable section
open scoped Classical

variable {I : Type} [Fintype I] {K : Type*} [CommSemiring K]

omit [Fintype I] in
/-- Appending a uniquely prescribed label preserves nonzero coefficients. -/
theorem appendLabel_nonzero_iff (T : Raw.{0} I K) (s : I) (D : Type) [Fintype D]
    (label : (∀ i, T.Leg i) → D) :
    (T.appendLabel s D label).coeff ≠ 0 ↔ T.coeff ≠ 0 := by
  apply not_congr
  constructor
  · intro h
    funext x
    let y (i : I) : (T.appendLabel s D label).Leg i := (x i, fun _ => label x)
    simpa [y, appendLabel] using congrFun h y
  · intro h
    funext y
    simp [appendLabel, h]

private def copyLegEquiv {D : Type} (σ : Fin 3 → I) (i : I) :
    ({t : Fin 3 // σ t = i} → D) ≃
      ({_u : Unit // σ 2 = i} → D) × ({r : Fin 2 // ![σ 0, σ 1] r = i} → D) where
  toFun x := (fun u => x ⟨2, u.property⟩, fun r =>
    x ⟨r.val.castSucc, (show σ r.val.castSucc = ![σ 0, σ 1] r.val by
      obtain ⟨k,hk⟩ := r
      fin_cases k <;> rfl).trans r.property⟩)
  invFun y t := by
    obtain ⟨k,hk⟩ := t
    by_cases h₀ : k = 0
    · exact y.2 ⟨0, h₀ ▸ hk⟩
    by_cases h₁ : k = 1
    · exact y.2 ⟨1, h₁ ▸ hk⟩
    have h₂ : k = 2 := by omega
    exact y.1 ⟨(), h₂ ▸ hk⟩
  left_inv x := by
    funext ⟨k,hk⟩
    fin_cases k <;> rfl
  right_inv y := by
    apply Prod.ext
    · funext u
      rfl
    · funext ⟨k,hk⟩
      fin_cases k <;> rfl

/-- The copying output is the tensor with its label appended, tensored with
the independent wire between the first two marked slots. -/
theorem copyOutput_equivalent (T : Raw.{0} I K) (σ : Fin 3 → I) {q : ℕ}
    (hA : T.Leg (σ 0) → Fin q) :
    (T.copyOutput σ hA).Equivalent
      ((T.appendLabel (σ 2) (Fin q) (fun t => hA (t (σ 0)))).mul
        ((diagonal (Fin 2) K (Fin q)).group ![σ 0, σ 1])) := by
  let e (i : I) := ((Equiv.refl (T.Leg i)).prodCongr (copyLegEquiv (D := Fin q) σ i)).trans
    (Equiv.prodAssoc _ _ _).symm
  apply reindex_equivalent e
  intro x
  let z (r : Fin 2) : Fin q := (e (![σ 0, σ 1] r) (x _)).2 ⟨r, rfl⟩
  have hd : (diagonal (Fin 2) K (Fin q)).coeff z = if z 0 = z 1 then 1 else 0 := by
    rw [diagonal_coeff_at (1 : Fin 2)]
    simp [Fin.forall_fin_two]
  change _ = _ * (diagonal (Fin 2) K (Fin q)).coeff z
  rw [hd]
  have z₀ : z 0 = (x (σ 0)).2 ⟨0,rfl⟩ := rfl
  have z₁ : z 1 = (x (σ 1)).2 ⟨1,rfl⟩ := rfl
  rw [z₀,z₁]
  change T.coeff (fun i => (x i).1) *
    (if (x (σ 0)).2 ⟨0,rfl⟩ = (x (σ 1)).2 ⟨1,rfl⟩ ∧
      (x (σ 2)).2 ⟨2,rfl⟩ = hA (x (σ 0)).1 then 1 else 0) =
    @ite K ((x (σ 2)).2 ⟨2,rfl⟩ = hA (x (σ 0)).1) (Classical.propDecidable _)
      (T.coeff (fun i => (x i).1)) 0 *
      (if (x (σ 0)).2 ⟨0,rfl⟩ = (x (σ 1)).2 ⟨1,rfl⟩ then 1 else 0)
  split_ifs <;> simp_all

end
end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.CopyLabelContraction
section
/-! # Local maps controlled by an existing basis index

At each occupied site, retain the old basis index and act on every auxiliary
leg in its fiber using a matrix selected by that index.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped BigOperators Classical

namespace SiteTensor.Raw

variable {H J : Type} {K : Type*} [Fintype H] [Fintype J] [CommSemiring K]

/-- Apply the auxiliary matrices, retaining the controlling coordinate. -/
def controlledContraction (f : H → J) (T : Raw.{0} J K) (U : Raw.{0} H K)
    (D : H → Type) [∀ h, Fintype (D h)]
    (M : ∀ h, T.Leg (f h) → D h → U.Leg h → K) : Raw.{0} J K where
  Leg j := T.Leg j × ((h : {h // f h = j}) → D h.1)
  finiteLeg _ := inferInstance
  coeff y := T.coeff (fun j => (y j).1) *
    ∑ z, U.coeff z * ∏ h, M h (y (f h)).1 ((y (f h)).2 ⟨h, rfl⟩) (z h)

/-- The controlled contraction is a restriction of the old tensor times the
grouped auxiliary tensor, including when the placement has collisions. -/
theorem restrict_controlled_contraction (f : H → J) (T : Raw.{0} J K) (U : Raw.{0} H K)
    (D : H → Type) [∀ h, Fintype (D h)]
    (M : ∀ h, T.Leg (f h) → D h → U.Leg h → K) :
    (controlledContraction f T U D M).Restricts (T.mul (U.group f)) := by
  classical
  let localMap (j : J) (b : T.Leg j) (d : (h : {h // f h = j}) → D h.1)
      (u : (h : {h // f h = j}) → U.Leg h.1) :=
    ∏ h, M h.1 (h.2.symm ▸ b) (d h) (u h)
  refine ⟨fun j y x => (if x.1 = y.1 then 1 else 0) * localMap j y.1 y.2 x.2, fun y => ?_⟩
  let old : ∀ j, T.Leg j := fun j => (y j).1
  let factor (z : ∀ h, U.Leg h) := ∏ h, M h (old (f h)) ((y (f h)).2 ⟨h, rfl⟩) (z h)
  let e := (Equiv.arrowProdEquivProdArrow J T.Leg (U.group f).Leg).trans
    (Equiv.prodCongr (Equiv.refl _) (groupIndexEquiv f U.Leg).symm)
  have hf (z : ∀ h, U.Leg h) :
      (∏ j, localMap j (old j) (y j).2 (groupIndexEquiv f U.Leg z j)) = factor z := by
    let w (p : Σ j, {h // f h = j}) :=
      M p.2.1 (p.2.2.symm ▸ old p.1) ((y p.1).2 p.2) (z p.2.1)
    calc
      _ = ∏ p, w p := (Fintype.prod_sigma w).symm
      _ = _ := (Fintype.prod_equiv (Equiv.sigmaFiberEquiv f).symm _ _ (fun _ => rfl)).symm
  change T.coeff old * ∑ z, U.coeff z * factor z = _
  symm
  calc
    _ = ∑ p : (∀ j, T.Leg j) × (∀ h, U.Leg h),
        T.coeff p.1 * U.coeff p.2 *
          (∏ j, (if p.1 j = old j then 1 else 0) *
            localMap j (old j) (y j).2 (groupIndexEquiv f U.Leg p.2 j)) := by
      apply Fintype.sum_equiv e
      intro x
      have hz : groupIndexEquiv f U.Leg (e x).2 = fun j => (x j).2 :=
        (groupIndexEquiv f U.Leg).apply_symm_apply _
      rw [hz]
      rfl
    _ = _ := by
      simp_rw [Finset.prod_mul_distrib, Fintype.prod_boole, ← funext_iff, hf]
      rw [Fintype.sum_prod_type]
      simp_rw [ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
      simp [Finset.mul_sum, mul_assoc]

/-- Retain the old labels and apply local matrices to a common auxiliary label. -/
def controlledDiagonal (f : H → J) (T : Raw.{0} J K)
    (D : H → Type) [∀ h, Fintype (D h)] (L : ℕ)
    (M : ∀ h, T.Leg (f h) → D h → Fin L → K) : Raw.{0} J K where
  Leg j := T.Leg j × ((h : {h // f h = j}) → D h.1)
  finiteLeg _ := inferInstance
  coeff y := T.coeff (fun j => (y j).1) *
    ∑ l, ∏ h, M h (y (f h)).1 ((y (f h)).2 ⟨h, rfl⟩) l

/-- A single grouped diagonal supplies the common summation label. -/
theorem restrict_controlled_diagonal (f : H → J) (T : Raw.{0} J K)
    (D : H → Type) [∀ h, Fintype (D h)] (L : ℕ)
    (M : ∀ h, T.Leg (f h) → D h → Fin L → K) :
    (controlledDiagonal f T D L M).Restricts (T.mul ((diagonal H K (Fin L)).group f)) := by
  have he : (controlledDiagonal f T D L M).coeff =
      (controlledContraction f T (diagonal H K (Fin L)) D M).coeff := by
    funext y
    simp only [controlledDiagonal, controlledContraction, diagonal]
    congr 1
    simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  unfold Restricts
  rw [he]
  exact restrict_controlled_contraction f T (diagonal H K (Fin L)) D M

end SiteTensor.Raw

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.TensorGroupCompose
section
/-! # Identity and composition of tensor groupings -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

universe u v
variable {I J : Type u} {D K : Type*} [Fintype I] [Fintype J] [Fintype D] [CommSemiring K]

/-- Grouping first over the fibers of `p` and then of `q` reindexes the local
basis of the tensor grouped directly along their composite. -/
theorem group_group_equivalent (T : Raw.{max u v} I K) (p : I → J) (q : J → D) :
    ((T.group p).group q).Equivalent (T.group (q ∘ p)) := by
  apply reindex_equivalent (X := (T.group p).group q) (Y := T.group (q ∘ p)) (fun d => {
    toFun := fun f t => f ⟨p t.1, t.2⟩ ⟨t.1, rfl⟩
    invFun := fun f j i => f ⟨i.1, (congrArg q i.2).trans j.2⟩
    left_inv := by
      intro f
      funext ⟨j, hj⟩ ⟨i, hi⟩
      change p i = j at hi
      subst j
      rfl
    right_inv := fun _ => rfl })
  intro x
  rfl

/-- Each fiber of the identity has a canonical coordinate, so grouping along
the identity preserves the tensor up to mutual restriction. -/
theorem group_id_equivalent (T : Raw.{max u v} I K) : (T.group id).Equivalent T := by
  apply reindex_equivalent (X := T.group id) (Y := T) (fun i => {
    toFun := fun f => f ⟨i, rfl⟩
    invFun := fun x j => cast (congrArg T.Leg (show i = j.1 from j.2.symm)) x
    left_inv := by
      intro f
      funext ⟨j, hj⟩
      change j = i at hj
      subst j
      rfl
    right_inv := fun _ => rfl })
  intro x
  rfl

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end
