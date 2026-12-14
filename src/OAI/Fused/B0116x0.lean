-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0078x1
import OAI.Fused.B0059
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.TensorGrouping
import OAI.LinearAlgebra.SpectralBooks.PriceOrdinary
import OAI.LinearAlgebra.SpectralBooks.RawPriceTransport
import OAI.Fused.B0042x3
import OAI.Fused.B0040

-- SOURCE OAI.LinearAlgebra.SpectralBooks.StretchClassPrice
section
/-! # Coordinate evaluation of a spectral price on nonzero tensor classes -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open MatrixMultiplication.Foundation
open scoped Classical BigOperators NNReal

section
open SiteTensor

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

/-- Extend a price from the nonzero tensor classes by zero. -/
def classPrice (g : NonzeroProduct.{v} I K →+ ℝ) (x : TensorClass.{v} I K) : ℝ :=
  if h : x = 0 then 0 else g (Additive.ofMul (⟨x, h⟩ : nonzeroClasses I K))

@[simp] theorem classPrice_eq (g : NonzeroProduct.{v} I K →+ ℝ) (x : NonzeroProduct.{v} I K) :
    classPrice g (classOfProduct x) = g x := by
  have h : classOfProduct x ≠ 0 := x.toMul.property
  simp only [classPrice, h, ↓reduceDIte]
  rfl

@[simp] theorem classPrice_zero (x : TensorClass.{v} I K) :
    classPrice 0 x = 0 := by
  simp [classPrice]

theorem classPrice_scaled_log (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → _))
    (c : ℝ) (x : TensorClass.{v} I K) :
    classPrice (c • logPoint φ) x = c * Real.logb 2 (φ.val x : ℝ) := by
  by_cases hx : x = 0
  · simp [classPrice, hx, φ.property.1]
  · simp only [classPrice, hx, ↓reduceDIte]
    rfl

end SiteTensor

namespace SitePriceEval

variable {K : Type*} [Field K] {B C O : Type} [Fintype B] [Fintype C] [Fintype O]
variable (g : NonzeroProduct.{0} (BookSite B C ⊕ O) K →+ ℝ)
variable (hg : IsSpectralPrice unit_le_nonzeroClass g)

/-- The supported coordinate evaluation for a spectral price on the nonzero
tensor classes, including the zero price of a collapsed placement. -/
def ofSupportedClassPrice : SitePriceEval K B C where
  value T := classPrice g (ofRaw (Raw.withTrivial O (bookRaw T)))
  mono := by
    intro U V X X' Y Y' _ _ _ _ _ _ T T' h
    rcases hg with rfl | ⟨φ, c, hc, rfl⟩
    · simp
    · simp only [classPrice_scaled_log]
      exact (ofSupportedSpectralPoint φ c hc.le).mono h

/-- This coordinate price agrees with the original additive price whenever
the given tensor represents the specified nonzero class. -/
theorem ofSupportedClassPrice_agrees {U : Type} {X : B → Type} {Y : C → Type}
    [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (T : Tensor K U (∀ b, X b) (∀ c, Y c))
    (t : NonzeroProduct.{0} (BookSite B C ⊕ O) K)
    (ht : ofRaw (Raw.withTrivial O (bookRaw T)) = classOfProduct t) :
    (ofSupportedClassPrice g hg).value T = g t := by
  simp [ofSupportedClassPrice, ht]

theorem ofSupportedClassPrice_binaryProductAdditive :
    (ofSupportedClassPrice g hg).BinaryProductAdditive := by
  rcases hg with rfl | ⟨φ, c, hc, rfl⟩
  · intro U V X X' Y Y' _ _ _ _ _ _ T S hT hS
    simp [ofSupportedClassPrice]
  · intro U V X X' Y Y' _ _ _ _ _ _ T S hT hS
    simp only [ofSupportedClassPrice, classPrice_scaled_log]
    exact ofSupportedSpectralPoint_binaryProductAdditive φ c hc.le T S hT hS

theorem ofSupportedClassPrice_wordProductAdditive :
    (ofSupportedClassPrice g hg).WordProductAdditive :=
  wordProductAdditive_of_binaryProductAdditive _ (ofSupportedClassPrice_binaryProductAdditive g hg)

/-- The binary diagonal on the support gives the ordinary-sum coefficient for
every spectral price, including a collapsed price. -/
theorem ofSupportedClassPrice_ordinarySumBound :
    (ofSupportedClassPrice g hg).OrdinarySumBound
      (classPrice g (ofRaw (Raw.supportDiagonal (BookSite B C) O K (Fin 2)))) := by
  rcases hg with rfl | ⟨φ, c, hc, rfl⟩
  · intro L U X Y _ _ _ _ _ T
    exact ⟨Classical.arbitrary L, by simp [ofSupportedClassPrice]⟩
  · intro L U X Y _ _ _ _ _ T
    simp only [ofSupportedClassPrice, classPrice_scaled_log]
    exact ofSupportedSpectralPoint_ordinarySumBound φ c hc.le T

/-- The book's common diagonal represents the partial diagonal in the ambient class. -/
theorem ofSupportedClassPrice_diagAll (W : Type) [Fintype W] :
    (ofSupportedClassPrice g hg).value (PermutationStretch.diagAll B C W) =
      classPrice g (ofRaw (Raw.supportDiagonal (BookSite B C) O K W)) :=
  congrArg (classPrice g) (congrArg (withTrivialHom O) (ofRaw_bookRaw_diagAll (W := W)))

/-- The sharp ordinary-sum loss in coordinates is the price of the binary common diagonal. -/
theorem ofSupportedClassPrice_ordinarySumBound_diagAll :
    let p := ofSupportedClassPrice g hg
    p.OrdinarySumBound (p.value (PermutationStretch.diagAll B C (Fin 2))) := by
  dsimp only
  rw [ofSupportedClassPrice_diagAll]
  exact ofSupportedClassPrice_ordinarySumBound g hg

end SitePriceEval
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.PlacementPullback
section
/-! # Pulling a price back to the indices of a placement

A placement can list the same metric point many times. Factor it through the
finite set of occupied points. On that set the injective placement supplies
a normalized spectral point; grouping along the surjection pulls this point
back to the original tensor semiring.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace SpectralPlacementPrices

open SiteTensor

variable {I : Type} [Fintype I] [Nonempty I] {X K : Type*} [MetricSpace X] [Field K]

/-- All tensors placed according to a fixed list are priced by a single
spectral price on the original finite set of indices. The list may have
repetitions, and a constant list yields the zero price. -/
theorem exists_spectralPrice_of_placement (P : SpectralPlacementPrices K X) (σ : I → X) :
    ∃ g : NonzeroProduct.{0} I K →+ ℝ, IsSpectralPrice unit_le_nonzeroClass g ∧
      ∀ T : Raw.{0} I K, P.price T σ = classPrice g (ofRaw T) := by
  classical
  let A := Set.range σ
  let : Fintype A := Fintype.ofFinite A
  let J := Fin (Fintype.card A)
  let e : A ≃ J := Fintype.equivFin A
  let v : J ↪ X := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let q : I → J := e ∘ Set.rangeFactorization σ
  have hq : Function.Surjective q := e.surjective.comp Set.rangeFactorization_surjective
  have hvq : v ∘ q = σ := funext fun i => congrArg Subtype.val (e.symm_apply_apply _)
  let : Nonempty J := ⟨q (Classical.arbitrary I)⟩
  rcases subsingleton_or_nontrivial J with hJ | hJ
  · let i := Classical.arbitrary I
    have hs : σ = fun _ => σ i := by
      rw [← hvq]
      exact funext fun j => congrArg v (Subsingleton.elim (q j) (q i))
    refine ⟨0, Or.inl rfl, fun T => ?_⟩
    exact (congrArg (P.price T) hs).trans <|
      (P.collapsed T (σ i)).trans (classPrice_zero _).symm
  · obtain ⟨φ, hpos, hφ⟩ := P.normalized_group v
    let ψ := groupSpectralPoint q hq φ
    let d := P.price (Raw.diagonal J K (Fin 2)) v
    refine ⟨d • logPoint ψ, Or.inr ⟨ψ, d, hpos, rfl⟩, fun T => ?_⟩
    by_cases hT : T.coeff = 0
    · rw [P.zero_tensor T hT σ, (ofRaw_eq_zero_iff T).mpr hT]
      simp [classPrice]
    rw [← hvq, hφ q T hT, classPrice_scaled_log]
    rfl

end SpectralPlacementPrices

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Prices
section
/-! # Prices for the exterior-algebra relocation argument

Tensor powers and wire dimensions may change at each depth of the exterior
splitting argument. A fixed finite list of sites supplies one common scaling
factor for the ordinary addition loss throughout the argument.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section
namespace SiteTensor

variable {I J : Type} [Fintype I] [Fintype J] {K : Type*} [Field K]

/-- Group the copies of each leg of a tensor power into one leg. -/
def Raw.powerTensor (T : Raw.{0} I K) (n : ℕ) : Raw.{0} I K :=
  ⟨fun i ↦ Fin n → T.Leg i, fun _ ↦ inferInstance, groupedPower n T.coeff⟩

omit [Fintype I] in
theorem Raw.powerTensor_ne_zero (T : Raw.{0} I K) (hT : T.coeff ≠ 0) (n : ℕ) :
    (T.powerTensor n).coeff ≠ 0 := by
  obtain ⟨x, hx⟩ : ∃ x, T.coeff x ≠ 0 := Function.ne_iff.mp hT
  intro h
  have hz := congrFun h (fun i _ ↦ x i)
  change (∏ _ : Fin n, T.coeff x) = 0 at hz
  exact (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hx) hz

variable [Nonempty I] [Nonempty J]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ)

/-- Every placement multiplies its log price by the exponent of the tensor power. -/
theorem rawLogPrice_group_powerTensor (T : Raw.{0} I K) (σ : I → J) (n : ℕ) :
    rawLogPrice φ c ((T.powerTensor n).group σ) = n * rawLogPrice φ c (T.group σ) := by
  let v := (normalizedSpectrum.toRingHom φ).toMonoidHom.comp (groupMulHom (K := K) σ)
  have he (S : Raw.{0} I K) : φ.val (ofRaw (S.group σ)) = v (ofRaw S) := rfl
  simp only [rawLogPrice, he, Raw.powerTensor, ofRaw_groupedPower, map_pow, NNReal.coe_pow,
    Real.logb_pow]
  ring

/-- A nonzero ordinary sum of two arrays is priced within one normalization
factor of a nonzero summand. The two arrays share their format. -/
theorem rawLogPrice_add_select (hc : 0 ≤ c) {A : J → Type} [∀ j, Fintype (A j)]
    (U V : (∀ j, A j) → K) (hne : U + V ≠ 0) :
    (U ≠ 0 ∧ rawLogPrice φ c ⟨A, inferInstance, U + V⟩ ≤
      rawLogPrice φ c ⟨A, inferInstance, U⟩ + c) ∨
    (V ≠ 0 ∧ rawLogPrice φ c ⟨A, inferInstance, U + V⟩ ≤
      rawLogPrice φ c ⟨A, inferInstance, V⟩ + c) := by
  classical
  let T : Fin 2 → (∀ j, A j) → K := ![U,V]
  have hsum : ∑ i, T i = U + V := by simp [T, Fin.sum_univ_two]
  obtain ⟨i, hi, hp⟩ := ordinary_sum_logb_le φ T (hsum ▸ hne) hc
  rw [hsum] at hp
  fin_cases i
  · left
    exact ⟨hi, by simpa [rawLogPrice, coeffValue, ofCoeffs, T,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using hp⟩
  · right
    exact ⟨hi, by simpa [rawLogPrice, coeffValue, ofCoeffs, T,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using hp⟩

end SiteTensor

namespace SpectralPlacementPrices
open SiteTensor

variable {K X : Type*} [Field K] [MetricSpace X] (P : SpectralPlacementPrices K X)

/-- For a finite list of sites, either every grouped price vanishes or one
positively scaled normalized spectral point gives all grouped prices, even
when the original list has repetitions. -/
theorem zero_or_common_group_price {J : Type} [Fintype J] [Nonempty J] (p : J → X) :
    (∀ {I : Type} [Fintype I] (T : Raw.{0} I K) (σ : I → J), P.price T (p ∘ σ) = 0) ∨
    ∃ (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ),
      0 < c ∧ ∀ {I : Type} [Fintype I] (T : Raw.{0} I K) (σ : I → J),
        P.price T (p ∘ σ) = rawLogPrice φ c (T.group σ) := by
  obtain ⟨g, hg, hprice⟩ := P.exists_spectralPrice_of_placement p
  rcases hg with rfl | ⟨φ, c, hc, rfl⟩
  · left
    intro I _ T σ
    simp only [P.group, hprice, classPrice_zero]
  · refine Or.inr ⟨φ, c, hc, ?_⟩
    intro I _ T σ
    rw [P.group, hprice, classPrice_scaled_log]
    rfl

/-- A tensor power at any finite placement, including a collapsed one. -/
theorem price_powerTensor {I : Type} [Fintype I] [Nonempty I] (T : Raw.{0} I K)
    (x : I → X) (n : ℕ) : P.price (T.powerTensor n) x = n * P.price T x := by
  rcases P.zero_or_common_group_price x with h | ⟨φ, c, _, h⟩
  · have hT : P.price T x = 0 := h T id
    rw [hT, mul_zero]
    exact h (T.powerTensor n) id
  · simpa only [Function.comp_id] using (h (T.powerTensor n) id).trans
      ((rawLogPrice_group_powerTensor φ c T id n).trans (congrArg ((n : ℝ) * ·) (h T id).symm))

end SpectralPlacementPrices
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.ShortenPrice
section
/-! # Placement prices used in the two-cut comparison -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical
namespace SpectralPlacementPrices

open SiteTensor

variable {I : Type} [Fintype I] [Nonempty I] {E K : Type*} [MetricSpace E] [Field K]
    (P : SpectralPlacementPrices K E)

/-- A single price normalization applies to all formats at a fixed placement.
The constant placement has price zero on all tensors. -/
theorem all_zero_or_normalized_at (p : I → E) :
    (∀ T : Raw.{0} I K, P.price T p = 0) ∨
      ∃ (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop)) (c : ℝ),
        0 < c ∧ ∀ T : Raw.{0} I K, P.price T p = rawLogPrice φ c T := by
  obtain ⟨g, hg, hp⟩ := P.exists_spectralPrice_of_placement p
  rcases hg with rfl | ⟨φ, c, hc, rfl⟩
  · exact Or.inl fun T => (hp T).trans (classPrice_zero _)
  · exact Or.inr ⟨φ, c, hc, fun T => (hp T).trans (classPrice_scaled_log φ c _)⟩

theorem placed_mono (p : I → E) {X Y : Raw.{0} I K} (h : X.Restricts Y) :
    P.price X p ≤ P.price Y p := by
  rcases P.all_zero_or_normalized_at p with hz | ⟨φ, c, hc, hp⟩
  · simp [hz]
  · simpa only [hp] using rawLogPrice_mono φ hc.le h

theorem placed_product (p : I → E) {X Y : Raw.{0} I K} (hx : X.coeff ≠ 0) (hy : Y.coeff ≠ 0) :
    P.price (X.mul Y) p = P.price X p + P.price Y p := by
  rcases P.all_zero_or_normalized_at p with hz | ⟨φ, c, _, hp⟩
  · simp [hz]
  · simp only [hp, rawLogPrice_mul φ c X Y hx hy]

/-- A fixed placement costs at most one constant extra for a sum of two tensors,
independently of all leg dimensions. -/
theorem exists_binary_sum_overhead (p : I → E) : ∃ C : ℝ,
    ∀ {A : I → Type} [∀ i, Fintype (A i)] (T U : (∀ i, A i) → K), T + U ≠ 0 →
      P.price ⟨A, inferInstance, T + U⟩ p ≤
        max (P.price ⟨A, inferInstance, T⟩ p) (P.price ⟨A, inferInstance, U⟩ p) + C := by
  rcases P.all_zero_or_normalized_at p with hz | ⟨φ, c, hc, hp⟩
  · exact ⟨0, fun _ _ _ => by simp [hz]⟩
  refine ⟨c, ?_⟩
  intro A _ T U h
  let H : Fin 2 → (∀ i, A i) → K := ![T,U]
  have hs : ∑ i, H i = T + U := by simp [Fin.sum_univ_two, H]
  obtain ⟨j, _, hj⟩ := ordinary_sum_logb_le φ H (hs ▸ h) hc.le
  rw [hs] at hj
  simp only [hp]
  fin_cases j <;> simp [H] at hj
  · exact hj.trans (add_le_add_left (le_max_left _ _) _)
  · exact hj.trans (add_le_add_left (le_max_right _ _) _)

/-- A two-terminal identity wire of dimension q. -/
theorem placed_diagonal_pair (p : Fin 2 → E) (q : ℕ) :
    P.price (Raw.diagonal (Fin 2) K (Fin q)) p = dist (p 0) (p 1) * Real.logb 2 q := by
  rw [← P.wire p]
  rcases P.all_zero_or_normalized_at p with hz | ⟨φ, c, _, hp⟩
  · simp [hz]
  simp only [hp, rawLogPrice, ofRaw_diagonal_fin_eq_natCast, Nat.cast_ofNat]
  have he (n : ℕ) : φ.val (n : TensorClass.{0} (Fin 2) K) = n :=
    map_natCast (normalizedSpectrum.toRingHom φ) n
  rw [he q, show (2 : TensorClass.{0} (Fin 2) K) = ((2 : ℕ) : TensorClass.{0} (Fin 2) K) from rfl,
      he 2]
  norm_num [Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]

end SpectralPlacementPrices

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ShiftedCrossing.ShortenTensor
section
/-! # The four-terminal tensor and its two opposite cuts -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical BigOperators

namespace ShiftedCrossing

open SiteTensor

local instance (priority := 4000) {α : Type*} : DecidableEq α := Classical.decEq α

abbrev Site := Fin 2 ⊕ Fin 2

/-- Each wire carries its own dimension at both ends. -/
def Leg (dX dY : ℕ) : Site → Type := Sum.elim (fun _ ↦ Fin dX) (fun _ ↦ Fin dY)

instance (dX dY : ℕ) : ∀ i, Fintype (Leg dX dY i)
  | .inl _ => inferInstanceAs (Fintype (Fin dX))
  | .inr _ => inferInstanceAs (Fintype (Fin dY))

variable {K : Type*} [Field K] {dX dY r : ℕ}

def target (K : Type*) [Field K] (dX dY : ℕ) : Raw Site K :=
  ⟨Leg dX dY, inferInstance, fun a =>
    if a (.inl 0) = a (.inl 1) ∧ a (.inr 0) = a (.inr 1) then 1 else 0⟩

/-- On the minus cut the second pair of terminals is exchanged. -/
def partner : Bool → Fin 2 → Fin 2
  | false => id
  | true => Fin.rev

@[simp] theorem partner_partner (b : Bool) (i : Fin 2) : partner b (partner b i) = i := by
  cases b <;> simp [partner]

def cut (b : Bool) : Site → Fin 2 := Sum.elim id (partner b)

def term (b : Bool) (W : Fin 2 → Fin dX → Fin dY → Fin r → K) : Raw Site K :=
  ⟨Leg dX dY, inferInstance, fun a =>
    ∑ k, ∏ j, W j (a (.inl j)) (a (.inr (partner b j))) k⟩

/-- At the two centers, the matrices of the stated factorization are precisely the
two local maps from the diagonal on the shared index. -/
theorem term_group_restricts (b : Bool) (W : Fin 2 → Fin dX → Fin dY → Fin r → K) :
    ((term b W).group (cut b)).Restricts (Raw.diagonal (Fin 2) K (Fin r)) := by
  let M (j : Fin 2) (z : ((term b W).group (cut b)).Leg j) (k : Fin r) :=
    W j (z ⟨.inl j, rfl⟩) (z ⟨.inr (partner b j), partner_partner b j⟩) k
  refine ⟨M, fun x => ?_⟩
  change _ = ∑ a : Fin 2 → Fin r, (∑ k, if a = fun _ => k then (1 : K) else 0) *
    ∏ j, M j (x j) (a j)
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  dsimp only [Raw.group, term]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.prod_congr rfl
  intro j _
  dsimp only [M]
  cases b <;> fin_cases j <;> rfl

/-- Ordinary sum decomposition into two factorizations on their respective cuts. -/
structure Factorization (K : Type*) [Field K] (dX dY rp rm : ℕ) where
  plus : Fin 2 → Fin dX → Fin dY → Fin rp → K
  minus : Fin 2 → Fin dX → Fin dY → Fin rm → K
  identity : ∀ x : ∀ i, Leg dX dY i, (target K dX dY).coeff x =
    (term false plus).coeff x + (term true minus).coeff x

theorem target_ne_zero (hx : 0 < dX) (hy : 0 < dY) : (target K dX dY).coeff ≠ 0 := by
  let a : ∀ j, Leg dX dY j
    | .inl _ => ⟨0,hx⟩
    | .inr _ => ⟨0,hy⟩
  intro h
  have hh := congrFun h a
  change (if _ then (1 : K) else 0) = 0 at hh
  rw [ite_eq_left ⟨rfl, rfl⟩] at hh
  exact one_ne_zero hh

/-- The integral matrix identity yields exactly the two fixed-format tensors over each field. -/
def Factorization.ofInt {rp rm : ℕ}
    (Lp Rp : Fin dX → Fin dY → Fin rp → ℤ) (Lm Rm : Fin dX → Fin dY → Fin rm → ℤ)
    (h : ∀ i j a b, (if i = j ∧ a = b then (1 : ℤ) else 0) =
      (∑ k, Lp i a k * Rp j b k) + ∑ k, Lm i b k * Rm j a k) :
    Factorization K dX dY rp rm where
  plus j i a k := (![Lp,Rp] j i a k : ℤ)
  minus j i a k := (![Lm,Rm] j i a k : ℤ)
  identity := by
    intro x
    let i : Fin dX := x (.inl 0)
    let j : Fin dX := x (.inl 1)
    let a : Fin dY := x (.inr 0)
    let b : Fin dY := x (.inr 1)
    have p := h i j a b
    change (if i = j ∧ a = b then (1 : K) else 0) =
      (∑ k, ∏ s, ((![Lp,Rp] s (x (.inl s)) (x (.inr (partner false s))) k : ℤ) : K)) +
        ∑ k, ∏ s, ((![Lm,Rm] s (x (.inl s)) (x (.inr (partner true s))) k : ℤ) : K)
    simp only [Fin.prod_univ_two]
    change (if i = j ∧ a = b then (1 : K) else 0) =
      (∑ k, (Lp i a k : K) * (Rp j b k : K)) + ∑ k, (Lm i b k : K) * (Rm j a k : K)
    split_ifs at p ⊢ with he
    · simpa using congrArg (Int.castRingHom K) p
    · simpa using congrArg (Int.castRingHom K) p

end ShiftedCrossing

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ShiftedCrossing.ShortenWires
section
/-! # The price of the two original opposite wires -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
open scoped Classical

namespace ShiftedCrossing

open SiteTensor

variable {K E : Type*} [Field K] [MetricSpace E]

private abbrev wireX (K : Type*) [Field K] (q : ℕ) : Raw Site K :=
  (Raw.diagonal (Fin 2) K (Fin q)).group Sum.inl

private abbrev wireY (K : Type*) [Field K] (q : ℕ) : Raw Site K :=
  (Raw.diagonal (Fin 2) K (Fin q)).group Sum.inr

private def pairLegEquiv (dX dY : ℕ) : ∀ i : Site,
    Leg dX dY i ≃ ((wireX K dX).mul (wireY K dY)).Leg i
  | .inl j =>
    { toFun := fun x => (fun _ => x, fun h => nomatch h.property)
      invFun := fun w => w.1 ⟨j,rfl⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨a,b⟩
        apply Prod.ext
        · funext ⟨i,hi⟩
          cases Sum.inl.inj hi
          rfl
        · funext h
          exact nomatch h.property }
  | .inr j =>
    { toFun := fun x => ((fun h => nomatch h.property), fun _ => x)
      invFun := fun w => w.2 ⟨j,rfl⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨a,b⟩
        apply Prod.ext
        · funext h
          exact nomatch h.property
        · funext ⟨i,hi⟩
          cases Sum.inr.inj hi
          rfl }

private theorem wire_coeff {q : ℕ} (v : Fin 2 → Fin q) :
    (Raw.diagonal (Fin 2) K (Fin q)).coeff v = if v 0 = v 1 then 1 else 0 := by
  have h (a : Fin q) : v = (fun _ => a) ↔ v 0 = a ∧ v 1 = a := by
    constructor
    · rintro rfl; simp
    · intro he
      funext i
      fin_cases i <;> simp [he]
  simp only [Raw.diagonal, h, ite_and]
  simp [eq_comm]

private theorem target_product (dX dY : ℕ) : (target K dX dY).Equivalent
    ((wireX K dX).mul (wireY K dY)) := by
  apply Raw.reindex_equivalent (pairLegEquiv dX dY)
  intro a
  change (if a (.inl 0) = a (.inl 1) ∧ a (.inr 0) = a (.inr 1) then (1 : K) else 0) =
    (Raw.diagonal (Fin 2) K (Fin dX)).coeff (fun j => a (.inl j)) *
    (Raw.diagonal (Fin 2) K (Fin dY)).coeff (fun j => a (.inr j))
  erw [wire_coeff (K := K) (fun j => a (.inl j)), wire_coeff (K := K) (fun j => a (.inr j))]
  have h (v : Fin 2 → Fin dX) (w : Fin 2 → Fin dY) :
      (if v 0 = v 1 ∧ w 0 = w 1 then (1 : K) else 0) =
      (if v 0 = v 1 then 1 else 0) * (if w 0 = w 1 then 1 else 0) := by
    split_ifs <;> simp_all
  convert! h (fun j => a (.inl j)) (fun j => a (.inr j))

private theorem wire_ne_zero {q : ℕ} (hq : 0 < q) :
    (Raw.diagonal (Fin 2) K (Fin q)).coeff ≠ 0 := by
  intro h
  have hh := congrFun h (fun _ => (⟨0,hq⟩ : Fin q))
  rw [wire_coeff, ite_eq_left rfl] at hh
  exact one_ne_zero hh

theorem target_price (P : SpectralPlacementPrices K E) (p : Site → E)
    {dX dY : ℕ} (hX : 0 < dX) (hY : 0 < dY) :
    P.price (target K dX dY) p =
      dist (p (.inl 0)) (p (.inl 1)) * Real.logb 2 dX +
      dist (p (.inr 0)) (p (.inr 1)) * Real.logb 2 dY := by
  have eqv := target_product (K := K) dX dY
  rw [le_antisymm (P.placed_mono p eqv.1) (P.placed_mono p eqv.2), P.placed_product p
    ((Raw.group_ne_zero_iff _ _).mpr (wire_ne_zero hX))
    ((Raw.group_ne_zero_iff _ _).mpr (wire_ne_zero hY))]
  rw [← P.group, ← P.group, P.placed_diagonal_pair, P.placed_diagonal_pair]
  rfl

end ShiftedCrossing

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ShiftedCrossing.ShortenLimits
section
/-! # Passing to normalized rates in the shifted crossing

The two cuts can use different channels. Only upper bounds on their normalized
logarithms are needed. The additive price of the ordinary sum disappears after
division by the size parameter.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace ShiftedCrossing

open Filter Real
open scoped Topology

/-- The two wire dimensions converge at their prescribed logarithmic rates, while
the channel dimensions obey the shifted square-root bounds. -/
def AsymptoticFactorizations (K : Type*) [Field K] : Prop :=
  ∀ t u δ : ℝ, 0 < t → 0 < u → -(t ^ 2 + u ^ 2) < δ → δ < t ^ 2 + u ^ 2 →
    ∃ (dx dy rp rm : ℕ → ℕ) (bp bm : ℕ → ℝ),
      (∀ᶠ n in atTop, 0 < dx n ∧ 0 < dy n ∧ Nonempty (Factorization K (dx n) (dy n) (rp n) (rm n))) ∧
      Tendsto (fun n => logb 2 (dx n) / n) atTop (𝓝 t) ∧
      Tendsto (fun n => logb 2 (dy n) / n) atTop (𝓝 u) ∧
      (∀ᶠ n in atTop, logb 2 (rp n) / n ≤ bp n ∧ logb 2 (rm n) / n ≤ bm n) ∧
      Tendsto bp atTop (𝓝 (√(t ^ 2 + u ^ 2 + δ))) ∧
      Tendsto bm atTop (𝓝 (√(t ^ 2 + u ^ 2 - δ)))

/-- Normalizing a bound by the larger of the two finite cut costs preserves
the maximum in the limit, even if the winning cut changes with `n`. -/
theorem cost_limit {X Y Rp Rm Bp Bm : ℕ → ℝ}
    {t u bp bm xp yp dp xm ym dm C : ℝ} (hdp : 0 ≤ dp) (hdm : 0 ≤ dm)
    (hx : Tendsto (fun n => X n / n) atTop (𝓝 t)) (hy : Tendsto (fun n => Y n / n) atTop (𝓝 u))
    (hbp : Tendsto Bp atTop (𝓝 bp)) (hbm : Tendsto Bm atTop (𝓝 bm))
    (hr : ∀ᶠ n in atTop, Rp n / n ≤ Bp n ∧ Rm n / n ≤ Bm n)
    (hc : ∀ᶠ n in atTop, 2 * (X n + Y n) ≤
      max (2 * (X n * xp + Y n * yp + dp * Rp n))
        (2 * (X n * xm + Y n * ym + dm * Rm n)) + C) :
    t + u ≤ max (t * xp + u * yp + dp * bp) (t * xm + u * ym + dm * bm) := by
  have hp := ((hx.mul_const xp).add (hy.mul_const yp)).add (hbp.const_mul dp)
  have hm := ((hx.mul_const xm).add (hy.mul_const ym)).add (hbm.const_mul dm)
  have ho : Tendsto (fun n : ℕ => (C / 2) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply le_of_tendsto_of_tendsto (hx.add hy)
    (by simpa only [add_zero] using (hp.max hm).add ho)
  filter_upwards [hr, hc, eventually_gt_atTop 0] with n hrn hcn hn
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  change X n / n + Y n / n ≤
    max (X n / n * xp + Y n / n * yp + dp * Bp n)
      (X n / n * xm + Y n / n * ym + dm * Bm n) + (C / 2) / n
  let k : ℝ := (2 * (n : ℝ))⁻¹
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have h := mul_le_mul_of_nonneg_right hcn hk
  rw [add_mul, max_mul_of_nonneg _ _ hk] at h
  calc
    _ = 2 * (X n + Y n) * k := by dsimp [k]; field_simp
    _ ≤ _ := h
    _ = max (X n / n * xp + Y n / n * yp + dp * (Rp n / n))
         (X n / n * xm + Y n / n * ym + dm * (Rm n / n)) + (C / 2) / n := by
       dsimp [k]
       congr 1
       · congr 1 <;> field_simp
       · ring
    _ ≤ _ := by
       gcongr
       · exact hrn.1
       · exact hrn.2

end ShiftedCrossing

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.FermionTensor
section
/-! # The two integral fermionic channels over every coefficient field -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
namespace Fermion

open scoped BigOperators Classical

/-- Reindex the ordered states and both channels by finite ordinals, then
reduce the integral identity over the chosen field. -/
def Factors.toFactorization {I A P M : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] [Fintype P] [Fintype M]
    (F : Factors I A P M) (hF : ∀ i j α β, F.entry i j α β = if i=j ∧ α=β then 1 else 0)
    (K : Type*) [Field K] : ShiftedCrossing.Factorization K
      (Fintype.card I) (Fintype.card A) (Fintype.card P) (Fintype.card M) := by
  let c (T : Type) [Fintype T] := (Fintype.equivFin T).symm
  apply ShiftedCrossing.Factorization.ofInt
    (fun i α k ↦ F.plusLeft (c I i) (c A α) (c P k))
    (fun j β k ↦ F.plusRight (c I j) (c A β) (c P k))
    (fun i β k ↦ F.minusLeft (c I i) (c A β) (c M k))
    (fun j α k ↦ F.minusRight (c I j) (c A α) (c M k))
  intro i j α β
  have h := hF (c I i) (c I j) (c A α) (c A β)
  simp only [Equiv.apply_eq_iff_eq, Factors.entry] at h
  by_cases he : i = j ∧ α = β <;> simp only [he, ↓reduceIte] at h ⊢ <;> rw [← h] <;> congr 1
  all_goals
    apply Fintype.sum_equiv (Fintype.equivFin _) _ _
    simp [c]

/-- Integer channel sizes for input doubled energies `H,E` and integer shift `s`. -/
theorem finite_factorization {C : State → State → ℤ} {Y : ModeMatrix}
    (h : CoefficientIdentity C Y) (hzero : ∀ i j : State, i.card ≠ j.card → C i j = 0)
    (H E : ℕ) (s : ℤ) (B : Matrix (Label H) (Label H) ℤ)
    (hB : B * (Matrix.of fun i j : Label H ↦ C i.val j.val) = 1) (K : Type*) [Field K] :
    Nonempty (ShiftedCrossing.Factorization K ((states H).card-1) (states E).card
      ((H+1)^3 * (states (E+H+2*s)).card) ((H+1)^3 * (states (E+H-2*s)).card)) := by
  obtain ⟨F, hF⟩ := exists_integral_factors h hzero H E s B hB
  simpa only [Finset.card_erase_of_mem (empty_mem_states_nat H), card_channel, PlusStates, MinusStates, Fintype.card_coe] using
    (⟨F.toFactorization hF K⟩ : Nonempty _)

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI
end
