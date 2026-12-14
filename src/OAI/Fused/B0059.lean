-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.Nonzero
import OAI.LinearAlgebra.SpectralBooks.PriceSelection
import OAI.Fused.B0039
import OAI.Fused.B0051
import OAI.LinearAlgebra.SpectralBooks.PriceOrdinary
import OAI.LinearAlgebra.SpectralBooks.RawLogPrice
import OAI.LinearAlgebra.SpectralBooks.DiagonalProduct
import OAI.LinearAlgebra.SpectralBooks.SpectralSpace
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.Split
import OAI.LinearAlgebra.SpectralBooks.RawPriceTransport
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.WireProduct
import Mathlib.Data.List.FinRange
import OAI.Fused.B0040
import Mathlib.Data.Matrix.Basic

-- SOURCE OAI.LinearAlgebra.SpectralBooks.ClassComparison
section
/-!
# Strict comparison on the nonzero tensor classes

The ground-field comparison theorem is isolated as `StrictSpectralComparison`.
From a restriction to a sum of classes we extract local images in the target's
own format. Distributing powers over the direct sum and retaining its nonzero
images gives the expanded comparison used by the doubling argument.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SiteTensor

open scoped BigOperators NNReal Classical

universe v u w

variable (I : Type u) (K : Type w) [Fintype I] [Nonempty I] [Field K]

/-- Nonzero tensors are closed under tensor product. -/
def nonzeroClasses : Submonoid (TensorClass.{v} I K) where
  carrier := {t | t ≠ 0}
  one_mem' := one_ne_zero
  mul_mem' := mul_ne_zero

/-- Addition denotes tensor product, for taking logarithms of multiplicative prices. -/
abbrev NonzeroProduct := Additive (nonzeroClasses.{v} I K)

variable {I K}

/-- Forget the proof that a tensor class is nonzero. -/
abbrev classOfProduct (x : NonzeroProduct.{v} I K) : TensorClass.{v} I K := x.toMul.val

theorem unit_le_nonzeroClass (x : nonzeroClasses.{v} I K) : 1 ≤ x.val :=
  one_le_of_ne_zero x.property

/-- The normalized base-two log price of an actual ground-field spectral point. -/
abbrev logPoint (f : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop)) :
    NonzeroProduct.{v} I K →+ ℝ := spectralLogHom unit_le_nonzeroClass f

/-- Representatives for an ordinary sum all have the target's local coordinates. -/
def ClassOrdinarySum (X : NonzeroProduct.{v} I K) (L : ℕ) (Z : Fin L → NonzeroProduct.{v} I K) :
    Prop :=
  ∃ (R : Raw.{v} I K) (z : Fin L → (∀ i, R.Leg i) → K),
    ofRaw R = classOfProduct X ∧ R.coeff = ∑ l, z l ∧
    ∀ l, ofRaw { R with coeff := z l } = classOfProduct (Z l)

/-- Move the summands to the local format of a chosen representative of the target.
Each transported summand is a local restriction of its original class. -/
theorem ClassOrdinarySum.in_format {X : NonzeroProduct.{v} I K} {L : ℕ} {Z : Fin L → _}
    (hs : ClassOrdinarySum X L Z) (R : Raw.{v} I K) (hR : ofRaw R = classOfProduct X) :
    ∃ t : Fin L → (∀ i, R.Leg i) → K, R.coeff = ∑ l, t l ∧
      ∀ l, ofRaw { R with coeff := t l } ≤ classOfProduct (Z l) := by
  obtain ⟨U, z, hU, hz, hclass⟩ := hs
  obtain ⟨M, hM⟩ := (ofRaw_le_iff.mp (hR.trans hU.symm).le)
  let t (l : Fin L) (x : ∀ i, R.Leg i) := ∑ a, z l a * ∏ i, M i (x i) (a i)
  refine ⟨t, ?_, fun l => ?_⟩
  · funext x
    rw [hM, hz, Finset.sum_apply]
    simp only [Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  · rw [← hclass l]
    exact ⟨M, fun _ => rfl⟩

/-- Transfer a class ordinary sum into a prescribed format and drop precisely
its zero images. This permits the stretch estimate to be applied to its stated
diagonal-times-private-products representative. -/
theorem ClassOrdinarySum.nonzero_in_format {X : NonzeroProduct.{v} I K} {L : ℕ} {Z : Fin L → _}
    (hs : ClassOrdinarySum X L Z) (R : Raw.{v} I K) (hR : ofRaw R = classOfProduct X) :
    ∃ N : ℕ, 0 < N ∧ N ≤ L ∧ ∃ t : Fin N → (∀ i, R.Leg i) → K,
      R.coeff = ∑ j, t j ∧
      ∀ j, t j ≠ 0 ∧ ∃ l, ofRaw { R with coeff := t j } ≤ classOfProduct (Z l) := by
  obtain ⟨z, hsum, hle⟩ := hs.in_format R hR
  have hn : R.coeff ≠ 0 := fun h => X.toMul.property (hR.symm.trans ((ofRaw_eq_zero_iff _).mpr h))
  obtain ⟨N, hN, hcount, idx, hnz, heq⟩ := ComparisonExpansion.nonzero_terms_of_sum hn z hsum
  exact ⟨N, hN, hcount.trans_eq (Fintype.card_fin L), z ∘ idx, heq,
    fun j => ⟨hnz j, idx j, hle _⟩⟩

/-- The strict comparison assertion of Proposition 2.1, without any expansion
or finite-family cost information built into it. -/
def StrictSpectralComparison (I : Type u) (K : Type w) [Fintype I] [Nonempty I] [Field K] : Prop :=
  ∀ X Y : TensorClass.{v} I K, X ≠ 0 → Y ≠ 0 →
    (∀ f : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop), f.val X < f.val Y) →
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → X ^ n ≤ C • (Y ^ n)

omit [Nonempty I] in
private theorem split_add (R : Raw.{v} I K) (Y V : TensorClass.{v} I K)
    (h : ofRaw R ≤ Y + V) :
    ∃ A B : (∀ i, R.Leg i) → K, R.coeff = A + B ∧
      ofRaw { R with coeff := A } ≤ Y ∧ ofRaw { R with coeff := B } ≤ V := by
  induction Y using Quotient.inductionOn with | h Y =>
  induction V using Quotient.inductionOn with | h V =>
  obtain ⟨M, hM⟩ := h
  let image {B : I → Type v} [∀ i, Fintype (B i)] (T : (∀ i, B i) → K)
      (N : ∀ i, R.Leg i → B i → K) (x : ∀ i, R.Leg i) := ∑ a, T a * ∏ i, N i (x i) (a i)
  let left := fun i x a => M i x (Sum.inl a)
  let right := fun i x a => M i x (Sum.inr a)
  refine ⟨image Y.coeff left, image V.coeff right, ?_, ⟨left, fun _ => rfl⟩, ⟨right, fun _ => rfl⟩⟩
  funext x
  have hh := hM x
  change R.coeff x = ∑ a, sumCoeff Y.coeff V.coeff a * ∏ i, M i (x i) (a i) at hh
  simpa [sumCoeff, add_mul, Finset.sum_add_distrib, sum_pushCoeff_mul, image, left, right] using hh

/-- A restriction to a finite direct sum gives an ordinary sum in *any given*
representative of the target, with one local image for each source class. -/
theorem images_of_le_sum {J : Type*} [Fintype J] (R : Raw.{v} I K)
    (Y : J → TensorClass.{v} I K) (h : ofRaw R ≤ ∑ j, Y j) :
    ∃ Z : J → (∀ i, R.Leg i) → K, R.coeff = ∑ j, Z j ∧
      ∀ j, ofRaw { R with coeff := Z j } ≤ Y j := by
  have aux (s : Finset J) (x : (∀ i, R.Leg i) → K)
      (hx : ofRaw { R with coeff := x } ≤ ∑ j ∈ s, Y j) :
      ∃ Z : J → (∀ i, R.Leg i) → K, x = ∑ j ∈ s, Z j ∧
        ∀ j ∈ s, ofRaw { R with coeff := Z j } ≤ Y j := by
    induction s using Finset.induction_on generalizing x with
    | empty =>
      have hx' : ofRaw { R with coeff := x } = 0 :=
        le_antisymm (by simpa using hx) (zero_le_tensor _)
      exact ⟨0, by simpa using (ofRaw_eq_zero_iff _).mp hx', by simp⟩
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj] at hx
      obtain ⟨a, b, heq, ha, hb⟩ := split_add {R with coeff := x} _ _ hx
      obtain ⟨Z, hZ, hle⟩ := ih b hb
      refine ⟨Function.update Z j a, ?_, ?_⟩
      · rw [Finset.sum_insert hj, Function.update_self]
        rw [show ∑ l ∈ s, Function.update Z j a l = ∑ l ∈ s, Z l from
          Finset.sum_congr rfl fun l hl => Function.update_of_ne (show l ≠ j from fun h => hj (h ▸ hl)) ..]
        exact heq.trans (congrArg (a + ·) hZ)
      · intro l hl
        rcases Finset.mem_insert.mp hl with rfl | hs
        · simpa using ha
        · simpa [Function.update_of_ne (show l ≠ j from fun e => hj (e ▸ hs))] using hle l hs
  obtain ⟨Z, hsum, hle⟩ := aux Finset.univ R.coeff h
  exact ⟨Z, hsum, fun j => hle j (Finset.mem_univ _)⟩

/-- On the concrete tensor semiring, strict comparison for two classes suffices
for the expansion with a bounded number of nonzero ordinary summands. -/
theorem expandedStrictComparison_of_strict (strict : StrictSpectralComparison.{v} I K) :
    ExpandedStrictComparison (Set.range (logPoint.{v} (I := I) (K := K)))
      (fun x y => classOfProduct x ≤ classOfProduct y) ClassOrdinarySum := by
  intro J X Y hJ hlog
  let y := fun i => classOfProduct (Y i)
  have summand_le (j : Fin J) : y j ≤ ∑ i, y i := by
    rw [← Finset.sum_erase_add Finset.univ y (Finset.mem_univ j)]
    simpa using add_mono (zero_le_tensor (∑ i ∈ Finset.univ.erase j, y i)) (le_refl (y j))
  have hnonzero : ∑ i, y i ≠ 0 := by
    let j : Fin J := ⟨0, hJ⟩
    intro hz
    exact (Y j).toMul.property (le_antisymm ((summand_le j).trans_eq hz) (zero_le_tensor _))
  have greater (f : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop)) :
      f.val (classOfProduct X) < f.val (∑ i, y i) := by
    obtain ⟨i, hi⟩ := hlog (logPoint f) ⟨f, rfl⟩
    apply lt_of_lt_of_le _ (f.property.2.2.2.2 _ _ (summand_le i))
    by_contra! hh
    apply hi.not_ge
    apply Real.logb_le_logb_of_le (by norm_num)
    · exact_mod_cast zero_lt_one.trans_le (one_le_spectral_value f (unit_le_nonzeroClass (Y i).toMul))
    · exact_mod_cast hh
  obtain ⟨C, hC, hx⟩ := strict _ _ X.toMul.property hnonzero greater
  refine ⟨C, hC, fun n hn => ?_⟩
  let P := Fin C × (Fin n → Fin J)
  let W (p : P) := ∑ t, Y (p.2 t)
  have prod (w : Fin n → Fin J) : classOfProduct (∑ t, Y (w t)) = ∏ t, y (w t) := by
    simp [classOfProduct, toMul_sum, y]
  have distrib : C • (∑ j, y j)^n = ∑ p : P, classOfProduct (W p) := by
    change _ = ∑ p : Fin C × (Fin n → Fin J), classOfProduct (∑ t, Y (p.2 t))
    rw [Fintype.sum_prod_type]
    simp only [prod, ← Fintype.prod_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.sum_const]
  obtain ⟨R, hR⟩ := Quotient.exists_rep (classOfProduct (n • X))
  change ofRaw R = classOfProduct (n • X) at hR
  have hr : ofRaw R ≤ ∑ p : P, classOfProduct (W p) := by
    rw [hR, ← distrib]
    simpa [classOfProduct, y] using hx n hn
  obtain ⟨z, hsum, hle⟩ := images_of_le_sum R _ hr
  have hnz : R.coeff ≠ 0 := fun heq => (n • X).toMul.property
    (hR.symm.trans ((ofRaw_eq_zero_iff _).mpr heq))
  obtain ⟨L, hL, hcount, idx, hnz', heq⟩ := ComparisonExpansion.nonzero_terms_of_sum hnz z hsum
  let images (l : Fin L) : NonzeroProduct.{v} I K :=
    Additive.ofMul ⟨ofRaw { R with coeff := z (idx l) },
      fun h => hnz' l ((ofRaw_eq_zero_iff _).mp h)⟩
  exact ⟨L, hL, hcount.trans_eq (by simp [P]), images,
    ⟨R, z ∘ idx, hR, heq, fun _ => rfl⟩, fun l => ⟨(idx l).2, hle _⟩⟩

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ContractionPrice
section
/-!
# Old tensor prices after contracting a new party

A covector on the extra party contracts an enlarged tensor to the old sites.
Taking the supremum of the old prices over all covectors gives a monotone
cost on restriction classes, including for covectors on grouped wire copies.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators NNReal Classical
noncomputable section

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

namespace Raw

/-- Contract the party indexed by `none` against a covector. -/
def contractNew (T : Raw.{v} (Option I) K) (ξ : T.Leg none → K) : Raw.{v} I K where
  Leg i := T.Leg (some i)
  finiteLeg _ := inferInstance
  coeff a := ∑ b, ξ b * T.coeff (Equiv.piOptionEquivProd.symm (b,a))

omit [Nonempty I] in
/-- A restriction on the enlarged site set pulls the new covector back by the
transpose of the new site's local map. The old sites keep their local maps. -/
theorem contractNew_restricts {X Y : Raw.{v} (Option I) K} (h : X.Restricts Y)
    (ξ : X.Leg none → K) : ∃ η : Y.Leg none → K, (X.contractNew ξ).Restricts (Y.contractNew η) := by
  classical
  let : DecidableEq (Option I) := fun _ _ ↦ Classical.propDecidable _
  obtain ⟨M, hm⟩ := h
  let η (b : Y.Leg none) := ∑ c, ξ c * M none c b
  refine ⟨η, fun i ↦ M (some i), ?_⟩
  intro (x : ∀ i, X.Leg (some i))
  change (∑ c, ξ c * X.coeff (Equiv.piOptionEquivProd.symm (c,x))) =
    ∑ a, (∑ b, η b * Y.coeff (Equiv.piOptionEquivProd.symm (b,a))) * _
  have he (c : X.Leg none) (x : ∀ i, X.Leg (some i)) :
      X.coeff (Equiv.piOptionEquivProd.symm (c,x)) =
        ∑ b, ∑ a, Y.coeff (Equiv.piOptionEquivProd.symm (b,a)) *
          (M none c b * ∏ i, M (some i) (x i) (a i)) := by
    rw [hm, ← Fintype.sum_prod_type']
    apply Fintype.sum_equiv (Equiv.piOptionEquivProd (β := Y.Leg))
    intro y
    rw [Equiv.symm_apply_apply, Fintype.prod_option]
    rfl
  simp_rw [he]
  simp only [η, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ ?_
  dsimp [Equiv.piOptionEquivProd]
  ring

end Raw

variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))

/-- The old log price of the most expensive contraction, as a supremum. -/
def contractionPrice (T : Raw.{v} (Option I) K) : ℝ :=
  ⨆ ξ : T.Leg none → K, rawLogPrice φ 1 (T.contractNew ξ)

private theorem contraction_bdd (T : Raw.{v} (Option I) K) :
    BddAbove (Set.range fun ξ : T.Leg none → K ↦ rawLogPrice φ 1 (T.contractNew ξ)) := by
  classical
  let d := Fintype.card (∀ i, T.Leg (some i))
  refine ⟨rawLogPrice φ 1 (Raw.diagonal I K (ULift.{v} (Fin d))), ?_⟩
  rintro _ ⟨ξ, rfl⟩
  exact rawLogPrice_mono φ zero_le_one ((T.contractNew ξ).restricts_diagonal I)

theorem le_contractionPrice (T : Raw.{v} (Option I) K) (ξ : T.Leg none → K) :
    rawLogPrice φ 1 (T.contractNew ξ) ≤ contractionPrice φ T := le_ciSup (contraction_bdd φ T) ξ

theorem contractionPrice_mono {X Y : Raw.{v} (Option I) K} (h : X.Restricts Y) :
    contractionPrice φ X ≤ contractionPrice φ Y := by
  apply ciSup_le
  intro ξ
  obtain ⟨η, hη⟩ := Raw.contractNew_restricts h ξ
  exact (rawLogPrice_mono φ zero_le_one hη).trans (le_contractionPrice φ Y η)

theorem contractionPrice_nonneg (T : Raw.{v} (Option I) K) : 0 ≤ contractionPrice φ T :=
  (rawLogPrice_nonneg φ zero_le_one _).trans (le_contractionPrice φ T 0)

omit [Fintype I] [Nonempty I] in
@[simp] theorem contractNew_coeff_sum {T : Raw.{v} (Option I) K} {L : ℕ}
    (ξ : T.Leg none → K) (Z : Fin L → (∀ i, T.Leg i) → K)
    (hs : T.coeff = ∑ l, Z l) :
    (T.contractNew ξ).coeff = ∑ l, (({T with coeff := Z l} : Raw _ K).contractNew ξ).coeff := by
  funext (a : ∀ i, T.Leg (some i))
  change (∑ b, ξ b * T.coeff (Equiv.piOptionEquivProd.symm (b,a))) = _
  simp only [hs, Finset.sum_apply, Finset.mul_sum, Raw.contractNew]
  rw [Finset.sum_comm]
  exact (Finset.sum_apply a Finset.univ (fun l : Fin L ↦ fun y : (∀ i, T.Leg (some i)) ↦ ∑ b, ξ b * Z l (Equiv.piOptionEquivProd.symm (b,y)))).symm

/-- The contraction estimate is independent of the tensor representative. -/
def classContractionPrice (X : TensorClass.{v} (Option I) K) : ℝ :=
  Quotient.liftOn X (contractionPrice φ) fun _ _ h ↦
    le_antisymm (contractionPrice_mono φ h.1) (contractionPrice_mono φ h.2)

theorem classContractionPrice_mono {X Y : TensorClass.{v} (Option I) K} (h : X ≤ Y) :
    classContractionPrice φ X ≤ classContractionPrice φ Y := by
  induction X, Y using Quotient.inductionOn₂ with | _ X Y =>
    exact contractionPrice_mono φ h

/-- One already-chosen summand realizes the largest contraction supremum.
Every covector bounds the price of the contracted sum by that supremum and
the cost of the summand tag, so the same holds after maximizing in the covector. -/
theorem classContractionPrice_ordinary_sum
    (X : NonzeroProduct.{v} (Option I) K) (L : ℕ) (Z : Fin L → NonzeroProduct.{v} (Option I) K)
    (h : ClassOrdinarySum X L Z) :
    ∃ l, classContractionPrice φ (classOfProduct X) ≤
      classContractionPrice φ (classOfProduct (Z l)) + Real.logb 2 L := by
  classical
  obtain ⟨T, z, hT, hsum, hz⟩ := h
  have hL : 0 < L := by
    by_contra! hL
    obtain rfl : L = 0 := Nat.eq_zero_of_le_zero hL
    exact X.toMul.property (hT.symm.trans ((ofRaw_eq_zero_iff T).mpr (by simpa using hsum)))
  have : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  obtain ⟨j, hj⟩ := Finite.exists_max (fun l ↦ classContractionPrice φ (classOfProduct (Z l)))
  refine ⟨j, ?_⟩
  rw [← hT]
  change contractionPrice φ T ≤ _
  apply ciSup_le
  intro ξ
  have hh := contractNew_coeff_sum ξ z hsum
  by_cases he : (T.contractNew ξ).coeff = 0
  · rw [rawLogPrice_zero φ 1 _ he, ← hz j]
    exact add_nonneg (contractionPrice_nonneg φ _) (Real.logb_nonneg (by norm_num)
      (by exact_mod_cast hL : (1 : ℝ) ≤ L))
  let zz (l : Fin L) := ({T with coeff := z l} : Raw _ K).contractNew ξ
  let C (l : Fin L) : (∀ i, T.Leg (some i)) → K := (zz l).coeff
  change (T.contractNew ξ).coeff = ∑ l, C l at hh
  obtain ⟨l, _, hp⟩ := ordinary_sum_logb_le φ C (hh ▸ he) zero_le_one
  have hprice : rawLogPrice φ 1 (T.contractNew ξ) ≤ rawLogPrice φ 1 (zz l) + Real.logb 2 L := by
    have heq := congrArg (coeffValue φ (A := fun i => T.Leg (some i))) hh
    simp only [← heq, Fintype.card_fin, one_mul] at hp
    simpa [rawLogPrice, coeffValue, ofCoeffs, C, zz, Raw.contractNew] using hp
  refine hprice.trans (add_le_add_left (?_ : rawLogPrice φ 1 (zz l) ≤ _) _)
  exact (le_contractionPrice φ {T with coeff := z l} ξ).trans (by
    change classContractionPrice φ (ofRaw _) ≤ _
    rw [hz]
    exact hj l)

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.WireClassComparison
section
/-!
# Strict spectral comparison with a varying preferred wire

A spectral point may prefer a different pair at each point. The direct sum over
all pairs gives a single source class for strict comparison, before the power
and copy count are chosen.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators NNReal Classical

namespace SiteTensor

noncomputable section

universe v
variable {I F : Type*} [Fintype I] [Nonempty I] [Field F]
  {E : Type*} [Fintype E] [Nonempty E]

/-- If each normalized point prices one amplified candidate above the amplified target,
strict comparison produces a common copy count, uniform in every subsequent power. -/
theorem strict_comparison_of_log_power_cover
    (strict : StrictSpectralComparison.{v} I F)
    {X : TensorClass.{v} I F} (Y : E → TensorClass.{v} I F)
    (hX : X ≠ 0) (hY : ∀ e, Y e ≠ 0) (m : ℕ) (b : E → ℕ)
    (cover : ∀ φ : normalizedSpectrum (S := TensorClass.{v} I F) (· ≤ ·), ∃ e,
      (m : ℝ) * Real.logb 2 (φ.val X : ℝ) < b e * Real.logb 2 (φ.val (Y e) : ℝ)) :
    ∃ K : ℕ, 0 < K ∧ ∀ j : ℕ, 0 < j →
      (X ^ m) ^ j ≤ K • ((∑ e, Y e ^ b e) ^ j) := by
  classical
  have part (e : E) : Y e ^ b e ≤ ∑ t, Y t ^ b t := by
    rw [← Finset.sum_erase_add Finset.univ (fun t => Y t ^ b t) (Finset.mem_univ e)]
    simpa only [zero_add] using add_mono (zero_le_tensor _) (le_refl (Y e ^ b e))
  have hy : ∑ e, Y e ^ b e ≠ 0 := by
    let e := Classical.arbitrary E
    intro h
    exact (pow_ne_zero (b e) (hY e)) (le_antisymm ((part e).trans_eq h) (zero_le_tensor _))
  apply strict _ _ (pow_ne_zero _ hX) hy
  intro φ
  obtain ⟨e, he⟩ := cover φ
  apply lt_of_lt_of_le _ (φ.property.2.2.2.2 _ _ (part e))
  change (normalizedSpectrum.toRingHom φ) (X ^ m) < (normalizedSpectrum.toRingHom φ) (Y e ^ b e)
  rw [map_pow, map_pow]
  have hxpos : 0 < (φ.val X : ℝ) := by exact_mod_cast spectral_value_pos φ hX
  have hypos : 0 < (φ.val (Y e) : ℝ) := by exact_mod_cast spectral_value_pos φ (hY e)
  rw [← Real.logb_pow, ← Real.logb_pow] at he
  exact_mod_cast (Real.logb_lt_logb_iff (by norm_num : 1 < (2 : ℝ))
    (pow_pos hxpos m) (pow_pos hypos (b e))).mp he

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ContractSum
section
/-! # Contraction of a block direct sum -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor

universe v
variable {I : Type*}

private abbrev extendIndex {L : Option I → Type v} (b : L none) (a : ∀ i, L (some i)) :
    ∀ j, L j := Equiv.piOptionEquivProd.symm (b, a)

private theorem extendIndex_inl {A B : Option I → Type v} (b : A none) (a : ∀ i, A (some i)) :
    extendIndex (L := fun j => A j ⊕ B j) (Sum.inl b) (fun i => Sum.inl (a i)) =
      (fun j => Sum.inl (extendIndex b a j)) := by
  funext j
  cases j <;> rfl

private theorem extendIndex_inr {A B : Option I → Type v} (b : B none) (a : ∀ i, B (some i)) :
    extendIndex (L := fun j => A j ⊕ B j) (Sum.inr b) (fun i => Sum.inr (a i)) =
      (fun j => Sum.inr (extendIndex b a j)) := by
  funext j
  cases j <;> rfl

variable {K : Type*} [Fintype I] [Nonempty I] [Field K]

/-- Contracting the new site of a direct sum contracts each of its two blocks
against the corresponding part of the covector. -/
theorem ofRaw_contractNew_add (X Y : Raw.{v} (Option I) K) (ξ : X.Leg none ⊕ Y.Leg none → K) :
    ofRaw ((X.add Y).contractNew ξ) =
      ofRaw (X.contractNew (ξ ∘ Sum.inl)) + ofRaw (Y.contractNew (ξ ∘ Sum.inr)) := by
  classical
  rw [← ofRaw_add, ofRaw_eq_iff]
  apply Raw.reindex_equivalent (X := (X.add Y).contractNew ξ)
    (Y := (X.contractNew (ξ ∘ Sum.inl)).add (Y.contractNew (ξ ∘ Sum.inr)))
    (fun _ => Equiv.refl _)
  intro (a : ∀ i, X.Leg (some i) ⊕ Y.Leg (some i))
  change (∑ z : X.Leg none ⊕ Y.Leg none, ξ z * sumCoeff X.coeff Y.coeff
    (extendIndex (L := fun j => X.Leg j ⊕ Y.Leg j) z a)) =
      sumCoeff (fun x => ∑ b, ξ (Sum.inl b) * X.coeff (extendIndex b x))
        (fun y => ∑ b, ξ (Sum.inr b) * Y.coeff (extendIndex b y)) a
  rw [Fintype.sum_sum_type]
  by_cases hl : ∃ x : ∀ i, X.Leg (some i), (fun i => Sum.inl (x i)) = a
  · obtain ⟨x, rfl⟩ := hl
    rw [sumCoeff_inl]
    simp_rw [extendIndex_inl, sumCoeff_inl]
    have hm (b : Y.Leg none) : sumCoeff X.coeff Y.coeff
        (extendIndex (L := fun j => X.Leg j ⊕ Y.Leg j) (Sum.inr b) (fun i => Sum.inl (x i))) = 0 := by
      apply sumCoeff_mixed
      · intro z hz
        cases congrFun hz none
      · intro z hz
        cases congrFun hz (some (Classical.arbitrary I))
    simp [hm]
  by_cases hr : ∃ y : ∀ i, Y.Leg (some i), (fun i => Sum.inr (y i)) = a
  · obtain ⟨y, rfl⟩ := hr
    rw [sumCoeff_inr]
    simp_rw [extendIndex_inr, sumCoeff_inr]
    have hm (b : X.Leg none) : sumCoeff X.coeff Y.coeff
        (extendIndex (L := fun j => X.Leg j ⊕ Y.Leg j) (Sum.inl b) (fun i => Sum.inr (y i))) = 0 := by
      apply sumCoeff_mixed
      · intro z hz
        cases congrFun hz (some (Classical.arbitrary I))
      · intro z hz
        cases congrFun hz none
    simp [hm]
  have hm (b : X.Leg none ⊕ Y.Leg none) : sumCoeff X.coeff Y.coeff
      (extendIndex (L := fun j => X.Leg j ⊕ Y.Leg j) b a) = 0 := by
    apply sumCoeff_mixed
    · intro z hz
      exact hl ⟨fun i => z (some i), funext fun i => congrFun hz (some i)⟩
    · intro z hz
      exact hr ⟨fun i => z (some i), funext fun i => congrFun hz (some i)⟩
  rw [sumCoeff_mixed _ _ a (not_exists.mp hl) (not_exists.mp hr)]
  simp [hm]

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ContractNonzero
section
/-! # Detecting a nonzero tensor by contraction at the new party -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators

namespace SiteTensor.Raw

universe v
variable {I K : Type*} [Fintype I] [Field K]

/-- Contracting against a coordinate covector recovers a nonzero slice of
any nonzero enlarged tensor. -/
theorem exists_contractNew_ne_zero (T : Raw.{v} (Option I) K) (h : T.coeff ≠ 0) :
    ∃ ξ : T.Leg none → K, (T.contractNew ξ).coeff ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, T.coeff a ≠ 0 := by
    by_contra! hz
    exact h (funext hz)
  let e := Equiv.piOptionEquivProd (β := T.Leg)
  refine ⟨fun b ↦ if (e a).1 = b then 1 else 0, fun hz ↦ ha ?_⟩
  have hs := congrFun hz (e a).2
  change (∑ b, (if (e a).1 = b then 1 else 0) * T.coeff (e.symm (b, (e a).2))) = 0 at hs
  simpa [ite_mul] using hs

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.ExtensionStar
section
/-! # A pair of wires meeting at one new party

A covector at the new party has one entry for each pair of endpoint labels.
Contracting the two wires reads that entry at the two old endpoints.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical
noncomputable section

namespace SiteTensor.Raw

variable {I : Type*} (K : Type*) [Field K]

/-- The new party holds both labels, and each old endpoint holds its own label. -/
def newStar (a b : I) (A B : Type) [Fintype A] [Fintype B] : Raw.{0} (Option I) K where
  Leg := Option.rec (A × B) (fun i ↦ (i = a → A) × (i = b → B))
  finiteLeg := Option.rec (inferInstanceAs (Fintype (A × B))) (fun i ↦
    Fintype.ofFinite ((i = a → A) × (i = b → B)))
  coeff x := (if (x none).1 = (x (some a)).1 rfl then 1 else 0) *
    (if (x none).2 = (x (some b)).2 rfl then 1 else 0)

/-- Contracting the common end of the two wires gives the matrix of the covector. -/
theorem contractNew_newStar_coeff [Fintype I] (a b : I) (A B : Type) [Fintype A] [Fintype B]
    (ξ : A × B → K) (x : ∀ i, (i = a → A) × (i = b → B)) :
    ((newStar K a b A B).contractNew ξ).coeff x = ξ ((x a).1 rfl, (x b).2 rfl) := by
  change (∑ s : A × B, ξ s * ((if s.1 = (x a).1 rfl then 1 else 0) *
    (if s.2 = (x b).2 rfl then 1 else 0))) = _
  rw [Fintype.sum_prod_type]
  simp [mul_ite]

end SiteTensor.Raw

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.ExtensionGenerator
section
/-! # Factoring the two wires incident to a new party -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace SiteTensor

variable {I : Type*} (K : Type*) [Field K]

private abbrev wireFiber (a : I) (s : Option I) :=
  {j : Fin 2 // ![none, some a] j = s}

private theorem wireFiber_ext (a : I) (s : Option I) (u v : wireFiber a s) : u = v := by
  apply Subtype.ext
  have h := u.property.trans v.property.symm
  rcases u with ⟨u, _⟩
  rcases v with ⟨v, _⟩
  fin_cases u <;> fin_cases v <;> simp_all

private theorem wireFiber_eq {a i : I} (j : wireFiber a (some i)) : i = a := by
  obtain ⟨j, h⟩ := j
  fin_cases j <;> simp_all

private def newLegEquiv (a : I) (A : Type) (s : Option I) :
    Option.rec A (fun i ↦ i = a → A) s ≃ (wireFiber a s → A) :=
  match s with
  | none =>
    { toFun := fun x _ ↦ x
      invFun := fun f ↦ f ⟨0, rfl⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ funext fun j ↦ congrArg f (wireFiber_ext _ _ _ j) }
  | some i =>
    { toFun := fun f j ↦ f (wireFiber_eq j)
      invFun := fun g hi ↦ g ⟨1, by subst i; rfl⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ funext fun j ↦ congrArg f (wireFiber_ext _ _ _ j) }

private theorem twoDiagonal_coeff (A : Type) [Fintype A] (x : Fin 2 → A) :
    (Raw.diagonal (Fin 2) K A).coeff x = if x 0 = x 1 then 1 else 0 := by
  rw [Raw.diagonal_coeff_at (1 : Fin 2)]
  simp [Fin.forall_fin_two]

/-- Pairing the labels at the common new party and at each old party gives
the product of the independently grouped endpoint wires. -/
theorem ofRaw_newStar [Fintype I] (a b : I) (A B : Type) [Fintype A] [Fintype B] :
    ofRaw (Raw.newStar K a b A B) =
      ofRaw ((Raw.diagonal (Fin 2) K A).group ![none, some a]) *
      ofRaw ((Raw.diagonal (Fin 2) K B).group ![none, some b]) := by
  let W (i : I) (D : Type) [Fintype D] := (Raw.diagonal (Fin 2) K D).group ![none, some i]
  let e (s : Option I) : (Raw.newStar K a b A B).Leg s ≃ ((W a A).mul (W b B)).Leg s :=
    match s with
    | none => (newLegEquiv a A none).prodCongr (newLegEquiv b B none)
    | some i => (newLegEquiv a A (some i)).prodCongr (newLegEquiv b B (some i))
  rw [← ofRaw_mul]
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro x
  let u (j : Fin 2) : A := (e (![none, some a] j) (x _)).1 ⟨j, rfl⟩
  let v (j : Fin 2) : B := (e (![none, some b] j) (x _)).2 ⟨j, rfl⟩
  change _ = (Raw.diagonal (Fin 2) K A).coeff u * (Raw.diagonal (Fin 2) K B).coeff v
  rw [twoDiagonal_coeff K A u, twoDiagonal_coeff K B v]
  rfl

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.DiagonalContraction
section
/-! # Contraction prices of repeated tensors

In a block direct sum, a covector is a pair of independent covectors on its
summands. Thus the supremum of the ordinary spectral values is additive.
Taking logarithms gives the exact price increase for a positive number of
copies of a nonzero tensor.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators NNReal Classical

noncomputable section

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))

private def contractedValue (T : Raw.{v} (Option I) K) (ξ : T.Leg none → K) : ℝ :=
  φ.val (ofRaw (T.contractNew ξ))

private def rawContractionValue (T : Raw.{v} (Option I) K) : ℝ :=
  ⨆ ξ, contractedValue φ T ξ

private theorem rawContractionValue_bdd (T : Raw.{v} (Option I) K) :
    BddAbove (Set.range (contractedValue φ T)) := by
  let d := Fintype.card (∀ i, T.Leg (some i))
  refine ⟨(φ.val (ofRaw (Raw.diagonal I K (ULift.{v} (Fin d)))) : ℝ), ?_⟩
  rintro _ ⟨ξ, rfl⟩
  exact_mod_cast φ.property.2.2.2.2 _ _ (ofRaw_le_iff.mpr ((T.contractNew ξ).restricts_diagonal I))

private theorem le_rawContractionValue (T : Raw.{v} (Option I) K) (ξ : T.Leg none → K) :
    contractedValue φ T ξ ≤ rawContractionValue φ T :=
  le_ciSup (rawContractionValue_bdd φ T) ξ

private theorem rawContractionValue_mono {X Y : Raw.{v} (Option I) K} (h : X.Restricts Y) :
    rawContractionValue φ X ≤ rawContractionValue φ Y := by
  apply ciSup_le
  intro ξ
  obtain ⟨η, hη⟩ := Raw.contractNew_restricts h ξ
  apply le_trans _ (le_rawContractionValue φ Y η)
  exact_mod_cast φ.property.2.2.2.2 _ _ (ofRaw_le_iff.mpr hη)

/-- The supremum of the ordinary values of all contractions at the extra site. -/
def classContractionValue (X : TensorClass.{v} (Option I) K) : ℝ :=
  Quotient.liftOn X (rawContractionValue φ) fun _ _ h ↦
    le_antisymm (rawContractionValue_mono φ h.1) (rawContractionValue_mono φ h.2)

theorem classContractionPrice_eq_logb {X : TensorClass.{v} (Option I) K}
    (h : 1 ≤ classContractionValue φ X) :
    classContractionPrice φ X = Real.logb 2 (classContractionValue φ X) := by
  induction X using Quotient.inductionOn with | _ T =>
    change 1 ≤ rawContractionValue φ T at h
    change contractionPrice φ T = Real.logb 2 (rawContractionValue φ T)
    apply le_antisymm
    · apply ciSup_le
      intro ξ
      change 1 * Real.logb 2 (contractedValue φ T ξ) ≤ _
      rw [one_mul]
      by_cases hz : contractedValue φ T ξ = 0
      · simpa [hz] using Real.logb_nonneg (b := 2) (by norm_num) h
      · have hp : 0 ≤ contractedValue φ T ξ := NNReal.coe_nonneg _
        exact Real.logb_le_logb_of_le (by norm_num) (lt_of_le_of_ne hp (Ne.symm hz))
          (le_rawContractionValue φ T ξ)
    · apply (Real.logb_le_iff_le_rpow (by norm_num) (zero_lt_one.trans_le h)).mpr
      apply ciSup_le
      intro ξ
      by_cases hz : contractedValue φ T ξ = 0
      · rw [hz]
        positivity
      · have hp : 0 ≤ contractedValue φ T ξ := NNReal.coe_nonneg _
        apply (Real.logb_le_iff_le_rpow (by norm_num) (lt_of_le_of_ne hp (Ne.symm hz))).mp
        simpa only [rawLogPrice, one_mul, contractedValue] using le_contractionPrice φ T ξ

theorem one_le_classContractionValue {X : TensorClass.{v} (Option I) K} (hX : X ≠ 0) :
    1 ≤ classContractionValue φ X := by
  induction X using Quotient.inductionOn with | _ T =>
    obtain ⟨ξ, hξ⟩ := T.exists_contractNew_ne_zero (fun h ↦ hX ((ofRaw_eq_zero_iff T).mpr h))
    apply le_trans _ (le_rawContractionValue φ T ξ)
    exact_mod_cast one_le_raw_spectralValue φ (T.contractNew ξ) hξ

/-- The old spectral values of the blocks add, and their covectors can be
chosen independently. -/
theorem classContractionValue_add (X Y : TensorClass.{v} (Option I) K) :
    classContractionValue φ (X + Y) = classContractionValue φ X + classContractionValue φ Y := by
  induction X, Y using Quotient.inductionOn₂ with | _ X Y =>
    change rawContractionValue φ (X.add Y) = rawContractionValue φ X + rawContractionValue φ Y
    have hv (ζ : X.Leg none ⊕ Y.Leg none → K) :
        contractedValue φ (X.add Y) ζ =
          contractedValue φ X (ζ ∘ Sum.inl) + contractedValue φ Y (ζ ∘ Sum.inr) := by
      simp only [contractedValue, ofRaw_contractNew_add, φ.property.2.2.1, NNReal.coe_add]
    apply le_antisymm
    · apply ciSup_le
      intro ζ
      apply (hv ζ).le.trans
      exact add_le_add (le_rawContractionValue φ X _) (le_rawContractionValue φ Y _)
    · apply le_sub_iff_add_le.mp
      apply ciSup_le
      intro ξ
      apply le_sub_iff_add_le.mpr
      apply le_sub_iff_add_le'.mp
      apply ciSup_le
      intro η
      apply le_sub_iff_add_le'.mpr
      exact (hv (Sum.elim ξ η)).symm.le.trans (le_rawContractionValue φ (X.add Y) _)

theorem classContractionValue_natCast_mul (k : ℕ) (X : TensorClass.{v} (Option I) K) :
    classContractionValue φ (k * X) = k * classContractionValue φ X := by
  induction k with
  | zero =>
    have h := classContractionValue_add φ (0 : TensorClass.{v} (Option I) K) 0
    simp only [add_zero] at h
    simpa using (show classContractionValue φ (0 : TensorClass.{v} (Option I) K) = 0 by linarith)
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, classContractionValue_add, ih,
      Nat.cast_succ, add_mul, one_mul]

/-- A positive full diagonal at all sites raises the contraction price of a
nonzero enlarged tensor by the logarithm of its number of labels. -/
theorem classContractionPrice_natCast_mul {k : ℕ} (hk : 0 < k)
    {X : TensorClass.{v} (Option I) K} (hX : X ≠ 0) :
    classContractionPrice φ (k * X) = Real.logb 2 k + classContractionPrice φ X := by
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hval := one_le_classContractionValue φ hX
  have hmul : 1 ≤ classContractionValue φ (k * X) := by
    rw [classContractionValue_natCast_mul]
    exact one_le_mul_of_one_le_of_one_le hk' hval
  rw [classContractionPrice_eq_logb φ hmul, classContractionPrice_eq_logb φ hval,
    classContractionValue_natCast_mul, Real.logb_mul (by positivity) (zero_lt_one.trans_le hval).ne']

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.Identity
section
/-! # The ordinary sum identity for an exterior split

The marked coefficient tensor multiplied by the diagonal on an exterior
level is the ordinary sum of the two orders of exterior contraction. Grouping
any of the labels preserves this coefficient identity, giving the restriction
bound on the sum of their classes even when the placement has collisions.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SiteTensor.Relocation

open Exterior
open scoped BigOperators Classical

variable {I J : Type} {K : Type*} {A : I → Type} [CommRing K] {Q b : ℕ}

/-- The two orders of contraction produce a diagonal on the exterior labels,
with the original marked tensor as coefficient. -/
theorem plus_add_minus_eq (T : (∀ i, A i) → Fin Q → K)
    (x : ∀ i, A i) (i : Fin Q) (α β : Level Q (b + 1)) :
    plusCoeff T (create K) (contract K) x i α β +
      minusCoeff T (contract K) (create K) x i α β =
        T x i * (if α = β then 1 else 0) := by
  have h := split_coeff K (T x) i β α
  simp only [Matrix.mul_apply, Finset.sum_mul] at h
  simpa only [plusCoeff, minusCoeff, mul_assoc, mul_comm, mul_left_comm, eq_comm] using h

/-- In any placement, the restriction class of an ordinary sum is at most the
direct sum of its classes. All three local formats agree definitionally. -/
theorem grouped_split_le_of_add {U H : Type} [Fintype U] [Fintype H]
    [Fintype I] [Fintype J] [Nonempty J] [∀ i, Fintype (A i)]
    (σ : I → J) (c a d : J) (P S R : (∀ i, A i) → U → H → H → K)
    (hsum : ∀ x i α β, P x i α β = S x i α β + R x i α β) :
    ofRaw ((split A U H P).group (placeSplit σ c a d)) ≤
      ofRaw ((split A U H S).group (placeSplit σ c a d)) +
        ofRaw ((split A U H R).group (placeSplit σ c a d)) := by
  let V (f : (∀ i, A i) → U → H → H → K) := (split A U H f).group (placeSplit σ c a d)
  let s : (∀ j, (V P).Leg j) → K := (V S).coeff
  let t : (∀ j, (V P).Leg j) → K := (V R).coeff
  have he : (V P).coeff = s + t := funext fun _ => hsum _ _ _ _
  apply ofRaw_le_iff.mpr
  change Crossing.IsRestriction (V P).coeff (sumCoeff s t)
  rw [he]
  exact ordinary_add_restricts _ _

/-- The class inequality at every node of the exterior splitting tree. -/
theorem grouped_split_le [Fintype I] [Fintype J] [Nonempty J] [∀ i, Fintype (A i)]
    (T : (∀ i, A i) → Fin Q → K) (σ : I → J) (c a d : J) :
    ofRaw ((split A (Fin Q) (Level Q (b + 1))
      (fun x i α β => T x i * (if α = β then 1 else 0))).group (placeSplit σ c a d)) ≤
      ofRaw ((split A (Fin Q) (Level Q (b + 1)) (plusCoeff T (create K) (contract K))).group
        (placeSplit σ c a d)) +
      ofRaw ((split A (Fin Q) (Level Q (b + 1)) (minusCoeff T (contract K) (create K))).group
        (placeSplit σ c a d)) :=
  grouped_split_le_of_add σ c a d _ _ _ fun x i α β => (plus_add_minus_eq T x i α β).symm

end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.FiniteBound
section
/-! # Prices of the two exterior restrictions

The restriction in the tensor semiring yields an ordinary two-branch price
bound. Subtracting the wire cost from both branches leaves the differences
of the logarithms of adjacent exterior dimensions.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical NNReal
open Real

namespace SiteTensor

variable {J : Type} {K : Type*} [Fintype J] [Nonempty J] [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))

private theorem logprice_le_of_sum (X Y Z : Raw.{0} J K) (c : ℝ) (hc : 0 ≤ c)
    (hX : X.coeff ≠ 0) (hs : ofRaw X ≤ ofRaw Y + ofRaw Z) :
    rawLogPrice φ c X ≤ c + max (rawLogPrice φ c Y) (rawLogPrice φ c Z) := by
  let f (T : Raw.{0} J K) : ℝ := φ.val (ofRaw T)
  have hx : 0 < f X := by exact_mod_cast zero_lt_one.trans_le (one_le_raw_spectralValue φ X hX)
  have hnn := φ.property.2.2.2.2 _ _ hs
  rw [φ.property.2.2.1] at hnn
  have h : f X ≤ f Y + f Z := by exact_mod_cast hnn
  have branch {U : Raw.{0} J K} (hU : f X ≤ 2 * f U) : rawLogPrice φ c X ≤ c + rawLogPrice φ c U := by
    have hu : 0 < f U := by linarith
    have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hx hU
    rw [Real.logb_mul (by norm_num) hu.ne', Real.logb_self_eq_one (by norm_num)] at hl
    change c * logb 2 (f X) ≤ c + c * logb 2 (f U)
    linarith [mul_le_mul_of_nonneg_left hl hc]
  rcases le_total (f Y) (f Z) with h' | h'
  · exact (branch (U := Z) (by linarith)).trans (by gcongr; exact le_max_right _ _)
  · exact (branch (U := Y) (by linarith)).trans (by gcongr; exact le_max_left _ _)

omit [Fintype J] [Nonempty J] in
private theorem wire_coeff_nonzero (M : Type) [Fintype M] [Nonempty M] (p q : J) :
    (Relocation.wire K M p q).coeff ≠ 0 := by
  unfold Relocation.wire
  apply (Raw.group_ne_zero_iff ..).mpr
  intro h
  have H := congrFun h (fun _ => Classical.arbitrary M)
  change (Raw.diagonal (Fin 2) K M).coeff (fun _ => Classical.arbitrary M) = 0 at H
  simp [Raw.diagonal_coeff_at (0 : Fin 2)] at H

/-- The finite two-branch bound, for a marked tensor at three sites. The
input is the class inequality obtained by summing the two exterior restrictions. -/
theorem relocation_finite_price_bound (A B C : Raw.{0} J K)
    (hA : A.coeff ≠ 0) (hB : B.coeff ≠ 0) (hC : C.coeff ≠ 0)
    (H P M : Type) [Fintype H] [Fintype P] [Fintype M] [Nonempty H] [Nonempty P] [Nonempty M]
    (a b z : J) (u d c : ℝ) (hc : 0 ≤ c)
    (hd : rawWireDistance φ c a b = d) (hza : rawWireDistance φ c z a = u * d)
    (hzb : rawWireDistance φ c z b = (1 - u) * d)
    (h : ofRaw C * ofRaw (Relocation.wire K H a b) ≤
      (ofRaw B * ofRaw (Relocation.wire K P z b)) * ofRaw (Relocation.wire K H z a) +
      (ofRaw A * ofRaw (Relocation.wire K M z a)) * ofRaw (Relocation.wire K H z b)) :
    rawLogPrice φ c C ≤ c +
      max (rawLogPrice φ c B + ((1 - u) * d) * (logb 2 (Fintype.card P) - logb 2 (Fintype.card H)))
        (rawLogPrice φ c A + (u * d) * (logb 2 (Fintype.card M) - logb 2 (Fintype.card H))) := by
  have mul_ne (X Y : Raw.{0} J K) (hx : X.coeff ≠ 0) (hy : Y.coeff ≠ 0) : (X.mul Y).coeff ≠ 0 := by
    intro hzero
    have H := (ofRaw_eq_zero_iff (X.mul Y)).mpr hzero
    rw [ofRaw_mul] at H
    exact (mul_ne_zero ((ofRaw_eq_zero_iff X).not.mpr hx) ((ofRaw_eq_zero_iff Y).not.mpr hy)) H
  have hw (D : Type) [Fintype D] [Nonempty D] (p q : J) :
      rawLogPrice φ c (Relocation.wire K D p q) = rawWireDistance φ c p q * logb 2 (Fintype.card D) :=
    rawLogPrice_group_diagonal φ ![p,q] c
  have addwire (X : Raw.{0} J K) (hx : X.coeff ≠ 0) (D : Type) [Fintype D] [Nonempty D] (p q : J) :
      rawLogPrice φ c (X.mul (Relocation.wire K D p q)) =
        rawLogPrice φ c X + rawWireDistance φ c p q * logb 2 (Fintype.card D) := by
    rw [rawLogPrice_mul φ c _ _ hx (wire_coeff_nonzero D p q), hw]
  have hs := logprice_le_of_sum φ (C.mul (Relocation.wire K H a b))
    ((B.mul (Relocation.wire K P z b)).mul (Relocation.wire K H z a))
    ((A.mul (Relocation.wire K M z a)).mul (Relocation.wire K H z b)) c hc
    (mul_ne _ _ hC (wire_coeff_nonzero H a b)) h
  rw [addwire C hC, addwire _ (mul_ne _ _ hB (wire_coeff_nonzero P z b)),
    addwire _ (mul_ne _ _ hA (wire_coeff_nonzero M z a)), addwire B hB, addwire A hA,
    hd, hza, hzb] at hs
  rw [← sub_le_iff_le_add']
  apply le_trans (b := max _ _ - d * logb 2 (Fintype.card H))
  · linarith only [hs]
  rw [sub_eq_add_neg, ← max_add_add_right]
  apply max_le_max <;> apply le_of_eq <;> ring

namespace Relocation

open Exterior

/-- The two exterior-algebra factorizations give the finite price inequality
for every valid level `b + 1`, allowing coincident sites and zero summands. -/
theorem marked_finite_price_bound {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
    {Q b : ℕ} (hb : b + 2 ≤ Q) (T : (∀ i, A i) → Fin Q → K)
    (hT : (marked A (Fin Q) T).coeff ≠ 0) (σ : I → J) (a z e : J)
    (u d c : ℝ) (hc : 0 ≤ c) (hd : rawWireDistance φ c a e = d)
    (hza : rawWireDistance φ c z a = u * d) (hze : rawWireDistance φ c z e = (1 - u) * d) :
    rawLogPrice φ c ((marked A (Fin Q) T).group (placeMark σ z)) ≤ c +
      max (rawLogPrice φ c ((marked A (Fin Q) T).group (placeMark σ e)) +
            ((1 - u) * d) * (logb 2 (Q.choose (b+2)) - logb 2 (Q.choose (b+1))))
          (rawLogPrice φ c ((marked A (Fin Q) T).group (placeMark σ a)) +
            (u * d) * (logb 2 (Q.choose b) - logb 2 (Q.choose (b+1)))) := by
  have nz (k : ℕ) (hk : k ≤ Q) : Nonempty (Level Q k) :=
    Fintype.card_pos_iff.mp (by rw [card_level]; exact Nat.choose_pos hk)
  have := nz b (by omega)
  have := nz (b+1) (by omega)
  have := nz (b+2) hb
  have hsplit := grouped_split_le (b := b) T σ z a e
  have hprod := grouped_split_eq_mul T (Level Q (b+1)) σ z a e
  have hclass := hprod.symm.le.trans <| hsplit.trans (add_mono
    (ofRaw_le_iff.mpr (plus_restricts T (create K) (contract K) σ z a e))
    (ofRaw_le_iff.mpr (minus_restricts T (contract K) (create K) σ z a e)))
  have nth (p : J) := ((marked A (Fin Q) T).group_ne_zero_iff (placeMark σ p)).mpr hT
  simpa only [card_level] using relocation_finite_price_bound φ _ _ _ (nth a) (nth e) (nth z)
    (Level Q (b+1)) (Level Q (b+2)) (Level Q b) a e z u d c hc hd hza hze hclass

end Relocation
end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ManyRelocationDepth
section
/-! # Cycling the marked indices in a relocation tree

In each round of the many-index relocation argument all marked coordinates are
split once. The ideal table and its threshold at a node depend on its finite
branch history. Thus the finitely many wire-ratio estimates needed for a fixed
schedule can be made simultaneous before selecting an actual branch.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter

namespace ManyRelocation

/-- A fixed order of marks, repeated once per round. -/
def rounds (r : ℕ) : ℕ → List (Fin r)
  | 0 => []
  | n + 1 => List.finRange r ++ rounds r n

@[simp] theorem count_rounds {r : ℕ} (j : Fin r) (n : ℕ) : (rounds r n).count j = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rounds, ih, Nat.add_comm]

@[simp] theorem length_rounds (r n : ℕ) : (rounds r n).length = r * n := by
  induction n with
  | zero => simp [rounds]
  | succ n ih => simp [rounds, ih, Nat.mul_succ, Nat.add_comm]

variable {ι T : Type*} (child : T → ι → Bool → T)

/-- The leaf tables reached after splitting a specified list of coordinates. -/
def Reaches : List ι → T → T → Prop
  | [], N, M => N = M
  | i :: rest, N, M => ∃ b, Reaches rest (child N i b) M

/-- A side condition holds at every internal node of the prescribed finite tree. -/
def AtEveryNode (ok : T → ι → Prop) : List ι → T → Prop
  | [], _ => True
  | i :: rest, N => ok N i ∧ ∀ b, AtEveryNode ok rest (child N i b)

/-- All internal nodes can use the same sufficiently large tensor power, even
when their individual dimension thresholds depend on the history of splits. -/
theorem eventually_atEveryNode {I : Type*} {l : Filter I} (ok : I → T → ι → Prop)
    (inv : T → Prop) (pres : ∀ N i b, inv N → inv (child N i b))
    (h : ∀ N i, inv N → ∀ᶠ n in l, ok n N i) (sites : List ι) (N : T) (hN : inv N) :
    ∀ᶠ n in l, AtEveryNode child (ok n) sites N := by
  induction sites generalizing N with
  | nil => exact .of_forall fun _ => trivial
  | cons i rest ih =>
    filter_upwards [h N i hN, ih (child N i false) (pres N i false hN),
        ih (child N i true) (pres N i true hN)] with n hroot hleft hright
    exact ⟨hroot, fun b => by cases b <;> assumption⟩

/-- Each split halves the range on its own coordinate and never increases the
range along other coordinates. -/
theorem width_at_leaf [DecidableEq ι] (width : T → ι → ℝ)
    (hsplit : ∀ N i b, width (child N i b) i ≤ width N i / 2)
    (hother : ∀ N i j b, j ≠ i → width (child N i b) j ≤ width N j)
    {sites : List ι} {N M : T} (h : Reaches child sites N M) (j : ι) :
    width M j ≤ width N j / 2 ^ sites.count j := by
  induction sites generalizing N with
  | nil => cases h; simp
  | cons i rest ih =>
    obtain ⟨b, h⟩ := h
    refine (ih h).trans ?_
    by_cases hij : j = i
    · subst j
      simp only [List.count_cons_self, pow_succ]
      rw [mul_comm ((2 : ℝ) ^ _), ← div_div]
      exact div_le_div_of_nonneg_right (hsplit N i b) (by positivity)
    · simp only [List.count_cons_of_ne (Ne.symm hij)]
      exact div_le_div_of_nonneg_right (hother N i j b hij) (by positivity)

theorem le_of_reaches [Preorder T] (parent : ∀ N i b, child N i b ≤ N)
    {sites : List ι} {N M : T} (h : Reaches child sites N M) : M ≤ N := by
  induction sites generalizing N with
  | nil => cases h; rfl
  | cons i rest ih =>
    obtain ⟨b, hb⟩ := h
    exact (ih hb).trans (parent N i b)

/-- Select a surviving actual tensor at every split. The error in the lower
bound on the interior value and the upper bound on endpoint values both grow
by at most one step tolerance per level. -/
theorem selectedLeaf {X : Type*} (inside : X → ℝ) (bounded : X → T → ℝ → Prop)
    (ok : T → ι → Prop) {ε : ℝ} (hε : 0 ≤ ε)
    (step : ∀ x N i σ, ok N i → 0 ≤ σ → bounded x N σ →
      ∃ y b, inside x ≤ inside y + ε ∧ bounded y (child N i b) (σ + ε))
    (sites : List ι) (N : T) (x : X) {σ : ℝ} (hσ : 0 ≤ σ) (hx : bounded x N σ)
    (hcheck : AtEveryNode child ok sites N) :
    ∃ y M, Reaches child sites N M ∧ inside x ≤ inside y + sites.length * ε ∧
      bounded y M (σ + sites.length * ε) := by
  induction sites generalizing N x σ with
  | nil => exact ⟨x, N, rfl, by simp, by simpa using hx⟩
  | cons i rest ih =>
    obtain ⟨y, b, hxy, hy⟩ := step x N i σ hcheck.1 hσ hx
    obtain ⟨z, M, hpath, hyz, hz⟩ := ih (child N i b) y (add_nonneg hσ hε) hy (hcheck.2 b)
    refine ⟨z, M, ⟨b, hpath⟩, ?_, ?_⟩
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
    · convert hz using 1
      simp [add_mul]
      ring

end ManyRelocation

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.CubeTable.ManyRelocationPricing
section
/-! # From finite exterior splits to a coupled relocation inequality

The number of rounds is fixed before taking large tensor powers. At each
coordinate its original transport bound controls every midpoint in the finite
tree. A selected path accumulates at most one slack per level, independently
for the interior and endpoint estimates.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter
open scoped Topology
namespace CubeTable

variable {r : ℕ}

/-- Gap ranges contained in the prescribed wire-price bounds for every mark. -/
def AdmissibleGaps (g : Fin r → ℝ) (N : CubeTable r) : Prop :=
  ∀ i, -g i ≤ lower N i ∧ upper N i ≤ g i

theorem admissibleGaps_of_transport {g : Fin r → ℝ} {N : CubeTable r}
    (h : ∀ i x, |gap N i x| ≤ g i) : AdmissibleGaps g N :=
  fun i => ⟨lower_ge_of_forall _ _ (fun x => (abs_le.mp (h i x)).1),
    upper_le_of_forall _ _ (fun x => (abs_le.mp (h i x)).2)⟩

theorem AdmissibleGaps.child {g : Fin r → ℝ} {N : CubeTable r} (h : AdmissibleGaps g N)
    (i : Fin r) (b : Bool) : AdmissibleGaps g (child N i b) :=
  fun j => ⟨(h j).1.trans (lower_le_child N i j b), (upper_child_le N i j b).trans (h j).2⟩

theorem AdmissibleGaps.abs_midpoint_le {g : Fin r → ℝ} {N : CubeTable r}
    (h : AdmissibleGaps g N) (i : Fin r) : |midpoint N i| ≤ g i :=
  abs_le.mpr ⟨(h i).1.trans (midpoint_mem N i).1, (midpoint_mem N i).2.trans (h i).2⟩

/-- One-sided endpoint comparison of an actual node and its ideal table. -/
def EndpointBound (actual table : CubeTable r) (slack : ℝ) : Prop :=
  ∀ x, actual x ≤ table x + slack

/-- One geometric split selects a child whose interior price pays at most the
split error, including the cost of summing, and whose endpoint bounds pay at
most that error on top of their existing slack. -/
def SelectedSplit {X : Type*} (endpoint : X → CubeTable r) (inside : X → ℝ)
    (ε : ℝ) (N : CubeTable r) (i : Fin r) : Prop :=
  ∀ x σ, 0 ≤ σ → EndpointBound (endpoint x) N σ →
    ∃ y b, inside x ≤ inside y + ε ∧ EndpointBound (endpoint y) (child N i b) (σ + ε)

/-- Eliminate fixed-depth and power-normalization errors. The leaf functional
may be any endpoint estimate whose excess over `B` is bounded by the maximal
coordinate variation times `K`. In the coupling application `K = 2r`. -/
theorem root_le_of_selected_splits {X : ℕ → Type*} (endpoint : ∀ n, X n → CubeTable r)
    (inside : ∀ n, X n → ℝ) (root : ∀ n, X n) (M : CubeTable r) (g : Fin r → ℝ)
    {d B K : ℝ} (hM : AdmissibleGaps g M)
    (hroot : ∀ᶠ n : ℕ in atTop, d ≤ inside n (root n) ∧ endpoint n (root n) ≤ M)
    (step : ∀ ε > 0, ∀ N i, |midpoint N i| ≤ g i →
      ∀ᶠ n : ℕ in atTop, SelectedSplit (endpoint n) (inside n) ε N i)
    (leaf : ∀ᶠ n : ℕ in atTop, ∀ (y : X n) (N : CubeTable r) (σ ω : ℝ),
      N ≤ M → 0 ≤ ω → (∀ i, width N i ≤ ω) → EndpointBound (endpoint n y) N σ →
        inside n y ≤ B + K * ω + σ) : d ≤ B := by
  let W := ∑ i : Fin r, |width M i|
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hw (i : Fin r) : width M i ≤ W :=
    (le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (width M j)) (Finset.mem_univ i))
  apply relocation_width_limit (w := K * W)
  intro a
  let sites := ManyRelocation.rounds r a
  have he (ε : ℝ) (hε : 0 < ε) :
      d ≤ (B + K * W / 2 ^ a) + (2 * sites.length) * ε := by
    have hcheck := ManyRelocation.eventually_atEveryNode child
      (fun n => SelectedSplit (endpoint n) (inside n) ε) (AdmissibleGaps g)
      (fun _ i b h => h.child i b) (fun N i h => step ε hε N i (h.abs_midpoint_le i)) sites M hM
    obtain ⟨n, ⟨⟨hd, hR⟩, htree⟩, hleaf⟩ := ((hroot.and hcheck).and leaf).exists
    have hentry : EndpointBound (endpoint n (root n)) M 0 := fun x => by simpa using hR x
    obtain ⟨y, N, path, interior, bound⟩ := ManyRelocation.selectedLeaf child (inside n)
      (fun x => EndpointBound (endpoint n x)) _ hε.le
      (fun x N i σ ok hs hx => ok x σ hs hx) sites M (root n) le_rfl hentry htree
    have hNM := ManyRelocation.le_of_reaches child child_le path
    have hsmall (i : Fin r) : width N i ≤ W / 2 ^ a := by
      have h := ManyRelocation.width_at_leaf child width width_child
        (fun N j k b _ => width_child_le N j k b) path i
      simp only [sites, ManyRelocation.count_rounds] at h
      exact h.trans (div_le_div_of_nonneg_right (hw i) (by positivity))
    have hprice := hleaf y N _ (W / 2 ^ a) hNM (by positivity) hsmall bound
    simp only [zero_add] at interior bound hprice
    rw [← mul_div_assoc] at hprice
    linarith
  have hzero : Tendsto (fun k : ℕ => (1 : ℝ) / (k + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim := (hzero.const_mul (2 * (sites.length : ℝ))).const_add (B + K * W / 2 ^ a)
  apply ge_of_tendsto' (by simpa using hlim)
  exact fun k => he _ (by positivity)

theorem IsCoupling.cost_le_of_endpointBound {π N M : CubeTable r} {t : Fin r → ℝ} {σ : ℝ}
    (hπ : IsCoupling π t) (h : EndpointBound N M σ) : cost π N ≤ cost π M + σ := by
  calc
    _ ≤ ∑ x, π x * (M x + σ) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hπ.nonneg x)
    _ = _ := by simp [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hπ.total, cost]

/-- Independent relocation at each actual node, together with the exterior split
at every admissible midpoint, gives the root bound for every coupling of the
prescribed marginals. -/
theorem manySiteCoupledRelocation {X : ℕ → Type*} (endpoint : ∀ n, X n → CubeTable r)
    (inside : ∀ n, X n → ℝ) (root : ∀ n, X n) (M : CubeTable r) (g : Fin r → ℝ)
    {d : ℝ} (hM : AdmissibleGaps g M) {t : Fin r → ℝ} (ht : ∀ i, t i ∈ Set.Icc 0 1)
    (hroot : ∀ᶠ n : ℕ in atTop, d ≤ inside n (root n) ∧ endpoint n (root n) ≤ M)
    (step : ∀ ε > 0, ∀ N i, |midpoint N i| ≤ g i →
      ∀ᶠ n : ℕ in atTop, SelectedSplit (endpoint n) (inside n) ε N i)
    (hind : ∀ᶠ n : ℕ in atTop, ∀ y, inside n y ≤ cost (independent t) (endpoint n y))
    (π : CubeTable r) (hπ : IsCoupling π t) : d ≤ cost π M := by
  apply root_le_of_selected_splits endpoint inside root M g (K := 2 * r) hM hroot step
  filter_upwards [hind] with n hn
  intro y N σ ω hN hω hw hB
  have hprod := independent_isCoupling ht
  linarith [hn y, hprod.cost_le_of_endpointBound hB,
    cost_le_cost_of_width hprod hπ N hω hw, cost_mono hπ hN]

/-- All coordinates use the same Bernoulli outcome, including the case of no marks. -/
noncomputable def synchronized (r : ℕ) (t : ℝ) : CubeTable r := fun x =>
  (if (fun _ => false) = x then 1-t else 0) + (if (fun _ => true) = x then t else 0)

theorem synchronized_isCoupling {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    IsCoupling (synchronized r t) (fun _ => t) := by
  constructor
  · intro x
    unfold synchronized
    split_ifs <;> linarith [ht.1, ht.2]
  · simp [synchronized, Finset.sum_add_distrib]
  · intro i
    have hm (x : Fin r → Bool) : (if x i then synchronized r t x else 0) =
        if (fun _ => true) = x then t else 0 := by
      by_cases h0 : (fun _ => false) = x
      · subst x
        have hne : (fun _ : Fin r => true) ≠ (fun _ => false) :=
          fun h => Bool.noConfusion (congrFun h i)
        simp [hne]
      by_cases h1 : (fun _ => true) = x
      · subst x
        simp [synchronized, h0]
      simp [synchronized, h0, h1]
    simp [hm]

theorem cost_synchronized (t : ℝ) (M : CubeTable r) :
    cost (synchronized r t) M = (1-t) * M (fun _ => false) + t * M (fun _ => true) := by
  simp [cost, synchronized, add_mul, Finset.sum_add_distrib, ite_mul]

/-- The corresponding bound along synchronized geodesics. -/
theorem synchronized_of_forall_couplings {d t : ℝ} {M : CubeTable r}
    (ht : t ∈ Set.Icc 0 1)
    (h : ∀ π : CubeTable r, IsCoupling π (fun _ => t) → d ≤ cost π M) :
    d ≤ (1-t) * M (fun _ => false) + t * M (fun _ => true) := by
  simpa only [cost_synchronized] using h _ (synchronized_isCoupling ht)

end CubeTable

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.EndpointTable.Recursion
section
/-! # Passing from exterior splits of finite wires to a coupled distance bound

At wire dimension `2^n` the root exponents have size `n`. The cost of
choosing a summand and the error in the two adjacent exterior dimensions
are bounded independently of `n`. Their total cost at a fixed depth thus
vanishes after division by `n`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace EndpointTable

open Filter
open scoped Topology

/-- Four endpoint distances of the two intervals. -/
def distances {X : Type*} [PseudoMetricSpace X] (A B : Fin 2 → X) : EndpointTable :=
  fun i j ↦ dist (A i) (B j)

theorem gapBound_distances {X : Type*} [PseudoMetricSpace X] (A B : Fin 2 → X) :
    GapBound (dist (A 0) (A 1)) (distances A B) := by
  intro j
  change |dist (A 0) (B j) - dist (A 1) (B j)| ≤ dist (A 0) (A 1)
  exact abs_dist_sub_le _ _ _

/-- The same gap bound applies directly to a spectral wire pseudodistance
before passing to its metric quotient. -/
theorem gapBound_of_triangle {X : Type*} (d : X → X → ℝ)
    (symm : ∀ x y, d x y = d y x) (triangle : ∀ x y z, d x z ≤ d x y + d y z)
    (A B : Fin 2 → X) : GapBound (d (A 0) (A 1)) (fun i j ↦ d (A i) (B j)) := by
  intro j
  change |d (A 0) (B j) - d (A 1) (B j)| ≤ d (A 0) (A 1)
  exact abs_le.mpr ⟨by linarith [triangle (A 1) (A 0) (B j), symm (A 0) (A 1)],
    by linarith [triangle (A 0) (A 1) (B j)]⟩

private theorem gap_smul (k : ℝ) (M : EndpointTable) (j : Fin 2) :
    gap (k • M) j = k * gap M j := by simp [gap, mul_sub]

private theorem width_smul {k : ℝ} (hk : 0 ≤ k) (M : EndpointTable) :
    width (k • M) = k * width M := by simp [width, gap_smul, ← mul_sub, abs_mul, abs_of_nonneg hk]

private theorem cost_smul (w M : EndpointTable) (k : ℝ) : cost w (k • M) = k * cost w M := by
  simp only [cost, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  congr! 2 with i _ j
  ring

private theorem gapBound_smul {t k : ℝ} {M : EndpointTable} (h : GapBound t M) (hk : 0 ≤ k) :
    GapBound (k*t) (k • M) := by
  intro j
  rw [gap_smul, abs_mul, abs_of_nonneg hk]
  exact mul_le_mul_of_nonneg_left (h j) hk

/-- The concrete finite split estimates for the two possible orderings of
the exterior operators. All exponents include the ancestor wire normalization. -/
def HasSplit {X : Type*} (endpoint : X → EndpointTable) (interior : X → ℝ) (t e : ℝ) : Prop :=
  ∀ x c, |c| ≤ t → ∃ y, interior x ≤ interior y + e ∧ endpoint y ≤ endpoint x ∧
    ((∀ j, endpoint y 0 j ≤ endpoint x 1 j + c + e) ∨
     (∀ j, endpoint y 1 j ≤ endpoint x 0 j - c + e))

/-- Finite-dimensional estimate obtained by following a largest-price
child at each step and keeping the exact ideal exponent table. -/
theorem HasSplit.finite_coupling_bound {X : Type*} {endpoint : X → EndpointTable} {interior : X → ℝ}
    {t e u v : ℝ} (split : HasSplit endpoint interior t e) (he : 0 ≤ e)
    (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) {π : EndpointTable} (hπ : IsCoupling π u v)
    (hind : ∀ x, interior x ≤ cost (independent u v) (endpoint x))
    (root : X) (M : EndpointTable) (hM : GapBound t M) (hroot : endpoint root ≤ M) (a : ℕ) :
    interior root ≤ cost π M + width M / 2^a + 2*a*e := by
  apply selectedPath_coupling_bound endpoint interior he hu hv π hπ hind _ root M hM hroot a
  intro x N σ hN _ hactual
  obtain ⟨y, hy, hweak, hstrong⟩ := split x N.midpoint hN.midpoint_le
  have hs (i j) : endpoint y i j ≤ endpoint x i j + e :=
    (hweak i j).trans (le_add_of_nonneg_right he)
  rcases hstrong with hp | hm
  · exact ⟨y, N.plus, Or.inl rfl, hy, boundedBy_plus hactual hs hp⟩
  · exact ⟨y, N.minus, Or.inr rfl, hy, boundedBy_minus hactual hs hm⟩

/-- Exact coupling from finite exterior splittings with dimension-independent
error. The index `n` is the base-two logarithm of wire dimension. -/
theorem coupling_of_exterior_splits {X : ℕ → Type*} (endpoint : ∀ n, X n → EndpointTable)
    (interior : ∀ n, X n → ℝ) {t e u v d : ℝ} (he : 0 ≤ e)
    (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) {π : EndpointTable} (hπ : IsCoupling π u v)
    (M : EndpointTable) (hM : GapBound t M)
    (split : ∀ n : ℕ, 1 ≤ n → HasSplit (endpoint n) (interior n) (n*t) e)
    (hind : ∀ n : ℕ, 1 ≤ n → ∀ x, interior n x ≤ cost (independent u v) (endpoint n x))
    (hroot : ∀ n : ℕ, 1 ≤ n → ∃ x, n*d ≤ interior n x ∧ endpoint n x ≤ (n : ℝ) • M) :
    d ≤ cost π M := by
  apply relocation_width_limit (w := width M)
  intro a
  have herr : Tendsto (fun n : ℕ ↦ 2*(a:ℝ)*e/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply ge_of_tendsto (by simpa using herr.const_add (cost π M + width M / 2^a))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨x, hx, htab⟩ := hroot n hn
  have h := hx.trans ((split n hn).finite_coupling_bound he hu hv hπ (hind n hn) x _
    (gapBound_smul hM hn'.le) htab a)
  rw [cost_smul, width_smul hn'.le] at h
  have h' : (n:ℝ) * (d - (cost π M + width M / 2^a)) ≤ 2*a*e := by
    rw [mul_sub, mul_add, ← mul_div_assoc]
    linarith only [h]
  have h'' : d - (cost π M + width M / 2^a) ≤ 2*(a:ℝ)*e/n :=
    (le_div_iff₀ hn').mpr (by simpa [mul_comm] using h')
  linarith only [h'']

/-- Synchronized endpoint transport is the diagonal choice of coupling. -/
theorem synchronized_of_exterior_splits {X : ℕ → Type*} (endpoint : ∀ n, X n → EndpointTable)
    (interior : ∀ n, X n → ℝ) {t e u d : ℝ} (he : 0 ≤ e)
    (hu : u ∈ Set.Icc 0 1) (M : EndpointTable) (hM : GapBound t M)
    (split : ∀ n : ℕ, 1 ≤ n → HasSplit (endpoint n) (interior n) (n*t) e)
    (hind : ∀ n : ℕ, 1 ≤ n → ∀ x, interior n x ≤ cost (independent u u) (endpoint n x))
    (hroot : ∀ n : ℕ, 1 ≤ n → ∃ x, n*d ≤ interior n x ∧ endpoint n x ≤ (n : ℝ) • M) :
    d ≤ (1-u) * M 0 0 + u * M 1 1 := by
  simpa only [cost_synchronized] using coupling_of_exterior_splits endpoint interior he hu hu
    (synchronized_isCoupling hu) M hM split hind hroot

end EndpointTable

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.Fock
section
/-! # Finite fermion creation and annihilation matrices

The basis vectors are ordered subsets of the modes below a finite cutoff.
Inserting or erasing a mode has the sign of sorting it past the smaller occupied modes.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open Finset
open scoped BigOperators

abbrev FockState (N : ℕ) := ↥((range N).powerset)

def FockState.erase {N : ℕ} (S : FockState N) (r : ℕ) : FockState N :=
  ⟨S.val.erase r, mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp S.property))⟩

def FockState.insert {N : ℕ} (S : FockState N) (r : Fin N) : FockState N :=
  ⟨Insert.insert r.val S.val, mem_powerset.mpr <|
    insert_subset (mem_range.mpr r.isLt) (mem_powerset.mp S.property)⟩

variable (K : Type*) [CommRing K] {N : ℕ}

/-- Exterior multiplication by the basis vector at mode `r`. -/
def creation (r : Fin N) : Matrix (FockState N) (FockState N) K := Matrix.of fun α β ↦
  if r.val ∈ α.val then if α.erase r = β then (wedgeSign r α.val : K) else 0 else 0

/-- Contraction against the basis vector at mode `r`. -/
def annihilation (r : Fin N) : Matrix (FockState N) (FockState N) K := (creation K r).transpose

theorem creation_apply (r : Fin N) (α β : FockState N) :
    creation K r α β =
      if r.val ∈ α.val then if α.erase r = β then (wedgeSign r α.val : K) else 0 else 0 := rfl

theorem annihilation_apply (r : Fin N) (α β : FockState N) :
    annihilation K r α β =
      if r.val ∈ α.val then 0 else if α.insert r = β then (wedgeSign r α.val : K) else 0 := by
  change creation K r β α = _
  rw [creation_apply]
  by_cases hβ : r.val ∈ β.val
  · by_cases h : β.erase r = α
    · subst α
      have he : (β.erase r).insert r = β := Subtype.ext (insert_erase hβ)
      simp [hβ, he, show (β.erase r).val = β.val.erase r.val from rfl, wedgeSign_erase _ hβ]
    · by_cases ha : r.val ∈ α.val
      · simp [hβ, h, ha]
      · have hi : α.insert r ≠ β := by
          intro he
          apply h
          apply Subtype.ext
          have he' := congrArg Subtype.val he
          change insert r.val α.val = β.val at he'
          change β.val.erase r.val = α.val
          rw [← he', erase_insert ha]
        simp [hβ, h, ha, hi]
  · have hi : α.insert r ≠ β := by
      intro he
      apply hβ
      rw [← he]
      exact mem_insert_self _ _
    simp [hβ, hi]

theorem creation_mul_apply (r : Fin N) (B : Matrix (FockState N) (FockState N) K)
    (α β : FockState N) :
    (creation K r * B) α β =
      if r.val ∈ α.val then (wedgeSign r α.val : K) * B (α.erase r) β else 0 := by
  classical
  by_cases h : r.val ∈ α.val <;> simp [Matrix.mul_apply, creation_apply, h, ite_mul]

theorem mul_annihilation_apply (r : Fin N) (B : Matrix (FockState N) (FockState N) K)
    (α β : FockState N) :
    (B * annihilation K r) α β =
      if r.val ∈ β.val then B α (β.erase r) * (wedgeSign r β.val : K) else 0 := by
  classical
  by_cases h : r.val ∈ β.val <;>
    simp [Matrix.mul_apply, annihilation, creation_apply, h, mul_ite]

theorem annihilation_mul_apply (r : Fin N) (B : Matrix (FockState N) (FockState N) K)
    (α β : FockState N) :
    (annihilation K r * B) α β =
      if r.val ∈ α.val then 0 else (wedgeSign r α.val : K) * B (α.insert r) β := by
  classical
  by_cases h : r.val ∈ α.val <;> simp [Matrix.mul_apply, annihilation_apply, h, ite_mul]

/-- Two creations anticommute, including the repeated-mode case. -/
theorem creation_mul_creation (i j : Fin N) :
    creation K i * creation K j + creation K j * creation K i = 0 := by
  ext α β
  change (creation K i * creation K j) α β + (creation K j * creation K i) α β = 0
  simp only [creation_mul_apply, creation_apply]
  have herase (r s : ℕ) : (α.erase r).erase s = (α.erase s).erase r :=
    Subtype.ext erase_right_comm
  have hval (r : ℕ) : (α.erase r).val = α.val.erase r := rfl
  by_cases hij : i.val = j.val
  · have h : i = j := Fin.ext hij
    subst j
    simp [hval]
  · have hji := Ne.symm hij
    by_cases hi : i.val ∈ α.val <;> by_cases hj : j.val ∈ α.val <;>
      simp [hi, hj, hval, hij, hji, herase i j]
    split
    · rw [wedgeSign_erase _ hi, wedgeSign_erase _ hj]
      rcases lt_or_gt_of_ne hij with h | h <;> simp [h, not_lt.mpr h.le] <;> ring
    · simp

/-- Two annihilations anticommute. -/
theorem annihilation_mul_annihilation (i j : Fin N) :
    annihilation K i * annihilation K j + annihilation K j * annihilation K i = 0 := by
  simpa only [annihilation, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_zero]
    using congrArg Matrix.transpose (creation_mul_creation K j i)


/-- Creating a mode and contracting a mode have anticommutator equal to the
identity for coincident modes and zero for distinct modes. -/
theorem annihilation_mul_creation (r s : Fin N) :
    annihilation K r * creation K s + creation K s * annihilation K r =
      if r = s then 1 else 0 := by
  classical
  ext α β
  rw [Matrix.add_apply, annihilation_mul_apply, creation_mul_apply]
  by_cases hrs : r = s
  · subst s
    rw [ite_eq_left (rfl : r = r), Matrix.one_apply]
    have hsq : (wedgeSign r α.val : K) * (wedgeSign r α.val : K) = 1 := by
      rw [← Int.cast_mul, wedgeSign_mul_self, Int.cast_one]
    by_cases h : r.val ∈ α.val
    · have he : (α.erase r).insert r = α := Subtype.ext (insert_erase h)
      simp [h, annihilation_apply, show (α.erase r).val = α.val.erase r.val from rfl,
        he, wedgeSign_erase _ h, mul_ite, hsq]
    · have he : (α.insert r).erase r = α := Subtype.ext (erase_insert h)
      simp [h, creation_apply, show (α.insert r).val = insert r.val α.val from rfl,
        he, wedgeSign_insert _ h, mul_ite, hsq]
  · have hn : r.val ≠ s.val := fun h ↦ hrs (Fin.ext h)
    have hins : (α.insert r).val = insert r.val α.val := rfl
    have hera : (α.erase s).val = α.val.erase s.val := rfl
    have hcomm : (α.insert r).erase s = (α.erase s).insert r := Subtype.ext (erase_insert_of_ne hn)
    rw [ite_eq_right hrs, Matrix.zero_apply]
    by_cases hr : r.val ∈ α.val <;> by_cases hs : s.val ∈ α.val <;>
      simp [hr, hs, creation_apply, annihilation_apply, hins, hera, hn, hn.symm, hcomm]
    by_cases hb : (α.erase s).insert r = β
    · rw [ite_eq_left hb, ite_eq_left hb, wedgeSign_insert _ hr, wedgeSign_erase _ hs]
      rcases lt_or_gt_of_ne hn with h | h
      · simp [h, not_lt_of_gt h, mul_comm]
      · simp [h, not_lt_of_gt h, mul_comm]
    · simp [hb]

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.WickHomogeneous
section
/-! # The degree of a monochromatic normal product -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace Fermion

open LaurentPolynomial

private theorem weight_erase_cast {α : State} {r : ℕ} (hr : r ∈ α) :
    (weight (α.erase r) : ℤ) + (2 * r + 1) = weight α := by
  exact_mod_cast (Finset.sum_erase_add α (fun i : ℕ ↦ 2*i+1) hr)

private theorem modeDegree_create (l : List ℕ) (j : ℕ) (α β : State) {r : ℕ} (hr : r ∈ α) :
    modeDegree l (α.erase r) β = modeDegree (j :: l) α β - r + j := by
  unfold modeDegree
  rw [show listWeight (j :: l) = 2*j+1 + listWeight l from rfl]
  push_cast
  have hw := weight_erase_cast hr
  omega

private theorem modeDegree_annihilate (l : List ℕ) (j : ℕ) (α β : State) {r : ℕ} (hr : r ∈ β) :
    modeDegree l α (β.erase r) = modeDegree (j :: l) α β + r + 1 + j := by
  unfold modeDegree
  rw [show listWeight (j :: l) = 2*j+1 + listWeight l from rfl]
  push_cast
  have hw := weight_erase_cast hr
  omega

private theorem combine_modes (x s y d e : ℤ) :
    (C x * T d : LaurentPolynomial ℤ) * C s * (C y * T e) = C (x*s*y) * T (d+e) := by
  rw [T_add, map_mul, map_mul]
  ring

/-- A word evaluated in one variable has a single possible monomial. Its coefficient is
the integral field mode, even when the degree parity forces that coefficient to vanish. -/
theorem mixedNormal_one_variable (side : Bool) (l : List ℕ) (α β : State) :
    mixedNormal (l.map (Prod.mk side)) α β =
      C (listMode l (modeDegree l α β) α β) * T (fieldExponent side (modeDegree l α β)) := by
  induction l generalizing α β with
  | nil =>
    by_cases he : α = β
    · subst β
      simp [modeDegree, listWeight, fieldExponent, mixedNormal, listMode]
    · simp [mixedNormal, listMode, he]
  | cons j l ih =>
    rw [List.map_cons, mixedNormal, listMode, map_add, add_mul]
    simp only [List.length_map, map_mul, map_pow, map_neg, map_one, map_sum, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [ih, creationCoeff, combine_modes, modeDegree_create l j α β hr]
      rw [← map_mul, ← map_mul]
      congr 2
      cases side <;> simp [fieldExponent]
    · rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [ih, annihilationCoeff, combine_modes, modeDegree_annihilate l j α β hr]
      rw [← map_mul, ← map_mul]
      congr 2
      cases side <;> simp [fieldExponent]

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.WickContraction
section
/-! # Scalar contractions between finite fermionic fields -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

/-- The scalar obtained when the annihilation part of one field crosses the
creation part of the other, with the modes truncated at `N`. -/
noncomputable def contractionPolynomial (N : ℕ) (f g : FieldLabel) : LaurentPolynomial ℤ :=
  ∑ r : Fin N, annihilationCoeff f r.val * creationCoeff g r.val

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end
