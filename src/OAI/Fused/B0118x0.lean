-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0078x1
import OAI.Fused.B0082x0
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import OAI.Fused.B0043x0
import OAI.Fused.B0053
import OAI.Fused.B0052
import OAI.LinearAlgebra.SpectralBooks.RawPriceTransport
import OAI.Fused.B0048
import OAI.Fused.B0057
import OAI.Fused.B0082x2
import Mathlib.LinearAlgebra.Matrix.ToLin

-- SOURCE OAI.LinearAlgebra.SpectralBooks.IncrementFieldTransfer
section
/-! # The common-label comparison over arbitrary ground fields

The source and target have coefficients obtained by counting compatible labels.
Base change commutes with this presentation, so the degeneration over the
algebraic closure concerns the scalar extensions of the original two tensors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Classical

theorem Crossing.map_basisTensor {K E I J : Type*} [CommSemiring K] [CommSemiring E]
    [Fintype I] [Fintype J] {A : I → Type*} (f : K →+* E) (a : J → ∀ i, A i) (x : ∀ i, A i) :
    f (basisTensor (F := K) a x) = basisTensor (F := E) a x := by
  simp [basisTensor]

/-- Over the algebraic closure the base-changed target is in the fixed-format
closure of restrictions of the base-changed source. -/
theorem commonLabel_geometricRestriction (K : Type*) [Field K] (q k m : ℕ) :
    (fun b ↦ algebraMap K (AlgebraicClosure K)
      (Crossing.basisTensor (F := K) (incrementTargetBasis q k m) b)) ∈
      affineZariskiClosure {Y | Crossing.IsRestriction Y (fun a ↦ algebraMap K (AlgebraicClosure K)
        (Crossing.basisTensor (F := K)
          (incrementSourceBasis q k m (2 * (k + 1) * (q - 1) + 1)) a))} := by
  simpa only [Crossing.map_basisTensor] using commonLabel_borderRestriction (AlgebraicClosure K) q k m

/-- Comparison at every spectral point of the original field, including all finite fields. -/
theorem commonLabel_value_le (K : Type*) [Field K] (q k m : ℕ)
    (φ : normalizedSpectrum ((· ≤ ·) : SiteTensor.TensorClass.{0} (IncrementSite k m) K → _ → Prop)) :
    SiteTensor.coeffValue φ (Crossing.basisTensor (F := K) (incrementTargetBasis q k m)) ≤
      SiteTensor.coeffValue φ (Crossing.basisTensor (F := K)
        (incrementSourceBasis q k m (2 * (k+1) * (q-1) + 1))) :=
  SiteTensor.coeffValue_le_of_geometric_restriction (E := AlgebraicClosure K) φ _ _
    (commonLabel_geometricRestriction K q k m)

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.IntersectingSubmodularity
section
/-! # Intersecting submodularity at a spectral placement

The four partial diagonals are evaluated by a single point of the tensor
spectrum on the same placement. We apply the finite common-label degeneration
at that point, eliminate its linear label overhead and telescope.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped NNReal

section

open SiteTensor

variable {K X : Type*} [Field K] [PseudoMetricSpace X]

/-- In every characteristic, the diagonal prices in a spectral space are
intersecting submodular (Lemma `lem:submod`). -/
theorem SpectralPlacementPrices.intersectingSubmodular
    (P : SpectralPlacementPrices K X) [DecidableEq X] :
    IntersectingSubmodular P.diagonal := by
  classical
  apply intersectingSubmodular_iff_diminishingIncrements.mpr
  intro I A z hI hIA hz
  let k := I.card - 1
  let m := (A \ I).card
  obtain ⟨e, hj, ho, ha, hu⟩ := exists_incrementSite_embedding hI hIA hz
  have hcard := Finset.card_pos.mpr hI
  have hk : k + 1 = I.card := by dsimp [k]; omega
  have hjne : (incrementJointMask k m).Nonempty := ⟨.inl 0, by simp [incrementJointMask]⟩
  have hone : (incrementOldMask k m).Nonempty := ⟨.inl 0, by simp [incrementOldMask]⟩
  have hane : (incrementAuxMask k m).Nonempty := Finset.insert_nonempty _ _
  have hune : (Finset.univ : Finset (IncrementSite k m)).Nonempty := Finset.univ_nonempty
  obtain ⟨φ, c, hc, hd⟩ := P.exists_point_diagonal_map e
  apply priceIncrement_of_finite_diagonal hcard (P.diagonal_nonneg _)
  intro q hq
  let L := 2 * (k+1) * (q-1) + 1
  have hqpos : 0 < q := by omega
  have hL : 0 < L := Nat.zero_lt_succ _
  let D (S : Finset (IncrementSite k m)) (n : ℕ) :=
    (φ.val (ofRaw (Raw.maskDiagonal K S (Fin n))) : ℝ)
  have hD (S : Finset (IncrementSite k m)) (hs : S.Nonempty) (n : ℕ) (hn : 0 < n) :
      0 < D S n := by
    let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    have h := φ.property.2.2.2.2 _ _
      (show (1 : TensorClass.{0} (IncrementSite k m) K) ≤ ofRaw (Raw.maskDiagonal K S (Fin n)) from
        Raw.one_restricts_of_nonzero _ (Raw.maskDiagonal_ne_zero S hs (Fin n)))
    rw [φ.property.2.1] at h
    exact_mod_cast zero_lt_one.trans_le h
  have comp := commonLabel_value_le K q k m φ
  unfold coeffValue at comp
  rw [ofCoeffs_incrementTargetBasis, ofCoeffs_incrementSourceBasis,
    φ.property.2.2.2.1, φ.property.2.2.2.1] at comp
  have hr : D Finset.univ q * D (incrementJointMask k m) q ≤
      D (incrementOldMask k m) q * D (incrementAuxMask k m) L := by exact_mod_cast comp
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (mul_pos (hD _ hune q hqpos) (hD _ hjne q hqpos)) hr
  rw [Real.logb_mul (hD _ hune _ hqpos).ne' (hD _ hjne _ hqpos).ne',
    Real.logb_mul (hD _ hone _ hqpos).ne' (hD _ hane _ hL).ne'] at hlog
  have hp (S : Finset (IncrementSite k m)) (hs : S.Nonempty) (n : ℕ) (hn : 0 < n) :
      c * Real.logb 2 (D S n) = P.diagonal (S.map e) * Real.logb 2 n := by
    dsimp only [D]
    rw [maskDiagonal_log_price φ S hs hn, hd S hs, mul_assoc]
  have res := mul_le_mul_of_nonneg_left hlog hc
  rw [mul_add, mul_add, hp _ hune _ hqpos, hp _ hjne _ hqpos, hp _ hone _ hqpos,
    hp _ hane _ hL, hu, hj, ho, ha, ← add_mul] at res
  simpa only [L, hk] using res

/-- Equation `eq:width-increment` for the cost of adjoining one new site. -/
theorem SpectralPlacementPrices.diminishingIncrements
    (P : SpectralPlacementPrices K X) [DecidableEq X] : DiminishingIncrements P.diagonal :=
  intersectingSubmodular_iff_diminishingIncrements.mp P.intersectingSubmodular

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.CopyLabelOneShot
section
/-! # Spectral estimate for a single shared-label degeneration -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

noncomputable section
open scoped Classical NNReal

variable {I : Type} [Fintype I] [Nonempty I] {K : Type*} [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop)) (c : ℝ)

omit [Fintype I] [Nonempty I] in
private theorem Raw.grouped_label_ne_zero {D H : Type} [Fintype D] [Fintype H]
    [Nonempty H] [Nonempty D] (σ : H → I) : ((Raw.diagonal H K D).group σ).coeff ≠ 0 := by
  apply ((Raw.diagonal H K D).group_ne_zero_iff σ).mpr
  let d := Classical.arbitrary D
  intro hh
  have hd := congrFun hh (fun _ => d)
  change (Raw.diagonal H K D).coeff (fun _ => d) = (0 : K) at hd
  have he (a : D) : (fun _ : H => d) = (fun _ => a) ↔ d = a :=
    ⟨fun h => congrFun h (Classical.arbitrary H), by rintro rfl; rfl⟩
  simp [Raw.diagonal, he] at hd

/-- Zariski closure of local restrictions is monotone for the log price. -/
theorem rawLogPrice_le_of_restrictionClosure (hc : 0 ≤ c) {X Y : Raw.{0} I K}
    (h : X.coeff ∈ affineZariskiClosure {S | Crossing.IsRestriction S Y.coeff}) :
    rawLogPrice φ c X ≤ rawLogPrice φ c Y := by
  by_cases hX : X.coeff = 0
  · rw [rawLogPrice_zero φ c X hX]
    exact rawLogPrice_nonneg φ hc Y
  apply logPrice_le_of_mem_closure φ h hX hc
  intro U hU _
  exact rawLogPrice_mono φ hc (X := ⟨X.Leg, X.finiteLeg, U⟩) (Y := Y) hU

/-- A diagonal of width `4(q-1)+1` pays for the copy and returns an
independent wire of width `q`. -/
theorem rawLogPrice_copy_one_shot [Infinite K] (hc : 0 ≤ c) (T : Raw.{0} I K)
    (σ : Fin 3 → I) {q : ℕ} (hq : 0 < q)
    (hA : T.Leg (σ 0) → Fin q) (hB : T.Leg (σ 1) → Fin q)
    (hmatch : ∀ x, T.coeff x ≠ 0 → hA (x (σ 0)) = hB (x (σ 1))) (hT : T.coeff ≠ 0) :
    rawLogPrice φ c (T.appendLabel (σ 2) (Fin q) (fun x => hA (x (σ 0)))) +
      rawWireDistance φ c (σ 0) (σ 1) * Real.logb 2 q ≤ rawLogPrice φ c T +
      rawLogPrice φ c ((Raw.diagonal (Fin 3) K (Fin 2)).group σ) *
        Real.logb 2 (4 * (q - 1) + 1 : ℕ) := by
  let : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp hq
  let L := 4 * (q - 1) + 1
  let w := ![σ 0, σ 1]
  let : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp (Nat.succ_pos _)
  have h := rawLogPrice_le_of_restrictionClosure φ c hc (T.copyOutput_mem_closure σ hA hB hmatch)
  have e := ofRaw_eq_iff.mpr (T.copyOutput_equivalent σ hA)
  have ep := congrArg (fun x : TensorClass I K => c * Real.logb 2 (φ.val x : ℝ)) e
  change rawLogPrice φ c (T.copyOutput σ hA) = rawLogPrice φ c _ at ep
  rw [ep, rawLogPrice_mul φ c _ _ ((T.appendLabel_nonzero_iff ..).mpr hT)
    (Raw.grouped_label_ne_zero w), rawLogPrice_mul φ c T _ hT (Raw.grouped_label_ne_zero σ),
    rawLogPrice_group_diagonal φ w c (α := Fin q),
    rawLogPrice_group_diagonal φ σ c (α := Fin L), Fintype.card_fin, Fintype.card_fin] at h
  exact h

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StretchOrdinary
section
/-! # The ordinary-sum estimate for a diagonal times two private tensors

This combines the independent-diagonal restriction with the ordinary-sum expansion
and the two bounds on the same tagged word. Balanced-word covers yield the base-two
loss `((λ + 1)D + E) log₂ L` after division by the tensor-power length.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation
open scoped BigOperators Classical

section
open PermutationStretch PermutationControl

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]

/-- Agreement on all nonzero tensors private to the common site and `B`. -/
def SitePriceEval.AgreesB (p q : SitePriceEval K B C) : Prop :=
  ∀ {U : Type} {X : B → Type} [Fintype U] [∀ b, Fintype (X b)] (T : U → (∀ b, X b) → K),
    T ≠ 0 → p.value (placeB C T) = q.value (placeB C T)

/-- Agreement on all nonzero tensors private to the common site and `C`. -/
def SitePriceEval.AgreesC (p q : SitePriceEval K B C) : Prop :=
  ∀ {U : Type} {Y : C → Type} [Fintype U] [∀ c, Fintype (Y c)] (T : U → (∀ c, Y c) → K),
    T ≠ 0 → p.value (placeC B T) = q.value (placeC B T)

private theorem private_slice_le (a b c : SitePriceEval K B C) (ha : a.BinaryProductAdditive)
    (hb : b.MonoGroupedC) (hc : c.MonoGroupedB) (hagB : b.AgreesB a) (hagC : c.AgreesC a)
    {U : Type} {X : B → Type} {Y : C → Type} [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (T : Tensor K U (∀ b, X b) (∀ c, Y c)) (h : T ≠ 0) : a.value T ≤ b.value T + c.value T := by
  apply collapsed_slice_price_le a b c ha hb hc T h
  · apply (hagB (fun (p : U × (∀ c, Y c)) x => T p.1 x p.2) ?_).symm
    exact fun hz => h (funext fun u => funext fun x => funext fun y => congrFun (congrFun hz (u,y)) x)
  · apply (hagC (fun (p : U × (∀ b, X b)) y => T p.1 p.2 y) ?_).symm
    exact fun hz => h (funext fun u => funext fun x => funext fun y => congrFun (congrFun hz (u,x)) y)

/-- The permutation-stretch estimate expressed in terms of the product, sum,
collapse, private agreement, and diagonal evaluations of actual site prices. -/
theorem permutationStretch_ordinary_sum {R L : ℕ} (hR : 0 < R) (hL : 0 < L)
    {lam D E : ℝ} (hlam : 0 ≤ lam) (hE : 0 ≤ E)
    (a b c : SitePriceEval K B C) (ha : a.BinaryProductAdditive)
    (hwordA : a.WordProductAdditive) (hwordB : b.WordProductAdditive) (hwordC : c.WordProductAdditive)
    (hsumA : a.OrdinarySumBound D) (hsumC : c.OrdinarySumBound E)
    (hb : b.MonoGroupedC) (hc : c.MonoGroupedB) (hagB : b.AgreesB a) (hagC : c.AgreesC a)
    (hdiagB : ∀ (W : Type) [Fintype W] [Nonempty W],
      a.value (diagB (K := K) B C W) = D * Real.logb 2 (Fintype.card W))
    (hdiagC : ∀ (W : Type) [Fintype W] [Nonempty W],
      a.value (diagC (K := K) B C W) = E * Real.logb 2 (Fintype.card W))
    (hdiag : a.value (diagAll (K := K) B C (Fin R)) = D * Real.logb 2 R)
    {U V : Type} {X : B → Type} {Y : C → Type} [Fintype U] [Fintype V]
    [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (P : U → (∀ b, X b) → K) (Q : V → (∀ c, Y c) → K) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (T : Fin L → Tensor K (Fin R × U × V) (∀ b, Fin R × X b) (∀ c, Fin R × Y c))
    (hT : ∀ l, T l ≠ 0)
    (hsum : sharedTarget (R := Fin R) P Q = ∑ l, T l)
    (hinc : let S := sharedTarget (R := Fin R) P Q
      b.value S + c.value S = a.value S + E * Real.logb 2 R) :
    let S := sharedTarget (R := Fin R) P Q
    ∃ l, lam * a.value S + (b.value S + c.value S) ≤
      lam * a.value (T l) + (b.value (T l) + c.value (T l)) + ((lam + 1) * D + E) * Real.logb 2 L := by
  let : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  let : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  apply permutationStretch_sum_bound_of_covers hR hL hlam (fun l => a.value (T l))
    (fun l => b.value (T l) + c.value (T l)) hinc
  intro k _ tags htags
  let W := BalancedWords R k
  have hw : 0 < Fintype.card W := Nat.pos_of_mul_pos_right
    ((card_balancedWords_mul_factorial R k) ▸ Nat.factorial_pos _)
  let nw : Nonempty W := Fintype.card_pos_iff.mp hw
  let word : W ↪ (Fin (R * k) → Fin R) := ⟨Subtype.val, Subtype.val_injective⟩
  let perm : tags → Equiv.Perm (Fin (R * k)) := Subtype.val
  have cover (i j : W) : ∃ t : tags, word j ∘ perm t = word i := by
    obtain ⟨t, ht, he⟩ := htags i j
    exact ⟨⟨t, ht⟩, he⟩
  let : Nonempty tags := (cover nw.some nw.some).elim (fun t _ => ⟨t⟩)
  have he w u v x y := congrFun (congrFun (congrFun hsum (w, u, v)) x) y
  obtain ⟨s, z, hlow, hua, hubc⟩ := exists_stretch_word a b c hsumA
    (a.diagonalControlBound_of_product ha hE hdiagC) hb hc hsumC word perm cover P Q T
    (fun w u v x y => by simpa [sharedTarget, Finset.sum_apply] using he w u v x y)
    (fun s => private_slice_le a b c ha hb hc hagB hagC _
      (tagged_permutations_ne_zero perm _ (wordProduct_ne_zero T hT s)))
  have hlowval := value_independent_eq_sharedTarget_sub (R := Fin R) (M := Fin (R * k)) (W := W)
    a ha hwordA P Q hP hQ (by simpa using hdiag) (hdiagB W) (hdiagC W)
  rw [hlowval] at hlow
  refine ⟨s, z, ?_, ?_, ?_⟩
  · simpa only [W, Fintype.card_fin, Nat.cast_mul] using hlow
  · simpa only [hwordA T hT, Fintype.card_coe] using hua
  · simpa only [hwordB T hT, hwordC T hT, Finset.sum_add_distrib, Fintype.card_fin,
      Nat.cast_mul] using hubc

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StretchEstimate
section
/-! # Permutation stretch at two collapsed placements

All diagonal values here are evaluations on binary diagonals. Their powers, the
zero cost of a fully collapsed private tensor, and the target increment are
consequences of product additivity and the grouped-site local maps.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped BigOperators Classical
open MatrixMultiplication.Foundation

section
open PermutationStretch

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]

/-- Lemma `stretch` for finite site coefficients. Its price operations are
restriction monotonicity, nonzero product additivity, and the ordinary-sum
estimate at the two binary diagonal prices. -/
theorem permutationStretch_of_collapses {R L : ℕ} (hR : 0 < R) (hL : 0 < L)
    {lam : ℝ} (hlam : 0 ≤ lam) (a b c : SitePriceEval K B C)
    (ha : a.BinaryProductAdditive) (hb : b.BinaryProductAdditive) (hc : c.BinaryProductAdditive)
    (haSum : a.OrdinarySumBound (a.value (diagAll (K := K) B C (Fin 2))))
    (hcSum : c.OrdinarySumBound (c.value (diagAll (K := K) B C (Fin 2))))
    (hbc : b.MonoGroupedC) (hcb : c.MonoGroupedB) (hagB : b.AgreesB a) (hagC : c.AgreesC a)
    (hD : a.value (diagAll (K := K) B C (Fin 2)) = a.value (diagB (K := K) B C (Fin 2)))
    {U V : Type} {X : B → Type} {Y : C → Type} [Fintype U] [Fintype V]
    [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (P : U → (∀ b, X b) → K) (Q : V → (∀ c, Y c) → K) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (T : Fin L → Tensor K (Fin R × U × V) (∀ b, Fin R × X b) (∀ c, Fin R × Y c))
    (hT : ∀ l, T l ≠ 0) (hsum : sharedTarget (R := Fin R) P Q = ∑ l, T l) :
    let S := sharedTarget (R := Fin R) P Q
    let D := a.value (diagAll (K := K) B C (Fin 2))
    let E := a.value (diagC (K := K) B C (Fin 2))
    ∃ l, lam * a.value S + (b.value S + c.value S) ≤
      lam * a.value (T l) + (b.value (T l) + c.value (T l)) + ((lam + 1) * D + E) * Real.logb 2 L := by
  let : Nonempty (Fin R) := ⟨⟨0,hR⟩⟩
  have diagNZ {I W : Type} [Nonempty W] : diagonalCoeff (K := K) (B := I) (W := W) ≠ 0 := by
    intro hz
    let w := Classical.arbitrary W
    simpa [diagonalCoeff] using congrFun (congrFun hz w) (fun _ => w)
  have bdiag (W : Type) [Fintype W] [Nonempty W] :
      b.value (diagAll (K := K) B C W) = a.value (diagB (K := K) B C W) :=
    (hbc.value_diagAll_eq_diagB W).trans (hagB _ diagNZ)
  have cdiag (W : Type) [Fintype W] [Nonempty W] :
      c.value (diagAll (K := K) B C W) = a.value (diagC (K := K) B C W) :=
    (hcb.value_diagAll_eq_diagC W).trans (hagC _ diagNZ)
  rw [cdiag (Fin 2)] at hcSum
  apply permutationStretch_ordinary_sum hR hL hlam (value_diagC_two_nonneg a ha) a b c ha
    (a.wordProductAdditive_of_binaryProductAdditive ha) (b.wordProductAdditive_of_binaryProductAdditive hb)
    (c.wordProductAdditive_of_binaryProductAdditive hc) haSum hcSum hbc hcb hagB hagC
    (fun W _ _ => hD ▸ value_diagB_eq_logb a ha W) (fun W _ _ => value_diagC_eq_logb a ha W)
    (by simpa only [Fintype.card_fin] using value_diagAll_eq_logb a ha (Fin R)) P Q hP hQ T hT hsum
  simpa only [Fintype.card_fin] using sharedTarget_increment (R := Fin R) a b c ha hb hc P Q hP hQ
    (value_diagAll_eq_logb a ha (Fin R))
    ((bdiag (Fin R)).trans (hD ▸ value_diagB_eq_logb a ha (Fin R)))
    ((cdiag (Fin R)).trans (value_diagC_eq_logb a ha (Fin R))) (hagB P hP)
    (hbc.value_placeC_eq_zero hb Q hQ) (hcb.value_placeB_eq_zero hc P hP) (hagC Q hQ)

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SitePriceEval.GroupedPriceLaws
section
/-! # Price invariance under grouping and monotonicity of grouped operations

A linear map on grouped coordinates is an ordinary matrix at the common site
after grouping. This identifies the grouping-invariance statement of the
transport estimate with the grouped monotonicity used in permutation stretch.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation
open scoped Classical

namespace SitePriceEval

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]
  (p : SitePriceEval K B C)

/-- The price is invariant under relocating every `C` coordinate to the common site. -/
def GroupingInvariantC : Prop :=
  ∀ {U : Type} {X : B → Type} {Y : C → Type}
    [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (T : Tensor K U (∀ b, X b) (∀ c, Y c)), p.value (groupRight T) = p.value T

/-- The corresponding invariance under relocation of the `B` coordinates. -/
def GroupingInvariantB : Prop :=
  ∀ {U : Type} {X : B → Type} {Y : C → Type}
    [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (T : Tensor K U (∀ b, X b) (∀ c, Y c)), p.value (groupLeft T) = p.value T

theorem monoGroupedC_iff_groupingInvariant : p.MonoGroupedC ↔ p.GroupingInvariantC := by
  constructor
  · intro hp U X Y _ _ _ T
    apply le_antisymm (hp.groupRight_le T)
    exact hp (groupRight T) (LinearMap.funLeft K K
      (fun t : U × (∀ c, Y c) => (t, fun _ : C => ())))
  · intro hinv U V X Y Y' _ _ _ _ _ T A
    rw [← hinv (fun v x y => A (fun t => T t.1 x t.2) (v, y)), ← hinv T]
    apply p.mono
    apply siteRestriction_central_map _ _ (LinearMap.toMatrix' A)
    intro v x _
    exact congrFun (A.toMatrix'_mulVec (fun t => T t.1 x t.2)) v

theorem monoGroupedB_iff_groupingInvariant : p.MonoGroupedB ↔ p.GroupingInvariantB := by
  constructor
  · intro hp U X Y _ _ _ T
    apply le_antisymm (hp.groupLeft_le T)
    exact hp (groupLeft T) (LinearMap.funLeft K K
      (fun t : U × (∀ b, X b) => (t, fun _ : B => ())))
  · intro hinv U V X X' Y _ _ _ _ _ T A
    rw [← hinv (fun v x y => A (fun t => T t.1 t.2 y) (v, x)), ← hinv T]
    apply p.mono
    apply siteRestriction_central_map _ _ (LinearMap.toMatrix' A)
    intro v _ y
    exact congrFun (A.toMatrix'_mulVec (fun t => T t.1 t.2 y)) v

end SitePriceEval

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BookCollapseLeft
section
/-! # Grouping the left private sites at the common site -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation
open scoped Classical

/-- Move every site of the left branch to the common site. -/
def collapseBookLeft {B C : Type} : BookSite B C → BookSite B C
  | .inl _ => .inl ()
  | .inr (.inl _) => .inl ()
  | .inr (.inr c) => .inr (.inr c)

variable {B C U : Type} {X : B → Type} {Y : C → Type}

private def leftCommonFiber :
    ((k : {k : BookSite B C // collapseBookLeft k = .inl ()}) → bookLeg U X Y k.val) ≃
      U × (∀ b, X b) where
  toFun f := (f ⟨.inl (), rfl⟩, fun b => f ⟨.inr (.inl b), rfl⟩)
  invFun p
    | ⟨.inl _, _⟩ => p.1
    | ⟨.inr (.inl b), _⟩ => p.2 b
    | ⟨.inr (.inr _), h⟩ => nomatch h
  left_inv f := by
    funext ⟨k, hk⟩
    rcases k with _ | b | c
    · rfl
    · rfl
    · cases hk
  right_inv _ := rfl

private def leftCollapseLeg (j : BookSite B C) :
    ((k : {k // collapseBookLeft k = j}) → bookLeg U X Y k.val) ≃
      bookLeg (U × (∀ b, X b)) (fun _ : B => Unit) Y j := by
  rcases j with _ | b | c
  · exact leftCommonFiber
  · apply fiberEmptyEquiv
    rintro (_ | _ | _) <;> simp [collapseBookLeft]
  · apply fiberAtEquiv collapseBookLeft _ (.inr (.inr c))
    rintro (_ | _ | _) <;> simp [collapseBookLeft]

/-- The literal grouped tensor and the array with a pair at the common site
are related in both directions by the local coordinate identifications. -/
theorem bookRaw_group_collapseLeft {K : Type*} [Field K] [Fintype B] [Fintype C] [Fintype U]
    [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)] (T : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    ((bookRaw T).group collapseBookLeft).Equivalent (bookRaw (groupLeft T)) := by
  apply SiteTensor.Raw.reindex_equivalent (fun j => leftCollapseLeg (U := U) (X := X) (Y := Y) j)
  intro x
  rfl

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.BookCollapseRight
section
/-! # The placement grouping the right-hand family at the common site -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation SiteTensor
open scoped Classical

variable {B C : Type}

/-- Move every index of the right-hand family to the common site. -/
def collapseBookRight : BookSite B C → BookSite B C
  | .inl _ => .inl ()
  | .inr (.inl b) => .inr (.inl b)
  | .inr (.inr _) => .inl ()

/-- The coordinates grouped at the center are the old center coordinate
and one coordinate from every right-hand site. -/
private def centerRightEquiv {U : Type} (X : B → Type) (Y : C → Type) :
    ((i : {i : BookSite B C // collapseBookRight i = .inl ()}) → bookLeg U X Y i.val) ≃
      (U × (∀ c, Y c)) where
  toFun x := (x ⟨.inl (), rfl⟩, fun c => x ⟨.inr (.inr c), rfl⟩)
  invFun p
    | ⟨.inl _, _⟩ => p.1
    | ⟨.inr (.inr c), _⟩ => p.2 c
  left_inv _ := by
    funext ⟨i, hi⟩
    obtain _ | (b | c) := i
    · rfl
    · contradiction
    · rfl
  right_inv _ := rfl

/-- A grouped placement and the explicit private tensor obtained by moving
the right-hand coordinates are mutually restrictive. -/
theorem bookRaw_group_collapseRight {K : Type*} {U : Type} [CommSemiring K] [Fintype B] [Fintype C]
    {X : B → Type} {Y : C → Type} [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (T : Tensor K U (∀ b, X b) (∀ c, Y c)) :
    ((bookRaw T).group collapseBookRight).Equivalent (bookRaw (groupRight T)) := by
  let e : ∀ j, ((bookRaw T).group collapseBookRight).Leg j ≃ (bookRaw (groupRight T)).Leg j
    | .inl _ => centerRightEquiv X Y
    | .inr (.inl b) => fiberAtEquiv collapseBookRight (bookLeg U X Y) (.inr (.inl b)) (by
        rintro (u | (b' | c)) h
        · contradiction
        · simpa [collapseBookRight] using h
        · contradiction)
    | .inr (.inr c) => fiberEmptyEquiv collapseBookRight (bookLeg U X Y) (.inr (.inr c)) (by
        rintro (u | (b | c')) h <;> simp [collapseBookRight] at h)
  exact Raw.reindex_equivalent e (fun _ => rfl)

end SpectralBooks
end LinearAlgebra
end OAI
end
