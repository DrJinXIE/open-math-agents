-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0059
import OAI.Fused.B0041
import OAI.Fused.B0062x0
import OAI.Fused.B0040
import OAI.Fused.B0062x2

-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.WickFinite
section
/-! # Finite exterior-algebra matrices for the Laurent fields -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace Fermion

/-- Creation part of a differentiated field with modes below `N`. -/
def creationField (N : ℕ) (f : FieldLabel) :
    Matrix (FockState N) (FockState N) (LaurentPolynomial ℤ) :=
  ∑ r : Fin N, creationCoeff f r.val • creation (LaurentPolynomial ℤ) r

/-- Annihilation part of a differentiated field with modes below `N`. -/
def annihilationField (N : ℕ) (f : FieldLabel) :
    Matrix (FockState N) (FockState N) (LaurentPolynomial ℤ) :=
  ∑ r : Fin N, annihilationCoeff f r.val • annihilation (LaurentPolynomial ℤ) r

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.WickFiniteExpansion
section
/-! # Wick expansion of the truncated differentiated fields -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace Fermion

open scoped BigOperators

theorem creationField_anticommute (N : ℕ) (f g : FieldLabel) :
    creationField N f * creationField N g + creationField N g * creationField N f = 0 :=
  weighted_same_modes _ (creation_mul_creation (LaurentPolynomial ℤ)) _ _

theorem annihilationField_anticommute (N : ℕ) (f g : FieldLabel) :
    annihilationField N f * annihilationField N g + annihilationField N g * annihilationField N f = 0 :=
  weighted_same_modes _ (annihilation_mul_annihilation (LaurentPolynomial ℤ)) _ _

theorem annihilationField_creationField (N : ℕ) (f g : FieldLabel) :
    annihilationField N f * creationField N g + creationField N g * annihilationField N f =
      algebraMap (LaurentPolynomial ℤ) _ (contractionPolynomial N f g) :=
  weighted_mixed_modes _ _ (annihilation_mul_creation (LaurentPolynomial ℤ)) _ _

/-- Wick expansion for the actual exterior-algebra operators at finite cutoff. -/
theorem finite_normal_mul_normal (N : ℕ) (l r : List FieldLabel) :
    normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) l *
      normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) r =
      ∑ p : Matching l r, p.weight (contractionPolynomial N) •
        normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) p.residual :=
  normal_mul_normal _ _ _ (annihilationField_creationField N) (annihilationField_anticommute N) l r

/-- Exchanging two consecutive normal subwords gives the parity of the block exchange. -/
theorem finite_normal_append_swap (N : ℕ) (l r : List FieldLabel) :
    normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) (l ++ r) =
      (-1 : LaurentPolynomial ℤ) ^ (l.length * r.length) •
        normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) (r ++ l) :=
  normal_append_swap _ _ _ (creationField_anticommute N) (annihilationField_anticommute N) l r

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.WickNormalMatrix
section
/-! # Stabilization of normal products on finite Fock spaces -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace Fermion

open Finset LaurentPolynomial

private theorem sum_fock_modes {N : ℕ} (S : FockState N) (g : ℕ → LaurentPolynomial ℤ) :
    (∑ r : Fin N, if r.val ∈ S.val then g r.val else 0) = ∑ r ∈ S.val, g r := by
  rw [Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ if r ∈ S.val then g r else 0), ← Finset.sum_filter]
  congr 1
  exact Finset.filter_mem_eq_inter.trans (inter_eq_right.mpr (mem_powerset.mp S.property))

/-- Every finite normal-product matrix element agrees with its unrestricted Laurent polynomial.
This holds for every cutoff containing its input and output, including residual words in
the two expansion orders. -/
theorem normal_matrix_apply (N : ℕ) (l : List FieldLabel) (α β : FockState N) :
    normal (LaurentPolynomial ℤ)
      (creationField N) (annihilationField N)
      l α β = mixedNormal l α.val β.val := by
  change normal (LaurentPolynomial ℤ)
    (fun f ↦ ∑ r : Fin N, creationCoeff f r • creation (LaurentPolynomial ℤ) r)
    (fun f ↦ ∑ r : Fin N, annihilationCoeff f r • annihilation (LaurentPolynomial ℤ) r)
    l α β = _
  induction l generalizing α β with
  | nil => simp only [normal, mixedNormal, Matrix.one_apply, Subtype.ext_iff]
  | cons f l ih =>
    simp only [normal, mixedNormal, Finset.sum_mul, Finset.mul_sum,
      smul_mul_assoc, mul_smul_comm,
      Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      creation_mul_apply, mul_annihilation_apply, mul_ite, mul_zero, ih, FockState.erase]
    rw [← sum_fock_modes α, ← sum_fock_modes β]
    congr 1
    · apply sum_congr rfl
      intro r _
      simp [mul_assoc]
    · apply sum_congr rfl
      intro r _
      simp [mul_left_comm, mul_comm]

/-- The increasing word of divided derivatives for a single block at one variable. -/
def fieldWord (side : Bool) (I : State) : List FieldLabel :=
  (I.sort (· ≤ ·)).map (Prod.mk side)

/-- The matrix of a normal block in the cutoff Fock space. -/
def fieldMatrix (N : ℕ) (side : Bool) (I : State) :
    Matrix (FockState N) (FockState N) (LaurentPolynomial ℤ) :=
  normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) (fieldWord side I)

/-- The cutoff matrix of a pure block has exactly the mode coefficient in its possible
degree. On setting the first variable to one this becomes a constant Laurent polynomial. -/
theorem fieldMatrix_apply (N : ℕ) (side : Bool) (I : State) (α β : FockState N) :
    fieldMatrix N side I α β =
      C (blockMode I (modeDegree (I.sort (· ≤ ·)) α.val β.val) α.val β.val) *
        T (fieldExponent side (modeDegree (I.sort (· ≤ ·)) α.val β.val)) := by
  rw [fieldMatrix, normal_matrix_apply, fieldWord, mixedNormal_one_variable]
  rfl

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.WickSum
section
/-! # Summation of the cleared matching coefficients -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open Filter LaurentPolynomial
open scoped BigOperators

/-- The energy of the tagged, sorted list agrees with the state's energy. -/
theorem wordWeight_fieldWord (i : State) (b : Bool) :
    wordWeight Prod.snd (fieldWord b i) = weight i := by
  simp only [wordWeight, fieldWord, List.map_map]
  change (Multiset.map (fun t : ℕ ↦ 2*t+1) (i.sort (· ≤ ·) : Multiset ℕ)).sum = _
  rw [Finset.sort_eq]
  rfl

/-- Sum the stabilized matching coefficients. There are finitely many matchings,
and the completely contracted ones sum to the Pascal determinant. -/
theorem eventually_cleared_wick_sum (i j α β : State) (hij : i.card = j.card)
    (s : ℤ) (L : ℕ)
    (hterm : ∀ p : Matching (fieldWord false i) (fieldWord true j),
      ∀ᶠ N : ℕ in atTop,
        ((1 - T 1)^L * (p.weight (contractionPolynomial N) * mixedNormal p.residual α β)).coeff s -
        ((1 - T 1)^L * (p.weight (fun f g ↦ -(contractionPolynomial N g f)) *
          mixedNormal p.residual α β)).coeff s =
        (if p.residual.isEmpty then p.weight (fun f g ↦ kernelNumerator f.2 g.2) else 0) *
          (if α = β then 1 else 0)) :
    ∀ᶠ N : ℕ in atTop,
      ((1 - T 1)^L * (∑ p : Matching (fieldWord false i) (fieldWord true j),
        (p.weight (contractionPolynomial N) - p.weight (fun f g ↦ -(contractionPolynomial N g f))) *
          mixedNormal p.residual α β)).coeff s = pairing i j * (if α = β then 1 else 0) := by
  filter_upwards [eventually_all.mpr hterm] with N hN
  rw [← fullContractions_tagged_kernelNumerator i j hij.symm false true]
  simp only [fullContractions, Finset.sum_mul, Finset.mul_sum, sub_mul, mul_sub,
    AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_sub, Finsupp.finsetSum_apply, Finsupp.sub_apply]
  exact Finset.sum_congr rfl (fun p _ ↦ hN p)

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.WickCommutator
section
/-! # The finite supercommutator as a single sum over matchings

Reversing the second Wick expansion matches its terms with those of the first.
The unmatched normal matrix entry is common to both terms, leaving the difference
of their scalar kernel products.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace Fermion

/-- An entry of the supercommutator is the sum of its signed matching contributions. -/
theorem supercommutator_apply_eq_sum (N : ℕ) (l r : List FieldLabel) (α β : FockState N) :
    let n := normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N)
    (n l * n r - (-1 : LaurentPolynomial ℤ) ^ (l.length * r.length) • (n r * n l)) α β =
      ∑ p : Matching l r,
        (p.weight (contractionPolynomial N) - p.weight (fun x y ↦ -contractionPolynomial N y x)) *
          mixedNormal p.residual α.val β.val := by
  let n := normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N)
  have h lr rr : n lr * n rr = wickSum (contractionPolynomial N) n lr rr :=
    finite_normal_mul_normal N lr rr
  have hrev := wickSum_reverse _ _ (creationField_anticommute N) (annihilationField_anticommute N)
    (contractionPolynomial N) r l
  rw [Nat.mul_comm r.length l.length] at hrev
  change (n l * n r - _ • (n r * n l)) α β = _
  rw [h, h, ← hrev]
  simp only [wickSum, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  change _ * n p.residual α β - _ * n p.residual α β = _
  rw [← sub_mul, show n p.residual α β = mixedNormal p.residual α.val β.val from normal_matrix_apply ..]

/-- The entrywise matching expansion for the forward block at one and the second
block at the Laurent indeterminate. -/
theorem fieldMatrix_commutator_apply (N : ℕ) (i j : State) (α β : FockState N) :
    (fieldMatrix N false i * fieldMatrix N true j) α β -
        (-1 : LaurentPolynomial ℤ) ^ (i.card * j.card) *
          (fieldMatrix N true j * fieldMatrix N false i) α β =
      ∑ p : Matching (fieldWord false i) (fieldWord true j),
        (p.weight (contractionPolynomial N) - p.weight (fun x y ↦ -contractionPolynomial N y x)) *
          mixedNormal p.residual α.val β.val := by
  have word_length (s : Bool) (I : State) : (fieldWord s I).length = I.card := by
    simp [fieldWord]
  simpa only [fieldMatrix, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, word_length] using
    supercommutator_apply_eq_sum N (fieldWord false i) (fieldWord true j) α β

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.FermionProduct
section
/-! # Extracting a pair of homogeneous field modes at a fixed energy -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace Fermion

open LaurentPolynomial

/-- If one Laurent variable is specialized to one, the missing exponent can
still be recovered from the total coupled degree of the two homogeneous modes. -/
private lemma coeff_pair (f g : ℤ → ℤ) (d e B w : ℤ)
    (hf : ∀ b, f b ≠ 0 → d = b) (hg : ∀ b, g b ≠ 0 → e = b)
    (hs : f d ≠ 0 → g e ≠ 0 → d + e = B) :
    (C (f d) * (C (g e) * T e) : LaurentPolynomial ℤ).coeff w =
      f (B-w) * g w := by
  rw [← mul_assoc, ← map_mul, ← single_eq_C_mul_T]
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases he : e = w
  · subst w
    rw [ite_eq_left rfl]
    by_cases hg0 : g e = 0
    · simp [hg0]
    by_cases hd : d = B-e
    · rw [hd]
    have hfd : f d = 0 := by
      by_contra hn
      have := hs hn hg0
      omega
    have hfb : f (B-e) = 0 := by
      by_contra hn
      exact hd (hf _ hn)
    simp [hfd, hfb]
  · rw [ite_eq_right he]
    have hgw : g w = 0 := by
      by_contra hn
      exact he (hg _ hn)
    simp [hgw]

/-- One block uses the constant field, the other uses the Laurent variable.
In either multiplication order, equal total energy shift fixes the other
exponent once the Laurent degree is prescribed. -/
theorem coeff_field_pair {N : ℕ} (i j : State) (α β γ δ : FockState N) (L : ℕ) (w : ℤ)
    (hw : (weight α.val : ℤ) - weight β.val + (weight γ.val - weight δ.val) = 0)
    (hL : 2*(L : ℤ)+2 = (weight i : ℤ)+weight j) :
    (fieldMatrix N false i α β * fieldMatrix N true j γ δ).coeff w =
      blockMode i (-1-L-w) α.val β.val * blockMode j w γ.val δ.val := by
  rw [fieldMatrix_apply, fieldMatrix_apply]
  simp only [fieldExponent, Bool.false_eq_true, ↓reduceIte, T_zero, mul_one]
  let di := modeDegree (i.sort (· ≤ ·)) α.val β.val
  let dj := modeDegree (j.sort (· ≤ ·)) γ.val δ.val
  apply coeff_pair (fun b ↦ blockMode i b α.val β.val) (fun b ↦ blockMode j b γ.val δ.val)
    di dj (-1-L) w
  · exact fun _ hn ↦ modeDegree_of_listMode_ne_zero hn
  · exact fun _ hn ↦ modeDegree_of_listMode_ne_zero hn
  · intro h₁ h₂
    have h₃ := weight_eq_of_blockMode_ne_zero h₁
    have h₄ := weight_eq_of_blockMode_ne_zero h₂
    omega

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.FermionLaurent
section
/-! # The equal-energy Laurent coefficient of the finite fermionic supercommutator -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

open Filter LaurentPolynomial

/-- The two truncated product expansions at a fixed equal-energy pair of
states. The states are held fixed while the occupied-mode cutoff goes to infinity. -/
def LaurentCrossingIdentity : Prop :=
  ∀ (i j a b : State), i.Nonempty → i.card = j.card → weight a = weight b → ∀ s : ℤ,
    ∀ᶠ N : ℕ in atTop, ∀ (α β : FockState N), α.val = a → β.val = b →
      (((1 - T 1) ^ order (weight i) (weight j)) *
        ((fieldMatrix N false i * fieldMatrix N true j) α β -
          (-1 : LaurentPolynomial ℤ)^(i.card*j.card) *
            ((fieldMatrix N true j * fieldMatrix N false i) α β))).coeff s =
        pairing i j * (if a = b then 1 else 0)

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.FermionExtract
section
/-! # Extracting the two shifted integer matrix products -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
namespace Fermion

open Finset Filter LaurentPolynomial

private theorem coeff_sign_mul (n : ℕ) (p : LaurentPolynomial ℤ) (w : ℤ) :
    (((-1 : LaurentPolynomial ℤ)^n) * p).coeff w = ((-1 : ℤ)^n) * p.coeff w := by
  rw [show (-1 : LaurentPolynomial ℤ)^n = C ((-1 : ℤ)^n) by simp,
    ← single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply]
  simp

private theorem coeff_supercomm {N : ℕ} (i j : State) (hi : i.Nonempty)
    (hij : i.card = j.card) (α β : FockState N) (hαβ : weight α.val = weight β.val)
    (s : ℤ) :
    (((1 - T 1) ^ order (weight i) (weight j)) *
        ((fieldMatrix N false i * fieldMatrix N true j) α β -
          (-1 : LaurentPolynomial ℤ)^(i.card*j.card) *
            ((fieldMatrix N true j * fieldMatrix N false i) α β))).coeff s =
      truncatedRhs i j α.val β.val s N := by
  rw [coeff_clear_pow_multiplier]
  apply sum_congr rfl
  intro a _
  congr 1
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_sign_mul, Matrix.mul_apply,
    AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  let L := order (weight i) (weight j)
  have hL := two_mul_order_add hi hij
  have hb : -1-(L : ℤ)-(s-a) = -s-1-L+a := by ring
  congr 1
  · trans ∑ k : FockState N, blockMode i (-s-1-L+a) α.val k.val *
      blockMode j (s-a) k.val β.val
    · apply sum_congr rfl
      intro k _
      rw [coeff_field_pair i j α k k β L (s-a) (by omega) hL, hb]
    · exact sum_coe_sort (range N).powerset (fun k ↦
        blockMode i (-s-1-L+a) α.val k * blockMode j (s-a) k β.val)
  · congr 1
    trans ∑ k : FockState N, blockMode j (s-a) α.val k.val *
      blockMode i (-s-1-L+a) k.val β.val
    · apply sum_congr rfl
      intro k _
      rw [mul_comm (fieldMatrix N true j α k),
        coeff_field_pair i j k β α k L (s-a) (by omega) hL, hb, mul_comm]
    · exact sum_coe_sort (range N).powerset (fun k ↦
        blockMode j (s-a) α.val k * blockMode i (-s-1-L+a) k β.val)

private theorem eventually_fits (a : State) : ∀ᶠ N : ℕ in atTop, a ∈ (range N).powerset := by
  filter_upwards [eventually_ge_atTop (weight a)] with N hN
  exact mem_powerset.mpr fun i hi ↦ mem_range.mpr ((mode_lt_weight hi).trans_le hN)

/-- The Laurent coefficient identity at equal weights implies the literal
two-mode coefficient identity at all weights. Different weights give zero
by homogeneity in each multiplication order. -/
theorem truncatedIdentity_of_laurent (h : LaurentCrossingIdentity) : TruncatedIdentity := by
  intro i j a b hi hij s
  change ∀ᶠ N : ℕ in atTop, pairing i j * (if a = b then 1 else 0) = truncatedRhs i j a b s N
  by_cases hab : weight a = weight b
  · filter_upwards [h i j a b hi hij hab s, eventually_fits a, eventually_fits b] with N hN ha hb
    let α : FockState N := ⟨a,ha⟩
    let β : FockState N := ⟨b,hb⟩
    exact (hN α β rfl rfl).symm.trans (coeff_supercomm i j hi hij α β hab s)
  · exact Eventually.of_forall fun N ↦ by
      rw [truncatedRhs_eq_zero_of_weight_ne hi hij hab]
      simp [show a ≠ b from fun he ↦ hab (congrArg weight he)]

end Fermion

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.Fermion.WickContractionReverse
section
/-! # Reverse Laurent expansion of a truncated contraction

For the reversed pair the first possible mode is `i`, and its translate by
`t` contributes at Laurent degree `-t-i-j-1`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion
open LaurentPolynomial

private theorem reverse_kernelNumerator (i j : ℕ) :
    -kernelNumerator j i = (-1) ^ (i + j + 1) * kernelNumerator i j := by
  have hsign : (-1 : ℤ)^i * (-1)^i = 1 := by rw [← mul_pow]; simp
  unfold kernelNumerator
  rw [add_comm j i, ← Nat.choose_symm_add (a := i) (b := j), pow_succ, pow_add]
  linear_combination ((-1 : ℤ)^j * ((i+j).choose i : ℤ)) * hsign

private theorem reverse_contraction_mode (i j t : ℕ) :
    -(annihilationCoeff (true,j) (i+t) * creationCoeff (false,i) (i+t)) =
      C (((-1) ^ (i+j+1) : ℤ) * kernelNumerator i j * forwardKernel (i+j+1) (t : ℤ)) *
        T (-(t : ℤ) - i - j - 1) := by
  have hd := differentiated_kernel (i+t) j i
  rw [Nat.cast_add, add_sub_cancel_left, add_comm j i] at hd
  simp only [annihilationCoeff, creationCoeff, fieldExponent, ite_true, Bool.false_eq_true, ite_false,
    T_zero, mul_one, Nat.cast_add]
  rw [mul_right_comm (C _) (T _) (C _), ← map_mul, ← neg_mul, ← map_neg, hd, ← neg_mul,
    reverse_kernelNumerator]
  congr 2
  ring

/-- The negative truncated contraction of a reversed field pair, as a Laurent
polynomial in the second variable. -/
theorem neg_contractionPolynomial_reverse (N i j : ℕ) :
    -contractionPolynomial N (true,j) (false,i) =
      ∑ t ∈ Finset.range (N-i),
        C (((-1)^(i+j+1) : ℤ) * kernelNumerator i j * forwardKernel (i+j+1) (t:ℤ)) *
          T (-(t:ℤ)-i-j-1) := by
  unfold contractionPolynomial
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ annihilationCoeff (true,j) r * creationCoeff (false,i) r),
    ← Finset.sum_neg_distrib]
  have hvanish (n : ℕ) (hn : n ≤ i) :
      ∑ r ∈ Finset.range n, -(annihilationCoeff (true,j) r * creationCoeff (false,i) r) = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    simp [creationCoeff, Nat.choose_eq_zero_of_lt ((Finset.mem_range.mp hr).trans_le hn)]
  rcases le_total N i with hN | hN
  · rw [hvanish N hN, Nat.sub_eq_zero_of_le hN]
    simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
    rw [Finset.sum_range_add, hvanish i le_rfl, zero_add, Nat.add_sub_cancel_left]
    exact Finset.sum_congr rfl fun t _ ↦ reverse_contraction_mode i j t

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
end
