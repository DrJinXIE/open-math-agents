-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0016
import OAI.Fused.B0020x0
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Finset.Card
import OAI.Fused.B0022
import OAI.Fused.B0017

-- SOURCE OAI.Computability.BorderVNP.ResidueFourierEntry
section
/-!
# Evaluating the matrix-entry interpolation summands

For the specific product in (10.3), a grid summand only evaluates the input chart
equations, monomials, and powers in a finite field. The extraction includes the
zero case when the requested exponent falls outside the shifted interval.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open ResidueBox
open scoped BigOperators Classical

variable {σ ι E K : Type*} [Fintype σ] [Fintype ι] [Field E] [Field K]

private def gridCharacter (x : Option σ → Kˣ) : Multiplicative (Exponent σ) →* K where
  toFun a := monomialValue x a.toAdd
  map_one' := by simp [monomialValue]
  map_mul' a b := by
    change (∏ i, (x i : K) ^ (a.toAdd i + b.toAdd i)) = _
    simp only [zpow_add₀ (Units.ne_zero _), Finset.prod_mul_distrib]
    rfl

private noncomputable def gridHom (φ : E →+* K) (x : Option σ → Kˣ) : Laurent σ E →+* K :=
  AddMonoidAlgebra.liftNCRingHom φ (gridCharacter x) fun _ _ => Commute.all _ _

private theorem gridHom_toLaurent (φ : E →+* K) (x : Option σ → Kˣ) :
    (gridHom φ x).comp toLaurent = MvPolynomial.eval₂Hom φ (fun i => (x i : K)) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [MvPolynomial.eval₂Hom_C]
    change gridHom φ x (AddMonoidAlgebra.mapDomain (polynomialExponents _) (.single 0 c)) = φ c
    simp [gridHom, gridCharacter, monomialValue]
  · intro k
    rw [MvPolynomial.eval₂Hom_X']
    change gridHom φ x (AddMonoidAlgebra.mapDomain (polynomialExponents _)
      (.single (Finsupp.single k 1) 1)) = (x k : K)
    simp only [AddMonoidAlgebra.mapDomain_single, gridHom, AddMonoidAlgebra.liftNCRingHom_single,
      map_one, one_mul, gridCharacter, MonoidHom.coe_mk, OneHom.coe_mk, monomialValue,
      polynomialExponents, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toAdd_ofAdd]
    rw [Finset.prod_eq_single k]
    · simp
    · intro j _ hj
      simp [Finsupp.single_eq_of_ne hj]
    · simp

/-- Evaluation of the source product by evaluating its chart factors separately. -/
theorem gridValue_source_product (φ : E →+* K) (x : Option σ → Kˣ) (q : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (e : Exponent σ) (b : E) :
    gridValue φ (AddMonoidAlgebra.single e b * equationProduct q g).coeff x =
      (φ b * monomialValue x e) * ∏ k, (MvPolynomial.eval₂ φ (fun i => (x i : K)) (g k)) ^
        (q - 1) := by
  change gridHom φ x (AddMonoidAlgebra.single e b * toLaurent (∏ k, g k ^ (q - 1))) = _
  rw [map_mul, ← RingHom.comp_apply, gridHom_toLaurent, map_prod]
  simp only [map_pow, gridHom, AddMonoidAlgebra.liftNCRingHom_single, gridCharacter,
    MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rfl

/-- Membership in the exact interval where the unextracted coefficient may be nonzero. -/
def inShiftedBox (e j : Exponent σ) (width : ℕ) : Prop :=
  ∀ i, e i ≤ j i ∧ j i ≤ e i + width

variable [Fintype K]

/-- The actual §10.2 coefficient reader. The tests use the identity as inverse Frobenius
when the extraction power is a power of the coefficient-field cardinality. -/
theorem entry_on_grid (φ : E →+* K) (q : ℕ) (hq : 0 < q) (g : ι → MvPolynomial (Option σ) E)
    (a b : E) (e μ k : Exponent σ)
    (hwidth : (q - 1) * ∑ t, (g t).totalDegree < Fintype.card Kˣ) :
    let j := sourceIndex q (k - μ)
    let width := (q - 1) * ∑ t, (g t).totalDegree
    φ ((rowPolynomial q hq g (RingHom.id E) a b e μ).coeff k) =
      if inShiftedBox e j width then
        φ a * (((Fintype.card Kˣ : K) ^ Fintype.card (Option σ))⁻¹ *
          ∑ x : Option σ → Kˣ, ((φ b * monomialValue x e) *
            ∏ t, (MvPolynomial.eval₂ φ (fun i => (x i : K)) (g t)) ^ (q - 1)) *
            monomialValue x (-j))
      else 0 := by
  classical
  dsimp only
  let V := AddMonoidAlgebra.single e b * equationProduct q g
  let j := sourceIndex q (k - μ)
  let w := (q - 1) * ∑ t, (g t).totalDegree
  have bounds (s : Exponent σ) (hs : s ∈ V.coeff.support) : inShiftedBox e s w := by
    obtain ⟨f, hf, h⟩ := before_extraction_bounds q g (.single e b) hs
    have : f = e := Finset.mem_singleton.mp (Finsupp.support_single_subset hf)
    rw [this] at h
    exact h
  rw [rowPolynomial_coeff, RingHom.id_apply, map_mul]
  change φ a * φ (V.coeff j) = if inShiftedBox e j w then _ else 0
  by_cases hj : inShiftedBox e j w
  · rw [ite_eq_left hj, coefficient_on_box φ V.coeff j e w hwidth hj bounds]
    simp_rw [V, gridValue_source_product]
    congr 2
    apply Finset.sum_congr (Finset.ext fun _ => by simp)
    intro x _
    rfl
  · have hzero : V.coeff j = 0 :=
      Finsupp.notMem_support_iff.mp fun h => hj (bounds j h)
    rw [ite_eq_right hj, hzero, map_zero, mul_zero]

/-- A single interpolation field inside the algebraic closure works for all translated boxes
of width at most the requested width. Its cardinality has a multiplicative upper bound. -/
theorem exists_interpolation_field (E : Type*) [Field E] [Fintype E] (width : ℕ) :
    ∃ K : IntermediateField E (AlgebraicClosure E), Finite K ∧
      width < Nat.card Kˣ ∧ Nat.card K ≤ Fintype.card E * (width + 1) := by
  obtain ⟨K, hfinite, hlarge, hsmall⟩ :=
    Branch.exists_gridExtension E (AlgebraicClosure E) (width + 1)
  refine ⟨K, hfinite, ?_, ?_⟩
  · rw [Nat.card_units]
    omega
  · simpa only [max_eq_left (Nat.le_add_left 1 width)] using hsmall

end ResidueFourier

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueFourierCount
section
/-!
# Binary counting of an interpolation entry

Section 10.2 sums over canonical encodings of field elements. Invalid encodings and
zero field elements are rejected. After a prime-field linear coordinate projection,
the final binary guess realizes a prime-field weight by that many accepting paths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open ResidueBox
open scoped BigOperators Classical

variable {ι σ E K : Type*} [Fintype ι] [Fintype σ] [Field E] [Field K] [Fintype K]

/-- The local field expression contributed by a valid tuple to the coefficient reader. -/
noncomputable def pathSummand (φ : E →+* K) (q : ℕ) (g : ι → MvPolynomial (Option σ) E)
    (a b : E) (e μ k : Exponent σ) (x : Option σ → Kˣ) : K :=
  let j := sourceIndex q (k - μ)
  if inShiftedBox e j ((q - 1) * ∑ t, (g t).totalDegree) then
    (φ a * ((Fintype.card Kˣ : K) ^ Fintype.card (Option σ))⁻¹) *
      ((φ b * monomialValue x e * ∏ t, MvPolynomial.eval₂ φ (fun i => (x i : K)) (g t) ^
        (q - 1)) * monomialValue x (-j))
  else 0

/-- The sum of the local field expressions is the embedded row coefficient. -/
theorem entry_eq_pathSum (φ : E →+* K) (q : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option σ) E) (a b : E) (e μ k : Exponent σ)
    (hwidth : (q - 1) * ∑ t, (g t).totalDegree < Fintype.card Kˣ) :
    φ ((rowPolynomial q hq g (RingHom.id E) a b e μ).coeff k) =
      ∑ x : Option σ → Kˣ, pathSummand φ q g a b e μ k x := by
  rw [entry_on_grid φ q hq g a b e μ k hwidth]
  by_cases h : inShiftedBox e (sourceIndex q (k - μ)) ((q - 1) * ∑ t, (g t).totalDegree)
  · simp only [pathSummand, h, ite_true, ← Finset.mul_sum, mul_assoc]
  · simp [pathSummand, h]

/-- A binary field word has just enough bits to represent all field elements. -/
abbrev FieldWord (K : Type*) [Fintype K] := Fin (2 ^ Nat.clog 2 (Fintype.card K))

/-- Decode a canonical field word. Out-of-range words decode to zero, which the
multiplicative-grid test rejects. -/
def decodeWord (enc : K ≃ Fin (Fintype.card K)) (w : FieldWord K) : K :=
  if h : w.val < Fintype.card K then enc.symm ⟨w.val, h⟩ else 0

private def encodeUnit (enc : K ≃ Fin (Fintype.card K)) (x : Kˣ) : FieldWord K :=
  (enc x.val).castLE (Nat.le_pow_clog (by decide) _)

private theorem decode_encode (enc : K ≃ Fin (Fintype.card K)) (x : Kˣ) :
    decodeWord enc (encodeUnit enc x) = x.val := by
  simp [decodeWord, encodeUnit]

private theorem encode_decode (enc : K ≃ Fin (Fintype.card K)) (w : FieldWord K)
    (h : decodeWord enc w ≠ 0) : encodeUnit enc (Units.mk0 _ h) = w := by
  have hlt : w.val < Fintype.card K := by
    by_contra hlt
    exact h (by simp [decodeWord, hlt])
  apply Fin.ext
  simp [encodeUnit, decodeWord, hlt]

private def encodeGrid (enc : K ≃ Fin (Fintype.card K)) : (ι → Kˣ) ↪ (ι → FieldWord K) where
  toFun x i := encodeUnit enc (x i)
  inj' := by
    intro x y he
    funext i
    apply Units.ext
    simpa only [decode_encode] using congrArg (decodeWord enc) (congrFun he i)

/-- Extend the grid summand by zero to all tuples of binary words. -/
def wordValue {R : Type*} [Zero R] (enc : K ≃ Fin (Fintype.card K))
    (f : (ι → Kˣ) → R) (w : ι → FieldWord K) : R :=
  let _ : DecidableEq K := enc.decidableEq
  let _ : Decidable (∀ i, decodeWord enc (w i) ≠ 0) := Fintype.decidableForallFintype
  if h : ∀ i, decodeWord enc (w i) ≠ 0 then f (fun i => Units.mk0 _ (h i)) else 0

/-- Rejection of invalid or zero entries leaves each multiplicative-grid tuple exactly once. -/
theorem sum_wordValue {R : Type*} [AddCommMonoid R] (enc : K ≃ Fin (Fintype.card K))
    (f : (ι → Kˣ) → R) :
    ∑ w : ι → FieldWord K, wordValue enc f w = ∑ x : ι → Kˣ, f x := by
  classical
  let c := encodeGrid (ι := ι) enc
  have henc (x : ι → Kˣ) : wordValue enc f (c x) = f x := by
    have h (i : ι) : decodeWord enc (c x i) ≠ 0 := by
      change decodeWord enc (encodeUnit enc (x i)) ≠ 0
      rw [decode_encode]
      exact (x i).ne_zero
    rw [wordValue, dite_eq_left h]
    congr 1
    funext i
    apply Units.ext
    exact decode_encode enc (x i)
  calc
    _ = ∑ w ∈ Finset.univ.map c, wordValue enc f w := by
      apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro w _ hw
      have hn : ¬∀ i, decodeWord enc (w i) ≠ 0 := by
        intro h
        apply hw
        refine Finset.mem_map.mpr ⟨fun i => Units.mk0 _ (h i), Finset.mem_univ _, ?_⟩
        funext i
        exact encode_decode enc (w i) (h i)
      simp [wordValue, hn]
    _ = _ := by simp only [Finset.sum_map, henc]

/-- The final word guess realizes an arbitrary prime-field element by Boolean outputs. -/
theorem count_prime_weight (p : ℕ) [Fact p.Prime] (v : ZMod p) :
    (∑ y : Fin (2 ^ Nat.clog 2 p), if y.val < v.val then (1 : ZMod p) else 0) = v := by
  rw [Finset.sum_boole, ← Fintype.card_subtype (fun y : Fin (2 ^ Nat.clog 2 p) => y.val < v.val),
    Fintype.card_fin_lt_of_le ((ZMod.val_lt v).le.trans (Nat.le_pow_clog (by decide) _)),
    ZMod.natCast_zmod_val]

omit [Fintype K] in
/-- Each base-field coordinate extends to a prime-field linear map on the grid field. -/
theorem exists_coordinate_extension (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) E] [Algebra (ZMod p) K] (φ : E →ₐ[ZMod p] K)
    (π : E →ₗ[ZMod p] ZMod p) :
    ∃ π' : K →ₗ[ZMod p] ZMod p, π'.comp φ.toLinearMap = π := by
  obtain ⟨r, hr⟩ := φ.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr φ.injective)
  refine ⟨π.comp r, ?_⟩
  rw [LinearMap.comp_assoc, hr, LinearMap.comp_id]

/-- The specified prime-field coordinate of (10.3) is the sum of the actual zero/one
outputs, using one binary word per field coordinate and one for the final threshold test. -/
theorem entry_binary_count (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) K]
    (φ : E →ₐ[ZMod p] K) (π : E →ₗ[ZMod p] ZMod p) (enc : K ≃ Fin (Fintype.card K)) :
    ∃ π' : K →ₗ[ZMod p] ZMod p, π'.comp φ.toLinearMap = π ∧
      ∀ (q : ℕ) (hq : 0 < q) (g : ι → MvPolynomial (Option σ) E)
        (a b : E) (e μ k : Exponent σ),
        (q - 1) * ∑ t, (g t).totalDegree < Fintype.card Kˣ →
        π ((rowPolynomial q hq g (RingHom.id E) a b e μ).coeff k) =
          ∑ w : Option σ → FieldWord K, ∑ y : Fin (2 ^ Nat.clog 2 p),
            if y.val < (wordValue enc (fun x => π' (pathSummand φ q g a b e μ k x)) w).val
            then 1 else 0 := by
  obtain ⟨π', hπ⟩ := exists_coordinate_extension p φ π
  refine ⟨π', hπ, ?_⟩
  intro q hq g a b e μ k hwidth
  simp_rw [count_prime_weight]
  rw [← hπ, LinearMap.comp_apply]
  change π' (φ.toRingHom _) = _
  rw [entry_eq_pathSum φ.toRingHom q hq g a b e μ k hwidth, map_sum]
  convert! (sum_wordValue enc (fun x => π' (pathSummand φ q g a b e μ k x))).symm using 1 <;>
    apply Finset.sum_congr (Finset.ext fun _ => by simp) <;> intros <;> rfl

end ResidueFourier

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResiduePackedGuess
section
/-!
# Power-basis limb encoding of the guessed interpolation points

A processor may guess one fixed-width binary word for each prime-field coordinate of
each grid point. It rejects out-of-range limbs and the all-zero field element. Thus
each tuple of units occurs exactly once in the sum, including when the prime is odd
and the word capacity strictly exceeds the characteristic.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open Module ResidueBox
open scoped BigOperators Classical

variable {p d w : ℕ} [Fact p.Prime] {K E ι σ : Type*} [Field K] [Algebra (ZMod p) K]

/-- A fixed-width word per basis coordinate of a grid field element. -/
abbrev LimbWords (d w : ℕ) := Fin d → Fin (2 ^ w)

/-- Decode the prime-field coordinates of a guessed element in the supplied basis. -/
noncomputable def unpackScalar (B : Basis (Fin d) (ZMod p) K) (a : LimbWords d w) : K :=
  B.equivFun.symm fun j => ((a j).val : ZMod p)

/-- A valid nonzero field word has all limbs in range and at least one nonzero limb. -/
def validLimbs (p : ℕ) (a : LimbWords d w) : Prop :=
  (∀ j, (a j).val < p) ∧ ∃ j, (a j).val ≠ 0

private noncomputable def packScalar (B : Basis (Fin d) (ZMod p) K) (hw : p ≤ 2 ^ w)
    (a : K) : LimbWords d w :=
  fun j => ⟨(B.equivFun a j).val, (ZMod.val_lt _).trans_le hw⟩

private theorem unpack_pack (B : Basis (Fin d) (ZMod p) K) (hw : p ≤ 2 ^ w) (a : K) :
    unpackScalar B (packScalar B hw a) = a := by
  apply B.equivFun.injective
  simp [unpackScalar, packScalar]

private theorem pack_unpack (B : Basis (Fin d) (ZMod p) K) (hw : p ≤ 2 ^ w)
    (a : LimbWords d w) (h : ∀ j, (a j).val < p) :
    packScalar B hw (unpackScalar B a) = a := by
  funext j
  apply Fin.ext
  simp only [packScalar, unpackScalar, LinearEquiv.apply_symm_apply]
  exact ZMod.val_natCast_of_lt (h j)

private theorem valid_pack (B : Basis (Fin d) (ZMod p) K) (hw : p ≤ 2 ^ w) (a : Kˣ) :
    validLimbs p (packScalar B hw a.val) := by
  refine ⟨fun j => ZMod.val_lt _, ?_⟩
  by_contra! h
  apply a.ne_zero
  apply B.equivFun.injective
  funext j
  have := h j
  change (B.equivFun a.val j).val = 0 at this
  simpa using ((ZMod.val_eq_zero _).mp this)

private theorem unpack_ne_zero (B : Basis (Fin d) (ZMod p) K) (a : LimbWords d w)
    (h : validLimbs p a) : unpackScalar B a ≠ 0 := by
  obtain ⟨j, hj⟩ := h.2
  intro hzero
  apply hj
  have e := congrFun (congrArg B.equivFun hzero) j
  simp only [unpackScalar, LinearEquiv.apply_symm_apply, map_zero, Pi.zero_apply] at e
  simpa [ZMod.val_natCast_of_lt (h.1 j)] using congrArg ZMod.val e

/-- Evaluate a grid-tuple function on packed words, returning zero on rejected encodings. -/
noncomputable def packedValue [Fintype ι] {R : Type*} [Zero R] (B : Basis (Fin d) (ZMod p) K)
    (f : (ι → Kˣ) → R) (a : ι → LimbWords d w) : R :=
  if h : ∀ i, validLimbs p (a i) then f (fun i => Units.mk0 _ (unpack_ne_zero B _ (h i))) else 0

/-- Summing over all packed word guesses is equivalent to summing over the multiplicative
grid. No bound or table indexed by the number of grid elements is involved. -/
theorem sum_packedValue [Fintype ι] [Fintype K] {R : Type*} [AddCommMonoid R]
    (B : Basis (Fin d) (ZMod p) K) (hw : p ≤ 2 ^ w) (f : (ι → Kˣ) → R) :
    ∑ a : ι → LimbWords d w, packedValue B f a = ∑ x : ι → Kˣ, f x := by
  let c : (ι → Kˣ) ↪ (ι → LimbWords d w) :=
    ⟨fun x i => packScalar B hw (x i), fun x y h => funext fun i => Units.ext <| by
      simpa only [unpack_pack] using congrArg (unpackScalar B) (congrFun h i)⟩
  have henc (x : ι → Kˣ) : packedValue B f (c x) = f x := by
    have h (i : ι) : validLimbs p (c x i) := valid_pack B hw (x i)
    rw [packedValue, dite_eq_left h]
    congr 1
    funext i
    apply Units.ext
    exact unpack_pack B hw (x i)
  calc
    _ = ∑ a ∈ Finset.univ.map c, packedValue B f a := by
      apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro a _ ha
      have hn : ¬∀ i, validLimbs p (a i) := by
        intro h
        apply ha
        refine Finset.mem_map.mpr ⟨fun i => Units.mk0 _ (unpack_ne_zero B _ (h i)), Finset.mem_univ _, ?_⟩
        funext i
        exact pack_unpack B hw (a i) (h i).1
      simp [packedValue, hn]
    _ = _ := by simp only [Finset.sum_map, henc]

/-- A concrete prime-field coordinate of a residue row is the count of successful
power-basis limb guesses and final threshold guesses. -/
theorem packed_entry_count [Fintype σ] [Fintype ι] [Field E] [Algebra (ZMod p) E] [Fintype K]
    (B : Basis (Fin d) (ZMod p) K) (hw : p ≤ 2 ^ w) (φ : E →ₐ[ZMod p] K)
    (π : E →ₗ[ZMod p] ZMod p) (π' : K →ₗ[ZMod p] ZMod p) (hπ : π'.comp φ.toLinearMap = π)
    (q : ℕ) (hq : 0 < q) (g : ι → MvPolynomial (Option σ) E)
    (a b : E) (e μ k : Exponent σ) (hwidth : (q - 1) * ∑ t, (g t).totalDegree < Fintype.card Kˣ) :
    π ((rowPolynomial q hq g (RingHom.id E) a b e μ).coeff k) =
      ∑ u : Option σ → LimbWords d w, ∑ y : Fin (2 ^ Nat.clog 2 p),
        if y.val < (packedValue B (fun x => π' (pathSummand φ q g a b e μ k x)) u).val then 1 else 0 := by
  simp_rw [count_prime_weight]
  have hm := entry_eq_pathSum φ.toRingHom q hq g a b e μ k hwidth
  rw [← hπ, LinearMap.comp_apply]
  change π' (φ.toRingHom _) = _
  rw [hm, map_sum]
  convert! (sum_packedValue B hw (fun x => π' (pathSummand φ q g a b e μ k x))).symm using 1 <;>
    apply Finset.sum_congr (Finset.ext fun _ => by simp) <;> intros <;> rfl

end ResidueFourier

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEntry
section
/-!
# One residue entry per expanded contraction assignment

The final private guess in §11 produces a zero/one path count in the prime
field, even when the gadget value belongs to a larger finite field. A single
choice of coordinate extensions works for all substituted pins, live pins,
gadget coefficients and parameter exponents.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open ResidueBox ResidueFourier ResiduePins Module
open scoped BigOperators Classical

variable {σ β ι E K : Type*} [Fintype σ] [Fintype β] [Fintype ι]
    [Field E] [Field K] [Fintype K] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) E] [Algebra (ZMod p) K]

/-- A parameter monomial carries no power of the distinguished curve coordinate `t`. -/
def parameterShift (μ : σ →₀ ℕ) : Exponent σ := Option.elim' 0 (fun i => (μ i : ℤ))

/-- Additive entry of the actual residue matrix at a chosen substituted row
and live column. Its parameter argument is the formal polynomial exponent. -/
noncomputable def entryWeight (B : Basis β (ZMod p) E) (H q : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option σ) E) (μ : σ →₀ ℕ) (i j : Index β σ H) : E →+ ZMod p where
  toFun a := weights B H q hq g (.id E) (parameterShift μ) a i j
  map_zero' := by simp
  map_add' a b := by simp

variable {p}

/-- Binary guesses for the interpolation grid and final prime-residue
threshold, with invalid grid words contributing zero. -/
abbrev EntryChoices (σ K : Type*) [Fintype K] (p : ℕ) :=
  (Option σ → FieldWord K) × Fin (2 ^ Nat.clog 2 p)

/-- The contribution on a single branch of the entry reader, before
reduction modulo the characteristic. -/
noncomputable def entryBranch (B : Basis β (ZMod p) E)
    (φ : E →ₐ[ZMod p] K) (enc : K ≃ Fin (Fintype.card K))
    (projection : β → K →ₗ[ZMod p] ZMod p) {H : ℕ} (q : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (a : E) (μ : σ →₀ ℕ)
    (i j : Index β σ H) (guess : EntryChoices σ K p) : ℤ :=
  let v := wordValue enc (fun x => projection j.1
    (pathSummand φ.toRingHom q g a (B i.1) i.2.val (parameterShift μ) j.2.val x)) guess.1
  if guess.2.val < v.val then 1 else 0

omit [Fintype β] in
/-- The projected residue matrix entry equals the reduction of the signed
sum of its private entry branches. The coordinate extensions are selected
once, before the program is supplied with the two pin indices. -/
theorem exists_entry_reader (B : Basis β (ZMod p) E) (φ : E →ₐ[ZMod p] K)
    (enc : K ≃ Fin (Fintype.card K)) :
    ∃ projection : β → K →ₗ[ZMod p] ZMod p,
      (∀ j, (projection j).comp φ.toLinearMap = B.coord j) ∧
      ∀ (H q : ℕ) (hq : 0 < q) (g : ι → MvPolynomial (Option σ) E)
        (_ : (q - 1) * ∑ t, (g t).totalDegree < Fintype.card Kˣ)
        (a : E) (μ : σ →₀ ℕ) (i j : Index β σ H),
        entryWeight p B H q hq g μ i j a =
          ((∑ guess, entryBranch B φ enc projection q g a μ i j guess : ℤ) : ZMod p) := by
  choose projection hproj hcount using fun j => entry_binary_count (ι := ι) (σ := σ) p φ (B.coord j) enc
  refine ⟨projection, hproj, ?_⟩
  intro H q hq g hwidth a μ i j
  change B.coord j.1 ((rowPolynomial q hq g _ a (B i.1) i.2.val (parameterShift μ)).coeff j.2.val) = _
  rw [hcount j.1 q hq g a (B i.1) i.2.val (parameterShift μ) j.2.val hwidth]
  rw [Fintype.sum_prod_type]
  push_cast
  simp only [entryBranch, Int.cast_ite, Int.cast_one, Int.cast_zero]
  rfl

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverChartBins
section
/-!
# Pulling finite configuration bins back through tile charts

Ties on seams are assigned exact representatives. The representatives may jump
there. Almost-everywhere continuity is sufficient for the finite-product Hecke
motion estimate on configuration bins, since the seams and the bin boundaries
have zero mass for the ideal law.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CoverFrameMixing

open MeasureTheory Set Finset Filter
open scoped Topology

/-- A point of continuity outside the preimage of the target frontier is
outside the frontier of the preimage. -/
theorem notMem_preimage_frontier {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {B : Set Y} {x : X} (hc : ContinuousAt f x) (hb : f x ∉ frontier B) :
    x ∉ frontier (f ⁻¹' B) := by
  have h : f x ∈ interior B ∪ interior Bᶜ := by
    rwa [← compl_frontier_eq_union_interior]
  rcases h with h | h
  · have hpre : f ⁻¹' B ∈ 𝓝 x := hc (mem_interior_iff_mem_nhds.mp h)
    exact disjoint_interior_frontier.notMem_of_mem_left (mem_interior_iff_mem_nhds.mpr hpre)
  · have hpre : (f ⁻¹' B)ᶜ ∈ 𝓝 x := hc (mem_interior_iff_mem_nhds.mp h)
    simpa [frontier_compl] using disjoint_interior_frontier.notMem_of_mem_left
      (mem_interior_iff_mem_nhds.mpr hpre)

/-- A bin of null frontier still has null frontier when pulled back through a
measure-preserving chart that is continuous off the seams. -/
theorem chart_frontier_null {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} (hp : MeasurePreserving f μ ν)
    (hc : ∀ᵐ x ∂μ, ContinuousAt f x) {B : Set Y} (hb : ν (frontier B) = 0) :
    μ (frontier (f ⁻¹' B)) = 0 := by
  have hn : μ (f ⁻¹' frontier B) = 0 :=
    (hp.measure_preimage isClosed_frontier.measurableSet.nullMeasurableSet).trans hb
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hc, measure_eq_zero_iff_ae_notMem.mp hn] with x h h'
  exact notMem_preimage_frontier h h'

end CoverFrameMixing

namespace Hecke

open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction

variable {G I : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Fintype I]
    (Γ : Subgroup G) (z : G) [Fintype (Cosets (intersection Γ z))]
    [MeasurableSpace (Cosets Γ)] [OpensMeasurableSpace (Cosets Γ)] [CompactSpace (Cosets Γ)]
    [SecondCountableTopology (Cosets Γ)] [TopologicalSpace.PseudoMetrizableSpace (Cosets Γ)]
    (μ : Measure (Cosets Γ)) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]

/-- The true finite word distribution approximates configuration-bin probabilities
uniformly in the product starting frame, with a different chart allowed for each
of the finitely many relative segment types. -/
theorem product_chart_bin_estimate {Y J T : Type*} [Finite J] [Finite T] [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (hμ : ∀ f : Cosets Γ →ᵇ ℝ, (∫ y, operator Γ z f y ∂μ) = ∫ y, f y ∂μ)
    (hd : Dense (Subgroup.closure ((Γ : Set G) ∪ {z}) : Set G))
    (chart : T → (I → Cosets Γ) → Y) (ν : T → Measure Y)
    (hp : ∀ t, MeasurePreserving (chart t) (Measure.pi (fun _ : I => μ)) (ν t))
    (hc : ∀ t, ∀ᵐ y ∂Measure.pi (fun _ : I => μ), ContinuousAt (chart t) y)
    (bin : T → J → Set Y) (hB : ∀ t j, MeasurableSet (bin t j))
    (hnull : ∀ t j, ν t (frontier (bin t j)) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t j (x : I → G),
      |(productLaw Γ z n x).toMeasure.real (chart t ⁻¹' bin t j) - (ν t).real (bin t j)| < ε := by
  rw [Filter.eventually_all]
  intro t
  have h := product_bin_estimate Γ z μ hμ hd (fun j => chart t ⁻¹' bin t j)
    (fun j => CoverFrameMixing.chart_frontier_null (hp t) (hc t) (hnull t j)) hε
  filter_upwards [h] with n hn j x
  have he := congrArg ENNReal.toReal ((hp t).measure_preimage (hB t j).nullMeasurableSet)
  change (Measure.pi (fun _ : I => μ)).real (chart t ⁻¹' bin t j) = (ν t).real (bin t j) at he
  rw [← he]
  exact hn j x

end Hecke

end BorderVNP
end Computability
end OAI
end
