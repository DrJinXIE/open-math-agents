-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Data.Finset.Fin
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Order.Hom.PowersetCard
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Tactic.Ring

-- SOURCE OAI.Computability.VPVNP.ShiftedPairing
section
/-!
# The integral pairing for shifted crossing

Appendix B of *VP and VNP differ over every field* gives the coefficient of the
full fermionic contraction as a signed binomial determinant. In each sector of
fixed particle number, Cauchy–Binet expresses this determinant as a Gram matrix
of Pascal minors. A nonzero minor can only lower the energy of the intermediate
index. This proves that the pairing on the entire energy cutoff is unimodular.

Its integral inverse acts on the first operator index in both crossing terms.
The two factorization index sets can have different sizes, and each gives a
flattening rank bound after specialization to an arbitrary field.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

section

open Set

variable {R I J K : Type*} [CommRing R] [LinearOrder I] [LinearOrder J] [LinearOrder K]

/-- Matrix of the size-`m` minors, with each index set in increasing order. -/
noncomputable def compound (m : ℕ) (A : Matrix I J R) :
    Matrix (powersetCard I m) (powersetCard J m) R :=
  fun s t ↦ (A.submatrix (powersetCard.ofFinEmbEquiv.symm s)
    (powersetCard.ofFinEmbEquiv.symm t)).det

/-- Transposition exchanges the two index sets of every minor. -/
theorem compound_transpose (m : ℕ) (A : Matrix I J R) :
    compound m A.transpose = (compound m A).transpose := by
  ext s t
  exact Matrix.det_transpose _

variable [Fintype I] [Fintype J] [Fintype K]

private theorem compound_eq_toMatrix (m : ℕ) (A : Matrix I J R) :
    compound m A = LinearMap.toMatrix ((Pi.basisFun R J).exteriorPower m)
      ((Pi.basisFun R I).exteriorPower m) (exteriorPower.map m A.mulVecLin) := by
  ext s t
  rw [LinearMap.toMatrix_apply, exteriorPower.basis_repr_apply, exteriorPower.basis_apply,
    exteriorPower.map_apply_ιMulti_family, exteriorPower.ιMulti_family,
    exteriorPower.ιMultiDual_apply_ιMulti]
  rw [← Matrix.det_transpose]
  apply congrArg Matrix.det
  ext i j
  simp [Module.Basis.coord_apply, Pi.basisFun_apply]

/-- Cauchy–Binet over an arbitrary commutative ring. -/
theorem compound_mul (m : ℕ) (A : Matrix I J R) (B : Matrix J K R) :
    compound m (A * B) = compound m A * compound m B := by
  rw [compound_eq_toMatrix, compound_eq_toMatrix, compound_eq_toMatrix, Matrix.mulVecLin_mul,
    exteriorPower.map_comp, LinearMap.toMatrix_comp _ ((Pi.basisFun R J).exteriorPower m)]

end

/-- If an integer Pascal minor is nonzero, each selected column index is at
most the corresponding selected row index. -/
theorem pascalMinor_support {m n : ℕ} (r c : Fin m → Fin n)
    (hr : StrictMono r) (hc : StrictMono c)
    (hdet : Matrix.det (Matrix.of fun i j => ((r i).val.choose (c j).val : ℤ)) ≠ 0) :
    ∀ k, c k ≤ r k := by
  classical
  intro k
  by_contra! hbad
  apply hdet
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  simp only [Matrix.of_apply]
  suffices ∃ i, σ i ≤ k ∧ k ≤ i by
    obtain ⟨i, hrow, hcol⟩ := this
    have hlt : r (σ i) < c i :=
      (hr.monotone hrow).trans_lt (hbad.trans_le (hc.monotone hcol))
    have hzero : ((r (σ i)).val.choose (c i).val : ℤ) = 0 := by
      simp [Nat.choose_eq_zero_of_lt hlt]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, smul_zero]
  by_contra! hall
  have maps : Set.MapsTo σ.symm (Finset.Iic k : Finset (Fin m)) (Finset.Iio k) := by
    intro j hj
    apply Finset.mem_Iio.mpr
    apply hall (σ.symm j)
    simpa using (Finset.mem_Iic.mp hj)
  have hcard := Finset.card_le_card_of_injOn σ.symm maps σ.symm.injective.injOn
  simp at hcard

/-- Every principal minor of the integer Pascal matrix has determinant one. -/
theorem pascalMinor_diagonal {m n : ℕ} (r : Fin m → Fin n) (hr : StrictMono r) :
    Matrix.det (Matrix.of fun i j => ((r i).val.choose (r j).val : ℤ)) = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp
  · intro i j hij
    have hij' : (r i).val < (r j).val := hr (show i < j from hij)
    simp [Nat.choose_eq_zero_of_lt hij']

open scoped BigOperators Matrix
open Set.powersetCard

/-- The matrix of binomial coefficients before taking exterior powers. -/
def pascalMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => (i.val.choose j.val : ℤ)

/-- The Gram matrix of Pascal's triangle gives the contraction kernel. -/
theorem pascalGram (n : ℕ) (i j : Fin n) :
    (pascalMatrix n * (pascalMatrix n)ᵀ) i j = ((i.val + j.val).choose i.val : ℤ) := by
  change ∑ k : Fin n, (i.val.choose k.val : ℤ) * (j.val.choose k.val : ℤ) = _
  norm_cast
  rw [Fin.sum_univ_eq_sum_range (fun k => i.val.choose k * j.val.choose k), add_comm i.val j.val,
    Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ = ∑ k ∈ Finset.range (i.val + 1), i.val.choose k * j.val.choose k := by
      refine (Finset.sum_subset (Finset.range_mono i.isLt) ?_).symm
      intro k _ hk
      rw [Nat.choose_eq_zero_of_lt (by simpa [Finset.mem_range] using hk), zero_mul]
    _ = _ := Finset.sum_congr rfl fun k hk => by
      rw [Nat.choose_symm (Finset.mem_range_succ_iff.mp hk), mul_comm]

/-- A sector of Fock states with fixed occupation number and bounded doubled energy. -/
def doubledSectorEnergy {n m : ℕ} (I : Set.powersetCard (Fin n) m) : ℕ :=
  ∑ k : Fin m, (2 * (ofFinEmbEquiv.symm I k).val + 1)

/-- Doubling removes all half-integral mode energies in a fixed occupation sector. -/
theorem doubledSectorEnergy_eq {n m : ℕ} (I : Set.powersetCard (Fin n) m) :
    doubledSectorEnergy I = 2 * ∑ k : Fin m, (ofFinEmbEquiv.symm I k).val + m := by
  simp [doubledSectorEnergy, Finset.sum_add_distrib, Finset.mul_sum]

/-- For a pair of equally large, nonempty blocks the pole degree `L = h + h' - 1`
is an integer. The numerator in its doubled-energy formula is exactly even. -/
theorem sectorPoleDegree_eq {n m : ℕ} (I J : Set.powersetCard (Fin n) (m + 1)) :
    2 * ((doubledSectorEnergy I + doubledSectorEnergy J) / 2 - 1) + 2 =
      doubledSectorEnergy I + doubledSectorEnergy J := by
  rw [doubledSectorEnergy_eq, doubledSectorEnergy_eq]
  omega

/-- The states with exactly `m` occupied modes among the first `n` and doubled energy at most
`bound`. -/
abbrev EnergySector (n m bound : ℕ) :=
  {I : Set.powersetCard (Fin n) m // doubledSectorEnergy I ≤ bound}

private theorem sectorEnergy_le {n m : ℕ} {I J : Set.powersetCard (Fin n) m}
    (h : ∀ k, ofFinEmbEquiv.symm J k ≤ ofFinEmbEquiv.symm I k) :
    doubledSectorEnergy J ≤ doubledSectorEnergy I :=
  Finset.sum_le_sum fun k _ => by
    have hh : (ofFinEmbEquiv.symm J k).val ≤ (ofFinEmbEquiv.symm I k).val := h k
    omega

private theorem sectorEnergy_lt {n m : ℕ} {I J : Set.powersetCard (Fin n) m}
    (hne : J ≠ I) (h : ∀ k, ofFinEmbEquiv.symm J k ≤ ofFinEmbEquiv.symm I k) :
    doubledSectorEnergy J < doubledSectorEnergy I := by
  obtain ⟨k, hk⟩ : ∃ k, ofFinEmbEquiv.symm J k < ofFinEmbEquiv.symm I k := by
    by_contra! hall
    apply hne
    apply ofFinEmbEquiv.symm.injective
    ext k
    exact le_antisymm (h k) (hall k)
  apply Finset.sum_lt_sum
  · intro k _
    have hh : (ofFinEmbEquiv.symm J k).val ≤ (ofFinEmbEquiv.symm I k).val := h k
    omega
  · refine ⟨k, Finset.mem_univ _, ?_⟩
    change (ofFinEmbEquiv.symm J k).val < (ofFinEmbEquiv.symm I k).val at hk
    omega

/-- Pascal minors on the energy downset of a fixed occupation number. -/
noncomputable def sectorPascal (n m bound : ℕ) :
    Matrix (EnergySector n m bound) (EnergySector n m bound) ℤ :=
  (compound m (pascalMatrix n)).submatrix Subtype.val Subtype.val

private theorem pascalSupport {n m : ℕ} {I J : Set.powersetCard (Fin n) m}
    (h : compound m (pascalMatrix n) I J ≠ 0) :
    ∀ k, ofFinEmbEquiv.symm J k ≤ ofFinEmbEquiv.symm I k :=
  pascalMinor_support _ _ (ofFinEmbEquiv.symm I).strictMono (ofFinEmbEquiv.symm J).strictMono h

/-- No intermediate index outside the energy cutoff contributes to Cauchy–Binet. -/
theorem sectorPascal_gram (n m bound : ℕ) :
    (compound m (pascalMatrix n * (pascalMatrix n)ᵀ)).submatrix
        (fun I : EnergySector n m bound => I.val) Subtype.val =
      sectorPascal n m bound * (sectorPascal n m bound)ᵀ := by
  classical
  rw [compound_mul, compound_transpose]
  ext I J
  simp only [sectorPascal, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
  let good := fun K : Set.powersetCard (Fin n) m => doubledSectorEnergy K ≤ bound
  rw [← Fintype.sum_subtype_add_sum_subtype good]
  suffices ∑ K : {K // ¬good K},
      compound m (pascalMatrix n) I.val K.val * compound m (pascalMatrix n) J.val K.val = 0 by
    rw [this, add_zero]
  apply Finset.sum_eq_zero
  intro K _
  have hzero : compound m (pascalMatrix n) I.val K.val = 0 := by
    by_contra hn
    exact K.property ((sectorEnergy_le (pascalSupport hn)).trans I.property)
  rw [hzero, zero_mul]

/-- The restricted matrix of Pascal minors has determinant one, including ties in energy. -/
theorem sectorPascal_det (n m bound : ℕ) : (sectorPascal n m bound).det = 1 := by
  classical
  let grade : EnergySector n m bound → ℕᵒᵈ := fun I => doubledSectorEnergy I.val
  have htri : (sectorPascal n m bound).BlockTriangular grade := by
    intro I J hlt
    by_contra hn
    exact (not_lt_of_ge (sectorEnergy_le (pascalSupport hn))) hlt
  have hblocks (k : ℕᵒᵈ) : (sectorPascal n m bound).toSquareBlock grade k = 1 := by
    ext I J
    rw [Matrix.one_apply]
    split_ifs with hIJ
    · subst J
      exact pascalMinor_diagonal _ (ofFinEmbEquiv.symm I.val.val).strictMono
    · by_contra hn
      have hne : J.val.val ≠ I.val.val :=
        fun heq => hIJ (Subtype.ext (Subtype.ext heq.symm))
      have hlt := sectorEnergy_lt hne (pascalSupport hn)
      have heq : doubledSectorEnergy I.val.val = doubledSectorEnergy J.val.val :=
        I.property.trans J.property.symm
      omega
  simp [htri.det, hblocks]

/-- The sign of a full matching in the order of the fermionic fields of Appendix B. -/
def crossingRowSign {n m : ℕ} (I : Set.powersetCard (Fin n) m) : ℤ :=
  (-1) ^ (m.choose 2 + ∑ k : Fin m, (ofFinEmbEquiv.symm I k).val)

/-- The signed determinant of the full-contraction coefficients in equation (B.1),
restricted to an energy sector. -/
noncomputable def sectorPairing (n m bound : ℕ) :
    Matrix (EnergySector n m bound) (EnergySector n m bound) ℤ :=
  fun I J => crossingRowSign I.val *
    (compound m (fun i j : Fin n => ((i.val + j.val).choose i.val : ℤ))) I.val J.val

/-- Equation (B.1)'s integral pairing in each fixed-cardinality sector is unimodular. -/
theorem sectorPairing_isUnit (n m bound : ℕ) : IsUnit (sectorPairing n m bound) := by
  classical
  have hgram : (fun i j : Fin n => ((i.val + j.val).choose i.val : ℤ)) =
      pascalMatrix n * (pascalMatrix n)ᵀ := by
    ext i j
    exact (pascalGram n i j).symm
  have hfactor : sectorPairing n m bound =
      Matrix.diagonal (fun I : EnergySector n m bound => crossingRowSign I.val) *
        (sectorPascal n m bound * (sectorPascal n m bound)ᵀ) := by
    rw [← sectorPascal_gram]
    ext I J
    rw [Matrix.diagonal_mul]
    simp only [sectorPairing, hgram, Matrix.submatrix_apply]
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [hfactor, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, sectorPascal_det,
    Matrix.det_diagonal, one_mul, mul_one]
  exact IsUnit.prod_univ_iff.mpr fun I => isUnit_one.neg.pow _

/-- The pairing on all nonempty states uses the positive particle-number sectors as blocks. -/
noncomputable def crossingPairing (n bound : ℕ) :
    Matrix (Σ m : Fin n, EnergySector n (m.val + 1) bound)
      (Σ m : Fin n, EnergySector n (m.val + 1) bound) ℤ :=
  Matrix.blockDiagonal' fun m => sectorPairing n (m.val + 1) bound

/-- The simultaneous pairing on every nonempty state under the energy cutoff has
an integral inverse. -/
theorem crossingPairing_isUnit (n bound : ℕ) : IsUnit (crossingPairing n bound) :=
  (Pi.isUnit_iff.mpr fun m : Fin n => sectorPairing_isUnit n (m.val + 1) bound).map
    (Matrix.blockDiagonal'RingHom (fun m : Fin n => EnergySector n (m.val + 1) bound) ℤ)

/-- Enumerating the modes in increasing order preserves the total doubled energy. -/
theorem doubledSectorEnergy_eq_sum {n m : ℕ} (I : Set.powersetCard (Fin n) m) :
    doubledSectorEnergy I = ∑ i ∈ I.val, (2 * i.val + 1) := by
  have hc : I.val.card = m := I.prop
  calc
    doubledSectorEnergy I =
        ∑ i ∈ Finset.univ.map (I.val.orderEmbOfFin hc).toEmbedding, (2 * i.val + 1) := by
      rw [Finset.sum_map]
      rfl
    _ = _ := by rw [Finset.map_orderEmbOfFin_univ I.val hc]

/-- A nonvacuum fermionic state in the energy ball of doubled radius `B`. -/
abbrev BoundedState (B : ℕ) :=
  {S : Finset ℕ // S.Nonempty ∧ ∑ i ∈ S, (2 * i + 1) ≤ B}

private def sectorState {B : ℕ} (s : Σ m : Fin B, EnergySector B (m.val + 1) B) :
    BoundedState B := by
  rcases s with ⟨m, I, hI⟩
  refine ⟨I.val.map Fin.valEmbedding, Finset.card_pos.mp ?_, ?_⟩
  · rw [Finset.card_map, I.prop]
    omega
  · rw [Finset.sum_map]
    exact (doubledSectorEnergy_eq_sum I ▸ hI)

private theorem sectorState_injective (B : ℕ) : Function.Injective (@sectorState B) := by
  rintro ⟨m, I, hI⟩ ⟨k, J, hJ⟩ h
  have hval : I.val = J.val := Finset.map_injective Fin.valEmbedding (congrArg Subtype.val h)
  have hmk : m = k := Fin.ext (by simpa [I.prop, J.prop] using congrArg Finset.card hval)
  subst k
  have hIJ : I = J := Subtype.ext hval
  subst J
  rfl

private theorem sectorState_surjective (B : ℕ) : Function.Surjective (@sectorState B) := by
  rintro ⟨S, hS, hEnergy⟩
  have hmode (i : ℕ) (hi : i ∈ S) : i < B := by
    have hle := Finset.single_le_sum (f := fun j => 2 * j + 1) (fun _ _ => Nat.zero_le _) hi
    omega
  have hpos : 0 < S.card := Finset.card_pos.mpr hS
  have hcard : S.card ≤ B := by
    simpa using (Finset.card_le_univ (S.attachFin hmode))
  let m : Fin B := ⟨S.card - 1, by omega⟩
  let I : Set.powersetCard (Fin B) (m.val + 1) := ⟨S.attachFin hmode, by
    change (S.attachFin hmode).card = S.card - 1 + 1
    rw [Finset.card_attachFin]
    omega⟩
  have hI : doubledSectorEnergy I ≤ B := by
    rw [doubledSectorEnergy_eq_sum]
    change ∑ i ∈ S.attachFin hmode, (2 * i.val + 1) ≤ B
    have h := Finset.sum_map (S.attachFin hmode) Fin.valEmbedding (fun i : ℕ => 2 * i + 1)
    rw [Finset.map_valEmbedding_attachFin] at h
    exact h ▸ hEnergy
  exact ⟨⟨m, I, hI⟩, Subtype.ext (Finset.map_valEmbedding_attachFin hmode)⟩

/-- Decompose the energy-bounded nonvacuum states into blocks by occupation number. -/
noncomputable def boundedStateEquivSectors (B : ℕ) :
    BoundedState B ≃ (Σ m : Fin B, EnergySector B (m.val + 1) B) :=
  (Equiv.ofBijective sectorState ⟨sectorState_injective B, sectorState_surjective B⟩).symm

@[simp]
theorem boundedStateEquivSectors_symm_val {B : ℕ}
    (s : Σ m : Fin B, EnergySector B (m.val + 1) B) :
    ((boundedStateEquivSectors B).symm s).val = s.2.val.val.map Fin.valEmbedding := by
  cases s with | mk m I => cases I; rfl

theorem boundedStateEquivSectors_modes {B : ℕ} (S : BoundedState B) :
    ((boundedStateEquivSectors B S).2.val.val.map Fin.valEmbedding) = S.val := by
  rw [← boundedStateEquivSectors_symm_val, Equiv.symm_apply_apply]

theorem boundedStateEquivSectors_card {B : ℕ} (S : BoundedState B) :
    (boundedStateEquivSectors B S).1.val + 1 = S.val.card := by
  rw [← boundedStateEquivSectors_modes S, Finset.card_map]
  exact (boundedStateEquivSectors B S).2.val.prop.symm

noncomputable instance (B : ℕ) : Fintype (BoundedState B) :=
  Fintype.ofEquiv _ (boundedStateEquivSectors B).symm

/-- The full integral pairing on the nonempty finite subsets of natural modes of
doubled energy at most `B`. -/
noncomputable def boundedStatePairing (B : ℕ) : Matrix (BoundedState B) (BoundedState B) ℤ :=
  Matrix.reindexRingEquiv ℤ (boundedStateEquivSectors B).symm (crossingPairing B B)

/-- An integral inverse exists for every energy cutoff in the infinite-mode indexing. -/
theorem boundedStatePairing_isUnit (B : ℕ) : IsUnit (boundedStatePairing B) :=
  (crossingPairing_isUnit B B).map (Matrix.reindexRingEquiv ℤ (boundedStateEquivSectors B).symm)

private theorem sectorNaturalModes {B m : ℕ} (I : EnergySector B m B) {S : Finset ℕ}
    (hS : I.val.val.map Fin.valEmbedding = S) (hc : S.card = m) :
    (fun k : Fin m => (ofFinEmbEquiv.symm I.val k).val) = S.orderEmbOfFin hc := by
  refine Finset.orderEmbOfFin_unique hc (fun k => ?_) ?_
  · rw [← hS]
    apply Finset.mem_map.mpr
    refine ⟨ofFinEmbEquiv.symm I.val k, ?_, rfl⟩
    exact (mem_range_ofFinEmbEquiv_symm_iff_mem _ _).mp ⟨k, rfl⟩
  · exact fun a b hab => (ofFinEmbEquiv.symm I.val).strictMono hab

/-- On states with different occupation numbers the full-contraction pairing vanishes. -/
theorem boundedStatePairing_eq_zero_of_card_ne {B : ℕ} (S T : BoundedState B)
    (h : S.val.card ≠ T.val.card) : boundedStatePairing B S T = 0 := by
  have hne : (boundedStateEquivSectors B S).1 ≠ (boundedStateEquivSectors B T).1 := by
    intro heq
    exact h (by rw [← boundedStateEquivSectors_card S, ← boundedStateEquivSectors_card T, heq])
  change crossingPairing B B (boundedStateEquivSectors B S) (boundedStateEquivSectors B T) = 0
  exact Matrix.blockDiagonal'_apply_ne _ _ _ hne

/-- In the natural-mode indexing, the integral pairing is the signed determinant
of the binomial contraction kernel, in increasing order on both lists. -/
theorem boundedStatePairing_eq_det {B m : ℕ} (S T : BoundedState B)
    (hS : S.val.card = m) (hT : T.val.card = m) :
    boundedStatePairing B S T =
      (-1 : ℤ) ^ (m.choose 2 + ∑ i : Fin m, S.val.orderEmbOfFin hS i) *
        Matrix.det (Matrix.of fun i j : Fin m =>
          ((S.val.orderEmbOfFin hS i + T.val.orderEmbOfFin hT j).choose
            (S.val.orderEmbOfFin hS i) : ℤ)) := by
  have hSM := boundedStateEquivSectors_modes S
  have hTM := boundedStateEquivSectors_modes T
  have hSC := (boundedStateEquivSectors_card S).trans hS
  have hTC := (boundedStateEquivSectors_card T).trans hT
  change crossingPairing B B (boundedStateEquivSectors B S) (boundedStateEquivSectors B T) = _
  generalize (boundedStateEquivSectors B S) = u at *
  generalize (boundedStateEquivSectors B T) = v at *
  obtain ⟨a, I⟩ := u
  obtain ⟨b, J⟩ := v
  have hab : a = b := Fin.ext (by simpa using hSC.trans hTC.symm)
  subst b
  change a.val + 1 = m at hSC
  cases hSC
  have hr := sectorNaturalModes I hSM hS
  have hc := sectorNaturalModes J hTM hT
  rw [crossingPairing, Matrix.blockDiagonal'_apply_eq]
  change (-1 : ℤ) ^ ((a.val + 1).choose 2 + ∑ i : Fin (a.val + 1),
      (ofFinEmbEquiv.symm I.val i).val) *
        Matrix.det (Matrix.of fun i j : Fin (a.val + 1) =>
          (((ofFinEmbEquiv.symm I.val i).val + (ofFinEmbEquiv.symm J.val j).val).choose
            (ofFinEmbEquiv.symm I.val i).val : ℤ)) = _
  simp_rw [← hr, ← hc]

private theorem mixFactors {I K : Type*} [Fintype I] [Fintype K]
    (w : I → ℤ) (f : K → I → ℤ) (g : K → ℤ) :
    ∑ k, (∑ i, w i * f k i) * g k = ∑ i, w i * ∑ k, f k i * g k := by
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Apply the inverse of the integral pairing on the first index in both crossing
families. This preserves the original two index sets of factors. -/
theorem normalizeCrossing {X Y K L : Type*}
    [Fintype X] [DecidableEq X] [DecidableEq Y] [Fintype K] [Fintype L]
    (a b : K → X → Y → ℤ) (c d : L → X → Y → ℤ)
    (G : Matrix X X ℤ) (hG : IsUnit G)
    (h : ∀ i j α β, ∑ k, a k i α * b k j β + ∑ l, c l i β * d l j α
      = G i j * (if α = β then 1 else 0)) :
    ∃ (a' : K → X → Y → ℤ) (c' : L → X → Y → ℤ),
      ∀ i j α β, ∑ k, a' k i α * b k j β + ∑ l, c' l i β * d l j α
        = (if i = j then 1 else 0) * (if α = β then 1 else 0) := by
  obtain ⟨u, rfl⟩ := hG
  let H : Matrix X X ℤ := ↑u⁻¹
  refine ⟨fun k i α => ∑ t, H i t * a k t α, fun l i β => ∑ t, H i t * c l t β, ?_⟩
  intro i j α β
  rw [mixFactors (H i) (fun k t => a k t α) (fun k => b k j β),
      mixFactors (H i) (fun l t => c l t β) (fun l => d l j α)]
  simp_rw [← Finset.sum_add_distrib, ← mul_add, h, ← mul_assoc, ← Finset.sum_mul]
  have hHG : H * (u : Matrix X X ℤ) = 1 := Units.inv_mul u
  exact congrArg (fun v : ℤ => v * (if α = β then 1 else 0))
    (by simpa only [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hHG i) j)

/-- Integral coefficients of a tensor flattened on one crossing cut. -/
def crossingMatrix {X Y K : Type*} [Fintype K] (a b : K → X → Y → ℤ) :
    Matrix (X × Y) (X × Y) ℤ :=
  Matrix.of fun i j => ∑ k, a k i.1 i.2 * b k j.1 j.2

/-- Reducing the chosen integral flattening to any field preserves its bound
by the number of intermediate coordinates, including in characteristic two. -/
theorem crossingMatrix_rank_cast {X Y K : Type*} [Fintype X] [Fintype Y] [Fintype K]
    (a b : K → X → Y → ℤ) (F : Type*) [Field F] :
    ((crossingMatrix a b).map (Int.castRingHom F)).rank ≤ Fintype.card K := by
  let A : Matrix (X × Y) K F := Matrix.of fun i k => (a k i.1 i.2 : F)
  let B : Matrix K (X × Y) F := Matrix.of fun k j => (b k j.1 j.2 : F)
  have h : (crossingMatrix a b).map (Int.castRingHom F) = A * B := by
    ext i j
    simp [crossingMatrix, A, B, Matrix.mul_apply]
  exact h ▸ (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width

/-- Both flattenings and their two different bounds specialize simultaneously.
The swapped second coordinates display the opposite cut of the second summand. -/
theorem crossingRanks_overField {X Y K L : Type*} [Fintype X] [Fintype Y]
    [Fintype K] [Fintype L] [DecidableEq X] [DecidableEq Y]
    (a b : K → X → Y → ℤ) (c d : L → X → Y → ℤ)
    (h : ∀ i j α β, ∑ k, a k i α * b k j β + ∑ l, c l i β * d l j α
      = (if i = j then 1 else 0) * (if α = β then 1 else 0)) (F : Type*) [Field F] :
    let P := (crossingMatrix a b).map (Int.castRingHom F)
    let Q := (crossingMatrix c d).map (Int.castRingHom F)
    (∀ i j α β, P (i, α) (j, β) + Q (i, β) (j, α) =
      (if i = j then 1 else 0) * (if α = β then 1 else 0)) ∧
      P.rank ≤ Fintype.card K ∧ Q.rank ≤ Fintype.card L := by
  refine ⟨?_, crossingMatrix_rank_cast a b F, crossingMatrix_rank_cast c d F⟩
  intro i j α β
  simpa only [crossingMatrix, Matrix.map_apply, Matrix.of_apply, map_add, map_mul,
    apply_ite (Int.castRingHom F), map_one, map_zero] using
    congrArg (Int.castRingHom F) (h i j α β)

end Crossing

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RankMinors
section
/-!
# Support of maximal minors

Appendix D.2 of *VP and VNP differ over every field* uses the fact that the
nonzero minors of order equal to the rank have independently chosen row and
column bases. All minors of larger order vanish.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RankQuery

open Set
open Set.powersetCard
open VPVNP.Crossing

variable {K : Type*} [Field K] {n m q : ℕ}

private theorem det_submatrix_ne_zero_iff (M : Matrix (Fin n) (Fin m) K)
    (hq : M.rank = q) (rows : Fin q → Fin n) (cols : Fin q → Fin m) :
    (M.submatrix rows cols).det ≠ 0 ↔
      LinearIndependent K (M.row ∘ rows) ∧ LinearIndependent K (M.col ∘ cols) := by
  let restrict := LinearMap.funLeft K K cols
  constructor
  · intro h
    exact ⟨LinearIndependent.of_comp restrict (Matrix.linearIndependent_rows_of_det_ne_zero h),
      LinearIndependent.of_comp (LinearMap.funLeft K K rows)
        (Matrix.linearIndependent_cols_of_det_ne_zero h)⟩
  · rintro ⟨hrows, hcols⟩
    -- The selected rows span the whole row space before restriction to the columns.
    have hspan : Submodule.span K (range (M.row ∘ rows)) = Submodule.span K (range M.row) := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact Submodule.span_mono (range_comp_subset_range ..)
      · rw [← M.rank_eq_finrank_span_row, hq]
        simpa [Set.finrank] using (linearIndependent_iff_card_eq_finrank_span.mp hrows).symm
    -- Restricting both equal spaces to the selected columns preserves equality.
    have hrank : (M.submatrix rows cols).rank = (M.submatrix id cols).rank := by
      rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
      have hs := congrArg (Submodule.map restrict) hspan
      rw [Submodule.map_span, Submodule.map_span, ← range_comp, ← range_comp] at hs
      exact congrArg (fun S : Submodule K (Fin q → K) => Module.finrank K S) hs
    have hfull : (M.submatrix rows cols).rank = Fintype.card (Fin q) := by
      rw [hrank, Matrix.rank_eq_finrank_span_cols]
      exact (linearIndependent_iff_card_eq_finrank_span.mp hcols).symm
    have h : LinearIndependent K (M.submatrix rows cols).row := by
      apply linearIndependent_iff_card_eq_finrank_span.mpr
      exact hfull.symm.trans (Matrix.rank_eq_finrank_span_row _)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp h)).ne_zero

/-- At the rank of the matrix, the nonzero minors are precisely the pairs of
independent row and column selections. -/
theorem compound_ne_zero_iff (M : Matrix (Fin n) (Fin m) K) (hq : M.rank = q)
    (I : powersetCard (Fin n) q) (J : powersetCard (Fin m) q) :
    compound q M I J ≠ 0 ↔
      LinearIndependent K (fun i : I.val => M.row i.val) ∧
      LinearIndependent K (fun j : J.val => M.col j.val) := by
  rw [compound, det_submatrix_ne_zero_iff M hq]
  apply and_congr
  · exact linearIndependent_equiv (R := K) (f := fun i : I.val => M.row i.val)
      (orderIsoOfFin I).toEquiv
  · exact linearIndependent_equiv (R := K) (f := fun j : J.val => M.col j.val)
      (orderIsoOfFin J).toEquiv

/-- Every minor of order strictly greater than the matrix rank vanishes. -/
theorem compound_eq_zero_of_rank_lt (M : Matrix (Fin n) (Fin m) K) (hq : M.rank < q)
    (I : powersetCard (Fin n) q) (J : powersetCard (Fin m) q) : compound q M I J = 0 := by
  by_contra h
  let rows := ofFinEmbEquiv.symm I
  let cols := ofFinEmbEquiv.symm J
  have hrank : (M.submatrix rows cols).rank = Fintype.card (Fin q) :=
    (Matrix.linearIndependent_rows_of_det_ne_zero
    (show (M.submatrix rows cols).det ≠ 0 from h)).rank_matrix
  have hle := M.rank_submatrix_le rows cols
  rw [hrank, Fintype.card_fin] at hle
  exact hq.not_ge hle

end RankQuery

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ShiftedFactorization
section
/-!
# The two energy cutoffs in the shifted crossing

Appendix B of *VP and VNP differ over every field* extracts `[z^(-s-1) w^s]`
from a product of two normally ordered fermionic fields times `(z-w)^L`.
On the exterior basis of occupation states in the first `N` modes, the two orders
of the product give different finite matrix factorizations over the integers.
All energy variables are doubled to keep track of the half-integral mode energies.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open scoped BigOperators

variable {N : ℕ}

/-- An exterior basis state specified by the occupied modes among the first `N` modes. -/
abbrev Occupation (N : ℕ) := Finset (Fin N)

/-- Twice the energy of an occupation state, obtained by summing `2 * r + 1` over its occupied
modes. -/
def doubledEnergy (input : Occupation N) : ℤ := ∑ r ∈ input, (2 * (r.val : ℤ) + 1)

/-- One creation or annihilation term in a divided derivative of a fermionic field on the first
`N` modes. -/
structure FieldTerm (N : ℕ) where
  /-- The mode whose occupation is changed by this field term. -/
  mode : Fin N
  /-- Selects creation when true and annihilation when false. -/
  create : Bool
  /-- The order of the divided derivative applied to this field term. -/
  derivative : ℕ

namespace FieldTerm

/-- Laurent exponent after the divided derivative. -/
def exponent (f : FieldTerm N) : ℤ :=
  (if f.create then (f.mode.val : ℤ) else -f.mode.val - 1) - f.derivative

/-- The doubled source weight `2 * derivative + 1` contributed by this field term. -/
def weight (f : FieldTerm N) : ℤ := 2 * (f.derivative : ℤ) + 1

/-- The integer coefficient of the divided derivative on the chosen mode, including the sign
from differentiating an annihilation term. -/
def derivativeCoefficient (f : FieldTerm N) : ℤ :=
  if f.create then f.mode.val.choose f.derivative else
    (-1) ^ f.derivative * ((f.mode.val + f.derivative).choose f.derivative : ℤ)

/-- The signed exterior creation or deletion, with the divided derivative coefficient. -/
def matrix (f : FieldTerm N) : Matrix (Occupation N) (Occupation N) ℤ := fun out input =>
  let scalar := f.derivativeCoefficient *
    (-1 : ℤ)^((input.filter (· < f.mode)).card)
  if f.create then
    if f.mode ∉ input ∧ out = insert f.mode input then scalar else 0
  else
    if f.mode ∈ input ∧ out = input.erase f.mode then scalar else 0

end FieldTerm

private def Shifted (A : Matrix (Occupation N) (Occupation N) ℤ) (t : ℤ) : Prop :=
  ∀ out input, A out input ≠ 0 → doubledEnergy out = doubledEnergy input + t

private theorem shifted_term (f : FieldTerm N) : Shifted f.matrix (2*f.exponent+f.weight) := by
  intro out input hn
  cases hc : f.create with
  | false =>
    have h : f.mode ∈ input ∧ out = input.erase f.mode := by
      by_contra h
      exact hn (by simp [FieldTerm.matrix, hc, h])
    obtain ⟨hm, rfl⟩ := h
    have he := Finset.sum_erase_add input (fun r : Fin N => 2 * (r.val : ℤ) + 1) hm
    simp [doubledEnergy, FieldTerm.exponent, FieldTerm.weight, hc]
    omega
  | true =>
    have h : f.mode ∉ input ∧ out = insert f.mode input := by
      by_contra h
      exact hn (by simp [FieldTerm.matrix, hc, h])
    obtain ⟨hm, rfl⟩ := h
    simp [doubledEnergy, FieldTerm.exponent, FieldTerm.weight, hc, Finset.sum_insert hm]
    omega

private theorem shifted_mul {A B : Matrix (Occupation N) (Occupation N) ℤ} {r s : ℤ}
    (ha : Shifted A r) (hb : Shifted B s) : Shifted (A * B) (r+s) := by
  intro out input hn
  by_contra he
  apply hn
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hak : A out k = 0
  · simp [hak]
  by_cases hbk : B k input = 0
  · simp [hbk]
  exact False.elim <| he (by have := ha _ _ hak; have := hb _ _ hbk; omega)

private theorem shifted_word (l : List (FieldTerm N)) :
    Shifted (l.map FieldTerm.matrix).prod ((l.map (fun f => 2*f.exponent+f.weight)).sum) := by
  induction l with
  | nil =>
    intro out input hn
    by_cases h : out = input
    · simp [h]
    · exact False.elim (hn (by simp [h]))
  | cons f l ih => simpa using shifted_mul (shifted_term f) ih

/-- Move creations left and deletions right, preserving the order within each group. -/
def normalOrder (l : List (FieldTerm N)) : List (FieldTerm N) :=
  l.filter FieldTerm.create ++ l.filter (fun f => !f.create)

private theorem normalOrder_sum (l : List (FieldTerm N)) (a : FieldTerm N → ℤ) :
    ((normalOrder l).map a).sum = (l.map a).sum := by
  simp only [normalOrder, List.map_append, List.sum_append]
  induction l with
  | nil => simp
  | cons f l ih =>
    cases h : f.create <;> simp [h, add_assoc, add_left_comm, ih]

private theorem sum_delta (l : List (FieldTerm N)) :
    (l.map (fun f => 2*f.exponent+f.weight)).sum =
      2 * (l.map FieldTerm.exponent).sum + (l.map FieldTerm.weight).sum := by
  induction l with
  | nil => simp
  | cons f l ih => simp [ih]; omega

/-- The permutation and derivative weights affect the values of entries, while
every supported entry changes energy by the exponent plus the source weight. -/
theorem normal_word_homogeneous (l : List (FieldTerm N)) (scalar : ℤ)
    (out input : Occupation N)
    (hn : scalar * ((normalOrder l).map FieldTerm.matrix).prod out input ≠ 0) :
    doubledEnergy out = doubledEnergy input +
      2 * (l.map FieldTerm.exponent).sum + (l.map FieldTerm.weight).sum := by
  have hm : ((normalOrder l).map FieldTerm.matrix).prod out input ≠ 0 := by
    intro hz
    simp [hz] at hn
  have hs := shifted_word (normalOrder l) out input hm
  rw [normalOrder_sum, sum_delta] at hs
  omega

/-- A coefficient of a sum of normally ordered words with the same source
weight is homogeneous on the exterior basis. -/
theorem normal_coefficient_homogeneous {A : Type*} [Fintype A]
    (words : A → List (FieldTerm N)) (scalar : A → ℤ) (b h : ℤ)
    (hw : ∀ k, ((words k).map FieldTerm.weight).sum = h)
    (out input : Occupation N)
    (hn : (∑ k : A, if ((words k).map FieldTerm.exponent).sum = b then
      scalar k * ((normalOrder (words k)).map FieldTerm.matrix).prod out input else 0) ≠ 0) :
    doubledEnergy out = doubledEnergy input + 2*b + h := by
  by_contra he
  apply hn
  apply Finset.sum_eq_zero
  intro k _
  split
  next hb =>
    by_contra hk
    exact he (by simpa [hb, hw] using normal_word_homogeneous (words k) (scalar k) out input hk)
  next => rfl

/-- Exponent of the normal-ordering sign: each deletion crosses the creations to
its right. -/
def normalInversions : List (FieldTerm N) → ℕ
  | [] => 0
  | f :: l => (if f.create then 0 else (l.filter FieldTerm.create).length) + normalInversions l

private def fieldWord {m : ℕ} (D : Fin m → ℕ) (k : Fin m → Bool × Fin N) :
    List (FieldTerm N) :=
  List.ofFn fun a => ⟨(k a).2, (k a).1, D a⟩

/-- Coefficient of the normally ordered product of the divided derivatives of
orders `D 0, …, D (m-1)`, truncating the modes to `Fin N`. -/
def normalBlock {m : ℕ} (D : Fin m → ℕ) (b : ℤ) :
    Matrix (Occupation N) (Occupation N) ℤ := fun out input =>
  ∑ k : Fin m → Bool × Fin N, let l := fieldWord D k
    if (l.map FieldTerm.exponent).sum = b then
      (-1 : ℤ)^(normalInversions l) * ((normalOrder l).map FieldTerm.matrix).prod out input
    else 0

/-- The coefficient `[z^b] Y_D` changes doubled energy by precisely
`2b + ∑ᵢ(2Dᵢ+1)` whenever its matrix entry is nonzero. -/
theorem normalBlock_homogeneous {m : ℕ} (D : Fin m → ℕ) (b : ℤ)
    (out input : Occupation N) (hn : normalBlock D b out input ≠ 0) :
    doubledEnergy out = doubledEnergy input + 2*b + ∑ j, (2*(D j : ℤ)+1) := by
  apply normal_coefficient_homogeneous (fieldWord D) (fun k => (-1 : ℤ)^normalInversions (fieldWord D k))
    b (∑ j, (2*(D j : ℤ)+1)) _ out input hn
  intro k
  simp [fieldWord, List.map_ofFn, List.sum_ofFn, FieldTerm.weight, Function.comp_def]

variable {S I J : Type*} [Fintype S] (energy : S → ℤ)

/-- A coefficient of exponent `b` for a block of doubled energy `h` changes doubled
energy by `2*b+h`. -/
def ModeHomogeneous (h : ℤ) (Y : ℤ → Matrix S S ℤ) : Prop :=
  ∀ b out input, Y b out input ≠ 0 → energy out = energy input + 2 * b + h

/-- The states whose specified energy is at most `E`. -/
abbrev Cutoff (E : ℤ) := {p : S // energy p ≤ E}

/-- The coefficient of `z^(L-a) w^a` in `(z-w)^L`. -/
def multiplier (L a : ℕ) : ℤ := (-1) ^ a * L.choose a

/-- The power `-s - 1 - L + a` required from the first field after choosing `z^(L-a) * w^a` in
the multiplier. -/
def firstExponent (L : ℕ) (s : ℤ) (a : Fin (L+1)) : ℤ := -s - 1 - L + a.val

/-- The power `s - a` required from the second field after choosing the term of degree `a` in
`w` in the multiplier. -/
def secondExponent (s : ℤ) {L : ℕ} (a : Fin (L+1)) : ℤ := s - a.val

/-- Expanding the polynomial multiplier into individual signed binomial weights. -/
theorem multiplier_expansion (z w : ℤ) (L : ℕ) :
    (z - w)^L = ∑ a : Fin (L+1), multiplier L a.val * z^(L-a.val) * w^a.val := by
  rw [sub_eq_add_neg, add_comm, add_pow, Finset.sum_range]
  apply Finset.sum_congr rfl
  intro a _
  simp only [multiplier, neg_eq_neg_one_mul w, mul_pow]
  ring

/-- Number of coordinates in either finite factorization. -/
theorem coordinateCount (L : ℕ) (B : ℤ) :
    Fintype.card (Fin (L+1) × Cutoff energy B) = (L+1) * Fintype.card (Cutoff energy B) := by
  simp

private theorem sum_restrict {B : ℤ} (f : S → ℤ)
    (hf : ∀ x, B < energy x → f x = 0) :
    ∑ x : S, f x = ∑ x : Cutoff energy B, f x.val := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun x : S => energy x ≤ B)
    (by simp) f]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro x _ hx
  apply hf
  simpa using hx

/-- Two factorizations of the signed coefficient, with an integral factor on each side
of the two respective cuts. The finite coordinate types include the binomial index
and the intermediate occupation state. -/
def HasShiftedFactorizations (H E s : ℤ) (m L : ℕ)
    (X : I → ℤ → Matrix S S ℤ) (Y : J → ℤ → Matrix S S ℤ) : Prop :=
    ∃ (p : Fin (L+1) × Cutoff energy (E+H+2*s) → I → Cutoff energy E → ℤ)
      (q : Fin (L+1) × Cutoff energy (E+H+2*s) → J → Cutoff energy E → ℤ)
      (r : Fin (L+1) × Cutoff energy (E+H-2*s) → I → Cutoff energy E → ℤ)
      (t : Fin (L+1) × Cutoff energy (E+H-2*s) → J → Cutoff energy E → ℤ),
    ∀ (i : I) (j : J) (out input : Cutoff energy E),
      (∑ a : Fin (L+1), multiplier L a.val *
        ((X i (firstExponent L s a) * Y j (secondExponent s a)) out.val input.val -
          (-1 : ℤ)^(m*m) *
            (Y j (secondExponent s a) * X i (firstExponent L s a)) out.val input.val)) =
        (∑ v, p v i out * q v j input) + ∑ v, r v i input * t v j out

/-- For `[z^(-s-1) w^s]`, the first product has the intermediate bound
`E+H+2*s` in doubled energy, and the reversed product has `E+H-2*s`.
The two product-coordinate types display both exact integer factorizations. -/
theorem shiftedBlockFactorization (h h' H E s : ℤ) (m L : ℕ)
    (hL : 2 * (L : ℤ) = h + h' - 2) (hh : h ≤ H) (hh' : h' ≤ H)
    (X : I → ℤ → Matrix S S ℤ) (Y : J → ℤ → Matrix S S ℤ)
    (hX : ∀ i, ModeHomogeneous energy h (X i))
    (hY : ∀ j, ModeHomogeneous energy h' (Y j)) :
    HasShiftedFactorizations energy H E s m L X Y := by
  classical
  refine ⟨fun v i out => multiplier L v.1.val * X i (firstExponent L s v.1) out.val v.2.val,
    fun v j input => Y j (secondExponent s v.1) v.2.val input.val,
    fun v i input => -(multiplier L v.1.val * (-1 : ℤ)^(m*m)) *
      X i (firstExponent L s v.1) v.2.val input.val,
    fun v j out => Y j (secondExponent s v.1) out.val v.2.val, ?_⟩
  intro i j out input
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have hf {x : S} (hx : E+H+2*s < energy x) :
      Y j (secondExponent s a) x input.val = 0 := by
    by_contra hn
    have := hY j _ _ _ hn
    have := input.property
    simp only [secondExponent] at *
    omega
  have hr {x : S} (hx : E+H-2*s < energy x) :
      X i (firstExponent L s a) x input.val = 0 := by
    by_contra hn
    have := hX i _ _ _ hn
    have := input.property
    have := a.isLt
    simp only [firstExponent] at *
    omega
  rw [Matrix.mul_apply, Matrix.mul_apply, mul_sub,
    ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  rw [sum_restrict energy _ (fun x hx => by rw [hf hx]; ring),
    sum_restrict energy _ (fun x hx => by rw [hr hx]; ring),
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

/-- Apply the two distinct finite cut factorizations directly to the signed coefficient
of the concrete normally ordered field products. The two lists of derivative orders
have the same length and their doubled source energies are constant in this block. -/
theorem normalBlock_factorization (N m L : ℕ) (h h' H E s : ℤ)
    (D : I → Fin m → ℕ) (D' : J → Fin m → ℕ)
    (hD : ∀ i, (∑ a, (2*(D i a : ℤ)+1)) = h)
    (hD' : ∀ j, (∑ a, (2*(D' j a : ℤ)+1)) = h')
    (hL : 2 * (L : ℤ) = h + h' - 2) (hh : h ≤ H) (hh' : h' ≤ H) :
    HasShiftedFactorizations (doubledEnergy (N := N)) H E s m L
      (fun i => normalBlock (D i)) (fun j => normalBlock (D' j)) := by
  apply shiftedBlockFactorization _ h h' _ _ _ _ _ hL hh hh'
  · intro i b out input hn
    simpa only [hD i] using normalBlock_homogeneous (D i) b out input hn
  · intro j b out input hn
    simpa only [hD' j] using normalBlock_homogeneous (D' j) b out input hn

/-- Integer rank factorizations give the same bound after passage to any field. -/
theorem factorization_rank {R X Y K : Type*} [Field R] [Fintype K] [Fintype Y]
    (p : K → X → ℤ) (q : K → Y → ℤ) :
    Matrix.rank (fun (x : X) (y : Y) => (↑(∑ k : K, p k x * q k y) : R)) ≤
      Fintype.card K := by
  let A : Matrix X K R := fun x k => p k x
  let B : Matrix K Y R := fun k y => q k y
  have eqm : (fun (x : X) (y : Y) => (↑(∑ k : K, p k x * q k y) : R) : Matrix X Y R) =
      A * B := by
    ext x y
    change (↑(∑ k : K, p k x * q k y) : R) = ∑ k : K, A x k * B k y
    simp [A, B]
  rw [eqm]
  exact (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width

end Crossing

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ShiftedReadout
section
/-! Coefficient extraction for opposite-order products of energy-graded matrices.
The grades can be doubled fermionic energies, which are integers for all states. -/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open scoped BigOperators
open LaurentPolynomial

variable {R ι : Type*} [CommRing R]

/-- Retain the entries of an operator that change the energy by exactly `q`. -/
def energyMode (energy : ι → ℤ) (A : Matrix ι ι R) (q : ℤ) : Matrix ι ι R :=
  fun i j => if energy i - energy j = q then A i j else 0

/-- Record the energy change of an operator entry as a Laurent monomial. -/
noncomputable def energyField (energy : ι → ℤ) (h : ℤ) (A : Matrix ι ι R) :
    Matrix ι ι (LaurentPolynomial R) :=
  fun i j => C (A i j) * T (energy i - energy j - h)

private lemma monomial_coeff_product (c a b : R) (u v t : ℤ) :
    (C c * T u * ((C a * T v) * C b)).coeff t =
      if u + v = t then c * (a * b) else 0 := by
  have h : C c * T u * ((C a * T v) * C b) = C (c * (a * b)) * T (u + v) := by
    rw [map_mul, map_mul, T_add]
    ring
  rw [h, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private lemma binomial_laurent (d : ℕ) :
    (T (R := R) 2 - 1) ^ d =
      ∑ a : Fin (d + 1), C ((-1 : R) ^ (a : ℕ) * d.choose a) *
        T ((d - (a : ℕ) : ℕ) * (2 : ℤ)) := by
  classical
  rw [show T (R := R) 2 - 1 = -1 + T 2 by ring, add_pow]
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro a _
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, T_pow]
  ring

variable [Fintype ι]

/-- Read an arbitrary coefficient of the forward product, including its binomial multiplier. -/
theorem forward_coeff_any_energy (energy : ι → ℤ) (h t : ℤ) (A B : Matrix ι ι R)
    (d : ℕ) (i j : ι) :
    ((T (R := R) 2 - 1) ^ d * (energyField energy h A * B.map C) i j).coeff t =
      ∑ a : Fin (d + 1), (-1 : R) ^ (a : ℕ) * d.choose a *
        (let q := t + h - (d - (a : ℕ) : ℕ) * (2 : ℤ)
         (energyMode energy A q * energyMode energy B (energy i - energy j - q)) i j) := by
  classical
  rw [binomial_laurent, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Matrix.mul_apply, Finset.mul_sum, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, Matrix.map_apply, energyField]
  apply Finset.sum_congr rfl
  intro k _
  rw [monomial_coeff_product]
  dsimp only [energyMode]
  split_ifs <;> first | (exfalso; omega) | ring

/-- Coefficient between states of the same energy. -/
theorem forward_coeff (energy : ι → ℤ) (h t : ℤ) (A B : Matrix ι ι R)
    (d : ℕ) (i j : ι) (hij : energy i = energy j) :
    ((T (R := R) 2 - 1) ^ d * (energyField energy h A * B.map C) i j).coeff t =
      ∑ a : Fin (d + 1), (-1 : R) ^ (a : ℕ) * d.choose a *
        (let q := t + h - (d - (a : ℕ) : ℕ) * (2 : ℤ)
         (energyMode energy A q * energyMode energy B (-q)) i j) := by
  simpa only [hij, sub_self, zero_sub] using forward_coeff_any_energy energy h t A B d i j

/-- Read the same Laurent coefficient with the two operators in reverse order. -/
theorem reverse_coeff_any_energy (energy : ι → ℤ) (h t : ℤ) (A B : Matrix ι ι R)
    (d : ℕ) (i j : ι) :
    ((T (R := R) 2 - 1) ^ d * (B.map C * energyField energy h A) i j).coeff t =
      ∑ a : Fin (d + 1), (-1 : R) ^ (a : ℕ) * d.choose a *
        (let q := t + h - (d - (a : ℕ) : ℕ) * (2 : ℤ)
         (energyMode energy B (energy i - energy j - q) * energyMode energy A q) i j) := by
  classical
  rw [binomial_laurent, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Matrix.mul_apply, Finset.mul_sum, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, Matrix.map_apply, energyField]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm (C (B i k)) (C (A k j) * T _), monomial_coeff_product]
  dsimp only [energyMode]
  split_ifs <;> first | (exfalso; omega) | ring

/-- Coefficient between states of the same energy. -/
theorem reverse_coeff (energy : ι → ℤ) (h t : ℤ) (A B : Matrix ι ι R)
    (d : ℕ) (i j : ι) (hij : energy i = energy j) :
    ((T (R := R) 2 - 1) ^ d * (B.map C * energyField energy h A) i j).coeff t =
      ∑ a : Fin (d + 1), (-1 : R) ^ (a : ℕ) * d.choose a *
        (let q := t + h - (d - (a : ℕ) : ℕ) * (2 : ℤ)
         (energyMode energy B (-q) * energyMode energy A q) i j) := by
  simpa only [hij, sub_self, zero_sub] using reverse_coeff_any_energy energy h t A B d i j


/-- The product of two modes vanishes outside its total energy shift. -/
theorem modes_off_energy (energy : ι → ℤ) (A B : Matrix ι ι R)
    (r s : ℤ) (i j : ι) (hij : energy i - energy j ≠ r+s) :
    (energyMode energy A r * energyMode energy B s) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  dsimp only [energyMode]
  split_ifs <;> first | (exfalso; omega) | simp

/-- Opposite energy changes give zero on matrix entries of different energies. -/
theorem opposite_modes_off_energy (energy : ι → ℤ) (A B : Matrix ι ι R)
    (q : ℤ) (i j : ι) (hij : energy i ≠ energy j) :
    (energyMode energy A q * energyMode energy B (-q)) i j = 0 :=
  modes_off_energy energy A B q (-q) i j (by omega)

/-- Bivariate coefficient readout between states whose energy difference agrees
with the total degree of the selected monomial. The two exponents of the fields
are `p-d+a` and `q-a` before multiplication by the binomial. -/
theorem bivariate_supercommutator_readout (energy : ι → ℤ) (A B : Matrix ι ι R)
    (hA hB p q : ℤ) (ε : R) (d : ℕ) (hd : 2 * (d : ℤ) + 2 = hA + hB)
    (i j : ι) (hij : energy i - energy j = 2*(p+q+1)) :
    ((T (R := R) 2 - 1) ^ d * (energyField energy hA A * B.map C) i j).coeff (2*p) -
      ε * ((T (R := R) 2 - 1) ^ d * (B.map C * energyField energy hA A) i j).coeff (2*p) =
      ∑ a : Fin (d+1), (-1 : R)^(a : ℕ) * d.choose a *
        (let r := 2*(p-d+(a:ℕ))+hA
         let s := 2*(q-(a:ℕ))+hB
         (energyMode energy A r * energyMode energy B s) i j -
           ε * (energyMode energy B s * energyMode energy A r) i j) := by
  rw [forward_coeff_any_energy, reverse_coeff_any_energy, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have ha := a.isLt
  have hr : 2*p+hA - (d-(a:ℕ):ℕ)*(2:ℤ) = 2*(p-d+(a:ℕ))+hA := by omega
  have hs : energy i - energy j - (2*(p-d+(a:ℕ))+hA) = 2*(q-(a:ℕ))+hB := by omega
  dsimp only
  rw [hr, hs]
  ring

/-- With doubled energies and the paper's coefficient index `s`, the first order
raises the intermediate energy by `2 * s+hB-2*a` and the second order lowers it
by the same amount. Here `ε` is the sign in the supercommutator. -/
theorem shifted_supercommutator_readout (energy : ι → ℤ) (A B : Matrix ι ι R)
    (hA hB s : ℤ) (ε : R) (d : ℕ) (hd : 2 * (d : ℤ) + 2 = hA + hB)
    (i j : ι) (hij : energy i = energy j) :
    ((T (R := R) 2 - 1) ^ d * (energyField energy hA A * B.map C) i j).coeff (-2 * s - 2) -
      ε * ((T (R := R) 2 - 1) ^ d * (B.map C * energyField energy hA A) i j).coeff (-2 * s - 2) =
      ∑ a : Fin (d + 1), (-1 : R) ^ (a : ℕ) * d.choose a *
        (let q := 2 * s + hB - 2 * (a : ℕ)
         (energyMode energy A (-q) * energyMode energy B q) i j -
           ε * (energyMode energy B q * energyMode energy A (-q)) i j) := by
  rw [forward_coeff energy hA _ A B d i j hij, reverse_coeff energy hA _ A B d i j hij,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have ha := a.isLt
  have hq : -2 * s - 2 + hA - (d - (a : ℕ) : ℕ) * (2 : ℤ) =
      -(2 * s + hB - 2 * (a : ℕ)) := by omega
  simp only [hq, neg_neg]
  ring

end Crossing

end VPVNP
end Computability
end OAI
end
