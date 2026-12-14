-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.VPVNP.CertificateReduction
import OAI.Fused.B0032
import OAI.Computability.VPVNP.SliceGeometryPencil

-- SOURCE OAI.Computability.BorderVNP.BranchSpecialization
section
/-!
# Preserving a rational row relation in small prime characteristic

The coefficient matrix in Lemma 9.1 of *An explicit VNP family requires
superpolynomial border circuit size over every field* has many more columns
than rows. A maximal minor of the original matrix preserves the rank on
reduction. Since adjoining the target row did not increase the rational rank,
it cannot increase the rank modulo the chosen prime either.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Specialization

open Set VPVNP VPVNP.CertificateReduction VPVNP.Crossing VPVNP.RankQuery

private theorem cast_augment {n m : ℕ} (R : Type*) [CommRing R]
    (M : Matrix (Fin n) (Fin m) ℤ) (v : Fin m → ℤ) :
    castMatrix R (augment M v) = augment (castMatrix R M) (fun j => (v j : R)) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> rfl

/-- Any prime preserving a maximal minor of the coefficient matrix preserves
membership of the target in its row span. -/
theorem rowSpan_of_not_dvd_minor {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℤ)
    (v : Fin m → ℤ)
    (hv : (fun j => (v j : ℚ)) ∈ Submodule.span ℚ (range (castMatrix ℚ M).row))
    (I : powersetCard (Fin n) (castMatrix ℚ M).rank)
    (J : powersetCard (Fin m) (castMatrix ℚ M).rank)
    (p : ℕ) [Fact p.Prime] (hp : ¬ (p : ℤ) ∣ compound _ M I J) :
    (fun j => (v j : ZMod p)) ∈ Submodule.span (ZMod p) (range (castMatrix (ZMod p) M).row) := by
  have hr : (castMatrix ℚ (augment M v)).rank ≤ (castMatrix ℚ M).rank := by
    rw [cast_augment, ← not_lt, rank_lt_augment_iff]
    exact not_not_intro hv
  have hn : compound _ (castMatrix (ZMod p) M) I J ≠ 0 := by
    rw [cast_compound]
    exact fun h => hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have hle : (castMatrix ℚ M).rank ≤ (castMatrix (ZMod p) M).rank :=
    le_of_not_gt (fun hlt => hn (compound_eq_zero_of_rank_lt _ hlt I J))
  by_contra h
  have hlt := (rank_lt_augment_iff _ _).mpr h
  rw [← cast_augment] at hlt
  exact hlt.not_ge ((rank_mod_le_rat (augment M v) p).trans (hr.trans hle))

private theorem prime_size {a b e q p : ℕ} (hq : q ≤ 2 ^ a)
    (hp : p ≤ 2 * ((a+b)*q + e + 2)^2) :
    p ≤ 2 ^ (2*(a + Nat.clog 2 (a+b+e+2)) + 1) := by
  have hbase : (a+b)*q + e + 2 ≤ 2 ^ (a + Nat.clog 2 (a+b+e+2)) := calc
    (a+b)*q + e + 2 ≤ (a+b)*2^a + (e+2)*2^a := by
      have h := Nat.mul_le_mul_left (a+b) hq
      have h' := Nat.le_mul_of_pos_right (e+2) (by positivity : 0 < 2^a)
      omega
    _ = (a+b+e+2)*2^a := by ring
    _ ≤ 2 ^ Nat.clog 2 (a+b+e+2) * 2^a :=
      Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)
    _ = _ := by rw [← pow_add, Nat.add_comm]
  refine hp.trans ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hbase 2)).trans ?_)
  rw [← pow_mul, Nat.mul_comm (a + _), pow_succ, Nat.mul_comm]

private theorem good_prime_fin {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℤ)
    (v : Fin m → ℤ) (exclusion : ℤ) (a b e : ℕ)
    (hn : n ≤ 2 ^ a) (hM : ∀ i j, (M i j).natAbs ≤ 2 ^ b)
    (hex : exclusion ≠ 0) (he : exclusion.natAbs ≤ 2 ^ e)
    (hv : (fun j => (v j : ℚ)) ∈ Submodule.span ℚ (range (castMatrix ℚ M).row)) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 ^ (2*(a + Nat.clog 2 (a+b+e+2)) + 1) ∧
      ¬ (p : ℤ) ∣ exclusion ∧
      (fun j => (v j : ZMod p)) ∈ Submodule.span (ZMod p) (range (castMatrix (ZMod p) M).row) := by
  let N := castMatrix ℚ M
  let q := N.rank
  have hq : q ≤ 2 ^ a := (by simpa [q] using N.rank_le_card_height : q ≤ n).trans hn
  obtain ⟨I, hI, _⟩ := exists_isolatedBasis ℚ N.row N.rank_eq_finrank_span_row
  obtain ⟨J, hJ, _⟩ := exists_isolatedBasis ℚ N.col N.rank_eq_finrank_span_cols
  have hIJ := (compound_ne_zero_iff N rfl I J).mpr ⟨hI, hJ⟩
  let D := compound q M I J
  have hD : D ≠ 0 := by
    intro h
    apply hIJ
    rw [cast_compound]
    change (D : ℚ) = 0
    rw [h, Int.cast_zero]
  have hsize : D.natAbs ≤ 2 ^ ((a+b)*q) := calc
    D.natAbs ≤ q.factorial * (2 ^ b)^q := natAbs_compound_le M _ hM I J
    _ ≤ (2 ^ a)^q * (2 ^ b)^q :=
      Nat.mul_le_mul_right _ (q.factorial_le_pow.trans (Nat.pow_le_pow_left hq q))
    _ = 2 ^ ((a+b)*q) := by rw [← mul_pow, ← pow_add, pow_mul]
  have hprod : (D * exclusion).natAbs ≤ 2 ^ ((a+b)*q + e) := by
    rw [Int.natAbs_mul, pow_add]
    exact Nat.mul_le_mul hsize he
  obtain ⟨p, hp, hbound, havoid⟩ :=
    exists_small_prime_not_dvd_int (mul_ne_zero hD hex) hprod
  let : Fact p.Prime := ⟨hp⟩
  exact ⟨p, hp, prime_size hq hbound, fun h => havoid (dvd_mul_of_dvd_right h _),
    rowSpan_of_not_dvd_minor M v hv I J p (fun h => havoid (dvd_mul_of_dvd_left h _))⟩

private theorem rowSpan_reindex {K I J I' J' : Type*} [Field K]
    (M : Matrix I J K) (v : J → K) (rows : I' ≃ I) (cols : J' ≃ J) :
    v ∘ cols ∈ Submodule.span K (range (M.submatrix rows cols).row) ↔
      v ∈ Submodule.span K (range M.row) := by
  let E := LinearEquiv.funCongrLeft K K cols
  change E v ∈ Submodule.span K (range ((E ∘ M.row) ∘ rows)) ↔ _
  rw [rows.surjective.range_comp, range_comp]
  change E v ∈ Submodule.span K (E.toLinearMap '' range M.row) ↔ _
  rw [← Submodule.map_span]
  constructor
  · rintro ⟨w, hw, he⟩
    exact E.injective he ▸ hw
  · exact fun hv => ⟨v, hv, rfl⟩

/-- Row relations survive scalar extension along any ring homomorphism. -/
theorem rowSpan_map {I J R S : Type*} [Fintype I] [CommRing R] [CommRing S]
    (M : Matrix I J R) (v : J → R) (f : R →+* S)
    (hv : v ∈ Submodule.span R (range M.row)) :
    f ∘ v ∈ Submodule.span S (range (M.map f).row) := by
  rw [← range_vecMulLinear] at hv ⊢
  obtain ⟨w, rfl⟩ := hv
  refine ⟨f ∘ w, ?_⟩
  funext j
  simp [Matrix.vecMul, dotProduct, Matrix.map_apply]

/-- With at most `2^a` rows, `b` bits per entry and a fixed exclusion integer
of absolute value at most `2^e`, one prime of the displayed size preserves
the target row relation over every field of that characteristic. -/
theorem exists_bounded_rowSpan_prime {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℤ) (v : J → ℤ) (exclusion : ℤ) (a b e : ℕ)
    (hn : Fintype.card I ≤ 2 ^ a) (hM : ∀ i j, (M i j).natAbs ≤ 2 ^ b)
    (hex : exclusion ≠ 0) (he : exclusion.natAbs ≤ 2 ^ e)
    (hv : (fun j => (v j : ℚ)) ∈ Submodule.span ℚ (range (M.map (Int.castRingHom ℚ)).row)) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 ^ (2*(a + Nat.clog 2 (a+b+e+2)) + 1) ∧
      ¬ (p : ℤ) ∣ exclusion ∧ ∀ (K : Type*) [Field K] [CharP K p],
      (fun j => (v j : K)) ∈ Submodule.span K (range (M.map (Int.castRingHom K)).row) := by
  classical
  let rows := (Fintype.equivFin I).symm
  let cols := (Fintype.equivFin J).symm
  obtain ⟨p, hp, hsize, hnot, hm⟩ := good_prime_fin (M.submatrix rows cols) (v ∘ cols)
    exclusion a b e hn (fun i j => hM _ _) hex he
    ((rowSpan_reindex (M.map (Int.castRingHom ℚ)) (fun j => (v j : ℚ)) rows cols).mpr hv)
  refine ⟨p, hp, hsize, hnot, ?_⟩
  intro K _ _
  let : Fact p.Prime := ⟨hp⟩
  have h := (rowSpan_reindex (M.map (Int.castRingHom (ZMod p))) (fun j => (v j : ZMod p))
    rows cols).mp hm
  have hh := rowSpan_map _ _ (ZMod.castHom (dvd_refl p) K) h
  simpa only [Function.comp_def, map_intCast, Int.coe_castRingHom,
    Matrix.map, Matrix.of_apply] using hh

end Specialization

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchPoleMinor
section
/-! # A bounded polynomial vanishing on finite rank jumps

The maximal minors of an augmented Macaulay matrix need not be recorded. We only use
one of them to find a maximal-rank specialization away from the finite zero fiber.
A minor of the original matrix at that specialization then vanishes at every point of
the fiber and has explicit bidegree bounds in the original coefficient field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Polynomial VPVNP.Crossing VPVNP.RankQuery

private theorem exists_full_minor {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    (M : Matrix I J K) : ∃ (rows : Fin M.rank → I) (cols : Fin M.rank → J),
      (M.submatrix rows cols).det ≠ 0 := by
  classical
  let e := (Fintype.equivFin I).symm
  let f := (Fintype.equivFin J).symm
  let A := M.submatrix e f
  have hr : A.rank = M.rank := Matrix.rank_submatrix _ _ _
  obtain ⟨U, hu, _⟩ := exists_isolatedBasis K A.row (hr.symm.trans A.rank_eq_finrank_span_row)
  obtain ⟨V, hv, _⟩ := exists_isolatedBasis K A.col (hr.symm.trans A.rank_eq_finrank_span_cols)
  exact ⟨e ∘ Set.powersetCard.ofFinEmbEquiv.symm U, f ∘ Set.powersetCard.ofFinEmbEquiv.symm V,
    (compound_ne_zero_iff A hr U V).mpr ⟨hu, hv⟩⟩

private theorem rank_ge_of_minor {K I J : Type*} [Field K] [Fintype J]
    (M : Matrix I J K) {r : ℕ} (rows : Fin r → I) (cols : Fin r → J)
    (hn : (M.submatrix rows cols).det ≠ 0) : r ≤ M.rank := by
  have he := M.rank_submatrix_le rows cols
  rwa [Matrix.rank_of_det_ne_zero hn, Fintype.card_fin] at he

private theorem exists_max_rank_away {K I J : Type*} [Field K] [Infinite K] [Fintype I] [Fintype J]
    (M : Matrix I J (Polynomial K)) (S : Set K) (hS : S.Finite) :
    ∃ a ∉ S, ∀ b, (M.map (Polynomial.eval b)).rank ≤ (M.map (Polynomial.eval a)).rank := by
  classical
  let ρ (a : K) := (M.map (Polynomial.eval a)).rank
  have hb : BddAbove (Set.range ρ) :=
    ⟨Fintype.card J, fun _ ⟨a, ha⟩ ↦ ha ▸ (M.map (Polynomial.eval a)).rank_le_card_width⟩
  obtain ⟨a₀, ha₀⟩ := Nat.sSup_mem (Set.range_nonempty ρ) hb
  have hmax (b : K) : ρ b ≤ ρ a₀ := ha₀ ▸ le_csSup hb (Set.mem_range_self b)
  obtain ⟨rows, cols, hn⟩ := exists_full_minor (M.map (Polynomial.eval a₀))
  let D := (M.submatrix rows cols).det
  have he (a : K) : D.eval a = ((M.map (Polynomial.eval a)).submatrix rows cols).det :=
    (Polynomial.evalRingHom a).map_det _
  have hD : D ≠ 0 := by
    intro hz
    apply hn
    rw [← he, hz, Polynomial.eval_zero]
  have hfin := hS.union (Polynomial.finite_setOfPred_isRoot hD)
  obtain ⟨a, ha⟩ := hfin.exists_notMem
  have has : a ∉ S := fun h ↦ ha (Or.inl h)
  have hd : D.eval a ≠ 0 := fun h ↦ ha (Or.inr h)
  refine ⟨a, has, fun b ↦ (hmax b).trans ?_⟩
  exact rank_ge_of_minor _ rows cols ((he a) ▸ hd)

/-- A finite strict rank-jump locus over the generic coefficient field is annihilated by
a nonzero determinant in the original parameter and value indeterminates. -/
theorem rank_jump_eliminant {K L I I' J : Type*} [Field K] [Field L] [Infinite L]
    [Fintype I] [Fintype I'] [Fintype J] (φ : Polynomial K →+* L)
    (M : Matrix I J (Polynomial (Polynomial K))) (N : Matrix I' J (Polynomial (Polynomial K)))
    {e : ℕ} (hw : ∀ i j, (M i j).natDegree ≤ 1)
    (ht : ∀ i j k, ((M i j).coeff k).natDegree ≤ e)
    (hfin : {a : L | (M.map (Polynomial.eval₂RingHom φ a)).rank <
      (N.map (Polynomial.eval₂RingHom φ a)).rank}.Finite) :
    ∃ D : Polynomial (Polynomial K), D ≠ 0 ∧ D.natDegree ≤ Fintype.card J ∧
      (∀ k, (D.coeff k).natDegree ≤ Fintype.card J * e) ∧
      ∀ a : L, (M.map (Polynomial.eval₂RingHom φ a)).rank <
        (N.map (Polynomial.eval₂RingHom φ a)).rank → D.eval₂ φ a = 0 := by
  classical
  let S := {a : L | (M.map (Polynomial.eval₂RingHom φ a)).rank <
    (N.map (Polynomial.eval₂RingHom φ a)).rank}
  let N' := N.map (Polynomial.map φ)
  have hN (a : L) : N'.map (Polynomial.eval a) = N.map (Polynomial.eval₂RingHom φ a) := by
    ext i j
    exact Polynomial.eval_map φ a
  obtain ⟨a, ha, hmax⟩ := exists_max_rank_away N' S hfin
  simp_rw [hN] at hmax
  let A := M.map (Polynomial.eval₂RingHom φ a)
  obtain ⟨rows, cols, hn⟩ := exists_full_minor A
  let T := M.submatrix rows cols
  let D := T.det
  have he (w : L) : D.eval₂ φ w =
      ((M.map (Polynomial.eval₂RingHom φ w)).submatrix rows cols).det :=
    (Polynomial.eval₂RingHom φ w).map_det _
  have hD : D ≠ 0 := by
    intro hz
    apply hn
    rw [← he, hz, Polynomial.eval₂_zero]
  refine ⟨D, hD, ?_, ?_, ?_⟩
  · exact (natDegree_det_le T (fun i j ↦ hw (rows i) (cols j))).trans
      (by simpa using A.rank_le_card_width)
  · exact fun k ↦ (coeff_natDegree_det_le T (fun i j ↦ ht (rows i) (cols j)) k).trans
      (Nat.mul_le_mul_right _ A.rank_le_card_width)
  · intro w hw'
    by_contra hn'
    have hle := rank_ge_of_minor (M.map (Polynomial.eval₂RingHom φ w)) rows cols ((he w) ▸ hn')
    exact ha (lt_of_le_of_lt hle (hw'.trans_le (hmax w)))

end Branch

end BorderVNP
end Computability
end OAI
end
