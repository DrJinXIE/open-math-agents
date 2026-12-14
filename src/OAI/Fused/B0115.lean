-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.BorderVNP.SignedPaths
import OAI.Fused.B0073
import OAI.Computability.VPVNP.Circuits
import OAI.Fused.B0086
import OAI.Fused.B0076x4

-- SOURCE OAI.Computability.BorderVNP.SignedFamily
section
/-!
# The signed polynomial of equation (2.1)

Every monomial chooses one variable at each bit position. Its integer coefficient
counts positive halts minus negative halts under the `n ^ 100` simulated-step clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial

/-- The signed universal path-count polynomial on the paired bit variables. -/
noncomputable def Pstar (n : ℕ) : MvPolynomial (Fin n × Bool) ℤ :=
  VPVNP.pairedPolynomial signedCount

/-- Base change sends the integer path sums to their images in the coefficient ring. -/
theorem map_Pstar {R : Type*} [CommRing R] (n : ℕ) :
    MvPolynomial.map (Int.castRingHom R) (Pstar n) =
      VPVNP.pairedPolynomial (fun x => (signedCount x : R)) :=
  VPVNP.map_pairedPolynomial _ _

/-- The coefficient query addressed by a bit word is its signed path sum. -/
@[simp] theorem coeff_Pstar {n : ℕ} (x : Fin n → Bool) :
    (Pstar n).coeff (VPVNP.pairedExponent x) = signedCount x :=
  VPVNP.coeff_pairedPolynomial _ _

/-- Each term has one variable from each pair and hence is homogeneous of degree `n`. -/
theorem Pstar_isHomogeneous (n : ℕ) : (Pstar n).IsHomogeneous n :=
  VPVNP.pairedPolynomial_isHomogeneous _

/-- A single bit-position variable has exponent at most one. -/
theorem Pstar_multilinear (n : ℕ) (z : Fin n × Bool) : (Pstar n).degreeOf z ≤ 1 :=
  VPVNP.pairedPolynomial_multilinear _ _

/-- The all-zero nonempty word starts already halted with value one. Its monomial
survives in every nontrivial coefficient ring, even when signed path counts cancel. -/
theorem totalDegree_map_Pstar {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ) :
    (MvPolynomial.map (Int.castRingHom R) (Pstar n)).totalDegree = n := by
  rw [map_Pstar]
  by_cases hn : n = 0
  · subst n
    exact Nat.le_zero.mp (VPVNP.pairedPolynomial_isHomogeneous _).totalDegree_le
  · apply VPVNP.pairedPolynomial_totalDegree _ (fun _ => false)
    simp [signedCount_allFalse (Nat.pos_of_ne_zero hn)]

/-- The structural assertions of Theorem 1.1 hold after arbitrary field specialization. -/
theorem Pstar_structure (F : Type*) [Field F] (n : ℕ) :
    Fintype.card (Fin n × Bool) = 2 * n ∧
    (MvPolynomial.map (Int.castRingHom F) (Pstar n)).IsHomogeneous n ∧
    (MvPolynomial.map (Int.castRingHom F) (Pstar n)).totalDegree = n ∧
    ∀ z, (MvPolynomial.map (Int.castRingHom F) (Pstar n)).degreeOf z ≤ 1 := by
  have h := totalDegree_map_Pstar (R := F) n
  rw [map_Pstar] at h ⊢
  exact ⟨by simp [Nat.mul_comm], VPVNP.pairedPolynomial_isHomogeneous _, h,
    VPVNP.pairedPolynomial_multilinear _⟩

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingSplitSpecialization
section
/-!
# The one-hot specialization of the signed universal polynomial

Section 4.3 fixes the program, data, and padding bits. Each of the remaining
bits belongs to a row and represents one possible value of that row's index.
Specializing the zero-bit variables to one and the one-bit variables to their
index variables recovers the full set-multilinear form of the signed table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open MvPolynomial VPVNP
open scoped Classical

variable {n : ℕ} {P I J : Type*}

/-- Physical input with the prescribed fixed bits and exactly the chosen bit in each row. -/
noncomputable def oneHotWord (layout : Fin n ≃ P ⊕ (I × J)) (pins : P → Bool)
    (a : I → J) (v : Fin n) : Bool :=
  (layout v).elim pins (fun ij => decide (a ij.1 = ij.2))

/-- One literal projection of the paired bit variables. All fixed bits use the indicator
of their prescribed value. The free alternatives use `1` and `X (i,j)`. -/
def oneHotProjection {R : Type*} [Zero R] [One R]
    (layout : Fin n ≃ P ⊕ (I × J)) (pins : P → Bool) :
    Projection R (Fin n × Bool) (I × J) := fun (v, b) =>
  (layout v).elim (fun u => .inr (if b = pins u then 1 else 0))
    (fun ij => if b then .inl ij else .inr 1)

private theorem oneHotWord_injective (layout : Fin n ≃ P ⊕ (I × J)) (pins : P → Bool) :
    Function.Injective (oneHotWord layout pins) := by
  intro a b hab
  funext i
  simpa [oneHotWord] using congrFun hab (layout.symm (.inr (i, b i)))

private theorem exists_oneHotWord (layout : Fin n ≃ P ⊕ (I × J)) (pins : P → Bool)
    (x : Fin n → Bool) (fixed : ∀ u, x (layout.symm (.inl u)) = pins u)
    (rows : ∀ i, ∃! j, x (layout.symm (.inr (i,j))) = true) :
    ∃ a : I → J, oneHotWord layout pins a = x := by
  choose a htrue huniq using rows
  refine ⟨a, funext fun v => ?_⟩
  obtain ⟨w, rfl⟩ := layout.symm.surjective v
  rcases w with u | ⟨i,j⟩
  · simpa [oneHotWord] using (fixed u).symm
  · apply Bool.eq_iff_iff.mpr
    simp only [oneHotWord, Equiv.apply_symm_apply, Sum.elim_inr, decide_eq_true_eq]
    exact ⟨fun h => h ▸ htrue i, fun h => (huniq i j h).symm⟩

/-- The formal set-multilinear polynomial of a tensor with one index per row. -/
noncomputable def sidePolynomial {R : Type*} [CommSemiring R] [Fintype I] [Fintype J]
    (A : (I → J) → R) : MvPolynomial (I × J) R :=
  ∑ a : I → J, C (A a) * ∏ i, X (i, a i)

private theorem sidePolynomial_monomials {R : Type*} [CommSemiring R] [Fintype I] [Fintype J]
    (A : (I → J) → R) : sidePolynomial A =
      ∑ a, monomial (partyExponent Finset.univ a) (A a) := by
  simp only [sidePolynomial, partyExponent, monomial_sum_index, X]

/-- Every monomial in the support has one factor per group. -/
theorem sidePolynomial_isHomogeneous {R : Type*} [CommSemiring R] [Fintype I] [Fintype J]
    (A : (I → J) → R) : (sidePolynomial A).IsHomogeneous (Fintype.card I) := by
  rw [sidePolynomial_monomials]
  apply IsHomogeneous.sum
  intro a _
  exact isHomogeneous_monomial _ (by simp)

/-- Reading the coefficient of the monomial selected by all parties recovers the tensor entry. -/
theorem coeff_sidePolynomial {R : Type*} [CommSemiring R] [Fintype I] [Fintype J]
    (A : (I → J) → R) (a : I → J) :
    (sidePolynomial A).coeff (partyExponent Finset.univ a) = A a := by
  classical
  have evalExponent (b : I → J) (i : I) (j : J) :
      partyExponent Finset.univ b (i,j) = if b i = j then 1 else 0 := by
    rw [partyExponent, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · simp [Finsupp.single_apply]
    · intro i' _ hi
      simp [hi]
    · simp
  have inj : Function.Injective (partyExponent (Finset.univ : Finset I) (J := J)) := by
    intro b c h
    funext i
    simpa [evalExponent] using DFunLike.congr_fun h (i, c i)
  simp [sidePolynomial_monomials, coeff_monomial, inj.eq_iff]

/-- The signed path program's one-hot tests and signed output imply the exact
specialization of equation (2.1) claimed in §4.3, over every coefficient ring. -/
theorem oneHotProjection_Pstar (R : Type*) [CommRing R] [Fintype P] [Fintype I] [Fintype J]
    (layout : Fin n ≃ P ⊕ (I × J)) (pins : P → Bool) (A : (I → J) → ℤ)
    (correct : ∀ a, signedCount (oneHotWord layout pins a) = A a)
    (reject : ∀ x : Fin n → Bool, (∀ u, x (layout.symm (.inl u)) = pins u) →
      (¬ ∀ i, ∃! j, x (layout.symm (.inr (i,j))) = true) → signedCount x = 0) :
    (oneHotProjection (R := R) layout pins).hom (map (Int.castRingHom R) (Pstar n)) =
      sidePolynomial (fun a => (A a : R)) := by
  classical
  let factor (x : Fin n → Bool) (v : Fin n) : MvPolynomial (I × J) R :=
    (oneHotProjection (R := R) layout pins (v, x v)).elim X C
  have product (a : I → J) :
      (∏ v, factor (oneHotWord layout pins a) v) = ∏ i, X (i, a i) := by
    rw [← layout.symm.prod_comp, Fintype.prod_sum_type, Fintype.prod_prod_type]
    simp [factor, oneHotProjection, oneHotWord, apply_ite]
  rw [map_Pstar]
  simp only [Projection.hom, pairedPolynomial, map_sum, map_mul, eval₂Hom_C, map_prod,
    eval₂Hom_X']
  change (∑ x, C (signedCount x : R) * ∏ v, factor x v) = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (oneHotWord layout pins))),
    Finset.sum_image (oneHotWord_injective layout pins).injOn, sidePolynomial]
  · exact Finset.sum_congr rfl fun a _ => by rw [correct, product]
  · intro x _ hx
    by_cases fixed : ∀ u, x (layout.symm (.inl u)) = pins u
    · have bad : ¬ ∀ i, ∃! j, x (layout.symm (.inr (i,j))) = true := by
        intro good
        obtain ⟨a, ha⟩ := exists_oneHotWord layout pins x fixed good
        exact hx (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)
      simp [reject x fixed bad]
    · obtain ⟨u, hu⟩ := not_forall.mp fixed
      rw [Finset.prod_eq_zero (Finset.mem_univ (layout.symm (.inl u))) (by
        simp [factor, oneHotProjection, hu]), mul_zero]

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeMeanClock
section
/-! # Clock and word capacity of the public incident-row label scan

The native table uses a constant number of instructions per incident record and label-bin trial.
Its costs depend on the number of records, while the integers in its comparisons depend on the
sum of their widths. These bounds keep the two dependencies separate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.MeanChoice

open TeamScales Filter

/-- A simultaneous bound for the initialization, all trial scores and the commit scans.
The alphabet factor allows the three nested loops over a candidate and an ordered bin. -/
def scanEnvelope (K cells degree Z : ℕ) : ℕ := K*(cells+1)*(degree+1)*(Z+1)^6

/-- Under the sparse Section 7.3 descriptor bounds the full label scan is strictly within the
public budget, uniformly for every positive team size. -/
theorem eventually_scanEnvelope {α : ℝ} (hα : 0 < α) (a : ℕ)
    (small : α*a < 1/10^6) (K B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r cells degree : ℕ, 1 ≤ r →
      (cells : ℝ) ≤ B*r*(n : ℝ)^(9/10 : ℝ) → (degree : ℝ) ≤ (n : ℝ)^(1/100 : ℝ) →
      (scanEnvelope K cells degree (labelCount α a n) : ℝ) < r*(n : ℝ)^(95/100 : ℝ) := by
  let e : ℝ := 9/10+1/100+4*α*a*6
  have gap : e < 95/100 := by dsimp [e]; linarith only [small]
  let C := (K:ℝ)*(B+1)*2*2^6
  filter_upwards [eventually_labelCount_power hα a 6, eventually_rpow_gap gap (C+1),
    eventually_ge_atTop 1] with n hZ hC hn
  intro r cells degree hr hv hm
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have npos := zero_lt_one.trans_le hn'
  have rpos := zero_lt_one.trans_le hr'
  have oneV : 1 ≤ r*(n:ℝ)^(9/10 : ℝ) := one_le_mul_of_one_le_of_one_le hr' (Real.one_le_rpow hn' (by norm_num))
  have hcells : (cells:ℝ)+1 ≤ (B+1)*r*(n:ℝ)^(9/10:ℝ) := by
    rw [add_mul,one_mul,add_mul]; exact add_le_add hv oneV
  have hdegree : (degree:ℝ)+1 ≤ 2*(n:ℝ)^(1/100:ℝ) := by
    rw [two_mul]; exact add_le_add hm (Real.one_le_rpow hn' (by norm_num))
  have halph : 0 < alphabet α n := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos npos _)
  have hzpos : 1 ≤ labelCount α a n := pow_pos halph a
  have hz : (labelCount α a n:ℝ)+1 ≤ 2*labelCount α a n := by
    have hz' : 1 ≤ (labelCount α a n:ℝ) := by exact_mod_cast hzpos
    linarith only [hz']
  have hz6 := pow_le_pow_left₀ (by positivity : 0 ≤ (labelCount α a n:ℝ)+1) hz 6
  rw [mul_pow] at hz6
  calc
    _ = (K:ℝ)*((cells:ℝ)+1)*((degree:ℝ)+1)*((labelCount α a n:ℝ)+1)^6 := by
      simp [scanEnvelope]
    _ ≤ K*((B+1)*r*(n:ℝ)^(9/10:ℝ))*(2*(n:ℝ)^(1/100:ℝ))*(2^6*(n:ℝ)^(4*α*a*(6:ℕ))) := by
      gcongr
      exact hz6.trans (mul_le_mul_of_nonneg_left hZ (by positivity))
    _ = r*(C*(n:ℝ)^e) := by dsimp [e,C]; rw [Real.rpow_add npos,Real.rpow_add npos]; ring
    _ < r*((C+1)*(n:ℝ)^e) := by gcongr; exact lt_add_one _
    _ ≤ _ := mul_le_mul_of_nonneg_left hC rpos.le

/-- The chosen team word width can hold any fixed polynomial in the address scale,
uniformly over all team sizes. -/
theorem eventually_polynomial_word (d : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ r w : ℕ, 1 ≤ r →
    logWidth r n ^ 2 ≤ w → (2*n*r)^d < 2^w := by
  filter_upwards [eventually_ge_atTop (2^(d+1))] with n hn
  intro r w hr hw
  have hex : logWidth r n = Nat.clog 2 (2*n*r) := by
    unfold logWidth; rw [← Real.natCeil_logb_natCast]; norm_cast
  have hm : n ≤ 2*n*r := (by omega : n ≤ 2*n).trans (Nat.le_mul_of_pos_right _ hr)
  have hx : 2*n*r ≤ 2^logWidth r n := by rw [hex]; exact Nat.le_pow_clog (by decide) _
  have hd : d < logWidth r n := by
    have he := (hn.trans hm).trans hx
    exact Nat.lt_of_succ_le ((pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp he)
  calc
    _ ≤ (2^logWidth r n)^d := Nat.pow_le_pow_left hx _
    _ = 2^(logWidth r n*d) := (pow_mul ..).symm
    _ < 2^(logWidth r n^2) := by rw [sq]; exact Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_left hd (by omega))
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hw

/-- All ordinary natural operands of the label score and any polynomial base address fit a
single permitted team word. The bound includes every directed bin and every data bin. -/
theorem eventually_label_word {α ξ : ℝ} (hα : 0 < α) (a : ℕ) (small : α*a < 1/10^6)
    (hξ : 0 ≤ ξ) (K d : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ r R w base : ℕ, 1 ≤ r → R ≤ n →
    logWidth r n^2 ≤ w → base ≤ (2*n*r)^d →
    let W := exterior ξ r n*R
    let Z := labelCount α a n
    base + K*(W+1)^2*(Z+1)^6 < 2^w := by
  filter_upwards [eventually_labelCount_power hα a 1, eventually_polynomial_word (max d 11 + 1),
    eventually_ge_atTop (max K 1)] with n hZ word hn
  intro r R w base hr hR hw hb W Z
  have hn' : 1 ≤ n := (le_max_right ..).trans hn
  have hone : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
  have hlabel : Z ≤ n := by
    have h := hZ.trans (Real.rpow_le_rpow_of_exponent_le hone (show 4*α*a*(1:ℕ) ≤ 1 by norm_num only [Nat.cast_one,mul_one]; linarith only [small]))
    simpa using h
  have hfloor : width n (1-ξ) ≤ n := by
    apply Nat.floor_le_of_le
    simpa using (Real.rpow_le_rpow_of_exponent_le hone (show 1-ξ ≤ 1 by linarith only [hξ]))
  let x := 2*n*r
  have hrn : 1 ≤ n*r := Nat.mul_pos hn' hr
  have hnr : n ≤ n*r := Nat.le_mul_of_pos_right n hr
  have hx : 2 ≤ x := by dsimp [x]; rw [Nat.mul_assoc]; omega
  have hW : W+1 ≤ x^2 := by
    have h : W ≤ (n*r)*n := by dsimp [W,exterior]; calc
      r*width n (1-ξ)*R ≤ r*n*n := by gcongr
      _ = _ := by ring
    have hh := (Nat.mul_le_mul_left (n*r) hnr)
    dsimp [x]; rw [Nat.mul_assoc 2 n r,sq]; nlinarith only [h,hh,hrn,pow_pos (show 0 < n*r from hrn) 2]
  have hZx : Z+1 ≤ x := by dsimp [x]; rw [Nat.mul_assoc]; omega
  have hk : K ≤ x := by have := (le_max_left K 1).trans hn; dsimp [x]; rw [Nat.mul_assoc]; omega
  have hcalc : K*(W+1)^2*(Z+1)^6 ≤ x^11 := calc
    _ ≤ x*(x^2)^2*x^6 := by gcongr
    _ = _ := by ring
  have hxd := Nat.pow_le_pow_right (by omega : 0 < x) (le_max_left d 11)
  have hxv := Nat.pow_le_pow_right (by omega : 0 < x) (le_max_right d 11)
  calc
    _ ≤ x^(max d 11)+x^(max d 11) := Nat.add_le_add (hb.trans hxd) (hcalc.trans hxv)
    _ ≤ x^(max d 11+1) := by rw [pow_succ,← Nat.mul_two]; exact Nat.mul_le_mul_left _ hx
    _ < _ := word r w hr hw

end Cube.MeanChoice

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingDemand
section
/-!
# Incidence of shared lists and literal deliveries

In §8.3, lists assigned to a single team are read locally and do not need a
physical transmission. Every other list or delivery is routed once. The team
weight of §8.2 pays for both incident ends of shared lists and all incoming
deliveries. Proposition 7.2 pays for outgoing literal data separately.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Routing

open Filter TeamScales

variable {R : ℕ} {Item : Type*} [Fintype Item]

/-- Total width of descriptors with the given ordered source and destination. -/
def orderedWidth (src dst : Item → Fin R) (bits : Item → ℕ) (u v : Fin R) : ℕ :=
  ∑ i, if src i = u ∧ dst i = v then bits i else 0

/-- The unordered list at each pair concatenates both orientations. -/
def combinedWidth (src dst : Item → Fin R) (bits : Item → ℕ) (u v : Fin R) : ℕ :=
  orderedWidth src dst bits u v + orderedWidth src dst bits v u

/-- Bits paid for at one specified endpoint, restricting to a class of descriptors. -/
def teamBits (endpoint : Item → Fin R) (bits : Item → ℕ) (kind : Item → Bool) (u : Fin R) : ℕ :=
  ∑ i, if kind i ∧ endpoint i = u then bits i else 0

private theorem oneEnd (src dst : Item → Fin R) (bits : Item → ℕ) (u : Fin R) :
    ∑ v, orderedWidth src dst bits u v = ∑ i, if src i = u then bits i else 0 := by
  simp only [orderedWidth]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : src i = u <;> simp [h, eq_comm]

private theorem splitTeamBits (ep : Item → Fin R) (bits : Item → ℕ) (data : Item → Bool)
    (u : Fin R) : (∑ i, if ep i = u then bits i else 0) =
      teamBits ep bits (!data ·) u + teamBits ep bits data u := by
  rw [teamBits, teamBits, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases data i <;> simp

/-- Raw incidence overestimates the actual traffic, since co-located data
and co-located shared lists disappear from the physical blocks. -/
theorem incidence_le (src dst : Item → Fin R) (bits : Item → ℕ) (data : Item → Bool)
    (u : Fin R) :
    ∑ v, demand (combinedWidth src dst bits) u v ≤
      teamBits src bits (!data ·) u + teamBits dst bits (!data ·) u +
        teamBits dst bits data u + teamBits src bits data u := by
  have reverse (v : Fin R) : orderedWidth src dst bits v u = orderedWidth dst src bits u v := by
    simp [orderedWidth, and_comm]
  calc
    _ ≤ ∑ v, (orderedWidth src dst bits u v + orderedWidth dst src bits u v) := by
      apply Finset.sum_le_sum
      intro v _
      rw [← reverse v]
      by_cases hu : u = v
      · simp [demand, hu]
      · rcases le_total u v with huv | hvu
        · simp [demand, hu, min_eq_left huv, max_eq_right huv, combinedWidth]
        · simp [demand, hu, min_eq_right hvu, max_eq_left hvu, combinedWidth, add_comm]
    _ = _ := by
      rw [Finset.sum_add_distrib, oneEnd, oneEnd, splitTeamBits src bits data, splitTeamBits dst bits data]
      omega

/-- Adding the two or three allowed literal fields preserves the incidence
budget required by (8.2), uniformly over all team sizes and descriptor lists. -/
theorem eventually_incidence {ξ α : ℝ} (hlit : ξ < α / 3) :
    ∀ᶠ n : ℕ in atTop, ∀ (r : ℕ) (src dst : Item → Fin R) (bits : Item → ℕ)
      (data : Item → Bool) (u : Fin R),
      256 * (teamBits src bits (!data ·) u + teamBits dst bits (!data ·) u +
        teamBits dst bits data u) ≤ exterior ξ r n →
      teamBits src bits data u ≤ 3 * r * literal α n →
      ∑ v, demand (combinedWidth src dst bits) u v ≤ exterior ξ r n / 64 := by
  filter_upwards [eventually_literals_le hlit 768] with n hn
  intro r src dst bits data u assigned outgoing
  have ho : 256 * teamBits src bits data u ≤ exterior ξ r n := calc
    _ ≤ 256 * (3*r*literal α n) := Nat.mul_le_mul_left _ outgoing
    _ = 768*r*literal α n := by ring
    _ ≤ _ := hn r
  have hi := incidence_le src dst bits data u
  omega

end Routing

end BorderVNP
end Computability
end OAI
end
