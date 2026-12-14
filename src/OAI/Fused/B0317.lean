-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0302
import OAI.Computability.BorderVNP.CrossingStageChecker
import OAI.Fused.B0180x1
import OAI.Fused.B0131x3
import OAI.Fused.B0192x2

-- SOURCE OAI.Computability.BorderVNP.CrossingFusionAtLength
section
/-!
# The all-length signed side projections in Section 4.3

Use one polynomial in `q = 2^m` for the source length needed to check all the paths and
output variables of an oriented side. Choosing `m = ⌊c₁ log₂ n⌋` with a single absolute
`c₁ > 0` makes that length available at every sufficiently large `n`. The two extra bridge
ports accommodate rounding each binary field separately. All the chosen states, layouts
and Boolean checkers are independent of the coefficient field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

universe u

open Filter VPVNP
open FusionStage

private noncomputable def localCheckers {m D : ℕ} (w : WireStates (leastEnergy m) (2^m))
    (left : Bool) (o : Fin D → Bool) : Checkers w left o := fun i =>
  checker w (i.val*leastEnergy m) (!(o i.rev)) (if o i.rev then left else !left)

/-- Every orientation of either side is a variable-or-scalar specialization over any
coefficient ring once the source has room for the weighted Boolean verifier. -/
theorem side_projection_at_sourceCap {n m D p : ℕ} (w : WireStates (leastEnergy m) (2^m))
    (addr : CutBit D (2*leastEnergy m) (stateCountAt (D*leastEnergy m)) ↪ Fin p × Fin m)
    (left : Bool) (o : Fin D → Bool) (hD : D ≤ m) (hp : p ≤ 2^m) (hH : 2*leastEnergy m ≤ 2^m)
    (hn : sourceCap (2^m) ≤ n) (R : Type u) [CommRing R] :
    ∃ φ : Projection R (Fin n × Bool) ((Fin D ⊕ Fin p) × Fin (2^m)),
      φ.hom (MvPolynomial.map (Int.castRingHom R) (Pstar n)) =
        sidePolynomial (binarySideTensor R w addr left o) := by
  let B := checkerCap (2^m)
  let f := localCheckers w left o
  obtain ⟨F⟩ := exists_fullFrame f addr
  have hlocal (i : Fin D) : (f i).guesses ≤ B ∧ (f i).frame.size ≤ B :=
    checker_stage_budget w (i.val*leastEnergy m) _ _ hD Nat.lt_two_pow_self.le hH
      (Nat.mul_le_mul_right _ i.isLt.le)
  obtain ⟨hr, ht', hs⟩ := side_resources f addr hD hp hH hlocal F.size_le
  have ht : Fintype.card (Labels D p m) ≤ fullCap B := by
    simpa only [Labels, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Nat.add_comm ((D+p)*2^m) D] using ht'
  exact projection_at_length R f addr F (fullCap B) n hr ht hs hn

/-- Concrete signed side projections at a fixed length, including the complete Boolean
frame, the weighted-CNF projection and all gate, label and certificate budgets. -/
theorem binarySideProjections_at_sourceCap {n m D : ℕ} (hm : 0 < m) (hD : D ≤ m)
    (hp : bridgePorts m D + 2 ≤ 2^m) (hH : 2*leastEnergy m ≤ 2^m)
    (hn : sourceCap (2^m) ≤ n) (K : Type u) [Field K] : HasBinarySideProjections K n m D := by
  obtain ⟨w⟩ := exists_wireStates (leastEnergy m) (2^m) (leastEnergy_spec m).1 (leastEnergy_spec m).2
  let addr := cutBitAddress (binary_capacity hm hD)
  exact ⟨w, addr, fun o => side_projection_at_sourceCap w addr true o hD hp hH hn K⟩

/-- One absolute choice of the logarithmic bit width works for every fixed direction
constant, every sufficiently large source length and all fields. -/
theorem exists_width_binarySideProjections :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ ∀ c₀ : ℝ, 0 < c₀ → ∀ᶠ n : ℕ in atTop,
      ∀ (K : Type u) [Field K], HasBinarySideProjections K n (width c₁ n) (directions c₀ (width c₁ n)) := by
  obtain ⟨c₁, hc₁, hc₁', hfit⟩ := fits_source_length_of_polynomial
    (bits := fun m => sourceCap (2^m)) sourceCap_polynomial (Filter.Eventually.of_forall fun _ => le_rfl)
  refine ⟨c₁, hc₁, hc₁', ?_⟩
  intro c₀ hc₀
  filter_upwards [hfit, (tendsto_width hc₁).eventually eventually_initial_table_le,
    eventual_layout_dimensions hc₀ hc₁ hc₁'] with n hn hH hd
  let m := width c₁ n
  let D := directions c₀ m
  let p := bridgePorts m D + 2
  obtain ⟨hm, hlarge, hD, hp, _, _, _⟩ := hd
  change 441 ≤ D at hlarge
  change (p : ℝ) ≤ 21/20 * Real.sqrt D at hp
  have hroot : 21 ≤ Real.sqrt D := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hlarge)
  have hpd : p ≤ D := by
    apply (Nat.cast_le (α := ℝ)).mp
    calc
      _ ≤ 21/20 * Real.sqrt D := hp
      _ ≤ Real.sqrt D * Real.sqrt D := mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt (Nat.cast_nonneg _)
  intro K _
  exact binarySideProjections_at_sourceCap hm hD ((hpd.trans hD).trans Nat.lt_two_pow_self.le) hH.2 hn K

/-- An approximation at the common length now produces the paid antipodal identity without
any assumption of side-program availability. -/
theorem exists_width_paidIdentity_of_small_approximation :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ ∀ c₀ : ℝ, 0 < c₀ → 6*c₀^2 < 1/500 → ∀ᶠ n : ℕ in atTop,
      let m := width c₁ n
      let D := directions c₀ m
      ∀ (K : Type u) [Field K] (s : ℕ), (s : ℝ) ≤ (2:ℝ)^(1/100 * (m * Real.sqrt D)) →
        geometricApprox n s (MvPolynomial.map (Int.castRingHom K) (Pstar n)) →
        2 ≤ D ∧ ∃ t : ℕ, 0 < t*m ∧ Nonempty (PaidIdentity K D (t*m)) := by
  obtain ⟨c₁, h₁, h₁', hproj⟩ := exists_width_binarySideProjections.{u}
  refine ⟨c₁, h₁, h₁', ?_⟩
  intro c₀ h₀ hsmall
  filter_upwards [hproj c₀ h₀, eventually_paidIdentity_of_small_approximation.{u} h₀ h₁ h₁' hsmall]
    with n hp h
  dsimp only at h ⊢
  intro K inst s hs ha
  exact h K (hp K) s hs ha

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RateCrossing
section
/-! # The actual shortening argument at the quantitative rate

The signed coefficient queries and the paid crossing come from the gate and
projection constructions in §4. For each ground characteristic only the
stretch implication of Theorem 3.2 is needed in the deduction below. Its
exponent is allowed to depend on the individual identity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Rate

open Filter BorderVNP.Crossing MvPolynomial
universe u

/-- The border stretch assertion of §3 for the algebraic closure of a prime field.
The wire configuration, widths and tables are all part of the paid identity. -/
def PrimeFieldStretch (K : Type) [Field K] : Prop :=
  ∀ D ≥ 2, ∀ m > 0, Nonempty (PaidIdentity (AlgebraicClosure K) D m) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, (2 : ℝ)^((n : ℝ)^ε) ≤
      borderSize n (map (Int.castRingHom (AlgebraicClosure K)) (Pstar n))

/-- A single absolute rate constant works for all characteristics satisfying §3.2.
Every exceptional length is tested using the actual degree-projected image closure
and yields the concrete signed-table shortening of §4. -/
theorem absolute_ground_rate :
    ∃ c : ℝ, 0 < c ∧ ∀ (K : Type) [Field K], PrimeFieldStretch K →
      ∀ᶠ n : ℕ in atTop, rate c n ≤ borderSize n (map (Int.castRingHom K) (Pstar n)) := by
  obtain ⟨c₁, hc₁, _, hcross⟩ := exists_width_paidIdentity_of_small_approximation.{0}
  let c₀ : ℝ := 1/100
  let c₂ : ℝ := 1/100
  let c := crossingConstant c₀ c₁ c₂
  have h₀ : 0 < c₀ := by norm_num [c₀]
  have h₂ : 0 < c₂ := by norm_num [c₂]
  have hall := hcross c₀ h₀ (by norm_num [c₀])
  have perField (K : Type) [Field K] (hK : PrimeFieldStretch K) :
      ∀ᶠ n : ℕ in atTop, rate c n ≤ borderSize n (map (Int.castRingHom K) (Pstar n)) := by
    let s (n : ℕ) := borderSize n (map (Int.castRingHom K) (Pstar n))
    apply eventual_rate_of_single_shortening h₀ hc₁ h₂ s (HasProfileShortening (AlgebraicClosure K))
    · filter_upwards [hall] with n hsmall
      intro hn
      have ha := borderSize_spec n (map (Int.castRingHom K) (Pstar n))
      have he : (algebraMap K (AlgebraicClosure K)).comp (Int.castRingHom K) =
        Int.castRingHom (AlgebraicClosure K) := Subsingleton.elim ..
      simp only [BorderApprox, MvPolynomial.map_map, he] at ha
      obtain ⟨hd,t,ht,hpaid⟩ := hsmall (AlgebraicClosure K) (s n) hn ha
      exact (hasProfileShortening_iff_paid _).mpr ⟨_,hd,_,ht,hpaid⟩
    · intro hs
      obtain ⟨D,hD,m,hm,hi⟩ := (hasProfileShortening_iff_paid _).mp hs
      obtain ⟨ε,hε,hbound⟩ := hK D hD m hm hi
      refine ⟨ε,hε,?_⟩
      filter_upwards [hbound] with n hn
      have he : (algebraMap K (AlgebraicClosure K)).comp (Int.castRingHom K) =
        Int.castRingHom (AlgebraicClosure K) := Subsingleton.elim ..
      have eq := borderSize_map (E := AlgebraicClosure K) n (map (Int.castRingHom K) (Pstar n))
      rw [MvPolynomial.map_map, he] at eq
      exact hn.trans_eq (congrArg Nat.cast eq)
  exact ⟨c,crossingConstant_pos h₀ hc₁ h₂,perField⟩

/-- The uniform field conclusion specializes the same absolute coefficient to the
rational prime field and to each positive-characteristic prime field. -/
theorem uniform_rate_of_border_stretch
    (hzero : PrimeFieldStretch ℚ)
    (hpos : ∀ q : ℕ, ∀ hq : q.Prime, letI : Fact q.Prime := ⟨hq⟩; PrimeFieldStretch (ZMod q)) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ (F : Type u) [Field F] [CharP F q],
      rate c n ≤ borderSize n (map (Int.castRingHom F) (Pstar n)) := by
  obtain ⟨c,hc,perField⟩ := absolute_ground_rate
  refine ⟨c,hc,uniform_of_prime_fields Pstar id c (perField ℚ hzero) ?_⟩
  intro q hq
  let : Fact q.Prime := ⟨hq⟩
  exact perField (ZMod q) (hpos q hq)

end Rate

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalUniformResources
section
/-! # Simultaneous asymptotic room for the native reader

The polynomial ceiling is chosen before the ground field, length and circuit.
Every fixed polynomial in this ceiling fits inside one stretched-exponential
batch, including the serialized pin, fixed program, row advice and entry ticks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial VPVNP Filter
open scoped Classical

universe u v

variable {K : Type v} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]

theorem ReaderInputs.mono {G : PaidIdentity K D m} {aux : ι → K} {q k s : ℕ}
    {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField G aux q k s ord}
    {chart : AdvisedBranch R} {teams r bits T U : ℕ}
    (h : ReaderInputs chart teams r bits T) (htu : T ≤ U) : ReaderInputs chart teams r bits U :=
  ⟨h.parameters.trans htu, h.degrees.trans htu, h.monomials.trans htu,
    h.fieldBits.trans htu, h.gates.trans htu, h.labels.trans htu, h.multiplicities.trans htu⟩

/-- A polynomial in the entire Section 9 advice parameter fits below the
batch count with the exact roundings, even when the candidate size varies. -/
theorem polynomial_at_adviceScale_lt_batch {σ ρ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ)
    {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    ∀ᶠ n : ℕ in atTop, f (adviceScale σ ρ n) < stretch ρ n := by
  obtain ⟨A,C,bound⟩ := hf.exists_global_bound
  filter_upwards [advice_polynomial_lt_batch hσ hσρ (A*2^C) C, eventually_ge_atTop 1]
    with n hr hn
  let M := adviceScale σ ρ n
  have hM : 1 ≤ M := by dsimp [M,adviceScale]; omega
  calc
    f M ≤ A*(M+1)^C := bound M
    _ ≤ A*(2*M)^C := Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) _)
    _ = A*2^C*M^C := by rw [mul_pow]; ring
    _ < _ := hr

/-- Select one polynomial ceiling that covers the number of physical teams,
the word and tally widths, and all numerical inputs of the actual reader.
These choices precede the field, finite chart and distinguished pin. -/
theorem eventually_reader_inputs (q : ℕ) [CharP K q] (G : PaidIdentity K D m) (aux : ι → K)
    {σ ρ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ) (physical : ℕ → ℕ) {W e : ℕ}
    (hphysical : ∀ᶠ n : ℕ in atTop, physical n ≤ W*(adviceScale σ ρ n+1)^e) :
    ∃ ceiling : ℕ → ℕ, PolynomiallyBounded ceiling ∧
      (∀ A C : ℕ, ∀ᶠ n : ℕ in atTop, A*(ceiling (adviceScale σ ρ n)+1)^C < stretch ρ n) ∧
      ∀ᶠ n : ℕ in atTop, let T := ceiling (adviceScale σ ρ n)
        physical n ≤ T ∧ ∀ k, k+1 = n → ∀ s ≤ stretch σ n, ∀ teams ≤ physical n,
        ∀ multBits ≤ physical n,
        ∀ (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (F : Type u) [Field F] [CharP F q],
          BorderApprox (k+1) s (map (Int.castRingHom F) (Pstar (k+1))) →
          ∃ (R : CommonField G aux q k s ord) (chart : AdvisedBranch R),
            ReaderInputs chart teams (stretch ρ n) multBits T := by
  obtain ⟨A,C,chooseData⟩ := common_reader_inputs.{u,v} q G aux
  let room (M : ℕ) := 3*(M+1) + W*(M+1)^e
  let ceiling (M : ℕ) := A*(room M+1)^C + room M
  have h1 := PolynomiallyBounded.id.add (.const 1)
  have hroom : PolynomiallyBounded room := ((PolynomiallyBounded.const 3).mul h1).add
    ((PolynomiallyBounded.const W).mul (h1.pow e))
  have hc : PolynomiallyBounded ceiling :=
    ((PolynomiallyBounded.const A).mul ((hroom.add (.const 1)).pow C)).add hroom
  refine ⟨ceiling,hc,fun A' C' => polynomial_at_adviceScale_lt_batch hσ hσρ
    ((PolynomiallyBounded.const A').mul ((hc.add (.const 1)).pow C')),?_⟩
  filter_upwards [hphysical] with n hphys
  let M := adviceScale σ ρ n
  have hr : physical n ≤ room M := hphys.trans (Nat.le_add_left _ _)
  have ht : room M ≤ ceiling M := Nat.le_add_left _ _
  refine ⟨hr.trans ht,?_⟩
  intro k hk s hs teams hteams mb hmb ord F _ _ hp
  have hm : 2*(k+1)+s+1 ≤ room M := by dsimp [room,M,adviceScale]; omega
  have hlog : Nat.clog 2 (stretch ρ n+1) ≤ room M := by dsimp [room,M,adviceScale]; omega
  obtain ⟨R,chart,hchart⟩ := chooseData k s teams (stretch ρ n) mb (room M)
    hm (hteams.trans hr) hlog (hmb.trans hr) ord F hp
  exact ⟨R,chart,hchart.mono (Nat.le_add_right _ _)⟩

/-- Ruling out the floored candidate circuit at every sufficiently large
length gives the stretch theorem's real-valued inequality for those lengths. -/
theorem stretch_bound_of_exclusion (F : Type*) [Field F] (σ : ℝ)
    (excluded : ∀ᶠ n : ℕ in atTop,
      ¬ BorderApprox n (stretch σ n) (map (Int.castRingHom F) (Pstar n))) :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ)^((n : ℝ)^σ) ≤ borderSize n (map (Int.castRingHom F) (Pstar n)) := by
  filter_upwards [excluded] with n h
  by_contra! hsmall
  exact h (borderSize_le_iff.mp (Nat.le_floor hsmall.le))

end Diagonal

end BorderVNP
end Computability
end OAI
end
