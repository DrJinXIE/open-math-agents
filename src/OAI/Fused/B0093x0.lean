-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.LinearAlgebra.MatrixMultiplication.AuxiliarySeparation.Spectrum.MultiplicativeStates
import OAI.LinearAlgebra.MatrixMultiplication.AuxiliarySeparation.Spectrum.StateObstruction
import OAI.LinearAlgebra.SpectralBooks.Spectrum
import OAI.Fused.B0059
import OAI.Fused.B0039
import OAI.Fused.B0051
import OAI.Fused.B0088
import OAI.Fused.B0053
import OAI.LinearAlgebra.SpectralBooks.RawPriceTransport
import OAI.Fused.B0044
import OAI.LinearAlgebra.SpectralBooks.PriceOrdinary
import OAI.Fused.B0052
import OAI.Fused.B0036

-- SOURCE OAI.LinearAlgebra.SpectralBooks.ComparisonStates
section
/-! # A spectral point from absence of additive compression

We apply the compact state-space construction with a zero detector. The
resulting multiplicative state takes nonnegative real values, so it defines a
point of the normalized spectrum.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.AuxiliarySeparation

/-- A bounded Strassen preorder which cannot absorb a positive scalar into an
additive catalyst admits a normalized monotone semiring homomorphism. -/
theorem spectralPoint_of_no_compression {S : Type*} [CommSemiring S] [Preorder S]
    (R : S → ℕ) (hzero : ∀ x : S, 0 ≤ x) (hbound : ∀ x : S, x ≤ (R x : S))
    (hadd : ∀ a b c d : S, a ≤ b → c ≤ d → a + c ≤ b + d)
    (hmul : ∀ z a b : S, a ≤ b → z * a ≤ z * b)
    (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    (hno : ∀ (D : S) (m : ℕ), 0 < m → ¬ D + (m : S) ≤ D) :
    (normalizedSpectrum ((· ≤ ·) : S → S → Prop)).Nonempty := by
  have hstates := normalizedStates_nonempty_of_no_catalyst R 0 0 hzero hbound hadd
    (fun D s m hm => by simpa only [Nat.cast_zero, zero_mul, add_zero] using hno D m hm)
  have hdom (z x : S) : z * x ≤ (R x : S) * z :=
    (hmul z _ _ (hbound x)).trans_eq (mul_comm _ _)
  obtain ⟨f, hf, hfbound, _⟩ :=
    exists_monotone_semiringHom_of_normalizedStates R 0 0 hunit hmul hdom (by simpa only [Nat.cast_zero] using hstates)
  refine ⟨fun x => ⟨f x, (hfbound x).1⟩, ?_⟩
  exact ⟨Subtype.ext (map_zero f), Subtype.ext (map_one f),
    fun x y => Subtype.ext (map_add f x y), fun x y => Subtype.ext (map_mul f x y),
    fun _ _ h => hf h⟩

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.GroundFieldComparison
section
/-!
# Strict spectral comparison over every field

Adjoin the comparison `y ≤ x` to the restriction order. A normalized spectral
point for the enlarged order would contradict the strict price gap. The state
existence theorem therefore supplies a compression in that order, which pays
for the tensor powers in the original order.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped NNReal

/-- Strict separation by all spectral points forces one uniform comparison for
all positive powers. Boundedness by naturals and the unit lower bound on
nonzero elements are the rank hypotheses in Strassen's restriction semiring. -/
theorem powerComparison_of_spectral_lt {S : Type*} [CommSemiring S] [Preorder S]
    [IsOrderedAddMonoid S] [IsOrderedMonoid S] (hzero : ∀ z : S, 0 ≤ z)
    (hbound : ∀ z : S, ∃ n : ℕ, z ≤ (n : S)) (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    {x y : S} (hy : y ≠ 0)
    (hgap : ∀ f : normalizedSpectrum ((· ≤ ·) : S → S → Prop), f.val x < f.val y) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → x ^ n ≤ C • y ^ n := by
  classical
  by_contra hnone
  let R (a : S) : ℕ := (hbound a).choose
  have hno (D : S) (m : ℕ) (hm : 0 < m) : ¬ TradeLE x y (D + m) D :=
    fun h => hnone (powerComparison_of_tradeCompression hzero hbound (hunit y hy) hm h)
  obtain ⟨f, hf⟩ := @spectralPoint_of_no_compression S _ (tradePreorder x y) R
    (fun a => TradeLE.of_le (hzero a)) (fun a => TradeLE.of_le (hbound a).choose_spec)
    (fun _ _ _ _ h g => TradeLE.add h g) (fun z _ _ h => TradeLE.mul_left z h)
    (fun z hz => TradeLE.of_le (hunit z hz)) hno
  have point : f ∈ normalizedSpectrum ((· ≤ ·) : S → S → Prop) :=
    ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, fun a b h => hf.2.2.2.2 a b (TradeLE.of_le h)⟩
  exact (hgap ⟨f, point⟩).not_ge (hf.2.2.2.2 y x (TradeLE.reversed x y))

namespace SiteTensor

universe v
variable (I K : Type*) [Fintype I] [Nonempty I] [Field K]

/-- Strict comparison in Proposition 2.1, for local linear restriction of
actual finite tensors, over the given ground field. -/
theorem strictSpectralComparison : StrictSpectralComparison.{v} I K :=
  fun _ _ _ hy hgap => powerComparison_of_spectral_lt zero_le_tensor exists_le_natCast
    (fun _ => one_le_of_ne_zero) hy hgap

/-- The finite-family ordinary-sum expansion now has no external
strict-comparison hypothesis. -/
theorem expandedStrictComparison :
    ExpandedStrictComparison (Set.range (logPoint.{v} (I := I) (K := K)))
      (fun x y => classOfProduct x ≤ classOfProduct y) ClassOrdinarySum :=
  expandedStrictComparison_of_strict (strictSpectralComparison I K)

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpectralExtension
section
/-!
# Selecting a normalized spectral point in a one-party extension

In the finite interpolation argument of the circuit dichotomy, a monomial
specifies old tensors and wires to a newly added party. Its prescribed log
value bounds the old log prices after contraction at that party. The bound is
sharp on the submonoid where the two wire multiplicities agree. This file
proves the separation step. The same spectral point realizes all the sharp
bounds and simultaneously respects the upper bounds on the other monomials.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped BigOperators NNReal
noncomputable section

section

variable {M T : Type*} [AddCommMonoid M] [AddCommMonoid T]

/-- Pull expanded strict comparison back to formal products of generators.
The ordinary summands live in the target format and are bounded by local
linear images of the indicated products. -/
private theorem comparison_on_generators
    {E : Type*} (F : E → T →+ ℝ) (eval : M →+ T)
    {res : T → T → Prop} {ordinary : T → (L : ℕ) → (Fin L → T) → Prop}
    (h : ExpandedStrictComparison (Set.range F) res ordinary) :
    ExpandedStrictComparison (Set.range fun f ↦ (F f).comp eval) Eq
      (fun x L y ↦ ∃ z : Fin L → T, ordinary (eval x) L z ∧ ∀ l, res (z l) (eval (y l))) := by
  intro J x y hj cover
  obtain ⟨k, hk, hi⟩ := h (eval x) (eval ∘ y) hj (by
    rintro _ ⟨f,rfl⟩
    exact cover _ ⟨f, rfl⟩)
  refine ⟨k, hk, fun n hn ↦ ?_⟩
  obtain ⟨L, hL, hcount, z, hsum, words⟩ := hi n hn
  choose w hw using words
  refine ⟨L, hL, hcount, fun l ↦ ∑ t, y (w l t), ?_, fun l ↦ ⟨w l, rfl⟩⟩
  exact ⟨z, by simpa using hsum, fun l ↦ by simpa using hw l⟩

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nontrivial I] [Field K]

/-- Spectral interpolation from the contraction estimates. The hypothesis on
`cost` for ordinary sums is the old spectral point's direct-sum bound after
contracting the new party. In the interval interpolation application, `G`
contains the old tensors, the full diagonal, and the balanced two-wire supply. -/
theorem spectral_extension_of_contraction_bounds
    (eval : M →+ NonzeroProduct.{v} I K) (target : M →+ ℝ) (G : AddSubmonoid M)
    (cost : NonzeroProduct.{v} I K → ℝ)
    (hmono : ∀ {x y}, classOfProduct x ≤ classOfProduct y → cost x ≤ cost y)
    (upper : ∀ x, cost (eval x) ≤ target x)
    (sharp : ∀ x ∈ G, target x ≤ cost (eval x))
    (nneg : ∀ x, 0 ≤ target x)
    (cost_sum : ∀ (x L z), ClassOrdinarySum x L z →
      ∃ l, cost x ≤ cost (z l) + Real.logb 2 L)
    (u : M) (hu : u ∈ G) (h1 : target u = 1)
    (hu1 : ∀ f, logPoint.{v} (I := I) (K := K) f (eval u) = 1) :
    ∃ f, (∀ x, logPoint.{v} (I := I) (K := K) f (eval x) ≤ target x) ∧
      ∀ x ∈ G, logPoint f (eval x) = target x := by
  classical
  let E := normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop)
  let : CompactSpace E := isCompact_iff_compactSpace.mp isCompact_spectrum
  let : Nonempty E := (spectrum_nonempty.{v} I K).to_subtype
  let F (f : E) : M →+ ℝ := (logPoint f).comp eval
  have cont (x : M) : Continuous (fun f ↦ F f x) :=
    continuous_spectralLogHom unit_le_nonzeroClass (eval x)
  have pos (f : E) (x : M) : 0 ≤ F f x := spectralLogHom_nonneg unit_le_nonzeroClass f _
  let ord (x : M) (L : ℕ) (y : Fin L → M) := ∃ z : Fin L → NonzeroProduct.{v} I K,
    ClassOrdinarySum (eval x) L z ∧ ∀ l, classOfProduct (z l) ≤ classOfProduct (eval (y l))
  have compare : ExpandedStrictComparison (Set.range F) Eq ord := @comparison_on_generators M (NonzeroProduct.{v} I K) _ _ E
    (logPoint (I := I) (K := K)) eval (fun x y ↦ classOfProduct x ≤ classOfProduct y)
    ClassOrdinarySum (expandedStrictComparison I K)
  obtain ⟨f, c, _, hle, heq⟩ := select_spectral_price_of_finite_comparison F target G 0 u
    cont pos nneg hu (h1 ▸ zero_lt_one) (fun f ↦ ⟨u, (hu1 f).symm ▸ zero_lt_one⟩) (by
      intro x hx J y cover
      obtain ⟨j, _⟩ := cover (Classical.choice inferInstance)
      refine finite_comparison_of_ordinary_sum (spectrum := Set.range F) (restricts := Eq)
        (ordinarySum := ord) (fun {j} ↦ @compare j) target (fun he ↦ (congrArg target he).le)
        (C := 1) zero_le_one ?_ (Fin.pos j) y ?_
      · intro n L Y _ hord
        obtain ⟨z, hsum, hz⟩ := hord
        obtain ⟨l, hl⟩ := cost_sum _ _ _ hsum
        have htarget := sharp (n • (0 + x)) (G.nsmul_mem (show 0 + x ∈ G by simpa) n)
        have hh := (hmono (hz l)).trans (upper _)
        exact ⟨l, by simpa only [one_mul] using htarget.trans (hl.trans (add_le_add_left hh _))⟩
      · rintro _ ⟨q, rfl⟩
        exact cover q)
  have hc : c = 1 := by
    have h := heq u hu
    change c * logPoint f (eval u) = target u at h
    simpa [hu1, h1] using h
  exact ⟨f, fun x ↦ by simpa [hc, F] using hle x, fun x hx ↦ by simpa [hc, F] using heq x hx⟩

end SiteTensor
end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.CrossingPacket
section
/-!
# Straightening one packet of crossing wires

When every normalized point assigns the crossing a value at most the larger
of the two noncrossing pairings, a direct sum gives a strict comparison even
at points where the crossing saturates the four-point inequality. Expansion
of a power trades the crossing packet for two side pairings whose widths
add to the original packet width.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped BigOperators NNReal Classical
noncomputable section

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

/-- The source classes `X,A,B` may be any three nonzero tensors. For the
four marked sites they are respectively the crossing and the two side
pairings, each initially of width one. -/
theorem exists_relative_packet (X A B : TensorClass.{v} I K) (hX : X ≠ 0)
    (hA : A ≠ 0) (hB : B ≠ 0)
    (four : ∀ f : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop),
      f.val X ≤ max (f.val A) (f.val B)) {σ : ℝ} (hσ : 0 < σ) :
    ∃ b : ℕ, 0 < b ∧ ∀ R : Raw.{v} I K, ofRaw R = X^b →
      ∃ L : ℕ, (L:ℝ) ≤ (2:ℝ)^(σ*b) ∧ ∃ z : Fin L → (∀ i, R.Leg i) → K,
        R.coeff = ∑ l, z l ∧ ∀ l, ∃ u v : ℕ, u + v = b ∧ ofRaw {R with coeff := z l} ≤ A^u * B^v := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / σ)
  have hk' : 2 < σ*k := by simpa [mul_comm] using (div_lt_iff₀ hσ).mp hk
  have hkpos : 0 < k := by
    exact_mod_cast (div_pos (by norm_num : (0:ℝ) < 2) hσ).trans hk
  have nz : A^k + B^k ≠ 0 := by
    intro h
    apply pow_ne_zero k hA
    apply le_antisymm _ (zero_le_tensor _)
    calc
      A^k ≤ A^k + B^k := by simpa using add_mono (le_refl (A^k)) (zero_le_tensor (B^k))
      _ = 0 := h
  have gap (f : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop)) :
      f.val (X ^ k) < f.val (A^k + B^k) := by
    let φ := normalizedSpectrum.toRingHom f
    change φ (X^k) < φ (A^k + B^k)
    rw [map_add, map_pow, map_pow, map_pow]
    have apos : 0 < φ A := spectral_value_pos f hA
    have bpos : 0 < φ B := spectral_value_pos f hB
    rcases le_max_iff.mp (four f) with h | h
    · exact (pow_le_pow_left' h k).trans_lt (lt_add_of_pos_right _ (pow_pos bpos k))
    · exact (pow_le_pow_left' h k).trans_lt (lt_add_of_pos_left _ (pow_pos apos k))
  obtain ⟨C, hC, hp⟩ := strictSpectralComparison I K (X^k) (A^k+B^k) (pow_ne_zero k hX) nz gap
  let P := Fin C × (Fin C → Bool)
  let e := Fintype.equivFin P
  let factors (w : Fin C → Bool) (t : Fin C) := if w t then A^k else B^k
  let S (p : P) := ∏ t, factors p.2 t
  have hs : C • ((A^k + B^k)^C) = ∑ p, S p := by
    change _ = ∑ p : Fin C × (Fin C → Bool), ∏ t, if p.2 t then A^k else B^k
    rw [Fintype.sum_prod_type]
    simp_rw [← Fintype.prod_sum (fun (_ : Fin C) (b : Bool) => if b then A^k else B^k)]
    simp
  refine ⟨k*C, Nat.mul_pos hkpos hC, fun R hR => ?_⟩
  obtain ⟨z, hz, hu⟩ := images_of_le_sum R S (by rw [hR, ← hs, pow_mul]; exact hp C hC)
  have hcost : (Fintype.card P:ℝ) ≤ (2:ℝ)^(σ*((k*C:ℕ):ℝ)) := by
    have hpow : (C:ℝ) ≤ (2:ℝ)^C := by exact_mod_cast (Nat.lt_two_pow_self (n:=C)).le
    calc
      _ = C * (2:ℝ)^C := by simp [P]
      _ ≤ (2:ℝ)^C * (2:ℝ)^C := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (2:ℝ)^(2*(C:ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0:ℝ)<2), two_mul]
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [Nat.cast_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hk'.le (Nat.cast_nonneg _)
  refine ⟨Fintype.card P,hcost,z ∘ e.symm, hz.trans (Fintype.sum_equiv e _ _ fun p => by simp), ?_⟩
  intro l
  let w := (e.symm l).2
  let left := (Finset.univ : Finset (Fin C)).filter (fun i => w i = true)
  let right := (Finset.univ : Finset (Fin C)).filter (fun i => ¬w i = true)
  have hc : left.card + right.card = C := by
    simpa [left, right] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin C)))
      (fun i => w i = true)
  refine ⟨k * left.card, k * right.card, by rw [← Nat.mul_add, hc], (hu (e.symm l)).trans_eq ?_⟩
  change (∏ t, if w t then A^k else B^k) = _
  rw [Finset.prod_ite]
  simp [left, right, pow_mul]

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.IntervalGenerators
section
/-!
# Price interpolation with two wires to a new site

A formal product records an old tensor, the numbers of copies of the two
new wires, and the number of copies of the full binary diagonal. Equal wire
counts give the products on which the contraction bound must be sharp.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace SiteTensor

variable {O T : Type*} [AddCommMonoid O] [AddCommMonoid T]

/-- Tensor product on the old tensors, with three independent copy counts. -/
abbrev IntervalMonomial (O : Type*) := O × ℕ × ℕ × ℕ

/-- Evaluate a formal product of an old tensor, two wires and a full diagonal. -/
def intervalEval (embed : O →+ T) (A B D : T) : IntervalMonomial O →+ T where
  toFun x := embed x.1 + x.2.1 • A + x.2.2.1 • B + x.2.2.2 • D
  map_zero' := by simp
  map_add' := by
    rintro ⟨x, m, n, k⟩ ⟨y, p, q, r⟩
    simp [add_nsmul]
    abel

/-- The target is additive, with prescribed prices on both new wires. -/
def intervalTarget (old : O →+ ℝ) (la lb : ℝ) : IntervalMonomial O →+ ℝ where
  toFun x := old x.1 + (x.2.1 : ℝ) * la + (x.2.2.1 : ℝ) * lb + (x.2.2.2 : ℝ)
  map_zero' := by simp
  map_add' := by
    rintro ⟨x, m, n, k⟩ ⟨y, p, q, r⟩
    simp [add_mul]
    ring

/-- Balanced products have the same number of copies of each wire. -/
def intervalBalanced (O : Type*) [AddCommMonoid O] : AddSubmonoid (IntervalMonomial O) where
  carrier := {x | x.2.1 = x.2.2.1}
  zero_mem' := rfl
  add_mem' := by
    rintro x y (hx : x.2.1 = x.2.2.1) (hy : y.2.1 = y.2.2.1)
    exact congrArg₂ (· + ·) hx hy

/-- Individual upper bounds and equality on balanced products determine both
wire prices, as well as the price on every embedded old tensor. -/
theorem interval_prices_of_balanced (embed : O →+ T) (A B D : T)
    (old : O →+ ℝ) (la lb : ℝ) (price : T →+ ℝ)
    (upper : ∀ x, price (intervalEval embed A B D x) ≤ intervalTarget old la lb x)
    (exactOn : ∀ x ∈ intervalBalanced O,
      price (intervalEval embed A B D x) = intervalTarget old la lb x) :
    (∀ X, price (embed X) = old X) ∧ price A = la ∧ price B = lb := by
  refine ⟨fun X ↦ ?_, ?_⟩
  · simpa [intervalEval, intervalTarget] using exactOn (X, 0, 0, 0) rfl
  have ha : price A ≤ la := by
    simpa [intervalEval, intervalTarget] using upper (0, 1, 0, 0)
  have hb : price B ≤ lb := by
    simpa [intervalEval, intervalTarget] using upper (0, 0, 1, 0)
  have hab : price A + price B = la + lb := by
    simpa [intervalEval, intervalTarget] using exactOn (0, 1, 1, 0) rfl
  constructor <;> linarith

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

/-- If the maximum old price obtained by contracting a product is bounded by
the smaller wire supply and is attained for equal supplies, a single normalized
spectral point preserves the old prices and splits the wire price in the
prescribed proportions. The full binary diagonal fixes its scale. -/
theorem spectral_interval_of_contraction_formula
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))
    (embed : NonzeroProduct.{v} I K →+ NonzeroProduct.{v} (Option I) K)
    (A B D : NonzeroProduct.{v} (Option I) K) (hD : classOfProduct D = 2)
    (la lb : ℝ) (ha : 0 ≤ la) (hb : 0 ≤ lb)
    (upper : ∀ X (m n k : ℕ),
      classContractionPrice φ (classOfProduct (intervalEval embed A B D (X, m, n, k))) ≤
        logPoint φ X + (min m n : ℕ) * (la + lb) + (k : ℝ))
    (sharp : ∀ X (m k : ℕ),
      logPoint φ X + (m : ℝ) * (la + lb) + (k : ℝ) ≤
        classContractionPrice φ (classOfProduct (intervalEval embed A B D (X, m, m, k)))) :
    ∃ f : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} (Option I) K → _ → Prop),
      (∀ X, logPoint f (embed X) = logPoint φ X) ∧ logPoint f A = la ∧ logPoint f B = lb := by
  let eval := intervalEval embed A B D
  let target := intervalTarget (logPoint φ) la lb
  let G := intervalBalanced (NonzeroProduct.{v} I K)
  let u : IntervalMonomial (NonzeroProduct.{v} I K) := (0, 0, 0, 1)
  have upper' (x) : classContractionPrice φ (classOfProduct (eval x)) ≤ target x := by
    obtain ⟨X, m, n, k⟩ := x
    refine (upper X m n k).trans ?_
    have hm : ((min m n : ℕ) : ℝ) ≤ m := by exact_mod_cast min_le_left m n
    have hn : ((min m n : ℕ) : ℝ) ≤ n := by exact_mod_cast min_le_right m n
    change _ ≤ logPoint φ X + (m : ℝ) * la + (n : ℝ) * lb + (k : ℝ)
    rw [mul_add]
    linarith [mul_le_mul_of_nonneg_right hm ha, mul_le_mul_of_nonneg_right hn hb]
  have sharp' (x) (hx : x ∈ G) : target x ≤ classContractionPrice φ (classOfProduct (eval x)) := by
    obtain ⟨X, m, n, k⟩ := x
    change m = n at hx
    subst n
    simpa [target, intervalTarget, eval, mul_add, add_assoc] using sharp X m k
  have nneg (x) : 0 ≤ target x := by
    change 0 ≤ logPoint φ x.1 + _ * la + _ * lb + _
    have := spectralLogHom_nonneg unit_le_nonzeroClass φ x.1
    positivity
  have normalized (f : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} (Option I) K → _ → Prop)) :
      logPoint f (eval u) = 1 := by
    have h : eval u = D := by simp [eval, u, intervalEval]
    rw [h]
    change Real.logb 2 (f.val (classOfProduct D) : ℝ) = 1
    rw [hD, show f.val 2 = 2 from map_ofNat (normalizedSpectrum.toRingHom f) 2]
    exact Real.logb_self_eq_one (by norm_num)
  obtain ⟨f, hf, hG⟩ := spectral_extension_of_contraction_bounds eval target G
    (fun x ↦ classContractionPrice φ (classOfProduct x))
    (fun h ↦ classContractionPrice_mono φ h) upper' sharp' nneg
    (classContractionPrice_ordinary_sum φ) u rfl (by simp [target, intervalTarget, u]) normalized
  exact ⟨f, interval_prices_of_balanced embed A B D (logPoint φ) la lb (logPoint f) hf hG⟩

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.TreeWirePacket
section
/-! # Tree straightening for a packet of two crossing wires

Each wire is the two-site equality tensor grouped at its actual endpoints.
At cyclically ordered terminals `a,b,c,d` the crossing pairs `a,c` and
`b,d`. The two side matchings pair `a,b` with `c,d` and `a,d` with `b,c`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped BigOperators NNReal
noncomputable section

namespace SiteTensor

variable {I : Type} [Fintype I] [Nonempty I] (K : Type*) [Field K]

/-- Two independent equality tensors of dimension `q`, on the pairs
`(i,j)` and `(k,l)` with the other tensor legs trivial. -/
def wireMatching (q : ℕ) (i j k l : I) : Raw.{0} I K :=
  ((Raw.diagonal (Fin 2) K (Fin q)).group ![i, j]).mul
    ((Raw.diagonal (Fin 2) K (Fin q)).group ![k, l])

/-- A width-`m` matching has the class of `m` independent binary matchings. -/
theorem ofRaw_wireMatching_pow (i j k l : I) (m : ℕ) :
    ofRaw (wireMatching K (2 ^ m) i j k l) = ofRaw (wireMatching K 2 i j k l) ^ m := by
  simp only [wireMatching, ofRaw_mul, ofRaw_group_diagonal_fin_pow, mul_pow]

omit [Fintype I] [Nonempty I] in
private theorem grouped_bitWire_ne_zero (i j : I) :
    ((Raw.diagonal (Fin 2) K (Fin 2)).group ![i, j]).coeff ≠ 0 := by
  apply ((Raw.diagonal (Fin 2) K (Fin 2)).group_ne_zero_iff _).mpr
  intro h
  have hh := congrFun h (fun _ => (0 : Fin 2))
  change (Raw.diagonal (Fin 2) K (Fin 2)).coeff (fun _ => (0 : Fin 2)) = (0 : K) at hh
  simp [Raw.diagonal, funext_iff] at hh

private theorem ofRaw_wireMatching_ne_zero (i j k l : I) : ofRaw (wireMatching K 2 i j k l) ≠ 0 := by
  rw [wireMatching, ofRaw_mul]
  exact mul_ne_zero (fun h => grouped_bitWire_ne_zero K i j ((ofRaw_eq_zero_iff _).mp h))
    (fun h => grouped_bitWire_ne_zero K k l ((ofRaw_eq_zero_iff _).mp h))

private theorem log_wireMatching
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop)) (i j k l : I) :
    Real.logb 2 (φ.val (ofRaw (wireMatching K 2 i j k l)) : ℝ) =
      rawWireDistance φ 1 i j + rawWireDistance φ 1 k l := by
  simpa only [wireMatching, rawWireDistance, rawLogPrice, one_mul] using
    rawLogPrice_mul φ 1 _ _ (grouped_bitWire_ne_zero K i j) (grouped_bitWire_ne_zero K k l)

/-- Tree's four-point inequality on binary wire prices bounds the spectral
value of the crossing by the larger value of the two adjacent matchings. -/
theorem wireMatching_le_max_of_fourPoint
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop)) (a b c d : I)
    (four : rawWireDistance φ 1 a c + rawWireDistance φ 1 b d ≤
      max (rawWireDistance φ 1 a b + rawWireDistance φ 1 c d)
          (rawWireDistance φ 1 a d + rawWireDistance φ 1 b c)) :
    φ.val (ofRaw (wireMatching K 2 a c b d)) ≤
      max (φ.val (ofRaw (wireMatching K 2 a b c d))) (φ.val (ofRaw (wireMatching K 2 a d b c))) := by
  simp only [← log_wireMatching] at four
  have pos (i j k l : I) : 0 < (φ.val (ofRaw (wireMatching K 2 i j k l)) : ℝ) := by
    exact_mod_cast spectral_value_pos φ (ofRaw_wireMatching_ne_zero K i j k l)
  rw [le_max_iff] at four ⊢
  rcases four with h | h
  · left
    exact_mod_cast (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
      (pos a c b d) (pos a b c d)).mp h
  · right
    exact_mod_cast (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
      (pos a c b d) (pos a d b c)).mp h

/-- A packet of parallel crossing wires decomposes with the prescribed
overhead into local linear images of the two adjacent matchings. -/
def HasWirePacket (a b c d : I) (σ : ℝ) : Prop :=
  ∃ m : ℕ, 0 < m ∧
    let R := wireMatching K (2 ^ m) a c b d
    ∃ L : ℕ, (L : ℝ) ≤ (2 : ℝ) ^ (σ * m) ∧ ∃ z : Fin L → (∀ i, R.Leg i) → K,
      R.coeff = ∑ l, z l ∧ ∀ l, ∃ u v : ℕ, u + v = m ∧
        ({R with coeff := z l} : Raw I K).Restricts
          ((wireMatching K (2 ^ u) a b c d).mul (wireMatching K (2 ^ v) a d b c))

/-- At any tolerance `σ > 0` some packet of crossing bits is an ordinary
sum of at most `2^(σ*m)` local linear images of adjacent matchings. In each
summand the two side widths add to the original width `m`. -/
theorem exists_tree_wire_packet (a b c d : I)
    (tree : ∀ φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop),
      rawWireDistance φ 1 a c + rawWireDistance φ 1 b d ≤
        max (rawWireDistance φ 1 a b + rawWireDistance φ 1 c d)
            (rawWireDistance φ 1 a d + rawWireDistance φ 1 b c)) {σ : ℝ} (hσ : 0 < σ) :
    HasWirePacket K a b c d σ := by
  obtain ⟨m, hm, hp⟩ := exists_relative_packet _ _ _
    (ofRaw_wireMatching_ne_zero K a c b d) (ofRaw_wireMatching_ne_zero K a b c d)
    (ofRaw_wireMatching_ne_zero K a d b c) (fun φ => wireMatching_le_max_of_fourPoint K φ a b c d
      (tree φ)) hσ
  obtain ⟨L, hL, z, hz, hrestr⟩ := hp _ (ofRaw_wireMatching_pow K a c b d m)
  refine ⟨m, hm, L, hL, z, hz, fun l => ?_⟩
  obtain ⟨u, v, huv, hr⟩ := hrestr l
  refine ⟨u, v, huv, ofRaw_le_iff.mp ?_⟩
  simpa only [ofRaw_mul, ofRaw_wireMatching_pow] using hr

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ChordGraph.ChordWiring
section
/-! # Restriction classes of chord graphs

A chord of width `m` carries `m` binary equality tensors between its
endpoints. An ordinary packet decomposition straightens two crossing chords
in the restriction order on the entire polygon.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace ChordGraph

open SiteTensor
open scoped BigOperators

variable {k : ℕ} (K : Type*) [Field K] [Nonempty (Fin k)]

/-- A binary equality tensor placed at the endpoints of one chord. -/
def wire (e : Chord k) : TensorClass.{0} (Fin k) K :=
  ofRaw ((Raw.diagonal (Fin 2) K (Fin 2)).group ![e.1.1, e.1.2])

/-- Tensor product over the chords with their prescribed widths. -/
def graphClass (w : Widths k) : TensorClass.{0} (Fin k) K :=
  w.prod fun e m => wire K e ^ m

@[simp] theorem graphClass_zero : graphClass (k := k) K 0 = 1 :=
  Finsupp.prod_zero_index

@[simp] theorem graphClass_add (w w' : Widths k) :
    graphClass K (w + w') = graphClass K w * graphClass K w' :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

@[simp] theorem graphClass_single (e : Chord k) (m : ℕ) :
    graphClass K (Finsupp.single e m) = wire K e ^ m :=
  Finsupp.prod_single_index (pow_zero _)

@[simp] theorem graphClass_unitChord (e : Chord k) :
    graphClass K (unitChord e) = wire K e := by simp [unitChord]

@[simp] theorem graphClass_nsmul (m : ℕ) (w : Widths k) :
    graphClass K (m • w) = graphClass K w ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [succ_nsmul, graphClass_add, ih, pow_succ]

/-- Every wire is a restriction of the complete two-label diagonal. -/
theorem wire_le_two (e : Chord k) : wire K e ≤ 2 := by
  let D := Raw.diagonal (Fin k) K (Fin 2)
  calc
    wire K e ≤ ofRaw (D.group id) := ofRaw_le_iff.mpr
      (Raw.group_diagonal_restricts_of_comp id ![e.1.1, e.1.2] (Fin 2))
    _ = ofRaw D := ofRaw_eq_iff.mpr D.group_id_equivalent
    _ = 2 := ofRaw_diagonal_fin_eq_natCast (Fin k) K 2

/-- The entire graph is a restriction of the diagonal on all its bit labels. -/
theorem graphClass_le (w : Widths k) :
    graphClass K w ≤ ((2 ^ total w : ℕ) : TensorClass.{0} (Fin k) K) := by
  classical
  have htotal : total w = ∑ e ∈ w.support, w e := by
    change ∑ e ∈ w.support, 1 * w e = _
    simp
  rw [Nat.cast_pow, Nat.cast_ofNat, htotal, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun e _ => pow_le_pow_left' (wire_le_two K e) _

private theorem ofRaw_matching (i j s t : Fin k) (hij : i < j) (hst : s < t) (m : ℕ) :
    ofRaw (wireMatching K (2 ^ m) i j s t) =
      graphClass K (m • (unitChord (edge i j hij) + unitChord (edge s t hst))) := by
  rw [ofRaw_wireMatching_pow, graphClass_nsmul, graphClass_add, graphClass_unitChord,
    graphClass_unitChord]
  rfl

variable {a b c d : Fin k}

/-- The packet witness gives a direct-sum upper bound for a crossing packet.
Each leaf has the same total width and is a product of the two side matchings. -/
theorem chord_packet_of_wire_packet (hab : a < b) (hbc : b < c) (hcd : c < d) {σ : ℝ}
    (packet : HasWirePacket K a b c d σ) :
    ∃ m : ℕ, 0 < m ∧ ∃ L : ℕ, (L : ℝ) ≤ (2 : ℝ) ^ (σ * m) ∧
      ∃ u v : Fin L → ℕ, (∀ l, u l + v l = m) ∧
        graphClass K (m • crossing hab hbc hcd) ≤
          ∑ l, graphClass K (u l • parallel hab hbc hcd + v l • nested hab hbc hcd) := by
  classical
  obtain ⟨m, hm, L, hL, z, hz, hr⟩ := packet
  choose u v huv hrestr using hr
  let R := wireMatching K (2 ^ m) a c b d
  have hsum : ofRaw R ≤ ∑ l, ofRaw ({R with coeff := z l} : Raw (Fin k) K) := by
    change ofCoeffs R.coeff ≤ ∑ l, ofCoeffs (z l)
    rw [show R.coeff = ∑ l, z l from hz]
    exact ordinary_sum_le z
  refine ⟨m, hm, L, hL, u, v, huv, ?_⟩
  calc
    _ = ofRaw R := (ofRaw_matching K a c b d (hab.trans hbc) (hbc.trans hcd) m).symm
    _ ≤ _ := hsum
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro l _
      exact (ofRaw_le_iff.mpr (hrestr l)).trans_eq (by
        rw [ofRaw_mul, ofRaw_matching K a b c d hab hcd,
          ofRaw_matching K a d b c (hab.trans (hbc.trans hcd)) hbc, graphClass_add]
        rfl)

end ChordGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.ChordGraph.BoundedPatchReplacementWiring
section
/-! # The coordinate wiring of an integer-width polygon graph -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped Classical BigOperators
noncomputable section

namespace ChordGraph

open SiteTensor

variable {k : ℕ}

/-- A bundle of parallel wires is one chord. Unused chords have singleton alphabet. -/
def portGraph (k : ℕ) : PortGraph (Fin k) (Chord k) := ⟨fun e => e.1.1, fun e => e.1.2⟩

abbrev Index (g : Widths k) (e : Chord k) := Fin (2 ^ g e)

abbrev State (g : Widths k) (i : Fin k) := (portGraph k).State (Index g) i

/-- Equality of the two copies of every chord index in the independent vertex states. -/
def raw (F : Type*) [Field F] (g : Widths k) : Raw.{0} (Fin k) F :=
  ⟨State g, fun _ => inferInstance, (portGraph k).wiring (Index g)⟩

theorem sum_port_width (g : Widths k) (i : Fin k) :
    ∑ p : (portGraph k).Port i, g p.1.1 = load i g := by
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, Finset.sum_add_distrib, hx,hy]
  | single e m =>
    rw [load_single]
    rw [← Finset.sum_subtype (Finset.univ.filter (fun p : Chord k × Bool => (portGraph k).vertex p.1 p.2 = i)) (by simp) (fun p => Finsupp.single e m p.1)]
    rw [Finset.sum_filter]
    rw [Fintype.sum_prod_type]
    classical
    simp only [Fintype.sum_bool]
    rw [Finset.sum_eq_single e]
    · simp only [Finsupp.single_eq_same, PortGraph.vertex, portGraph, add_mul, ite_mul, one_mul,
        zero_mul]
      simp only [@eq_comm _ i, add_comm]
    · intro f _ h
      simp [Finsupp.single_eq_of_ne h]
    · simp

theorem card_state (g : Widths k) (i : Fin k) : Fintype.card (State g i) = 2^(load i g) := by
  rw [← sum_port_width]
  simp [State, PortGraph.State, Index, Fintype.card_pi, Finset.prod_pow_eq_pow_sum]

end ChordGraph

end

end SpectralBooks
end LinearAlgebra
end OAI
end
