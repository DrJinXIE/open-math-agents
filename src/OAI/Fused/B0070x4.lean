-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.VPVNP.CircuitComposition
import OAI.Computability.VPVNP.CircuitDescent
import Mathlib.Data.Nat.Find
import OAI.Fused.B0015x3
import OAI.Fused.B0009x0
import OAI.Fused.B0033x4
import OAI.Fused.B0013x4
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Log
import OAI.Fused.B0024x3
import OAI.Computability.VPVNP.MacaulayRows
import OAI.Fused.B0024x0
import Mathlib.RingTheory.Ideal.Operations
import OAI.Computability.VPVNP.Circuits

-- SOURCE OAI.Computability.VPVNP.CircuitSize
section
/-!
# Minimum exact circuit size

Every formal polynomial has a division-free arithmetic circuit. Taking the
minimum over topologically ordered circuits therefore defines the gate count
`L_F` of §1, including zero-gate circuits for variables and field constants.
-/

namespace OAI
namespace Computability
namespace VPVNP

variable {R σ τ : Type*} [CommRing R]

/-- A single scalar input is an output of a circuit with no binary gates. -/
def Circuit.constant (a : R) : Circuit R σ 0 := ⟨.nil, .const a⟩

/-- A single variable is an output of a circuit with no binary gates. -/
def Circuit.variable (i : σ) : Circuit R σ 0 := ⟨.nil, .var i⟩

@[simp] theorem Circuit.polynomial_constant (a : R) :
    (Circuit.constant a : Circuit R σ 0).polynomial = MvPolynomial.C a := rfl

@[simp] theorem Circuit.polynomial_variable (i : σ) :
    (Circuit.variable i : Circuit R σ 0).polynomial = MvPolynomial.X i := rfl

/-- Every multivariate polynomial is the formal output of a finite exact circuit. -/
theorem exists_circuit_polynomial (p : MvPolynomial σ R) :
    ∃ n, ∃ c : Circuit R σ n, c.polynomial = p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, Circuit.constant a, rfl⟩
  | add p q hp hq =>
    obtain ⟨n, c, rfl⟩ := hp
    obtain ⟨m, d, rfl⟩ := hq
    exact ⟨n + m + 1, Circuit.combine .add c d, Circuit.polynomial_combine ..⟩
  | mul_X p i hp =>
    obtain ⟨n, c, rfl⟩ := hp
    exact ⟨n + 0 + 1, Circuit.combine .mul c (Circuit.variable i),
      Circuit.polynomial_combine ..⟩

/-- The least number of binary addition, subtraction and multiplication gates
in a circuit computing `p` as a formal polynomial, with arbitrary scalar inputs. -/
noncomputable def circuitSize (p : MvPolynomial σ R) : ℕ := by
  classical
  exact Nat.find (exists_circuit_polynomial p)

theorem circuitSize_spec (p : MvPolynomial σ R) :
    ∃ c : Circuit R σ (circuitSize p), c.polynomial = p := by
  classical
  exact Nat.find_spec (exists_circuit_polynomial p)

theorem circuitSize_le_iff {p : MvPolynomial σ R} {n : ℕ} :
    circuitSize p ≤ n ↔ ∃ m ≤ n, ∃ c : Circuit R σ m, c.polynomial = p := by
  classical
  exact Nat.find_le_iff (exists_circuit_polynomial p) n

theorem circuitSize_le_of_circuit {n : ℕ} (c : Circuit R σ n) :
    circuitSize c.polynomial ≤ n :=
  circuitSize_le_iff.mpr ⟨n, le_rfl, c, rfl⟩

@[simp] theorem circuitSize_C (a : R) : circuitSize (MvPolynomial.C (σ := σ) a) = 0 :=
  Nat.eq_zero_of_le_zero (circuitSize_le_of_circuit (Circuit.constant a))

@[simp] theorem circuitSize_X (i : σ) : circuitSize (MvPolynomial.X (R := R) i) = 0 :=
  Nat.eq_zero_of_le_zero (circuitSize_le_of_circuit (Circuit.variable i))

theorem circuitSize_binOp_le (op : BinOp) (p q : MvPolynomial σ R) :
    circuitSize (op.apply p q) ≤ circuitSize p + circuitSize q + 1 := by
  obtain ⟨c, hc⟩ := circuitSize_spec p
  obtain ⟨d, hd⟩ := circuitSize_spec q
  simpa only [Circuit.polynomial_combine, hc, hd] using
    circuitSize_le_of_circuit (Circuit.combine op c d)

/-- Replacing variables by variables or constants preserves an upper bound
on the number of binary gates, regardless of the field constants used. -/
theorem circuitSize_projection_le (φ : Projection R σ τ) (p : MvPolynomial σ R) :
    circuitSize (φ.hom p) ≤ circuitSize p := by
  obtain ⟨c, hc⟩ := circuitSize_spec p
  simpa only [Circuit.project_polynomial, hc] using circuitSize_le_of_circuit (c.subst φ id)

/-- Applying a scalar homomorphism to the output cannot increase its minimum gate count. -/
theorem circuitSize_map_le {S : Type*} [CommRing S] (f : R →+* S) (p : MvPolynomial σ R) :
    circuitSize (MvPolynomial.map f p) ≤ circuitSize p := by
  obtain ⟨c, hc⟩ := circuitSize_spec p
  simpa only [Circuit.map_polynomial, hc] using circuitSize_le_of_circuit (c.mapConstants f)

/-- Section 1's reduction to one algebraically closed field. For a polynomial over
the prime field `k`, a lower bound over its algebraic closure `K` holds with the
same numerical value over every field extension `F` of `k`. -/
theorem circuitSize_descent_le {k K F : Type*} [Field k] [Field K] [Field F]
    [Algebra k K] [Algebra k F] [IsAlgClosed K] (p : MvPolynomial σ k) :
    circuitSize (MvPolynomial.map (algebraMap k K) p) ≤
      circuitSize (MvPolynomial.map (algebraMap k F) p) := by
  obtain ⟨c, hc⟩ := circuitSize_spec (MvPolynomial.map (algebraMap k F) p)
  obtain ⟨f, hf⟩ := c.exists_scalar_relabeling (K := K) p hc
  simpa only [hf] using circuitSize_le_of_circuit (c.mapConstants f)

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.Classes
section
/-! # Nonuniform arithmetic complexity classes

A family is indexed by its length. Its variables may be any finite type at that length.
The bounds are asymptotic, with an exponent and a leading constant independent of the
length. Circuits compute formal polynomials, and only Boolean witness variables are
specialized to field elements in the definition of VNP.
-/

namespace OAI
namespace Computability
namespace VPVNP

open scoped Classical

/-- There are fixed natural numbers `A`, `d` and `N` such that `f n ≤ A * n^d` for every `n ≥
N`. -/
def PolynomiallyBounded (f : ℕ → ℕ) : Prop :=
  ∃ A d N : ℕ, ∀ n ≥ N, f n ≤ A * n ^ d

variable {F : Type*} [Field F] {σ τ : ℕ → Type} [∀ n, Fintype (σ n)]

/-- A sequence of formal polynomials over `F` whose variable type `σ n` may depend on the index
`n`. -/
abbrev Family (F : Type*) [CommSemiring F] (σ : ℕ → Type) :=
  (n : ℕ) → MvPolynomial (σ n) F

/-- Both the number of variables and the total degree of the indexed polynomials are
polynomially bounded in the family index. -/
def PFamily (p : Family F σ) : Prop :=
  PolynomiallyBounded (fun n => Fintype.card (σ n)) ∧
    PolynomiallyBounded (fun n => (p n).totalDegree)

/-- The family has polynomially bounded variable count and degree, and each member is computed
exactly as a formal polynomial by arithmetic circuits of polynomially bounded size with
arbitrary field constants. -/
def IsVP (p : Family F σ) : Prop :=
  PFamily p ∧ PolynomiallyBounded (fun n => circuitSize (p n))

/-- Substitution of the bits of a single witness, leaving the output variables formal. -/
noncomputable def witnessValue {X W : Type} (bits : W → Bool) :
    MvPolynomial (X ⊕ W) F →+* MvPolynomial X F :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Sum.elim MvPolynomial.X
    (fun i => MvPolynomial.C (if bits i then 1 else 0)))

/-- A polynomial family obtained by summing a VP family over all Boolean assignments to a
polynomially bounded number of witness variables, with the output variables left formal. -/
def IsVNP (p : Family F σ) : Prop :=
  PFamily p ∧ ∃ (W : ℕ → Type) (inst : ∀ n, Fintype (W n))
    (g : Family F (fun n => σ n ⊕ W n)),
    PolynomiallyBounded (fun n => @Fintype.card _ (inst n)) ∧ IsVP g ∧
    ∀ n, p n = ∑ y : W n → Bool, witnessValue y (g n)

/-- The source index can grow polynomially and need not be monotone. -/
def PProjects (target : Family F τ) (source : Family F σ) : Prop :=
  ∃ r : ℕ → ℕ, PolynomiallyBounded r ∧
    ∀ n, ∃ φ : Projection F (σ (r n)) (τ n), φ.hom (source (r n)) = target n

/-- The family belongs to VNP and every VNP family over the same field is obtained from it by a
polynomially bounded reindexing and substitutions of variables by target variables or field
constants. -/
def VNPComplete (p : Family F σ) : Prop :=
  IsVNP p ∧ ∀ (τ : ℕ → Type) [∀ n, Fintype (τ n)] (g : Family F τ), IsVNP g → PProjects g p

/-- The strict lower bound required in Theorem 1.1 excludes membership in VP. -/
theorem not_isVP_of_eventual_size {p : Family F σ}
    (h : EventuallySuperpolynomial (fun n => circuitSize (p n))) : ¬ IsVP p :=
  fun hp => h.not_polynomially_bounded hp.2

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ParseEventWeights
section
/-! # Weights of the interval events in an ordered parse

Each production occurrence contributes its grammar scalar. Each leaf also contributes
its input value. The interval coordinate distinguishes repeated occurrences of the same
production. Consequently a product over the finite event table counts these repetitions
with the same multiplicity as the recursive parse weight.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar

open MvPolynomial OrderedParse

variable {R S V H : Type*} {n : ℕ} [CommSemiring R]

/-- Scalar of a terminal or binary production. A binary coordinate outside the
layer or split bounds of the grammar receives zero. -/
def eventScalar (G : ParseGrammar R V H n) (e : ParseEvent V H) : R :=
  match e.production with
  | .inl v => G.terminal e.state v
  | .inr (b, i, j) =>
    if hd : e.layer < n then
      if hb : b < e.layer then G.binary ⟨e.layer, hd⟩ e.state ⟨b, hb⟩ i j else 0
    else 0

/-- Optional variable supplied by a leaf production. -/
def ParseEvent.leafVariable? (e : ParseEvent V H) : Option V :=
  e.production.elim some (fun _ => none)

/-- A terminal contributes its input value, and a binary production contributes one. -/
def ParseEvent.leafValue [One S] (e : ParseEvent V H) (input : V → S) : S :=
  e.leafVariable?.elim 1 input

/-- Multiplying the selected production scalars recovers the recursively defined
parse weight, independently of the left endpoint of the root interval. -/
theorem prod_eventScalar (G : ParseGrammar R V H n) {d : ℕ} (t : OrderedParse V H d)
    (hd : d < n) (l : ℕ) (h : H) :
    ∏ e ∈ t.events l h, G.eventScalar e = G.weight ⟨d, hd⟩ h t := by
  classical
  induction t generalizing l h with
  | leaf v => simp [events, rootEvent, eventScalar]
  | @node k b i j left right ih₁ ih₂ =>
    rw [events, Finset.prod_insert (rootEvent_notMem_children b i j left right l h),
      Finset.prod_union (disjoint_childEvents b i j left right l), weight_node]
    have hleft := (leftDegree ⟨k + 1, hd⟩ b).isLt
    have hright := (rightDegree ⟨k + 1, hd⟩ b).isLt
    rw [ih₁ hleft, ih₂ hright]
    simp [eventScalar, rootEvent, hd, b.isLt, mul_assoc, leftDegree, rightDegree]

/-- The product of the leaf inputs over the event table is the product of the
parse's left-to-right list of leaves. -/
theorem prod_leafValue [CommMonoid S] (input : V → S) {d : ℕ} (t : OrderedParse V H d)
    (l : ℕ) (h : H) :
    ∏ e ∈ t.events l h, e.leafValue input = (t.leaves.map input).prod := by
  classical
  induction t generalizing l h with
  | leaf v => simp [events, rootEvent, ParseEvent.leafValue, ParseEvent.leafVariable?, leaves]
  | node b i j left right ih₁ ih₂ =>
    rw [events, Finset.prod_insert (rootEvent_notMem_children b i j left right l h),
      Finset.prod_union (disjoint_childEvents b i j left right l), ih₁, ih₂]
    simp [rootEvent, ParseEvent.leafValue, ParseEvent.leafVariable?, leaves]

variable [CommSemiring S]

/-- Local scalar and leaf factors can be multiplied at each selected event. -/
theorem prod_eventWeights (G : ParseGrammar R V H n) (scalar : R →+* S) (input : V → S)
    (d : Fin n) (h : H) (t : OrderedParse V H d.val) (l : ℕ) :
    ∏ e ∈ t.events l h, scalar (G.eventScalar e) * e.leafValue input =
      scalar (G.weight d h t) * (t.leaves.map input).prod := by
  rw [Finset.prod_mul_distrib, ← map_prod, prod_eventScalar G t d.isLt, prod_leafValue]

/-- Evaluating the grammar is a sum of products over canonical finite event tables. -/
theorem eval₂_eq_sum_eventWeights [Fintype V] [Fintype H] (G : ParseGrammar R V H n)
    (scalar : R →+* S) (input : V → S) (d : Fin n) (h : H) (l : ℕ) :
    eval₂Hom scalar input (G.eval d h) = ∑ t : OrderedParse V H d.val,
      ∏ e ∈ t.events l h, scalar (G.eventScalar e) * e.leafValue input := by
  rw [G.eval₂_eq_sum]
  simp only [G.prod_eventWeights]

/-- The formal state polynomial is the weighted sum of its finite event tables. -/
theorem eval_eq_sum_eventWeights [Fintype V] [Fintype H] (G : ParseGrammar R V H n)
    (d : Fin n) (h : H) (l : ℕ) :
    G.eval d h = ∑ t : OrderedParse V H d.val,
      ∏ e ∈ t.events l h, C (G.eventScalar e) * e.leafValue X := by
  rw [G.eval_eq_sum]
  simp only [G.prod_eventWeights]

/-- In the Boolean witness sum, an output variable remains formal and a witness
variable contributes its chosen bit as a field constant at each leaf. -/
theorem witnessValue_eval_eq_sum_eventWeights {F : Type*} [Field F] {X W : Type}
    [Fintype X] [Fintype W] [Fintype H] (G : ParseGrammar F (X ⊕ W) H n)
    (bits : W → Bool) (d : Fin n) (h : H) (l : ℕ) :
    witnessValue bits (G.eval d h) = ∑ t : OrderedParse (X ⊕ W) H d.val,
      ∏ e ∈ t.events l h, C (G.eventScalar e) *
        e.leafValue (Sum.elim MvPolynomial.X (fun w => C (if bits w then 1 else 0))) :=
  G.eval₂_eq_sum_eventWeights ..

end ParseGrammar

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PolynomialBounds
section
/-!
# Closure properties of nonuniform polynomial bounds

The index of a p-projection may revisit small lengths infinitely often. A global
bound by a power of `n + 1` handles those lengths when composing two indices.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PolynomiallyBounded

variable {f g : ℕ → ℕ}

/-- An eventual upper estimate by a polynomially bounded function suffices. -/
theorem of_eventually_le (hg : PolynomiallyBounded g) (N : ℕ)
    (h : ∀ n ≥ N, f n ≤ g n) : PolynomiallyBounded f := by
  obtain ⟨A, d, M, hM⟩ := hg
  refine ⟨A, d, max N M, fun n hn => ?_⟩
  exact (h n ((le_max_left ..).trans hn)).trans (hM n ((le_max_right ..).trans hn))

theorem of_le (hg : PolynomiallyBounded g) (h : ∀ n, f n ≤ g n) : PolynomiallyBounded f :=
  hg.of_eventually_le 0 fun n _ => h n

theorem const (c : ℕ) : PolynomiallyBounded (fun _ => c) :=
  ⟨c, 0, 0, fun _ _ => by simp⟩

theorem id : PolynomiallyBounded (fun n => n) :=
  ⟨1, 1, 0, fun _ _ => by simp⟩

theorem add (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => f n + g n) := by
  obtain ⟨A, a, N, hA⟩ := hf
  obtain ⟨B, b, M, hB⟩ := hg
  refine ⟨A + B, max a b, max 1 (max N M), fun n hn => ?_⟩
  have hn₁ : 1 ≤ n := (le_max_left ..).trans hn
  have hN : N ≤ n := (le_max_left ..).trans ((le_max_right ..).trans hn)
  have hM : M ≤ n := (le_max_right ..).trans ((le_max_right ..).trans hn)
  rw [Nat.add_mul]
  apply Nat.add_le_add
  · exact (hA n hN).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn₁ (le_max_left ..)))
  · exact (hB n hM).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn₁ (le_max_right ..)))

theorem mul (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => f n * g n) := by
  obtain ⟨A, a, N, hA⟩ := hf
  obtain ⟨B, b, M, hB⟩ := hg
  refine ⟨A * B, a + b, max N M, fun n hn => ?_⟩
  calc
    f n * g n ≤ (A * n ^ a) * (B * n ^ b) :=
      Nat.mul_le_mul (hA n ((le_max_left ..).trans hn)) (hB n ((le_max_right ..).trans hn))
    _ = (A * B) * n ^ (a + b) := by rw [pow_add]; ac_rfl

theorem pow (hf : PolynomiallyBounded f) (b : ℕ) :
    PolynomiallyBounded (fun n => f n ^ b) := by
  obtain ⟨A, a, N, hA⟩ := hf
  exact ⟨A ^ b, a * b, N, fun n hn =>
    by simpa only [mul_pow, pow_mul] using Nat.pow_le_pow_left (hA n hn) b⟩

theorem succ : PolynomiallyBounded (fun n => n + 1) := id.add (const 1)

/-- Absorb the finite initial segment of a bounded function into its leading constant. -/
theorem exists_global_bound (hf : PolynomiallyBounded f) :
    ∃ A d : ℕ, ∀ n, f n ≤ A * (n + 1) ^ d := by
  obtain ⟨A, d, N, hA⟩ := hf
  let B := ∑ i ∈ Finset.range N, f i
  refine ⟨A + B, d, fun n => ?_⟩
  by_cases hn : N ≤ n
  · exact (hA n hn).trans (Nat.mul_le_mul (Nat.le_add_right ..)
      (Nat.pow_le_pow_left (Nat.le_succ _) d))
  · have hB : f n ≤ B := Finset.single_le_sum (fun i _ => Nat.zero_le (f i))
      (Finset.mem_range.mpr (Nat.lt_of_not_ge hn))
    exact hB.trans ((Nat.le_add_left B A).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))))

/-- Composition preserves polynomial bounds even for nonmonotone index functions. -/
theorem comp (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => f (g n)) := by
  obtain ⟨A, d, hA⟩ := hf.exists_global_bound
  exact ((const A).mul ((hg.add (const 1)).pow d)).of_le (fun n => hA (g n))

end PolynomiallyBounded

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.CompleteFieldDescent
section
/-!
# Uniformity across fields of a fixed characteristic

Section 15.1 of *VP and VNP differ over every field* proves its bounds for the
Hamiltonian cycle and permanent over an algebraic closure of the prime field.
The sums defining these polynomials commute with coefficient maps. Thus the
same threshold and exponent in a bound over that closure apply to every field
of the given characteristic, even when circuits use arbitrary constants.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

@[simp] theorem map_hamiltonianCyclePolynomial (f : R →+* S) (m : ℕ) :
    map f (hamiltonianCyclePolynomial R m) = hamiltonianCyclePolynomial S m := by
  simp only [hamiltonianCyclePolynomial, map_sum, map_prod, map_X]

@[simp] theorem map_permanentPolynomial (f : R →+* S) (m : ℕ) :
    map f (permanentPolynomial R m) = permanentPolynomial S m := by
  simp only [permanentPolynomial_eq_sum, map_sum, map_prod, map_X]

variable {K F : Type*} [Field K] [IsAlgClosed K] [Field F]

/-- Every integer polynomial has minimum gate count over an algebraically closed
field among fields of the same characteristic. This includes characteristic zero. -/
theorem circuitSize_intCast_descent {σ : Type*} (q : ℕ) [CharP K q] [CharP F q]
    (P : MvPolynomial σ ℤ) :
    circuitSize (map (Int.castRingHom K) P) ≤ circuitSize (map (Int.castRingHom F) P) := by
  have through (k : Type) [Field k] [Algebra k K] [Algebra k F] :
      circuitSize (map (Int.castRingHom K) P) ≤ circuitSize (map (Int.castRingHom F) P) := by
    have hK : (algebraMap k K).comp (Int.castRingHom k) = Int.castRingHom K := Subsingleton.elim ..
    have hF : (algebraMap k F).comp (Int.castRingHom k) = Int.castRingHom F := Subsingleton.elim ..
    simpa only [map_map, hK, hF] using
      circuitSize_descent_le (K := K) (F := F) (map (Int.castRingHom k) P)
  rcases CharP.char_is_prime_or_zero K q with hp | rfl
  · have : Fact q.Prime := ⟨hp⟩
    let := ZMod.algebra K q
    let := ZMod.algebra F q
    exact through (ZMod q)
  · have := CharP.charP_to_charZero K
    have := CharP.charP_to_charZero F
    exact through ℚ

/-- For an integer family, a lower bound over one algebraically closed field
supplies a single threshold before quantifying over all fields of the characteristic. -/
theorem circuitSize_intCast_uniform_bound {σ : ℕ → Type*} (P : (n : ℕ) → MvPolynomial (σ n) ℤ)
    (q C N : ℕ) [CharP K q]
    (h : ∀ n ≥ N, n ^ C < circuitSize (map (Int.castRingHom K) (P n))) :
    ∀ n ≥ N, ∀ (F : Type*) [Field F] [CharP F q],
      n ^ C < circuitSize (map (Int.castRingHom F) (P n)) := by
  intro n hn F _ _
  exact (h n hn).trans_le (circuitSize_intCast_descent q (P n))

/-- Comparison of directed Hamiltonian-cycle circuit sizes at the same order. -/
theorem hamiltonianCyclePolynomial_size_descent (q m : ℕ) [CharP K q] [CharP F q] :
    circuitSize (hamiltonianCyclePolynomial K m) ≤ circuitSize (hamiltonianCyclePolynomial F m) := by
  simpa only [map_hamiltonianCyclePolynomial] using
    circuitSize_intCast_descent (K := K) (F := F) q (hamiltonianCyclePolynomial ℤ m)

/-- Comparison of permanent circuit sizes at the same order. Scalar descent
applies in every characteristic, including characteristic two. -/
theorem permanentPolynomial_size_descent (q m : ℕ) [CharP K q] [CharP F q] :
    circuitSize (permanentPolynomial K m) ≤ circuitSize (permanentPolynomial F m) := by
  simpa only [map_permanentPolynomial] using
    circuitSize_intCast_descent (K := K) (F := F) q (permanentPolynomial ℤ m)

/-- A threshold for Hamiltonian cycles over the algebraic closure works uniformly
for every field of its characteristic. -/
theorem hamiltonianCyclePolynomial_uniform_bound (q C N : ℕ) [CharP K q]
    (h : ∀ m ≥ N, m ^ C < circuitSize (hamiltonianCyclePolynomial K m)) :
    ∀ m ≥ N, ∀ (F : Type*) [Field F] [CharP F q],
      m ^ C < circuitSize (hamiltonianCyclePolynomial F m) := by
  intro m hm F _ _
  exact (h m hm).trans_le (hamiltonianCyclePolynomial_size_descent q m)

/-- A threshold for the permanent over the algebraic closure works uniformly
for every field of its characteristic. -/
theorem permanentPolynomial_uniform_bound (q C N : ℕ) [CharP K q]
    (h : ∀ m ≥ N, m ^ C < circuitSize (permanentPolynomial K m)) :
    ∀ m ≥ N, ∀ (F : Type*) [Field F] [CharP F q],
      m ^ C < circuitSize (permanentPolynomial F m) := by
  intro m hm F _ _
  exact (h m hm).trans_le (permanentPolynomial_size_descent q m)

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.LogBounds
section
/-!
# Polynomial bit-length bounds for natural arithmetic

The binary logarithms of sizes are closed under sums, products, and raising
a size to a polynomially bounded exponent.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PolynomiallyBounded

variable {f g : ℕ → ℕ}

theorem clog (hf : PolynomiallyBounded f) :
    PolynomiallyBounded (fun n => Nat.clog 2 (f n)) :=
  hf.of_le fun _ => Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

theorem clog_mul (hf : PolynomiallyBounded (fun n => Nat.clog 2 (f n)))
    (hg : PolynomiallyBounded (fun n => Nat.clog 2 (g n))) :
    PolynomiallyBounded (fun n => Nat.clog 2 (f n * g n)) := by
  refine (hf.add hg).of_le fun n => Nat.clog_le_of_le_pow ?_
  change f n * g n ≤ 2 ^ (Nat.clog 2 (f n) + Nat.clog 2 (g n))
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)

theorem clog_add (hf : PolynomiallyBounded (fun n => Nat.clog 2 (f n)))
    (hg : PolynomiallyBounded (fun n => Nat.clog 2 (g n))) :
    PolynomiallyBounded (fun n => Nat.clog 2 (f n + g n)) := by
  refine ((hf.add hg).add (PolynomiallyBounded.const 1)).of_le fun n => Nat.clog_le_of_le_pow ?_
  let e := Nat.clog 2 (f n) + Nat.clog 2 (g n)
  have h₁ : f n ≤ 2 ^ e := (Nat.le_pow_clog (by decide) _).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have h₂ : g n ≤ 2 ^ e := (Nat.le_pow_clog (by decide) _).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  change f n + g n ≤ 2 ^ (e + 1)
  rw [pow_succ, Nat.mul_two]
  exact Nat.add_le_add h₁ h₂

theorem clog_pow (hf : PolynomiallyBounded (fun n => Nat.clog 2 (f n)))
    (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => Nat.clog 2 (f n ^ g n)) := by
  refine (hf.mul hg).of_le fun n => Nat.clog_le_of_le_pow ?_
  change f n ^ g n ≤ 2 ^ (Nat.clog 2 (f n) * g n)
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _

end PolynomiallyBounded

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ProjectionClosure
section
/-!
# Closure of VP and VNP under p-projections

The family receiving a projection has polynomially many variables. Lift a projection
through the VNP sum by projecting the visible variables and keeping each Boolean
witness variable as a formal input to the new summand.
-/

namespace OAI
namespace Computability
namespace VPVNP

open scoped Classical

variable {F : Type*} [Field F] {X Y : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Fintype (Y n)]

/-- Formal variable-or-scalar substitution preserves a polynomial bound on the degree. -/
theorem PFamily.of_pProjects {p : Family F X} {q : Family F Y}
    (hq : PFamily q) (hpq : PProjects p q)
    (hvar : PolynomiallyBounded (fun n => Fintype.card (X n))) : PFamily p := by
  obtain ⟨r, hr, hφ⟩ := hpq
  refine ⟨hvar, (hq.2.comp hr).of_le fun n => ?_⟩
  obtain ⟨φ, he⟩ := hφ n
  rw [← he]
  exact φ.totalDegree_hom_le _

theorem IsVP.of_pProjects {p : Family F X} {q : Family F Y}
    (hq : IsVP q) (hpq : PProjects p q)
    (hvar : PolynomiallyBounded (fun n => Fintype.card (X n))) : IsVP p := by
  refine ⟨hq.1.of_pProjects hpq hvar, ?_⟩
  obtain ⟨r, hr, hφ⟩ := hpq
  apply (hq.2.comp hr).of_le
  intro n
  obtain ⟨φ, he⟩ := hφ n
  rw [← he]
  exact circuitSize_projection_le _ _

/-- Extend a projection of visible variables by the identity on witness variables. -/
def Projection.withWitness {σ τ W : Type} (φ : Projection F σ τ) :
    Projection F (σ ⊕ W) (τ ⊕ W) :=
  Sum.elim (fun i => (φ i).map Sum.inl id) (fun i => .inl (.inr i))

/-- Specializing the Boolean witness before or after the visible projection agrees. -/
theorem Projection.witnessValue_comp {σ τ W : Type} (φ : Projection F σ τ) (y : W → Bool) :
    (witnessValue (X := τ) y).comp (φ.withWitness.hom) =
      φ.hom.comp (witnessValue (X := σ) y) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [Projection.hom, witnessValue]
  · rintro (i | j)
    · cases h : φ i <;> simp [Projection.withWitness, Projection.hom, witnessValue, h]
    · cases h : y j <;> simp [Projection.withWitness, Projection.hom, witnessValue, h]

theorem IsVNP.of_pProjects {p : Family F X} {q : Family F Y}
    (hq : IsVNP q) (hpq : PProjects p q)
    (hvar : PolynomiallyBounded (fun n => Fintype.card (X n))) : IsVNP p := by
  obtain ⟨hqf, W, instW, g, hw, hg, hsum⟩ := hq
  let : ∀ n, Fintype (W n) := instW
  refine ⟨hqf.of_pProjects hpq hvar, ?_⟩
  obtain ⟨r, hr, hproj⟩ := hpq
  choose φ hφ using hproj
  let s : Family F (fun n => X n ⊕ W (r n)) := fun n => (φ n).withWitness.hom (g (r n))
  refine ⟨fun n => W (r n), fun n => instW (r n), s, hw.comp hr, ?_, ?_⟩
  · apply hg.of_pProjects ⟨r, hr, fun n => ⟨(φ n).withWitness, rfl⟩⟩
    simpa only [Fintype.card_sum] using hvar.add (hw.comp hr)
  · intro n
    rw [← hφ n, hsum, map_sum]
    apply Finset.sum_congr rfl
    intro y _
    exact DFunLike.congr_fun ((φ n).witnessValue_comp y).symm _

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ProjectionComposition
section
/-!
# Composition of polynomial projections

Following two variable-or-constant substitutions gives another substitution of
the same kind. For families, the source length is obtained by composing the two
polynomially bounded index functions.
-/

namespace OAI
namespace Computability
namespace VPVNP

variable {R σ τ υ : Type*}

/-- Follow a variable of the intermediate polynomial through the second projection. -/
def Projection.comp (ψ : Projection R τ υ) (φ : Projection R σ τ) : Projection R σ υ :=
  fun i => (φ i).elim ψ Sum.inr

theorem Projection.hom_comp [CommSemiring R] (ψ : Projection R τ υ) (φ : Projection R σ τ) :
    (ψ.comp φ).hom = ψ.hom.comp φ.hom := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [Projection.hom]
  · intro i
    cases hi : φ i <;> simp [Projection.comp, Projection.hom, hi]

/-- A p-projection of a p-projection is a p-projection. -/
theorem PProjects.trans {F : Type*} [Field F] {X Y Z : ℕ → Type}
    {p : Family F X} {q : Family F Y} {s : Family F Z}
    (hpq : PProjects p q) (hqs : PProjects q s) : PProjects p s := by
  obtain ⟨r, hr, hφ⟩ := hpq
  obtain ⟨t, ht, hψ⟩ := hqs
  refine ⟨fun n => t (r n), ht.comp hr, fun n => ?_⟩
  obtain ⟨φ, heqφ⟩ := hφ n
  obtain ⟨ψ, heqψ⟩ := hψ (r n)
  exact ⟨φ.comp ψ, by rw [Projection.hom_comp, RingHom.comp_apply, heqψ, heqφ]⟩

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PerronBounds
section
/-!
# Bit lengths of Perron degrees and Macaulay dimensions

The coefficient count for a Perron relation permits a degree that depends on
the number of variables. Its binary logarithm remains polynomially bounded
when the variable count and the input-degree logarithm are polynomially
bounded. The same holds for the dimensions of the resulting Macaulay matrix.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

/-- The multiplier degree allowance obtained by substituting in a Perron
relation fits the paper's bound `H(d,t) = (2d)^(4(t+2))`. -/
theorem perronSimplexBound_le_paper_envelope {d t : ℕ} (hd : 3 ≤ d) :
    2 * (d + 1) * (perronSimplexBound (t + 1) (d + 1) + 1) ^ 2 ≤
      (2 * d) ^ (4 * (t + 2)) := by
  let b := 2 * d
  have hradix : 2 * (d + 2) ≤ b ^ 2 := by dsimp [b]; nlinarith
  have hcoef : 2 * (d + 1) ≤ b ^ 2 := by dsimp [b]; nlinarith
  have hpos : 1 ≤ (2 * (d + 2)) ^ (t + 1) := one_le_pow₀ (by omega)
  have hbase : perronSimplexBound (t + 1) (d + 1) + 1 ≤ b ^ (2 * (t + 1) + 1) := calc
    _ ≤ 3 * (2 * (d + 2)) ^ (t + 1) := by
      change 2 * (2 * (d + 2)) ^ (t + 1) + 1 ≤ _
      omega
    _ ≤ b * (b ^ 2) ^ (t + 1) :=
      Nat.mul_le_mul (by dsimp [b]; omega) (Nat.pow_le_pow_left hradix _)
    _ = _ := by rw [← pow_mul, pow_succ]; ac_rfl
  calc
    _ ≤ b ^ 2 * (b ^ (2 * (t + 1) + 1)) ^ 2 :=
      Nat.mul_le_mul hcoef (Nat.pow_le_pow_left hbase _)
    _ = b ^ (4 * (t + 2)) := by rw [← pow_mul, ← pow_add]; congr 1; omega

/-- The Perron degree has polynomial bit length even for input degrees of
polynomial bit length. -/
theorem polynomiallyBounded_clog_perronSimplexBound {m d : ℕ → ℕ} (hm : PolynomiallyBounded m)
    (hd : PolynomiallyBounded (fun n => Nat.clog 2 (d n))) :
    PolynomiallyBounded (fun n => Nat.clog 2 (perronSimplexBound (m n) (d n))) := by
  have hc := PolynomiallyBounded.clog (PolynomiallyBounded.const 2)
  exact PolynomiallyBounded.clog_mul hc (PolynomiallyBounded.clog_pow (PolynomiallyBounded.clog_mul hc
    (PolynomiallyBounded.clog_add hd (PolynomiallyBounded.clog (PolynomiallyBounded.const 1)))) hm)

/-- The paper's effective Nullstellensatz multiplier allowance has polynomial bit length. -/
theorem polynomiallyBounded_clog_paperBound {t d : ℕ → ℕ} (ht : PolynomiallyBounded t)
    (hd : PolynomiallyBounded (fun n => Nat.clog 2 (d n))) :
    PolynomiallyBounded (fun n => Nat.clog 2 ((2 * d n) ^ (4 * (t n + 2)))) :=
  PolynomiallyBounded.clog_pow (PolynomiallyBounded.clog_mul (PolynomiallyBounded.clog (PolynomiallyBounded.const 2)) hd)
    ((PolynomiallyBounded.const 4).mul (ht.add (PolynomiallyBounded.const 2)))

/-- Bit length of the actual index set of columns in a bounded coefficient matrix. -/
theorem polynomiallyBounded_clog_boundedMonomial {t D : ℕ → ℕ} (ht : PolynomiallyBounded t)
    (hD : PolynomiallyBounded (fun n => Nat.clog 2 (D n))) :
    PolynomiallyBounded (fun n => Nat.clog 2 (Fintype.card (BoundedMonomial (t n) (D n)))) :=
  (PolynomiallyBounded.clog_pow (PolynomiallyBounded.clog_add hD (PolynomiallyBounded.clog (PolynomiallyBounded.const 1))) ht).of_le
    fun _ => Nat.clog_mono_right _ (card_boundedMonomial_le _ _)

/-- For a Macaulay matrix formed from a certificate of multiplier degree `H`
and equations of degree `d`, both index sets have polynomial bit length. -/
theorem polynomiallyBounded_clog_macaulayDimensions {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {t H d : ℕ → ℕ} (ht : PolynomiallyBounded t)
    (hι : PolynomiallyBounded (fun n => Nat.clog 2 (Fintype.card (ι n))))
    (hH : PolynomiallyBounded (fun n => Nat.clog 2 (H n)))
    (hd : PolynomiallyBounded (fun n => Nat.clog 2 (d n))) :
    PolynomiallyBounded (fun n => Nat.clog 2 (Fintype.card (ι n × BoundedMonomial (t n) (H n)))) ∧
    PolynomiallyBounded (fun n => Nat.clog 2 (Fintype.card (BoundedMonomial (t n) (H n + d n)))) := by
  simp only [Fintype.card_prod]
  exact ⟨PolynomiallyBounded.clog_mul hι (polynomiallyBounded_clog_boundedMonomial ht hH),
    polynomiallyBounded_clog_boundedMonomial ht (PolynomiallyBounded.clog_add hH hd)⟩

/-- The bit-length allowance for the prime in the characteristic-zero reduction
stays polynomial even if the coefficients have singly exponential bit length. -/
theorem polynomiallyBounded_good_prime_bits {t H d b : ℕ → ℕ} (ht : PolynomiallyBounded t)
    (hH : PolynomiallyBounded (fun n => Nat.clog 2 (H n)))
    (hd : PolynomiallyBounded (fun n => Nat.clog 2 (d n)))
    (hb : PolynomiallyBounded (fun n => Nat.clog 2 (b n))) :
    PolynomiallyBounded (fun n => let a := Nat.clog 2 (H n + d n + 1) * t n
      2 * (a + Nat.clog 2 (a + b n + 2)) + 1) := by
  have ha := (PolynomiallyBounded.clog_add (PolynomiallyBounded.clog_add hH hd)
    (PolynomiallyBounded.clog (PolynomiallyBounded.const 1))).mul ht
  exact ((PolynomiallyBounded.const 2).mul (ha.add
    (PolynomiallyBounded.clog_add (PolynomiallyBounded.clog_add (PolynomiallyBounded.clog ha) hb)
      (PolynomiallyBounded.clog (PolynomiallyBounded.const 2))))).add (PolynomiallyBounded.const 1)

end RadicalCertificate

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.BalancedGrammar
section
/-! # Balanced degree factors of a graded circuit grammar

Section 4.2 uses the ideal generated by states of degree between one third and
two thirds of the output degree. In a binary production above that interval, at
least one child reaches its lower endpoint. This expresses the output as a sum
of multiples of the balanced states. Homogeneous projection retains only the
complementary degree of each multiplier.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar

open MvPolynomial

variable {R V H : Type*} [CommSemiring R] [Fintype V] [Fintype H] {n : ℕ}

/-- States whose declared degree lies in the balanced interval for `ℓ`. -/
abbrev BalancedIndex (n : ℕ) (H : Type*) (ℓ : ℕ) :=
  {s : Fin n × H // ℓ ≤ 3 * (s.1.val + 1) ∧ 3 * (s.1.val + 1) ≤ 2 * ℓ}

/-- The ideal generated by all balanced states. -/
noncomputable def balancedIdeal (G : ParseGrammar R V H n) (ℓ : ℕ) : Ideal (MvPolynomial V R) :=
  Ideal.span (Set.range (fun s : BalancedIndex n H ℓ => G.eval s.val.1 s.val.2))

/-- A state at or above the lower endpoint of the interval belongs to the balanced ideal. -/
theorem eval_mem_balancedIdeal (G : ParseGrammar R V H n) (ℓ : ℕ) (hℓ : 3 ≤ ℓ)
    (d : Fin n) (h : H) (hdeg : ℓ ≤ 3 * (d.val + 1)) : G.eval d h ∈ G.balancedIdeal ℓ := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h with
  | h d ih =>
    by_cases upper : 3 * (d.val + 1) ≤ 2 * ℓ
    · exact Ideal.subset_span ⟨⟨(d, h), hdeg, upper⟩, rfl⟩
    · rw [G.eval_binary (by omega) h]
      refine (G.balancedIdeal ℓ).sum_mem (fun b _ => (G.balancedIdeal ℓ).sum_mem
        (fun i _ => (G.balancedIdeal ℓ).sum_mem (fun j _ => ?_)))
      have sumDeg := split_degrees d b
      by_cases left : ℓ ≤ 3 * ((leftDegree d b).val + 1)
      · exact (G.balancedIdeal ℓ).mul_mem_right _
          ((G.balancedIdeal ℓ).mul_mem_left _ (ih _ (leftDegree_lt d b) i left))
      · exact (G.balancedIdeal ℓ).mul_mem_left _ (ih _ (rightDegree_lt d b) j (by omega))

/-- Explicit linear combination indexed by the balanced states, with polynomial coefficients. -/
theorem exists_balanced_expansion (G : ParseGrammar R V H n) (ℓ : ℕ) (hℓ : 3 ≤ ℓ)
    (d : Fin n) (h : H) (hdeg : ℓ ≤ 3 * (d.val + 1)) :
    ∃ m : BalancedIndex n H ℓ → MvPolynomial V R,
      G.eval d h = ∑ b, m b * G.eval b.val.1 b.val.2 := by
  obtain ⟨m, hm⟩ := Ideal.mem_span_range_iff_exists_fun.mp (G.eval_mem_balancedIdeal ℓ hℓ d h hdeg)
  exact ⟨m, hm.symm⟩

omit [Fintype V] in
private theorem component_mul_homogeneous {p q : MvPolynomial V R} {j t : ℕ}
    (hq : q.IsHomogeneous j) (hjt : j ≤ t) :
    homogeneousComponent t (p * q) = homogeneousComponent (t - j) p * q := by
  classical
  rw [homogeneousComponent_mul, Finset.sum_eq_single (t - j, j)]
  · rw [homogeneousComponent_eq_self hq]
  · rintro ⟨a, b⟩ hab hneq
    have hs : a + b = t := Finset.mem_antidiagonal.mp hab
    have hb : b ≠ j := by rintro rfl; apply hneq; congr 1; omega
    simp [homogeneousComponent_of_mem hq, hb]
  · intro hn
    exact (hn (Finset.mem_antidiagonal.mpr (by simpa using Nat.sub_add_cancel hjt))).elim

/-- Above the balanced interval, each multiplier may be taken homogeneous of
exactly the complementary degree. -/
theorem exists_homogeneous_balanced_expansion (G : ParseGrammar R V H n) (ℓ : ℕ) (hℓ : 3 ≤ ℓ)
    (d : Fin n) (h : H) (high : 2 * ℓ < 3 * (d.val + 1)) :
    ∃ m : BalancedIndex n H ℓ → MvPolynomial V R,
      (∀ b, (m b).IsHomogeneous (d.val + 1 - (b.val.1.val + 1))) ∧
      G.eval d h = ∑ b, m b * G.eval b.val.1 b.val.2 := by
  obtain ⟨m, hm⟩ := G.exists_balanced_expansion ℓ hℓ d h (by omega)
  refine ⟨fun b => homogeneousComponent (d.val + 1 - (b.val.1.val + 1)) (m b),
    fun _ => homogeneousComponent_isHomogeneous _ _, ?_⟩
  calc
    G.eval d h = homogeneousComponent (d.val + 1) (G.eval d h) :=
      (homogeneousComponent_eq_self (G.eval_isHomogeneous d h)).symm
    _ = ∑ b, homogeneousComponent (d.val + 1) (m b * G.eval b.val.1 b.val.2) := by
      rw [hm, map_sum]
    _ = _ := by
      refine Finset.sum_congr rfl fun b _ => component_mul_homogeneous (G.eval_isHomogeneous ..) ?_
      have := b.property.2
      omega

end ParseGrammar

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.HamiltonianRelabel
section
/-!
# Weighted directed Hamiltonian cycles on a finite vertex type

Relabel the vertices by matrix indices, substitute zero on forbidden arcs, and
put the indicated variable or scalar on each allowed arc. In the resulting
formal polynomial only the permitted spanning permutations contribute.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial
open scoped Classical

private theorem cycle_relabel {α β : Type*} (e : α ≃ β) {π : Equiv.Perm α}
    (h : π.IsCycleOn Set.univ) : (e.permCongr π).IsCycleOn Set.univ := by
  refine ⟨(e.permCongr π).bijective.bijOn_univ, fun x _ y _ => ?_⟩
  obtain ⟨i, hi⟩ := h.2 (Set.mem_univ (e.symm x)) (Set.mem_univ (e.symm y))
  refine ⟨i, ?_⟩
  change (e.permCongrHom π ^ i) x = y
  rw [← map_zpow]
  simp only [Equiv.permCongrHom_coe, Equiv.permCongr_apply, hi, Equiv.apply_symm_apply]

/-- The projected matrix has the given arc label on allowed arcs and zero elsewhere. -/
theorem hamiltonian_projection_on_allowed {V R τ : Type*} [Fintype V] [CommRing R] {m : ℕ}
    (e : Fin m ≃ V) (hm : 0 < m) (ok : V → V → Prop) (w : V → V → τ ⊕ R) :
    ∃ ψ : Projection R (Fin m × Fin m) τ, ψ.hom (hamiltonianCyclePolynomial R m) =
      ∑ π : {π : Equiv.Perm V // π.IsCycleOn Set.univ ∧ ∀ i, ok i (π i)},
        ∏ i, (w i (π.val i)).elim X C := by
  classical
  let ψ : Projection R (Fin m × Fin m) τ := fun (i,j) =>
    if ok (e i) (e j) then w (e i) (e j) else .inr 0
  let good (π : Equiv.Perm V) := π.IsCycleOn Set.univ ∧ ∀ i, ok i (π i)
  let weight (π : Equiv.Perm V) := ∏ i, (w i (π i)).elim (X (R := R)) C
  refine ⟨ψ, ?_⟩
  change ψ.hom (hamiltonianCyclePolynomial R m) = ∑ π : {π // good π}, weight π.val
  rw [← Finset.sum_subtype (Finset.univ.filter good) (by simp) weight, Finset.sum_filter,
    ← e.permCongr.sum_comp (fun π => if good π then weight π else 0)]
  simp only [hamiltonianCyclePolynomial, spanningCycles, map_sum, Finset.sum_filter,
    hm, true_and]
  apply Finset.sum_congr rfl
  intro π _
  have hc : (e.permCongr π).IsCycleOn Set.univ ↔ π.IsCycleOn Set.univ := by
    constructor
    · intro hc
      have hr := cycle_relabel e.symm hc
      change (e.permCongr.symm (e.permCongr π)).IsCycleOn Set.univ at hr
      rw [Equiv.symm_apply_apply] at hr
      exact hr
    · exact cycle_relabel e
  by_cases hcycle : π.IsCycleOn Set.univ
  · simp only [hcycle, ite_true, good, hc, true_and, map_prod]
    by_cases hok : ∀ i, ok i (e.permCongr π i)
    · rw [ite_eq_left hok]
      dsimp only [weight]
      rw [← e.prod_comp (fun i => (w i (e.permCongr π i)).elim X C)]
      apply Finset.prod_congr rfl
      intro i _
      have hi : ok (e i) (e (π i)) := by simpa using hok (e i)
      simp [Projection.hom, ψ, hi]
    · rw [ite_eq_right hok]
      obtain ⟨v, hv⟩ := not_forall.mp hok
      apply Finset.prod_eq_zero (Finset.mem_univ (e.symm v))
      have hi : ¬ok v (e (π (e.symm v))) := hv
      simp [Projection.hom, ψ, hi]
  · simp [hcycle, good, hc]

end VPVNP
end Computability
end OAI
end
