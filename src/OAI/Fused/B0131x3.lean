-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0034x0
import OAI.Computability.BorderVNP.ModelBaseChange
import OAI.Computability.BorderVNP.ModelOrdinary
import OAI.Computability.BorderVNP.TransferRate
import OAI.Computability.BorderVNP.OrderedRankDescent
import OAI.Fused.B0018
import OAI.Fused.B0099x9
import OAI.Fused.B0020x0
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Finiteness.Cardinality
import OAI.Fused.B0083

-- SOURCE OAI.Computability.BorderVNP.Rate
section
/-!
# The rate and characteristic quantifiers in Theorem 1.1

The absolute coefficient comes from the two rounded scales in §4. A single
small circuit at a sufficiently large length supplies a fixed shortening, to
which the stretch lemma can then be applied at *all* sufficiently large lengths.
The field extension argument in §2.1 subsequently transfers a single threshold
to every field in the chosen characteristic.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Rate
universe u

open Filter
open BorderVNP.Crossing

/-- The exponent coefficient after allowing for both floors in the §4 construction. -/
noncomputable def crossingConstant (c₀ c₁ c₂ : ℝ) : ℝ :=
  c₂ * (Real.sqrt (c₀ / 2) * (c₁ / 2) ^ (5 / 4 : ℝ))

/-- The rate coefficient depends only on the absolute constants chosen for §4. -/
theorem crossingConstant_pos {c₀ c₁ c₂ : ℝ} (h₀ : 0 < c₀) (h₁ : 0 < c₁) (h₂ : 0 < c₂) :
    0 < crossingConstant c₀ c₁ c₂ := by
  unfold crossingConstant
  positivity

/-- The last paragraph of §4.4. The stretch exponent may depend on the shortening
selected at one exceptional length. The final coefficient depends only on the
parameters of the crossing, even if the threshold depends on the characteristic. -/
theorem eventual_rate_of_single_shortening {c₀ c₁ c₂ : ℝ} (h₀ : 0 < c₀) (h₁ : 0 < c₁)
    (h₂ : 0 < c₂) (s : ℕ → ℕ) (shortening : Prop)
    (small : ∀ᶠ n : ℕ in atTop,
      (s n : ℝ) ≤ (2 : ℝ) ^ (c₂ * (width c₁ n * Real.sqrt (directions c₀ (width c₁ n)))) →
        shortening)
    (stretch : shortening → ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n : ℝ) ^ ε) ≤ s n) :
    ∀ᶠ n : ℕ in atTop, rate (crossingConstant c₀ c₁ c₂) n ≤ s n := by
  apply eventually_large_of_stretch
  intro hbad
  apply stretch
  obtain ⟨n, hn, hc, hw⟩ := (hbad.and_eventually (small.and (width_sqrt_directions h₀ h₁))).exists
  apply hc
  apply hn.le.trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [crossingConstant, mul_assoc]
  exact mul_le_mul_of_nonneg_left hw.1 h₂.le

/-- A positive coefficient in the logarithmic rate beats every fixed polynomial
exponent. In particular it also excludes polynomial size with an arbitrary
multiplicative constant and length cutoff. -/
theorem superpolynomial_of_rate {c : ℝ} (hc : 0 < c) {s : ℕ → ℕ}
    (h : ∀ᶠ n : ℕ in atTop, rate c n ≤ s n) : VPVNP.EventuallySuperpolynomial s := by
  intro C _
  apply eventually_atTop.1
  filter_upwards [eventually_atTop.2 (eventually_pow_lt_rate hc C), h] with n hp hs
  exact_mod_cast hp.trans_le hs

/-- An explicit VNP family with the component rate separates VNP from the usual
full-coefficient border VP class on the same variable types. -/
theorem vnp_not_subset_of_rate {F : Type*} [Field F] {X : ℕ → Type} [∀ n, Fintype (X n)]
    (p : VPVNP.Family F X) (d : ℕ → ℕ) (hp : VPVNP.IsVNP p) {c : ℝ} (hc : 0 < c)
    (hsize : ∀ᶠ n : ℕ in atTop, rate c n ≤ borderSize (d n) (p n)) :
    ¬ {g : VPVNP.Family F X | VPVNP.IsVNP g} ⊆ {g | IsBorderVP g} := by
  intro incl
  exact not_isBorderVP_of_eventual_size (superpolynomial_of_rate hc hsize) (incl hp)

/-- Scalar extension gives a threshold for each characteristic before the field
is quantified. Ground estimates suffice over the rationals and the prime fields. -/
theorem uniform_of_prime_fields {σ : ℕ → Type*} (f : ∀ n, MvPolynomial (σ n) ℤ)
    (d : ℕ → ℕ) (c : ℝ)
    (zero : ∀ᶠ n : ℕ in atTop,
      rate c n ≤ borderSize (d n) (MvPolynomial.map (Int.castRingHom ℚ) (f n)))
    (prime : ∀ q : ℕ, ∀ hq : q.Prime, letI : Fact q.Prime := ⟨hq⟩
      ∀ᶠ n : ℕ in atTop,
        rate c n ≤ borderSize (d n) (MvPolynomial.map (Int.castRingHom (ZMod q)) (f n))) :
    ∀ q : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ (F : Type u) [Field F] [CharP F q],
      rate c n ≤ borderSize (d n) (MvPolynomial.map (Int.castRingHom F) (f n)) := by
  intro q
  have lift (K : Type) [Field K] [CharP K q]
      (h : ∀ᶠ n : ℕ in atTop,
        rate c n ≤ borderSize (d n) (MvPolynomial.map (Int.castRingHom K) (f n))) :
      ∃ N : ℕ, ∀ n ≥ N, ∀ (F : Type u) [Field F] [CharP F q],
        rate c n ≤ borderSize (d n) (MvPolynomial.map (Int.castRingHom F) (f n)) := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    refine ⟨N, fun n hn F _ _ => ?_⟩
    rw [← borderSize_intCast_eq (K := K) (F := F) q (d n) (f n)]
    exact hN n hn
  by_cases hz : q = 0
  · subst q
    exact lift ℚ zero
  by_cases hp : q.Prime
  · let : Fact q.Prime := ⟨hp⟩
    exact lift (ZMod q) (prime q hp)
  · refine ⟨0, fun _ _ F _ _ => ?_⟩
    exact ((CharP.char_is_prime_or_zero F q).elim hp hz).elim

end Rate

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ModelGroundImage
section
/-!
# Border size using circuits with constants in the ground field

Section 2.1 takes the circuit image over the algebraic closure of the ground
field. This file compares that image with the Zariski closure of outputs of
circuits whose constants lie in the ground field. A lower bound for the
geometric image gives the same gate-count lower bound for this second model.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial

variable {F σ : Type*} [Field F]

/-- Least size using the Zariski closure of the degree components of actual
circuits whose constants are drawn from `F`. -/
noncomputable def groundBorderSize (d : ℕ) (p : MvPolynomial σ F) : ℕ := by
  classical
  exact Nat.find (show ∃ s, geometricApprox d s p from ⟨_, geometricApprox_circuitSize d p⟩)

/-- Any approximation by ground-field circuits is allowed in the geometric model. -/
theorem borderApprox_of_ground {d s : ℕ} {p : MvPolynomial σ F}
    (hp : geometricApprox d s p) : BorderApprox d s p := by
  unfold BorderApprox geometricApprox
  rw [coeffVector_map]
  apply map_mem_imageClosure _ hp
  rintro _ ⟨m, hm, c, rfl⟩
  exact ⟨m, hm, c.mapConstants _, by rw [c.map_polynomial, coeffVector_map]⟩

/-- Transfers a geometric border-size lower bound to the literal ground-field
image at each length and in every characteristic. -/
theorem borderSize_le_groundBorderSize (d : ℕ) (p : MvPolynomial σ F) :
    borderSize d p ≤ groundBorderSize d p := by
  classical
  exact borderSize_le_iff.mpr (borderApprox_of_ground
    (Nat.find_spec (show ∃ s, geometricApprox d s p from ⟨_, geometricApprox_circuitSize d p⟩)))

/-- Over an infinite field the two minima agree. -/
theorem borderSize_eq_groundBorderSize [Infinite F] (d : ℕ) (p : MvPolynomial σ F) :
    borderSize d p = groundBorderSize d p := by
  classical
  refine le_antisymm (borderSize_le_groundBorderSize ..) (Nat.find_min' _ ?_)
  exact geometricApprox_of_baseChange (E := AlgebraicClosure F) (borderSize_spec d p)

namespace Ordered

private theorem exists_ground_approximation (d : ℕ) (p : WordPoly F σ) :
    ∃ s, coefficients d p ∈ imageClosure (degreeImage F σ d s) := by
  obtain ⟨m, c, hc⟩ := exists_output p
  exact ⟨m, subset_imageClosure _ ⟨m, le_rfl, c, congrArg (coefficients d) hc⟩⟩

/-- Least size for the closure of actual ground-field word coefficient vectors. -/
noncomputable def groundBorderSize (d : ℕ) (p : WordPoly F σ) : ℕ := by
  classical
  exact Nat.find (exists_ground_approximation d p)

/-- Extending the constants preserves an approximation of a word coefficient
vector on the ground-field image. -/
theorem approximates_of_ground {d s : ℕ} {p : WordPoly F σ}
    (hp : coefficients d p ∈ imageClosure (degreeImage F σ d s)) : approximates d s p := by
  apply map_mem_imageClosure _ hp
  rintro _ ⟨m, hm, c, rfl⟩
  exact ⟨m, hm, c.mapConstants _, coefficients_mapConstants ..⟩

/-- A geometric lower bound for ordered circuits applies to the original field. -/
theorem borderSize_le_groundBorderSize (d : ℕ) (p : WordPoly F σ) :
    borderSize d p ≤ groundBorderSize d p := by
  classical
  exact borderSize_le_iff.mpr (approximates_of_ground (Nat.find_spec (exists_ground_approximation d p)))

/-- The two ordered sizes agree for all infinite ground fields. -/
theorem borderSize_eq_groundBorderSize [Infinite F] (d : ℕ) (p : WordPoly F σ) :
    borderSize d p = groundBorderSize d p := by
  classical
  refine le_antisymm (borderSize_le_groundBorderSize ..) (Nat.find_min' _ ?_)
  exact (degreeImage_closure_extend_iff (E := AlgebraicClosure F) _).mp (borderSize_le_iff.mp le_rfl)

end Ordered

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingShortening
section
/-!
# Turning a border identity into an exact network identity

The interpolation terms in Lemma 3.3 are disjoint unions of genuine networks.
A scalar is inserted at one local tensor. All external terminals retain their
positions, and the strict length comparison includes the cost of broadcasting
one copy of the integral selector to each terminal.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open Filter
open scoped BigOperators Classical
variable {D : ℕ} {P : Type} [Fintype P] [Nonempty P] {bits : P → ℕ} {K : Type*} [Field K]

/-- An exact sum of placed networks on the separate slots of a power of a tensor. -/
structure PowerNetworks (f : Ports bits → K) (place : P → EuclideanSpace ℝ (Fin D))
    (t : ℕ) where
  /-- Number of exact summands. -/
  count : ℕ
  /-- Topology, placement and widths of each summand. -/
  net : Fin count → Network D (Fin t × P) (fun ip => bits ip.2)
  /-- Field-valued local tables, including the interpolation scalars. -/
  table : ∀ a, (net a).Tables K
  placed : ∀ a, (net a).PlacedAt (fun ip => place ip.2)
  exact_sum : ∀ x : Ports (fun ip : Fin t × P => bits ip.2),
    (∏ i, f (fun p => x (i,p))) = ∑ a, (net a).value (table a) x

/-- The tensor-power expansion for fixed placed shapes can be implemented by
actual local networks. Every summand uses at most `t * w` wire length. -/
theorem network_power_interpolation {α : Type*} {L t : ℕ} (ht : 0 < t)
    (N : Fin L → Network D P bits) (T : ∀ _ : α, ∀ i, (N i).Tables K)
    {f : Ports bits → K} {place : P → EuclideanSpace ℝ (Fin D)} {w : ℝ}
    (hf : f ∈ imageClosure (Set.range fun z => ∑ i, (N i).value (T z i)))
    (hp : ∀ i, (N i).PlacedAt place) (hw : ∀ i, (N i).cost ≤ w) :
    ∃ e : PowerNetworks f place t, e.count ≤ (t+1) ^ Fintype.card (Ports bits) * L ^ t ∧
      ∀ a, (e.net a).cost ≤ t * w := by
  classical
  let term (z : α) (i : Fin L) := (N i).value (T z i)
  obtain ⟨b, hb, par, c, he⟩ := interpolate_network_sums term hf t
  let W := Fin b × (Fin t → Fin L)
  let idx := (Fintype.equivFin W).symm
  let net (a : W) := Network.parallel (fun j : Fin t => N (a.2 j))
  let T' (a : W) := Network.parallelTables (fun j : Fin t => N (a.2 j))
    (fun j => T (par a.1) (a.2 j))
  let first (a : W) : (net a).Site :=
    (net a).attach (⟨0, ht⟩, Classical.choice ‹Nonempty P›)
  let table (a : W) := (net a).scaleTable (first a) (c a.1) (T' a)
  have hterm (a : W) (x : Ports (fun ip : Fin t × P => bits ip.2)) :
      (net a).value (table a) x = c a.1 * ∏ j, term (par a.1) (a.2 j) (fun p => x (j,p)) := by
    rw [Network.value_scaleTable, Network.parallel_value]
  let e : PowerNetworks f place t := {
    count := Fintype.card W
    net := net ∘ idx
    table := fun a => table (idx a)
    placed := fun a => Network.parallel_placedAt _ (fun j => hp ((idx a).2 j))
    exact_sum := fun x => by
      change _ = ∑ a, (net (idx a)).value (table (idx a)) x
      rw [idx.sum_comp (fun a => (net a).value (table a) x)]
      simp_rw [hterm]
      rw [Fintype.sum_prod_type]
      exact he (fun j p => x (j,p)) }
  refine ⟨e, ?_, ?_⟩
  · change Fintype.card W ≤ _
    simp only [W, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
    exact Nat.mul_le_mul_right _ (hb.trans (powersCount_le_polynomial _ _ Fintype.card_pos))
  · intro a
    change (Network.parallel _).cost ≤ _
    rw [Network.parallel_cost]
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin t)))
      (fun j _ => hw ((idx a).2 j))

/-- If the per-copy budget (3.1) is strict, one positive power of the limiting
tensor has an exact sum whose genuine networks and rounded selector cost fit
strictly below the `2 * D * t * m` direct-wire length. -/
theorem network_power_strict_saving {α : Type*} {m L : ℕ} (hL : 0 < L)
    (N : Fin L → Network D P bits) (T : ∀ _ : α, ∀ i, (N i).Tables K)
    {f : Ports bits → K} {place : P → EuclideanSpace ℝ (Fin D)} {w : ℝ}
    (hf : f ∈ imageClosure (Set.range fun z => ∑ i, (N i).value (T z i)))
    (hp : ∀ i, (N i).PlacedAt place) (hw : ∀ i, (N i).cost ≤ w)
    (hsave : w + 2 * D * Real.logb 2 L < 2 * D * m) :
    ∃ t : ℕ, 0 < t ∧ ∃ e : PowerNetworks f place t,
      (∀ a, (e.net a).cost ≤ t * w) ∧
        (t : ℝ) * w + 2 * D * (Nat.clog 2 e.count : ℝ) < t * (2 * D * m) := by
  classical
  obtain ⟨t, ht, hbudget⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and
      (eventually_selector_strict_saving D m L (Fintype.card (Ports bits)) w hL hsave)).exists
  obtain ⟨e, hc, he⟩ := network_power_interpolation ht N T hf hp hw
  exact ⟨t, ht, e, he, hbudget e.count hc⟩

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingIdentity
section
/-!
# The antipodal identity supplied by border interpolation

All power slots are gathered at their original terminals into a single cable
of width `t*m`. The resulting exact finite identity already pays for a selector
sent to every terminal, as required before using the histogram wiring.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open scoped BigOperators
variable {D m t : ℕ} {K : Type*} [Field K]

/-- Equality of the antipodal words in every coordinate direction. -/
def antipodalTensor (K : Type*) [Field K] (D m : ℕ)
    (x : Ports (fun _ : Fin D × Bool => m)) : K :=
  if ∀ i : Fin D, x (i, false) = x (i, true) then 1 else 0

/-- The bundled antipodal tensor is the product of the equality tests on all its slots. -/
theorem antipodalTensor_bundle (x : Ports (fun _ : Fin D × Bool => t * m)) :
    antipodalTensor K D (t*m) x =
      ∏ j : Fin t, antipodalTensor K D m (fun p => Network.portSlices x (j,p)) := by
  classical
  have hslice : (∀ i : Fin D, x (i, false) = x (i, true)) ↔
      ∀ (j : Fin t) (i : Fin D),
        Network.portSlices x (j, (i,false)) = Network.portSlices x (j, (i,true)) := by
    constructor
    · intro h j i
      funext k
      exact congrFun (h i) _
    · intro h i
      funext k
      obtain ⟨⟨j,l⟩, rfl⟩ := finProdFinEquiv.surjective k
      exact congrFun (h j i) l
  unfold antipodalTensor
  by_cases h : ∀ i : Fin D, x (i,false) = x (i,true)
  · simp [h, hslice.mp h]
  · rw [ite_eq_right h]
    obtain ⟨j, hj⟩ := not_forall.mp (mt hslice.mpr h)
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)).symm

/-- A one-copy antipodal identity with the rounded selector cost charged separately.
The cap is common to all terms, so every histogram has the same strict budget. -/
structure PaidIdentity (K : Type*) [Field K] (D m : ℕ) where
  /-- Exact summands, each encoded by a selector word of fixed width. -/
  count : ℕ
  /-- Actual finite cable layouts of the summands. -/
  net : Fin count → Network D (Fin D × Bool) (fun _ => m)
  /-- All field entries needed to realize the exact identity. -/
  table : ∀ a, (net a).Tables K
  placed : ∀ a, (net a).PlacedAt antipodalPosition
  identity : ∀ x, antipodalTensor K D m x = ∑ a, (net a).value (table a) x
  /-- Uniform wire-length cap for an individual exact term. -/
  cap : ℝ
  cost_le : ∀ a, (net a).cost ≤ cap
  strict : cap + 2 * D * (Nat.clog 2 count : ℝ) < 2 * D * m

/-- Lemma 3.3, including the exact rebundled identity and the full control cost:
a finite list of fixed network topologies approximating the antipodal tensor below
the strict budget yields a paid identity at some positive multiple of the width. -/
theorem paidIdentity_of_border {α : Type*} {L : ℕ} (hD : 0 < D) (hL : 0 < L)
    (N : Fin L → Network D (Fin D × Bool) (fun _ => m))
    (T : ∀ _ : α, ∀ i, (N i).Tables K) {w : ℝ}
    (hf : antipodalTensor K D m ∈ imageClosure (Set.range fun z => ∑ i, (N i).value (T z i)))
    (hp : ∀ i, (N i).PlacedAt antipodalPosition) (hw : ∀ i, (N i).cost ≤ w)
    (hsave : w + 2 * D * Real.logb 2 L < 2 * D * m) :
    ∃ t : ℕ, 0 < t ∧ Nonempty (PaidIdentity K D (t*m)) := by
  classical
  let : NeZero D := ⟨Nat.ne_of_gt hD⟩
  obtain ⟨t, ht, e, hcost, hstrict⟩ := network_power_strict_saving hL N T hf hp hw hsave
  let base : Fin t := ⟨0, ht⟩
  refine ⟨t, ht, ⟨{
    count := e.count
    net := fun a => Network.rebundle (bits := fun _ : Fin D × Bool => m) (e.net a) base
    table := fun a => Network.rebundleTables (bits := fun _ : Fin D × Bool => m) (e.net a) base (e.table a)
    placed := fun a => Network.rebundle_placedAt (bits := fun _ : Fin D × Bool => m) (place := antipodalPosition) (e.net a) base (e.placed a)
    identity := ?_
    cap := t * w
    cost_le := ?_
    strict := ?_ }⟩⟩
  · intro x
    rw [antipodalTensor_bundle]
    simp_rw [Network.rebundle_value (bits := fun _ : Fin D × Bool => m)]
    exact e.exact_sum (Network.portSlices x)
  · intro a
    rw [Network.rebundle_cost (bits := fun _ : Fin D × Bool => m) (e.net a) base (e.placed a)]
    exact hcost a
  · push_cast
    linarith only [hstrict]

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingDescent
section
/-!
# Scalar fields of a finite shortening identity

The local arrays of a fixed shortening use only finitely many constants.
The network identity is a finite collection of integral polynomial relations
in these entries. Thus it descends to their field of definition, and good
reductions of a number-field tuple preserve its original widths and sites.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.PaidIdentity

open MvPolynomial
open scoped Classical BigOperators

variable {D m : ℕ} {K : Type*} [Field K]

/-- A local table address, comprising a term, a site, and the visible bit words. -/
abbrev Entry (e : PaidIdentity K D m) :=
  Σ a : Fin e.count, Σ v : (e.net a).Site,
    (∀ c : {c : (e.net a).Edge // (e.net a).src c = v ∨ (e.net a).dst c = v},
      Fin ((e.net a).width c.val) → Bool) ×
    (∀ _ : {p : Fin D × Bool // (e.net a).attach p = v}, Fin m → Bool)

/-- Look up the old field entry at a local address. -/
def entry (e : PaidIdentity K D m) (i : e.Entry) : K :=
  e.table i.1 i.2.1 i.2.2.1 i.2.2.2

/-- Substitute indeterminates for all local table entries. -/
private noncomputable def symbols (e : PaidIdentity K D m) (a : Fin e.count) :
    (e.net a).Tables (MvPolynomial e.Entry ℤ) :=
  fun v y x => X ⟨a, v, y, x⟩

private theorem eval_symbols (e : PaidIdentity K D m) {L : Type*} [Field L]
    (y : e.Entry → L) (a : Fin e.count) (x : Ports (fun _ : Fin D × Bool => m)) :
    eval₂Hom (Int.castRingHom L) y ((e.net a).value (e.symbols a) x) =
      (e.net a).value (fun v c p => y ⟨a, v, c, p⟩) x := by
  simp only [Network.value, Network.read, symbols, map_sum, map_prod, eval₂Hom_X']

/-- Any tuple preserving the integral relations of the table entries gives an
exact shortening with the same placements, widths and selector cost. -/
noncomputable def specialize {L : Type*} [Field L] (e : PaidIdentity K D m) (y : e.Entry → L)
    (h : ∀ q : MvPolynomial e.Entry ℤ,
      eval₂Hom (Int.castRingHom K) e.entry q = 0 → eval₂Hom (Int.castRingHom L) y q = 0) :
    PaidIdentity L D m where
  count := e.count
  net := e.net
  table a v c p := y ⟨a, v, c, p⟩
  placed := e.placed
  cap := e.cap
  cost_le := e.cost_le
  strict := e.strict
  identity x := by
    let b : ℤ := if ∀ i : Fin D, x (i, false) = x (i, true) then 1 else 0
    have hbK : (Int.castRingHom K) b = antipodalTensor K D m x := by
      simp [b, antipodalTensor, apply_ite]
    have hbL : (Int.castRingHom L) b = antipodalTensor L D m x := by
      simp [b, antipodalTensor, apply_ite]
    let q := C b - ∑ a, (e.net a).value (e.symbols a) x
    have hq : eval₂Hom (Int.castRingHom K) e.entry q = 0 := by
      rw [show q = _ from rfl, map_sub, eval₂Hom_C, map_sum, hbK]
      simp_rw [e.eval_symbols]
      exact sub_eq_zero.mpr (e.identity x)
    have hr := h q hq
    rw [show q = _ from rfl, map_sub, eval₂Hom_C, map_sum, hbL] at hr
    simp_rw [e.eval_symbols] at hr
    exact sub_eq_zero.mp hr

/-- The field generated over the chosen base by the finitely many table entries. -/
noncomputable def entryField (k : Type*) [Field k] [Algebra k K] (e : PaidIdentity K D m) :
    IntermediateField k K := IntermediateField.adjoin k (Set.range e.entry)

/-- For an algebraic extension, the field of the local tables has finite degree. -/
theorem finite_entryField (k : Type*) [Field k] [Algebra k K] [Algebra.IsAlgebraic k K]
    (e : PaidIdentity K D m) : FiniteDimensional k (e.entryField k) :=
  IntermediateField.finiteDimensional_adjoin
    (fun z _ => Algebra.IsIntegral.isIntegral (R := k) z)

/-- The exact finite identity is already defined over its field of entries. -/
noncomputable def descend (k : Type*) [Field k] [Algebra k K] (e : PaidIdentity K D m) :
    PaidIdentity (e.entryField k) D m := by
  let y (i : e.Entry) : e.entryField k :=
    ⟨e.entry i, IntermediateField.subset_adjoin k _ (Set.mem_range_self i)⟩
  refine e.specialize y fun q hq => ?_
  apply Subtype.val_injective
  let f := (e.entryField k).subtype
  change f (eval₂Hom (Int.castRingHom _) y q) = f 0
  rw [map_zero, map_eval₂Hom]
  exact hq

/-- In positive characteristic all the shortening entries lie in one finite field. -/
theorem finiteField_identity (k : Type*) [Field k] [Finite k] [Algebra k K]
    [Algebra.IsAlgebraic k K] (e : PaidIdentity K D m) :
    Finite (e.entryField k) ∧ Nonempty (PaidIdentity (e.entryField k) D m) := by
  let := e.finite_entryField k
  exact ⟨Module.finite_of_finite k, ⟨e.descend k⟩⟩

universe u

/-- For a fixed characteristic-zero shortening, all but finitely many rational
primes admit an exact shortening on the same terminal dimensions over a finite
field whose degree is bounded independently of the prime. -/
theorem goodReduction {K : Type u} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (e : PaidIdentity K D m) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ B : ℕ, ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ d →
      ∃ (E : Type u) (_ : Field E) (_ : CharP E p) (_ : Finite E),
        Nat.card E ≤ p ^ B ∧ Nonempty (PaidIdentity E D m) := by
  let F := e.entryField ℚ
  let : FiniteDimensional ℚ F := e.finite_entryField ℚ
  let : NumberField F := {}
  let f := e.descend ℚ
  obtain ⟨d, hd, hr⟩ := Specialization.exists_good_reduction F f.entry ∅ (by simp)
  refine ⟨d, hd, Module.finrank ℚ F, ?_⟩
  intro p hp hpd
  obtain ⟨E, _, _, _, y, hcard, hrel, _⟩ := hr p hp hpd
  exact ⟨E, inferInstance, inferInstance, inferInstance, hcard, ⟨f.specialize y hrel⟩⟩

end Crossing.PaidIdentity

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingProfiles
section
/-!
# The shortening rule at every multiplicity

The single finite identity in Lemma 3.3 generates every profile required in
Definition 3.1. All histograms share the same positive saving fraction. The
underlying site and cable sets are independent of the number of copies.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.PaidIdentity

open scoped BigOperators
variable {D m : ℕ} {K : Type*} [Field K]

private theorem terminal_ball (port : Fin D × Bool) : ‖antipodalPosition port‖ ≤ 1 := by
  rcases port with ⟨i,b⟩
  cases b <;> simp [antipodalPosition]

/-- The concrete profile wiring rule of a paid identity. The topology has
one selector spoke per physical terminal, independent of the multiplicity. -/
noncomputable def profile (e : PaidIdentity K D m) (j : ℕ) (p : Fin e.count → ℕ) :
    Network D (Fin D × Bool) (fun _ => j * m) :=
  Profile.network e.net antipodalPosition terminal_ball j p

/-- Local selector, routing, and original one-copy tables of the profile. -/
noncomputable def profileTables (e : PaidIdentity K D m) (j : ℕ) (p : Fin e.count → ℕ)
    (first : Fin D × Bool) : (e.profile j p).Tables K :=
  Profile.tables e.net antipodalPosition terminal_ball j p first e.table

/-- Every profile is a network on the same physical antipodal terminals. -/
theorem profile_placedAt (e : PaidIdentity K D m) (j : ℕ) (p : Fin e.count → ℕ) :
    (e.profile j p).PlacedAt antipodalPosition := Profile.network_placedAt e.net antipodalPosition terminal_ball j p

/-- Only the widths vary across histograms and multiplicities. -/
theorem profile_shape (e : PaidIdentity K D m) (j : ℕ) (p : Fin e.count → ℕ) :
    (e.profile j p).Site = (Unit ⊕ (Fin D × Bool) ⊕ Σ a, (e.net a).Site) ∧
    (e.profile j p).Edge = ((Fin D × Bool) ⊕ (Fin e.count × (Fin D × Bool)) ⊕ Σ a, (e.net a).Edge) :=
  ⟨rfl, rfl⟩

/-- Each profile realizes the sum over all ordered words with that histogram. -/
theorem profile_value (e : PaidIdentity K D m) (j : ℕ) (p : Fin e.count → ℕ)
    (first : Fin D × Bool) (x : Ports (fun _ : Fin D × Bool => j*m)) :
    (e.profile j p).value (e.profileTables j p first) x =
      ∑ word : Fin j → Fin e.count with Profile.histogram word = p,
        ∏ i, (e.net (word i)).value (e.table (word i)) (Profile.externalBlock x i) :=
  Profile.network_value e.net antipodalPosition terminal_ball p first e.table x

/-- Summing the profile contractions gives exactly the widened antipodal tensor. -/
theorem profile_sum (e : PaidIdentity K D m) (j : ℕ) (first : Fin D × Bool)
    (x : Ports (fun _ : Fin D × Bool => j*m)) :
    (∑ p ∈ Finset.univ.image (@Profile.histogram e.count j),
      (e.profile j p).value (e.profileTables j p first) x) = antipodalTensor K D (j*m) x := by
  classical
  simp_rw [e.profile_value]
  rw [Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem _ hi)]
  rw [antipodalTensor_bundle]
  simp_rw [e.identity, Fintype.prod_sum]
  rfl

/-- Definition 3.1's strict saving fraction is fixed before selecting either the
number of copies or a histogram. All selector and feeder cables are counted. -/
theorem profile_uniform_saving (e : PaidIdentity K D m) (hD : 0 < D) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ j (p : Fin e.count → ℕ), (∑ a, p a) = j →
      (e.profile j p).cost ≤ (1-ν) * (2*D*m*j) := by
  have hd : 0 < 2*(D:ℝ)*m := by positivity
  let ν := 1 - (e.cap + 2*D*(Nat.clog 2 e.count : ℝ)) / (2*D*m)
  refine ⟨ν, sub_pos.mpr ((div_lt_one hd).mpr e.strict), ?_⟩
  intro j p hp
  have h := Profile.network_cost_le e.net antipodalPosition terminal_ball e.placed j p hp e.cap e.cost_le
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul,
    Nat.cast_ofNat] at h
  calc
    _ ≤ j * (e.cap + (D:ℝ) * 2 * Nat.clog 2 e.count) := h
    _ = _ := by dsimp [ν]; field_simp; ring

end Crossing.PaidIdentity

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingNormalization
section
/-!
# Normalizing the existence of a shortening

Definition 3.1 provides one finite exact identity, a uniform positive saving and
one placed network for every ordered histogram sum. Even if the latter networks
are arbitrary, their number at multiplicity `j` is polynomial in `j`. One sufficiently
large `j` pays for a fresh selector on every terminal. At the new width, the explicit
profile construction realizes the additional fixed-configuration and wiring
requirements of Definition 3.1. In particular, testing existence by a paid identity
is exact in both branches of the dichotomy in §§14–15.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open Filter

variable {K : Type*} [Field K] {D m : ℕ}

/-- The finite one-copy identity and all of its uniformly shorter histogram contractions.
The witnesses here can choose any placed realization of each histogram. The normalization
theorem produces witnesses using the explicit fixed wiring in `PaidIdentity.profile`. -/
structure ProfileShortening (K : Type*) [Field K] (D m : ℕ) where
  /-- Number of terms of the starting identity. -/
  count : ℕ
  /-- One-copy summands. -/
  term : Fin count → Network D (Fin D × Bool) (fun _ => m)
  /-- Field entries at the sites of a one-copy summand. -/
  table : ∀ a, (term a).Tables K
  placed : ∀ a, (term a).PlacedAt antipodalPosition
  identity : ∀ x, antipodalTensor K D m x = ∑ a, (term a).value (table a) x
  /-- Uniform fractional saving. -/
  saving : ℝ
  saving_pos : 0 < saving
  /-- Realization of each attainable histogram on the original terminal positions. -/
  realization : ∀ j, 0 < j → ∀ p ∈ Profile.profiles count j,
    ∃ N : Network D (Fin D × Bool) (fun _ => j*m), ∃ T : N.Tables K,
      N.PlacedAt antipodalPosition ∧ N.cost ≤ (1-saving) * (2*D*m*j) ∧
      ∀ x, N.value T x = ∑ w : Fin j → Fin count with Profile.histogram w = p,
        ∏ i, (term (w i)).value (table (w i)) (Profile.externalBlock x i)

/-- The existential shortening condition, including the positive width and the lower
bound of two on the number of directions. -/
def HasProfileShortening (K : Type*) [Field K] : Prop :=
  ∃ D ≥ 2, ∃ m > 0, Nonempty (ProfileShortening K D m)

/-- The canonical histogram construction gives all the witnesses of Definition 3.1. -/
theorem PaidIdentity.profileShortening (e : PaidIdentity K D m) (hD : 0 < D) (hm : 0 < m) :
    Nonempty (ProfileShortening K D m) := by
  obtain ⟨ν, hν, hcost⟩ := e.profile_uniform_saving hD hm
  let first : Fin D × Bool := (⟨0,hD⟩,false)
  refine ⟨⟨e.count, e.net, e.table, e.placed, e.identity, ν, hν, ?_⟩⟩
  intro j _ p hp
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hp
  have hs : ∑ a, Profile.histogram w a = j := by
    simpa using (Profile.cableWidth w rfl (fun _ => 1)).symm
  exact ⟨e.profile j _, e.profileTables j _ first, e.profile_placedAt j _, hcost j _ hs,
    e.profile_value j _ first⟩

/-- A polynomial number of exact terms with the stated per-copy saving produces a
paid identity at a positive multiple of the width. This uses the rounded binary
selector cost even for terms realized by unrelated configurations. -/
theorem paidIdentity_of_polynomial_sums {A : ℕ} {ν : ℝ} (hD : 0 < D) (hm : 0 < m) (hν : 0 < ν)
    (powers : ∀ j > 0, ∃ B ≤ (j+1)^A,
      ∃ N : Fin B → Network D (Fin D × Bool) (fun _ => j*m), ∃ T : ∀ a, (N a).Tables K,
      (∀ a, (N a).PlacedAt antipodalPosition) ∧
      (∀ a, (N a).cost ≤ (1-ν)*(2*D*m*j)) ∧
      ∀ x, antipodalTensor K D (j*m) x = ∑ a, (N a).value (T a) x) :
    ∃ j > 0, Nonempty (PaidIdentity K D (j*m)) := by
  let w : ℝ := (1-ν)*(2*D*m)
  have hsave : w + 2*D*Real.logb 2 1 < 2*D*m := by
    have hpos : 0 < 2 * (D : ℝ) * m := by positivity
    simp only [Real.logb_one, mul_zero, add_zero, w]
    nlinarith only [mul_pos hν hpos]
  obtain ⟨j,hj,hsel⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (eventually_selector_strict_saving D m 1 A w (by decide) (by simpa using hsave))).exists
  obtain ⟨B,hB,N,T,hp,hc,he⟩ := powers j hj
  refine ⟨j,hj,⟨⟨B,N,T,hp,he,j*w,?_,?_⟩⟩⟩
  · intro a
    exact (hc a).trans_eq (by dsimp [w]; ring)
  · have h := hsel B (by simpa only [one_pow, mul_one] using hB)
    push_cast
    linarith only [h]

/-- The ordered histogram identities sum to a polynomial-size exact network sum.
Reindexing these profiles by a finite ordinal introduces no extra summands. -/
theorem ProfileShortening.paidAtMultiple (s : ProfileShortening K D m) (hD : 0 < D) (hm : 0 < m) :
    ∃ j > 0, Nonempty (PaidIdentity K D (j*m)) := by
  classical
  apply paidIdentity_of_polynomial_sums (A := s.count) hD hm s.saving_pos
  intro j hj
  let P := Profile.profiles s.count j
  choose N T hp hc hv using fun p : ↥P => s.realization j hj p.val p.property
  let e := (Fintype.equivFin ↥P).symm
  refine ⟨Fintype.card ↥P, ?_, N ∘ e, fun i => T (e i), fun i => hp (e i), fun i => hc (e i), ?_⟩
  · simpa only [P, Fintype.card_coe] using Profile.profile_count s.count j
  · intro x
    change antipodalTensor K D (j*m) x = ∑ i, (N (e i)).value (T (e i)) x
    rw [e.sum_comp (fun p => (N p).value (T p) x)]
    simp_rw [hv]
    rw [Finset.sum_coe_sort P (fun p => ∑ w : Fin j → Fin s.count with Profile.histogram w = p,
      ∏ i, (s.term (w i)).value (s.table (w i)) (Profile.externalBlock x i))]
    change _ = ∑ p ∈ Finset.univ.image (@Profile.histogram s.count j),
      ∑ w : Fin j → Fin s.count with Profile.histogram w = p,
        ∏ i, (s.term (w i)).value (s.table (w i)) (Profile.externalBlock x i)
    rw [Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem _ hi),
      antipodalTensor_bundle]
    simp_rw [s.identity, Fintype.prod_sum]
    rfl

/-- Existence is unchanged on replacing an arbitrary histogram shortening by a paid
identity and its canonical fixed wiring, with a possible positive rescaling of width. -/
theorem hasProfileShortening_iff_paid (K : Type*) [Field K] :
    HasProfileShortening K ↔ ∃ D ≥ 2, ∃ m > 0, Nonempty (PaidIdentity K D m) := by
  constructor
  · rintro ⟨D,hD,m,hm,⟨s⟩⟩
    obtain ⟨j,hj,h⟩ := s.paidAtMultiple (by omega) hm
    exact ⟨D,hD,j*m,Nat.mul_pos hj hm,h⟩
  · rintro ⟨D,hD,m,hm,⟨e⟩⟩
    exact ⟨D,hD,m,hm,e.profileShortening (by omega) hm⟩

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankBoxLayout
section
/-! # Consecutive incident cable words at a paid-term site

The incident internal cables and terminal feeders each supply a consecutive word
with a fixed one-copy width. Their widths may differ. A single affine port per
one-copy lane reads all copies from this layout. The local staging array follows
the last input bit, including at sites with no copies or no lanes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidBox

open CellSparse Crossing Crossing.CellBox
open scoped Classical

/-- Incident cable bundles of one local tensor, including its terminal feeders. -/
abbrev Bundle {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits) (v : N.Site) :=
  {u : N.Edge // N.src u = v ∨ N.dst u = v} ⊕ {u : P // N.attach u = v}

private def bundleWidth {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)
    (v : N.Site) : Bundle N v → ℕ := Sum.elim (fun u => N.width u.val) (fun u => bits u.val)

/-- Fixed one-copy widths in the public site's cable order. -/
noncomputable def widths {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (v : N.Site) (r : Fin (Fintype.card (Bundle N v))) : ℕ :=
  bundleWidth N v ((Fintype.equivFin (Bundle N v)).symm r)

/-- One-copy lane order in the staged private box. -/
noncomputable def laneOrder {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (v : N.Site) : Lane N v ≃ Fin (∑ r, widths N v r) :=
  ((Equiv.sumSigmaDistrib (fun r : Bundle N v => Fin (bundleWidth N v r))).symm.trans
    (Equiv.sigmaCongrLeft' (Fintype.equivFin (Bundle N v)))).trans finSigmaFinEquiv

variable {n : ℕ} (w : Fin n → ℕ)

/-- Fixed one-copy offset of a bundle, before scaling by the histogram multiplicity. -/
def start (r : Fin n) : ℕ := ∑ t : Fin r.val, w (Fin.castLE r.isLt.le t)

/-- Position of one one-copy lane within the concatenated input cables. -/
def src (copies : ℕ) (k : Fin (∑ r, w r)) : Port :=
  let b := (finSigmaFinEquiv (n := w)).symm k
  ⟨copies * start w b.1 + b.2.val, w b.1, 1⟩

private def inputSlot (copies : ℕ) (i : Fin copies) (k : Fin (∑ r, w r)) :
    Fin (∑ r, copies*w r) :=
  let b := (finSigmaFinEquiv (n := w)).symm k
  finSigmaFinEquiv ⟨b.1,finProdFinEquiv (i,b.2)⟩

private theorem slot_addr {copies : ℕ} (i : Fin copies) (k : Fin (∑ r, w r)) :
    (inputSlot w copies i k).val = (src w copies k).atBit i.val 0 := by
  simp only [inputSlot,finSigmaFinEquiv_apply,src,Port.atBit,start,Finset.mul_sum,
    finProdFinEquiv_apply_val,zero_mul,add_zero]
  ac_rfl

/-- Each source read fits strictly before the start of staging. -/
theorem src_lt {copies : ℕ} (i : Fin copies) (k : Fin (∑ r, w r)) :
    (src w copies k).atBit i.val 0 < copies * ∑ r, w r := by
  simpa only [← slot_addr,Finset.mul_sum] using (inputSlot w copies i k).isLt

/-- Input-cable storage of the stipulated copy and lane data, in cable-major order. -/
def inputBank {copies : ℕ} (data : Fin copies → Fin (∑ r, w r) → Bool) (t : ℕ) : Bool :=
  if h : t < ∑ r, copies*w r then
    let b := (finSigmaFinEquiv (n := fun r => copies*w r)).symm ⟨t,h⟩
    let l := (finProdFinEquiv (m := copies) (n := w b.1)).symm b.2
    data l.1 (finSigmaFinEquiv ⟨b.1,l.2⟩)
  else false

set_option backward.isDefEq.respectTransparency false in
/-- Each public affine source port reads precisely its copy and lane. -/
theorem inputBank_read {copies : ℕ} (data : Fin copies → Fin (∑ r, w r) → Bool)
    (i : Fin copies) (k : Fin (∑ r, w r)) :
    inputBank w data ((src w copies k).atBit i.val 0) = data i k := by
  rw [← slot_addr, inputBank, dite_eq_left (inputSlot w copies i k).isLt]
  let b := (finSigmaFinEquiv (n := w)).symm k
  let x : Σ r, Fin (copies*w r) := ⟨b.1,finProdFinEquiv (i,b.2)⟩
  have hx := (finSigmaFinEquiv (n := fun r => copies*w r)).symm_apply_apply x
  have hi := (finProdFinEquiv (m := copies) (n := w b.1)).symm_apply_apply (i,b.2)
  simp only [Fin.eta]
  change data (finProdFinEquiv.symm ((finSigmaFinEquiv.symm (finSigmaFinEquiv x)).2)).1
    (finSigmaFinEquiv ⟨(finSigmaFinEquiv.symm (finSigmaFinEquiv x)).1,
      (finProdFinEquiv.symm ((finSigmaFinEquiv.symm (finSigmaFinEquiv x)).2)).2⟩) = _
  rw [hx]
  change data (finProdFinEquiv.symm (finProdFinEquiv (i,b.2))).1
    (finSigmaFinEquiv ⟨b.1,(finProdFinEquiv.symm (finProdFinEquiv (i,b.2))).2⟩) = _
  rw [hi]
  exact congrArg (data i) ((finSigmaFinEquiv (n := w)).apply_symm_apply k)

set_option backward.isDefEq.respectTransparency false in
/-- Every bit in the input storage is some source bit, even with zero-width bundles. -/
theorem src_cover {copies t : ℕ} (ht : t < copies * ∑ r, w r) :
    ∃ (i : Fin copies) (k : Fin (∑ r, w r)), (src w copies k).atBit i.val 0 = t := by
  rw [Finset.mul_sum] at ht
  obtain ⟨⟨r,b⟩,hb⟩ := (finSigmaFinEquiv (n := fun r => copies*w r)).surjective (⟨t,ht⟩ : Fin _)
  obtain ⟨⟨i,l⟩,rfl⟩ := finProdFinEquiv.surjective b
  refine ⟨i, finSigmaFinEquiv ⟨r,l⟩, ?_⟩
  rw [← slot_addr]
  unfold inputSlot
  rw [(finSigmaFinEquiv (n := w)).symm_apply_apply ⟨r,l⟩]
  exact congrArg Fin.val hb

end Packing.PaidBox

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingGadgetReduction
section
/-!
# Joint reduction of the shortening and auxiliary gadget tables

The diagonal uses one residue field for both the shortening and the cube
identities. A single tuple of their local entries ensures that every
integral relation involving any of those entries is preserved.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.PaidIdentity

open MvPolynomial
open scoped Classical
variable {D m : ℕ} {K : Type*} [Field K] {ι : Type} [Fintype ι]

/-- Transport the shortening when it occupies a block of a larger tuple whose
integral relations survive specialization. -/
noncomputable def specializeWith {L : Type*} [Field L] (e : PaidIdentity K D m)
    (aux : ι → K) (y : e.Entry ⊕ ι → L)
    (h : ∀ q : MvPolynomial (e.Entry ⊕ ι) ℤ,
      eval₂Hom (Int.castRingHom K) (Sum.elim e.entry aux) q = 0 →
      eval₂Hom (Int.castRingHom L) y q = 0) : PaidIdentity L D m := by
  apply e.specialize (y ∘ Sum.inl)
  intro q hq
  have haux := h (rename (Sum.inl : e.Entry → e.Entry ⊕ ι) q)
  simpa [eval₂Hom_rename, Function.comp_def, hq] using haux

/-- For a fixed prime characteristic all fixed auxiliary constants and the
actual shortening are realized together over a single finite field. -/
theorem finiteFieldWith (e : PaidIdentity K D m) (aux : ι → K)
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ (E : Type) (_ : Field E) (_ : CharP E p) (_ : Finite E) (y : e.Entry ⊕ ι → E),
      Nonempty (PaidIdentity E D m) ∧ ∀ q : MvPolynomial (e.Entry ⊕ ι) ℤ,
        eval₂Hom (Int.castRingHom K) (Sum.elim e.entry aux) q = 0 →
          eval₂Hom (Int.castRingHom E) y q = 0 := by
  obtain ⟨E, _, _, _, y, hy, _⟩ := Specialization.exists_finiteField_realization K p (Fact.out : p.Prime)
    (Sum.elim e.entry aux) ∅ (by simp)
  exact ⟨E, inferInstance, inferInstance, inferInstance, y, ⟨e.specializeWith aux y hy⟩, hy⟩

/-- Outside a single finite set of rational primes, the shortening and all
fixed auxiliary gadgets admit a common good reduction of bounded extension degree. -/
theorem goodReductionWith [CharZero K] (e : PaidIdentity K D m) (aux : ι → K) :
    ∃ (d : ℤ) (B : ℕ), d ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ d →
      ∃ (E : Type) (_ : Field E) (_ : CharP E p) (_ : Finite E) (y : e.Entry ⊕ ι → E),
        Nat.card E ≤ p ^ B ∧ Nonempty (PaidIdentity E D m) ∧
          ∀ q : MvPolynomial (e.Entry ⊕ ι) ℤ,
            eval₂Hom (Int.castRingHom K) (Sum.elim e.entry aux) q = 0 →
              eval₂Hom (Int.castRingHom E) y q = 0 := by
  obtain ⟨d, B, hd, h⟩ := Specialization.exists_fixed_constants_reduction K (Sum.elim e.entry aux)
    ∅ (by simp)
  refine ⟨d, B, hd, ?_⟩
  intro p hp hpd
  obtain ⟨E, _, _, _, y, hcard, hy, _⟩ := h p hp hpd
  exact ⟨E, inferInstance, inferInstance, inferInstance, y, hcard, ⟨e.specializeWith aux y hy⟩, hy⟩

end Crossing.PaidIdentity

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenNetworkBundle
section
/-!
# Inserting a paid crossing at a matched group of cable intervals

At every axis, the chosen old cable intervals contain exactly one terminal
word's worth of bits. Their public order is used at both ends. The wiring below
reads these words at the physical histogram network's terminals, then sews
one hook to each retained old slot. The reversal flag can vary per cable.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}

/-- A matched group, with a common public order for the bits on both ends of each axis. -/
structure Bundle (N : Network D P bits) (S : Finset N.Edge) (w : ℕ) where
  /-- The canonical crossing direction of a matched interval. -/
  axis : ↥S → Fin D
  /-- Whether the source endpoint hooks to the positive terminal. -/
  positive : ↥S → Bool
  /-- Public concatenation order on all matched interval bits of a direction. -/
  order : ∀ d, (Σ e : {e : ↥S // axis e = d}, Fin (N.width e.val.val)) ≃ Fin w

namespace Bundle

variable {S : Finset N.Edge} {w : ℕ} (b : Bundle N S w)

/-- Canonical terminal to which each old slot is connected. -/
def terminal : N.CutPorts S → Fin D × Bool :=
  Sum.elim (fun e => (b.axis e, b.positive e)) (fun e => (b.axis e, !b.positive e))

private def locatePart (p : Fin D × Bool) (t : Σ e : {e : ↥S // b.axis e = p.1}, Fin (N.width e.val.val)) :
    Σ q : {q : N.CutPorts S // b.terminal q = p}, Fin (N.cutWidths S q.val) := by
  let e := t.1.val
  have hd : b.axis e = p.1 := t.1.property
  by_cases h : b.positive e = p.2
  · exact ⟨⟨.inl e, Prod.ext hd h⟩, t.2⟩
  · have hn : (!b.positive e) = p.2 := by
      cases he : b.positive e <;> cases hp : p.2 <;> simp_all
    exact ⟨⟨.inr e, Prod.ext hd hn⟩, t.2⟩

/-- Locate a particular bit at a canonical terminal among its incident old slots. -/
def locate (p : Fin D × Bool) (k : Fin w) :
    Σ q : {q : N.CutPorts S // b.terminal q = p}, Fin (N.cutWidths S q.val) :=
  b.locatePart p ((b.order p.1).symm k)

/-- Gather old interval words into the ordered words read by the histogram network. -/
def gather (s : Ports (N.cutWidths S)) (p : Fin D × Bool) (k : Fin w) : Bool :=
  let loc := b.locate p k
  s loc.1.val loc.2

/-- Reading the common ordinal at a terminal retrieves the correctly oriented old slot. -/
theorem gather_order (s : Ports (N.cutWidths S)) (e : ↥S) (k : Fin (N.width e.val))
    (side : Bool) :
    b.gather s (b.axis e, side) (b.order (b.axis e) ⟨⟨e, rfl⟩, k⟩) =
      if b.positive e = side then s (.inl e) k else s (.inr e) k := by
  let t : Σ u : {u : ↥S // b.axis u = b.axis e}, Fin (N.width u.val.val) := ⟨⟨e,rfl⟩, k⟩
  let read := fun z : Σ u : {u : ↥S // b.axis u = b.axis e}, Fin (N.width u.val.val) =>
    let loc := b.locatePart (b.axis e, side) z
    s loc.1.val loc.2
  change read ((b.order (b.axis e)).symm ((b.order (b.axis e)) t)) = _
  refine (congrArg read ((b.order (b.axis e)).symm_apply_apply t)).trans ?_
  let readSlot := fun z : Σ q : {q : N.CutPorts S // b.terminal q = (b.axis e, side)},
        Fin (N.cutWidths S q.val) => s z.1.val z.2
  by_cases hs : b.positive e = side
  · rw [ite_eq_left hs]
    have hloc : b.locatePart (b.axis e, side) t = ⟨⟨.inl e, Prod.ext rfl hs⟩, k⟩ := by
      simp [locatePart, t, hs]
    exact congrArg readSlot hloc
  · rw [ite_eq_right hs]
    have hn : (!b.positive e) = side := by cases he : b.positive e <;> cases side <;> simp_all
    have hloc : b.locatePart (b.axis e, side) t = ⟨⟨.inr e, Prod.ext rfl hn⟩, k⟩ := by
      simp [locatePart, t, hs]
    exact congrArg readSlot hloc

/-- Equality of the gathered antipodal words tests exactly the joint equality
on all cut ends, irrespective of the orientation of their intervals. -/
theorem cutEquality_gather {K : Type*} [Field K] (s : Ports (N.cutWidths S)) :
    N.cutEquality S s = antipodalTensor K D w (b.gather s) := by
  have hiff : ((fun e : ↥S => s (.inl e)) = fun e : ↥S => s (.inr e)) ↔
      ∀ i : Fin D, b.gather s (i, false) = b.gather s (i, true) := by
    constructor
    · intro h i
      funext k
      obtain ⟨⟨⟨e, he⟩, t⟩, rfl⟩ := (b.order i).surjective k
      subst i
      have hbit := congrFun (congrFun h e) t
      simp only [gather_order]
      cases b.positive e
      · simpa using hbit
      · simpa using hbit.symm
    · intro h
      funext e k
      have hbit := congrFun (h (b.axis e)) (b.order (b.axis e) ⟨⟨e,rfl⟩, k⟩)
      have eq := (b.gather_order s e k false).symm.trans
        (hbit.trans (b.gather_order s e k true))
      cases he : b.positive e
      · simpa [he] using eq
      · simpa [he] using eq.symm
  unfold Network.cutEquality antipodalTensor
  by_cases h : ∀ i : Fin D, b.gather s (i, false) = b.gather s (i, true)
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- Give every selected old slot its own port at the corresponding physical
terminal of the profile network. All its internal edges and tables stay local. -/
def expose (G : Network D (Fin D × Bool) (fun _ => w)) : Network D (N.CutPorts S) (N.cutWidths S) where
  Site := G.Site
  Edge := G.Edge
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src := G.src
  dst := G.dst
  width := G.width
  attach := G.attach ∘ b.terminal
  position := G.position
  in_ball := G.in_ball

/-- The terminal table concatenates the words at its attached slots. -/
def exposeTables {K : Type*} (G : Network D (Fin D × Bool) (fun _ => w))
    (table : G.Tables K) : (b.expose G).Tables K := fun v a x =>
  table v a (fun p k =>
    let z := b.locate p.val k
    x ⟨z.1.val, (congrArg G.attach z.1.property).trans p.property⟩ z.2)

/-- Gathering changes only the numbering of the free bits. -/
theorem value_expose {K : Type*} [CommSemiring K] (G : Network D (Fin D × Bool) (fun _ => w))
    (table : G.Tables K) (s : Ports (N.cutWidths S)) :
    (b.expose G).value (b.exposeTables G table) s = G.value table (b.gather s) := rfl

end Bundle

/-- The actual paid identity of Definition 3.1 produces a pack replacement.
Only attained histograms are included, once each. -/
noncomputable def paidReplacement {K : Type*} [Field K] {m j : ℕ} (p : Pack D P bits K)
    (e : PaidIdentity K D m) (first : Fin D × Bool) (S : Finset p.layout.Edge)
    (b : Bundle p.layout S (j*m)) : Replacement p := by
  let H := Finset.univ.image (@Profile.histogram e.count j)
  let index := (Fintype.equivFin ↥H).symm
  exact {
    cables := S
    count := Fintype.card ↥H
    profile := fun i => b.expose (e.profile j (index i).val)
    entry := fun i => b.exposeTables _ (e.profileTables j (index i).val first)
    joint := fun s => by
      rw [b.cutEquality_gather]
      simp only [Bundle.value_expose]
      rw [index.sum_comp (fun h => (e.profile j h.val).value (e.profileTables j h.val first)
        (b.gather s))]
      exact (e.profile_sum j first (b.gather s)).symm.trans (Finset.sum_coe_sort H _).symm }

/-- Every matched group of intervals can be replaced in any pack, with no
algebraic hypothesis beyond the paid crossing identity itself. -/
theorem paidReplacement_sum {K : Type*} [Field K] {m j : ℕ} (p : Pack D P bits K)
    (e : PaidIdentity K D m) (first : Fin D × Bool) (S : Finset p.layout.Edge)
    (b : Bundle p.layout S (j*m)) (x : Ports bits) :
    p.tensor x = ∑ i, ((paidReplacement p e first S b).branch i).tensor x :=
  (paidReplacement p e first S b).sum_branches x

end Shortening

end BorderVNP
end Computability
end OAI
end
