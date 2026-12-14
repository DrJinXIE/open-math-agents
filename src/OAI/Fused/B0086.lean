-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0010
import OAI.Fused.B0015x3
import OAI.Computability.VPVNP.ExteriorLevels
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.CastCard
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Order.ConditionallyCompleteLattice.Group
import OAI.Fused.B0009x0
import Mathlib.RingTheory.MvPolynomial.Homogeneous

-- SOURCE OAI.Computability.VPVNP.MarkedTensor
section
/-!
# Local operations on marked tensor indices

In Appendix A, the same coefficient table can place its marked indices at
different parties. Each party retains its background basis while receiving one
factor for each marked role assigned to it. These local operations describe
the arrays in the two orders of the exterior-algebra splitting identity.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

universe u v w r

variable {k : Type u} {J : Type v} {R : Type r}

/-- A table on the background bases and additional marked indices. -/
abbrev MarkedArray (k : Type*) (B : J → Type*) (I : R → Type*) :=
  ((j : J) → B j) → ((r : R) → I r) → k

/-- Place all marked indices while retaining the original background basis at
 each party. This applies when multiple roles have the same party. -/
noncomputable def placedWith [Fintype R] (B : J → Type*) [∀ j, Fintype (B j)]
    (I : R → Type*) [∀ r, Fintype (I r)] (place : R → J) (T : MarkedArray k B I) : Tensor k J where
  Basis j := B j × ((r : R) → j = place r → I r)
  finiteBasis _ := by classical exact inferInstance
  coeff x := T (fun j ↦ (x j).1) (fun r ↦ (x (place r)).2 r rfl)

/-- One marked index, keeping the background bases unchanged. -/
noncomputable def marked (B : J → Type*) [∀ j, Fintype (B j)]
    (I : Type*) [Fintype I] (a : J) (T : ((j : J) → B j) → I → k) : Tensor k J where
  Basis j := B j × (j = a → I)
  finiteBasis _ := by classical exact inferInstance
  coeff x := T (fun j ↦ (x j).1) ((x a).2 rfl)

/-- A complete assignment of local indices to a placed tensor is equivalently
an assignment of the background indices and one index per role. -/
def placedWithEquiv (B : J → Type*) (I : R → Type*) (place : R → J) :
    (((j : J) → B j) × ((r : R) → I r)) ≃ ((j : J) → B j × ((r : R) → j = place r → I r)) where
  toFun xy j := (xy.1 j, fun r _ ↦ xy.2 r)
  invFun x := (fun j ↦ (x j).1, fun r ↦ (x (place r)).2 r rfl)
  left_inv _ := rfl
  right_inv x := by
    funext j
    refine Prod.ext ?_ ?_
    · rfl
    funext r h
    subst j
    rfl

/-- Move one extra factor into party `a`'s local basis, carrying it there as a function on the
equality witness. -/
def markedEquiv (B : J → Type*) (I : Type*) (a : J) :
    (((j : J) → B j) × I) ≃ ((j : J) → B j × (j = a → I)) where
  toFun xy j := (xy.1 j, fun _ ↦ xy.2)
  invFun x := (fun j ↦ (x j).1, (x a).2 rfl)
  left_inv _ := rfl
  right_inv x := by
    funext j
    refine Prod.ext ?_ ?_
    · rfl
    funext h
    subst j
    rfl

/-- Regroup role-indexed factors by their assigned parties, with one factor for each role
placed at a given party. -/
def placedEquiv (I : R → Type*) (place : R → J) :
    ((r : R) → I r) ≃ ((j : J) → (r : R) → j = place r → I r) where
  toFun x _ r _ := x r
  invFun x r := x (place r) r rfl
  left_inv _ := rfl
  right_inv x := by
    funext j r h
    subst j
    rfl

/-- Identity matrix on the background and new marked indices, and a local
pairing between the old marked index of the tensor and that of an operator. -/
theorem contract_marked_operator [Fintype J] [Fintype R] [CommSemiring k]
    (B : J → Type*) [∀ j, Fintype (B j)] (I : R → Type w) [∀ r, Fintype (I r)]
    (K : Type w) [Fintype K] (a : J) (place : R → J)
    (T : ((j : J) → B j) → K → k) (A : ((r : R) → I r) → K → k) :
    Restricts (tensorProduct (marked B K a T)
      (placedTensor (fun e ↦ e.elim a place) (cutBasis I K) (fun z ↦ A (fun r ↦ z (some r)) (z none))))
      (placedWith B I place (fun b y ↦ ∑ i, T b i * A y i)) := by
  classical
  let L (j : J) (out : B j × ((r : R) → j = place r → I r))
      (p : (B j × (j = a → K)) × ((e : Option R) → j = e.elim a place → cutBasis I K e)) : k :=
    if out.1 = p.1.1 ∧ (∀ r (h : j = place r), out.2 r h = p.2 (some r) h) ∧
      (∀ h : j = a, p.1.2 h = p.2 none h) then 1 else 0
  refine ⟨L, ?_⟩
  funext out
  let e₁ := markedEquiv B K a
  let e₂ := placedEquiv (cutBasis I K) (fun e ↦ e.elim a place)
  let e₃ : (K × ((r : R) → I r)) ≃ ((e : Option R) → cutBasis I K e) :=
    { toFun := fun xy e ↦ match e with | none => xy.1 | some r => xy.2 r
      invFun := fun x ↦ (x none, fun r ↦ x (some r))
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ by funext e; cases e <;> rfl }
  let Y := tensorProduct (marked B K a T)
    (placedTensor (fun e ↦ e.elim a place) (cutBasis I K)
      (fun z ↦ A (fun r ↦ z (some r)) (z none)))
  let ei : ((((j : J) → B j) × K) × (K × ((r : R) → I r))) ≃ ((j : J) → Y.Basis j) :=
    (e₁.prodCongr (e₃.trans e₂)).trans (Equiv.arrowProdEquivProdArrow J _ _).symm
  let f (x : (j : J) → Y.Basis j) := (∏ j, L j (out j) (x j)) * Y.coeff x
  calc
    _ = ∑ x : (j : J) → Y.Basis j, f x := rfl
    _ = ∑ xy, f (ei xy) := (ei.sum_comp f).symm
    _ = _ := ?_
  let bg := fun j ↦ (out j).1
  let vals := fun r ↦ (out (place r)).2 r rfl
  have hh (b : (j : J) → B j) (k₁ k₂ : K) (y : (r : R) → I r) :
      f (ei ((b,k₁),(k₂,y))) =
        (if bg = b ∧ vals = y ∧ k₁ = k₂ then 1 else 0) * (T b k₁ * A y k₂) := by
    dsimp only [f, Y, tensorProduct, marked, placedTensor, L, ei, e₁, e₂, e₃, Equiv.trans_apply, Equiv.prodCongr_apply,
      Equiv.arrowProdEquivProdArrow, Equiv.symm, Equiv.coe_fn_mk, markedEquiv, placedEquiv]
    rw [Fintype.prod_boole]
    congr 2
    apply propext
    change (∀ j, (out j).1 = b j ∧ (∀ r (h : j = place r), (out j).2 r h = y r) ∧
      (∀ _h : j = a, k₁ = k₂)) ↔ _
    constructor
    · intro h
      exact ⟨funext (fun j ↦ (h j).1), funext (fun r ↦ (h (place r)).2.1 r rfl), (h a).2.2 rfl⟩
    · rintro ⟨rfl, rfl, rfl⟩ j
      refine ⟨rfl, ?_, fun _ ↦ rfl⟩
      intro r h
      subst j
      rfl
  simp_rw [Fintype.sum_prod_type]
  simp_rw [hh]
  simp [ite_mul, ite_and, bg, vals, placedWith]

end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.MarkedSplitIdentity
section
/-!
# Splitting a marked tensor times an identity wire

In Appendix A.2 the new marked index is placed at the intermediate party. The
column of the exterior operator stays at the first endpoint and its row at
the second. These three roles retain their own local factors even when their
parties coincide.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

universe w

variable {J k : Type*}

/-- The new marked index, the exterior column, and the exterior row. -/
abbrev tripleBasis (I H : Type w) := cutBasis (fun _ : Bool ↦ H) I

/-- Place the new index at `x`, the column at `a`, and the row at `b`. -/
def triplePlace (x a b : J) : Option Bool → J
  | none => x
  | some false => a
  | some true => b

/-- Place the table indexed by the new index, row, and column, in that order. -/
noncomputable abbrev threeMarked (B : J → Type*) [∀ j, Fintype (B j)]
    (I H : Type w) [Fintype I] [Fintype H] (x a b : J)
    (S : ((j : J) → B j) → I → H → H → k) : Tensor k J :=
  placedWith B (tripleBasis I H) (triplePlace x a b)
    (fun bg y ↦ S bg (y none) (y (some true)) (y (some false)))

/-- Contract the old marked index against one of the two exterior-operator orders. -/
noncomputable abbrev splitMarkedTerm [CommSemiring k] (B : J → Type*) [∀ j, Fintype (B j)]
    (I H : Type w) [Fintype I] [Fintype H] (x a b : J)
    (T : ((j : J) → B j) → I → k) (M : I → I → H → H → k) : Tensor k J :=
  threeMarked B I H x a b (fun bg i β α ↦ ∑ j, T bg j * M i j β α)

open scoped Classical in
/-- Grouping the three indices of the marked tensor and the wire gives the
coefficient of the marked tensor times the row-column Kronecker delta. -/
theorem marked_wire_mutual [CommSemiring k] [Fintype J]
    (B : J → Type*) [∀ j, Fintype (B j)] (I H : Type w) [Fintype I] [Fintype H]
    (x a b : J) (T : ((j : J) → B j) → I → k) :
    let X := tensorProduct (marked B I x T) (wire a b H)
    let Y := threeMarked B I H x a b
      (fun bg i β α ↦ T bg i * (if α = β then 1 else 0))
    Restricts X Y ∧ Restricts Y X := by
  let e (j : J) : (B j × ((r : Option Bool) → j = triplePlace x a b r → tripleBasis I H r)) ≃
      (B j × (j = x → I)) × ((j = a → H) × (j = b → H)) :=
    { toFun z := ((z.1, z.2 none), z.2 (some false), z.2 (some true))
      invFun p := (p.1.1, fun r ↦ match r with
        | none => p.1.2
        | some false => p.2.1
        | some true => p.2.2)
      left_inv z := by
        refine Prod.ext ?_ ?_
        · rfl
        funext r
        rcases r with _ | (_ | _) <;> rfl
      right_inv _ := rfl }
  exact restricts_of_reindex e (fun _ ↦ rfl)

open scoped Classical in
/-- The two contracted arrays dominate the product of the marked tensor and
its identity wire under direct sum. -/
theorem marked_split_restricts [CommSemiring k] [Fintype J]
    (B : J → Type*) [∀ j, Fintype (B j)] (I H : Type w) [Fintype I] [Fintype H]
    (x a b : J) (T : ((j : J) → B j) → I → k) (P M : I → I → H → H → k)
    (h : ∀ i j β α, P i j β α + M i j β α = if i = j ∧ β = α then 1 else 0) :
    Restricts (directSum (splitMarkedTerm B I H x a b T P) (splitMarkedTerm B I H x a b T M))
      (tensorProduct (marked B I x T) (wire a b H)) := by
  let L := splitMarkedTerm B I H x a b T P
  let R := splitMarkedTerm B I H x a b T M
  let Y := threeMarked B I H x a b (fun bg i β α ↦ T bg i * (if α = β then 1 else 0))
  let LC : Array k L.Basis := L.coeff
  let RC : Array k L.Basis := R.coeff
  let YC : Array k L.Basis := Y.coeff
  have hsum : LC + RC = YC := by
    funext z
    let bg := fun j ↦ (z j).1
    let i : I := (z x).2 none rfl
    let α : H := (z a).2 (some false) rfl
    let β : H := (z b).2 (some true) rfl
    change (∑ j, T bg j * P i j β α) + (∑ j, T bg j * M i j β α) =
      T bg i * (if α = β then 1 else 0)
    rw [← Finset.sum_add_distrib]
    simp_rw [← mul_add, h]
    by_cases he : β = α <;> simp [he, eq_comm (a := α) (b := β)]
  refine (directSum_restricts_add LC RC).trans ?_
  rw [hsum]
  exact (marked_wire_mutual B I H x a b T).2

open scoped Classical in
/-- Applying the spectral point gives the subadditivity step of the relocation inequality. -/
theorem value_marked_wire_le_split [Field k] [Fintype J] (F : SpectralPoint k J)
    (B : J → Type) [∀ j, Fintype (B j)] (I H : Type) [Fintype I] [Fintype H]
    (x a b : J) (T : ((j : J) → B j) → I → k) (P M : I → I → H → H → k)
    (h : ∀ i j β α, P i j β α + M i j β α = if i = j ∧ β = α then 1 else 0) :
    F.value (marked B I x T) * F.value (wire a b H) ≤
      F.value (splitMarkedTerm B I H x a b T P) + F.value (splitMarkedTerm B I H x a b T M) := by
  rw [← F.value_tensorProduct, ← F.value_directSum]
  exact F.monotone (marked_split_restricts B I H x a b T P M h)

end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.MarkedPowers
section
/-!
# Tensor powers of a marked index

In the proof of Lemma A.1, the same tensor power is placed at three different
parties. Regrouping the marked indices of its copies gives a single index of
dimension `q ^ n`, with the same coefficient table at each placement. The
rounded exterior levels then bound both terms of the split by the same geometric
mean to the power `n`.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

universe u v
variable {k : Type u} {J : Type v}

/-- The product of `n` copies of the coefficient table, with their marked indices
grouped separately from the background coordinates. -/
def markedPowerTable [CommMonoid k] {B : J → Type} {I : Type} (n : ℕ)
    (T : ((j : J) → B j) → I → k) (b : (j : J) → Fin n → B j) (i : Fin n → I) : k :=
  ∏ t, T (fun j ↦ b j t) (i t)


/-- Moving a marked index preserves whether the coefficient array is zero. -/
theorem marked_coeff_eq_zero_iff [Zero k] (B : J → Type) [∀ j, Fintype (B j)]
    (I : Type) [Fintype I] (a : J) (T : ((j : J) → B j) → I → k) :
    (marked B I a T).coeff = 0 ↔ T = 0 := by
  constructor
  · intro h
    funext b i
    exact congrFun h (fun j ↦ (b j, fun _ ↦ i))
  · rintro rfl
    rfl

variable [Field k] [Fintype J]

/-- The regrouped marked array and the product of the original tensors have
mutually invertible local changes of basis, including for the zeroth power. -/
theorem marked_power_mutual (B : J → Type) [∀ j, Fintype (B j)] (I : Type) [Fintype I]
    (a : J) (T : ((j : J) → B j) → I → k) (n : ℕ) :
    let P := marked (fun j ↦ Fin n → B j) (Fin n → I) a (markedPowerTable n T)
    let U := tensorFamilyProduct (fun _ : Fin n ↦ marked B I a T)
    Restricts P U ∧ Restricts U P := by
  let e (j : J) : (Fin n → B j × (j = a → I)) ≃ (Fin n → B j) × (j = a → Fin n → I) :=
    { toFun := fun x ↦ (fun t ↦ (x t).1, fun h t ↦ (x t).2 h)
      invFun := fun x t ↦ (x.1 t, fun h ↦ x.2 h t)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact restricts_of_reindex e (fun _ ↦ rfl)

/-- Spectral values of the regrouped marked table are the powers of the values
at the original placement. -/
theorem SpectralPoint.value_markedPower (F : SpectralPoint k J) (B : J → Type)
    [∀ j, Fintype (B j)] (I : Type) [Fintype I] (a : J) (T : ((j : J) → B j) → I → k)
    (n : ℕ) :
    F.value (marked (fun j ↦ Fin n → B j) (Fin n → I) a (markedPowerTable n T)) =
      F.value (marked B I a T) ^ n := by
  rw [F.value_eq_of_mutual (marked_power_mutual B I a T n), F.value_tensorFamilyProduct]
  simp

/-- Relabeling the marked index preserves the tensor up to invertible local
changes of basis. The background coordinates are arbitrary. -/
theorem marked_reindex_mutual (B : J → Type) [∀ j, Fintype (B j)] {I K : Type}
    [Fintype I] [Fintype K] (e : I ≃ K) (a : J) (T : ((j : J) → B j) → I → k) :
    Restricts (marked B I a T) (marked B K a (fun b i ↦ T b (e.symm i))) ∧
      Restricts (marked B K a (fun b i ↦ T b (e.symm i))) (marked B I a T) := by
  let f (j : J) : (B j × (j = a → K)) ≃ (B j × (j = a → I)) :=
    { toFun := fun x ↦ (x.1, fun h ↦ e.symm (x.2 h))
      invFun := fun x ↦ (x.1, fun h ↦ e (x.2 h))
      left_inv := fun x ↦ by simp
      right_inv := fun x ↦ by simp }
  exact restricts_of_reindex f (fun _ ↦ rfl)

/-- The index set used for the exterior operators on the powered tensor. -/
noncomputable def markedPowerIndex (I : Type) [Fintype I] (n : ℕ) :
    (Fin n → I) ≃ Fin (Fintype.card I ^ n) :=
  Fintype.equivFinOfCardEq (by simp)

/-- The coefficient table with the marked tuples numbered from zero to `q ^ n - 1`
has the original spectral value to the `n`th power at every placement. -/
theorem SpectralPoint.value_markedPower_fin (F : SpectralPoint k J) (B : J → Type)
    [∀ j, Fintype (B j)] (I : Type) [Fintype I] (a : J) (T : ((j : J) → B j) → I → k)
    (n : ℕ) :
    F.value (marked (fun j ↦ Fin n → B j) (Fin (Fintype.card I ^ n)) a
      (fun b i ↦ markedPowerTable n T b ((markedPowerIndex I n).symm i))) =
        F.value (marked B I a T) ^ n := by
  rw [← F.value_eq_of_mutual (marked_reindex_mutual _ (markedPowerIndex I n) a (markedPowerTable n T))]
  exact F.value_markedPower B I a T n

open VPVNP.ExteriorLevelRates

/-- Moving the index in both directions puts the balancing exponent in the
interval of exponents attainable by exterior powers. -/
theorem relocation_log_bounds {q : ℕ} {y z t : ℝ} (hq : 2 ≤ q)
    (hy : 0 < y) (hz : 0 < z) (ht : 0 < t)
    (hzy : z ≤ (q : ℝ) ^ t * y) (hyz : y ≤ (q : ℝ) ^ t * z) :
    -1 ≤ Real.logb q (z / y) / t ∧ Real.logb q (z / y) / t ≤ 1 := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q from hq)
  have upper := (Real.logb_le_iff_le_rpow hq' (div_pos hz hy)).2 ((div_le_iff₀ hy).2 hzy)
  have lower := (Real.logb_le_iff_le_rpow hq' (div_pos hy hz)).2 ((div_le_iff₀ hz).2 hyz)
  rw [Real.logb_div hz.ne' hy.ne'] at upper ⊢
  rw [Real.logb_div hy.ne' hz.ne'] at lower
  exact ⟨(le_div_iff₀ ht).2 (by linarith), (div_le_iff₀ ht).2 (by linarith)⟩

/-- Compare a contribution from one endpoint to the target using its
logarithmic dimension bound. -/
private theorem exterior_term_le {q a d w e m : ℝ} {n : ℕ}
    (hq : 1 < q) (ha : 0 < a) (hd : 0 < d) (hw : 0 < w) (he : 0 ≤ e)
    (hlog : Real.logb q d ≤ m * n)
    (hbal : Real.logb q a + e * m = Real.logb q w) :
    a ^ n * d ^ e ≤ w ^ n := by
  by_contra! h
  have hstrict := (Real.logb_lt_logb_iff hq (pow_pos hw n)
    (mul_pos (pow_pos ha n) (Real.rpow_pos_of_pos hd _))).2 h
  rw [Real.logb_mul (pow_ne_zero _ ha.ne') (Real.rpow_pos_of_pos hd _).ne',
    Real.logb_pow, Real.logb_pow, Real.logb_rpow_eq_mul_logb_of_pos hd, ← hbal] at hstrict
  nlinarith only [hstrict, mul_le_mul_of_nonneg_left hlog he]

/-- The positive powers and the two adjacent binomial ratios imply the
geometric interpolation inequality for the marked tensor. -/
theorem relocation_of_power_bounds {q : ℕ} {x y z u t : ℝ} (hq : 2 ≤ q)
    (hy : 0 < y) (hz : 0 < z) (ht : 0 < t) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (hs₀ : -1 ≤ Real.logb q (z / y) / t) (hs₁ : Real.logb q (z / y) / t ≤ 1)
    (hpow : ∀ n : ℕ, 1 ≤ n → ∀ b : ℕ, 1 ≤ b → b < q ^ n →
      x ^ n ≤ y ^ n * (((q ^ n).choose (b + 1) : ℝ) / (q ^ n).choose b) ^ ((1 - u) * t) +
        z ^ n * (((q ^ n).choose (b - 1) : ℝ) / (q ^ n).choose b) ^ (u * t)) :
    x ≤ z ^ (1 - u) * y ^ u := by
  let w := z ^ (1 - u) * y ^ u
  let s := Real.logb q (z / y) / t
  have hw : 0 < w := mul_pos (Real.rpow_pos_of_pos hz _) (Real.rpow_pos_of_pos hy _)
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q from hq)
  have hst : t * s = Real.logb q z - Real.logb q y := by
    dsimp [s]
    rw [Real.logb_div hz.ne' hy.ne']
    field_simp
  have hwlog : Real.logb q w = (1 - u) * Real.logb q z + u * Real.logb q y := by
    dsimp [w]
    rw [Real.logb_mul (Real.rpow_pos_of_pos hz _).ne' (Real.rpow_pos_of_pos hy _).ne',
      Real.logb_rpow_eq_mul_logb_of_pos hz, Real.logb_rpow_eq_mul_logb_of_pos hy]
  by_contra! hx
  obtain ⟨n, hn', hn⟩ := ((Filter.eventually_ge_atTop (1 : ℕ)).and
    ((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hw).2 hx)).eventually_gt_atTop 2)).exists
  change 2 < (x / w) ^ n at hn
  let b := powerLevel q s n
  obtain ⟨hb, hbQ, ⟨_, hup⟩, ⟨_, hdown⟩⟩ := powerLevel_log_bounds hq hn' hs₀ hs₁
  obtain ⟨hbpos, huppos, hdownpos⟩ := choose_adjacent_pos hb hbQ
  have hden : (0 : ℝ) < (q ^ n).choose b := by exact_mod_cast hbpos
  have hup_pos : (0 : ℝ) < (q ^ n).choose (b + 1) := by exact_mod_cast huppos
  have hdown_pos : (0 : ℝ) < (q ^ n).choose (b - 1) := by exact_mod_cast hdownpos
  have hup_term := exterior_term_le hq' hy (div_pos hup_pos hden) hw
    (mul_nonneg (sub_nonneg.mpr hu₁) ht.le) hup (by rw [hwlog]; nlinarith [congrArg (· * u) hst])
  have hdown_term := exterior_term_le hq' hz (div_pos hdown_pos hden) hw
    (mul_nonneg hu₀ ht.le) hdown (by rw [hwlog]; nlinarith [congrArg (· * u) hst])
  rw [div_pow, lt_div_iff₀ (pow_pos hw n)] at hn
  linarith only [hn, hpow n hn' b hb hbQ, hup_term, hdown_term]

end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.MarkedMove
section
/-!
# Moving one marked tensor index along an identity wire

Appendix A.2 of *VP and VNP differ over every field* bounds the cost of moving
an index of dimension `q` by `q ^ d(a,b)`. The local maps copy the background
indices, pass the wire endpoint at the destination to the output, and pair the
other endpoint with the marked index at its original party. These operations
also apply when both endpoints are at the same party.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

universe u v w

variable {k : Type u} {J : Type v} [Fintype J]

/-- An identity wire supplies a local restriction moving the marked index
from `b` to `a`, over any commutative semiring. -/
theorem marked_restricts_move [CommSemiring k] (B : J → Type*) [∀ j, Fintype (B j)]
    (I : Type*) [Fintype I] (a b : J) (T : ((j : J) → B j) → I → k) :
    Restricts (tensorProduct (marked B I b T) (wire a b I)) (marked B I a T) := by
  classical
  let L (j : J) (out : B j × (j = a → I))
      (p : (B j × (j = b → I)) × ((j = a → I) × (j = b → I))) : k :=
    if out.1 = p.1.1 ∧ (∀ h, out.2 h = p.2.1 h) ∧ (∀ h, p.1.2 h = p.2.2 h) then 1 else 0
  refine ⟨L, ?_⟩
  funext out
  let i := (out a).2 rfl
  let lift (j : J) : (B j × (j = b → I)) × ((j = a → I) × (j = b → I)) :=
    (((out j).1, fun _ ↦ i), (fun _ ↦ i, fun _ ↦ i))
  simp only [applyLocal, tensorProduct, marked, wire, L, Fintype.prod_boole]
  rw [Finset.sum_eq_single lift]
  · have h : ∀ j : J, (out j).1 = (lift j).1.1 ∧
        (∀ h : j = a, (out j).2 h = (lift j).2.1 h) ∧
        (∀ h : j = b, (lift j).1.2 h = (lift j).2.2 h) :=
      fun _ ↦ ⟨rfl, by rintro rfl; rfl, fun _ ↦ rfl⟩
    rw [ite_eq_left h, ite_eq_left (show (lift a).2.1 rfl = (lift b).2.2 rfl from rfl), mul_one, one_mul]
  · intro x _ hx
    split_ifs with hloc hw
    · exfalso
      apply hx
      have ha : (x a).2.1 rfl = i := ((hloc a).2.1 rfl).symm
      have hb : (x b).2.2 rfl = i := hw.symm.trans ha
      funext j
      refine Prod.ext (Prod.ext ((hloc j).1.symm) ?_) (Prod.ext ?_ ?_)
      · funext h
        subst j
        exact ((hloc b).2.2 rfl).trans hb
      · funext h
        subst j
        exact ha
      · funext h
        subst j
        exact hb
    all_goals simp
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

namespace SpectralPoint

variable [Field k] (F : SpectralPoint k J)
variable (B : J → Type) [∀ j, Fintype (B j)] (I : Type) [Fintype I]
variable (a b : J) (T : ((j : J) → B j) → I → k)

/-- The wire's spectral value bounds the factor required to move a marked index. -/
theorem value_marked_le_wire_mul :
    F.value (marked B I a T) ≤ F.value (wire a b I) * F.value (marked B I b T) := by
  simpa only [F.value_tensorProduct, mul_comm] using F.monotone (marked_restricts_move B I a b T)

/-- The elementary index-moving bound of Appendix A.2. -/
theorem value_marked_move_le [Nonempty I] :
    (F.value (marked B I a T) : ℝ) ≤ (Fintype.card I : ℝ) ^ F.wireDistance a b *
      (F.value (marked B I b T) : ℝ) := by
  have h := NNReal.coe_le_coe.mpr (F.value_marked_le_wire_mul B I a b T)
  rw [NNReal.coe_mul, F.value_wire_equiv a b (Fintype.equivFin I),
    F.value_wire_eq_rpow a b Fintype.card_pos] at h
  exact h

/-- Vanishing of the marked tensor's spectral value is independent of the placement. -/
theorem value_marked_eq_zero_iff :
    F.value (marked B I a T) = 0 ↔ F.value (marked B I b T) = 0 := by
  constructor
  · intro h
    have H := F.value_marked_le_wire_mul B I b a T
    simpa [h] using H
  · intro h
    have H := F.value_marked_le_wire_mul B I a b T
    simpa [h] using H

/-- Moving a marked index between parties at zero wire distance preserves its value. -/
theorem value_marked_eq_of_dist_zero (hab : F.wireDistance a b = 0) :
    F.value (marked B I a T) = F.value (marked B I b T) := by
  rcases isEmpty_or_nonempty I with hI | hI
  · have hz (j : J) : F.value (marked B I j T) = 0 :=
      F.value_zero _ (funext fun x ↦ isEmptyElim ((x j).2 rfl))
    rw [hz, hz]
  · have h₁ := F.value_marked_move_le B I a b T
    have h₂ := F.value_marked_move_le B I b a T
    rw [F.wireDistance_comm b a, hab, Real.rpow_zero, one_mul] at h₂
    rw [hab, Real.rpow_zero, one_mul] at h₁
    exact NNReal.coe_injective (le_antisymm h₁ h₂)

/-- The placement of a one-dimensional marked index has no effect on its value. -/
theorem value_marked_eq_of_card_one (hI : Fintype.card I = 1) :
    F.value (marked B I a T) = F.value (marked B I b T) := by
  have : Nonempty I := Fintype.card_pos_iff.mp (hI ▸ Nat.one_pos)
  have h₁ := F.value_marked_move_le B I a b T
  have h₂ := F.value_marked_move_le B I b a T
  simp only [hI, Nat.cast_one, Real.one_rpow, one_mul] at h₁ h₂
  exact NNReal.coe_injective (le_antisymm h₁ h₂)

end SpectralPoint
end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.MarkedSplitBound
section
/-!
# Cost of the two orders of a marked-index operator

Appendix A.2 places the exterior column and row at fixed endpoints, with an
old index and a newly exposed index. The two matrix orders pair these four
roles in opposite ways. Local restriction first realizes the factorization
and then contracts the old index against the background tensor.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.SpectralPoint

variable {k J : Type*} [Field k] [Fintype J]

private def operatorSide (reverse : Bool) : Option (Option Bool) → Bool
  | none => !reverse
  | some none => reverse
  | some (some side) => side

private theorem value_wire_card (F : SpectralPoint k J) (a b : J)
    (I : Type) [Fintype I] [Nonempty I] :
    (F.value (wire a b I) : ℝ) = (Fintype.card I : ℝ) ^ F.wireDistance a b := by
  rw [F.value_wire_equiv a b (Fintype.equivFin I)]
  exact F.value_wire_eq_rpow a b Fintype.card_pos

private theorem value_splitMarkedTerm_le_factor (F : SpectralPoint k J)
    (B : J → Type) [∀ j, Fintype (B j)] (I H K : Type) [Fintype I] [Fintype H] [Fintype K]
    (x a b old : J) (T : ((j : J) → B j) → I → k) (M : I → I → H → H → k)
    (side : Option (Option Bool) → Bool) (center : Bool → J)
    (L : ((r : Option (Option Bool)) → side r = false → cutBasis (tripleBasis I H) I r) → K → k)
    (D : ((r : Option (Option Bool)) → side r = true → cutBasis (tripleBasis I H) I r) → K → k)
    (h : ∀ t : (r : Option (Option Bool)) → cutBasis (tripleBasis I H) I r,
      M (t (some none)) (t none) (t (some (some true))) (t (some (some false))) =
        ∑ z, L (fun r _ ↦ t r) z * D (fun r _ ↦ t r) z) :
    F.value (splitMarkedTerm B I H x a b T M) ≤
      F.value (marked B I old T) * (F.value (wire (center false) (center true) K) *
        ∏ r : Option (Option Bool), F.value (wire (r.elim old (triplePlace x a b))
          (center (side r)) (cutBasis (tripleBasis I H) I r))) := by
  let A (t : (r : Option Bool) → tripleBasis I H r) (j : I) :=
    M (t none) j (t (some true)) (t (some false))
  let op := placedTensor (fun r ↦ r.elim old (triplePlace x a b)) (cutBasis (tripleBasis I H) I)
    (fun t ↦ A (fun r ↦ t (some r)) (t none))
  have he : F.value (splitMarkedTerm B I H x a b T M) ≤ F.value (marked B I old T) * F.value op := by
    rw [← F.value_tensorProduct]
    exact F.monotone (contract_marked_operator B (tripleBasis I H) I old (triplePlace x a b) T A)
  refine he.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
  have hh := F.value_cutFactorization_le (fun r ↦ r.elim old (triplePlace x a b)) side center
    (cutBasis (tripleBasis I H) I) K L D
  convert hh using 2
  apply congrArg _
  funext t
  exact h _

/-- The old index pairs with the row, and the new index pairs with the column. -/
theorem value_splitMarkedTerm_le_plus (F : SpectralPoint k J) (B : J → Type) [∀ j, Fintype (B j)]
    (I H K : Type) [Fintype I] [Fintype H] [Fintype K] [Nonempty I] [Nonempty H] [Nonempty K]
    (x a b old : J) (T : ((j : J) → B j) → I → k) (M : I → I → H → H → k)
    (L D : I → H → K → k) (h : ∀ i j β α, M i j β α = ∑ z, L i α z * D j β z) :
    (F.value (splitMarkedTerm B I H x a b T M) : ℝ) ≤ F.value (marked B I old T) *
      ((Fintype.card K : ℝ) ^ F.wireDistance x old * (Fintype.card H : ℝ) ^ F.wireDistance a x *
        (Fintype.card H : ℝ) ^ F.wireDistance b old) := by
  let center := fun s : Bool ↦ if s then old else x
  have bound := value_splitMarkedTerm_le_factor F B I H K x a b old T M (operatorSide false) center
    (fun t ↦ L (t (some none) rfl) (t (some (some false)) rfl))
    (fun t ↦ D (t none rfl) (t (some (some true)) rfl))
    (fun t ↦ h _ _ _ _)
  rw [Fintype.prod_option, Fintype.prod_option, Fintype.prod_bool] at bound
  change F.value _ ≤ F.value _ * (F.value (wire x old K) * (F.value (wire old old I) *
    (F.value (wire x x I) * (F.value (wire b old H) * F.value (wire a x H))))) at bound
  have bound' := NNReal.coe_le_coe.mpr bound
  simpa only [NNReal.coe_mul, value_wire_card, F.wireDistance_self, Real.rpow_zero,
    one_mul, mul_assoc, mul_left_comm, mul_comm] using bound'

/-- The old index pairs with the column, and the new index pairs with the row. -/
theorem value_splitMarkedTerm_le_minus (F : SpectralPoint k J) (B : J → Type) [∀ j, Fintype (B j)]
    (I H K : Type) [Fintype I] [Fintype H] [Fintype K] [Nonempty I] [Nonempty H] [Nonempty K]
    (x a b old : J) (T : ((j : J) → B j) → I → k) (M : I → I → H → H → k)
    (L D : I → H → K → k) (h : ∀ i j β α, M i j β α = ∑ z, L j α z * D i β z) :
    (F.value (splitMarkedTerm B I H x a b T M) : ℝ) ≤ F.value (marked B I old T) *
      ((Fintype.card K : ℝ) ^ F.wireDistance old x * (Fintype.card H : ℝ) ^ F.wireDistance a old *
        (Fintype.card H : ℝ) ^ F.wireDistance b x) := by
  let center := fun s : Bool ↦ if s then x else old
  have bound := value_splitMarkedTerm_le_factor F B I H K x a b old T M (operatorSide true) center
    (fun t ↦ L (t none rfl) (t (some (some false)) rfl))
    (fun t ↦ D (t (some none) rfl) (t (some (some true)) rfl))
    (fun t ↦ h _ _ _ _)
  rw [Fintype.prod_option, Fintype.prod_option, Fintype.prod_bool] at bound
  change F.value _ ≤ F.value _ * (F.value (wire old x K) * (F.value (wire old old I) *
    (F.value (wire x x I) * (F.value (wire b x H) * F.value (wire a old H))))) at bound
  have bound' := NNReal.coe_le_coe.mpr bound
  simpa only [NNReal.coe_mul, value_wire_card, F.wireDistance_self, Real.rpow_zero,
    one_mul, mul_assoc, mul_left_comm, mul_comm] using bound'

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.MarkedExteriorBound
section
/-! # Finite exterior bound for a marked tensor

In Appendix A.2 the degree-`h` exterior identity gives two orders of the
creation and contraction operators. Placing the old marked index at opposite
endpoints bounds the two orders by wire costs through degrees `h+1` and `h-1`.
The matrices are the same integral matrices over every field.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.SpectralPoint

open ExteriorLevels Lemmata.FockCircuits

/-- The finite, unpowered inequality underlying the relocation estimate in
Lemma A.1. The parties `x`, `a`, and `b` may coincide. -/
theorem value_marked_exterior_bound {k J : Type*} [Field k] [Fintype J]
    (F : SpectralPoint k J) (B : J → Type) [∀ j, Fintype (B j)] {Q h : ℕ}
    (hh : 1 ≤ h) (hQ : h < Q) (x a b : J) (T : ((j : J) → B j) → Fin Q → k) :
    (F.value (marked B (Fin Q) x T) : ℝ) * (Q.choose h : ℝ) ^ F.wireDistance a b ≤
      F.value (marked B (Fin Q) b T) * (Q.choose h : ℝ) ^ F.wireDistance a x *
        (Q.choose (h + 1) : ℝ) ^ F.wireDistance x b +
      F.value (marked B (Fin Q) a T) * (Q.choose (h - 1) : ℝ) ^ F.wireDistance a x *
        (Q.choose h : ℝ) ^ F.wireDistance x b := by
  classical
  have : Nonempty (Fin Q) := ⟨⟨0, by omega⟩⟩
  have level_nonempty (r : ℕ) (hr : r ≤ Q) : Nonempty (Level Q r) :=
    Fintype.card_pos_iff.mp (by simpa only [card_level] using Nat.choose_pos hr)
  have : Nonempty (Level Q h) := level_nonempty h hQ.le
  have : Nonempty (Level Q (h + 1)) := level_nonempty _ hQ
  have : Nonempty (Level Q (h - 1)) := level_nonempty _ (by omega)
  let createUp (i : Fin Q) (α : Level Q h) (z : Level Q (h + 1)) : k :=
    entry ℤ (Fock.create ℤ i) z α
  let contractDown (j : Fin Q) (β : Level Q h) (z : Level Q (h + 1)) : k :=
    entry ℤ (Fock.contract ℤ j) β z
  let contractLow (j : Fin Q) (α : Level Q h) (z : Level Q (h - 1)) : k :=
    entry ℤ (Fock.contract ℤ j) z α
  let createBack (i : Fin Q) (β : Level Q h) (z : Level Q (h - 1)) : k :=
    entry ℤ (Fock.create ℤ i) β z
  let P i j β α := ∑ z, createUp i α z * contractDown j β z
  let M i j β α := ∑ z, contractLow j α z * createBack i β z
  have hcar (i j : Fin Q) (β α : Level Q h) : P i j β α + M i j β α =
      if i = j ∧ β = α then 1 else 0 := by
    simpa only [P, M, createUp, contractDown, contractLow, createBack, mul_comm] using
      int_matrix_car k i j β α
  have hsplit := NNReal.coe_le_coe.mpr
    (value_marked_wire_le_split F B (Fin Q) (Level Q h) x a b T P M (fun i j β α ↦ by
      by_cases he : i = j ∧ β = α <;> simpa only [he, ite_true, ite_false] using hcar i j β α))
  rw [NNReal.coe_mul, NNReal.coe_add, F.value_wire_equiv a b (Fintype.equivFin (Level Q h)),
    F.value_wire_eq_rpow a b Fintype.card_pos, card_level] at hsplit
  have hp := F.value_splitMarkedTerm_le_plus B (Fin Q) (Level Q h) (Level Q (h + 1))
    x a b b T P createUp contractDown (fun _ _ _ _ ↦ rfl)
  have hm := F.value_splitMarkedTerm_le_minus B (Fin Q) (Level Q h) (Level Q (h - 1))
    x a b a T M contractLow createBack (fun _ _ _ _ ↦ rfl)
  simpa only [card_level, F.wireDistance_self, F.wireDistance_comm b x, Real.rpow_zero,
    one_mul, mul_one, mul_assoc, mul_left_comm, mul_comm] using hsplit.trans (add_le_add hp hm)

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SubpartyEmbedding
section
/-!
# Trivial legs outside a subset of parties

Section 2.2 of *VP and VNP differ over every field* restricts a spectral
point to a smaller party set, with a one-dimensional leg at every remaining
party. The embedding preserves products and restrictions. The embedded
direct sum is a restriction of the full-party direct sum.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v w

namespace WireTensor

variable {k : Type u} {I : Type v} {O : Type w}

/-- Extend a tensor to the disjoint union of its parties with a new set, giving each new party
a one-dimensional leg. -/
def trivialExtension (O : Type w) (T : Tensor.{u, v, 0} k I) :
    Tensor.{u, max v w, 0} k (I ⊕ O) where
  Basis
    | .inl i => T.Basis i
    | .inr _ => PUnit
  finiteBasis
    | .inl _ => inferInstance
    | .inr _ => inferInstance
  coeff x := T.coeff (fun i ↦ x (.inl i))

private def extendTuple (T : Tensor.{u, v, 0} k I) (x : ∀ i, T.Basis i) :
    (j : I ⊕ O) → (trivialExtension O T).Basis j
  | .inl i => x i
  | .inr _ => .unit

private def tupleEquiv (T : Tensor.{u, v, 0} k I) :
    ((j : I ⊕ O) → (trivialExtension O T).Basis j) ≃ ((i : I) → T.Basis i) where
  toFun x i := x (.inl i)
  invFun := extendTuple T
  left_inv x := by
    funext j
    cases j with
    | inl i => rfl
    | inr o => exact Subsingleton.elim (α := PUnit) _ _
  right_inv _ := rfl

variable [Fintype I] [Fintype O] [Field k]

/-- Local maps supported on the old parties act on the original tensor. -/
private theorem applyLocal_trivialExtension (T : Tensor.{u, v, 0} k I) {C : I ⊕ O → Type}
    (L : ∀ j, C j → (trivialExtension O T).Basis j → k)
    (hout : ∀ (o : O) c b, L (.inr o) c b = 1) (c : ∀ j, C j) :
    applyLocal L (trivialExtension O T).coeff c =
      applyLocal (fun i ↦ L (.inl i)) T.coeff (fun i ↦ c (.inl i)) := by
  classical
  let : DecidableEq (I ⊕ O) := Classical.decEq _
  unfold applyLocal
  apply Fintype.sum_equiv (tupleEquiv T)
  intro x
  rw [Fintype.prod_sum_type]
  simp [hout, tupleEquiv, trivialExtension]
  rfl

/-- Local restrictions extend to the larger set of parties. -/
theorem trivialExtension_restricts {T U : Tensor.{u, v, 0} k I} (h : Restricts T U) :
    Restricts (trivialExtension O T) (trivialExtension O U) := by
  obtain ⟨L, hL⟩ := h
  let K : ∀ j, (trivialExtension O U).Basis j → (trivialExtension O T).Basis j → k :=
    fun j ↦ match j with
    | .inl i => L i
    | .inr _ => fun _ _ ↦ 1
  refine ⟨K, ?_⟩
  funext c
  exact (applyLocal_trivialExtension T K (fun _ _ _ ↦ rfl) c).trans (congrFun hL _)

/-- Extension commutes with the tensor product after identifying singleton factors. -/
theorem trivialExtension_product (T U : Tensor.{u, v, 0} k I) :
    Restricts (trivialExtension O (tensorProduct T U))
      (tensorProduct (trivialExtension O T) (trivialExtension O U)) ∧
    Restricts (tensorProduct (trivialExtension O T) (trivialExtension O U))
      (trivialExtension O (tensorProduct T U)) := by
  apply restricts_of_reindex (fun j ↦ match j with
    | .inl _ => Equiv.refl _
    | .inr _ => Equiv.prodPUnit PUnit)
  intro c
  rfl

theorem trivialExtension_unit :
    Restricts (trivialExtension O (unit (k := k) (J := I))) (unit.{u, max v w, 0}) ∧
    Restricts (unit.{u, max v w, 0}) (trivialExtension O (unit (k := k) (J := I))) := by
  apply restricts_of_reindex (fun j ↦ match j with
    | .inl _ => Equiv.refl _
    | .inr _ => Equiv.refl _)
  intro c
  rfl

/-- Merging the two singleton blocks at each outside party produces the
embedded direct sum on the old parties. -/
theorem trivialExtension_directSum (T U : Tensor.{u, v, 0} k I) :
    Restricts (directSum (trivialExtension O T) (trivialExtension O U))
      (trivialExtension O (directSum T U)) := by
  classical
  let L : ∀ j, (trivialExtension O (directSum T U)).Basis j →
      ((trivialExtension O T).Basis j ⊕ (trivialExtension O U).Basis j) → k :=
    fun j ↦ match j with
    | .inl _ => fun c b ↦ if c = b then 1 else 0
    | .inr _ => fun _ _ ↦ 1
  refine ⟨L, ?_⟩
  refine (applyLocal_directSum (trivialExtension O T) (trivialExtension O U) L).trans ?_
  funext c
  rw [Pi.add_apply, applyLocal_trivialExtension T _ (fun _ _ _ ↦ rfl),
    applyLocal_trivialExtension U _ (fun _ _ _ ↦ rfl)]
  simp only [L, trivialExtension, directSum, Pi.add_apply]
  congr 1 <;> congr 2 <;> funext i c b <;> split_ifs with hb <;> simp [hb]

end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SpanningStar
section
/-! # Diameter of a spectral configuration on all parties

A star joining a central party to every party restricts to the all-parties
diagonal. The loop at the central party has spectral wire distance zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v w

namespace WireTensor

open scoped NNReal

variable {k : Type u} {J : Type v} [Fintype J]

/-- At each party keep the basis vectors whose incident wire labels are all
the output coordinate. Along a spanning star these restrictions impose the
all-parties diagonal. -/
theorem starNetwork_restricts_diagonal [CommSemiring k] {E : Type*} [Fintype E]
    (center : J) (leaf : E → J) (hcover : Function.Surjective leaf)
    (I : Type w) [Fintype I] :
    Restricts (wireNetwork (k := k) (fun _ ↦ center) leaf (fun _ ↦ I)) (diagonal I) := by
  classical
  let W := wireNetwork (k := k) (fun _ : E ↦ center) leaf (fun _ ↦ I)
  let select (j : J) (i : I) : W.Basis j := ⟨fun _ _ ↦ i, fun _ _ ↦ i⟩
  refine ⟨_, (applyLocal_pullback select W.coeff).trans ?_⟩
  funext x
  simp only [W, select, wireNetwork, diagonal]
  rw [Fintype.prod_boole]
  congr 1
  apply propext
  constructor
  · intro h
    exact ⟨x center, fun j ↦ by obtain ⟨e, rfl⟩ := hcover j; exact (h e).symm⟩
  · rintro ⟨i, hi⟩ e
    exact (hi center).trans (hi (leaf e)).symm

namespace SpectralPoint

variable [Field k] (F : SpectralPoint k J)

/-- The total wire distance along the spanning star is at least one. -/
theorem one_le_sum_wireDistance (center : J) : 1 ≤ ∑ j, F.wireDistance center j := by
  have : Nonempty J := ⟨center⟩
  let leaf := (Fintype.equivFin J).symm
  have h := F.monotone (starNetwork_restricts_diagonal (k := k) center leaf leaf.surjective (Fin 2))
  rw [F.value_diagonal_fin, F.value_wireNetwork] at h
  have hprod : (2 : ℝ) ≤ ∏ i, F.wireDimension center (leaf i) 2 := by
    change (2 : ℝ) ≤ ∏ i, (F.value (wire center (leaf i) (Fin 2)) : ℝ)
    exact_mod_cast h
  have hpos (j : J) : 0 < F.wireDimension center j 2 :=
    zero_lt_one.trans_le (F.one_le_wireDimension center j (by decide))
  have hlog := Real.log_le_log (by norm_num : 0 < (2 : ℝ)) hprod
  rw [Real.log_prod fun i _ ↦ (hpos (leaf i)).ne',
    leaf.sum_comp (fun j ↦ Real.log (F.wireDimension center j 2))] at hlog
  simp only [wireDistance, ← Finset.sum_div]
  exact (one_le_div (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hlog

include F in
/-- A nonempty party set admitting a spectral point has at least two parties.
For a singleton, the star sum would vanish. -/
theorem nontrivial_parties [Nonempty J] : Nontrivial J := by
  by_contra! h
  have : Subsingleton J := h
  let center : J := Classical.ofNonempty
  have hzero (j : J) : F.wireDistance center j = 0 := by
    rw [Subsingleton.elim center j, F.wireDistance_self]
  simpa only [hzero, Finset.sum_const_zero, not_le.mpr zero_lt_one] using
    F.one_le_sum_wireDistance center

/-- The sharp normalization bound for the diameter of any configuration whose
labels cover all parties. -/
theorem inv_card_sub_one_le_wire_diameter {ι : Type*} [Fintype ι] [Nonempty ι]
    (label : ι → J) (hlabel : Function.Surjective label) (hcard : 1 < Fintype.card J) :
    1 / ((Fintype.card J : ℝ) - 1) ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i : ι × ι ↦ F.wireDistance (label i.1) (label i.2)) := by
  classical
  let c : ι := Classical.ofNonempty
  let center := label c
  let diam := Finset.univ.sup' Finset.univ_nonempty
    (fun i : ι × ι ↦ F.wireDistance (label i.1) (label i.2))
  have hdist (j : J) : F.wireDistance center j ≤ diam := by
    obtain ⟨i, rfl⟩ := hlabel j
    exact Finset.le_sup' (fun i : ι × ι ↦ F.wireDistance (label i.1) (label i.2))
      (Finset.mem_univ (c, i))
  have hpos : (0 : ℝ) < Fintype.card J - 1 := sub_pos.mpr (by exact_mod_cast hcard)
  apply (div_le_iff₀ hpos).mpr
  calc
    1 ≤ ∑ j, F.wireDistance center j := F.one_le_sum_wireDistance center
    _ = ∑ j ∈ Finset.univ.erase center, F.wireDistance center j := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ center), F.wireDistance_self, add_zero]
    _ ≤ ∑ _j ∈ Finset.univ.erase center, diam := Finset.sum_le_sum fun j _ ↦ hdist j
    _ = diam * ((Fintype.card J : ℝ) - 1) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.cast_card_erase_of_mem (Finset.mem_univ center),
        Finset.card_univ, mul_comm]

end SpectralPoint
end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SpectrumCompactness
section
/-!
# Compactness of the tensor spectrum

Section 2 of *VP and VNP differ over every field* uses the topology of
pointwise convergence on spectral points. Their defining equations and
restriction inequalities cut out a closed subset of a product of compact
intervals. The upper endpoints are the coordinate rank bounds.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v

open scoped NNReal
open Set

namespace WireTensor.SpectralPoint

variable {k : Type u} {J : Type v} [Field k] [Fintype J]

/-- The defining conditions of spectral points are closed under pointwise limits. -/
theorem isClosed_range_value : IsClosed (range (value (k := k) (J := J))) := by
  let A := Tensor.{u,v,0} k J
  have hrange : range (value (k := k) (J := J)) =
      {f : A → ℝ≥0 | (∀ Y X, Restricts Y X → f X ≤ f Y) ∧ f unit = 1 ∧
        (∀ T, T.coeff = 0 → f T = 0) ∧
        (∀ T U, f (directSum T U) = f T + f U) ∧
        (∀ T U, f (tensorProduct T U) = f T * f U)} := by
    ext f
    constructor
    · rintro ⟨F, rfl⟩
      exact ⟨fun _ _ h ↦ F.monotone h, F.value_unit, F.value_zero,
        F.value_directSum, F.value_tensorProduct⟩
    · rintro ⟨hm, hu, hz, hs, hp⟩
      exact ⟨⟨f, fun {Y X} ↦ hm Y X, hu, hz, hs, hp⟩, rfl⟩
  rw [hrange]
  simp only [ofPred_and, ofPred_forall]
  refine (isClosed_iInter fun Y ↦ isClosed_iInter fun X ↦ isClosed_iInter fun _ ↦
    isClosed_le (continuous_apply X) (continuous_apply Y)).inter ?_
  refine (isClosed_eq (continuous_apply unit) continuous_const).inter ?_
  refine (isClosed_iInter fun T ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_apply T) continuous_const).inter ?_
  exact (isClosed_iInter fun T ↦ isClosed_iInter fun U ↦ isClosed_eq
    (continuous_apply (directSum T U)) ((continuous_apply T).add (continuous_apply U))).inter
    (isClosed_iInter fun T ↦ isClosed_iInter fun U ↦ isClosed_eq
      (continuous_apply (tensorProduct T U)) ((continuous_apply T).mul (continuous_apply U)))

/-- The spectrum of tensors on a finite nonempty party set is compact for the
topology of pointwise convergence. -/
theorem isCompact_range_value [Nonempty J] : IsCompact (range (value (k := k) (J := J))) := by
  let bound (T : Tensor.{u,v,0} k J) : ℝ≥0 := ↑(∏ j, Fintype.card (T.Basis j) : ℕ)
  have hc := isCompact_pi_infinite (fun T ↦ isCompact_Icc (a := (0 : ℝ≥0)) (b := bound T))
  apply hc.of_isClosed_subset isClosed_range_value
  rintro _ ⟨F, rfl⟩ T
  exact ⟨zero_le, F.value_le_basis_product T⟩

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ConfigurationLimits
section
/-! # Limits of scaled finite spectral configurations

The compactness step in Lemma 2.3 uses a positive lower bound on the diameter
of a normalized configuration. For a fixed set of `k ≥ 2` used parties, the
spanning-tree estimate supplies the lower bound `1 / (k - 1)`.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

open Filter Set
open scoped Topology

/-- A nonzero coordinatewise limit of scaled configurations is realized by a
point of the same compact spectrum at a positive scale. The coordinates can
be the ordered pairs of a finite label set. -/
theorem exists_scaled_configuration_limit {ι K : Type*} [Fintype ι] [Nonempty ι]
    [TopologicalSpace K] {spectrum : Set K} (hcompact : IsCompact spectrum)
    (wire : K → ι → ℝ) (hwire : ∀ i, Continuous (fun k ↦ wire k i))
    {x : ℕ → K} {r : ℕ → ℝ} (hx : ∀ m, x m ∈ spectrum) (hr : ∀ m, 0 ≤ r m)
    {δ : ℝ} (hδ : 0 < δ)
    (hnorm : ∀ m, δ ≤ Finset.univ.sup' Finset.univ_nonempty (wire (x m)))
    {v : ι → ℝ} (hv : v ≠ 0)
    (hlim : ∀ i, Tendsto (fun m ↦ r m * wire (x m) i) atTop (𝓝 (v i))) :
    ∃ k ∈ spectrum, ∃ t : ℝ, 0 < t ∧ ∀ i, t * wire k i = v i := by
  classical
  let diameter (y : ι → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty y
  have hdiam : Tendsto (fun m ↦ diameter (fun i ↦ r m * wire (x m) i)) atTop
      (𝓝 (diameter v)) :=
    Tendsto.finset_sup'_nhds_apply Finset.univ_nonempty fun i _ ↦ hlim i
  obtain ⟨U, hU⟩ := hdiam.bddAbove_range
  have hscale (m : ℕ) : r m ∈ Icc 0 (U / δ) := by
    obtain ⟨i, hi, hiδ⟩ := (Finset.le_sup'_iff Finset.univ_nonempty).mp (hnorm m)
    refine ⟨hr m, (le_div_iff₀ hδ).2 ?_⟩
    calc
      r m * δ ≤ r m * wire (x m) i := mul_le_mul_of_nonneg_left hiδ (hr m)
      _ ≤ diameter (fun j ↦ r m * wire (x m) j) := Finset.le_sup' (fun j ↦ r m * wire (x m) j) hi
      _ ≤ U := hU ⟨m, rfl⟩
  let realize (p : K × ℝ) : ι → ℝ := fun i ↦ p.2 * wire p.1 i
  have hrealize : Continuous realize := continuous_pi fun i ↦
    continuous_snd.mul ((hwire i).comp continuous_fst)
  have hclosed : IsClosed (realize '' (spectrum ×ˢ Icc 0 (U / δ))) :=
    ((hcompact.prod isCompact_Icc).image hrealize).isClosed
  have hmem := hclosed.mem_of_tendsto (tendsto_pi_nhds.mpr hlim) <|
    Eventually.of_forall fun m ↦ ⟨(x m, r m), ⟨hx m, hscale m⟩, rfl⟩
  obtain ⟨⟨k, t⟩, ⟨hk, ht⟩, heq⟩ := hmem
  refine ⟨k, hk, t, lt_of_le_of_ne ht.1 ?_, fun i ↦ congrFun heq i⟩
  rintro rfl
  apply hv
  funext i
  simpa [realize] using congrFun heq.symm i

end Spectral

namespace WireTensor.SpectralPoint

open Filter Set
open scoped NNReal Topology

universe u v

variable {k : Type u} [Field k] {J : Type v} [Fintype J] [Nonempty J]
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- A nonzero coordinatewise limit of normalized configurations on fixed
parties is realized on the same parties. Labels may repeat. -/
theorem exists_wire_configuration_limit (label : ι → J) (F : ℕ → SpectralPoint k J)
    {r : ℕ → ℝ} (hr : ∀ m, 0 ≤ r m) {δ : ℝ} (hδ : 0 < δ)
    (hnorm : ∀ m, δ ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i : ι × ι ↦ (F m).wireDistance (label i.1) (label i.2)))
    {d : ι × ι → ℝ} (hd : d ≠ 0)
    (hlim : ∀ i : ι × ι, Tendsto (fun m ↦ r m * (F m).wireDistance (label i.1) (label i.2))
      atTop (𝓝 (d i))) :
    ∃ G : SpectralPoint k J, ∃ t : ℝ, 0 < t ∧ ∀ i : ι × ι,
      t * G.wireDistance (label i.1) (label i.2) = d i := by
  let extended (g : Tensor.{u,v,0} k J → ℝ≥0) (i : ι × ι) :=
    Real.logb 2 (max 1 (g (wire (label i.1) (label i.2) (Fin 2)) : ℝ))
  have hcontinuous (i : ι × ι) : Continuous (extended · i) := by
    let W := wire (k := k) (label i.1) (label i.2) (Fin 2)
    have hW : Continuous (fun g : Tensor.{u,v,0} k J → ℝ≥0 ↦ (g W : ℝ)) :=
      NNReal.continuous_coe.comp (continuous_apply W)
    exact (continuous_const.max hW).logb
      fun _ ↦ (zero_lt_one.trans_le (le_max_left 1 _)).ne'
  have hdist (G : SpectralPoint k J) (i : ι × ι) :
      extended G.value i = G.wireDistance (label i.1) (label i.2) := by
    change Real.logb 2 (max 1 (G.wireDimension (label i.1) (label i.2) 2)) = _
    rw [max_eq_right (G.one_le_wireDimension _ _ (by decide))]
    rfl
  obtain ⟨_, ⟨G, rfl⟩, t, ht, hGt⟩ := VPVNP.Spectral.exists_scaled_configuration_limit
    (isCompact_range_value (k := k) (J := J)) extended hcontinuous
    (x := fun m ↦ (F m).value) (fun m ↦ mem_range_self (F m)) hr hδ
    (by simpa only [hdist] using hnorm) hd (by simpa only [hdist] using hlim)
  exact ⟨G, t, ht, by simpa only [hdist] using hGt⟩

/-- A matrix of labeled wire distances realized at one spectral point and one
positive common scale. -/
def Realizes (k : Type u) [Field k] {J : Type v} [Fintype J] {ι : Type*}
    (label : ι → J) (d : ι × ι → ℝ) : Prop :=
  ∃ G : SpectralPoint k J, ∃ t : ℝ, 0 < t ∧ ∀ i : ι × ι,
    t * G.wireDistance (label i.1) (label i.2) = d i

omit [Fintype ι] in
/-- After normalization on the used parties, there are finitely many label
patterns. One pattern occurs along an infinite subsequence, so its spectrum
realizes the nonzero limiting configuration. -/
theorem realizes_limit_of_finite_patterns [Finite ι] {P : Type*} [Finite P] (parties : P → Type v)
    [∀ p, Fintype (parties p)] (labels : ∀ p, ι → parties p)
    (hcover : ∀ p, Function.Surjective (labels p)) {d : ι × ι → ℝ} (hd : d ≠ 0)
    (seq : ℕ → ι × ι → ℝ) (hseq : ∃ᶠ m in atTop, ∃ p, Realizes k (labels p) (seq m))
    (hlim : ∀ i, Tendsto (fun m ↦ seq m i) atTop (𝓝 (d i))) :
    ∃ p, Realizes k (labels p) d := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨p, hp⟩ := frequently_exists.mp hseq
  obtain ⟨φ, hφ, hreal⟩ := extraction_of_frequently_atTop hp
  choose G r hr heq using hreal
  have : Nonempty (parties p) := ⟨labels p Classical.ofNonempty⟩
  have hsub (i : ι × ι) : Tendsto
      (fun m ↦ r m * (G m).wireDistance (labels p i.1) (labels p i.2)) atTop (𝓝 (d i)) :=
    ((hlim i).comp hφ.tendsto_atTop).congr fun m ↦ (heq m i).symm
  have hcard := Fintype.one_lt_card_iff_nontrivial.mpr (G 0).nontrivial_parties
  have hden : 0 < (Fintype.card (parties p) : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hcard)
  exact ⟨p, exists_wire_configuration_limit (labels p) G (fun m ↦ (hr m).le)
    (one_div_pos.mpr hden) (fun m ↦ (G m).inv_card_sub_one_le_wire_diameter _ (hcover p) hcard)
    hd hsub⟩

omit [Nonempty J] [Fintype ι] [Nonempty ι] in
/-- Repeating one party realizes the zero configuration at unit scale. -/
theorem zero_wire_configuration (G : SpectralPoint k J) (a : J) :
    ∃ label : ι → J, ∀ i : ι × ι, G.wireDistance (label i.1) (label i.2) = 0 :=
  ⟨fun _ ↦ a, fun _ ↦ G.wireDistance_self a⟩

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SpectralRelabel
section
/-!
# Relabeling the parties of a spectral point

In Lemma 2.3 of *VP and VNP differ over every field*, the parties used by a
fixed pattern of labels are identified across different realizations. A
bijection of party sets transports all local restrictions and both tensor
operations, so it gives a spectral point with the corresponding wire distances.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v v' w

namespace WireTensor

variable {k : Type u} {J : Type v} {R : Type v'}

/-- Use a bijection to rename every party of a tensor. The finite local bases
are the same bases, indexed by the new party names. -/
def relabelTensor (e : J ≃ R) (T : Tensor.{u,v',w} k R) : Tensor.{u,v,w} k J where
  Basis j := T.Basis (e j)
  finiteBasis j := T.finiteBasis (e j)
  coeff x := T.coeff (Equiv.piCongrLeft T.Basis e x)

private theorem relabelTensor_coeff (e : J ≃ R) (T : Tensor.{u,v',w} k R)
    (x : (r : R) → T.Basis r) :
    (relabelTensor e T).coeff (fun j ↦ x (e j)) = T.coeff x :=
  congrArg T.coeff ((Equiv.piCongrLeft T.Basis e).apply_symm_apply x)

section
variable [CommSemiring k] [Fintype J] [Fintype R]

/-- Local contractions agree after reindexing the sum of basis assignments and
the product of local matrix entries. -/
private theorem applyLocal_relabel (e : J ≃ R) {B C : R → Type*} [∀ r, Fintype (B r)]
    (L : ∀ r, C r → B r → k) (f : Array k B) (c : (r : R) → C r) :
    applyLocal (B := fun j ↦ B (e j)) (C := fun j ↦ C (e j))
      (fun j ↦ L (e j)) (fun b ↦ f (Equiv.piCongrLeft B e b)) (fun j ↦ c (e j)) =
      applyLocal L f c := by
  classical
  unfold applyLocal
  symm
  apply Fintype.sum_equiv (Equiv.piCongrLeft B e).symm
  intro b
  simp only [Equiv.apply_symm_apply, Equiv.piCongrLeft_symm_apply]
  exact congrArg (· * f b) (e.prod_comp (fun r ↦ L r (c r) (b r))).symm

theorem Restricts.relabelTensor {T U : Tensor.{u,v',w} k R} (h : Restricts T U) (e : J ≃ R) :
    Restricts (relabelTensor e T) (relabelTensor e U) := by
  obtain ⟨L, hL⟩ := h
  refine ⟨fun j ↦ L (e j), ?_⟩
  funext x
  obtain ⟨c, rfl⟩ := (Equiv.piCongrLeft U.Basis e).symm.surjective x
  exact (applyLocal_relabel e L T.coeff c).trans ((congrFun hL c).trans (relabelTensor_coeff e U c).symm)

private theorem relabelTensor_directSum (e : J ≃ R) (T U : Tensor.{u,v',w} k R) :
    Restricts (relabelTensor e (directSum T U)) (directSum (relabelTensor e T) (relabelTensor e U)) ∧
    Restricts (directSum (relabelTensor e T) (relabelTensor e U)) (relabelTensor e (directSum T U)) := by
  classical
  apply restricts_of_reindex (T := relabelTensor e (directSum T U))
    (U := directSum (relabelTensor e T) (relabelTensor e U)) (fun _ ↦ Equiv.refl _)
  intro x
  obtain ⟨c, rfl⟩ := (Equiv.piCongrLeft (fun r ↦ T.Basis r ⊕ U.Basis r) e).symm.surjective x
  have h₁ := applyLocal_relabel e (fun r (c : T.Basis r ⊕ U.Basis r) b ↦
    if c = Sum.inl b then 1 else 0) T.coeff c
  have h₂ := applyLocal_relabel e (fun r (c : T.Basis r ⊕ U.Basis r) b ↦
    if c = Sum.inr b then 1 else 0) U.coeff c
  exact (congrArg₂ (· + ·) h₁ h₂).trans (relabelTensor_coeff e (directSum T U) c).symm

omit [Fintype R] in
private theorem relabelTensor_tensorProduct (e : J ≃ R) (T U : Tensor.{u,v',w} k R) :
    Restricts (relabelTensor e (tensorProduct T U)) (tensorProduct (relabelTensor e T) (relabelTensor e U)) ∧
    Restricts (tensorProduct (relabelTensor e T) (relabelTensor e U)) (relabelTensor e (tensorProduct T U)) := by
  apply restricts_of_reindex (T := relabelTensor e (tensorProduct T U))
    (U := tensorProduct (relabelTensor e T) (relabelTensor e U)) (fun _ ↦ Equiv.refl _)
  intro x
  obtain ⟨c, rfl⟩ := (Equiv.piCongrLeft (fun r ↦ T.Basis r × U.Basis r) e).symm.surjective x
  exact (congrArg₂ (· * ·) (relabelTensor_coeff e T (fun r ↦ (c r).1))
    (relabelTensor_coeff e U (fun r ↦ (c r).2))).trans (relabelTensor_coeff e (tensorProduct T U) c).symm

omit [Fintype R] in
private theorem relabelTensor_wire (e : J ≃ R) (a b : J) (I : Type w) [Fintype I] :
    Restricts (relabelTensor e (wire (k := k) (e a) (e b) I)) (wire a b I) ∧
    Restricts (wire (k := k) a b I) (relabelTensor e (wire (e a) (e b) I)) := by
  let q (j a : J) : (j = a → I) ≃ (e j = e a → I) :=
    { toFun := fun f h ↦ f (e.injective h)
      invFun := fun f h ↦ f (congrArg e h)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  apply restricts_of_reindex (fun j ↦ (q j a).prodCongr (q j b))
  intro x
  let B (r : R) := (r = e a → I) × (r = e b → I)
  let y (j : J) : B (e j) := (q j a (x j).1, q j b (x j).2)
  classical
  change (if (x a).1 rfl = (x b).2 rfl then (1 : k) else 0) =
    if (Equiv.piCongrLeft B e y (e a)).1 rfl = (Equiv.piCongrLeft B e y (e b)).2 rfl then 1 else 0
  rw [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]
  rfl
end

namespace SpectralPoint
variable [Field k] [Fintype J] [Fintype R]

/-- Pull a spectral point back along a bijection of its party labels. -/
noncomputable def relabel (F : SpectralPoint k J) (e : R ≃ J) : SpectralPoint k R where
  value T := F.value (relabelTensor e.symm T)
  monotone h := F.monotone (h.relabelTensor e.symm)
  value_unit := F.value_unit
  value_zero T h := F.value_zero _ (funext fun x ↦ congrFun h (Equiv.piCongrLeft T.Basis e.symm x))
  value_directSum T U := (F.value_eq_of_mutual (relabelTensor_directSum e.symm T U)).trans
    (F.value_directSum _ _)
  value_tensorProduct T U := (F.value_eq_of_mutual (relabelTensor_tensorProduct e.symm T U)).trans
    (F.value_tensorProduct _ _)

/-- Wire distances follow the party labels under a bijection. -/
theorem wireDistance_relabel (F : SpectralPoint k J) (e : R ≃ J) (a b : R) :
    (F.relabel e).wireDistance a b = F.wireDistance (e a) (e b) := by
  have h := relabelTensor_wire (k := k) e.symm (e a) (e b) (Fin 2)
  simp only [Equiv.symm_apply_apply] at h
  exact congrArg (fun v : NNReal ↦ Real.log v / Real.log 2) (F.value_eq_of_mutual h)

end SpectralPoint
end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.StarContraction
section
/-!
# Transport of a center covector

For the extension in Theorem 2.4, a covector on the output of a restriction
pulls back through the matrix at the new party. The matrices at the old
parties act after this contraction. Direct sums split the pulled-back
covector into its two coordinate blocks. An embedded old tensor has a
singleton center basis, so it factors through an arbitrary contraction.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v w w'

namespace WireTensor

variable {k : Type u} {J : Type v} [CommSemiring k]

section Local

variable [Fintype J]

/-- The center covector pulled back through a local restriction matrix. -/
def pullCovector {A B : Type*} [Fintype B] (L : B → A → k) (ξ : B → k) (a : A) : k :=
  ∑ b, ξ b * L b a

open scoped Classical in
/-- Split the center index out of a sum over all local basis tuples. -/
private theorem sum_withCenter {A : Option J → Type*} [∀ j, Fintype (A j)]
    (f : ((j : Option J) → A j) → k) :
    ∑ a, f a = ∑ t, ∑ b : (j : J) → A (some j), f (withCenter t b) := by
  classical
  rw [← Fintype.sum_prod_type']
  refine ((Equiv.piOptionEquivProd (β := A)).symm.sum_comp f).symm.trans ?_
  apply Finset.sum_congr rfl
  intro z _
  apply congrArg f
  funext j
  cases j <;> rfl

/-- The matrix at the center acts on its covector, and all other matrices act
on the resulting old-party array. -/
theorem contractCenter_applyLocal {A : Option J → Type w} {B : Option J → Type w'}
    [a : ∀ j, Fintype (A j)] [b : ∀ j, Fintype (B j)]
    (L : ∀ j, B j → A j → k) (T : Array k A) (ξ : B none → k) :
    (contractCenter (.mk B b (applyLocal L T)) ξ).coeff =
      applyLocal (fun j ↦ L (some j))
        (contractCenter (.mk A a T) (pullCovector (L none) ξ)).coeff := by
  classical
  funext x
  change (j : J) → B (some j) at x
  simp only [contractCenter, applyLocal, pullCovector]
  have split (c : B none) := sum_withCenter (A := A)
    (fun z ↦ (∏ j, L j (withCenter c x j) (z j)) * T z)
  calc
    _ = ∑ c, ξ c * ∑ t, ∑ y : (j : J) → A (some j),
          (∏ j, L j (withCenter c x j) (withCenter t y j)) * T (withCenter t y) := by
      apply Finset.sum_congr rfl
      intro c _
      apply congrArg (ξ c * ·)
      convert! split c using 2
      ext z
      simp
    _ = _ := ?_
  simp_rw [Fintype.prod_option]
  simp only [withCenter, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun y t ↦
    ∑ c, (∏ j, L (some j) (x j) (y j)) * (ξ c * L none c t * T (withCenter t y)))]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro c _
  ac_rfl

/-- Every contraction of the demand tensor is obtained by restricting a
contraction of the supply tensor. The pulled-back covector can be entangled
across all factors at the center. -/
theorem contractCenter_restricts {Y : Tensor.{u,v,w} k (Option J)}
    {X : Tensor.{u,v,w'} k (Option J)} (h : Restricts Y X) (ξ : X.Basis none → k) :
    ∃ η, Restricts (contractCenter Y η) (contractCenter X ξ) := by
  obtain ⟨L, hL⟩ := h
  refine ⟨pullCovector (L none) ξ, fun j ↦ L (some j), ?_⟩
  have hcoeff := (contractCenter_applyLocal L Y.coeff ξ).symm
  rw [hL] at hcoeff
  exact hcoeff

/-- Each coordinate block of the center covector contracts its own summand.
The old-party bases still form a direct sum. -/
theorem contractCenter_directSum (T : Tensor.{u,v,w} k (Option J))
    (U : Tensor.{u,v,w'} k (Option J)) (ξ : (directSum T U).Basis none → k) :
    contractCenter (directSum T U) ξ =
      directSum (contractCenter T (fun x ↦ ξ (.inl x))) (contractCenter U (fun y ↦ ξ (.inr y))) := by
  classical
  let B (j : Option J) := T.Basis j ⊕ U.Basis j
  let l (j : Option J) (c : B j) (x : T.Basis j) : k := if c = Sum.inl x then 1 else 0
  let r (j : Option J) (c : B j) (x : U.Basis j) : k := if c = Sum.inr x then 1 else 0
  have hl : pullCovector (l none) ξ = fun x ↦ ξ (.inl x) := by
    funext x
    unfold pullCovector
    rw [Finset.sum_eq_single (Sum.inl x)]
    · simp [l]
    · intro z _ hz
      simp [l, hz]
    · simp
  have hr : pullCovector (r none) ξ = fun y ↦ ξ (.inr y) := by
    funext y
    unfold pullCovector
    rw [Finset.sum_eq_single (Sum.inr y)]
    · simp [r]
    · intro z _ hz
      simp [r, hz]
    · simp
  have hlt := contractCenter_applyLocal l T.coeff ξ
  have hrt := contractCenter_applyLocal r U.coeff ξ
  rw [hl] at hlt
  rw [hr] at hrt
  unfold contractCenter directSum
  congr 1
  funext x
  change (j : J) → B (some j) at x
  change (∑ c, ξ c * ((applyLocal l T.coeff) (withCenter c x) +
      (applyLocal r U.coeff) (withCenter c x))) = _
  simp only [mul_add, Finset.sum_add_distrib, Pi.add_apply]
  exact congrArg₂ (· + ·) (congrFun hlt x) (congrFun hrt x)

/-- The old-party maps after restricting an extended direct sum act on the
contracted branches separately, with ordinary addition of their output arrays. -/
theorem contractCenter_restricted_directSum (T : Tensor.{u,v,w} k (Option J))
    (U : Tensor.{u,v,w'} k (Option J)) {X : Tensor k (Option J)}
    (h : Restricts (directSum T U) X) (ξ : X.Basis none → k) :
    ∃ (η : T.Basis none → k) (θ : U.Basis none → k)
        (L : ∀ j : J, X.Basis (some j) → T.Basis (some j) → k)
        (M : ∀ j : J, X.Basis (some j) → U.Basis (some j) → k),
      (contractCenter X ξ).coeff =
        applyLocal L (contractCenter T η).coeff + applyLocal M (contractCenter U θ).coeff := by
  obtain ⟨γ, hγ⟩ := contractCenter_restricts h ξ
  rw [contractCenter_directSum] at hγ
  obtain ⟨K, hK⟩ := hγ
  refine ⟨_, _, _, _, hK.symm.trans (applyLocal_directSum _ _ K)⟩

/-- An extended tensor can supply any center contraction with the trivial leg
restored. This lets an extending spectral point bound the old spectral value
of every contraction. -/
theorem restricts_embedOld_contractCenter (T : Tensor.{u,v,w} k (Option J))
    (ξ : T.Basis none → k) : Restricts T (embedOld (contractCenter T ξ)) := by
  classical
  let L (j : Option J) : (embedOld (contractCenter T ξ)).Basis j → T.Basis j → k :=
    match j with
    | none => fun _ t ↦ ξ t
    | some i => fun c t ↦ if c = t then 1 else 0
  refine ⟨L, ?_⟩
  funext x
  unfold applyLocal
  calc
    _ = ∑ t, ∑ y : (j : J) → T.Basis (some j),
          (∏ j, L j (x j) (withCenter t y j)) * T.coeff (withCenter t y) := by
      convert! sum_withCenter (A := T.Basis) (fun z ↦ (∏ j, L j (x j) (z j)) * T.coeff z) using 2
      ext z
      simp
    _ = _ := by
      let y₀ : (j : J) → T.Basis (some j) := fun j ↦ x (some j)
      simp only [Fintype.prod_option, L, withCenter, embedOld, contractCenter]
      apply Finset.sum_congr rfl
      intro t _
      change (∑ y, (ξ t * ∏ j, if y₀ j = y j then 1 else 0) * T.coeff (withCenter t y)) =
        ξ t * T.coeff (withCenter t y₀)
      simp [Fintype.prod_boole, ← funext_iff, mul_ite, ite_mul]

/-- Adding a trivial party preserves local restriction. -/
theorem embedOld_restricts {T : Tensor.{u,v,w} k J} {U : Tensor.{u,v,w'} k J}
    (h : Restricts T U) : Restricts (embedOld T) (embedOld U) := by
  classical
  obtain ⟨L, hL⟩ := h
  let M (j : Option J) : (embedOld U).Basis j → (embedOld T).Basis j → k :=
    match j with
    | none => fun _ _ ↦ 1
    | some i => L i
  refine ⟨M, ?_⟩
  funext x
  unfold applyLocal
  calc
    _ = ∑ t, ∑ y : (j : J) → (embedOld T).Basis (some j),
          (∏ j, M j (x j) (withCenter t y j)) * (embedOld T).coeff (withCenter t y) := by
      convert! sum_withCenter (A := (embedOld T).Basis)
        (fun z ↦ (∏ j, M j (x j) (z j)) * (embedOld T).coeff z) using 2
      ext z
      simp
    _ = _ := by
      change (∑ t : PUnit, ∑ y : (j : J) → T.Basis j,
        (∏ j, M j (x j) (withCenter t y j)) * (embedOld T).coeff (withCenter t y)) = _
      simpa only [Fintype.sum_unique, Fintype.prod_option, M, withCenter, embedOld, one_mul, applyLocal] using
        congrFun hL (fun j ↦ x (some j))

/-- Parallel products of embedded old tensors differ from the embedded
product only by the canonical bijection of their singleton center bases. -/
theorem embedOld_product_mutual (T : Tensor.{u,v,w} k J) (U : Tensor.{u,v,w'} k J) :
    Restricts (embedOld (tensorProduct T U)) (tensorProduct (embedOld T) (embedOld U)) ∧
      Restricts (tensorProduct (embedOld T) (embedOld U)) (embedOld (tensorProduct T U)) := by
  let e (j : Option J) : (tensorProduct (embedOld T) (embedOld U)).Basis j ≃
      (embedOld (tensorProduct T U)).Basis j :=
    match j with
    | none => (⟨fun _ ↦ .unit, fun _ ↦ (.unit, .unit), fun p ↦ by cases p; rfl,
        fun _ ↦ rfl⟩ : (PUnit × PUnit) ≃ PUnit)
    | some _ => Equiv.refl _
  exact restricts_of_reindex e (fun _ ↦ rfl)

end Local

/-- Evaluating the embedded singleton leg at one returns the old tensor. -/
theorem contractCenter_embedOld_one (T : Tensor.{u,v,w} k J) :
    contractCenter (embedOld T) (fun _ ↦ 1) = T := by
  cases T with
  | mk A a T =>
    unfold contractCenter embedOld
    congr 1
    funext x
    change (∑ _ : PUnit.{w+1}, 1 * T x) = T x
    rw [Fintype.sum_unique, one_mul]

/-- A scalar multiple of an old tensor is a local restriction: one old
party absorbs the scalar into its identity matrix. -/
theorem restricts_contractCenter_embedOld [Fintype J] [Nonempty J]
    (T : Tensor.{u,v,w} k J) (ξ : (embedOld T).Basis none → k) :
    Restricts T (contractCenter (embedOld T) ξ) := by
  classical
  let p : J := Classical.choice inferInstance
  let L (j : J) (c b : T.Basis j) : k :=
    if c = b then (if j = p then ξ PUnit.unit else 1) else 0
  refine ⟨L, ?_⟩
  funext x
  change (j : J) → T.Basis j at x
  change (∑ b, (∏ j, L j (x j) (b j)) * T.coeff b) =
    ∑ t : PUnit.{w+1}, ξ t * T.coeff x
  rw [Finset.sum_eq_single x, Fintype.sum_unique]
  · simp [L, Finset.prod_ite_eq']
  · intro b _ hb
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ b j := Classical.not_forall.mp (fun he ↦ hb (funext he).symm)
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [L, hj]), zero_mul]
  · simp

/-- A general covector on the center leg of an old tensor times an extended
tensor leaves the old tensor intact. -/
theorem contractCenter_old_product (T : Tensor.{u,v,w} k J)
    (U : Tensor.{u,v,w'} k (Option J)) (ξ : (tensorProduct (embedOld T) U).Basis none → k) :
    contractCenter (tensorProduct (embedOld T) U) ξ =
      tensorProduct T (contractCenter U (fun y ↦ ξ (PUnit.unit, y))) := by
  classical
  unfold contractCenter tensorProduct embedOld
  congr 1
  funext x
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_unique, Finset.mul_sum, withCenter, mul_left_comm]
  apply Finset.sum_congr rfl
  intro y _
  congr 2
  apply congrArg U.coeff
  funext j
  cases j <;> rfl

end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ContractionValue
section
/-!
# Supremum of spectral values of center contractions

In the proof of Theorem 2.4 of *VP and VNP differ over every field*, the
center contraction may use any covector, including on products of several
wires. Its supremal spectral value is monotone under local restrictions.
Direct sums separate into independent blocks, and an embedded old factor
can be evaluated separately.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v
open scoped NNReal

namespace WireTensor.SpectralPoint

variable {k : Type u} {J : Type v} [Field k] [Fintype J] (F : SpectralPoint k J)

/-- Supremum over all covectors on the center, before acting at the old parties. -/
noncomputable def contractionValue (T : Tensor.{u,v,0} k (Option J)) : ℝ≥0 :=
  ⨆ ξ, F.value (contractCenter T ξ)

/-- A common bound for all contractions depends only on the dimensions at the old parties. -/
theorem contractionValues_bddAbove [Nonempty J] (T : Tensor.{u,v,0} k (Option J)) :
    BddAbove (Set.range (fun ξ ↦ F.value (contractCenter T ξ))) := by
  refine ⟨((∏ j : J, Fintype.card (T.Basis (some j)) : ℕ) : ℝ≥0), ?_⟩
  rintro _ ⟨ξ, rfl⟩
  exact F.value_le_basis_product (contractCenter T ξ)

variable [Nonempty J]

theorem value_le_contractionValue (T : Tensor.{u,v,0} k (Option J)) (ξ : T.Basis none → k) :
    F.value (contractCenter T ξ) ≤ F.contractionValue T :=
  le_ciSup (F.contractionValues_bddAbove T) ξ

theorem contractionValue_le_basis_product (T : Tensor.{u,v,0} k (Option J)) :
    F.contractionValue T ≤ (∏ j : J, Fintype.card (T.Basis (some j)) : ℕ) :=
  ciSup_le fun ξ ↦ F.value_le_basis_product (contractCenter T ξ)

/-- The real least upper bound used in the root-limit estimates. -/
theorem isLUB_contractionValue (T : Tensor.{u,v,0} k (Option J)) :
    IsLUB (Set.range (fun ξ ↦ (F.value (contractCenter T ξ) : ℝ))) (F.contractionValue T : ℝ) := by
  rw [contractionValue, NNReal.coe_iSup]
  apply isLUB_ciSup
  refine ⟨(F.contractionValue T : ℝ), ?_⟩
  rintro _ ⟨ξ, rfl⟩
  exact NNReal.coe_le_coe.mpr (F.value_le_contractionValue T ξ)

/-- A restriction can only decrease the supremal contraction value. -/
theorem contractionValue_mono {Y X : Tensor.{u,v,0} k (Option J)} (h : Restricts Y X) :
    F.contractionValue X ≤ F.contractionValue Y := by
  apply ciSup_le
  intro ξ
  obtain ⟨η, hη⟩ := contractCenter_restricts h ξ
  exact (F.monotone hη).trans (F.value_le_contractionValue Y η)

omit [Nonempty J] in
/-- Each contraction of a zero array is zero. -/
theorem contractionValue_zero (T : Tensor.{u,v,0} k (Option J)) (hT : T.coeff = 0) :
    F.contractionValue T = 0 := by
  apply le_antisymm _ bot_le
  apply ciSup_le
  intro ξ
  apply (F.value_zero _ ?_).le
  funext x
  simp [contractCenter, hT]

/-- Contracting the unit by the all-ones covector attains the dimensional upper bound. -/
theorem contractionValue_unit : F.contractionValue unit = 1 := by
  apply le_antisymm
  · refine (F.contractionValue_le_basis_product _).trans_eq ?_
    change ((∏ _ : J, Fintype.card PUnit.{1} : ℕ) : ℝ≥0) = 1
    simp
  · have hu : contractCenter (unit.{u,v,0} (k := k) (J := Option J)) (fun _ ↦ 1) = unit := by
      unfold contractCenter unit
      congr 1
      funext x
      simp
    rw [← F.value_unit, ← hu]
    exact F.value_le_contractionValue _ _

/-- A nonzero extended tensor has a center contraction of supremal value at least one. -/
theorem one_le_contractionValue (T : Tensor.{u,v,0} k (Option J)) (hT : T.coeff ≠ 0) :
    1 ≤ F.contractionValue T := by
  rw [← F.contractionValue_unit]
  exact F.contractionValue_mono (restricts_unit_of_ne_zero T hT)

/-- The two blocks of the center admit independent covectors, so the
supremum of contractions is additive on direct sums. -/
theorem contractionValue_directSum (T U : Tensor.{u,v,0} k (Option J)) :
    F.contractionValue (directSum T U) = F.contractionValue T + F.contractionValue U := by
  apply le_antisymm
  · apply ciSup_le
    intro ξ
    rw [contractCenter_directSum, F.value_directSum]
    exact add_le_add (F.value_le_contractionValue T _) (F.value_le_contractionValue U _)
  · apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_add, contractionValue, NNReal.coe_iSup]
    apply ciSup_add_ciSup_le
    intro ξ η
    have h := F.value_le_contractionValue (directSum T U) (Sum.elim ξ η)
    rw [contractCenter_directSum T U (Sum.elim ξ η), F.value_directSum] at h
    change F.value (contractCenter T ξ) + F.value (contractCenter U η) ≤ F.contractionValue _ at h
    simpa only [contractionValue, NNReal.coe_iSup, NNReal.coe_add] using (NNReal.coe_le_coe.mpr h)

omit [Nonempty J] in
/-- A spectral extension dominates every old contraction of an extended tensor. -/
theorem contractionValue_le_extension (H : SpectralPoint k (Option J))
    (hH : ∀ T, H.value (embedOld T) = F.value T) (U : Tensor.{u,v,0} k (Option J)) :
    F.contractionValue U ≤ H.value U := by
  apply ciSup_le
  intro ξ
  rw [← hH]
  exact H.monotone (restricts_embedOld_contractCenter U ξ)

/-- The unit center leg on an embedded old tensor can be contracted with coefficient one. -/
theorem contractionValue_embedOld (T : Tensor.{u,v,0} k J) :
    F.contractionValue (embedOld T) = F.value T := by
  apply le_antisymm
  · exact ciSup_le fun ξ ↦ F.monotone (restricts_contractCenter_embedOld T ξ)
  · have h := F.value_le_contractionValue (embedOld T) (fun _ ↦ 1)
    rwa [contractCenter_embedOld_one] at h

/-- Embedded old tensors multiply the contraction value by their spectral value. -/
theorem contractionValue_old_product (T : Tensor.{u,v,0} k J) (U : Tensor.{u,v,0} k (Option J)) :
    F.contractionValue (tensorProduct (embedOld T) U) = F.value T * F.contractionValue U := by
  apply le_antisymm
  · apply ciSup_le
    intro ξ
    rw [contractCenter_old_product, F.value_tensorProduct]
    exact mul_le_mul_right (F.value_le_contractionValue U _) _
  · apply NNReal.mul_iSup_le
    intro η
    have h := F.value_le_contractionValue (tensorProduct (embedOld T) U) (fun z ↦ η z.2)
    rwa [contractCenter_old_product, F.value_tensorProduct] at h

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.BalancedCoefficients
section
/-!
# Splitting a coefficient over a cut of the parties

In §4 of *VP and VNP differ over every field*, a homogeneous product contributes
to the coefficient tensor through a sum of products across party cuts. Choosing one
variable at each party makes the queried monomial squarefree. The degree of the first
factor fixes the size of the first side of the cut.
-/

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

variable {I J R : Type*}

/-- Exponent vector selecting the variable `(i, a i)` for each party `i ∈ S`. -/
noncomputable def partyExponent (S : Finset I) (a : I → J) : (I × J) →₀ ℕ :=
  ∑ i ∈ S, Finsupp.single (i, a i) 1

/-- An exponent on one side of the cut depends only on assignments on that side. -/
theorem partyExponent_congr (S : Finset I) {a b : I → J} (h : ∀ i ∈ S, a i = b i) :
    partyExponent S a = partyExponent S b := by
  exact Finset.sum_congr rfl fun i hi ↦ by rw [h i hi]

@[simp] theorem degree_partyExponent (S : Finset I) (a : I → J) :
    (partyExponent S a).degree = S.card := by
  simp [partyExponent, Finsupp.degree_single]

variable [CommSemiring R] [Fintype I] [DecidableEq I]

/-- Coefficient of a product on all parties, expressed as a sum over cuts of the
parties themselves. Each term uses the assignments on its respective sides. -/
theorem coeff_mul_partyExponent (f g : MvPolynomial (I × J) R) (a : I → J) :
    (f * g).coeff (partyExponent Finset.univ a) =
      ∑ S : Finset I, f.coeff (partyExponent S a) * g.coeff (partyExponent Sᶜ a) := by
  classical
  let e : I ↪ I × J := ⟨fun i ↦ (i, a i), fun _ _ h ↦ congrArg Prod.fst h⟩
  have hdeg (S : Finset I) : partyExponent S a = squarefreeDegree (S.map e) := by
    simp only [partyExponent, squarefreeDegree, Finset.sum_map]
    rfl
  have hsets : (Finset.univ.map e).powerset = Finset.univ.image (Finset.map e) := by
    simp [Finset.map_eq_image, Finset.powerset_image]
    congr 1
    funext S
    exact (Finset.map_eq_image e S).symm
  rw [hdeg, coeff_mul_squarefree, hsets, Finset.sum_image]
  · refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← Finset.map_sdiff, ← hdeg, ← hdeg]
    rfl
  · exact fun _ _ _ _ h ↦ Finset.map_injective e h

/-- If the first factor is homogeneous of degree `d`, only cuts of size `d`
contribute. The product for each such cut is separated across its two sides. -/
theorem coeff_mul_partyExponent_homogeneous (f g : MvPolynomial (I × J) R) {d : ℕ}
    (hf : f.IsHomogeneous d) (a : I → J) :
    (f * g).coeff (partyExponent Finset.univ a) =
      ∑ S : Finset I with S.card = d,
        f.coeff (partyExponent S a) * g.coeff (partyExponent Sᶜ a) := by
  classical
  rw [coeff_mul_partyExponent, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hS : S.card = d
  · simp [hS]
  · have hz : f.coeff (partyExponent S a) = 0 := by
      apply IsWeightedHomogeneous.coeff_eq_zero hf
      change Finsupp.weight (fun _ ↦ 1) (partyExponent S a) ≠ d
      rwa [← Finsupp.degree_eq_weight_one, degree_partyExponent]
    simp [hS, hz]

end VPVNP
end Computability
end OAI
end
