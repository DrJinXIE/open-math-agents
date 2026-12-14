-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0145
import OAI.Fused.B0161
import OAI.Computability.BorderVNP.CrossingBorderNetwork
import OAI.Fused.B0102x1
import OAI.Fused.B0130x0
import OAI.Fused.B0158b
import OAI.Fused.B0134

-- SOURCE OAI.Computability.BorderVNP.CrossingFusionBinary
section
/-!
# Binary fields for a uniformly checkable fused cut

Each mode and the final occupation rank get their own fixed-width binary
field. This costs at most two extra base-`2^m` ports when `D ≤ m`, and each
field bit can then be checked at a single fixed position on a bridge port.
The exact mixed-radix encoding is given in `CrossingFusionTables`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open VPVNP VPVNP.Crossing Filter
open scoped Topology

/-- The actual dynamic-programming numbering used in the checkable side tables. -/
def rankedStates : StateNumbering := fun E => (StateIndex.energyStateEquiv E).symm

/-- One bit position for a mode label or for the final occupation-state rank. -/
abbrev CutBit (d M s : ℕ) := (Fin d × Fin (Nat.clog 2 M)) ⊕ Fin (Nat.clog 2 s)

private theorem clog_lt (a : ℕ) (ha : 0 < a) :
    (Nat.clog 2 a : ℝ) < Real.logb 2 a + 1 := by
  rw [← Real.natCeil_logb_natCast]
  exact Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) (by exact_mod_cast ha))

/-- At the manuscript's direction count the field-wise padding requires at
most two extra bridge ports. -/
theorem binary_capacity {m d : ℕ} (hm : 0 < m) (hd : d ≤ m) :
    d * Nat.clog 2 (2*leastEnergy m) + Nat.clog 2 (stateCountAt (d*leastEnergy m)) ≤
      (bridgePorts m d + 2)*m := by
  let H := leastEnergy m
  have hH : 0 < H := (leastEnergy_spec m).1
  have h₁ := (clog_lt (2*H) (by omega)).le
  have h₂ := (clog_lt (stateCountAt (d*H)) (VPVNP.Crossing.cutoffCount_pos _)).le
  have h₃ := Nat.le_ceil (((d:ℝ)*Real.logb 2 (2*(H:ℝ))+Real.logb 2 (stateCountAt (d*H)))/m)
  have h₄ := (div_le_iff₀ (show (0:ℝ)<m by exact_mod_cast hm)).mp h₃
  change _ ≤ (bridgePorts m d : ℝ) * m at h₄
  push_cast at h₁
  have hdm : (d:ℝ) ≤ m := by exact_mod_cast hd
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  exact_mod_cast (show (d:ℝ)*(Nat.clog 2 (2*H):ℝ) + Nat.clog 2 (stateCountAt (d*H)) ≤
      (bridgePorts m d+2:ℝ)*m by nlinarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg d),
        h₂, h₄, hdm, hm1])

/-- Contiguous placement of the individual fields across the bridge ports. -/
def cutBitAddress {d M s p m : ℕ} (fits : d * Nat.clog 2 M + Nat.clog 2 s ≤ p*m) :
    CutBit d M s ↪ Fin p × Fin m :=
  ((((finProdFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv).toEmbedding).trans
    (Fin.castLEEmb fits)).trans finProdFinEquiv.symm.toEmbedding

/-- The bit selected by a field coordinate in the modes and the occupation rank. -/
def cutValueBit {d M s : ℕ} (v : (Fin d → Fin M) × Fin s) : CutBit d M s → Bool
  | .inl (i,b) => (v.1 i).val.testBit b.val
  | .inr b => v.2.val.testBit b.val

private theorem fin_testBits_injective (t : ℕ) :
    Function.Injective (fun a : Fin t => fun b : Fin (Nat.clog 2 t) => a.val.testBit b.val) := by
  intro i j hij
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < Nat.clog 2 t
  · exact congrFun hij ⟨b,hb⟩
  · have h := (Nat.le_pow_clog Nat.one_lt_two t).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hb))
    rw [Nat.testBit_eq_false_of_lt (i.isLt.trans_le h), Nat.testBit_eq_false_of_lt (j.isLt.trans_le h)]

private theorem cutValueBit_injective {d M s : ℕ} :
    Function.Injective (cutValueBit (d := d) (M := M) (s := s)) := by
  intro u v h
  apply Prod.ext
  · funext i
    apply fin_testBits_injective M
    exact funext (fun b => congrFun h (.inl (i,b)))
  · apply fin_testBits_injective s
    exact funext (fun b => congrFun h (.inr b))

/-- The bridge tuple seen by the two tensors, with zeroes at all unused bit
positions. The embedding is fixed before either tensor is evaluated. -/
noncomputable def binaryBridge {d M s p m : ℕ} (addr : CutBit d M s ↪ Fin p × Fin m)
    (v : (Fin d → Fin M) × Fin s) : Fin p → Fin (2^m) := fun a =>
  (RAMSerialization.wordBits m).symm (fun b => Function.extend addr (cutValueBit v) (fun _ => false) (a,b))

/-- Checking an occupied bridge position reads exactly its original bit. -/
theorem binaryBridge_bit {d M s p m : ℕ} (addr : CutBit d M s ↪ Fin p × Fin m)
    (v : (Fin d → Fin M) × Fin s) (b : CutBit d M s) :
    ((binaryBridge addr v (addr b).1).val).testBit (addr b).2.val = cutValueBit v b := by
  rw [LiveHeader.testBit_wordBits, binaryBridge, Equiv.apply_symm_apply, Prod.mk.eta]
  exact addr.injective.extend_apply _ _ _

/-- Bits outside the fields are zero and do not supply extra encodings. -/
theorem binaryBridge_unused {d M s p m : ℕ} (addr : CutBit d M s ↪ Fin p × Fin m)
    (v : (Fin d → Fin M) × Fin s) (a : Fin p × Fin m) (h : a ∉ Set.range addr) :
    ((binaryBridge addr v a.1).val).testBit a.2.val = false := by
  rw [LiveHeader.testBit_wordBits, binaryBridge, Equiv.apply_symm_apply, Prod.mk.eta]
  exact Function.extend_apply' _ _ _ h

/-- There is at most one internal mode sequence and occupation rank for a given bridge word. -/
theorem binaryBridge_injective {d M s p m : ℕ} (addr : CutBit d M s ↪ Fin p × Fin m) :
    Function.Injective (binaryBridge addr) := by
  intro u v huv
  apply cutValueBit_injective
  funext b
  rw [← binaryBridge_bit addr u b, ← binaryBridge_bit addr v b, huv]

/-- Sum of a product of two zero-padded tables along a common injective port encoding. -/
theorem sum_padded_tables {I J : Type*} [Fintype I] [Fintype J] (e : I ↪ J) (a b : I → ℤ) :
    (∑ j, Function.extend e a (fun _ => 0) j * Function.extend e b (fun _ => 0) j) =
      ∑ i, a i * b i := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)),
    Finset.sum_image e.injective.injOn]
  · simp only [e.injective.extend_apply]
  · intro j _ hj
    have h : ¬ ∃ i, e i = j := by simpa using hj
    simp only [Function.extend_apply' _ _ _ h, zero_mul]

/-- The side table with bit fields, expressed directly on the canonical state
numbering and padded by zero on unavailable bridge words. -/
noncomputable def binarySide {m d p : ℕ} (w : WireStates (leastEnergy m) (2^m))
    (addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m)
    (left : Bool) (b : Fin d → Bool) (x : Fin d → Fin (2^m)) (u : Fin p → Fin (2^m)) : ℤ :=
  Function.extend (binaryBridge addr) (fun v =>
    fusedSide (numberedStep w rankedStates) left d b x v.1 v.2) (fun _ => 0) u

/-- The cut tensor identity with the explicit state-ranking algorithm and binary fields. -/
theorem binarySide_identity {m d p : ℕ} (w : WireStates (leastEnergy m) (2^m))
    (addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m)
    (x y : Fin d → Fin (2^m)) :
    (∑ b, ∑ u, binarySide w addr true b (sideInputs b x y) u *
      binarySide w addr false b (sideInputs b y x) u) = ∏ i, if x i = y i then 1 else 0 := by
  have vacuum : stateCountAt (0 * leastEnergy m) = 1 := by
    simp [stateCountAt, cutoffCount, Lemmata.FockCircuits.partitionDimension_zero]
  rw [← fusedSides_identity vacuum (numberedStep w rankedStates)]
  apply Finset.sum_congr rfl
  intro b _
  let e := Function.Embedding.mk _ (binaryBridge_injective addr)
  change (∑ u, Function.extend e _ _ u * Function.extend e _ _ u) = _
  rw [sum_padded_tables, Fintype.sum_prod_type]

/-- Two extra ports still leave the displacement margin from §4.4 at every
sufficiently large width. -/
theorem binary_bridge_eventual {c₀ : ℝ} (hc : 0 < c₀) :
    ∀ᶠ m : ℕ in atTop, directions c₀ m ≤ m ∧
      ((bridgePorts m (directions c₀ m) + 2 : ℕ):ℝ) ≤ 21/20 * Real.sqrt (directions c₀ m) := by
  have hs := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hd : Tendsto (directions c₀) atTop atTop := tendsto_nat_floor_atTop.comp (hs.const_mul_atTop hc)
  have hm : ∀ᶠ m : ℕ in atTop, directions c₀ m ≤ m := by
    filter_upwards [hs.eventually_ge_atTop c₀] with m h
    apply (Nat.cast_le (α := ℝ)).mp
    calc
      (directions c₀ m:ℝ) ≤ c₀ * Real.sqrt m := Nat.floor_le (mul_nonneg hc.le (Real.sqrt_nonneg _))
      _ ≤ _ := by simpa only [Function.comp_apply, Real.mul_self_sqrt (Nat.cast_nonneg m)] using
        mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (m:ℝ))
  have htwo : Tendsto (fun m : ℕ => (2:ℝ) / Real.sqrt (directions c₀ m)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_iff (R := ℝ)).mpr hd))
  have h := (bridgePorts_limit hd hm).add htwo
  rw [add_zero] at h
  filter_upwards [hm, h.eventually_lt_const (by norm_num : (1:ℝ)<21/20), hd.eventually_gt_atTop 0]
    with m hdm hlim hdpos
  rw [← add_div] at hlim
  refine ⟨hdm, ?_⟩
  push_cast
  exact ((div_lt_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hdpos))).mp hlim).le

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingBinaryBorderNetwork
section
/-!
# Border shortening for the binary-field encoding of the fused sides

The state rank and crossing modes may occupy separately rounded binary fields.
The concrete decoding identity uses the dynamic-programming state numbering and
still gives an exact antipodal contraction. The two extra padded bridge groups
are charged in the same width estimate as the mixed-radix construction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

variable {D p m r : ℕ} {K : Type*} [Field K]

/-- Independent approximations of the explicitly checkable binary first sides produce
an exact shortening identity after one tensor power. -/
theorem paidIdentity_of_binary_sides (hm : 0 < m) (w : WireStates (leastEnergy m) (2^m))
    (addr : CutBit D (2*leastEnergy m) (stateCountAt (D*leastEnergy m)) ↪ Fin p × Fin m)
    (hD : 441 ≤ D) (hp : (p : ℝ) ≤ 21/20 * Real.sqrt D)
    (hlarge : 100 ≤ (m : ℝ) * Real.sqrt D)
    (hrank : (r : ℝ) ≤ (2 : ℝ) ^ (1/50 * m * Real.sqrt D))
    (hA : ∀ o, fieldSide K (binarySide w addr) true o ∈
      imageClosure (balancedCutSums (Fin D ⊕ Fin p) (Fin (2^m)) K r))
    {c₀ : ℝ} (hc : 6 * c₀ ^ 2 < 1/500) (hdir : (D : ℝ) ≤ c₀ * Real.sqrt m) :
    ∃ t : ℕ, 0 < t ∧ Nonempty (PaidIdentity K D (t*m)) :=
  paidIdentity_of_decomposition hm (binarySide w addr) (binarySide_identity w addr)
    hD hp hlarge hrank hA hc hdir

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingFromApproximation
section
/-!
# From an exceptional border approximation to a fixed shortening

All wire-width, dimension, group and rank estimates hold simultaneously from
one absolute length threshold. At any such length where the fused signed
programs are projections of the universal polynomial, a circuit meeting
(4.2) supplies a fixed paid antipodal identity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing
universe u

open Filter MvPolynomial VPVNP

/-- The two-padded-port encoding of the side programs, specialized by honest
variable-or-scalar projections of the signed universal source. -/
def HasBinarySideProjections (K : Type*) [Field K] (n m D : ℕ) : Prop :=
  let p := bridgePorts m D + 2
  ∃ (w : WireStates (leastEnergy m) (2^m))
      (addr : CutBit D (2*leastEnergy m) (stateCountAt (D*leastEnergy m)) ↪ Fin p × Fin m),
    ∀ o : Fin D → Bool, ∃ φ : Projection K (Fin n × Bool) ((Fin D ⊕ Fin p) × Fin (2^m)),
      φ.hom (map (Int.castRingHom K) (Pstar n)) = sidePolynomial (fieldSide K (binarySide w addr) true o)

private theorem alphabet_le_source {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {n : ℕ} (hn : 0 < n) :
    2 ^ width c n ≤ n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hn'
  have hm : (width c n : ℝ) ≤ Real.logb 2 n :=
    (Nat.floor_le (mul_nonneg hc.le hl)).trans (mul_le_of_le_one_left hl hc1)
  have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hm
  rw [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hn)] at hp
  exact_mod_cast hp

private theorem group_count_le_alphabet {D p m : ℕ} (hD : 441 ≤ D) (hdm : D ≤ m)
    (hp : (p : ℝ) ≤ 21/20 * Real.sqrt D) : D + p ≤ 2^m := by
  have hr : 21 ≤ Real.sqrt D := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hD)
  have hpr : (p : ℝ) ≤ D := by
    nlinarith only [hp, mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg (D:ℝ)),
      Real.mul_self_sqrt (Nat.cast_nonneg D), Real.sqrt_nonneg (D:ℝ)]
  have hpd : p ≤ D := by exact_mod_cast hpr
  have hm : 2 * m ≤ 2^m := by
    cases m with
    | zero => norm_num
    | succ k => rw [pow_succ]; have h := Nat.lt_two_pow_self (n := k); omega
  omega

/-- Numerical estimates needed for the placement, valid at every sufficiently large
input length and with the same bounds for all orientations and scalar fields. -/
theorem eventual_layout_dimensions {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (h₁ : 0 < c₁) (hc₁ : c₁ ≤ 1) :
    ∀ᶠ n : ℕ in atTop, let m := width c₁ n
      let D := directions c₀ m
      let p := bridgePorts m D + 2
      0 < m ∧ 441 ≤ D ∧ D ≤ m ∧ (p : ℝ) ≤ 21/20 * Real.sqrt D ∧
        100 ≤ (m : ℝ) * Real.sqrt D ∧ D + p ≤ n ∧ 2^m ≤ n := by
  have hm := tendsto_width h₁
  have hroot := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hd : Tendsto (directions c₀) atTop atTop :=
    tendsto_nat_floor_atTop.comp (hroot.const_mul_atTop h₀)
  filter_upwards [hm.eventually (binary_bridge_eventual h₀),
    (hd.comp hm).eventually_ge_atTop 441, hm.eventually_ge_atTop 100,
    eventually_gt_atTop (0 : ℕ)] with n hcap hD hm' hn
  let m := width c₁ n
  let D := directions c₀ m
  let p := bridgePorts m D + 2
  change D ≤ m ∧ (p : ℝ) ≤ 21/20 * Real.sqrt D at hcap
  change 441 ≤ D at hD
  change 100 ≤ m at hm'
  have hq := alphabet_le_source h₁ hc₁ hn
  refine ⟨by omega, hD, hcap.1, hcap.2, ?_, (group_count_le_alphabet hD hcap.1 hcap.2).trans hq, hq⟩
  have hrootD : 1 ≤ Real.sqrt D := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast (show 1 ≤ D by omega))
  exact (show (100:ℝ) ≤ m by exact_mod_cast hm').trans (le_mul_of_one_le_right (Nat.cast_nonneg m) hrootD)

/-- Applying degree-component approximation, (4.3), the actual rank-bounded networks
and their selector charge at the same length. In particular, all three parameters
`m,D,t` of the resulting fixed shortening are positive and `D≥2`. -/
theorem eventually_paidIdentity_of_small_approximation {c₀ c₁ : ℝ}
    (h₀ : 0 < c₀) (h₁ : 0 < c₁) (hc₁ : c₁ ≤ 1) (hc₀ : 6 * c₀ ^ 2 < 1/500) :
    ∀ᶠ n : ℕ in atTop, let m := width c₁ n
      let D := directions c₀ m
      ∀ (K : Type u) [Field K], HasBinarySideProjections K n m D → ∀ s : ℕ,
        (s : ℝ) ≤ (2 : ℝ) ^ (1/100 * (m * Real.sqrt D)) →
        geometricApprox n s (map (Int.castRingHom K) (Pstar n)) →
        2 ≤ D ∧ ∃ t : ℕ, 0 < t*m ∧ Nonempty (PaidIdentity K D (t*m)) := by
  filter_upwards [eventual_layout_dimensions h₀ h₁ hc₁, eventually_splitWidth_le h₀ h₁] with n hg hr
  let m := width c₁ n
  let D := directions c₀ m
  let p := bridgePorts m D + 2
  obtain ⟨hm, hD, _, hp, hlarge, hℓ, hq⟩ := hg
  change 441 ≤ D at hD
  change (p : ℝ) ≤ 21/20 * Real.sqrt D at hp
  change ∀ (K : Type u) [Field K], HasBinarySideProjections K n m D → ∀ s : ℕ,
    (s : ℝ) ≤ (2 : ℝ) ^ (1/100 * (m * Real.sqrt D)) →
    geometricApprox n s (map (Int.castRingHom K) (Pstar n)) →
    2 ≤ D ∧ ∃ t : ℕ, 0 < t*m ∧ Nonempty (PaidIdentity K D (t*m))
  intro K _ hprojection s hs happrox
  obtain ⟨w, addr, hproj⟩ := hprojection
  let r := splitWidth n (D+p) (2^m) s
  have hR : (r : ℝ) ≤ (2:ℝ)^(1/50 * m * Real.sqrt D) := by
    have h := hr (D+p) (2^m) s hℓ hq (show (s : ℝ) ≤ (2:ℝ)^((m * Real.sqrt D)/100) by
      convert hs using 2; ring)
    convert h using 2; ring
  have hA (o : Fin D → Bool) : fieldSide K (binarySide w addr) true o ∈
      imageClosure (balancedCutSums (Fin D ⊕ Fin p) (Fin (2^m)) K r) := by
    obtain ⟨φ, hφ⟩ := hproj o
    have hcard : 3 ≤ Fintype.card (Fin D ⊕ Fin p) := by
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    simpa only [r, Fintype.card_sum, Fintype.card_fin] using
      Pstar_projection_balancedCutSums _ φ hφ hcard happrox
  have hdir : (D : ℝ) ≤ c₀ * Real.sqrt m :=
    Nat.floor_le (mul_nonneg h₀.le (Real.sqrt_nonneg _))
  obtain ⟨t, ht, he⟩ := paidIdentity_of_binary_sides hm w addr hD hp hlarge hR hA hc₀ hdir
  exact ⟨by omega, t, Nat.mul_pos ht hm, he⟩

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamBurstProbeStepWords
section
/-! # Fixed-width address and tick increments for a team's burst probe -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstProbeStep

open VPVNP BurstRAM RAMTape

variable {K : Type} [DecidableEq K] {w : ℕ}

/-- The successor of a RAM word, including wraparound at the top address. -/
def next (a : Word w) : Word w := Fin.ofNat (2^w) (a.val+1)

private def scan : Routine Bool (Bool ⊕ (Bool × Bool)) where
  entry := .inl true
  code
    | .inl carry => .pop false fun b => b.map fun d => .inr (d ^^ carry, d && carry)
    | .inr (bit, carry) => .push true bit (some (.inl carry))

private def bank (word tmp : List Bool) : Stacks Bool
  | false => word
  | true => tmp

private theorem scan_runs (carry : Bool) (xs tmp : List Bool) :
    StackRuns scan.standalone (2*xs.length+1) (some (.inl carry)) (bank xs tmp) none
      (bank [] ((UnaryWord.incScan carry xs).1.reverse ++ tmp)) := by
  have update (a b v : List Bool) (i : Bool) : Function.update (bank a b) i v =
      (if i then bank a v else bank v b) := by funext j; cases i <;> cases j <;> rfl
  induction xs generalizing carry tmp with
  | nil =>
    refine .cons (.pop rfl) ?_
    simp only [bank, update, List.head?_nil, List.tail_nil, Option.map_none,
      Bool.false_eq_true, ↓reduceIte, UnaryWord.incScan, List.reverse_nil, List.nil_append]
    exact .nil ..
  | cons b xs ih =>
    rw [List.length_cons, Nat.mul_succ]
    refine .cons (.pop rfl) (.cons (.push rfl) ?_)
    simpa only [bank, update, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.head?_cons,
      Option.map_some, UnaryWord.incScan, List.reverse_cons, List.append_assoc, List.singleton_append]
      using ih (b && carry) ((b ^^ carry)::tmp)

private def small : FiniteRoutine Bool :=
  (FiniteRoutine.ofRoutine scan).followedBy (EvaluatorRadixDivision.reverseOnto true false)

private theorem small_runs (xs : List Bool) :
    small.Runs (4*xs.length+2) (bank xs []) (bank (UnaryWord.incScan true xs).1 []) := by
  let y := (UnaryWord.incScan true xs).1
  have first : (FiniteRoutine.ofRoutine scan).Runs (2*xs.length+1) (bank xs []) (bank [] y.reverse) := by
    change StackRuns scan.standalone _ (some (.inl true)) _ none _
    simpa only [List.append_nil] using scan_runs true xs []
  have last := EvaluatorRadixDivision.reverseOnto_runs (src := true) (dst := false) (by decide)
    (bank [] y.reverse) (bank y []) rfl (by simp [bank]) (fun k h h' => by cases k <;> contradiction)
  have hl : y.length = xs.length := UnaryWord.incScan_length ..
  simpa only [small, bank, List.length_reverse, hl,
    show 2*xs.length+1+(2*xs.length+1) = 4*xs.length+2 by omega] using first.followedBy last

private def counters (word tmp : K) : Bool → K
  | false => word
  | true => tmp

/-- Scan a word with one carry bit and reverse the result back onto its original stack. -/
def increment (word tmp : K) : FiniteRoutine K := small.onPorts (counters word tmp)

/-- The fixed-width increment uses four stack operations per bit, independent of overflow. -/
theorem increment_runs (word tmp : K) (hne : word ≠ tmp) (s : Stacks K) (a : Word w)
    (hx : s word = wordBits a) (ht : s tmp = []) :
    (increment word tmp).Runs (4*w+2) s (Function.update s word (wordBits (next a))) := by
  let y := (UnaryWord.incScan true (wordBits a)).1
  have hl : y.length = w := (UnaryWord.incScan_length ..).trans (length_wordBits _)
  have hv : TapeWord.value y < 2^w := hl ▸ TapeWord.value_lt y
  have hy : y = wordBits (next a) := by
    apply TapeWord.eq_of_length_value (hl.trans (length_wordBits _).symm)
    rw [← Nat.mod_eq_of_lt hv, TapeWord.value_wordBits, next, Fin.val_ofNat]
    have h := congrArg (· % (2^w)) (UnaryWord.incScan_value true (wordBits a))
    simpa only [length_wordBits, Nat.add_mul_mod_self_left, TapeWord.value_wordBits, Bool.toNat_true] using h
  have hr := small_runs (wordBits a)
  rw [length_wordBits, show (UnaryWord.incScan true (wordBits a)).1 = wordBits (next a) from hy] at hr
  have inj : Function.Injective (counters word tmp) := by
    intro i j he; cases i <;> cases j <;> simp_all [counters]
  apply small.runs_onPorts_framed inj hr
  · intro i; cases i <;> assumption
  · intro i; cases i <;> simp [counters, bank, hne.symm, ht]
  · intro k hk; exact Function.update_of_ne (Ne.symm (hk false)) ..

end TeamBurstProbeStep

end BorderVNP
end Computability
end OAI
end
