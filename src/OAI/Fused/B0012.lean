-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib.Algebra.Quaternion
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Mathlib.GroupTheory.Index
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Analysis.Real.Sqrt
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Countable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.Niven
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Lean

-- SOURCE OAI.Computability.BorderVNP.CoverLorentzArithmetic
section
/-!
# Quaternion arithmetic for the congruence covers

Section 5.1 of *An explicit VNP family requires superpolynomial border circuit size
over every field* uses the order with generators `i² = 2`, `j² = 3`, `ij = -ji`.
Its reduced norm is anisotropic over the integers by descent at the prime three.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- The integral quaternion order used for tile addresses. -/
abbrev Order := QuaternionAlgebra ℤ 2 0 3

/-- The reduced norm of the quaternion order, equal to the determinant in its real split model. -/
def norm (x : Order) : ℤ := x.re ^ 2 - 2 * x.imI ^ 2 - 3 * x.imJ ^ 2 + 6 * x.imK ^ 2

/-- Reduced norm respects multiplication, including noncommuting arguments. -/
theorem norm_mul (x y : Order) : norm (x * y) = norm x * norm y := by
  rcases x with ⟨a, b, c, d⟩
  rcases y with ⟨e, f, g, h⟩
  simp only [norm, QuaternionAlgebra.mk_mul_mk]
  ring

private theorem three_dvd_pair {a b t : ℤ} (h : a ^ 2 - 2 * b ^ 2 = 3 * t) :
    3 ∣ a ∧ 3 ∣ b := by
  have modEq := congrArg (fun z : ℤ => (z : ZMod 3)) h
  push_cast at modEq
  have h3 : (3 : ZMod 3) = 0 := by decide
  rw [h3, zero_mul] at modEq
  have test : ∀ (x y : ZMod 3), x ^ 2 - 2 * y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
  obtain ⟨ha, hb⟩ := test _ _ modEq
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 3).1 ha,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).1 hb⟩

private theorem descend {a b c d : ℤ}
    (h : a ^ 2 - 2 * b ^ 2 - 3 * c ^ 2 + 6 * d ^ 2 = 0) :
    ∃ a' b' c' d' : ℤ, a = 3 * a' ∧ b = 3 * b' ∧ c = 3 * c' ∧ d = 3 * d' ∧
      a' ^ 2 - 2 * b' ^ 2 - 3 * c' ^ 2 + 6 * d' ^ 2 = 0 := by
  obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ :=
    three_dvd_pair (a := a) (b := b) (t := c ^ 2 - 2 * d ^ 2) (by linarith)
  obtain ⟨⟨c', rfl⟩, ⟨d', rfl⟩⟩ :=
    three_dvd_pair (a := c) (b := d) (t := a' ^ 2 - 2 * b' ^ 2) (by linarith)
  exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, by linarith⟩

/-- Every integral quaternion with vanishing norm vanishes. -/
theorem eq_zero_of_norm_eq_zero (x : Order) (h : norm x = 0) : x = 0 := by
  rcases x with ⟨a, b, c, d⟩
  change a ^ 2 - 2 * b ^ 2 - 3 * c ^ 2 + 6 * d ^ 2 = 0 at h
  generalize hm : a.natAbs + b.natAbs + c.natAbs + d.natAbs = m
  induction m using Nat.strong_induction_on generalizing a b c d with
  | h m ih =>
    obtain ⟨a', b', c', d', rfl, rfl, rfl, rfl, hh⟩ := descend h
    simp only [Int.natAbs_mul, show (3 : ℤ).natAbs = 3 by decide] at hm
    by_cases zero : a'.natAbs + b'.natAbs + c'.natAbs + d'.natAbs = 0
    · have : a' = 0 ∧ b' = 0 ∧ c' = 0 ∧ d' = 0 := by
        simpa only [Nat.add_eq_zero_iff, Int.natAbs_eq_zero, and_assoc] using zero
      obtain ⟨rfl, rfl, rfl, rfl⟩ := this
      rfl
    · have smaller := ih _ (show a'.natAbs + b'.natAbs + c'.natAbs + d'.natAbs < m by omega)
          a' b' c' d' hh rfl
      change (QuaternionAlgebra.mk a' b' c' d' : Order) = ⟨0, 0, 0, 0⟩ at smaller
      cases smaller
      rfl

/-- The scalar leading coefficient in a positive-depth norm-one layer is zero mod seven. -/
theorem leading_scalar_dvd (l : ℕ) (x : Order) (h : norm (1 + (7 : ℤ) ^ (l+1) • x) = 1) :
    7 ∣ x.re := by
  let s : ℤ := 7 ^ l
  have hs : s ≠ 0 := pow_ne_zero l (by decide : (7 : ℤ) ≠ 0)
  have hn : 7*s * (2*x.re + 7*s * norm x) = 0 := by
    rcases x with ⟨a,b,c,d⟩
    simp only [norm, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
      QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add,
      QuaternionAlgebra.re_one, QuaternionAlgebra.imI_one,
      QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one,
      QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
      QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, smul_eq_mul, pow_succ] at h
    dsimp [s, norm]
    linarith
  have eqn := (mul_eq_zero.mp hn).resolve_left (mul_ne_zero (by decide) hs)
  have : 2 * x.re = -(7 * (s * norm x)) := by linarith
  omega

/-- First imaginary generator of the integral order. -/
def basisI : Order := ⟨0, 1, 0, 0⟩
/-- The second generating direction of the integral order. -/
def basisJ : Order := ⟨0, 0, 1, 0⟩
/-- The product of the two generating directions. -/
def basisK : Order := ⟨0, 0, 0, 1⟩

/-- The bracket constants of Lemma 5.1 are invertible modulo seven. -/
theorem basis_brackets :
    basisI * basisJ - basisJ * basisI = (2 : ℤ) • basisK ∧
    basisJ * basisK - basisK * basisJ = (-6 : ℤ) • basisI ∧
    basisK * basisI - basisI * basisK = (-4 : ℤ) • basisJ := by
  exact ⟨rfl, rfl, rfl⟩

/-- The two norm-one elements at depth one used to start the congruence tower. -/
theorem depth_one_generators :
    (3 + 2*basisI)^3 = (⟨99,70,0,0⟩ : Order) ∧
    (2 + basisJ)^8 = (⟨18817,0,10864,0⟩ : Order) ∧
    norm (3 + 2*basisI) = 1 ∧ norm (2 + basisJ) = 1 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverLorentzLayers
section
/-!
# Leading residues in the quaternion congruence tower

The first congruence coefficient is additive under multiplication. Seventh powers
preserve it while raising depth, and the leading coefficient of a group commutator is
the additive bracket of the two coefficients.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- The principal congruence expansion with specified leading coefficient and depth. -/
def atDepth (d : ℕ) (x : Order) : Order := 1 + (7 : ℤ)^d • x

/-- An integral quaternion representing a residue modulo seven. -/
def SevenEq (x y : Order) : Prop := ∃ t : Order, x = y + (7 : ℤ) • t

/-- A depth-`d` element of norm one with first coefficient equal to `v` modulo seven. -/
def Realized (d : ℕ) (v : Order) : Prop :=
  ∃ x : Order, norm (atDepth d x) = 1 ∧ SevenEq x v

/-- Products at fixed depth add their leading coefficients. -/
theorem depth_mul (d : ℕ) (x y : Order) :
    atDepth d x * atDepth d y = atDepth d (x + y + (7 : ℤ)^d • (x * y)) := by
  simp only [atDepth, add_mul, mul_add, one_mul, mul_one, smul_add, smul_mul_assoc, mul_smul_comm]
  abel

/-- Scalar conjugation of the principal congruence expansion. -/
theorem star_atDepth (d : ℕ) (x : Order) : star (atDepth d x) = atDepth d (star x) := by
  change star (1 + (7 : ℤ)^d • x) = 1 + (7 : ℤ)^d • star x
  rw [star_add, star_one]
  congr 1
  exact map_zsmul (starAddEquiv : Order ≃+ Order) _ _

/-- Conjugation is an inverse on integral norm-one quaternions. -/
theorem mul_star_eq_one (x : Order) (h : norm x = 1) : x * star x = 1 := by
  rw [QuaternionAlgebra.mul_star_eq_coe]
  change (QuaternionAlgebra.coe _ : Order) = QuaternionAlgebra.coe (1 : ℤ)
  congr 1
  rcases x with ⟨a,b,c,d⟩
  simp only [QuaternionAlgebra.star_mk, QuaternionAlgebra.mk_mul_mk, norm] at *
  linarith

/-- Sevenfold powering raises depth by one with the same leading coefficient. -/
theorem depth_seventh (d : ℕ) (x : Order) :
    ∃ y : Order, (atDepth (d+1) x)^7 = atDepth (d+2) y ∧ SevenEq y x := by
  let s : ℤ := 7^d
  let t : Order :=
    (3*s) • x^2 + (35*s^2) • x^3 + (245*s^3) • x^4 +
    (1029*s^4) • x^5 + (2401*s^5) • x^6 + (2401*s^6) • x^7
  refine ⟨x + (7 : ℤ) • t, ?_, t, rfl⟩
  have expand (z : Order) : (1+z)^7 = 1 + (7 : ℤ) • z + (21 : ℤ) • z^2 +
      (35 : ℤ) • z^3 + (35 : ℤ) • z^4 + (21 : ℤ) • z^5 + (7 : ℤ) • z^6 + z^7 := by
    simp only [zsmul_eq_mul, Int.cast_ofNat]
    noncomm_ring
  simp only [atDepth, expand, smul_pow, smul_smul, t, smul_add, pow_succ' (7:ℤ)]
  simp only [s]
  simp only [add_assoc]
  repeat' apply congrArg₂ (HAdd.hAdd : Order → Order → Order)
  all_goals first | rfl | (apply congrArg (fun z : ℤ => z • _); ring)

/-- The bracket is the leading coefficient of the quaternion group commutator. -/
theorem depth_commutator (d e : ℕ) (x y : Order)
    (hx : norm (atDepth (d+1) x) = 1) (hy : norm (atDepth (e+1) y) = 1) :
    ∃ z : Order,
      atDepth (d+1) x * atDepth (e+1) y * star (atDepth (d+1) x) * star (atDepth (e+1) y) =
        atDepth (d+e+2) z ∧ SevenEq z (x*y - y*x) := by
  let a := atDepth (d+1) x
  let b := atDepth (e+1) y
  let v := x*y - y*x
  have ha : a * star a = 1 := mul_star_eq_one _ hx
  have hb : b * star b = 1 := mul_star_eq_one _ hy
  have diff : a*b - b*a = (7:ℤ)^(d+e+2) • v := by
    have pow_eq : (7:ℤ)^(d+e+2) = (7:ℤ)^(d+1) * 7^(e+1) := by
      rw [← pow_add]; congr 1; omega
    simp only [a,b,v,atDepth, pow_eq, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm, smul_add, smul_smul, smul_sub]
    rw [mul_comm ((7:ℤ)^(e+1)) ((7:ℤ)^(d+1))]
    abel
  refine ⟨v * (star a * star b), ?_, ?_⟩
  · change a*b*star a*star b = 1 + (7:ℤ)^(d+e+2) • (v * (star a * star b))
    rw [← smul_mul_assoc, ← diff, sub_mul]
    have cancel : (b*a) * (star a * star b) = 1 := by
      calc
        _ = b * (a * star a) * star b := by noncomm_ring
        _ = 1 := by rw [ha, mul_one, hb]
    rw [cancel, mul_assoc (a*b), add_sub_cancel]
  · let u := (7 : ℤ)^d • star x
    let w := (7 : ℤ)^e • star y
    have astar : star a = 1 + (7 : ℤ) • u := by
      change star (atDepth (d+1) x) = _
      rw [star_atDepth]
      simp only [atDepth,u,smul_smul,pow_succ']
    have bstar : star b = 1 + (7 : ℤ) • w := by
      change star (atDepth (e+1) y) = _
      rw [star_atDepth]
      simp only [atDepth,w,smul_smul,pow_succ']
    refine ⟨v * (w + u + (7 : ℤ) • (u*w)), ?_⟩
    rw [astar,bstar]
    simp only [v, add_mul, mul_add, one_mul, mul_one, smul_add, smul_mul_assoc, mul_smul_comm,
      sub_mul, smul_sub]
    abel

/-- Equality of leading residues is transitive. -/
theorem SevenEq.trans {x y z : Order} (hxy : SevenEq x y) (hyz : SevenEq y z) : SevenEq x z := by
  obtain ⟨u, rfl⟩ := hxy
  obtain ⟨v, rfl⟩ := hyz
  exact ⟨v + u, by rw [smul_add, add_assoc]⟩

/-- Multiplication of two residues respects their representatives. -/
theorem SevenEq.mul {x x' y y' : Order} (hx : SevenEq x x') (hy : SevenEq y y') :
    SevenEq (x*y) (x'*y') := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := hy
  exact ⟨u*y' + x'*w + (7 : ℤ) • (u*w), by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add]
    abel⟩

/-- Subtraction of residues respects representatives. -/
theorem SevenEq.sub {x x' y y' : Order} (hx : SevenEq x x') (hy : SevenEq y y') :
    SevenEq (x-y) (x'-y') := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := hy
  exact ⟨u-w, by rw [smul_sub]; abel⟩

/-- Powers preserve norm one. -/
theorem norm_pow (x : Order) (k : ℕ) : norm (x^k) = norm x ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ k hk => rw [pow_succ, norm_mul, hk, pow_succ]

/-- Quaternion conjugation preserves norm. -/
theorem norm_star (x : Order) : norm (star x) = norm x := by
  rcases x with ⟨a,b,c,d⟩
  simp [norm]

/-- Realizability depends only on the specified residue. -/
theorem Realized.congr {d : ℕ} {x y : Order} (hx : Realized d x) (hxy : SevenEq x y) :
    Realized d y := by
  obtain ⟨u, hu, h⟩ := hx
  exact ⟨u,hu,h.trans hxy⟩

/-- The norm-one layer is closed under addition of first coefficients. -/
theorem Realized.add {d : ℕ} {x y : Order} (hx : Realized (d+1) x) (hy : Realized (d+1) y) :
    Realized (d+1) (x+y) := by
  obtain ⟨a,ha,⟨u,hu⟩⟩ := hx
  obtain ⟨b,hb,⟨w,hw⟩⟩ := hy
  refine ⟨a + b + (7 : ℤ)^(d+1) • (a*b), ?_, ?_⟩
  · rw [← depth_mul (d+1) a b, norm_mul, ha, hb, one_mul]
  · refine ⟨u + w + (7 : ℤ)^d • (a*b), ?_⟩
    rw [hu,hw,pow_succ',smul_add,smul_add,smul_smul]
    abel

/-- Integer multiplicities generated by repetition in a positive-depth layer. -/
theorem Realized.nsmul {d : ℕ} {x : Order} (hx : Realized (d+1) x) (n : ℕ) :
    Realized (d+1) (n • x) := by
  induction n with
  | zero =>
    rw [zero_smul]
    exact ⟨0, by simp only [atDepth, smul_zero, add_zero]; rfl, 0, by simp⟩
  | succ n h => simpa only [succ_nsmul] using h.add hx

/-- Every realizable residue lifts unchanged one level further. -/
theorem Realized.raise {d : ℕ} {v : Order} (h : Realized (d+1) v) : Realized (d+2) v := by
  obtain ⟨x,hx,hv⟩ := h
  obtain ⟨y, he, hr⟩ := depth_seventh d x
  exact ⟨y,by rw [← he,norm_pow,hx,one_pow],hr.trans hv⟩

/-- Taking a commutator realizes the bracket in the sum of the two depths. -/
theorem Realized.bracket {d e : ℕ} {v w : Order}
    (hv : Realized (d+1) v) (hw : Realized (e+1) w) :
    Realized (d+e+2) (v*w - w*v) := by
  obtain ⟨x,hx,hv⟩ := hv
  obtain ⟨y,hy,hw⟩ := hw
  obtain ⟨z,he,hr⟩ := depth_commutator d e x y hx hy
  exact ⟨z,by rw [← he]; simp only [norm_mul,norm_star,hx,hy,one_mul],
    hr.trans ((hv.mul hw).sub (hw.mul hv))⟩

private theorem basisI_one : Realized 1 basisI := by
  have h : Realized 1 ((3 : ℕ) • basisI) :=
    ⟨⟨14,10,0,0⟩,rfl,⟨2,1,0,0⟩,rfl⟩
  exact (h.nsmul 5).congr ⟨⟨0,2,0,0⟩,rfl⟩

private theorem basisJ_one : Realized 1 basisJ := by
  have h : Realized 1 ((5 : ℕ) • basisJ) :=
    ⟨⟨2688,0,1552,0⟩,rfl,⟨384,0,221,0⟩,rfl⟩
  exact (h.nsmul 3).congr ⟨⟨0,0,2,0⟩,rfl⟩

/-- Starting at depth two, each of the three imaginary basis coefficients occurs. -/
theorem basis_realized (d : ℕ) :
    Realized (d+2) basisI ∧ Realized (d+2) basisJ ∧ Realized (d+2) basisK := by
  induction d with
  | zero =>
    have h := (basisI_one.bracket basisJ_one).nsmul 4
    exact ⟨basisI_one.raise,basisJ_one.raise,h.congr ⟨⟨0,0,0,1⟩,rfl⟩⟩
  | succ d h => exact ⟨h.1.raise,h.2.1.raise,h.2.2.raise⟩

/-- Every triple of mod-seven imaginary coordinates occurs at every depth at least two. -/
theorem imaginary_realized (d : ℕ) (a b c : Fin 7) :
    Realized (d+2) (a.val • basisI + b.val • basisJ + c.val • basisK) := by
  obtain ⟨hi,hj,hk⟩ := basis_realized d
  exact ((hi.nsmul a.val).add (hj.nsmul b.val)).add (hk.nsmul c.val)

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverLorentzIndex
section
/-!
# Sizes of the congruence layers

For the quaternion group of §5.1, reduction to the first three imaginary
coefficients identifies the kernel between consecutive levels. From depth two
onwards it takes all values in the three-dimensional additive group over `ZMod 7`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- A norm-one quaternion as a unit, with inverse its conjugate. -/
def normUnit (x : Order) (h : norm x = 1) : Orderˣ :=
  ⟨x, star x, mul_star_eq_one x h, star_comm_self.eq.trans (mul_star_eq_one x h)⟩

/-- Inverse in the unit group agrees with quaternion conjugation at norm one. -/
theorem inverse_star (u : Orderˣ) (h : norm u = 1) :
    (↑u⁻¹ : Order) = star (u : Order) := by
  calc
    _ = (↑u⁻¹ : Order) * ((u : Order) * star (u : Order)) := by rw [mul_star_eq_one _ h, mul_one]
    _ = _ := by rw [← mul_assoc, Units.inv_mul, one_mul]

/-- The norm-one principal congruence subgroup of level `7^d`. -/
def gamma (d : ℕ) : Subgroup Orderˣ where
  carrier := {u | norm u = 1 ∧ ∃ x, (u : Order) = atDepth d x}
  one_mem' := ⟨rfl, 0, by simp [atDepth]⟩
  mul_mem' := by
    rintro a b ⟨ha,x,hx⟩ ⟨hb,y,hy⟩
    exact ⟨by simp only [Units.val_mul,norm_mul,ha,hb,one_mul],
      _,by rw [Units.val_mul,hx,hy,depth_mul]⟩
  inv_mem' := by
    rintro a ⟨ha,x,hx⟩
    exact ⟨by rw [inverse_star a ha,norm_star,ha],
      star x,by rw [inverse_star a ha,hx,star_atDepth]⟩

/-- Conjugation by any integral unit preserves all principal norm-one congruence levels. -/
instance gammaNormal (d : ℕ) : (gamma d).Normal where
  conj_mem := by
    rintro x ⟨hx,y,hy⟩ g
    have hg : norm (g : Order) * norm (↑g⁻¹ : Order) = 1 := by
      rw [← norm_mul,Units.mul_inv]; rfl
    refine ⟨?_,(g : Order)*y*(↑g⁻¹ : Order),?_⟩
    · simp only [Units.val_mul,norm_mul,hx,mul_one,hg]
    · rw [Units.val_mul,Units.val_mul,hy]
      simp only [atDepth,mul_add,add_mul,mul_one,Units.mul_inv,mul_smul_comm,smul_mul_assoc]

/-- The deck group of the level-`7^d` cover over the first congruence level. -/
abbrev Deck (d : ℕ) := gamma 1 ⧸ (gamma d).subgroupOf (gamma 1)

/-- An integral coefficient is uniquely determined by its full congruence expansion. -/
theorem atDepth_inj (d : ℕ) : Function.Injective (atDepth d) := by
  intro x y h
  have hv : (7 : ℤ)^d • x = (7 : ℤ)^d • y := add_left_cancel h
  have hn : (7 : ℤ)^d ≠ 0 := pow_ne_zero d (by decide)
  ext
  all_goals
    first
    | exact mul_left_cancel₀ hn (congrArg QuaternionAlgebra.re hv)
    | exact mul_left_cancel₀ hn (congrArg QuaternionAlgebra.imI hv)
    | exact mul_left_cancel₀ hn (congrArg QuaternionAlgebra.imJ hv)
    | exact mul_left_cancel₀ hn (congrArg QuaternionAlgebra.imK hv)

/-- The full integral coefficient at depth `d`, before reduction modulo seven. -/
noncomputable def coefficient (d : ℕ) (x : gamma d) : Order := x.2.2.choose

/-- The first integral coefficient reconstructs the full element at its specified level. -/
theorem coefficient_spec (d : ℕ) (x : gamma d) :
    (x.val.val : Order) = atDepth d (coefficient d x) := x.2.2.choose_spec

/-- Exact coefficient of a product at equal depths. -/
theorem coeff_mul (d : ℕ) (x y : gamma d) : coefficient d (x*y) =
    coefficient d x + coefficient d y + (7 : ℤ)^d • (coefficient d x * coefficient d y) := by
  apply atDepth_inj
  rw [← depth_mul,← coefficient_spec,← coefficient_spec,← coefficient_spec]
  rfl

/-- The three imaginary coefficients modulo seven. -/
def residues : Order →+ (ZMod 7 × ZMod 7 × ZMod 7) where
  toFun x := (x.imI, x.imJ, x.imK)
  map_zero' := by simp
  map_add' x y := by ext <;> simp

/-- Multiples of seven vanish in each imaginary residue coordinate. -/
theorem residues_seven (x : Order) : residues ((7:ℤ) • x) = 0 := by
  change ((↑(7*x.imI) : ZMod 7), (↑(7*x.imJ) : ZMod 7), (↑(7*x.imK) : ZMod 7)) = (0,0,0)
  simp only [Int.cast_mul, Int.cast_ofNat, show (7 : ZMod 7) = 0 by decide, zero_mul]

/-- The imaginary residue vector respects the congruence relation modulo seven. -/
theorem residues_congr {x y : Order} (h : SevenEq x y) : residues x = residues y := by
  obtain ⟨u,rfl⟩ := h
  rw [map_add, residues_seven, add_zero]

/-- The homomorphism from a positive-depth group to its additive leading residues. -/
noncomputable def leading (d : ℕ) :
    gamma (d+1) →* Multiplicative (ZMod 7 × ZMod 7 × ZMod 7) where
  toFun x := Multiplicative.ofAdd (residues (coefficient (d+1) x))
  map_one' := by
    change residues (coefficient (d+1) 1) = 0
    have hc : coefficient (d+1) 1 = 0 := by
      apply atDepth_inj
      rw [← coefficient_spec]
      simp [atDepth]
    rw [hc,map_zero]
  map_mul' x y := by
    change residues (coefficient (d+1) (x*y)) =
      residues (coefficient (d+1) x) + residues (coefficient (d+1) y)
    rw [coeff_mul,map_add,map_add,pow_succ',← smul_smul,residues_seven,add_zero]

/-- The leading homomorphism is surjective at every depth at least two. -/
theorem leading_surj (d : ℕ) : Function.Surjective (leading (d+1)) := by
  rintro ⟨a,b,c⟩
  obtain ⟨x,hx,hr⟩ := imaginary_realized d ⟨a.val,a.val_lt⟩ ⟨b.val,b.val_lt⟩ ⟨c.val,c.val_lt⟩
  let g : gamma (d+2) := ⟨normUnit (atDepth (d+2) x) hx, hx, x, rfl⟩
  have he : coefficient (d+2) g = x :=
    atDepth_inj _ (coefficient_spec (d+2) g).symm
  refine ⟨g,?_⟩
  change residues (coefficient (d+2) g) = (a,b,c)
  rw [he,residues_congr hr]
  ext <;> simp [residues,basisI,basisJ,basisK]

/-- Increasing depth by one gives a subgroup of the preceding level. -/
theorem gamma_next (d : ℕ) : gamma (d+1) ≤ gamma d := by
  rintro x ⟨hx,y,hy⟩
  exact ⟨hx,(7:ℤ) • y, by rw [hy]; simp only [atDepth, smul_smul, pow_succ]⟩

/-- The next congruence level is the kernel of the leading coefficient homomorphism. -/
theorem leading_kernel (d : ℕ) :
    (leading d).ker = (gamma (d+2)).subgroupOf (gamma (d+1)) := by
  ext x
  let y := coefficient (d+1) x
  have hy : x.val.val = atDepth (d+1) y := coefficient_spec _ x
  change residues y = 0 ↔ norm x.val.val = 1 ∧ ∃ z, x.val.val = atDepth (d+2) z
  constructor
  · intro h
    have nr : norm (atDepth (d+1) y) = 1 := hy ▸ x.2.1
    have hr := leading_scalar_dvd d y nr
    have hi : 7 ∣ y.imI := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).1 (congrArg Prod.fst h)
    have hj : 7 ∣ y.imJ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).1 (congrArg (fun z => z.2.1) h)
    have hk : 7 ∣ y.imK := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).1 (congrArg (fun z => z.2.2) h)
    obtain ⟨r,hr⟩ := hr
    obtain ⟨i,hi⟩ := hi
    obtain ⟨j,hj⟩ := hj
    obtain ⟨k,hk⟩ := hk
    let z : Order := ⟨r,i,j,k⟩
    have hz : y = (7 : ℤ) • z := QuaternionAlgebra.ext hr hi hj hk
    exact ⟨x.2.1,z,by rw [hy,hz]; simp only [atDepth,smul_smul,pow_succ]⟩
  · rintro ⟨_,z,hz⟩
    have he : y = (7:ℤ) • z := by
      apply atDepth_inj (d+1)
      rw [← hy,hz]
      simp only [atDepth,smul_smul,pow_succ]
    rw [he,residues_seven]

/-- Consecutive layers have index seven cubed once the lower depth is at least two. -/
theorem layer_relIndex (d : ℕ) : (gamma (d+3)).relIndex (gamma (d+2)) = 7^3 := by
  rw [Subgroup.relIndex, ← leading_kernel (d+1), Subgroup.index_eq_card]
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ (leading_surj d)).toEquiv]
  change Nat.card (ZMod 7 × ZMod 7 × ZMod 7) = _
  simp

/-- Number of deck addresses over the first congruence level. -/
noncomputable def tileCount (d : ℕ) : ℕ := (gamma d).relIndex (gamma 1)

/-- The group cardinal equals the number of congruence tile addresses. -/
theorem deck_card (d : ℕ) : Nat.card (Deck d) = tileCount d := rfl

/-- The first relative group has at least one and at most 343 elements. -/
theorem tileCount_two_bounds : 0 < tileCount 2 ∧ tileCount 2 ≤ 7^3 := by
  rw [tileCount, Subgroup.relIndex, ← leading_kernel 0, Subgroup.index_ker]
  refine ⟨Nat.card_pos, ?_⟩
  have h := Nat.card_le_card_of_injective (Subtype.val : (leading 0).range →
    Multiplicative (ZMod 7 × ZMod 7 × ZMod 7)) Subtype.val_injective
  change Nat.card (leading 0).range ≤ Nat.card (ZMod 7 × ZMod 7 × ZMod 7) at h
  simpa using h

/-- Every positive congruence level is contained in the base group. -/
theorem gamma_le_one (d : ℕ) : gamma (d+1) ≤ gamma 1 := by
  induction d with
  | zero => exact le_rfl
  | succ d h => exact (gamma_next _).trans h

/-- Exact multiplicative growth of the tile count in the stable range. -/
theorem tileCount_eq (d : ℕ) : tileCount (d+2) = (7^3)^d * tileCount 2 := by
  induction d with
  | zero => simp
  | succ d h =>
    have e := Subgroup.relIndex_mul_relIndex (gamma (d+3)) (gamma (d+2)) (gamma 1)
      (gamma_next (d+2)) (gamma_le_one (d+1))
    rw [layer_relIndex] at e
    change 7^3 * tileCount (d+2) = tileCount (d+3) at e
    rw [← e,h,pow_succ]
    ring

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverLorentzMatrix
section
/-!
# Real matrix representation of the congruence order

Over the reals, `i` is diagonal with entries `√2,-√2` and
`j` has off-diagonal entries `3,1`. We retain the integral coordinates for
the congruence computations and use this faithful representation in the geometric host.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix
open scoped Matrix

/-- The real matrix algebra used to model the quaternion order. -/
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

/-- Real splitting of the integral quaternion order. -/
noncomputable def split : Order →+* Mat where
  toFun x := !![(x.re : ℝ) + Real.sqrt 2*x.imI, 3*x.imJ + 3*Real.sqrt 2*x.imK;
                (x.imJ : ℝ) - Real.sqrt 2*x.imK, (x.re : ℝ) - Real.sqrt 2*x.imI]
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_mul' x y := by
    rcases x with ⟨a,b,c,d⟩
    rcases y with ⟨e,f,g,h⟩
    have ht := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [QuaternionAlgebra.mk_mul_mk,Matrix.mul_apply,Fin.sum_univ_two] <;>
      ring_nf <;> rw [ht] <;> ring

/-- The reduced norm becomes the ordinary matrix determinant. -/
theorem det_split (x : Order) : (split x).det = norm x := by
  rcases x with ⟨a,b,c,d⟩
  simp [Matrix.det_fin_two,split,norm]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- The integral representation is faithful. -/
theorem split_injective : Function.Injective split := by
  intro x y h
  have h' : norm (x-y) = 0 := by
    have e := det_split (x-y)
    rw [map_sub,h,sub_self, Matrix.det_zero] at e
    exact_mod_cast e.symm
  exact sub_eq_zero.mp (eq_zero_of_norm_eq_zero _ h')

/-- A real special-linear representation of the level group. -/
noncomputable def gammaSL (d : ℕ) : gamma d →* Matrix.SpecialLinearGroup (Fin 2) ℝ where
  toFun u := ⟨split (u : Orderˣ), by rw [det_split,u.2.1,Int.cast_one]⟩
  map_one' := Subtype.ext (map_one split)
  map_mul' x y := Subtype.ext (map_mul split x.val.val y.val.val)

/-- The represented congruence group acts faithfully in the real matrix model. -/
theorem gammaSL_injective (d : ℕ) : Function.Injective (gammaSL d) := by
  intro x y h
  exact Subtype.ext (Units.ext (split_injective (congrArg Subtype.val h)))

/-- The four coordinates of the basis matrices after multiplication on the right by `g`. -/
noncomputable def rightMatrix (g : Mat) : Matrix (Fin 4) (Fin 4) ℝ :=
  let t := Real.sqrt 2
  let a := g 0 0
  let b := g 0 1
  let c := g 1 0
  let d := g 1 1
  !![a,t*a,3*c,3*t*c; b,t*b,3*d,3*t*d;
     c,-t*c,a,-t*a; d,-t*d,b,-t*b]

/-- The covolume determinant of the four integral quaternion basis matrices after translation. -/
theorem det_rightMatrix (g : Mat) : (rightMatrix g).det = 24 * g.det^2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four, Matrix.det_fin_two]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply,
    show ((0 : Fin 4).succAbove (0 : Fin 3)) = 1 by decide,
    show ((0 : Fin 4).succAbove (1 : Fin 3)) = 2 by decide,
    show ((0 : Fin 4).succAbove (2 : Fin 3)) = 3 by decide,
    show ((1 : Fin 4).succAbove (0 : Fin 3)) = 0 by decide,
    show ((1 : Fin 4).succAbove (1 : Fin 3)) = 2 by decide,
    show ((1 : Fin 4).succAbove (2 : Fin 3)) = 3 by decide,
    show ((2 : Fin 4).succAbove (0 : Fin 3)) = 0 by decide,
    show ((2 : Fin 4).succAbove (1 : Fin 3)) = 1 by decide,
    show ((2 : Fin 4).succAbove (2 : Fin 3)) = 3 by decide,
    show ((3 : Fin 4).succAbove (0 : Fin 3)) = 0 by decide,
    show ((3 : Fin 4).succAbove (1 : Fin 3)) = 1 by decide,
    show ((3 : Fin 4).succAbove (2 : Fin 3)) = 2 by decide]
  simp [rightMatrix]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- Multiplying an integral quaternion matrix on the right by `g` in row-major coordinates. -/
theorem rightMatrix_coordinates (g : Mat) (x : Order) :
    (rightMatrix g).mulVec ![(x.re:ℝ),x.imI,x.imJ,x.imK] =
      ![(split x*g) 0 0, (split x*g) 0 1, (split x*g) 1 0, (split x*g) 1 1] := by
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four,
      split, rightMatrix] <;> ring

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverLorentzTorsion
section
/-!
# Separation and torsion in the congruence tower

The principal congruence kernels separate integral quaternion units. A nontrivial
unit at positive depth has infinitely many distinct seventh powers, because each
seventh power raises its exact depth by one. This proves the torsion assertion of §5.1.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- Monotonicity of the principal norm-one subgroups in the level. -/
theorem gamma_antitone : Antitone gamma := by
  intro i j hij
  induction hij with
  | refl => exact le_rfl
  | step h ih => exact (gamma_next _).trans ih

private theorem zero_of_divisible_at_all_depths (a : ℤ)
    (h : ∀ d : ℕ, (7:ℤ)^(d+1) ∣ a) : a = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h a.natAbs)
  have hs := Nat.lt_pow_self (n := a.natAbs+1) (by decide : 1 < 7)
  simpa [Int.natAbs_pow] using (Nat.lt_succ_self a.natAbs).trans hs

/-- Only the identity belongs to every positive congruence level. -/
theorem eq_one_of_mem_all {u : Orderˣ} (h : ∀ d, u ∈ gamma (d+1)) : u = 1 := by
  have hdiv (π : Order →ₗ[ℤ] ℤ) (d : ℕ) : (7:ℤ)^(d+1) ∣ π ((u:Order)-1) := by
    obtain ⟨_,x,hx⟩ := h d
    exact ⟨π x,by rw [hx,atDepth,add_sub_cancel_left,map_smul]; rfl⟩
  have hzero : (u:Order) - 1 = 0 := by
    ext
    · exact zero_of_divisible_at_all_depths _ (hdiv (QuaternionAlgebra.reₗ 2 0 3))
    · exact zero_of_divisible_at_all_depths _ (hdiv (QuaternionAlgebra.imIₗ 2 0 3))
    · exact zero_of_divisible_at_all_depths _ (hdiv (QuaternionAlgebra.imJₗ 2 0 3))
    · exact zero_of_divisible_at_all_depths _ (hdiv (QuaternionAlgebra.imKₗ 2 0 3))
  exact Units.ext (sub_eq_zero.mp hzero)

/-- Membership in level `d+1` with nonzero coefficient in its quotient by level `d+2`. -/
def ExactDepth (d : ℕ) (u : Orderˣ) : Prop := u ∈ gamma (d+1) ∧ u ∉ gamma (d+2)

/-- Every nonidentity unit of the base group has a unique first nonzero coefficient. -/
theorem exists_exactDepth {u : Orderˣ} (hu : u ∈ gamma 1) (hne : u ≠ 1) :
    ∃ d, ExactDepth d u := by
  classical
  have some : ∃ k, u ∉ gamma (k+1) := by
    by_contra! h
    exact hne (eq_one_of_mem_all h)
  have hs := Nat.find_spec some
  have hpos : Nat.find some ≠ 0 := fun e => by rw [e] at hs; exact hs hu
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  refine ⟨d, ?_, by rwa [hd] at hs⟩
  by_contra h
  exact Nat.find_min some (by omega : d < Nat.find some) h

/-- Seventh powers raise the exact congruence depth by one. -/
theorem ExactDepth.seventh {u : Orderˣ} {d : ℕ} (h : ExactDepth d u) :
    ExactDepth (d+1) (u^7) := by
  let g : gamma (d+1) := ⟨u,h.1⟩
  let x := coefficient (d+1) g
  have hx : (u:Order) = atDepth (d+1) x := coefficient_spec _ g
  have hn : norm (u:Order) = 1 := g.2.1
  have hr : residues x ≠ 0 := by
    intro he
    have hm : g ∈ (leading d).ker := he
    rw [leading_kernel] at hm
    exact h.2 hm
  obtain ⟨y,hy,he⟩ := depth_seventh d x
  have hz : ((u^7 : Orderˣ) : Order) = atDepth (d+2) y := by
    rw [Units.val_pow_eq_pow_val,hx,hy]
  have hg : u^7 ∈ gamma (d+2) := ⟨by rw [Units.val_pow_eq_pow_val,norm_pow,hn,one_pow],y,hz⟩
  refine ⟨hg,?_⟩
  intro deeper
  let v : gamma (d+2) := ⟨u^7,hg⟩
  have hv : v ∈ (leading (d+1)).ker := (leading_kernel _).symm ▸ deeper
  change residues (coefficient (d+2) v) = 0 at hv
  have hcoeff : coefficient (d+2) v = y := atDepth_inj _ ((coefficient_spec _ v).symm.trans hz)
  rw [hcoeff,residues_congr he] at hv
  exact hr hv

private theorem exactDepth_unique {u : Orderˣ} {d e : ℕ}
    (hd : ExactDepth d u) (he : ExactDepth e u) : d = e := by
  rcases lt_trichotomy d e with h|h|h
  · exact (hd.2 (gamma_antitone (show d+2 ≤ e+1 by omega) he.1)).elim
  · exact h
  · exact (he.2 (gamma_antitone (show e+2 ≤ d+1 by omega) hd.1)).elim

/-- The base group of the cover is torsion-free. -/
theorem eq_one_of_finite_order {u : Orderˣ} (hu : u ∈ gamma 1) (h : IsOfFinOrder u) :
    u = 1 := by
  by_contra hne
  obtain ⟨d,hd⟩ := exists_exactDepth hu hne
  have hp (k : ℕ) : ExactDepth (d+k) (u^(7^k)) := by
    induction k with
    | zero => simpa only [pow_zero,pow_one,Nat.add_zero] using hd
    | succ k ih => simpa only [pow_succ (7 : ℕ), pow_mul, Nat.add_assoc] using ih.seventh
  let f (k : ℕ) : Subgroup.zpowers u := ⟨u^(7^k),Subgroup.npow_mem_zpowers _ _⟩
  have hf : Function.Injective f := by
    intro i j hij
    have he : u^(7^i) = u^(7^j) := congrArg Subtype.val hij
    have hdep := exactDepth_unique ((he ▸ hp i) : ExactDepth (d+i) (u^(7^j))) (hp j)
    omega
  have := h.finite_zpowers
  exact not_injective_infinite_finite f hf

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverDeckRoutingWords
section
/-!
# Short words in the congruence layers

In Lemma 5.1 commutators of words at two balanced depths produce a word
realizing any multiple of a basis direction at the sum of the depths. The
bound below is `(d-1)^2` letters at depth `d ≥ 2`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- A word in the fixed list of right-multiplication generators with the
indicated length bound and product in the integral quaternion unit group. -/
def HasWord (S : Finset Orderˣ) (n : ℕ) (g : Orderˣ) : Prop :=
  ∃ w : List Orderˣ, (∀ s ∈ w, s ∈ S) ∧ w.length ≤ n ∧ w.prod = g

/-- Concatenating two words adds their length bounds. -/
theorem HasWord.mul {S : Finset Orderˣ} {n m : ℕ} {x y : Orderˣ}
    (hx : HasWord S n x) (hy : HasWord S m y) : HasWord S (n+m) (x*y) := by
  obtain ⟨u,hu,lu,rfl⟩ := hx
  obtain ⟨v,hv,lv,rfl⟩ := hy
  exact ⟨u++v,fun s h => (List.mem_append.mp h).elim (hu s) (hv s),
    by simpa only [List.length_append] using Nat.add_le_add lu lv, List.prod_append⟩

/-- A word over a symmetric set can be inverted at the same length. -/
theorem HasWord.inv {S : Finset Orderˣ} (hs : ∀ s ∈ S, s⁻¹ ∈ S) {n : ℕ} {x : Orderˣ}
    (hx : HasWord S n x) : HasWord S n x⁻¹ := by
  obtain ⟨u,hu,lu,rfl⟩ := hx
  refine ⟨(u.map (·⁻¹)).reverse, ?_, by simpa using lu, (List.prod_inv_reverse u).symm⟩
  intro s h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h)
  exact hs _ (hu _ hv)

/-- Increasing a word budget preserves its witness. -/
theorem HasWord.mono {S : Finset Orderˣ} {n m : ℕ} {x : Orderˣ} (h : HasWord S n x)
    (hn : n ≤ m) : HasWord S m x := by
  obtain ⟨u,hu,lu,hx⟩ := h
  exact ⟨u,hu,lu.trans hn,hx⟩

/-- A single generator gives a word of length one. -/
theorem HasWord.single {S : Finset Orderˣ} {x : Orderˣ} (h : x ∈ S) : HasWord S 1 x :=
  ⟨[x], by simpa using h, by simp, by simp⟩

/-- The imaginary residue module in the congruence tower. -/
abbrev Layer := ZMod 7 × ZMod 7 × ZMod 7

/-- A multiple of an individual basis direction in the imaginary residue module. -/
def axis (i : Fin 3) (t : ZMod 7) : Layer :=
  if i = 0 then (t,0,0) else if i = 1 then (0,t,0) else (0,0,t)

/-- The imaginary coordinates of the quaternion bracket modulo seven. -/
def bracket (x y : Layer) : Layer :=
  (-6 * (x.2.1 * y.2.2 - x.2.2 * y.2.1),
   -4 * (x.2.2 * y.1 - x.1 * y.2.2),
   2 * (x.1 * y.2.1 - x.2.1 * y.1))

private theorem residues_bracket (x y : Order) :
    residues (x*y-y*x) = bracket (residues x) (residues y) := by
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨u,v,w,z⟩
  ext <;> simp [residues, bracket, QuaternionAlgebra.mk_mul_mk] <;> ring

private theorem axis_bracket : ∀ (i : Fin 3) (t : ZMod 7),
    ∃ j k : Fin 3, ∃ r s : ZMod 7, bracket (axis j r) (axis k s) = axis i t := by decide

/-- A group commutator has the bracket as its leading residue. -/
theorem commutator_lift (d e : ℕ) (x : gamma (d+2)) (y : gamma (e+2)) :
    ∃ z : gamma (d+e+4), z.val = x.val*y.val*x.val⁻¹*y.val⁻¹ ∧
      (leading (d+e+3) z).toAdd =
        bracket (leading (d+1) x).toAdd (leading (e+1) y).toAdd := by
  let a := coefficient (d+2) x
  let b := coefficient (e+2) y
  have ha : x.val.val = atDepth (d+2) a := coefficient_spec _ x
  have hb : y.val.val = atDepth (e+2) b := coefficient_spec _ y
  obtain ⟨c,hc,hr⟩ := depth_commutator (d+1) (e+1) a b (ha ▸ x.2.1) (hb ▸ y.2.1)
  rw [show d+1+(e+1)+2 = d+e+4 by omega] at hc
  let g := x.val*y.val*x.val⁻¹*y.val⁻¹
  have hg : (g : Order) = atDepth (d+e+4) c := by
    simp only [g, Units.val_mul, inverse_star _ x.2.1, inverse_star _ y.2.1, ha, hb]
    exact hc
  have hm : norm (g : Order) = 1 := by
    simp only [g, Units.val_mul, norm_mul, inverse_star _ x.2.1, inverse_star _ y.2.1,
      norm_star, x.2.1, y.2.1, one_mul]
  let z : gamma (d+e+4) := ⟨g, hm, c, hg⟩
  have hz : coefficient (d+e+4) z = c :=
    atDepth_inj _ ((coefficient_spec _ z).symm.trans hg)
  refine ⟨z,rfl,?_⟩
  change residues (coefficient (d+e+4) z) = bracket (residues a) (residues b)
  rw [hz,residues_congr hr,residues_bracket]

/-- If the fixed symmetric generating list contains one lift for each basis
multiple at depths two and three, then all higher depths have quadratic-length
words. Each recursively constructed word is in the actual congruence subgroup. -/
theorem axis_word (S : Finset Orderˣ) (hs : ∀ s ∈ S, s⁻¹ ∈ S)
    (base : ∀ d ≤ 1, ∀ (i : Fin 3) (t : ZMod 7), ∃ x : gamma (d+2),
      x.val ∈ S ∧ (leading (d+1) x).toAdd = axis i t) (d : ℕ) (i : Fin 3) (t : ZMod 7) :
    ∃ x : gamma (d+2), HasWord S ((d+1)^2) x.val ∧ (leading (d+1) x).toAdd = axis i t := by
  induction d using Nat.strong_induction_on generalizing i t with
  | h d ih =>
    by_cases hd : d ≤ 1
    · obtain ⟨x,hx,hr⟩ := base d hd i t
      exact ⟨x, (HasWord.single hx).mono (Nat.one_le_pow 2 _ (by omega)), hr⟩
    · let e := (d-2)/2
      let f := (d-1)/2
      have he : e < d := by dsimp [e]; omega
      have hf : f < d := by dsimp [f]; omega
      have hsplit : d = e+f+2 := by dsimp [e,f]; omega
      obtain ⟨j,k,r,s,hbr⟩ := axis_bracket i t
      obtain ⟨x,hx,lx⟩ := ih e he j r
      obtain ⟨y,hy,ly⟩ := ih f hf k s
      obtain ⟨z,hz,lz⟩ := commutator_lift e f x y
      rw [lx,ly,hbr] at lz
      have hb : (e+1)^2 + (f+1)^2 + (e+1)^2 + (f+1)^2 ≤ (e+f+2+1)^2 := by
        have hef : e ≤ f := by dsimp [e,f]; omega
        have hfe : f ≤ e+1 := by dsimp [e,f]; omega
        have hsq := Nat.pow_le_pow_left (Nat.succ_le_succ hef) 2
        have hlarge := Nat.pow_le_pow_left (show 2*(f+1) ≤ e+f+2+1 by omega) 2
        nlinarith
      rw [hsplit]
      refine ⟨z, ?_,lz⟩
      rw [hz]
      exact (((hx.mul hy).mul (hx.inv hs)).mul (hy.inv hs)).mono hb

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverDeckAddress
section
/-!
# Modular addresses for quaternion tiles

A tile in the actual deck quotient is faithfully represented by the four
quaternion coordinates reduced modulo `7^l`. Right multiplication in the
quotient becomes multiplication of these four residues.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- Four quaternion coordinates modulo the level modulus. -/
abbrev Address (l : ℕ) := QuaternionAlgebra (ZMod (7^l)) 2 0 3

/-- Reduction of all four integral coordinates is a ring homomorphism. -/
def reduce (l : ℕ) : Order →+* Address l where
  toFun x := ⟨x.re,x.imI,x.imJ,x.imK⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by
    rcases x with ⟨a,b,c,d⟩
    rcases y with ⟨e,f,g,h⟩
    ext <;> simp [QuaternionAlgebra.mk_mul_mk]
    ring

private theorem reduce_sub_one (l : ℕ) (x : Order) :
    reduce l x = 1 ↔ ∃ y : Order, x = atDepth l y := by
  constructor
  · intro h
    have hn : reduce l (x-1) = 0 := by simp [map_sub,h]
    let v := x-1
    have div (f : Order → ℤ) (h : ((f v : ℤ) : ZMod (7^l)) = 0) : (7:ℤ)^l ∣ f v := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using
        (ZMod.intCast_zmod_eq_zero_iff_dvd (f v) (7^l)).mp h
    obtain ⟨a,ha⟩ := div QuaternionAlgebra.re (congrArg QuaternionAlgebra.re hn)
    obtain ⟨b,hb⟩ := div QuaternionAlgebra.imI (congrArg QuaternionAlgebra.imI hn)
    obtain ⟨c,hc⟩ := div QuaternionAlgebra.imJ (congrArg QuaternionAlgebra.imJ hn)
    obtain ⟨d,hd⟩ := div QuaternionAlgebra.imK (congrArg QuaternionAlgebra.imK hn)
    let y : Order := ⟨a,b,c,d⟩
    have he : v = (7:ℤ)^l • y := QuaternionAlgebra.ext ha hb hc hd
    exact ⟨y, by change x = 1 + (7:ℤ)^l • y; rw [← he]; dsimp [v]; abel⟩
  · rintro ⟨y,rfl⟩
    have hz : (((7:ℤ)^l : ℤ) : ZMod (7^l)) = 0 := by
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simp)
    rw [atDepth, map_add, map_one]
    suffices h : reduce l ((7:ℤ)^l • y) = 0 by rw [h,add_zero]
    ext <;> change (((7:ℤ)^l * _ : ℤ) : ZMod (7^l)) = 0 <;> rw [Int.cast_mul,hz,zero_mul]

/-- Modular multiplication acts on tile addresses, taking a norm-one
quaternion to a unit in the residue ring. -/
def addressHom (l : ℕ) : gamma 1 →* (Address l)ˣ :=
  (Units.map (reduce l).toMonoidHom).comp (gamma 1).subtype

/-- Two words have the same four-residue address precisely when they have
the same endpoint in the deck quotient. -/
theorem addressHom_ker (l : ℕ) :
    (addressHom l).ker = (gamma l).subgroupOf (gamma 1) := by
  ext x
  rw [MonoidHom.mem_ker, Units.ext_iff]
  change reduce l x.val.val = 1 ↔ norm x.val.val = 1 ∧ ∃ y, x.val.val = atDepth l y
  rw [reduce_sub_one, and_iff_right x.2.1]

/-- The faithful representation of each deck group by modular quaternion units. -/
def deckAddress (l : ℕ) : Deck l →* (Address l)ˣ :=
  QuotientGroup.lift _ (addressHom l) (by rw [addressHom_ker])

/-- The four coordinates uniquely determine the tile. -/
theorem deckAddress_injective (l : ℕ) : Function.Injective (deckAddress l) := by
  intro x y h
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective ((gamma l).subgroupOf (gamma 1)) x
  obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective ((gamma l).subgroupOf (gamma 1)) y
  have he := (addressHom l).eq_iff.mp (show addressHom l a = addressHom l b from h)
  rw [addressHom_ker] at he
  apply (QuotientGroup.mk' _).eq_iff.mpr
  rwa [QuotientGroup.ker_mk']

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverDeckRouting
section
/-!
# Routing by tile addresses in the quaternion congruence covers

The symmetric set of generators consists of fixed lifts at depths one, two
and three, together with their inverses. To reach a given tile we correct its
residue one layer at a time. At all depths from two on, three quadratic-length
words, one per imaginary coordinate, suffice. This proves the cubic diameter
bound of Lemma 5.1 in the actual deck group.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- A fixed lift of a first-layer residue in the image of the leading map. -/
noncomputable def liftFirst (r : (leading 0).range) : gamma 1 :=
  ((leading 0).rangeRestrict_surjective r).choose

/-- A fixed lift of a residue at depth two or three. -/
noncomputable def liftBase (d : Fin 2) (r : Layer) : gamma (d.val+2) :=
  (leading_surj d.val (Multiplicative.ofAdd r)).choose

private noncomputable def seeds : Finset Orderˣ := by
  classical
  exact (Finset.univ.image (fun r => (liftFirst r).val)) ∪
    Finset.univ.image (fun p : Fin 2 × Layer => (liftBase p.1 p.2).val)

/-- A symmetric finite subset of the level-one quaternion group, independent
of the depth at which it will be used. -/
noncomputable def routingGenerators : Finset Orderˣ := by
  classical
  exact seeds ∪ seeds.image (·⁻¹)

/-- The routing alphabet is closed under reversing a step. -/
theorem routingGenerators_inv (s : Orderˣ) (hs : s ∈ routingGenerators) :
    s⁻¹ ∈ routingGenerators := by
  classical
  rcases Finset.mem_union.mp hs with h | h
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_union_left _ (by simpa using ht)

/-- Every routing letter acts on all levels of the congruence cover. -/
theorem routingGenerators_mem (s : Orderˣ) (hs : s ∈ routingGenerators) : s ∈ gamma 1 := by
  classical
  have base (t : Orderˣ) (ht : t ∈ seeds) : t ∈ gamma 1 := by
    rcases Finset.mem_union.mp ht with h | h
    · obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp h
      exact (liftFirst r).property
    · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
      exact gamma_le_one (p.1.val+1) (liftBase p.1 p.2).property
  rcases Finset.mem_union.mp hs with h | h
  · exact base _ h
  · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
    exact (gamma 1).inv_mem (base _ ht)

private theorem base_words (d : ℕ) (hd : d ≤ 1) (i : Fin 3) (t : ZMod 7) :
    ∃ x : gamma (d+2), x.val ∈ routingGenerators ∧ (leading (d+1) x).toAdd = axis i t := by
  classical
  let k : Fin 2 := ⟨d, by omega⟩
  let r := axis i t
  refine ⟨liftBase k r, Finset.mem_union_left _ (Finset.mem_union_right _ ?_), ?_⟩
  · exact Finset.mem_image.mpr ⟨(k,r), Finset.mem_univ _, rfl⟩
  · exact congrArg Multiplicative.toAdd (leading_surj d (.ofAdd r)).choose_spec

private theorem correct_first (g : gamma 1) :
    ∃ s : Orderˣ, HasWord routingGenerators 1 s ∧ s⁻¹*g.val ∈ gamma 2 := by
  classical
  let r := (leading 0).rangeRestrict g
  let s := liftFirst r
  have h : leading 0 s = leading 0 g :=
    congrArg Subtype.val ((leading 0).rangeRestrict_surjective r).choose_spec
  have hn := ((leading 0).eq_iff.mp h.symm)
  rw [leading_kernel] at hn
  refine ⟨s.val, HasWord.single (Finset.mem_union_left _ (Finset.mem_union_left _ ?_)), hn⟩
  exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩

private theorem correct_layer (d : ℕ) (g : gamma (d+2)) :
    ∃ x : gamma (d+2), HasWord routingGenerators (3*(d+1)^2) x.val ∧
      x.val⁻¹ * g.val ∈ gamma (d+3) := by
  let r := (leading (d+1) g).toAdd
  obtain ⟨a,ha,la⟩ := axis_word _ routingGenerators_inv base_words d 0 r.1
  obtain ⟨b,hb,lb⟩ := axis_word _ routingGenerators_inv base_words d 1 r.2.1
  obtain ⟨c,hc,lc⟩ := axis_word _ routingGenerators_inv base_words d 2 r.2.2
  refine ⟨a*b*c, ?_, ?_⟩
  · exact ((ha.mul hb).mul hc).mono (by omega)
  · have he : leading (d+1) g = leading (d+1) (a*b*c) := by
      apply Multiplicative.toAdd.injective
      simp only [(leading (d+1)).map_mul]
      change r = ((leading (d+1) a).toAdd + (leading (d+1) b).toAdd) +
        (leading (d+1) c).toAdd
      rw [la,lb,lc]
      simp [axis]
    have h := (leading (d+1)).eq_iff.mp he
    rw [leading_kernel] at h
    exact h

/-- Successive residue corrections produce a word whose product represents the
given element modulo `Γ(d+2)`, of length at most `1 + 3*d^3`. -/
theorem routing_word (d : ℕ) (g : gamma 1) :
    ∃ x : Orderˣ, HasWord routingGenerators (1+3*d^3) x ∧ x⁻¹*g.val ∈ gamma (d+2) := by
  induction d with
  | zero => simpa using correct_first g
  | succ d ih =>
    obtain ⟨x,hx,hr⟩ := ih
    let r : gamma (d+2) := ⟨x⁻¹*g.val,hr⟩
    obtain ⟨y,hy,hs⟩ := correct_layer d r
    have hb : 1 + 3*d^3 + 3*(d+1)^2 ≤ 1 + 3*(d+1)^3 := calc
      _ ≤ 1 + 3*d^3 + 3*(d+1)^2 + (6*d^2+3*d) := Nat.le_add_right ..
      _ = _ := by ring
    refine ⟨x*y.val, (hx.mul hy).mono hb, ?_⟩
    simpa only [mul_inv_rev,mul_assoc] using hs

private theorem lift_word (w : List Orderˣ) (hw : ∀ s ∈ w, s ∈ routingGenerators) :
    ∃ l : List (gamma 1), (∀ s ∈ l, s.val ∈ routingGenerators) ∧
      l.length = w.length ∧ l.prod.val = w.prod := by
  induction w with
  | nil => exact ⟨[], by simp, rfl, rfl⟩
  | cons s w ih =>
    have hs := hw s List.mem_cons_self
    obtain ⟨l,hl,ll,pl⟩ := ih fun t ht => hw _ (List.mem_cons_of_mem s ht)
    refine ⟨(⟨s, routingGenerators_mem s hs⟩ : gamma 1) :: l, ?_, by simp [ll], ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | h
      · exact hs
      · exact hl _ h
    · simp only [List.prod_cons, Subgroup.coe_mul,pl]

/-- Lemma 5.1, the diameter bound in the actual deck quotient. Starting at any
tile, right multiplication by at most `1 + 3*d^3` generators reaches any other
tile at level `d+2`. The same fixed symmetric alphabet serves every level. -/
theorem deck_diameter (d : ℕ) (start target : Deck (d+2)) :
    ∃ w : List (gamma 1), (∀ s ∈ w, s.val ∈ routingGenerators) ∧
      w.length ≤ 1+3*d^3 ∧ start * (w.prod : Deck (d+2)) = target := by
  let Q := QuotientGroup.mk' ((gamma (d+2)).subgroupOf (gamma 1))
  obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective ((gamma (d+2)).subgroupOf (gamma 1))
    (start⁻¹ * target)
  obtain ⟨x,⟨w,hw,lw,rfl⟩,h⟩ := routing_word d g
  obtain ⟨v,hv,lv,pv⟩ := lift_word w hw
  refine ⟨v,hv,lv ▸ lw,?_⟩
  have he : Q g = Q v.prod := by
    apply Q.eq_iff.mpr
    rw [QuotientGroup.ker_mk']
    change v.prod.val⁻¹*g.val ∈ gamma (d+2)
    rwa [pv]
  change start * Q v.prod = target
  rw [← he,hg,mul_inv_cancel_left]

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverDeckEnumeration
section
/-!
# Listing all tile addresses using congruence digits

Lemma 5.1 can be implemented without a visited-address dictionary. Each
first-layer tile has a fixed representative, and each subsequent digit is a
triple modulo seven. Repeated seventh powers of a fixed depth-two table give
all these digits. All multiplications in the listing algorithm take place
modulo the final level.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- Raise to the seventh power once per congruence level. -/
def seventhIterate {M : Type*} [Monoid M] : ℕ → M → M
  | 0, x => x
  | n+1, x => (seventhIterate n x)^7

private theorem map_seventh {M N : Type*} [Monoid M] [Monoid N] (f : M →* N)
    (n : ℕ) (x : M) : f (seventhIterate n x) = seventhIterate n (f x) := by
  induction n <;> simp [seventhIterate, *]

/-- Enumerate the products of a first-layer table and `d` successive digit
tables. Each stage computes the digit powers once and shares them among all
prefixes. -/
def expandDigits {M : Type*} [Monoid M] (first digits : List M) : ℕ → List M
  | 0 => first
  | d+1 =>
    let layer := digits.map (seventhIterate d)
    (expandDigits first digits d).flatMap (fun x => layer.map (x * ·))

private theorem expand_map {M N : Type*} [Monoid M] [Monoid N] (f : M →* N)
    (a b : List M) (d : ℕ) :
    (expandDigits a b d).map f = expandDigits (a.map f) (b.map f) d := by
  induction d with
  | zero => rfl
  | succ d h =>
    simp only [expandDigits, List.map_flatMap, ← h, List.flatMap_map, List.map_map,
      Function.comp_def, map_mul, map_seventh]

/-- The length of the list is the initial count times the radix to the number
of digit levels. -/
theorem expand_length {M : Type*} [Monoid M] (a b : List M) (d : ℕ) :
    (expandDigits a b d).length = a.length * b.length^d := by
  induction d with
  | zero => simp [expandDigits]
  | succ d h =>
    simp only [expandDigits, List.length_flatMap, List.length_map]
    change (List.map (Function.const M b.length) (expandDigits a b d)).sum = _
    rw [List.map_const, List.sum_replicate, h, nsmul_eq_mul, Nat.cast_id, pow_succ, mul_assoc]

/-- The finite table of first-layer representatives, fixed for every instance. -/
noncomputable def firstTable : List Orderˣ := by
  classical
  exact Finset.univ.toList.map (fun r => (liftFirst r).val)

/-- The 343 fixed depth-two lifts used to form higher congruence digits. -/
noncomputable def digitTable : List Orderˣ := by
  classical
  exact Finset.univ.toList.map (fun r => (liftBase 0 r).val)

/-- The initial table has exactly one entry per first-layer tile. -/
theorem first_length : firstTable.length = tileCount 2 := by
  classical
  rw [tileCount,Subgroup.relIndex,← leading_kernel 0,Subgroup.index_ker,Nat.card_eq_fintype_card]
  simp [firstTable]

/-- The branching number of the enumerator is exactly seven cubed. -/
theorem digit_length : digitTable.length = 7^3 := by
  classical
  simp [digitTable,Layer]

private theorem lift_by_power (d : ℕ) (r : Layer) : ∃ x : gamma (d+2),
    x.val = seventhIterate d (liftBase 0 r).val ∧ (leading (d+1) x).toAdd = r := by
  induction d with
  | zero =>
    exact ⟨liftBase 0 r,rfl,congrArg Multiplicative.toAdd (leading_surj 0 (.ofAdd r)).choose_spec⟩
  | succ d ih =>
    obtain ⟨x,hx,hl⟩ := ih
    let a := coefficient (d+2) x
    have ha : x.val.val = atDepth (d+2) a := coefficient_spec _ x
    obtain ⟨b,hb,hr⟩ := depth_seventh (d+1) a
    let y : gamma (d+3) := ⟨x.val^7, by rw [Units.val_pow_eq_pow_val,norm_pow,x.2.1,one_pow],
      b,by rw [Units.val_pow_eq_pow_val,ha,hb]⟩
    have hc : coefficient (d+3) y = b := by
      apply atDepth_inj
      rw [← coefficient_spec]
      change (↑(x.val^7) : Order) = atDepth (d+3) b
      rw [Units.val_pow_eq_pow_val,ha,hb]
    refine ⟨y, by change x.val^7 = _; rw [hx]; rfl, ?_⟩
    change residues (coefficient (d+3) y) = r
    rw [hc,residues_congr hr]
    exact hl

private theorem integral_list_complete (d : ℕ) (g : gamma 1) :
    ∃ x ∈ expandDigits firstTable digitTable d, x⁻¹*g.val ∈ gamma (d+2) := by
  classical
  induction d with
  | zero =>
    let r := (leading 0).rangeRestrict g
    let s := liftFirst r
    have h : leading 0 s = leading 0 g :=
      congrArg Subtype.val ((leading 0).rangeRestrict_surjective r).choose_spec
    have hn := ((leading 0).eq_iff.mp h.symm)
    rw [leading_kernel] at hn
    exact ⟨s.val,List.mem_map.mpr ⟨r,by simp,rfl⟩,hn⟩
  | succ d ih =>
    obtain ⟨x,hx,hr⟩ := ih
    let r : gamma (d+2) := ⟨x⁻¹*g.val,hr⟩
    let v := (leading (d+1) r).toAdd
    obtain ⟨u,hu,hl⟩ := lift_by_power d v
    have he : leading (d+1) r = leading (d+1) u := by
      exact Multiplicative.toAdd.injective hl.symm
    have hn := (leading (d+1)).eq_iff.mp he
    rw [leading_kernel] at hn
    refine ⟨x*u.val, List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨u.val, ?_, rfl⟩⟩, ?_⟩
    · exact List.mem_map.mpr ⟨(liftBase 0 v).val, List.mem_map.mpr ⟨v,by simp,rfl⟩, hu.symm⟩
    · change u.val⁻¹*(x⁻¹*g.val) ∈ gamma (d+3) at hn
      simpa only [mul_inv_rev,mul_assoc] using hn

/-- Reduce an integral quaternion unit to the four coordinates at the given level. -/
def coordinates (l : ℕ) : Orderˣ →* Address l :=
  (reduce l).toMonoidHom.comp (Units.coeHom Order)

/-- The listing algorithm, reducing before any instance-dependent product is
taken. The two finite input tables are absolute constants. -/
noncomputable def listAddresses (d : ℕ) : List (Address (d+2)) :=
  expandDigits (firstTable.map (coordinates (d+2))) (digitTable.map (coordinates (d+2))) d

/-- All actual tile addresses occur in the output list. -/
theorem listAddresses_complete (d : ℕ) (t : Deck (d+2)) :
    ((deckAddress (d+2) t : (Address (d+2))ˣ) : Address (d+2)) ∈ listAddresses d := by
  classical
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective ((gamma (d+2)).subgroupOf (gamma 1)) t
  obtain ⟨x,hx,hr⟩ := integral_list_complete d g
  have hm : x ∈ gamma 1 := by
    have ht := gamma_le_one (d+1) hr
    have hu := (gamma 1).mul_mem g.2 ((gamma 1).inv_mem ht)
    simpa using hu
  let y : gamma 1 := ⟨x,hm⟩
  have he : addressHom (d+2) g = addressHom (d+2) y := by
    apply (addressHom (d+2)).eq_iff.mpr
    rw [addressHom_ker]
    exact hr
  unfold listAddresses
  rw [← expand_map]
  exact List.mem_map.mpr ⟨x,hx,congrArg Units.val he.symm⟩

/-- The output list has exactly one entry per tile. -/
theorem listAddresses_length (d : ℕ) : (listAddresses d).length = tileCount (d+2) := by
  rw [listAddresses,expand_length,List.length_map,List.length_map,first_length,digit_length,
    tileCount_eq d,mul_comm]

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverDeckEnumerationCost
section
/-!
# Operation count for listing quaternion tile addresses

We count the multiplications used by the digit enumeration of Lemma 5.1.
A seventh power takes four products, using the square and cube as shared
values. Quaternion coordinates are residues with at most three bits per level.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- Compute successive seventh powers, recording the four multiplications in
each iteration. -/
def countedSeventh {M : Type*} [Monoid M] : ℕ → M → ℕ × M
  | 0, x => (0,x)
  | d+1, x =>
    let prior := countedSeventh d x
    let y := prior.2
    let square := y*y
    let cube := square*y
    (prior.1+4, (cube*cube)*y)

private theorem countedSeventh_spec {M : Type*} [Monoid M] (d : ℕ) (x : M) :
    countedSeventh d x = (4*d, seventhIterate d x) := by
  induction d with
  | zero => rfl
  | succ d h =>
    rw [countedSeventh,h,seventhIterate]
    refine Prod.ext (by dsimp; omega) ?_
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]

/-- The digit enumeration with an exact multiplication counter. Each prefix
is multiplied by each precomputed digit at the current level. -/
def countedExpansion {M : Type*} [Monoid M] (first digits : List M) : ℕ → ℕ × List M
  | 0 => (0,first)
  | d+1 =>
    let prior := countedExpansion first digits d
    let powers := digits.map (countedSeventh d)
    let layer := powers.map Prod.snd
    let result := prior.2.flatMap (fun x => layer.map (x * ·))
    (prior.1 + (powers.map Prod.fst).sum + result.length, result)

/-- Removing the counters yields precisely the listed products. -/
theorem countedExpansion_values {M : Type*} [Monoid M] (a b : List M) (d : ℕ) :
    (countedExpansion a b d).2 = expandDigits a b d := by
  induction d with
  | zero => rfl
  | succ d h =>
    simp only [countedExpansion, expandDigits, h, List.map_map, Function.comp_def,
      countedSeventh_spec]

private theorem countedExpansion_step {M : Type*} [Monoid M] (a b : List M) (d : ℕ) :
    (countedExpansion a b (d+1)).1 = (countedExpansion a b d).1 +
      b.length*(4*d) + (expandDigits a b (d+1)).length := by
  simp only [countedExpansion, countedExpansion_values, List.map_map, Function.comp_def,
    countedSeventh_spec, expandDigits]
  change _ + (b.map (Function.const M (4*d))).sum + _ = _
  rw [List.map_const,List.sum_replicate,nsmul_eq_mul,Nat.cast_id]

/-- An output-sensitive bound on the number of modular products. The digit
table has 343 entries in the quaternion tower. -/
theorem countedExpansion_le {M : Type*} [Monoid M] (a b : List M)
    (ha : 0 < a.length) (hb : 0 < b.length) (d : ℕ) :
    (countedExpansion a b d).1 ≤ (4*b.length+1)*d^2*(expandDigits a b d).length := by
  induction d with
  | zero => simp [countedExpansion]
  | succ d ih =>
    let k := 4*b.length+1
    let n := (expandDigits a b (d+1)).length
    have hn : 0 < n := by dsimp [n]; rw [expand_length]; positivity
    have hlen : (expandDigits a b d).length ≤ n := by
      dsimp [n]
      rw [expand_length,expand_length,pow_succ,← mul_assoc]
      exact Nat.le_mul_of_pos_right _ hb
    have hcost : b.length*(4*d) ≤ k*d*n := calc
      _ = (4*b.length)*d := by ring
      _ ≤ k*d := Nat.mul_le_mul_right _ (by dsimp [k]; omega)
      _ ≤ _ := Nat.le_mul_of_pos_right _ hn
    have hk : 0 < k := by dsimp [k]; omega
    rw [countedExpansion_step]
    calc
      _ ≤ k*d^2*n + k*d*n + k*n :=
        Nat.add_le_add (Nat.add_le_add (ih.trans (Nat.mul_le_mul_left _ hlen)) hcost)
          (Nat.le_mul_of_pos_left n hk)
      _ = k*(d^2+d+1)*n := by ring
      _ ≤ k*(d+1)^2*n := by gcongr; nlinarith

/-- The concrete listing of all tiles at depth `d+2` with its modular
quaternion multiplication count. -/
noncomputable def countedAddresses (d : ℕ) : ℕ × List (Address (d+2)) :=
  countedExpansion (firstTable.map (coordinates (d+2))) (digitTable.map (coordinates (d+2))) d

/-- The concrete enumerator outputs the complete tile list using at most
`1373 * d²` modular quaternion multiplications per output tile. -/
theorem countedAddresses_spec (d : ℕ) :
    (countedAddresses d).2 = listAddresses d ∧
      (countedAddresses d).1 ≤ 1373*d^2*tileCount (d+2) := by
  refine ⟨countedExpansion_values .., ?_⟩
  have h := countedExpansion_le (firstTable.map (coordinates (d+2)))
    (digitTable.map (coordinates (d+2)))
    (by simpa only [List.length_map,first_length] using tileCount_two_bounds.1)
    (by simp [digit_length]) d
  change _ ≤ _ * d^2 * (listAddresses d).length at h
  simpa only [countedAddresses,List.length_map,digit_length,listAddresses_length,
    show 4*7^3+1 = 1373 by decide] using h

/-- Every modular quaternion coordinate fits into `3*l` bits at level `l`. -/
theorem residue_lt_bit_bound (l : ℕ) (r : ZMod (7^l)) : r.val < 2^(3*l) := by
  have h : (7:ℕ)^l ≤ (2^3)^l := Nat.pow_le_pow_left (by decide) _
  rw [← pow_mul] at h
  exact (ZMod.val_lt r).trans_le h

/-- Every tile occurs once in the list. The proof uses the faithful four-residue
representation, surjectivity onto the actual tiles, and the exact output length. -/
theorem listAddresses_nodup (d : ℕ) : (listAddresses d).Nodup := by
  classical
  have hcard : 0 < Nat.card (Deck (d+2)) := by
    rw [deck_card,tileCount_eq]
    exact Nat.mul_pos (by positivity) tileCount_two_bounds.1
  let := Nat.finite_of_card_ne_zero hcard.ne'
  let := Fintype.ofFinite (Deck (d+2))
  let L := (listAddresses d).toFinset
  let f : Deck (d+2) → L := fun t => ⟨_, List.mem_toFinset.mpr (listAddresses_complete d t)⟩
  have hi : Function.Injective f := fun _ _ h =>
    deckAddress_injective d.succ.succ (Units.ext (congrArg Subtype.val h))
  have he := Fintype.card_le_of_injective f hi
  rw [← Nat.card_eq_fintype_card,deck_card,← listAddresses_length,Fintype.card_coe] at he
  exact List.nodup_iff_le_length_dedup.mpr (by simpa only [L,List.card_toFinset] using he)

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverLorentzMinkowski
section
/-!
# Minkowski reduction for the quaternion tiles

The integral quaternion basis has covolume 24 in row-major matrix coordinates.
Right multiplication by a special linear matrix preserves that covolume.
Minkowski's convex body theorem therefore puts a nonzero integral quaternion
translate inside a single bounded box independently of the translating matrix.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix MeasureTheory MeasureTheory.Measure Set

/-- For every determinant-one matrix a nonzero integral quaternion translates into the cube
of radius three. This is the bounded-set assertion on page 15 of the manuscript. -/
theorem exists_bounded_translate (g : Mat) (hg : g.det = 1) :
    ∃ x : Order, x ≠ 0 ∧ ∀ i j, |(split x*g) i j| ≤ 3 := by
  classical
  let b := Pi.basisFun ℝ (Fin 4)
  let A := (rightMatrix g).toLin'
  let box := Icc (fun _ : Fin 4 => (-3 : ℝ)) (fun _ => 3)
  have hdet : A.det = 24 := by simp [A, LinearMap.det_toLin', det_rightMatrix,hg]
  have hD : volume (ZSpan.fundamentalDomain b) ≤ 1 := by
    calc
      _ ≤ volume (Icc (fun _ : Fin 4 => (0 : ℝ)) (fun _ => 1)) := by
        apply measure_mono
        intro v hv
        have h (i : Fin 4) : 0 ≤ v i ∧ v i < 1 := hv i
        exact ⟨fun i => (h i).1,fun i => (h i).2.le⟩
      _ = 1 := by simp [Real.volume_Icc_pi]
  have hbox : volume box = 1296 := by norm_num [box,Real.volume_Icc_pi,Fin.prod_univ_four]
  have hvol : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (Fin 4 → ℝ) <
      volume (A ⁻¹' box) := by
    rw [Measure.addHaar_preimage_linearMap volume (hdet ▸ by norm_num),hdet,hbox]
    apply lt_of_le_of_lt (mul_le_mul_left hD _)
    rw [← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)]
    norm_num [Module.finrank_pi, ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal]
  have hs : ∀ x ∈ A ⁻¹' box, -x ∈ A ⁻¹' box := by
    intro x hx
    change (fun _ : Fin 4 => (-3:ℝ)) ≤ A x ∧ A x ≤ (fun _ => 3) at hx
    change (fun _ : Fin 4 => (-3:ℝ)) ≤ A (-x) ∧ A (-x) ≤ (fun _ => 3)
    rw [map_neg]
    exact ⟨fun i => neg_le_neg (hx.2 i), fun i => by simpa using neg_le_neg (hx.1 i)⟩
  have hc : Convex ℝ (A ⁻¹' box) := (convex_Icc _ _).linear_preimage A
  have : Countable (Submodule.span ℤ (range b)).toAddSubgroup := by
    change Countable (Submodule.span ℤ (range b))
    infer_instance
  obtain ⟨v,hv,hin⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' b volume) hs hc hvol
  have hz (i : Fin 4) : ∃ z : ℤ, (z : ℝ) = v.val i :=
    ((Pi.basisFun ℝ (Fin 4)).mem_span_iff_repr_mem ℤ _).mp v.property i
  choose f hf using hz
  let x : Order := ⟨f 0,f 1,f 2,f 3⟩
  have he : ![(x.re:ℝ),x.imI,x.imJ,x.imK] = v.val := by
    funext i; fin_cases i <;> exact hf _
  refine ⟨x,?_,?_⟩
  · intro hx
    apply hv
    apply Subtype.ext
    rw [← he,hx]
    funext i; fin_cases i <;> simp
  · have hcoord := rightMatrix_coordinates g x
    rw [he] at hcoord
    change A v.val ∈ box at hin
    change (rightMatrix g).mulVec v.val ∈ box at hin
    rw [hcoord] at hin
    intro i j
    fin_cases i <;> fin_cases j
    · exact abs_le.mpr ⟨hin.1 0,hin.2 0⟩
    · exact abs_le.mpr ⟨hin.1 1,hin.2 1⟩
    · exact abs_le.mpr ⟨hin.1 2,hin.2 2⟩
    · exact abs_le.mpr ⟨hin.1 3,hin.2 3⟩

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverHeckeRotation
section
/-!
# The quaternion rotation in the frame correspondence

The norm-one quaternion `(-5+2k)/7` is a member of a diagonal conjugate of
the real rotation group. Niven's theorem rules out a rational rotation
angle, so any closed subgroup containing it contains the entire circle.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open Matrix Set Filter Real
open scoped Matrix Topology

/-- The real frame group before dividing out its central sign. -/
abbrev SL := SpecialLinearGroup (Fin 2) ℝ

/-- Rotations in the coordinates of the real splitting of the quaternion order. -/
noncomputable def rotation (t : ℝ) : SL :=
  ⟨!![cos t, √3 * sin t; -sin t / √3, cos t], by
    have h : √(3:ℝ) ≠ 0 := by positivity
    simp [det_fin_two]; field_simp; nlinarith [sin_sq_add_cos_sq t]⟩

/-- The elliptic generator of §5.2, given by its angle in the rotation group. -/
noncomputable def elliptic : SL := rotation (arccos (-5/7))

private theorem sqrt_three_sq : (√(3:ℝ))^2 = 3 := sq_sqrt (by norm_num)
private theorem sqrt_two_sq : (√(2:ℝ))^2 = 2 := sq_sqrt (by norm_num)

private theorem sin_angle : sin (arccos (-5/7)) = (2*√2) * √3 / 7 := by
  rw [sin_arccos]
  have h : 0 ≤ ((2*√(2:ℝ)) * √3 / 7) := by positivity
  apply (sq_eq_sq₀ (sqrt_nonneg _) h).mp
  rw [sq_sqrt (by norm_num)]
  ring_nf; rw [sqrt_two_sq, sqrt_three_sq]; norm_num

/-- Seven times the elliptic generator is exactly the integral matrix of `-5+2k`. -/
theorem elliptic_numerator : (7 : ℝ) • (elliptic : Mat) = split ⟨-5,0,0,2⟩ := by
  have h : √(3:ℝ) ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [elliptic, rotation, split, cos_arccos (by norm_num : (-1:ℝ) ≤ -5/7)
      (by norm_num : (-5:ℝ)/7 ≤ 1), sin_angle] <;>
    field_simp
  ring_nf
  exact sqrt_three_sq

/-- Angle addition is matrix multiplication. -/
theorem rotation_add (s t : ℝ) : rotation (s+t) = rotation s * rotation t := by
  have h : √(3:ℝ) ≠ 0 := by positivity
  apply Subtype.ext
  change (rotation (s+t) : Mat) = (rotation s : Mat) * (rotation t : Mat)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, cos_add, sin_add, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

/-- Rotation through a full turn is the identity. -/
theorem rotation_two_pi : rotation (2*π) = 1 := by
  apply Subtype.ext
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotation]

/-- Rotation through zero is the identity. -/
theorem rotation_zero : rotation 0 = 1 := by
  apply Subtype.ext
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotation]

/-- Reversing the angle inverts the rotation. -/
theorem rotation_neg (t : ℝ) : rotation (-t) = (rotation t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← rotation_add, neg_add_cancel, rotation_zero]

/-- The frame rotation depends continuously on its real angle. -/
theorem continuous_rotation : Continuous rotation := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

private theorem irrational_angle : Irrational (arccos (-5/7) / (2*π)) := by
  rintro ⟨q,hq⟩
  have hx : cos (arccos (-5/7)) = -5/7 := cos_arccos (by norm_num) (by norm_num)
  have hy : arccos (-5/7) = ((2*q : ℚ):ℝ) * π := by
    push_cast
    rw [eq_div_iff (by positivity : (2*π:ℝ)≠0)] at hq
    linarith
  have nv := niven ⟨2*q,hy⟩ ⟨-5/7, by simpa using hx⟩
  rw [hx] at nv
  norm_num at nv

/-- Every closed subgroup of the real frame group containing the quaternion contains
all the rotations fixing its center. -/
theorem all_rotation_mem {H : Subgroup SL} (hclosed : IsClosed (H : Set SL))
    (hz : elliptic ∈ H) (t : ℝ) : rotation t ∈ H := by
  let angles : AddSubgroup ℝ :=
    { carrier := rotation ⁻¹' H
      zero_mem' := by change rotation 0 ∈ H; rw [rotation_zero]; exact H.one_mem
      add_mem' := fun {a b} ha hb => by
        change rotation (a+b) ∈ H; rw [rotation_add]; exact H.mul_mem ha hb
      neg_mem' := fun {a} ha => by change rotation (-a) ∈ H; rw [rotation_neg]; exact H.inv_mem ha }
  have hpair : AddSubgroup.closure {arccos (-5/7), 2*π} ≤ angles := by
    apply (AddSubgroup.closure_le _).mpr
    apply Set.pair_subset_iff.mpr
    refine ⟨hz, ?_⟩
    change rotation (2*π) ∈ H
    rw [rotation_two_pi]; exact H.one_mem
  have hd := (dense_addSubgroupClosure_pair_iff.mpr irrational_angle).mono hpair
  have ht := hd t
  change t ∈ closure (rotation ⁻¹' (H : Set SL)) at ht
  rwa [(hclosed.preimage continuous_rotation).closure_eq] at ht

end Cover.Frame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverLorentzCompact
section
/-!
# Compact reduction for the congruence groups

The matrices found by Minkowski have determinants in a fixed finite interval.
For each determinant and congruence residue choose one integral quaternion with
these invariants. Division by this fixed representative gives a norm-one
integral unit at the required level.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set
open scoped Matrix

private theorem norm_bounded {x : Order} {g : Mat} (hg : g.det = 1)
    (h : ∀ i j, |(split x*g) i j| ≤ 3) : |norm x| ≤ 18 := by
  have hmul (a b c d : Fin 2) : |(split x*g) a b * (split x*g) c d| ≤ 9 := by
    rw [abs_mul]
    exact le_trans (mul_le_mul (h a b) (h c d) (abs_nonneg _) (by norm_num)) (by norm_num)
  have habs : |(norm x : ℝ)| ≤ 18 := calc
    _ = |(split x*g).det| := by rw [Matrix.det_mul, hg, mul_one, det_split]
    _ ≤ _ := by
      rw [Matrix.det_fin_two]
      exact (abs_sub _ _).trans (by linarith [hmul 0 0 1 1,hmul 0 1 1 0])
  exact_mod_cast habs

private theorem norm_unit_factor {x₀ x z : Order} (l : ℕ) (h0 : norm x₀ ≠ 0)
    (he : norm x = norm x₀) (hz : x = x₀ + ((7:ℤ)^l * norm x₀) • z) :
    ∃ u : gamma l, x₀ * (u.val : Order) = x := by
  let a := atDepth l (star x₀*z)
  have hstar : x₀*star x₀ = QuaternionAlgebra.coe (norm x₀) := by
    rw [QuaternionAlgebra.mul_star_eq_coe]
    congr 1
    rcases x₀ with ⟨r,i,j,k⟩
    simp only [QuaternionAlgebra.star_mk, QuaternionAlgebra.mk_mul_mk, norm]
    ring
  have hmul : x₀ * a = x := by
    rw [hz]
    simp only [a,atDepth,mul_add,mul_one,mul_smul_comm,← mul_assoc x₀ (star x₀),
      hstar, QuaternionAlgebra.coe_mul_eq_smul, smul_smul]
  have ha : norm a = 1 := by
    have h := congrArg norm hmul
    rw [norm_mul,he] at h
    exact (mul_eq_left₀ h0).1 h
  exact ⟨⟨normUnit a ha, ha, _,rfl⟩,hmul⟩

private def modCoords (m : ℕ) (x : Order) : Fin 4 → ZMod m :=
  fun i => (↑(![x.re, x.imI, x.imJ, x.imK] i) : ZMod m)

private theorem common_factor {l m : ℕ} {x₀ x : Order} (h0 : norm x₀ ≠ 0)
    (he : norm x = norm x₀) (hm : (7:ℤ)^l * norm x₀ ∣ (m:ℤ))
    (hr : modCoords m x₀ = modCoords m x) : ∃ u : gamma l, x₀*(u.val : Order) = x := by
  have h (i : Fin 4) : (m:ℤ) ∣
      (![x.re, x.imI, x.imJ, x.imK] i - ![x₀.re, x₀.imI, x₀.imJ, x₀.imK] i) := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1
    exact congrFun hr i
  obtain ⟨r,hr⟩ := hm.trans (h 0)
  obtain ⟨i,hi⟩ := hm.trans (h 1)
  obtain ⟨j,hj⟩ := hm.trans (h 2)
  obtain ⟨k,hk⟩ := hm.trans (h 3)
  exact norm_unit_factor l h0 he (z := ⟨r,i,j,k⟩) (QuaternionAlgebra.ext
    (by change x.re = x₀.re + (7^l * norm x₀)*r; linarith only [show x.re - x₀.re = _ from hr])
    (by change x.imI = x₀.imI + (7^l * norm x₀)*i; linarith only [show x.imI - x₀.imI = _ from hi])
    (by change x.imJ = x₀.imJ + (7^l * norm x₀)*j; linarith only [show x.imJ - x₀.imJ = _ from hj])
    (by change x.imK = x₀.imK + (7^l * norm x₀)*k; linarith only [show x.imK - x₀.imK = _ from hk]))

/-- A single compact set meets every left orbit of the represented level group in `SL₂(ℝ)`. -/
theorem exists_compact_representatives (l : ℕ) :
    ∃ K : Set (Matrix.SpecialLinearGroup (Fin 2) ℝ), IsCompact K ∧
      ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℝ, ∃ u : gamma l, gammaSL l u * g ∈ K := by
  classical
  let m := 7^l * Nat.factorial 18
  have hm : m ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.factorial_pos _))
  have : NeZero m := ⟨hm⟩
  let Good := {x : Order // x ≠ 0 ∧ |norm x| ≤ 18}
  let key (x : Good) : Icc (-18:ℤ) 18 × (Fin 4 → ZMod m) :=
    (⟨norm x.val, abs_le.mp x.2.2⟩, modCoords m x.val)
  let rep (t : range key) := t.2.choose
  have hrep (t : range key) : key (rep t) = t.val := t.2.choose_spec
  let box : Set Mat := Set.pi univ (fun _ => Set.pi univ (fun _ => Icc (-3:ℝ) 3))
  have hc : IsCompact box := isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))
  let S : Set Mat := ⋃ t : range key, (fun y : Mat => (split (rep t).val)⁻¹ * y) '' box
  have hS : IsCompact S := isCompact_iUnion (fun t => hc.image (by fun_prop :
    Continuous fun y : Mat => (split (rep t).val)⁻¹ * y))
  refine ⟨Subtype.val ⁻¹' S, Matrix.SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage hS,?_⟩
  intro g
  obtain ⟨x,hx,hb⟩ := exists_bounded_translate g.val g.property
  let w : Good := ⟨x,hx,norm_bounded g.property hb⟩
  let t : range key := ⟨key w,w,rfl⟩
  let x₀ := (rep t).val
  have hnorm : norm x₀ = norm x := congrArg (fun t => t.1.val) (hrep t)
  have hr : modCoords m x₀ = modCoords m x := congrArg Prod.snd (hrep t)
  have hn : norm x₀ ≠ 0 := fun h => (rep t).2.1 (eq_zero_of_norm_eq_zero _ h)
  have hdvd : norm x₀ ∣ (Nat.factorial 18 : ℤ) := by
    apply Int.dvd_natCast.mpr
    have ha : (norm x₀).natAbs ≤ 18 := by
      have hh : ((norm x₀).natAbs : ℤ) ≤ 18 := by simpa only [Int.natCast_natAbs] using (rep t).2.2
      exact_mod_cast hh
    exact Nat.dvd_factorial (Int.natAbs_pos.mpr hn) ha
  obtain ⟨u,hu⟩ := common_factor hn hnorm.symm (m := m) (l := l)
    (by simpa only [m,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      mul_dvd_mul_left ((7:ℤ)^l) hdvd) hr
  refine ⟨u, mem_iUnion.mpr ⟨t, split x * g.val, ?_, ?_⟩⟩
  · exact fun i _ j _ => abs_le.mp (hb i j)
  · have hu' := congrArg split hu
    rw [map_mul] at hu'
    change (split x₀)⁻¹ * (split x * g.val) = split u.val.val * g.val
    rw [← hu',← mul_assoc,← mul_assoc,Matrix.nonsing_inv_mul,one_mul]
    rw [det_split,isUnit_iff_ne_zero]
    exact_mod_cast hn

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedWriterEligibilityTerm
section
/-! # Applying the eligibility test to the actual writer observation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term Tactic

/-- Pair the observed range proof with the forward direction of the
eligibility equivalence, applied to the native capacity observation.
Its two middle propositions are checked by the kernel on the issued data. -/
private def fromRegisteredEligibility (guard eligible : Expr) : MetaM Expr := do
  let some tests ← whnfUntil (← inferType guard) ``And
    | throwError "expected the returned native range and capacity proofs"
  let some equivalence ← whnfUntil (← inferType eligible) ``Iff
    | throwError "expected the original declaration's eligibility equivalence"
  let sides := equivalence.getAppArgs
  let accepted := mkAppN (Lean.mkConst ``Iff.mp) #[sides[0]!, sides[1]!, eligible, .proj ``And 1 guard]
  return mkAppN (Lean.mkConst ``And.intro) #[tests.getAppArgs[0]!, sides[1]!, .proj ``And 0 guard, accepted]

/-- Apply the checked original eligibility test to the actual writer's
range and capacity observations. -/
elab "registeredEligibility% " guard:term:max eligible:term:max : term => do
  fromRegisteredEligibility (← Term.elabTerm guard none) (← Term.elabTerm eligible none)

/-- Finish the original range and eligibility goal with the proof carried by
the returned writer. -/
elab "close_registered_eligibility " guard:term:max eligible:term:max : tactic => withMainContext do
  let result ← fromRegisteredEligibility (← Term.elabTerm guard none) (← Term.elabTerm eligible none)
  (← getMainGoal).assign result
  replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI
end
