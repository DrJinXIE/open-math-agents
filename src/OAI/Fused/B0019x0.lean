-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib.Algebra.Ring.Basic
import Mathlib.Basic.Countable.Basic
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Order.Module.Rat
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Geometry.Convex.Cone.Pointed

-- SOURCE OAI.Computability.VPVNP.SpectralLocalizationRing
section
/-!
# Additive group completion for the spectral localization

We pass from a commutative semiring to a ring by forming formal differences.
Multiplication extends by additivity in each variable, even when addition in
the original semiring is noncancellative.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

noncomputable section

/-- The additive Grothendieck group of a semiring, equipped below with the induced ring structure. -/
def G (S : Type*) [CommSemiring S] := Algebra.GrothendieckAddGroup S
deriving AddCommGroup

variable {S : Type*} [CommSemiring S]

private abbrev incl : S →+ G S := Algebra.GrothendieckAddGroup.of

private theorem exists_sub_incl (z : G S) : ∃ a b : S, z = incl a - incl b := by
  obtain ⟨⟨a, b⟩, h⟩ := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid S)).surj z
  exact ⟨a, b, eq_sub_iff_add_eq.mpr h⟩

private def lift {A : Type*} [AddCommGroup A] (f : S →+ A) : G S →+ A :=
  Algebra.GrothendieckAddGroup.lift f

private theorem lift_incl {A : Type*} [AddCommGroup A] (f : S →+ A) (x : S) :
    lift f (incl x) = f x :=
  DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply f) x

private def product : G S →+ G S →+ G S :=
  lift (lift ((AddMonoidHom.mul : S →+ S →+ S).compr₂ incl)).flip

private theorem product_incl (a b : S) : product (incl a) (incl b) = incl (a * b) := by
  unfold product
  rw [lift_incl]
  change lift ((AddMonoidHom.mul : S →+ S →+ S).compr₂ incl) (incl b) a = _
  rw [lift_incl]
  exact congrArg incl (mul_comm b a)

instance : CommRing (G S) where
  __ := (inferInstance : AddCommGroup (G S))
  mul := fun a b => product a b
  one := incl 1
  zero_mul a := DFunLike.congr_fun (map_zero product) a
  mul_zero a := map_zero (product a)
  left_distrib a b c := map_add (product a) b c
  right_distrib a b c := DFunLike.congr_fun (map_add product a b) c
  one_mul x := by
    change product (incl (1 : S)) x = x
    obtain ⟨a, b, rfl⟩ := exists_sub_incl x
    simp only [map_sub, product_incl, one_mul]
  mul_one x := by
    change product x (incl (1 : S)) = x
    obtain ⟨a, b, rfl⟩ := exists_sub_incl x
    simp only [map_sub, AddMonoidHom.sub_apply, product_incl, mul_one]
  mul_comm x y := by
    change product x y = product y x
    obtain ⟨a, b, rfl⟩ := exists_sub_incl x
    obtain ⟨c, d, rfl⟩ := exists_sub_incl y
    simp only [map_sub, AddMonoidHom.sub_apply, product_incl, mul_comm a, mul_comm b]
    abel
  mul_assoc x y z := by
    change product (product x y) z = product x (product y z)
    obtain ⟨a, b, rfl⟩ := exists_sub_incl x
    obtain ⟨c, d, rfl⟩ := exists_sub_incl y
    obtain ⟨e, f, rfl⟩ := exists_sub_incl z
    simp only [map_sub, AddMonoidHom.sub_apply, product_incl, mul_assoc]

/-- The canonical semiring homomorphism to the ring of differences. -/
def toG : S →+* G S where
  __ := incl
  map_one' := rfl
  map_mul' a b := (product_incl a b).symm

/-- Two generators agree exactly when adding a common semiring element makes them equal. -/
theorem toG_eq_iff (a b : S) : toG a = toG b ↔ ∃ w : S, a + w = b + w := by
  change AddLocalization.addMonoidOf ⊤ a = AddLocalization.addMonoidOf ⊤ b ↔ _
  rw [AddSubmonoid.LocalizationMap.eq_iff_exists]
  simp [add_comm a, add_comm b]

/-- Every element of the completion is a difference of two generators. -/
theorem exists_sub (z : G S) : ∃ a b : S, z = toG a - toG b := exists_sub_incl z

instance [Countable S] : Countable (G S) := by
  apply Function.Surjective.countable (f := fun p : S × S => toG p.1 - toG p.2)
  intro z
  obtain ⟨a, b, h⟩ := exists_sub z
  exact ⟨(a, b), h.symm⟩

end

end Spectral

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SpectralSeparation
section
/-!
# Separation by a rational-linear state

Appendix A.1 of *VP and VNP differ over every field* works with a rational cone
in the localized tensor algebra. For a vector `z` outside the cone, adjoining
`-z` preserves exclusion of the negative order unit. A positive extension from
the rational order-unit line to the whole space then has value at most zero at `z`.

The scalar coefficients of the linear maps are rational. Their values lie in
`ℝ`, where the supremum needed to choose a value in a new direction exists.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

open Set Submodule

variable {E : Type*} [AddCommGroup E] [Module ℚ E]

/-- Extend a positive rational-linear functional in one new direction. -/
theorem rational_extension_step (s : PointedCone ℚ E) (f : E →ₗ.[ℚ] ℝ)
    (nonneg : ∀ x : f.domain, (x : E) ∈ s → 0 ≤ f x)
    (dense : ∀ y, ∃ x : f.domain, (x : E) + y ∈ s) (hdom : f.domain ≠ ⊤) :
    ∃ g, f < g ∧ ∀ x : g.domain, (x : E) ∈ s → 0 ≤ g x := by
  obtain ⟨y, _, hy⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hdom)
  let lows : Set ℝ := {u | ∃ a : f.domain, (a : E) + y ∈ s ∧ u = -f a}
  have compat (a b : f.domain) (ha : (a : E) + y ∈ s) (hb : (b : E) - y ∈ s) :
      -f a ≤ f b := by
    have hab : ((a + b : f.domain) : E) ∈ s := by
      have h := s.add_mem ha hb
      rw [sub_eq_add_neg, add_add_add_comm, add_neg_cancel, add_zero] at h
      exact h
    exact neg_le_iff_add_nonneg.mpr (by simpa only [f.map_add, add_comm] using nonneg _ hab)
  have upper (b : f.domain) (hb : (b : E) - y ∈ s) : f b ∈ upperBounds lows := by
    rintro _ ⟨a, ha, rfl⟩
    exact compat a b ha hb
  obtain ⟨b, hb⟩ := dense (-y)
  have bound : BddAbove lows := ⟨f b, upper b (by simpa only [sub_eq_add_neg] using hb)⟩
  obtain ⟨a, ha⟩ := dense y
  have inhabited : lows.Nonempty := ⟨-f a, a, ha, rfl⟩
  let c := sSup lows
  have lower_value (x : f.domain) (hx : (x : E) + y ∈ s) : 0 ≤ f x + c :=
    neg_le_iff_add_nonneg'.mp (le_csSup bound ⟨x, hx, rfl⟩)
  have upper_value (x : f.domain) (hx : (x : E) - y ∈ s) : 0 ≤ f x - c :=
    sub_nonneg.mpr (csSup_le inhabited (upper x hx))
  refine ⟨f.supSpanSingleton y c hy, lt_of_le_of_ne (f.left_le_sup _ _) ?_, ?_⟩
  · intro heq
    apply hy
    rw [heq, LinearPMap.domain_supSpanSingleton]
    exact mem_sup_right (mem_span_singleton_self _)
  · rintro ⟨z, hz⟩ hcone
    obtain ⟨x, hx, z', hz', rfl⟩ := mem_sup.mp hz
    obtain ⟨r, rfl⟩ := mem_span_singleton.mp hz'
    change x + r • y ∈ s at hcone
    rw [LinearPMap.supSpanSingleton_apply_mk _ _ _ _ _ hx, RingHom.id_apply]
    let u : f.domain := ⟨x, hx⟩
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · let t := -r
      have ht : 0 < t := neg_pos.mpr hr
      have ht' : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
      have hnorm : ((t⁻¹ • u : f.domain) : E) - y ∈ s := by
        apply (s.smul_mem_iff ht).mp
        simpa only [Submodule.coe_smul, smul_sub, smul_smul, ht', one_smul, t, neg_smul,
          sub_neg_eq_add] using hcone
      have hval := smul_nonneg ht.le (upper_value (t⁻¹ • u) hnorm)
      simpa only [smul_sub, f.map_smul, RingHom.id_apply, smul_smul, ht', one_smul, t, neg_smul,
        sub_neg_eq_add] using hval
    · simpa only [zero_smul, add_zero] using
        (nonneg u (by simpa only [zero_smul, add_zero] using hcone))
    · have hr' : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
      have hnorm : ((r⁻¹ • u : f.domain) : E) + y ∈ s := by
        apply (s.smul_mem_iff hr).mp
        simpa only [Submodule.coe_smul, smul_add, smul_smul, hr', one_smul] using hcone
      have hval := smul_nonneg hr.le (lower_value (r⁻¹ • u) hnorm)
      simpa only [smul_add, f.map_smul, RingHom.id_apply, smul_smul, hr', one_smul] using hval

/-- An increasing chain of positive partial functionals is positive on the union
of its domains. -/
private theorem chain_positive (P : PointedCone ℚ E) (c : Set (E →ₗ.[ℚ] ℝ))
    (hne : c.Nonempty) (hc : DirectedOn (· ≤ ·) c)
    (hpos : ∀ p ∈ c, ∀ x : p.domain, (x : E) ∈ P → 0 ≤ p x) :
    ∀ x : (LinearPMap.sSup c hc).domain, (x : E) ∈ P → 0 ≤ LinearPMap.sSup c hc x := by
  rintro ⟨x, hx⟩ hPx
  obtain ⟨p, hpc, hpx⟩ := (LinearPMap.mem_domain_sSup_iff hne hc).mp hx
  rw [LinearPMap.sSup_apply hc hpc ⟨x, hpx⟩]
  exact hpos p hpc ⟨x, hpx⟩ hPx

/-- A real-valued positive functional on a rational subspace extends whenever
the subspace contains a translate of every vector into the cone. -/
theorem rational_riesz_extension (P : PointedCone ℚ E) (p : E →ₗ.[ℚ] ℝ)
    (hp : ∀ x : p.domain, (x : E) ∈ P → 0 ≤ p x)
    (hdense : ∀ y : E, ∃ x : p.domain, (x : E) + y ∈ P) :
    ∃ f : E →ₗ[ℚ] ℝ, (∀ x : p.domain, f x = p x) ∧ ∀ x ∈ P, 0 ≤ f x := by
  let positive := {q : E →ₗ.[ℚ] ℝ | ∀ x : q.domain, (x : E) ∈ P → 0 ≤ q x}
  have hub : ∀ c ⊆ positive, IsChain (· ≤ ·) c → ∀ q ∈ c,
      ∃ b ∈ positive, ∀ r ∈ c, r ≤ b := by
    intro c hsub hchain q hqc
    refine ⟨LinearPMap.sSup c hchain.directedOn, ?_, fun _ hr => LinearPMap.le_sSup _ hr⟩
    exact chain_positive P c ⟨q, hqc⟩ hchain.directedOn fun _ hr => hsub hr
  obtain ⟨q, hpq, hq, hmax⟩ := zorn_le_nonempty₀ positive hub p hp
  have htop : q.domain = ⊤ := by
    by_contra hproper
    have hcofinal (y : E) : ∃ x : q.domain, (x : E) + y ∈ P := by
      obtain ⟨x, hx⟩ := hdense y
      exact ⟨⟨x, hpq.1 x.property⟩, hx⟩
    obtain ⟨r, hqr, hr⟩ := rational_extension_step P q hq hcofinal hproper
    exact hqr.not_ge (hmax hr hqr.le)
  let inc : E →ₗ[ℚ] q.domain := LinearMap.id.codRestrict q.domain (fun x => htop ▸ trivial)
  refine ⟨q.toFun.comp inc, ?_, ?_⟩
  · intro x
    exact (hpq.2 (y := inc (x : E)) rfl).symm
  · intro x hx
    exact hq (inc x) hx

/-- The cone obtained by adjoining the ray generated by `-z` to `P`. -/
def augmentCone (P : PointedCone ℚ E) (z : E) : PointedCone ℚ E :=
  P ⊔ PointedCone.hull ℚ {-z}

theorem le_augmentCone (P : PointedCone ℚ E) (z : E) : P ≤ augmentCone P z :=
  le_sup_left

theorem neg_mem_augmentCone (P : PointedCone ℚ E) (z : E) : -z ∈ augmentCone P z :=
  (show PointedCone.hull ℚ {-z} ≤ augmentCone P z from le_sup_right)
    (PointedCone.subset_hull (Set.mem_singleton (-z)))

theorem mem_augmentCone_iff {P : PointedCone ℚ E} {z x : E} :
    x ∈ augmentCone P z ↔ ∃ p ∈ P, ∃ r : ℚ, 0 ≤ r ∧ p - r • z = x := by
  rw [augmentCone, Submodule.mem_sup]
  constructor
  · rintro ⟨p, hp, y, hy, h⟩
    obtain ⟨r, hr, rfl⟩ := PointedCone.mem_hull_singleton.mp hy
    exact ⟨p, hp, r, hr, by simpa [sub_eq_add_neg] using h⟩
  · rintro ⟨p, hp, r, hr, rfl⟩
    exact ⟨p, hp, r • (-z), PointedCone.mem_hull_singleton.mpr ⟨r, hr, rfl⟩,
      by simp [sub_eq_add_neg]⟩

/-- If `z` lies outside the cone, adjoining `-z` still excludes the negative order unit. -/
theorem neg_notMem_augmentCone {P : PointedCone ℚ E} {e z : E}
    (he : e ∈ P) (hne : -e ∉ P) (hz : z ∉ P) : -e ∉ augmentCone P z := by
  intro h
  obtain ⟨p, hp, r, hr, hrepr⟩ := mem_augmentCone_iff.mp h
  rcases eq_or_lt_of_le hr with hzero | hpos
  · subst r
    simp only [zero_smul, sub_zero] at hrepr
    exact hne (hrepr ▸ hp)
  · have hrz : r • z = p + e := by
      rw [sub_eq_iff_eq_add] at hrepr
      rw [hrepr]
      simp [add_comm]
    apply hz
    apply (PointedCone.smul_mem_iff P hpos).mp
    exact hrz ▸ P.add_mem hp he

/-- The functional on the order-unit line sends a rational multiple of the unit
to its coefficient. Cone positivity and the order-unit property make this line
a suitable initial domain for positive extension. -/
theorem exists_orderUnitLine (P : PointedCone ℚ E) (e : E)
    (hne : -e ∉ P) (horder : ∀ y : E, ∃ n : ℕ, n • e + y ∈ P) :
    ∃ f : E →ₗ.[ℚ] ℝ, ∃ he : e ∈ f.domain,
      f ⟨e, he⟩ = 1 ∧
      (∀ x : f.domain, (x : E) ∈ P → 0 ≤ f x) ∧
      ∀ y : E, ∃ x : f.domain, (x : E) + y ∈ P := by
  have h0 : e ≠ 0 := by
    rintro rfl
    exact hne (by simpa only [neg_zero] using P.zero_mem)
  let f : E →ₗ.[ℚ] ℝ := LinearPMap.mkSpanSingleton e 1 h0
  have he : e ∈ f.domain := Submodule.mem_span_singleton_self e
  refine ⟨f, he, LinearPMap.mkSpanSingleton_apply ℚ ℚ h0 1, ?_, ?_⟩
  · rintro ⟨x, hx⟩ hP
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have hr : 0 ≤ r := by
      by_contra! hneg
      apply hne
      have hsc : 0 ≤ -r⁻¹ := neg_nonneg.mpr (inv_nonpos.mpr hneg.le)
      have hs := P.smul_mem hsc hP
      simpa [smul_smul, neg_mul, inv_mul_cancel₀ hneg.ne] using hs
    change 0 ≤ LinearPMap.mkSpanSingleton' e (1 : ℝ) _ ⟨r • e, hx⟩
    rw [LinearPMap.mkSpanSingleton'_apply, RingHom.id_apply, Rat.smul_def, mul_one]
    exact_mod_cast hr
  · intro y
    obtain ⟨n, hn⟩ := horder y
    exact ⟨⟨n • e, f.domain.nsmul_mem he n⟩, hn⟩

/-- A vector outside the rational order-unit cone admits a normalized
nonnegative functional whose value on the vector is at most zero. -/
theorem separate_order_unit (P : PointedCone ℚ E) (e z : E) (he : e ∈ P)
    (hneg : -e ∉ P) (horder : ∀ x : E, ∃ n : ℕ, n • e + x ∈ P) (hz : z ∉ P) :
    ∃ f : E →ₗ[ℚ] ℝ, f e = 1 ∧ (∀ x ∈ P, 0 ≤ f x) ∧ f z ≤ 0 := by
  let Q := augmentCone P z
  have hQneg : -e ∉ Q := neg_notMem_augmentCone he hneg hz
  have hQorder (x : E) : ∃ n : ℕ, n • e + x ∈ Q := by
    obtain ⟨n, hn⟩ := horder x
    exact ⟨n, le_augmentCone P z hn⟩
  obtain ⟨p, hep, hpone, hppos, hpdense⟩ := exists_orderUnitLine Q e hQneg hQorder
  obtain ⟨f, hfp, hfpos⟩ := rational_riesz_extension Q p hppos hpdense
  have hfe : f e = 1 := (hfp ⟨e, hep⟩).trans hpone
  refine ⟨f, hfe, fun x hx => hfpos x (le_augmentCone P z hx), ?_⟩
  simpa only [map_neg, neg_nonneg] using hfpos (-z) (neg_mem_augmentCone P z)

end Spectral

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SpectralStates
section
/-! # Extreme positive states in spectral comparison

In Appendix A.1 the localization has an order unit. Its rational-linear
positive functionals normalized at the unit form a compact subset of the
space of real-valued functions, with the topology of pointwise convergence.
An extreme such functional is multiplicative on the tensor generators.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

open Set

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Real-valued rational-linear functionals normalized to one at the unit and nonnegative on
the specified cone. -/
def states (P : PointedCone ℚ A) : Set (A → ℝ) :=
  {f | f 1 = 1 ∧ (∀ x y, f (x + y) = f x + f y) ∧
    (∀ (r : ℚ) x, f (r • x) = r • f x) ∧ ∀ x ∈ P, 0 ≤ f x}

/-- The rational-linear map underlying a normalized positive state on the cone. -/
def stateLinearMap {P : PointedCone ℚ A} {f : A → ℝ} (hf : f ∈ states P) : A →ₗ[ℚ] ℝ where
  toFun := f
  map_add' := hf.2.1
  map_smul' := hf.2.2.1

theorem states_isClosed (P : PointedCone ℚ A) : IsClosed (states P) := by
  unfold states
  simp only [ofPred_and, ofPred_forall]
  refine (isClosed_eq (continuous_apply 1) continuous_const).inter ?_
  refine (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq
    (continuous_apply (x + y)) (by fun_prop)).inter ?_
  refine (isClosed_iInter fun (r : ℚ) => isClosed_iInter fun (x : A) =>
    isClosed_eq (continuous_apply (r • x)) (by fun_prop)).inter ?_
  exact isClosed_iInter fun (x : A) => isClosed_iInter fun (_ : x ∈ P) =>
    isClosed_le continuous_const (continuous_apply x)

theorem states_isCompact (P : PointedCone ℚ A)
    (orderUnit : ∀ x : A, ∃ n : ℕ, n • (1 : A) + x ∈ P) : IsCompact (states P) := by
  choose bound hb using orderUnit
  refine (isCompact_univ_pi fun (x : A) =>
    isCompact_Icc (a := -(bound x : ℝ)) (b := (bound (-x) : ℝ))).of_isClosed_subset
    (states_isClosed P) ?_
  intro f hf x _
  let L := stateLinearMap hf
  have h1 : L 1 = 1 := hf.1
  have hpos (a : A) : 0 ≤ L (bound a • (1 : A) + a) := hf.2.2.2 _ (hb a)
  have hlo := hpos x
  have hhi := hpos (-x)
  simp only [map_add, map_neg] at hlo hhi
  rw [map_nsmul L, h1, nsmul_eq_mul, mul_one] at hlo hhi
  change -(bound x : ℝ) ≤ L x ∧ L x ≤ bound (-x)
  constructor <;> linarith

/-- A minimizing face contains a state extreme in the original set. -/
theorem exists_extreme_state_le (P : PointedCone ℚ A)
    (orderUnit : ∀ x : A, ∃ n : ℕ, n • (1 : A) + x ∈ P)
    (z : A) {f₀ : A → ℝ} (hf₀ : f₀ ∈ states P) :
    ∃ f ∈ (states P).extremePoints ℝ, f z ≤ f₀ z := by
  let s := states P
  let face := {f ∈ s | ∀ g ∈ s, -g z ≤ -f z}
  have exposed : IsExposed ℝ s face := fun _ => ⟨-ContinuousLinearMap.proj z, rfl⟩
  have comp := states_isCompact P orderUnit
  obtain ⟨g, hg, hmax⟩ := comp.exists_isMaxOn ⟨f₀, hf₀⟩ (continuous_apply z).neg.continuousOn
  obtain ⟨f, h⟩ := (exposed.isCompact comp).extremePoints_nonempty ⟨g, hg, hmax⟩
  exact ⟨f, exposed.isExtreme.extremePoints_subset_extremePoints h,
    neg_le_neg_iff.mp (h.1.2 _ hf₀)⟩

private theorem reweighted_state {P : PointedCone ℚ A} {f : A → ℝ} (hf : f ∈ states P)
    (u : A) (hu : 0 < f u) (hstable : ∀ x ∈ P, u * x ∈ P) :
    (fun x => f (u * x) / f u) ∈ states P := by
  refine ⟨by simp [hu.ne'], fun x y => ?_, fun r x => ?_, fun x hx => ?_⟩
  · dsimp only
    rw [mul_add, hf.2.1, add_div]
  · dsimp only
    rw [mul_smul_comm, hf.2.2.1]
    simp [Rat.smul_def, mul_div_assoc]
  · exact div_nonneg (hf.2.2.2 _ (hstable x hx)) hu.le

/-- Splitting the unit into two positive multipliers makes both reweighted
states coincide with an extreme state. This is the multiplicativity step of A.1. -/
theorem extreme_state_mul_of_split {P : PointedCone ℚ A} {f : A → ℝ}
    (he : f ∈ (states P).extremePoints ℝ) {u v : A} (huv : u + v = 1)
    (hu : 0 < f u) (hv : 0 < f v)
    (su : ∀ x ∈ P, u * x ∈ P) (sv : ∀ x ∈ P, v * x ∈ P) :
    (∀ x, f (u*x) = f u * f x) ∧ ∀ x, f (v*x) = f v * f x := by
  let g := fun x => f (u*x) / f u
  let h := fun x => f (v*x) / f v
  have hf := he.1
  have hg : g ∈ states P := reweighted_state hf u hu su
  have hh : h ∈ states P := reweighted_state hf v hv sv
  have hseg : f ∈ openSegment ℝ g h := by
    refine ⟨f u, f v, hu, hv, by rw [← hf.2.1, huv, hf.1], ?_⟩
    funext x
    change f u * (f (u*x) / f u) + f v * (f (v*x) / f v) = f x
    rw [mul_div_cancel₀ _ hu.ne', mul_div_cancel₀ _ hv.ne', ← hf.2.1, ← add_mul, huv, one_mul]
  have fg := (mem_extremePoints_iff_left.mp he).2 _ hg _ hh hseg
  have fh := (mem_extremePoints_iff_left.mp he).2 _ hh _ hg ((openSegment_symm ℝ g h) ▸ hseg)
  constructor
  · intro x
    have hx : f (u*x) / f u = f x := congrFun fg x
    exact (div_eq_iff hu.ne').mp hx |>.trans (mul_comm _ _)
  · intro x
    have hx : f (v*x) / f v = f x := congrFun fh x
    exact (div_eq_iff hv.ne').mp hx |>.trans (mul_comm _ _)

/-- If `v*s=u`, the split proves multiplicativity on the original element `s`. -/
theorem extreme_state_mul_generator {P : PointedCone ℚ A} {f : A → ℝ}
    (he : f ∈ (states P).extremePoints ℝ) {s u v : A} (huv : u+v=1) (hs : v*s=u)
    (hu : 0 < f u) (hv : 0 < f v)
    (su : ∀ x ∈ P, u*x ∈ P) (sv : ∀ x ∈ P, v*x ∈ P) (x : A) :
    f (s*x) = f s * f x := by
  obtain ⟨hmulu, hmulv⟩ := extreme_state_mul_of_split he huv hu hv su sv
  apply mul_left_cancel₀ hv.ne'
  rw [← hmulv, ← mul_assoc v s x, hs, hmulu, ← mul_assoc, ← hmulv, hs]

end Spectral

end VPVNP
end Computability
end OAI
end
