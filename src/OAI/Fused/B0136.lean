-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0103x4
import OAI.Fused.B0084x4
import OAI.Computability.BorderVNP.CoverFrameTangentAngle
import OAI.Fused.B0102x1
import OAI.Computability.BorderVNP.ResidueChartFormula
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import OAI.Computability.BorderVNP.ResidueApproximationPlace
import OAI.Fused.B0016
import OAI.Fused.B0084x2
import OAI.Fused.B0107x0
import OAI.Fused.B0107x1

-- SOURCE OAI.Computability.BorderVNP.ShortenEpochSegments
section
/-!
# Oriented midpoint segments in the product host

Normalize each factor speed by the full product distance. The resulting
tangent vector has norm one by the product metric formula and yields both
original endpoints at times `±dist/2`. Factors of speed zero need no angular
choice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Finset

variable {I : Type*} [Fintype I]

/-- A factor with scalar speed follows its unit direction at exactly that speed,
including when the speed is zero. -/
theorem factor_speed (u : ℂ) (hu : ‖u‖ = 1) {m : ℝ} (hm : 0 ≤ m) (t : ℝ) :
    tangentLine (unitDirection (m • u)) (t * ‖m • u‖) = tangentLine u (t*m) := by
  have hn : ‖m • u‖ = m := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hm,hu,mul_one]
  rw [hn]
  rcases eq_or_lt_of_le hm with h | h
  · simp [← h, tangentLine]
  · have hne : m • u ≠ 0 := norm_pos_iff.mp (by rw [hn]; exact h)
    rw [unitDirection, ite_eq_right hne, hn, smul_smul, inv_mul_cancel₀ h.ne',one_smul]

/-- Every positive-length product segment admits exactly the oriented
midpoint presentation used by the motion and matching steps. -/
theorem exists_product_midpoint_line (a b : HyperbolicHost I) (hab : a ≠ b) :
    ∃ (c : HyperbolicHost I) (v : PiLp 2 fun _ : I => ℂ), ‖v‖ = 1 ∧
      shiftTo c (productLine v (-(dist a b / 2))) = a ∧
      shiftTo c (productLine v (dist a b / 2)) = b := by
  let R := dist a b
  have hR : 0 < R := dist_pos.mpr hab
  let d (i : I) := dist (a i) (b i)
  have hd (i : I) : 0 ≤ d i := dist_nonneg
  let speed (i : I) := d i / R
  have hs (i : I) : 0 ≤ speed i := div_nonneg (hd _) hR.le
  choose c u hu ha hb using (fun i => exists_factor_midpoint_line (a i) (b i))
  let v : PiLp 2 (fun _ : I => ℂ) := WithLp.toLp 2 fun i => speed i • u i
  have hnorm (i : I) : ‖v i‖ = speed i := by
    change ‖speed i • u i‖ = speed i
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hs i),hu,mul_one]
  have hscaled (i : I) : R/2 * speed i = d i/2 := by dsimp [speed]; field_simp
  refine ⟨WithLp.toLp 2 c, v, ?_, ?_, ?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [PiLp.norm_sq_eq_of_L2]
    simp_rw [hnorm, speed, div_pow]
    rw [← Finset.sum_div, ← host_dist_sq a b, div_self (pow_ne_zero _ hR.ne'), one_pow]
  · ext1 i
    change shiftFactor (c i) (tangentLine (unitDirection (speed i • u i))
      (-(R/2) * ‖speed i • u i‖)) = a i
    rw [factor_speed _ (hu i) (hs i), neg_mul, hscaled]
    exact ha i
  · ext1 i
    change shiftFactor (c i) (tangentLine (unitDirection (speed i • u i))
      ((R/2) * ‖speed i • u i‖)) = b i
    rw [factor_speed _ (hu i) (hs i), hscaled]
    exact hb i

end Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochQuotientMidpoint
section
/-! # Midpoints of actual quotient wires -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Epoch

variable {I : Type*} [Fintype I]

/-- Every product-surface endpoint pair admits a genuine distance midpoint,
including zero-length feeders and pairs separated by a nontrivial deck move. -/
theorem exists_surface_midpoint {d : ℕ} (x y : SurfaceHost I d) :
    ∃ u : SurfaceHost I d, dist u x = dist x y / 2 ∧ dist u y = dist x y / 2 := by
  by_cases h : x = y
  · subst y; exact ⟨x,by simp,by simp⟩
  obtain ⟨a,ha,_⟩ := productProjection_closest_lift (productChart (0 : PiLp 2 (fun _ : I => ℂ))) x
  obtain ⟨b,hb,hd⟩ := productProjection_closest_lift a y
  rw [ha] at hd
  have hab : a ≠ b := fun he => h (ha.symm.trans ((congrArg _ he).trans hb))
  obtain ⟨c,v,hv,hl,hr⟩ := exists_product_midpoint_line a b hab
  let z := shiftTo c (productLine v 0)
  have hz (t : ℝ) : dist z (shiftTo c (productLine v t)) = |t| := by
    rw [shiftTo_isometry c |>.dist_eq,dist_productLine,zero_sub,abs_neg,hv,mul_one]
  have da : dist (productProjection d z) x ≤ dist x y / 2 := by
    calc
      _ = dist (productProjection d z) (productProjection d a) := by rw [ha]
      _ ≤ dist z a := productProjection_dist_le d z a
      _ = dist x y / 2 := by rw [← hl,hz,abs_neg,abs_of_nonneg (by positivity),hd]
  have db : dist (productProjection d z) y ≤ dist x y / 2 := by
    calc
      _ = dist (productProjection d z) (productProjection d b) := by rw [hb]
      _ ≤ dist z b := productProjection_dist_le d z b
      _ = dist x y / 2 := by rw [← hr,hz,abs_of_nonneg (by positivity),hd]
  have tri := dist_triangle x (productProjection d z) y
  rw [dist_comm x (productProjection d z)] at tri
  exact ⟨productProjection d z,by linarith only [da,db,tri],by linarith only [da,db,tri]⟩

/-- A fixed midpoint for each quotient endpoint pair. -/
noncomputable def surfaceMidpoint {d : ℕ} (x y : SurfaceHost I d) :=
  (exists_surface_midpoint x y).choose

/-- Both incident half-lengths of the chosen midpoint. -/
theorem surfaceMidpoint_dist {d : ℕ} (x y : SurfaceHost I d) :
    dist (surfaceMidpoint x y) x = dist x y / 2 ∧ dist (surfaceMidpoint x y) y = dist x y / 2 :=
  (exists_surface_midpoint x y).choose_spec

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochFrameTransport
section
/-!
# Transport of both endpoints by an actual arithmetic frame motion

The Cayley coordinate turns the rotation subgroup fixing `I` into ordinary
multiplication by the square of its circle parameter. In the spatial
hyperboloid chart this rotates the entire unit-speed geodesic, including
both endpoints. Thus finite frame mixing applies to the directions of
the actual oriented segments in the product host.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Cover.Frame UpperHalfPlane
open scoped ComplexConjugate

private noncomputable def diskCoord (z : UpperHalfPlane) : ℂ :=
  ((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I)

private theorem disk_den_ne (z : UpperHalfPlane) : (z : ℂ) + Complex.I ≠ 0 := by
  intro hz
  have h := congrArg Complex.im hz
  simp at h
  linarith only [h,z.im_pos]

private theorem disk_injective : Function.Injective diskCoord := by
  intro x y he
  unfold diskCoord at he
  have h := (div_eq_div_iff (disk_den_ne x) (disk_den_ne y)).mp he
  apply UpperHalfPlane.ext
  have h' : ((x : ℂ) - y) * (2 * Complex.I) = 0 := by linear_combination h
  exact sub_eq_zero.mp (mul_eq_zero.mp h' |>.resolve_right (mul_ne_zero (by norm_num) Complex.I_ne_zero))

private theorem disk_tangentChart (v : ℂ) :
    diskCoord (tangentChart v) = -Complex.I * v / ((timeCoord v : ℂ) + 1) := by
  let t := timeCoord v
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht1 : (t : ℂ)+1 ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    simp at h
    linarith
  have htsq : t^2 = 1+v.re^2+v.im^2 := Real.sq_sqrt (by positivity)
  have hd : t-v.im ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he] at htsq
    nlinarith only [htsq,sq_nonneg v.re]
  unfold diskCoord
  apply (div_eq_div_iff (disk_den_ne _) ht1).mpr
  change ((⟨v.re/(t-v.im),1/(t-v.im)⟩ : ℂ) - Complex.I) * (t+1) =
    -Complex.I * v * ((⟨v.re/(t-v.im),1/(t-v.im)⟩ : ℂ)+Complex.I)
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> field_simp <;>
    nlinarith only [htsq]

private theorem disk_spin (w : Circle) (z : UpperHalfPlane) :
    diskCoord (spin w • z) = (w : ℂ)^2 * diskCoord z := by
  let a : ℂ := ((w : ℂ).re : ℝ)
  let b : ℂ := ((w : ℂ).im : ℝ)
  let n := a*(z : ℂ)+b
  let d := -b*(z : ℂ)+a
  have hden : d ≠ 0 := by
    have h := denom_ne_zero (spin w) z
    change ((-(w : ℂ).im : ℝ) : ℂ) * (z : ℂ) + ((w : ℂ).re : ℂ) ≠ 0 at h
    simpa only [Complex.ofReal_neg] using h
  have hsm : ((spin w • z : UpperHalfPlane) : ℂ) = n/d := by
    rw [coe_specialLinearGroup_apply]
    change (((w : ℂ).re : ℂ) * (z : ℂ) + ((w : ℂ).im : ℂ)) /
      (((-(w : ℂ).im : ℝ) : ℂ) * (z : ℂ) + ((w : ℂ).re : ℂ)) = _
    rw [Complex.ofReal_neg]
  have hplus : n+Complex.I*d = conj (w : ℂ) * ((z:ℂ)+Complex.I) := by
    have hw : conj (w : ℂ) = a-Complex.I*b := by apply Complex.ext <;> simp [a,b,Complex.mul_re,Complex.mul_im]
    rw [hw]
    dsimp [n,d]
    linear_combination b * Complex.I_mul_I
  have hminus : n-Complex.I*d = (w:ℂ)*((z:ℂ)-Complex.I) := by
    have hw : (w : ℂ) = a+Complex.I*b := by apply Complex.ext <;> simp [a,b,Complex.mul_re,Complex.mul_im]
    rw [hw]
    dsimp [n,d]
    linear_combination b * Complex.I_mul_I
  have hunit : (w:ℂ) * conj (w:ℂ) = 1 := by rw [Complex.mul_conj, Circle.normSq_coe]; norm_num
  unfold diskCoord
  rw [hsm, div_sub' hden, mul_comm d Complex.I, div_add' n Complex.I d hden, div_div_div_cancel_right₀ hden, hplus,hminus]
  have hn : conj (w:ℂ) ≠ 0 := by intro he; simp [he] at hunit
  rw [mul_div_mul_comm]
  congr 1
  apply (div_eq_iff hn).mpr
  linear_combination -(w:ℂ) * hunit

private theorem timeCoord_eq_norm (v : ℂ) : timeCoord v = Real.sqrt (1+‖v‖^2) := by
  simp only [timeCoord,Complex.sq_norm,Complex.normSq_apply]
  congr 1
  ring

/-- The spin coordinate acts by its square on the whole unit-speed geodesic. -/
theorem spin_tangentLine (w : Circle) (u : ℂ) (t : ℝ) :
    spin w • tangentLine u t = tangentLine ((w:ℂ)^2 * u) t := by
  apply disk_injective
  rw [disk_spin, tangentLine, tangentLine,disk_tangentChart,disk_tangentChart]
  have hv : Real.sinh t • ((w:ℂ)^2 * u) = (w:ℂ)^2 * (Real.sinh t • u) := by
    rw [Complex.real_smul,Complex.real_smul]; ring
  rw [hv,timeCoord_eq_norm,timeCoord_eq_norm,norm_mul,norm_pow,Circle.norm_coe,one_pow,one_mul]
  ring

/-- The standard frame section gives exactly the affine center shift of the
hyperboloid chart. -/
theorem section_smul_eq_shiftFactor (c z : UpperHalfPlane) : c.toSL2R • z = shiftFactor c z := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply]
  have hn : (Real.sqrt c.im : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr c.im_pos).ne'
  rw [shiftFactor, coe_vadd, coe_pos_real_smul, Complex.real_smul]
  change (((Real.sqrt c.im : ℝ) : ℂ)*(z : ℂ) + ((c.re / Real.sqrt c.im : ℝ) : ℂ)) /
    (((0:ℝ) : ℂ)*(z : ℂ) + ((1 / Real.sqrt c.im : ℝ) : ℂ)) = _
  rw [Complex.ofReal_zero,zero_mul,zero_add,Complex.ofReal_div,Complex.ofReal_div,Complex.ofReal_one]
  field_simp
  have hsq : (Real.sqrt c.im : ℂ)^2 = (c.im : ℂ) := by exact_mod_cast Real.sq_sqrt c.im_pos.le
  linear_combination (z : ℂ) * hsq

/-- Applying a whole-network motion to a framed geodesic translates its
center and rotates its tangent direction by the same physical fiber action
that appears in the Haar angle law. -/
theorem frame_smul_tangentLine (g : SL) (u : ℂ) (t : ℝ) :
    g • tangentLine u t = shiftFactor (g • I) (tangentLine (((spinCoordinate g : Circle) : ℂ)^2*u) t) := by
  calc
    _ = ((g • I).toSL2R * spin (spinCoordinate g)) • tangentLine u t := by rw [section_mul_spinCoordinate]
    _ = _ := by rw [mul_smul, spin_tangentLine, section_smul_eq_shiftFactor]

end Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochFramedSegments
section
/-!
# Framed segments and factor-permuting motions

Each oriented product segment is represented by one actual determinant-one
frame and one scalar speed per factor. A single factor permutation followed
by componentwise Möbius motions transforms both ends by acting on these
frames. The transformed geodesic uses exactly the physical angles of the
frame mixing argument and the permuted speeds.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Cover.Frame UpperHalfPlane

variable {I : Type*} [Fintype I]

/-- Product segment formed by moving the reference horizontal geodesic
with an actual spin frame in each factor. -/
noncomputable def framePoint (speed : I → ℝ) (f : I → SL) (t : ℝ) : HyperbolicHost I :=
  WithLp.toLp 2 fun i => f i • tangentLine 1 (t * speed i)

/-- The physical tangent coordinate of a framed product segment, including speeds. -/
noncomputable def frameVelocity (speed : I → ℝ) (f : I → SL) : PiLp 2 fun _ : I => ℂ :=
  WithLp.toLp 2 fun i => speed i • (((spinCoordinate (f i) : Circle) : ℂ)^2)

omit [Fintype I] in
/-- Actual frame action on the reference geodesic agrees with the full
geodesic in the squared-angle chart used to choose the bins. -/
theorem framePoint_chart (speed : I → ℝ) (hs : ∀ i, 0 ≤ speed i) (f : I → SL) (t : ℝ) :
    framePoint speed f t = shiftTo (WithLp.toLp 2 fun i => f i • UpperHalfPlane.I)
      (productLine (frameVelocity speed f) t) := by
  ext1 i
  let u : ℂ := ((spinCoordinate (f i) : Circle) : ℂ)^2
  have hu : ‖u‖ = 1 := by simp [u, norm_pow]
  change f i • tangentLine 1 (t * speed i) = shiftFactor _
    (tangentLine (unitDirection (speed i • u)) (t * ‖speed i • u‖))
  rw [factor_speed _ hu (hs i), frame_smul_tangentLine, mul_one]

/-- The chosen spin frame of a specified center and tangent direction. Its square
recovers the physical angle, including the fixed angle used at zero speed. -/
noncomputable def frameOfTangent (c : UpperHalfPlane) (v : ℂ) : SL :=
  c.toSL2R * spin ((circle_square_surjective
    (⟨unitDirection v, mem_sphere_zero_iff_norm.mpr (unitDirection_norm v)⟩ : Circle)).choose)

omit [Fintype I] in
/-- The chosen frame follows exactly the geodesic specified by the product tangent,
with the norm of each component as its speed. -/
theorem framePoint_ofTangent (c : HyperbolicHost I) (v : PiLp 2 (fun _ : I => ℂ)) (t : ℝ) :
    framePoint (fun i => ‖v i‖) (fun i => frameOfTangent (c i) (v i)) t = shiftTo c (productLine v t) := by
  ext1 i
  let w : Circle := ⟨unitDirection (v i),mem_sphere_zero_iff_norm.mpr (unitDirection_norm _)⟩
  let root := (circle_square_surjective w).choose
  have hroot : root^2 = w := (circle_square_surjective w).choose_spec
  change ((c i).toSL2R * spin root) • tangentLine 1 (t*‖v i‖) =
    shiftFactor _ (tangentLine (unitDirection (v i)) (t*‖v i‖))
  rw [mul_smul,spin_tangentLine,section_smul_eq_shiftFactor,mul_one,← Circle.coe_pow,hroot]

/-- There is one tuple of frames and nonnegative component speeds for both
oppositely oriented endpoints of any nonzero-length product segment. -/
theorem exists_framed_segment (a b : HyperbolicHost I) (hab : a ≠ b) :
    ∃ (speed : I → ℝ) (f : I → SL), (∀ i, 0 ≤ speed i) ∧ (∑ i, (speed i)^2) = 1 ∧
      framePoint speed f (-(dist a b / 2)) = a ∧ framePoint speed f (dist a b / 2) = b := by
  obtain ⟨c,v,hv,ha,hb⟩ := exists_product_midpoint_line a b hab
  let f (i : I) := frameOfTangent (c i) (v i)
  let speed (i : I) := ‖v i‖
  have line (t : ℝ) : framePoint speed f t = shiftTo c (productLine v t) := framePoint_ofTangent c v t
  refine ⟨speed,f,fun i => norm_nonneg _,?_,(line _).trans ha,(line _).trans hb⟩
  rw [show (∑ i, (speed i)^2) = ‖v‖^2 from (PiLp.norm_sq_eq_of_L2 _ v).symm, hv,one_pow]

omit [Fintype I] in
/-- A factor permutation and independent frame motions act on both ends of
a whole network using the same choices, with exactly the permuted speeds. -/
theorem motion_framePoint (e : Equiv.Perm I) (g : I → SL) (speed : I → ℝ)
    (f : I → SL) (t : ℝ) :
    (WithLp.toLp 2 fun i => g i • framePoint speed f t (e i) : HyperbolicHost I) =
      framePoint (speed ∘ e) (fun i => g i * f (e i)) t := by
  ext1 i
  exact (mul_smul _ _ _).symm

end Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverSurfaceMotionDegree
section
/-!
# Degree of the local isometry on the hyperbolic surfaces

The target lattice acts freely on every point of the hyperbolic plane. Thus
the fiber over a given surface point has one element for each right coset of
the conjugated source lattice in the target lattice. Combining this with
the Haar area calculation gives the exact stable covering degree of §5.2.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Hecke BorderVNP.Cover.Frame UpperHalfPlane

private theorem lattice_orbit_injective (d : ℕ) (y : ℍ) :
    Function.Injective (fun a : lattice (d+1) => (a : SL) • y) := by
  rintro ⟨_,a,rfl⟩ ⟨_,b,rfl⟩ he
  have hb : b⁻¹*a = 1 := eq_one_of_fix _ y (by
    rw [map_mul,map_inv,mul_smul]; change (gammaSL (d+1) b)⁻¹ • (gammaSL (d+1) a • y) = y
    rw [show gammaSL (d+1) a • y = gammaSL (d+1) b • y from he,inv_smul_smul])
  exact congrArg (fun v : gamma (d+1) => (gammaSL (d+1)).rangeRestrict v) ((eq_of_inv_mul_eq_one hb).symm)

/-- For positive base depth, each fiber of the surface map is parametrized by the
cosets of the conjugated lattice. -/
noncomputable def surfaceMotionFiber {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) (y : ℍ) :
    Cosets ((movedLattice g (d+1+2*a)).subgroupOf (lattice (d+1))) ≃
      {x // surfaceMotion hg (d+1) x = projectPoint (d+1) y} := by
  let k := d+1+2*a
  let Γ := lattice (d+1)
  let T := (movedLattice g k).subgroupOf Γ
  let f (b : Γ) : {x // surfaceMotion hg (d+1) x = projectPoint (d+1) y} :=
    ⟨projectPoint k ((g⁻¹*(b : SL)) • y), by
      rw [surfaceMotion_project, mul_smul,smul_inv_smul]
      obtain ⟨v,hv⟩ := b.property
      exact Quotient.sound ((planeRel (d+1)).symm ⟨v,by rw [hv]⟩)⟩
  have he (b c : Γ) : f b = f c ↔ QuotientGroup.rightRel T b c := by
    rw [Subtype.ext_iff,QuotientGroup.rightRel_apply]
    change projectPoint k ((g⁻¹*(b : SL)) • y) = projectPoint k ((g⁻¹*(c : SL)) • y) ↔
      (c : SL)*(b : SL)⁻¹ ∈ movedLattice g k
    constructor
    · intro hbc
      obtain ⟨u,hu⟩ := Quotient.exact hbc
      let v : Γ := ⟨g*gammaSL k u*g⁻¹,conjugate_lattice hg (d+1) ⟨u,rfl⟩⟩
      have eq : v*b = c := lattice_orbit_injective d y (by
        have e := congrArg (fun z : ℍ => g • z) hu
        change ((g*gammaSL k u*g⁻¹)*(b : SL)) • y = (c : SL) • y
        simpa [mul_smul] using e)
      refine ⟨gammaSL k u,⟨u,rfl⟩,?_⟩
      change (v : SL) = (c : SL)*(b : SL)⁻¹
      rw [← eq,Subgroup.coe_mul,mul_inv_cancel_right]
    · rintro ⟨_,⟨u,rfl⟩,hu⟩
      change g * gammaSL k u * g⁻¹ = (c : SL)*(b : SL)⁻¹ at hu
      apply Quotient.sound
      refine ⟨u,?_⟩
      have eq : gammaSL k u * (g⁻¹*(b : SL)) = g⁻¹*(c : SL) := by
        calc
          _ = g⁻¹ * (g * gammaSL k u * g⁻¹) * (b : SL) := by group
          _ = _ := by rw [hu]; group
      exact (mul_smul _ _ _).symm.trans (congrArg (fun m : SL => m • y) eq)
  let F : Cosets T → _ := Quotient.lift f fun b c h => (he b c).mpr h
  apply Equiv.ofBijective F
  constructor
  · rintro ⟨b⟩ ⟨c⟩ e
    exact Quotient.sound ((he b c).mp e)
  · rintro ⟨⟨w⟩, hw⟩
    obtain ⟨u,hu⟩ := Quotient.exact hw.symm
    let b : Γ := (gammaSL (d+1)).rangeRestrict u
    refine ⟨coset T b,Subtype.ext ?_⟩
    change projectPoint k ((g⁻¹*(b : SL)) • y) = projectPoint k w
    rw [mul_smul,show (b : SL) • y = g • w from hu,inv_smul_smul]

/-- Exact fiber cardinality of the paper's hyperbolic surface covering map, uniform
over every target point at stable depth. -/
theorem surfaceMotion_card {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) (y : Surface (d+2)) :
    Nat.card {x // surfaceMotion hg (d+2) x = y} = (7^3)^(2*a) := by
  rcases y with ⟨y⟩
  let e := surfaceMotionFiber hg (d+1) y
  exact (Nat.card_congr (e.symm.trans (QuotientGroup.quotientRightRelEquivQuotientLeftRel _))).trans
    (movedLattice_index_eq hg d)

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueSeparableParameter
section
/-!
# Nonvanishing of the branch parameter differential

The chart equations express all parameter derivatives in terms of the time
derivative. If the latter vanished, every element of the function field
generated by the chart would have zero derivative. The uniformizer has
derivative one in its own Laurent expansion.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open BranchJet MvPolynomial JetRing
open scoped BranchJet Matrix

variable {κ : Type*} [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] [PerfectRing κ p]

omit [Fact p.Prime] [CharP κ p] [PerfectRing κ p] in
private theorem jet_eq_coeff {f h : Polynomial (LaurentSeries κ)} (i : ℕ) (hi : i < p)
    (he : AdjoinRoot.mk (Polynomial.X ^ p) f = AdjoinRoot.mk (Polynomial.X ^ p) h) :
    f.coeff i = h.coeff i := by
  obtain ⟨k, hk⟩ := AdjoinRoot.mk_eq_mk.mp he
  have hd := congrArg (fun a : Polynomial (LaurentSeries κ) => a.coeff i) hk
  simpa only [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', ite_eq_right hi.not_ge, sub_eq_zero]
    using hd

private theorem jet_constant (A : LaurentSeries κ) : (jetPolynomial p 1 A).coeff 0 = A := by
  have h := eval_jetPolynomial p 1 (RingHom.id (LaurentSeries κ)) 0
    (by simp [zero_pow (Fact.out : p.Prime).ne_zero]) A
  rw [taylorJet_zero] at h
  rw [Polynomial.coeff_zero_eq_eval_zero]
  exact h

include p in
/-- The ordinary product rule on Laurent series follows from the first coefficient
of their multiplicative Taylor jets, including in characteristic two. -/
theorem branch_derivative_mul (A B : LaurentSeries κ) :
    LaurentSeries.derivative κ (A*B) =
      A * LaurentSeries.derivative κ B + LaurentSeries.derivative κ A * B := by
  have hp := (Fact.out : p.Prime).one_lt
  have h := jet_eq_coeff p 1 hp (show AdjoinRoot.mk (Polynomial.X ^ p) (jetPolynomial p 1 (A*B)) =
      AdjoinRoot.mk _ (jetPolynomial p 1 A * jetPolynomial p 1 B) by
    rw [← jet_eq_mk, map_mul, map_mul, ← jet_eq_mk, ← jet_eq_mk])
  rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_eq_map] at h
  simp only [Finset.sum_map, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  change (jetPolynomial p 1 (A*B)).coeff 1 = (jetPolynomial p 1 A).coeff 0 *
    (jetPolynomial p 1 B).coeff 1 + (jetPolynomial p 1 A).coeff 1 *
    (jetPolynomial p 1 B).coeff 0 at h
  simpa only [jet_constant, jetPolynomial_coeff_one p 1 (by decide)] using h

omit [PerfectRing κ p] in
/-- The Laurent derivative annihilates scalars from every perfect coefficient field. -/
theorem branch_derivative_scalar {E : Type*} [Field E] [ExpChar E p] [PerfectRing E p]
    (φ : E →+* LaurentSeries κ) (c : E) : LaurentSeries.derivative κ (φ c) = 0 := by
  obtain ⟨b, hb⟩ := surjective_frobenius E p c
  change b ^ p = c at hb
  rw [← hb, map_pow]
  simpa using laurentDerivative_term (K := κ) p 1 (by decide) 0 (φ b)

variable {E σ : Type*} [Field E] [CharP E p] [PerfectRing E p] [Fintype σ]

include p in
private theorem chart_chain_rule (φ : E →+* LaurentSeries κ) (a : σ → LaurentSeries κ)
    (g : MvPolynomial σ E) :
    LaurentSeries.derivative κ (eval₂Hom φ a g) =
      ∑ i, eval₂Hom φ a (pderiv i g) * LaurentSeries.derivative κ (a i) := by
  classical
  have hX (j : σ) : (∑ i, eval₂Hom φ a (pderiv i (X j)) * LaurentSeries.derivative κ (a i)) =
      LaurentSeries.derivative κ (a j) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [pderiv_X_of_ne hi.symm]
    · simp
  induction g using MvPolynomial.induction_on with
  | C c => simp only [eval₂Hom_C, branch_derivative_scalar p, pderiv_C, map_zero, zero_mul,
      Finset.sum_const_zero]
  | add f g hf hg => simp only [map_add, hf, hg, add_mul, Finset.sum_add_distrib]
  | mul_X f j hf =>
    simp only [pderiv_mul, map_add, map_mul, eval₂Hom_X', branch_derivative_mul p, hf,
      add_mul, Finset.sum_add_distrib]
    have hleft : (∑ i, (eval₂Hom φ a (pderiv i f) * a j) * LaurentSeries.derivative κ (a i)) =
        (∑ i, eval₂Hom φ a (pderiv i f) * LaurentSeries.derivative κ (a i)) * a j := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hleft, show (∑ i, ((eval₂Hom φ a) f * (eval₂Hom φ a) ((pderiv i) (X j))) *
        LaurentSeries.derivative κ (a i)) = (eval₂Hom φ a) f *
        (∑ i, (eval₂Hom φ a) ((pderiv i) (X j)) * LaurentSeries.derivative κ (a i)) by
      simp only [mul_assoc, Finset.mul_sum], hX, add_comm]

include p in
/-- In a function field generated by the chart coordinates, a nonsingular parameter
Jacobian forces the time derivative to be nonzero in the completion. -/
theorem branch_parameter_derivative_ne_zero {K : Type*} [Field K] [Algebra E K]
    [DecidableEq σ] (ρ : K →+* LaurentSeries κ) (x : σ → K) (t : K)
    (hgen : IntermediateField.adjoin E (insert t (Set.range x)) = ⊤)
    (hπ : parameter κ ∈ Set.range ρ) (g : σ → MvPolynomial (Option σ) E)
    (hg : ∀ i, eval₂Hom (ρ.comp (algebraMap E K)) (fun j => j.elim (ρ t) (ρ ∘ x)) (g i) = 0)
    (hJ : (chartJacobian (ρ.comp (algebraMap E K)) (fun j => j.elim (ρ t) (ρ ∘ x)) g).det ≠ 0) :
    LaurentSeries.derivative κ (ρ t) ≠ 0 := by
  intro hzero
  let D := LaurentSeries.derivative κ (V := κ)
  let φ := ρ.comp (algebraMap E K)
  let a (j : Option σ) := j.elim (ρ t) (ρ ∘ x)
  let M := chartJacobian φ a g
  have hM : M *ᵥ (fun i => D (ρ (x i))) = 0 := by
    funext i
    have h := chart_chain_rule p φ a (g i)
    rw [hg, map_zero, Fintype.sum_option] at h
    simpa [M, a, chartJacobian, Matrix.mulVec, dotProduct, D, hzero] using h.symm
  have hdx : ∀ i, D (ρ (x i)) = 0 := by
    have h := Matrix.mulVec_injective_of_det_ne_zero hJ (hM.trans (Matrix.mulVec_zero M).symm)
    exact fun i => congrFun h i
  have hall (w : K) : D (ρ w) = 0 := by
    have hw : w ∈ IntermediateField.adjoin E (insert t (Set.range x)) := by simp [hgen]
    induction hw using IntermediateField.adjoin_induction with
    | mem w hw => rcases hw with rfl | ⟨i, rfl⟩ <;> first | exact hzero | exact hdx _
    | algebraMap c => exact branch_derivative_scalar p φ c
    | add v w _ _ hv hw => rw [map_add, map_add, hv, hw, zero_add]
    | inv w _ hw =>
      by_cases hw0 : w = 0
      · simp [hw0]
      have h := branch_derivative_mul p (ρ w) (ρ w⁻¹)
      rw [← map_mul, mul_inv_cancel₀ hw0, map_one,
        show D 1 = 0 from by simpa [D] using branch_derivative_scalar p φ 1, hw, zero_mul, add_zero]
        at h
      exact (mul_eq_zero.mp h.symm).resolve_left ((map_ne_zero ρ).mpr hw0)
    | mul v w _ _ hv hw => rw [map_mul, branch_derivative_mul p, hv, hw, zero_mul, mul_zero, add_zero]
  obtain ⟨π, hπ⟩ := hπ
  have h := hall π
  rw [hπ] at h
  simp [D, parameter, LaurentSeries.derivative_apply] at h

end Residue

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueApproximationMixed
section
/-! # The nonzero test in the mixed chart algebra

Combine the two nonnegative time exponents of a polynomial in `x,t,t⁻¹` into
a single signed exponent. This expresses the residue-one test in the chart
algebra on which the ambient Cartier coefficient extractor acts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open MvPolynomial HahnSeries IsLocalRing

variable {ι E B : Type*} [Field E] [Field B]

/-- The two time-variable exponents enter the actual Laurent exponent with opposite signs. -/
def signedTimeExponent : ((ι ⊕ Bool) →₀ ℕ) →+ ((ι → ℕ) × ℤ) where
  toFun m := (fun i => m (.inl i), (m (.inr true) : ℤ) - m (.inr false))
  map_zero' := by simp; rfl
  map_add' m n := by ext i <;> simp; ring

/-- Send the two time indeterminates to the same parameter and its inverse. -/
noncomputable def toMixedTest : MvPolynomial (ι ⊕ Bool) E →+* Mixed ι E :=
  AddMonoidAlgebra.mapDomainRingHom E signedTimeExponent

/-- Evaluation after identifying the two time variables agrees with ordinary
polynomial evaluation at the selected tuple. -/
theorem eval_toMixedTest [Fintype ι] (φ : E →+* B) (x : ι → B) (t : Bˣ)
    (f : MvPolynomial (ι ⊕ Bool) E) : mixedEval φ x t (toMixedTest f) =
      eval₂ φ (Sum.elim x (fun b => if b then (t : B) else (t : B)⁻¹)) f := by
  classical
  have h : (mixedEval φ x t).comp toMixedTest =
      eval₂Hom φ (Sum.elim x (fun b => if b then (t : B) else (t : B)⁻¹)) := by
    apply ringHom_ext
    · intro c
      change mixedEval φ x t (AddMonoidAlgebra.mapDomain signedTimeExponent (.single 0 c)) = _
      rw [AddMonoidAlgebra.mapDomain_single, mixedEval_single]
      simp [signedTimeExponent]
    · intro j
      change mixedEval φ x t (AddMonoidAlgebra.mapDomain signedTimeExponent
        (.single (Finsupp.single j 1) 1)) = _
      rw [AddMonoidAlgebra.mapDomain_single, mixedEval_single]
      rcases j with (i | b)
      · simp [signedTimeExponent, Finsupp.single_apply, apply_ite]
      · cases b <;> simp [signedTimeExponent]
  exact DFunLike.congr_fun h f

variable {O K : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (p : ℕ) [Fact p.Prime] [CharP O p] [CharP (ResidueField O) p] [Finite (ResidueField O)]
  (π : O) (hπ : Irreducible π) [Field K] [Algebra O K] [IsFractionRing O K] [Algebra E K]

attribute [local instance] branchPrimeAlgebra

/-- Section 10.2's actual mixed Laurent test, before the high Cartier power
compresses its support to the prescribed box. -/
theorem exists_trace_one_mixed [Fintype ι] (x : ι → K) (t : Kˣ)
    (hgen : IntermediateField.adjoin E (insert (t : K) (Set.range x)) = ⊤)
    (ht : 0 < (branchLaurentExpansion p π hπ K (t : K)).order)
    (η : LaurentSeries (ResidueField O)) (hη : η ≠ 0) :
    let ρ := branchLaurentExpansion p π hπ K
    ∃ f : Mixed ι E, tracedRes p (mixedEval (ρ.comp (algebraMap E K))
      (ρ ∘ x) (Units.map ρ.toMonoidHom t) f * η) = 1 := by
  obtain ⟨f, hf⟩ := exists_trace_one_polynomial p π hπ x (t : K) hgen ht η hη
  exact ⟨toMixedTest f, by rw [eval_toMixedTest]; exact hf⟩

end Residue

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueApproximationParameter
section
/-! # Passing from `E(t)(x)` to the mixed residue test

The curve equations construct the root field over the fraction field of
`E[t]`. The mixed test uses the same field generated over `E` by `t` and the
root coordinates. This file verifies that passage and uses the actual
vanishing of `t` in the discrete valuation ring to produce the test.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open IsLocalRing
open scoped Polynomial

variable {E K ι : Type*} [Field E] [Field K] [Algebra E K] [Algebra E[X] K]
  [IsScalarTower E E[X] K] [Algebra (FractionRing E[X]) K] [IsScalarTower E[X] (FractionRing E[X]) K]

/-- Generators over the rational function field together with its parameter generate over `E`. -/
theorem parameter_adjoin_eq_top (x : ι → K)
    (hgen : IntermediateField.adjoin (FractionRing E[X]) (Set.range x) = ⊤) :
    IntermediateField.adjoin E (insert (algebraMap E[X] K Polynomial.X) (Set.range x)) = ⊤ := by
  let A := IntermediateField.adjoin E (insert (algebraMap E[X] K Polynomial.X) (Set.range x))
  have ht : algebraMap E[X] K Polynomial.X ∈ A := IntermediateField.subset_adjoin _ _ (by simp)
  have hpoly (g : E[X]) : algebraMap E[X] K g ∈ A := by
    induction g using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add]; exact A.add_mem ha hb
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      exact A.mul_mem (by rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]; exact A.algebraMap_mem a)
        (A.toSubring.pow_mem ht n)
  have hrat (w : FractionRing E[X]) : algebraMap _ K w ∈ A := by
    obtain ⟨u, v, _, rfl⟩ := IsFractionRing.div_surjective E[X] w
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact A.div_mem (hpoly _) (hpoly _)
  let A' : IntermediateField (FractionRing E[X]) K := { A.toSubfield with algebraMap_mem' := hrat }
  have htop : ⊤ ≤ A' := by
    rw [← hgen, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin E _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  exact top_unique fun z _ => htop (show z ∈ (⊤ : IntermediateField (FractionRing E[X]) K) from trivial)

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (p : ℕ) [Fact p.Prime] [CharP O p] [CharP (ResidueField O) p] [Finite (ResidueField O)]
  (π : O) (hπ : Irreducible π) [Algebra O K] [IsFractionRing O K]

attribute [local instance] branchPrimeAlgebra

/-- Trace-one mixed Laurent test for the parameter used by the actual algebraic root equations. -/
theorem parameter_trace_one_mixed [Fintype ι] (x : ι → K)
    (hgen : IntermediateField.adjoin (FractionRing E[X]) (Set.range x) = ⊤)
    (t : Kˣ) (ht : (t : K) = algebraMap E[X] K Polynomial.X)
    (u : O) (hu : algebraMap O K u = (t : K)) (hz : residue O u = 0)
    (η : LaurentSeries (ResidueField O)) (hη : η ≠ 0) :
    let ρ := branchLaurentExpansion p π hπ K
    ∃ f : Mixed ι E, tracedRes p (mixedEval (ρ.comp (algebraMap E K)) (ρ ∘ x)
      (Units.map ρ.toMonoidHom t) f * η) = 1 := by
  apply exists_trace_one_mixed p π hπ x t _ _ η hη
  · rw [ht]; exact parameter_adjoin_eq_top x hgen
  · rw [← hu]
    exact branchLaurentExpansion_pos p π hπ K u (fun h => t.ne_zero (hu.symm.trans (h ▸ map_zero _))) hz

end Residue

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResiduePinsBranch
section
/-! # Residue pins on the nonsingular parameter branch

The complete-intersection Cartier calculation and the trace-one approximation now
supply the analytic inputs to Lemma 10.1 on the actual completed discrete valuation ring.
The size of the Frobenius power is controlled by the pole budget of the finite tests.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResiduePins

open Residue ResidueBox Residue.JetRing Module Matrix IsLocalRing
open scoped Matrix BigOperators Classical

variable {σ β O E K : Type*} [Fintype σ] [DecidableEq σ] [Fintype β]
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field E] [Fintype E] [Field K] [Algebra O K] [IsFractionRing O K] [Algebra E K]
  (p : ℕ) [Fact p.Prime] [CharP O p] [CharP (ResidueField O) p] [Finite (ResidueField O)]
  [CharP E p] [Algebra (ZMod p) E]

/-- The residue field of the completed branch carries the prime-field scalar action. -/
noncomputable local instance branchPrimeAlgebra : Algebra (ZMod p) (ResidueField O) :=
  ZMod.algebra _ _

/-- Lemma 10.1's nonzero pin and matrix action on the branch of §9. The branch generates
the function field, the parameter has positive order, the chart equations vanish, and the
Jacobian is nonsingular. The uniformizer proves that the parameter differential is nonzero. A single choice of power works for all
degree-bounded regular input polynomials with prime-field special value. -/
theorem branch_residue_pins (π : O) (hπ : Irreducible π) (x : σ → K) (t : Kˣ)
    (hgen : IntermediateField.adjoin E (insert (t : K) (Set.range x)) = ⊤)
    (B : Basis β (ZMod p) E) (L D : ℕ) (g : σ → MvPolynomial (Option σ) E) :
    let ρ := branchLaurentExpansion p π hπ K
    let φ := ρ.comp (algebraMap E K)
    let v := ρ ∘ x
    let τ := Units.map ρ.toMonoidHom t
    let y := fun i : Option σ => i.elim (τ : LaurentSeries (ResidueField O)) v
    let J := (chartJacobian φ y g).det
    let dt := LaurentSeries.derivative (ResidueField O) (τ : LaurentSeries (ResidueField O))
    let η₀ := dt / J
    let H := radius L (∑ j, (g j).totalDegree)
    let Ω := pin B H (testFunctional p φ v τ η₀)
    0 < (ρ (t : K)).order →
    (∀ i, MvPolynomial.eval₂Hom φ y (g i) = 0) →
    J ≠ 0 →
    (∀ i : Index β σ H, -(D : ℤ) ≤ (evaluate φ v τ (test B i) * η₀).order) →
    ∃ u > 0, D < p ^ u ∧ p ^ u ≤ Fintype.card E * max D 1 ∧ (∀ a : E, a ^ (p^u) = a) ∧ (∃ i, Ω i ≠ 0) ∧
      ∀ A : MvPolynomial σ E, A.totalDegree ≤ L → ∀ z : ZMod p,
        0 ≤ (MvPolynomial.eval₂ φ v A).order →
        (MvPolynomial.eval₂ φ v A).coeff 0 = algebraMap (ZMod p) (ResidueField O) z →
        (∑ μ ∈ A.support, weights B H (p ^ u) (pow_pos (Fact.out : p.Prime).pos u) g
          (RingHom.id E) (mixedIndex (polynomialIndex μ)) (A.coeff μ)) *ᵥ Ω = z • Ω := by
  intro ρ φ v τ y J dt η₀ H Ω ht hg hJ hpole
  have hparam : parameter (ResidueField O) ∈ Set.range ρ :=
    ⟨algebraMap O K π, branchLaurentExpansion_uniformizer p π hπ K⟩
  have hdt : dt ≠ 0 := branch_parameter_derivative_ne_zero p ρ x (t : K) hgen hparam g hg hJ
  apply residue_pins_of_branch p φ v τ η₀ B L D g _ _ hpole
  · intro u _
    exact pin_compatibility_iterate p g φ v τ η₀ (branch_formula_prime p g φ v τ hg hJ hdt) u
  · exact exists_trace_one_mixed p π hπ x t hgen ht η₀ (div_ne_zero hdt hJ)

end ResiduePins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryEquiv
section
/-! # Fixed public profile slots for an adaptive dependent history

Slots depend only on the public tree shape and level. Their valid contents
may depend on all child choices. Encoding a summand preserves its entire
ordered tuple of child histories, even when different summands output the
same physical state.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing

/-- Public guess pins of a node: disjoint child transcripts and the local count words. -/
def Slot (k : ℕ) (G : ℕ → Type) : ℕ → Type
  | 0 => Empty
  | n+1 => (Fin k × Slot k G n) ⊕ G n

instance (k : ℕ) (G : ℕ → Type) [∀ n, Fintype (G n)] (d : ℕ) : Fintype (Slot k G d) := by
  induction d with
  | zero => exact inferInstanceAs (Fintype Empty)
  | succ n ih => exact inferInstanceAs (Fintype ((Fin k × Slot k G n) ⊕ G n))

/-- The number of profile bits grows with the actual nodes, independently of the number of
mathematical histories. -/
theorem slot_card_le (k : ℕ) (G : ℕ → Type) [∀ n, Fintype (G n)] (d M : ℕ)
    (cap : ∀ n < d, Fintype.card (G n) ≤ M) :
    Fintype.card (Slot k G d) ≤ historyTreeCost k 0 M d := by
  apply le_historyTreeCost (fun j => Fintype.card (Slot k G j)) d
  · change Fintype.card Empty ≤ 0
    simp
  · intro j hj
    change Fintype.card ((Fin k × Slot k G j) ⊕ G j) ≤ _
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact Nat.add_le_add_left (cap j hj) _

variable {k b : ℕ} {A : ℕ → Type*} {G : ℕ → Type}

/-- An injective, fixed-slot encoding of the actual local choice at each child tuple. -/
structure Codec (S : System k b A) (G : ℕ → Type) where
  /-- The bits written for the local term selected from the child-dependent sum. -/
  word : ∀ j (h : j<b) (c : Fin k → A j), (S.choose j h c).Index → G j → Bool
  /-- Local words uniquely identify each summand in that dependent profile enumeration. -/
  injective : ∀ j h c, Function.Injective (word j h c)

variable {S : System k b A} (C : Codec S G)

/-- The true physical output state for one indexed history of a fixed input leaf tuple. -/
def state (n : ℕ) (h : n ≤ b) (a : Leaves k (A 0) n) (q : (S.histories n h a).Index) : A n :=
  (S.layer n).state ((S.histories n h a).term q)

/-- The full transcript of an adaptive history. No fields are required at a bottom bundle. -/
def encode : (n : ℕ) → (h : n ≤ b) → (a : Leaves k (A 0) n) →
    (S.histories n h a).Index → Slot k G n → Bool
  | 0, _, _, _, j => j.elim
  | n+1, h, a, q, .inl (i,j) => encode n (by omega) (a i) (q.1 i) j
  | n+1, h, a, q, .inr j => C.word n (by omega) (fun i => state n (by omega) (a i) (q.1 i)) q.2 j

/-- Distinct adaptive histories have distinct complete public bit strings, even when some
choices lead to equal final layouts. -/
theorem encode_injective (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n) :
    Function.Injective (encode C n hn a) := by
  induction n with
  | zero => intro q q' _; exact Subsingleton.elim (α := PUnit) q q'
  | succ n ih =>
    rintro ⟨c,u⟩ ⟨d,v⟩ eq
    have hc : c=d := by
      funext i
      apply ih (by omega) (a i)
      exact funext (fun j => congrFun eq (.inl (i,j)))
    subst d
    have hu := C.injective n (by omega) (fun i => state n (by omega) (a i) (c i))
      (show C.word n (by omega) (fun i => state n (by omega) (a i) (c i)) u =
          C.word n (by omega) (fun i => state n (by omega) (a i) (c i)) v from
        funext (fun j => congrFun eq (.inr j)))
    subst v
    rfl

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end
