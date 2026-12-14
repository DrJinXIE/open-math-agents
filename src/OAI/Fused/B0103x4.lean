-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0084x4
import OAI.Computability.BorderVNP.CoverHeckeDenominators
import OAI.Fused.B0021
import Mathlib.Topology.Covering.Basic
import OAI.Fused.B0017
import OAI.Computability.BorderVNP.CoverHeckeDensity
import OAI.Computability.BorderVNP.CoverDeckTower
import OAI.Fused.B0083
import Mathlib.Logic.Equiv.Fin.Basic
import OAI.Fused.B0060x3
import Mathlib.Data.Finset.Sort

-- SOURCE OAI.Computability.BorderVNP.CoverLorentzSurface
section
/-!
# The metric on the congruence surfaces

The distance between two orbits is the smallest hyperbolic distance from a
representative to a translate of the other. Properness gives an attained minimum.
At large depth the quotient projection restricts to an isometric bijection from
each ball onto the ball with the same radius downstairs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set UpperHalfPlane
open scoped Pointwise MatrixGroups

/-- Points of the hyperbolic plane identified by the congruence group. -/
def planeRel (l : ℕ) : Setoid ℍ where
  r x y := ∃ u : gamma l, gammaSL l u • x = y
  iseqv := ⟨fun _ => ⟨1,by simp⟩,by
    rintro x _ ⟨u,rfl⟩
    exact ⟨u⁻¹,by rw [map_inv,inv_smul_smul]⟩,by
    rintro x _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨v*u,by rw [map_mul,mul_smul]⟩⟩

/-- The quotient surface at the given level. -/
def Surface (l : ℕ) := Quotient (planeRel l)

/-- The covering projection from the upper half-plane to its congruence quotient. -/
def projectPoint (l : ℕ) (z : ℍ) : Surface l := Quotient.mk (planeRel l) z

private theorem closest_exists (l : ℕ) (x y : ℍ) : ∃ g : gamma l, ∀ u : gamma l,
    dist x (gammaSL l g • y) ≤ dist x (gammaSL l u • y) := by
  classical
  have hf := finite_movers l (isCompact_singleton (x := y)) (ProperSpace.isCompact_closedBall x (dist x y))
  let s := hf.toFinset
  have hm (u : gamma l) : u ∈ s ↔ dist x (gammaSL l u • y) ≤ dist x y := by
    rw [hf.mem_toFinset]
    simp [movers,Metric.mem_closedBall,dist_comm x]
  have h1 := (hm 1).mpr (by simp)
  obtain ⟨g,hg,hmin⟩ := s.exists_min_image (fun u => dist x (gammaSL l u • y)) ⟨1,h1⟩
  refine ⟨g,fun u => ?_⟩
  by_cases hu : u ∈ s
  · exact hmin _ hu
  · exact ((hm _).mp hg).trans (le_of_not_ge (fun he => hu ((hm _).mpr he)))

/-- Minimum hyperbolic distance between two congruence orbits. -/
noncomputable def orbitDistance (l : ℕ) (x y : ℍ) :=
  dist x (gammaSL l (closest_exists l x y).choose • y)

/-- A translate attains the orbit distance. -/
theorem orbitDistance_attained (l : ℕ) (x y : ℍ) :
    ∃ u : gamma l, orbitDistance l x y = dist x (gammaSL l u • y) :=
  ⟨(closest_exists l x y).choose,rfl⟩

/-- Every representative distance bounds the quotient distance from above. -/
theorem orbitDistance_le (l : ℕ) (x y : ℍ) (u : gamma l) :
    orbitDistance l x y ≤ dist x (gammaSL l u • y) := (closest_exists l x y).choose_spec u

private theorem orbitDistance_le_reindex (l : ℕ) (x y : ℍ) (a b : gamma l) :
    orbitDistance l x y ≤ orbitDistance l (gammaSL l a • x) (gammaSL l b • y) := by
  obtain ⟨c,hc⟩ := orbitDistance_attained l (gammaSL l a • x) (gammaSL l b • y)
  rw [hc]
  have h := orbitDistance_le l x y (a⁻¹*c*b)
  simpa only [map_mul,map_inv,mul_smul, ← dist_smul (gammaSL l a) x
    ((gammaSL l a)⁻¹ • (gammaSL l c • (gammaSL l b • y))),smul_inv_smul] using h

private theorem orbitDistance_invariant {l : ℕ} {x x' y y' : ℍ}
    (hx : (planeRel l).r x x') (hy : (planeRel l).r y y') : orbitDistance l x y = orbitDistance l x' y' := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  apply le_antisymm (orbitDistance_le_reindex _ _ _ a b)
  simpa only [map_inv,inv_smul_smul] using
    orbitDistance_le_reindex l (gammaSL l a • x) (gammaSL l b • y) a⁻¹ b⁻¹

private theorem orbitDistance_comm_le (l : ℕ) (x y : ℍ) : orbitDistance l x y ≤ orbitDistance l y x := by
  obtain ⟨a,ha⟩ := orbitDistance_attained l y x
  rw [ha,dist_comm,← dist_smul ((gammaSL l a)⁻¹),inv_smul_smul]
  simpa only [map_inv] using orbitDistance_le l x y a⁻¹

private theorem orbitDistance_triangle (l : ℕ) (x y z : ℍ) :
    orbitDistance l x z ≤ orbitDistance l x y + orbitDistance l y z := by
  obtain ⟨a,ha⟩ := orbitDistance_attained l x y
  obtain ⟨b,hb⟩ := orbitDistance_attained l y z
  rw [ha,hb,← dist_smul (gammaSL l a) y (gammaSL l b • z)]
  calc
    _ ≤ dist x (gammaSL l (a*b) • z) := orbitDistance_le _ _ _ _
    _ ≤ _ := by rw [map_mul,mul_smul]; exact dist_triangle _ _ _

/-- The genuine quotient metric, using minimization over integral congruence translates. -/
noncomputable instance surfaceMetric (l : ℕ) : MetricSpace (Surface l) where
  dist x y := Quotient.liftOn₂ (s₁ := planeRel l) (s₂ := planeRel l) x y (orbitDistance l)
    (fun _ _ _ _ hx hy => orbitDistance_invariant hx hy)
  dist_self x := Quotient.inductionOn x fun z => by
    change orbitDistance l z z = 0
    exact le_antisymm (by simpa only [map_one,one_smul,dist_self] using orbitDistance_le l z z 1) dist_nonneg
  dist_comm x y := Quotient.inductionOn₂ x y fun a b =>
    le_antisymm (orbitDistance_comm_le l a b) (orbitDistance_comm_le l b a)
  dist_triangle x y z := Quotient.inductionOn₃ x y z (orbitDistance_triangle l)
  eq_of_dist_eq_zero := by
    rintro ⟨x⟩ ⟨y⟩ h
    obtain ⟨a,ha⟩ := orbitDistance_attained l x y
    have he : x = gammaSL l a • y := dist_eq_zero.mp (ha.symm.trans h)
    exact Quotient.sound ((planeRel l).symm ⟨a,he.symm⟩)

/-- The orbit projection contracts distances. -/
theorem dist_projectPoint_le (l : ℕ) (x y : ℍ) :
    dist (projectPoint l x) (projectPoint l y) ≤ dist x y := by
  change orbitDistance l x y ≤ dist x y
  simpa only [map_one,one_smul] using orbitDistance_le l x y 1

/-- Closed balls downstairs are exactly the images of the corresponding balls upstairs. -/
theorem project_closedBall (l : ℕ) (x : ℍ) (r : ℝ) :
    projectPoint l '' Metric.closedBall x r = Metric.closedBall (projectPoint l x) r := by
  ext y
  induction y using Quotient.inductionOn with
  | _ z =>
    constructor
    · rintro ⟨w,hw,he⟩
      change dist (projectPoint l z) (projectPoint l x) ≤ r
      change projectPoint l w = projectPoint l z at he
      rw [← he]
      exact (dist_projectPoint_le l w x).trans hw
    · intro hz
      obtain ⟨a,ha⟩ := orbitDistance_attained l x z
      refine ⟨gammaSL l a • z,?_,?_⟩
      · change dist (gammaSL l a • z) x ≤ r
        rw [dist_comm,← ha]
        change dist (projectPoint l x) (projectPoint l z) ≤ r
        rwa [dist_comm]
      · exact Quotient.sound ((planeRel l).symm ⟨a,rfl⟩)

/-- At each fixed radius, all sufficiently deep covering projections give isometric bijections
on all closed balls simultaneously. -/
theorem eventually_isometry_closedBall (r : ℝ) : ∃ l, ∀ d ≥ l, ∀ o : ℍ,
    Isometry (fun x : Metric.closedBall o r => projectPoint d x.val) ∧
      projectPoint d '' Metric.closedBall o r = Metric.closedBall (projectPoint d o) r := by
  obtain ⟨l,hl⟩ := eventually_ball_distances r
  refine ⟨l,fun d hd o => ⟨Isometry.of_dist_eq ?_,project_closedBall _ _ _⟩⟩
  intro x y
  obtain ⟨u,hu⟩ := orbitDistance_attained d x.val y.val
  change orbitDistance d x.val y.val = dist x.val y.val
  refine le_antisymm (dist_projectPoint_le _ _ _) ?_
  rw [hu]
  exact hl d hd o x.val y.val x.2 y.2 u

/-- The projection of the universal cover is continuous for the quotient metric. -/
theorem continuous_projectPoint (l : ℕ) : Continuous (projectPoint l) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa using dist_projectPoint_le l x y

/-- Each quotient surface is compact for its hyperbolic quotient metric. -/
noncomputable instance surfaceCompact (l : ℕ) : CompactSpace (Surface l) := by
  have he : projectPoint l '' dirichlet l = univ := by
    apply eq_univ_iff_forall.mpr
    rintro ⟨z⟩
    obtain ⟨u,hu⟩ := exists_mem_dirichlet l z
    exact ⟨gammaSL l u • z,hu,Quotient.sound ((planeRel l).symm ⟨u,rfl⟩)⟩
  exact ⟨he ▸ (dirichlet_compact l).image (continuous_projectPoint l)⟩

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverLorentzMotion
section
/-!
# The induced motion on quotient surfaces

A norm-one rational quaternion whose denominator clears at depth `a` acts by an
isometry upstairs. Its conjugation sends the input level group into the output
level group with depth loss `2a`. The induced surjection is distance-nonincreasing
and maps every sufficiently small ball isometrically onto the corresponding ball.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set UpperHalfPlane BorderVNP.Cover.Frame
open scoped MatrixGroups

/-- The surface map induced by a motion with denominator cleared by `7^a`. -/
noncomputable def surfaceMotion {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) :
    Surface (d+2*a) → Surface d :=
  Quotient.map (g • ·) (by
    intro x y h
    obtain ⟨u,rfl⟩ := h
    obtain ⟨v,hv⟩ := conjugate_lattice hg d (show gammaSL (d+2*a) u ∈ lattice (d+2*a) from ⟨u,rfl⟩)
    exact ⟨v,by rw [hv,mul_smul,mul_smul,inv_smul_smul]⟩)

/-- Motion of a represented point is the projected isometric translate of its lift. -/
theorem surfaceMotion_project {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) (x : ℍ) :
    surfaceMotion hg d (projectPoint (d+2*a) x) = projectPoint d (g • x) := rfl

/-- Every point on the shallower surface has a preimage. -/
theorem surfaceMotion_surjective {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) :
    Function.Surjective (surfaceMotion hg d) := by
  rintro ⟨x⟩
  exact ⟨projectPoint _ (g⁻¹ • x),by rw [surfaceMotion_project,smul_inv_smul]; rfl⟩

/-- Conjugating a closest representative gives a distance bound on the output surface. -/
theorem surfaceMotion_dist_le {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ)
    (x y : Surface (d+2*a)) : dist (surfaceMotion hg d x) (surfaceMotion hg d y) ≤ dist x y := by
  induction x,y using Quotient.inductionOn₂ with
  | _ x y =>
    change orbitDistance d (g • x) (g • y) ≤ orbitDistance (d+2*a) x y
    obtain ⟨u,hu⟩ := orbitDistance_attained (d+2*a) x y
    obtain ⟨v,hv⟩ := conjugate_lattice hg d (show gammaSL (d+2*a) u ∈ lattice (d+2*a) from ⟨u,rfl⟩)
    have h := orbitDistance_le d (g • x) (g • y) v
    rwa [hv,mul_smul,mul_smul,inv_smul_smul,dist_smul,← hu] at h

/-- The image of a closed ball is the closed ball of the same radius. -/
theorem surfaceMotion_closedBall {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ)
    (x : Surface (d+2*a)) (r : ℝ) :
    surfaceMotion hg d '' Metric.closedBall x r = Metric.closedBall (surfaceMotion hg d x) r := by
  induction x using Quotient.inductionOn with
  | _ x =>
    change surfaceMotion hg d '' Metric.closedBall (projectPoint _ x) r =
      Metric.closedBall (surfaceMotion hg d (projectPoint _ x)) r
    rw [surfaceMotion_project,← project_closedBall,← project_closedBall, image_image]
    ext y
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨g • w,by change dist (g • w) (g • x) ≤ r; rwa [dist_smul],rfl⟩
    · rintro ⟨w,hw,rfl⟩
      refine ⟨g⁻¹ • w,?_,?_⟩
      · change dist (g⁻¹ • w) x ≤ r
        rw [← dist_smul g,smul_inv_smul]
        exact hw
      · change surfaceMotion hg d (projectPoint _ (g⁻¹ • w)) = projectPoint _ w
        rw [surfaceMotion_project,smul_inv_smul]

/-- At every prescribed radius, the quotient motion is isometric on each ball at
all sufficiently deep output levels. The threshold is independent of its denominator. -/
theorem eventually_surfaceMotion_isometry (r : ℝ) : ∃ l, ∀ d ≥ l,
    ∀ {g : SL} {a : ℕ} (hg : Clears g a) (o : Surface (d+2*a)),
      Isometry (fun x : Metric.closedBall o r => surfaceMotion hg d x.val) := by
  obtain ⟨l,hl⟩ := eventually_isometry_closedBall r
  refine ⟨l,?_⟩
  intro d hd g a hg o
  induction o using Quotient.inductionOn with
  | _ o =>
    refine Isometry.of_dist_eq ?_
    intro x y
    have hin := (hl (d+2*a) (by omega) o).1
    have hout := (hl d hd (g • o)).1
    have lift (v : Metric.closedBall (projectPoint (d+2*a) o) r) :
        ∃ w ∈ Metric.closedBall o r, projectPoint (d+2*a) w = v.val :=
      (project_closedBall _ o r).ge v.2
    obtain ⟨p,hp,he⟩ := lift x
    obtain ⟨q,hq,hf⟩ := lift y
    change dist (surfaceMotion hg d x.val) (surfaceMotion hg d y.val) = dist x.val y.val
    rw [← he,← hf,surfaceMotion_project,surfaceMotion_project]
    have hp' : g • p ∈ Metric.closedBall (g • o) r := by
      change dist (g • p) (g • o) ≤ r; rwa [dist_smul]
    have hq' : g • q ∈ Metric.closedBall (g • o) r := by
      change dist (g • q) (g • o) ≤ r; rwa [dist_smul]
    exact (hout.dist_eq ⟨_,hp'⟩ ⟨_,hq'⟩).trans ((dist_smul g p q).trans (hin.dist_eq ⟨p,hp⟩ ⟨q,hq⟩).symm)

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverLorentzProduct
section
/-!
# Placing wires in products of congruence surfaces

The host has the Riemannian ℓ² product metric, also for the quotient surfaces.
A collection of endpoint slots in a bounded ball admits a common local lift.
Different collections can use different lifts, even when two of their old sites
coincide in the quotient.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open UpperHalfPlane BorderVNP.Cover.Frame BorderVNP.Epoch
open scoped ENNReal

variable {I : Type*} [Fintype I]

/-- The tiled product surface with the ℓ² metric of §6. -/
abbrev SurfaceHost (I : Type*) (l : ℕ) := PiLp 2 (fun _ : I => Surface l)

/-- Coordinatewise projection of the product universal cover. -/
def productProjection (l : ℕ) (x : HyperbolicHost I) : SurfaceHost I l :=
  WithLp.toLp 2 (fun i => projectPoint l (x i))

/-- Squared distances in the tiled host sum across the surface factors. -/
theorem surfaceHost_dist_sq {l : ℕ} (x y : SurfaceHost I l) :
    dist x y ^ 2 = ∑ i, dist (x i) (y i)^2 := by
  rw [PiLp.dist_eq_sum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two]
  rw [← Real.sqrt_eq_rpow,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

/-- Projection to the tiled product host cannot increase any wire length. -/
theorem productProjection_dist_le (l : ℕ) (x y : HyperbolicHost I) :
    dist (productProjection l x) (productProjection l y) ≤ dist x y := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg,surfaceHost_dist_sq,host_dist_sq]
  exact Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ dist_nonneg (dist_projectPoint_le l (x i) (y i)) 2)

/-- Each quotient point admits a lift realizing exactly its distance to a fixed lifted center. -/
theorem productProjection_closest_lift {l : ℕ} (o : HyperbolicHost I) (x : SurfaceHost I l) :
    ∃ y : HyperbolicHost I, productProjection l y = x ∧ dist o y = dist (productProjection l o) x := by
  have hc (i : I) : ∃ p : ℍ, projectPoint l p = x i ∧ dist (o i) p = dist (projectPoint l (o i)) (x i) := by
    obtain ⟨q,hq⟩ : ∃ q : ℍ, projectPoint l q = x i := Quotient.exists_rep (x i)
    obtain ⟨u,hu⟩ := orbitDistance_attained l (o i) q
    refine ⟨gammaSL l u • q,(Quotient.sound ((planeRel l).symm ⟨u,rfl⟩)).trans hq,?_⟩
    rw [← hq]
    exact hu.symm
  choose p hp he using hc
  let y : HyperbolicHost I := WithLp.toLp 2 p
  refine ⟨y,PiLp.ext hp,?_⟩
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,host_dist_sq,surfaceHost_dist_sq]
  exact Finset.sum_congr rfl (fun i _ => congrArg (·^2) (he i))

/-- The product projection eventually preserves distances throughout every fixed-radius ball. -/
theorem eventually_productProjection_isometry (r : ℝ) : ∃ l, ∀ d ≥ l, ∀ o : HyperbolicHost I,
    Isometry (fun z : Metric.closedBall o r => productProjection d z.val) := by
  obtain ⟨l,hl⟩ := eventually_isometry_closedBall r
  refine ⟨l,?_⟩
  intro d hd o
  apply Isometry.of_dist_eq
  intro x y
  change dist (productProjection d x.val) (productProjection d y.val) = dist x.val y.val
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,surfaceHost_dist_sq,host_dist_sq]
  refine Finset.sum_congr rfl (fun i _ => congrArg (·^2) ?_)
  have hx : x.val i ∈ Metric.closedBall (o i) r := (PiLp.dist_apply_le x.val o i).trans x.2
  have hy : y.val i ∈ Metric.closedBall (o i) r := (PiLp.dist_apply_le y.val o i).trans y.2
  exact ((hl d hd (o i)).1.dist_eq ⟨_,hx⟩ ⟨_,hy⟩)

/-- A whole seed's endpoint slots in one ball have simultaneous lifts preserving all pair
distances. The lift is local to that seed. -/
theorem eventually_lift_slots (r : ℝ) : ∃ l, ∀ d ≥ l, ∀ (o : HyperbolicHost I)
    {P : Type*} (x : P → SurfaceHost I d),
    (∀ i, dist (x i) (productProjection d o) ≤ r) →
    ∃ y : P → HyperbolicHost I, (∀ i, productProjection d (y i) = x i) ∧
      (∀ i, dist (y i) o = dist (x i) (productProjection d o)) ∧
      ∀ i j, dist (y i) (y j) = dist (x i) (x j) := by
  obtain ⟨l,hl⟩ := eventually_productProjection_isometry (I := I) r
  refine ⟨l,?_⟩
  intro d hd o P x hx
  choose y hp he using (fun i => productProjection_closest_lift o (x i))
  have hball (i : P) : y i ∈ Metric.closedBall o r := by
    change dist (y i) o ≤ r
    rw [dist_comm,he,dist_comm]
    exact hx i
  refine ⟨y,hp,fun i => by simpa only [dist_comm (y i) o,dist_comm (x i) (productProjection d o)] using he i,?_⟩
  intro i j
  rw [← hp i,← hp j]
  exact ((hl d hd o).dist_eq ⟨y i,hball i⟩ ⟨y j,hball j⟩).symm

/-- Product motion with a prescribed permutation of the surface factors. -/
noncomputable def productMotion {a : ℕ} (d : ℕ) (e : I ≃ I) {g : I → SL}
    (hg : ∀ i, Clears (g i) a) (x : SurfaceHost I (d+2*a)) : SurfaceHost I d :=
  WithLp.toLp 2 (fun i => surfaceMotion (hg i) d (x (e i)))

/-- Whole-network product motion is globally distance-nonincreasing, including factor permutations. -/
theorem productMotion_dist_le {a : ℕ} (d : ℕ) (e : I ≃ I) {g : I → SL} (hg : ∀ i, Clears (g i) a)
    (x y : SurfaceHost I (d+2*a)) : dist (productMotion d e hg x) (productMotion d e hg y) ≤ dist x y := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg,surfaceHost_dist_sq,surfaceHost_dist_sq]
  calc
    _ ≤ ∑ i, dist (x (e i)) (y (e i))^2 := Finset.sum_le_sum (fun i _ =>
      pow_le_pow_left₀ dist_nonneg (surfaceMotion_dist_le (hg i) d _ _) 2)
    _ = _ := e.sum_comp (fun j => dist (x j) (y j)^2)

/-- Whole-network motions preserve distances on every prescribed ball at sufficiently large
levels, uniformly over motions and permutations. -/
theorem eventually_productMotion_isometry (r : ℝ) : ∃ l, ∀ d ≥ l, ∀ {a : ℕ} (e : I ≃ I) {g : I → SL}
    (hg : ∀ i, Clears (g i) a) (o : SurfaceHost I (d+2*a)),
    Isometry (fun z : Metric.closedBall o r => productMotion d e hg z.val) := by
  obtain ⟨l,hl⟩ := eventually_surfaceMotion_isometry r
  refine ⟨l,?_⟩
  intro d hd a e g hg o
  apply Isometry.of_dist_eq
  intro x y
  change dist (productMotion d e hg x.val) (productMotion d e hg y.val) = dist x.val y.val
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,surfaceHost_dist_sq,surfaceHost_dist_sq]
  rw [← e.sum_comp (fun j => dist (x.val j) (y.val j)^2)]
  refine Finset.sum_congr rfl (fun i _ => congrArg (·^2) ?_)
  have hx : x.val (e i) ∈ Metric.closedBall (o (e i)) r := (PiLp.dist_apply_le x.val o (e i)).trans x.2
  have hy : y.val (e i) ∈ Metric.closedBall (o (e i)) r := (PiLp.dist_apply_le y.val o (e i)).trans y.2
  exact (hl d hd (hg i) (o (e i))).dist_eq ⟨_,hx⟩ ⟨_,hy⟩

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverLorentzCovering
section
/-!
# The covering property at every positive output level

A fixed level has a strictly positive local injectivity radius at each point:
only finitely many units move that point a distance at most one, and none of the
nonidentity units fix it. The surjective quaternion motion is locally isometric,
open, and (between compact surfaces) a topological covering map.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Set Matrix UpperHalfPlane Topology BorderVNP.Cover.Frame

private theorem positive_displacement (l : ℕ) (o : ℍ) :
    ∃ t : ℝ, 0 < t ∧ ∀ u : gamma (l+1), u ≠ 1 → t ≤ dist (gammaSL (l+1) u • o) o := by
  classical
  let f (u : gamma (l+1)) := dist (gammaSL (l+1) u • o) o
  have hf := finite_movers (l+1) (isCompact_singleton (x := o)) (ProperSpace.isCompact_closedBall o 1)
  let s := hf.toFinset.erase 1
  let t := insert (1 : ℝ) (s.image f)
  have h1 : (1 : ℝ) ∈ t := Finset.mem_insert_self _ _
  have hne : t.Nonempty := ⟨1,h1⟩
  have hpos (y : ℝ) (hy : y ∈ t) : 0 < y := by
    rcases Finset.mem_insert.mp hy with rfl|hs
    · norm_num
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hs
      exact dist_pos.mpr (fun h => (Finset.mem_erase.mp hu).1 (eq_one_of_fix u o h))
  refine ⟨t.min' hne,hpos _ (t.min'_mem hne),?_⟩
  intro u hu
  by_cases h : f u ≤ 1
  · have hmem : u ∈ s := Finset.mem_erase.mpr ⟨hu,hf.mem_toFinset.mpr ⟨gammaSL (l+1) u • o,
        ⟨o,rfl,rfl⟩,h⟩⟩
    exact t.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hmem))
  · exact (t.min'_le _ h1).trans (le_of_not_ge h)

/-- Each point of each positive level has a ball lifted isometrically from the plane. -/
theorem exists_isometry_projectPoint (l : ℕ) (o : ℍ) : ∃ r : ℝ, 0 < r ∧
    Isometry (fun z : Metric.closedBall o r => projectPoint (l+1) z.val) := by
  obtain ⟨t,ht,hm⟩ := positive_displacement l o
  refine ⟨t/5,by positivity,Isometry.of_dist_eq ?_⟩
  intro x y
  change orbitDistance (l+1) x.val y.val = dist x.val y.val
  refine le_antisymm (dist_projectPoint_le _ _ _) ?_
  obtain ⟨u,hu⟩ := orbitDistance_attained (l+1) x.val y.val
  rw [hu]
  by_cases h : u = 1
  · simp [h]
  · by_contra! hc
    have hx : dist x.val o ≤ t/5 := x.2
    have hy : dist y.val o ≤ t/5 := y.2
    have hxy := dist_triangle x.val o y.val
    rw [dist_comm o y.val] at hxy
    have hmove := dist_triangle (gammaSL (l+1) u • o) (gammaSL (l+1) u • y.val) o
    rw [dist_smul,dist_comm o y.val] at hmove
    have hshort := dist_triangle (gammaSL (l+1) u • y.val) x.val o
    rw [dist_comm (gammaSL (l+1) u • y.val) x.val] at hshort
    linarith [hm _ h]

/-- The induced motion is a local isometry at every positive output level. -/
theorem surfaceMotion_local_isometry {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ)
    (o : Surface (d+1+2*a)) : ∃ r : ℝ, 0 < r ∧
    Isometry (fun z : Metric.closedBall o r => surfaceMotion hg (d+1) z.val) := by
  induction o using Quotient.inductionOn with
  | _ o =>
    obtain ⟨r,hr,hiso⟩ := exists_isometry_projectPoint d (g • o)
    refine ⟨r,hr,Isometry.of_dist_eq ?_⟩
    intro x y
    obtain ⟨p,hp,he⟩ := (project_closedBall _ o r).ge x.property
    obtain ⟨q,hq,hf⟩ := (project_closedBall _ o r).ge y.property
    change dist (surfaceMotion hg (d+1) x.val) (surfaceMotion hg (d+1) y.val) = dist x.val y.val
    refine le_antisymm (surfaceMotion_dist_le _ _ _ _) ?_
    rw [← he,← hf,surfaceMotion_project,surfaceMotion_project]
    have hp' : g • p ∈ Metric.closedBall (g • o) r := by change dist (g • p) (g • o) ≤ r; rwa [dist_smul]
    have hq' : g • q ∈ Metric.closedBall (g • o) r := by change dist (g • q) (g • o) ≤ r; rwa [dist_smul]
    exact (dist_projectPoint_le _ _ _).trans_eq ((dist_smul g p q).symm.trans
      (hiso.dist_eq ⟨_,hp'⟩ ⟨_,hq'⟩).symm)

/-- The induced quotient motion is open at every level. -/
theorem surfaceMotion_open {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) :
    IsOpenMap (surfaceMotion hg d) := by
  intro s hs
  apply Metric.isOpen_iff.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨r,hr,hsr⟩ := Metric.isOpen_iff.mp hs x hx
  refine ⟨r/2,half_pos hr,?_⟩
  intro z hz
  have hm := (surfaceMotion_closedBall hg d x (r/2)).ge (Metric.ball_subset_closedBall hz)
  obtain ⟨w,hw,rfl⟩ := hm
  exact ⟨w,hsr ((Metric.closedBall_subset_ball (half_lt_self hr)) hw),rfl⟩

/-- The local isometries define an actual covering map of compact surfaces. -/
theorem surfaceMotion_covering {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) :
    IsCoveringMap (surfaceMotion hg (d+1)) := by
  have hc : Continuous (surfaceMotion hg (d+1)) := by
    apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    simpa using surfaceMotion_dist_le hg (d+1)
  apply isLocalHomeomorph_iff_isCoveringMap.mp
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  obtain ⟨r,hr,hi⟩ := surfaceMotion_local_isometry hg d x
  refine ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, .of_continuous_injective_isOpenMap
    (hc.comp continuous_subtype_val) ?_ ((surfaceMotion_open hg (d+1)).domRestrict Metric.isOpen_ball)⟩
  intro u v he
  have h := hi.injective (a₁ := ⟨u.val,Metric.ball_subset_closedBall u.2⟩)
    (a₂ := ⟨v.val,Metric.ball_subset_closedBall v.2⟩) he
  exact Subtype.ext (congrArg (fun w : Metric.closedBall x r => w.val) h)

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverMotionAddress
section
/-!
# Moving a frame with a finite tile-address table

A denominator-`7^a` motion can consult the fixed low residue of an input tile,
move one chosen representative, and multiply the resulting frame by an integral
correction. Its correction at output depth `d` depends only on the input
address at depth `d + 2a`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open BorderVNP.Hecke

/-- Right cosets of a congruence subgroup within the base lattice. -/
abbrev Tile (d : ℕ) := Cosets ((lattice d).subgroupOf (lattice 1))

/-- Tile address of a member of the base lattice. -/
noncomputable abbrev tile (d : ℕ) (x : lattice 1) : Tile d := coset _ x

/-- The right-coset address criterion, evaluated in the real matrix group. -/
theorem tile_eq_iff (d : ℕ) (x y : lattice 1) :
    tile d x = tile d y ↔ (y:SL) * (x:SL)⁻¹ ∈ lattice d := by
  exact Quotient.eq.trans QuotientGroup.rightRel_apply

/-- Congruence levels in the real matrix group are nested. -/
theorem lattice_antitone : Antitone lattice := by
  intro i j hij x hx
  obtain ⟨u,rfl⟩ := hx
  exact ⟨⟨u.val,Cover.gamma_antitone hij u.property⟩,rfl⟩

/-- The representative from the fixed low-level table. -/
noncomputable def lowRepresentative (a : ℕ) (x : lattice 1) : lattice 1 :=
  (tile (1+2*a) x).out

/-- A finite-residue correction before passage to its output address. -/
noncomputable def correction {g : SL} {a : ℕ} (hg : Clears g a) (x : lattice 1) : lattice 1 :=
  ⟨g * ((x:SL) * ((lowRepresentative a x : lattice 1):SL)⁻¹) * g⁻¹,
    conjugate_lattice hg 1 <| (tile_eq_iff _ _ _).mp
      (show tile (1+2*a) (lowRepresentative a x) = tile (1+2*a) x from Quotient.out_eq _)⟩

/-- The low-level motion and the deck correction implement the same motion as the full matrix. -/
theorem correction_formula {g : SL} {a : ℕ} (hg : Clears g a) (x : lattice 1) :
    (correction hg x : SL) * (g * (lowRepresentative a x : SL)) = g * (x:SL) := by
  change g * ((x:SL) * (lowRepresentative a x : SL)⁻¹) * g⁻¹ * (g * (lowRepresentative a x : SL)) = _
  group

/-- The correction at output depth `d` is determined by the input residue at `d+2a`. -/
theorem correction_residue {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d)
    (x y : lattice 1) (h : tile (d+2*a) x = tile (d+2*a) y) :
    tile d (correction hg x) = tile d (correction hg y) := by
  have hr := (tile_eq_iff _ _ _).mp h
  have hl : lowRepresentative a x = lowRepresentative a y :=
    congrArg Quotient.out ((tile_eq_iff _ _ _).mpr (lattice_antitone (by omega) hr))
  apply (tile_eq_iff _ _ _).mpr
  change (g*((y:SL)*(lowRepresentative a y : SL)⁻¹)*g⁻¹) *
      (g*((x:SL)*(lowRepresentative a x : SL)⁻¹)*g⁻¹)⁻¹ ∈ lattice d
  rw [hl, show (g*((y:SL)*(lowRepresentative a y : SL)⁻¹)*g⁻¹) *
      (g*((x:SL)*(lowRepresentative a y : SL)⁻¹)*g⁻¹)⁻¹ =
      g*((y:SL)*(x:SL)⁻¹)*g⁻¹ from by group]
  exact conjugate_lattice hg d hr

/-- A motion implemented on addresses alone. The output is the address of the
integral correction, to be composed with the finite precomputed low-residue table. -/
noncomputable def motionAddress {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d) :
    Tile (d+2*a) → Tile d :=
  Quotient.lift (fun x => tile d (correction hg x)) (fun x y h =>
    correction_residue hg hd x y (Quotient.sound h))

/-- Computing on the finite address agrees with the full representative. -/
theorem motionAddress_tile {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d) (x : lattice 1) :
    motionAddress hg hd (tile (d+2*a) x) = tile d (correction hg x) := rfl

/-- The motion on a whole frame descends to the advertised level. -/
noncomputable def moveFrame {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) :
    Cosets (lattice (d+2*a)) → Cosets (lattice d) :=
  Quotient.lift (fun x => coset _ (g*x)) fun x y h => by
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    rw [show g*y*(g*x)⁻¹ = g*(y*x⁻¹)*g⁻¹ from by group]
    exact conjugate_lattice hg d (QuotientGroup.rightRel_apply.mp h)

/-- The lifted frame law transports every point of a network by the very same motion. -/
theorem moveFrame_tile_frame {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ)
    (x : lattice 1) (frame : SL) :
    moveFrame hg d (coset _ ((x:SL)*frame)) =
    coset _ ((correction hg x : SL) * ((g*(lowRepresentative a x : SL))*frame)) := by
  change coset _ (g*((x:SL)*frame)) = _
  rw [← mul_assoc (correction hg x : SL), correction_formula, mul_assoc]

end Cover.Frame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverFiniteMotions
section
/-!
# Finite motions of the arithmetic frame host

The compact quaternion frame quotient carries full-support normalized Haar
probability. For any finite set of continuity bins, one finite rational
distribution of integral-denominator motions approximates all their masses,
uniformly in the input frame. Each sample sends a deeper cover to the stated
shallower cover. Projecting the determinant-one frames to projective frames
identifies the two central-sign representatives of a tangent frame.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open MeasureTheory Set Finset Filter BorderVNP.Hecke
open scoped Topology BoundedContinuousFunction

/-- A common, finite rational motion distribution on the actual quaternion frame host. -/
theorem exists_finite_frame_motions :
    ∃ (μ : Measure SL) (D : Set SL), μ.IsHaarMeasure ∧ MeasurableSet D ∧
      ExactTile (lattice 1) D ∧ μ D = 1 ∧
      ∀ {J : Type} [Finite J] (B : J → Set (Cosets (lattice 1))),
        (∀ j, MeasurableSet (B j)) → (∀ j, tileHaar (lattice 1) μ D (frontier (B j)) = 0) →
        ∀ ε > (0 : ℝ), ∃ (a m : ℕ) (w : Fin m → ℚ) (u : Fin m → SL),
          (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧ (∀ i, Clears (u i) a) ∧
          ∀ j x, |(∑ i, (w i : ℝ) * (B j).indicator (fun _ => (1:ℝ)) (coset _ (u i*x))) -
            (tileHaar (lattice 1) μ D).real (B j)| < ε := by
  classical
  obtain ⟨μ,D,hm,hD,hd,h1,hprob,hpos⟩ := exists_normalized_frameHaar 1
  refine ⟨μ,D,hm,hD,hd,h1,?_⟩
  intro J _ B hmeas hnull ε hε
  let I := Cosets (intersection (lattice 1) elliptic)
  have : Nonempty I := ⟨coset _ 1⟩
  have : Finite I := finite_elliptic_indices.1
  have : Finite (Cosets (intersection (lattice 1) elliptic⁻¹)) := finite_elliptic_indices.2
  let : Fintype I := Fintype.ofFinite _
  let : Fintype (Cosets (intersection (lattice 1) elliptic⁻¹)) := Fintype.ofFinite _
  let ν := tileHaar (lattice 1) μ D
  have : IsProbabilityMeasure ν := hprob
  have : ν.IsOpenPosMeasure := hpos
  have hstat (f : Cosets (lattice 1) →ᵇ ℝ) : (∫ y, operator (lattice 1) elliptic f y ∂ν) = ∫ y, f y ∂ν :=
    integral_average (lattice 1) μ elliptic hD hd h1 _ f.continuous.measurable
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hden : Dense (Subgroup.closure ((lattice 1 : Set SL) ∪ {elliptic}) : Set SL) := by
    simpa only [Set.union_singleton] using dense_generated
  obtain ⟨n,hn⟩ := (finite_frame_bins (lattice 1) elliptic ν hstat hden B hmeas hnull hε).exists
  let e := Fintype.equivFin (Samples I n)
  let w (i : Fin (Fintype.card (Samples I n))) := weight I n (e.symm i)
  let u (i : Fin (Fintype.card (Samples I n))) := motion (step (lattice 1) elliptic)
    (e.symm i).1.val (e.symm i).2
  refine ⟨n,_,w,u,fun i => weight_pos n _,?_,fun i => (clears_motion _ _).mono
    (Nat.le_of_lt_succ (e.symm i).1.isLt),?_⟩
  · exact (e.symm.sum_comp (weight I n)).trans (sum_weight n)
  · intro j x
    have he := e.symm.sum_comp (fun s : Samples I n => (weight I n s : ℝ) *
      (B j).indicator (fun _ => (1:ℝ)) (coset _ (motion (step (lattice 1) elliptic) s.1 s.2 * x)))
    change |(∑ i, (weight I n (e.symm i) : ℝ) * _) - _| < ε
    rw [he]
    exact hn j x

end Cover.Frame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverDeckFrames
section
/-!
# Modular labels for geometric tiles and finite motion tables

The congruence quotient by left cosets and the frame construction's right
cosets represent exactly the same tile. Normality is essential here: the
correspondence takes each representative to its matrix image, without
inverting it. Thus the group operation in the modular label is compatible
with the correction table of §5.2.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

/-- The faithful matrix parametrization of the base lattice. -/
noncomputable def baseFrame : gamma 1 ≃* lattice 1 :=
  MonoidHom.ofInjective (gammaSL_injective 1)

private theorem mem_frame_iff (d : ℕ) (x : gamma 1) :
    gammaSL 1 x ∈ lattice d ↔ x.val ∈ gamma d := by
  constructor
  · rintro ⟨y,hy⟩
    have he : y.val = x.val := Units.ext (split_injective (congrArg Subtype.val hy))
    exact he ▸ y.property
  · intro hx
    exact ⟨⟨x.val,hx⟩, rfl⟩

/-- The deck group and the geometric frame tile addresses are in bijection
using the image of each integral quaternion representative. -/
noncomputable def deckTileEquiv (d : ℕ) : Deck d ≃ Tile d :=
  Quotient.congr baseFrame.toEquiv (fun x y => by
    rw [QuotientGroup.leftRel_apply,QuotientGroup.rightRel_apply]
    change x.val⁻¹*y.val ∈ gamma d ↔ gammaSL 1 y * (gammaSL 1 x)⁻¹ ∈ lattice d
    rw [← map_inv, ← map_mul, mem_frame_iff]
    exact ⟨(gammaNormal d).mem_comm, (gammaNormal d).mem_comm⟩)

/-- The correspondence on representatives has the same orientation as the
matrix motion in the manuscript. -/
theorem deckTileEquiv_rep (d : ℕ) (x : gamma 1) :
    deckTileEquiv d (x : Deck d) = tile d (baseFrame x) := rfl

/-- Four congruence coordinates test equality of geometric tile labels. -/
theorem tile_eq_iff_address (d : ℕ) (x y : gamma 1) :
    tile d (baseFrame x) = tile d (baseFrame y) ↔
      (addressHom d x).val = (addressHom d y).val := by
  rw [← deckTileEquiv_rep, ← deckTileEquiv_rep, (deckTileEquiv d).injective.eq_iff,
    ← (deckAddress_injective d).eq_iff, ← Units.val_inj]
  rfl

/-- The finite correction table acts directly on deck labels. -/
noncomputable def motionDeck {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d) :
    Deck (d+2*a) → Deck d :=
  (deckTileEquiv d).symm ∘ motionAddress hg hd ∘ deckTileEquiv (d+2*a)

/-- On an integral representative the transported correction has exactly the
geometric output address produced by the full frame formula. -/
theorem motionDeck_rep {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d) (x : gamma 1) :
    deckTileEquiv d (motionDeck hg hd (x : Deck (d+2*a))) =
      tile d (correction hg (baseFrame x)) := by
  simp only [motionDeck,Function.comp_apply,Equiv.apply_symm_apply,deckTileEquiv_rep,
    motionAddress_tile]

end Cover.Frame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenNetworkIntervals
section
/-!
# Splitting charged cables into consecutive intervals

A prefix cut introduces two cables with the same endpoints. The local tables
recover the old bit word in its original order. Such cuts can be iterated
before choosing the groups to match, without changing the tensor or the
charged length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (firstWidth : N.Edge → ℕ)

/-- Keep the prefix and suffix of each cable on separate parallel cables. -/
def intervals : Network D P bits where
  Site := N.Site
  Edge := N.Edge ⊕ N.Edge
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src := Sum.elim N.src N.src
  dst := Sum.elim N.dst N.dst
  width := Sum.elim firstWidth fun e => N.width e - firstWidth e
  attach := N.attach
  position := N.position
  in_ball := N.in_ball

private def splitBit {a n : ℕ} (h : a ≤ n) : Fin n ≃ Fin a ⊕ Fin (n-a) :=
  (finCongr (Nat.add_sub_of_le h).symm).trans finSumFinEquiv.symm

variable {R : Type*}

/-- The new local tables concatenate the two intervals in their original order. -/
def intervalTables (h : ∀ e, firstWidth e ≤ N.width e) (table : N.Tables R) :
    (N.intervals firstWidth).Tables R := fun v a x =>
  table v (fun e k => Sum.elim (a ⟨.inl e.val, e.property⟩) (a ⟨.inr e.val, e.property⟩)
    (splitBit (h e.val) k)) x

private def intervalEquiv (h : ∀ e, firstWidth e ≤ N.width e) :
    (N.intervals firstWidth).Assignment ≃ N.Assignment where
  toFun a e k := Sum.elim (a (.inl e)) (a (.inr e)) (splitBit (h e) k)
  invFun a := fun
    | .inl e, k => a e ((splitBit (h e)).symm (.inl k))
    | .inr e, k => a e ((splitBit (h e)).symm (.inr k))
  left_inv a := by funext e k; cases e <;> simp only [Equiv.apply_symm_apply] <;> rfl
  right_inv a := by
    funext e k
    let split := splitBit (h e)
    have atPart (i : Fin (firstWidth e) ⊕ Fin (N.width e - firstWidth e)) :
        Sum.elim (fun z => a e (split.symm (.inl z))) (fun z => a e (split.symm (.inr z))) i =
          a e (split.symm i) := by cases i <;> rfl
    exact (atPart (split k)).trans (congrArg (a e) (split.symm_apply_apply k))

/-- The two intervals describe exactly one original cable assignment. -/
theorem value_intervals [CommSemiring R] (h : ∀ e, firstWidth e ≤ N.width e)
    (table : N.Tables R) (x : Ports bits) :
    (N.intervals firstWidth).value (N.intervalTables firstWidth h table) x = N.value table x := by
  unfold value
  exact Fintype.sum_equiv (N.intervalEquiv firstWidth h) _ _ fun _ => rfl

/-- Splitting widths preserves their total width-weighted length. -/
theorem cost_intervals (h : ∀ e, firstWidth e ≤ N.width e) :
    (N.intervals firstWidth).cost = N.cost := by
  unfold cost
  dsimp (config := { instances := true }) only [intervals]
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Sum.elim_inl, Sum.elim_inr, Nat.cast_sub (h e)]
  ring

end Crossing.Network

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenNetworkHost
section
/-!
# Charging an actual profile replacement in the product host

Only the selected, charged intervals are removed. The retained exterior
includes all old local and uncharged wires. Every hook and every wire of
the inserted profile (including its selectors) is added to the charge.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Crossing
open scoped BigOperators Classical

variable {H : Type*} [PseudoMetricSpace H] {D : ℕ} {P : Type*} {bits : P → ℕ}

/-- Total width-weighted length of the designated charged wires at their host sites. -/
noncomputable def chargedLength (N : Network D P bits) (place : N.Site → H)
    (charged : N.Edge → Bool) : ℝ :=
  ∑ e, if charged e then (N.width e : ℝ) * dist (place (N.src e)) (place (N.dst e)) else 0

/-- Cost of the selected old segments before a joint replacement. -/
noncomputable def selectedLength (N : Network D P bits) (place : N.Site → H)
    (S : Finset N.Edge) : ℝ :=
  ∑ e : ↥S, (N.width e.val : ℝ) * dist (place (N.src e.val)) (place (N.dst e.val))

/-- The actual retained endpoint of a hook. -/
noncomputable def oldEndpoint (N : Network D P bits) (S : Finset N.Edge) (place : N.Site → H)
    (i : N.CutPorts S) := place ((N.cut S).attach (.inr i))

/-- Charge every new hook and profile cable, and inherit the old mask on the exterior. -/
def profileCharges (N : Network D P bits) (S : Finset N.Edge)
    (G : Network D (N.CutPorts S) (N.cutWidths S)) (charged : N.Edge → Bool) :
    ((N.cut S).sew G).Edge → Bool :=
  Sum.elim (fun _ => true) (Sum.elim (fun e => charged e.val) (fun _ => true))

/-- Exact accounting for the network that computes a profile summand. -/
theorem chargedLength_replace (N : Network D P bits) (place : N.Site → H)
    (charged : N.Edge → Bool) (S : Finset N.Edge) (hc : ∀ e ∈ S, charged e = true)
    (G : Network D (N.CutPorts S) (N.cutWidths S)) (sites : G.Site → H) :
    chargedLength ((N.cut S).sew G) (Sum.elim place sites) (profileCharges N S G charged) =
      chargedLength N place charged - selectedLength N place S +
        (placedCost G sites + hookCost G sites (oldEndpoint N S place)) := by
  let old := fun e : N.Edge => if charged e then
    (N.width e : ℝ) * dist (place (N.src e)) (place (N.dst e)) else 0
  let sides : ↥S ⊕ {e : N.Edge // e ∉ S} ≃ N.Edge := Equiv.sumCompl (fun e => e ∈ S)
  have hsplit := sides.sum_comp old
  rw [Fintype.sum_sum_type] at hsplit
  change (∑ e : ↥S, old e.val) + (∑ e : {e : N.Edge // e ∉ S}, old e.val) = ∑ e, old e at hsplit
  have hsel : (∑ e : ↥S, old e.val) = selectedLength N place S := by
    unfold selectedLength
    exact Finset.sum_congr rfl fun e _ => by simp [old, hc e.val e.property]
  rw [hsel] at hsplit
  unfold chargedLength
  change (∑ e : N.CutPorts S ⊕ ({e : N.Edge // e ∉ S} ⊕ G.Edge), _) = _
  rw [Fintype.sum_sum_type]
  conv_lhs => rhs; rw [Fintype.sum_sum_type]
  change hookCost G sites (oldEndpoint N S place) +
    ((∑ e : {e : N.Edge // e ∉ S}, old e.val) + placedCost G sites) =
    (∑ e, old e) - selectedLength N place S + _
  linarith only [hsplit]

/-- A fractional profile saving (including its hooks) subtracts that same
fraction of the selected old length from the total charged length of the pack. -/
theorem chargedLength_replace_le (N : Network D P bits) (place : N.Site → H)
    (charged : N.Edge → Bool) (S : Finset N.Edge) (hc : ∀ e ∈ S, charged e = true)
    (G : Network D (N.CutPorts S) (N.cutWidths S)) (sites : G.Site → H)
    {ν : ℝ} (hs : placedCost G sites + hookCost G sites (oldEndpoint N S place) ≤
      (1 - ν) * selectedLength N place S) :
    chargedLength ((N.cut S).sew G) (Sum.elim place sites) (profileCharges N S G charged) ≤
      chargedLength N place charged - ν * selectedLength N place S := by
  rw [chargedLength_replace N place charged S hc]
  linarith only [hs]

end Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenSeedIntervalsNetwork
section
/-!
# Refining the bit intervals of a placed network

Every bit gets one band label. A parallel cable carries the bits of one band,
in their original order. Reassembly works for arbitrary local tables and
preserves width-weighted length for any inherited charge mask.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {J : Type} [Fintype J] (label : ∀ e, Fin (N.width e) → J)

/-- Old bit ordinals carried by a particular piece. -/
abbrev BandBits (e : N.Edge) (j : J) := {k : Fin (N.width e) // label e k = j}

/-- Split every old cable into its labelled pieces, retaining its sites. -/
noncomputable def bands : Network D P bits where
  Site := N.Site
  Edge := N.Edge × J
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src e := N.src e.1
  dst e := N.dst e.1
  width e := Fintype.card (N.BandBits label e.1 e.2)
  attach := N.attach
  position := N.position
  in_ball := N.in_ball

/-- Increasing numbering of the bits on one new cable. -/
noncomputable def bandOrder (e : N.Edge) (j : J) :
    Fin ((N.bands label).width (e,j)) ≃o N.BandBits label e j :=
  Fintype.orderIsoFinOfCardEq _ rfl

/-- A band's name and its local ordinal identify an old bit uniquely. -/
noncomputable def bandIndex (e : N.Edge) :
    (Σ j, Fin ((N.bands label).width (e,j))) ≃ Fin (N.width e) :=
  (Equiv.sigmaCongrRight fun j => (N.bandOrder label e j).toEquiv).trans
    (Equiv.sigmaFiberEquiv (label e))

/-- The pieces of a cable have its original total width. -/
theorem sum_bands_width (e : N.Edge) : ∑ j, (N.bands label).width (e,j) = N.width e := by
  simpa using Fintype.card_congr (N.bandIndex label e)

/-- Bijective reassembly of the parallel bands, with both ends using the same bit map. -/
noncomputable def bandAssignments : (N.bands label).Assignment ≃ N.Assignment where
  toFun a e k := let q := (N.bandIndex label e).symm k; a (e,q.1) q.2
  invFun a := fun ⟨e,j⟩ k => a e (N.bandIndex label e ⟨j,k⟩)
  left_inv a := by
    funext ⟨e,j⟩ k
    exact congrArg (fun q : Σ i, Fin ((N.bands label).width (e,i)) => a (e,q.1) q.2)
      ((N.bandIndex label e).symm_apply_apply ⟨j,k⟩)
  right_inv a := by
    funext e k
    exact congrArg (a e) ((N.bandIndex label e).apply_symm_apply k)

/-- An old tensor reads the original bits at its own incident cables. -/
noncomputable def bandTables {R : Type*} (table : N.Tables R) : (N.bands label).Tables R :=
  fun v a x => table v (fun e k => let q := (N.bandIndex label e.val).symm k
    a ⟨(e.val,q.1), e.property⟩ q.2) x

/-- Splitting the bands preserves contraction against every external assignment. -/
theorem value_bands {R : Type*} [CommSemiring R] (table : N.Tables R) (x : Ports bits) :
    (N.bands label).value (N.bandTables label table) x = N.value table x := by
  unfold value
  exact Fintype.sum_equiv (N.bandAssignments label) _ _ fun _ => rfl

/-- Every weight depending only on the old cable charges the same total after splitting. -/
theorem weighted_bands (weight : N.Edge → ℝ) :
    ∑ c : (N.bands label).Edge, ((N.bands label).width c : ℝ) * weight c.1 =
      ∑ e, (N.width e : ℝ) * weight e := by
  change (∑ c : N.Edge × J, _) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  change (∑ j, ((N.bands label).width (e,j) : ℝ) * weight e) = _
  exact (Finset.sum_mul _ _ _).symm.trans (congrArg (· * weight e) (by exact_mod_cast N.sum_bands_width label e))

/-- The inherited old charge mask preserves charged length in any metric placement. -/
theorem chargedLength_bands {H : Type*} [PseudoMetricSpace H] (place : N.Site → H)
    (charged : N.Edge → Bool) :
    Epoch.chargedLength (N.bands label) place (fun c => charged c.1) =
      Epoch.chargedLength N place charged := by
  unfold Epoch.chargedLength
  simpa only [bands, mul_ite, mul_zero] using N.weighted_bands label
    (fun e => if charged e then dist (place (N.src e)) (place (N.dst e)) else 0)

end Crossing.Network

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochGeodesic
section
/-!
# Actual oriented geodesic segments in the hyperbolic host

Every endpoint pair determines a geodesic with its midpoint as origin and
oppositely oriented ends. This file proves the assertion in the upper
half-plane using spatial hyperboloid coordinates. Equal radial distances
and equality in the triangle inequality force the two spatial vectors
to be negatives of each other.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Real UpperHalfPlane

/-- Affine orientation-preserving isometry sending the standard point to `c`. -/
noncomputable def shiftFactor (c z : UpperHalfPlane) : UpperHalfPlane :=
  c.re +ᵥ ((⟨c.im, c.im_pos⟩ : {y : ℝ // 0 < y}) • z)

/-- Inverse affine isometry from the local frame at `c` to the standard frame. -/
noncomputable def unshiftFactor (c z : UpperHalfPlane) : UpperHalfPlane :=
  ⟨⟨(z.re - c.re) / c.im, z.im / c.im⟩, div_pos z.im_pos c.im_pos⟩

/-- Translation to the representative center is an isometry in one factor. -/
theorem shiftFactor_isometry (c : UpperHalfPlane) : Isometry (shiftFactor c) :=
  (isometry_real_vadd c.re).comp (isometry_pos_mul ⟨c.im,c.im_pos⟩)

/-- The inverse affine placement recovers every upper-half-plane point. -/
theorem shiftFactor_unshift (c z : UpperHalfPlane) : shiftFactor c (unshiftFactor c z) = z := by
  apply ext_re_im
  · rw [shiftFactor, vadd_re, pos_real_re]
    change c.re + c.im * ((z.re-c.re) / c.im) = z.re
    field_simp; ring
  · rw [shiftFactor, vadd_im, pos_real_im]
    change c.im * (z.im / c.im) = z.im
    field_simp

/-- The shifted hyperboloid origin is the specified center. -/
theorem shiftFactor_chart_origin (c : UpperHalfPlane) : shiftFactor c (tangentChart 0) = c := by
  apply ext_re_im <;> simp [shiftFactor, tangentChart, timeCoord, vadd_re, pos_real_re, vadd_im, pos_real_im]

/-- Recover the spatial coordinates of an arbitrary upper-half-plane point. -/
noncomputable def spatialCoords (z : UpperHalfPlane) : ℂ :=
  ⟨z.re / z.im, (z.re^2 + z.im^2 - 1) / (2*z.im)⟩

/-- The spatial chart covers the full upper half-plane. -/
theorem tangentChart_spatialCoords (z : UpperHalfPlane) : tangentChart (spatialCoords z) = z := by
  let x := z.re
  let y := z.im
  have hy : 0 < y := z.im_pos
  have htime : timeCoord (spatialCoords z) = (x^2+y^2+1)/(2*y) := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    change √(1 + (x / y)^2 + ((x^2+y^2-1)/(2*y))^2)^2 = _
    rw [sq_sqrt (by positivity)]
    field_simp; ring
  have hd : timeCoord (spatialCoords z) - (spatialCoords z).im = 1/y := by
    rw [htime]; change _ - (x^2+y^2-1)/(2*y) = _; field_simp; ring
  apply ext_re_im
  · change (x/y) / (timeCoord (spatialCoords z) - (spatialCoords z).im) = x
    rw [hd]; field_simp
  · change 1 / (timeCoord (spatialCoords z) - (spatialCoords z).im) = y
    rw [hd, one_div_one_div]

private theorem tangentChart_radial (v : ℂ) :
    tangentLine (unitDirection v) (arsinh ‖v‖) = tangentChart v := by
  rw [tangentLine, sinh_arsinh, norm_smul_unitDirection]

private theorem factor_dist_radius (v : ℂ) :
    dist (tangentChart 0) (tangentChart v) = arsinh ‖v‖ := by
  have h := dist_tangentLine (unitDirection v) (unitDirection_norm _) 0 (arsinh ‖v‖)
  rw [tangentChart_radial, show tangentLine (unitDirection v) 0 = tangentChart 0 by simp [tangentLine]] at h
  simpa [abs_of_nonneg (arsinh_nonneg_iff.mpr (norm_nonneg v))] using h

private theorem factor_midpoint (a b : UpperHalfPlane) :
    ∃ c, dist c a = dist a b / 2 ∧ dist c b = dist a b / 2 := by
  let v := spatialCoords (unshiftFactor a b)
  let u := unitDirection v
  let r := arsinh ‖v‖
  have hr : 0 ≤ r := arsinh_nonneg_iff.mpr (norm_nonneg _)
  have ha : shiftFactor a (tangentLine u 0) = a := by simpa [tangentLine] using shiftFactor_chart_origin a
  have hb : shiftFactor a (tangentLine u r) = b := by
    rw [show tangentLine u r = tangentChart v from tangentChart_radial v]
    rw [show tangentChart v = unshiftFactor a b from tangentChart_spatialCoords _, shiftFactor_unshift]
  have hi : Isometry (fun t => shiftFactor a (tangentLine u t)) :=
    (shiftFactor_isometry a).comp (Isometry.of_dist_eq (fun x y => dist_tangentLine u (unitDirection_norm v) x y))
  have hd : dist a b = r := by rw [← ha, ← hb, hi.dist_eq 0 r, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hr]
  refine ⟨shiftFactor a (tangentLine u (r/2)), ?_, ?_⟩
  · rw [hd]
    calc
      _ = dist (shiftFactor a (tangentLine u (r/2))) (shiftFactor a (tangentLine u 0)) := by rw [ha]
      _ = _ := by rw [hi.dist_eq (r/2) 0,Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  · rw [hd,← hb,hi.dist_eq (r/2) r,Real.dist_eq,abs_of_nonpos (by linarith)]; ring

private theorem antipodal_of_radial_dist {v w : ℂ} {s : ℝ}
    (hv : dist (tangentChart 0) (tangentChart v) = s)
    (hw : dist (tangentChart 0) (tangentChart w) = s)
    (hvw : dist (tangentChart v) (tangentChart w) = 2*s) : v = -w := by
  have ht (x : ℂ) (h : dist (tangentChart 0) (tangentChart x) = s) : timeCoord x = cosh s := by
    rw [← h, cosh_dist_tangentChart]
    simp [timeCoord]
  have hdot := cosh_dist_tangentChart v w
  rw [hvw, ht v hv, ht w hw, cosh_two_mul, cosh_sq'] at hdot
  have hs (x : ℂ) (h : dist (tangentChart 0) (tangentChart x) = s) :
      x.re ^ 2 + x.im ^ 2 = sinh s ^ 2 := by
    rw [factor_dist_radius] at h
    rw [← h, sinh_arsinh, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hsum : (v.re+w.re)^2 + (v.im+w.im)^2 = 0 := by
    nlinarith only [hs v hv, hs w hw, hdot, cosh_sq' s]
  apply Complex.ext <;> simp only [Complex.neg_re,Complex.neg_im]
  · nlinarith only [hsum, sq_nonneg (v.im+w.im)]
  · nlinarith only [hsum, sq_nonneg (v.re+w.re)]

/-- Any oriented factor segment has opposite endpoints on one unit-speed
geodesic through a common midpoint. This includes the zero-length case. -/
theorem exists_factor_midpoint_line (a b : UpperHalfPlane) :
    ∃ (c : UpperHalfPlane) (u : ℂ), ‖u‖ = 1 ∧
      shiftFactor c (tangentLine u (-(dist a b / 2))) = a ∧
      shiftFactor c (tangentLine u (dist a b / 2)) = b := by
  obtain ⟨c,ha,hb⟩ := factor_midpoint a b
  let v := spatialCoords (unshiftFactor c a)
  let w := spatialCoords (unshiftFactor c b)
  have hva : shiftFactor c (tangentChart v) = a := by dsimp only [v]; rw [tangentChart_spatialCoords,shiftFactor_unshift]
  have hwb : shiftFactor c (tangentChart w) = b := by dsimp only [w]; rw [tangentChart_spatialCoords,shiftFactor_unshift]
  have hv : dist (tangentChart 0) (tangentChart v) = dist a b / 2 := by
    rw [← (shiftFactor_isometry c).dist_eq,shiftFactor_chart_origin,hva,ha]
  have hw : dist (tangentChart 0) (tangentChart w) = dist a b / 2 := by
    rw [← (shiftFactor_isometry c).dist_eq,shiftFactor_chart_origin,hwb,hb]
  have hvw : dist (tangentChart v) (tangentChart w) = 2*(dist a b / 2) := by
    rw [← (shiftFactor_isometry c).dist_eq, hva, hwb]; ring
  have hanti := antipodal_of_radial_dist hv hw hvw
  rw [factor_dist_radius] at hw
  refine ⟨c, unitDirection w,unitDirection_norm _,?_,?_⟩
  · rw [← hw, tangentLine, sinh_neg, sinh_arsinh, _root_.neg_smul, norm_smul_unitDirection, ← hanti, hva]
  · rw [← hw, tangentChart_radial, hwb]

end Epoch

end BorderVNP
end Computability
end OAI
end
