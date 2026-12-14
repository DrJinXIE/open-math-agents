-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0214
import OAI.Computability.BorderVNP.CoverFrameTangentAngle
import OAI.Fused.B0108x0
import OAI.Fused.B0102x1
import OAI.Computability.BorderVNP.CoverHeckeDensity
import OAI.Computability.BorderVNP.CoverHeckeDenominators
import OAI.Fused.B0176
import OAI.Fused.B0017
import OAI.Fused.B0103x4
import OAI.Fused.B0026

-- SOURCE OAI.Computability.BorderVNP.CoverConfigurationLaw
section
/-!
# Actual product-frame law for one ordered speed tuple

Each component contributes its base-tile position and physical angle; the
spin parameter is squared on passage to tangent directions. The independent
product of these coordinates splits into independent positions and angles.
The uniform permutation of the component speeds then gives the invariant
configuration law of the canonical bins.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open MeasureTheory Set Filter Hecke Epoch
open scoped Topology ENNReal Classical

variable {I : Type*} [Fintype I]

/-- Normalized law of centers in the product of the tie-resolved position tiles. -/
noncomputable def productPositions (I : Type*) [Fintype I] : Measure (HyperbolicHost I) :=
  (Measure.pi (fun _ : I => positionLaw 0)).map (WithLp.toLp 2)

instance (I : Type*) [Fintype I] : IsProbabilityMeasure (productPositions I) :=
  (Measure.isProbabilityMeasure_map_iff ((WithLp.measurable_toLp 2 _).aemeasurable)).mpr inferInstance

/-- The single factor contributes a base-tile position and the physical unit tangent angle. -/
noncomputable def positionAngle (q : Cosets (lattice 1)) : UpperHalfPlane × Circle :=
  let z := frameCoordinates (quotientRepresentative q)
  (z.1,z.2^2)

/-- The spin-to-angle map retains the product Haar law. -/
theorem positionAngle_preserving :
    MeasurePreserving positionAngle baseHaar ((positionLaw 0).prod angularHaar) :=
  (physicalAngle_preserving 0).comp quotient_coordinates_preserving

/-- Chart for a fixed ordered speed tuple in the full product host. -/
noncomputable def segmentChart (speed : I → ℝ) (p : Equiv.Perm I) (q : I → Cosets (lattice 1)) :
    HyperbolicHost I × PiLp 2 (fun _ : I => ℂ) :=
  (WithLp.toLp 2 (fun i => (positionAngle (q i)).1), fromAngles speed p (fun i => (positionAngle (q i)).2))

omit [Fintype I] in
private theorem fromAngles_continuous (speed : I → ℝ) (p : Equiv.Perm I) :
    Continuous (fromAngles speed p) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  exact (continuous_const_smul (speed (p i))).comp (continuous_subtype_val.comp (continuous_apply i))

/-- Ideal law for a specified permutation before averaging over permutations. -/
noncomputable def classLaw (speed : I → ℝ) (p : Equiv.Perm I) :=
  (productPositions I).prod ((Measure.pi (fun _ : I => angularHaar)).map (fromAngles speed p))

/-- Recovery of the whole configuration from independent quotient Haar frames. -/
theorem segmentChart_preserving (speed : I → ℝ) (p : Equiv.Perm I) :
    MeasurePreserving (segmentChart speed p) (Measure.pi (fun _ : I => baseHaar)) (classLaw speed p) := by
  have each := measurePreserving_pi (fun _ : I => baseHaar)
    (fun _ => (positionLaw 0).prod angularHaar) (fun _ => positionAngle_preserving)
  have split := measurePreserving_arrowProdEquivProdArrow UpperHalfPlane Circle I
    (fun _ => positionLaw 0) (fun _ => angularHaar)
  have base : MeasurePreserving (WithLp.toLp 2 : (I → UpperHalfPlane) → HyperbolicHost I)
      (Measure.pi (fun _ : I => positionLaw 0)) (productPositions I) :=
    ⟨WithLp.measurable_toLp _ _,rfl⟩
  have dir : MeasurePreserving (fromAngles speed p) (Measure.pi (fun _ : I => angularHaar))
      ((Measure.pi (fun _ : I => angularHaar)).map (fromAngles speed p)) :=
    ⟨(fromAngles_continuous speed p).measurable,rfl⟩
  exact (base.prod dir).comp (split.comp each)

/-- The segment chart is continuous away from the finite union of factor seams. -/
theorem segmentChart_ae_continuous (speed : I → ℝ) (p : Equiv.Perm I) :
    ∀ᵐ q ∂Measure.pi (fun _ : I => baseHaar), ContinuousAt (segmentChart speed p) q := by
  have h (i : I) : ∀ᵐ q ∂Measure.pi (fun _ : I => baseHaar), ContinuousAt quotientRepresentative (q i) :=
    (Measure.quasiMeasurePreserving_eval _ i).ae quotientRepresentative_ae_continuous
  filter_upwards [Filter.eventually_all.mpr h] with q hq
  have each (i : I) : ContinuousAt (fun r : I → Cosets (lattice 1) => positionAngle (r i)) q := by
    have hc : ContinuousAt (fun r : I → Cosets (lattice 1) => frameCoordinates (quotientRepresentative (r i))) q :=
      frameCoordinates.continuous.continuousAt.comp
        ((hq i).comp (f := fun r : I → Cosets (lattice 1) => r i) (continuous_apply i).continuousAt)
    exact hc.fst.prodMk (hc.snd.pow 2)
  exact ((PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.mpr fun i => (each i).fst)).prodMk
    ((fromAngles_continuous speed p).continuousAt.comp (continuousAt_pi.mpr fun i => (each i).snd))

private theorem mixed_product {X Y J : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype J] (loc : Measure X) (m : J → Measure Y) [∀ j, SFinite (m j)] (c : ℝ≥0∞) :
    loc.prod (c • ∑ j, m j) = c • ∑ j, loc.prod (m j) := by
  rw [← Measure.sum_fintype m, ← Measure.sum_fintype (fun j => loc.prod (m j))]
  rw [Measure.prod_smul_right, Measure.prod_sum_right]

/-- Averaging the ordered speed tuple produces exactly the ideal joint law. -/
theorem jointLaw_eq_mixture (speed : I → ℝ) :
    (productPositions I).prod (idealDirectionLaw speed) =
      (Fintype.card (Equiv.Perm I) : ℝ≥0∞)⁻¹ • ∑ p, classLaw speed p := by
  let m (p : Equiv.Perm I) := (Measure.pi (fun _ : I => angularHaar)).map (fromAngles speed p)
  have (p : Equiv.Perm I) : IsFiniteMeasure (m p) := by unfold m; infer_instance
  exact mixed_product (productPositions I) m _

/-- Null boundaries of canonical bins are null in every permutation component. -/
theorem class_frontier_null (speed : I → ℝ) (p : Equiv.Perm I)
    {B : Set (HyperbolicHost I × PiLp 2 (fun _ : I => ℂ))}
    (hn : ((productPositions I).prod (idealDirectionLaw speed)) (frontier B) = 0) :
    classLaw speed p (frontier B) = 0 := by
  rw [jointLaw_eq_mixture, Measure.smul_apply, smul_eq_mul, mul_eq_zero] at hn
  have hsum := hn.resolve_left (ENNReal.inv_ne_zero.mpr (by simp))
  rw [Measure.finsetSum_apply, Finset.sum_eq_zero_iff] at hsum
  exact hsum p (Finset.mem_univ _)

end Cover.Frame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverPackBins
section
/-!
# Actual pack-motion means in the product host

The averaging length can be selected once for a finite catalog of ordered
segment speeds and relative bin tests, before the cover level or any pack
widths are given. Independent uniform deck post-translations divide each
relative bin probability by the exact number of product tiles. Thus the
total error over tile addresses does not grow with the depth.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open MeasureTheory Hecke Epoch Set Finset Filter
open scoped Classical Topology ENNReal BoundedContinuousFunction

/-- The finite Hecke alphabet used in an actual motion word. -/
abbrev Letters := Cosets (intersection (lattice 1) elliptic)

/-- Enumerate the finite branch alphabet of the actual quaternion correspondence. -/
noncomputable instance letterFintype : Fintype Letters := @Fintype.ofFinite _ finite_elliptic_indices.1

private theorem baseHaar_stationary (f : Cosets (lattice 1) →ᵇ ℝ) :
    ∫ x, operator (lattice 1) elliptic f x ∂baseHaar = ∫ x, f x ∂baseHaar := by
  let : Fintype (Cosets (intersection (lattice 1) elliptic⁻¹)) := @Fintype.ofFinite _ finite_elliptic_indices.2
  have hi : Integrable f baseHaar := f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact Hecke.integral_average (lattice 1) _ elliptic (exact_position_frame_tile 0).1
    (exact_position_frame_tile 0).2 (positionFrameTile_mass 0) _ f.continuous.measurable hi

variable {I : Type*} [Fintype I]

/-- The probability of one relative bin and one tile under the actual finite motion choices. -/
noncomputable def actualBinMass {d n : ℕ} (speed : I → ℝ) (B : Set (HyperbolicHost I × PiLp 2 (fun _ : I => ℂ)))
    (x : Equiv.Perm I → I → SL) (carry : Equiv.Perm I → ProductSample (lattice 1) elliptic I n → I → Deck d)
    (h : I → Deck d) : ℝ :=
  ∑ s : PackSample (lattice 1) elliptic I d n, (packWeight (lattice 1) elliptic s : ℝ) *
    if shiftedAddress s.2.2 (carry s.1 s.2.1) = h then
      ((segmentChart speed s.1) ⁻¹' B).indicator 1 (productPoint (lattice 1) elliptic n (x s.1) s.2.1)
    else 0

private theorem real_jointLaw (speed : I → ℝ) (B : Set (HyperbolicHost I × PiLp 2 (fun _ : I => ℂ))) :
    ((productPositions I).prod (idealDirectionLaw speed)).real B =
      (Fintype.card (Equiv.Perm I) : ℝ)⁻¹ * ∑ p, (classLaw speed p).real B := by
  have hfin (p : Equiv.Perm I) : IsFiniteMeasure (classLaw speed p) := by
    dsimp [classLaw]; infer_instance
  simp only [Measure.real_def,jointLaw_eq_mixture,Measure.smul_apply,smul_eq_mul,
    Measure.finsetSum_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun p _ => measure_ne_top (classLaw speed p) B)]

/-- Uniform per-address estimate for all source segment types and all levels. An arbitrary
dependence of the carry on the source address, relative frame, and motion words is allowed. -/
theorem pack_address_error {T J : Type*} [Finite T] [Finite J] (speed : T → I → ℝ)
    (B : T → J → Set (HyperbolicHost I × PiLp 2 (fun _ : I => ℂ))) (hB : ∀ t j, MeasurableSet (B t j))
    (hn : ∀ t j, ((productPositions I).prod (idealDirectionLaw (speed t))) (frontier (B t j)) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t j d (x : Equiv.Perm I → I → SL)
      (carry : Equiv.Perm I → ProductSample (lattice 1) elliptic I n → I → Deck d) (h : I → Deck d),
      |actualBinMass (speed t) (B t j) x carry h -
        ((productPositions I).prod (idealDirectionLaw (speed t))).real (B t j) / Fintype.card (I → Deck d)| <
        ε / Fintype.card (I → Deck d) := by
  have hd : Dense (Subgroup.closure ((lattice 1 : Set SL) ∪ {elliptic}) : Set SL) := by
    simpa only [Set.union_singleton] using dense_generated
  have he := product_chart_bin_estimate (lattice 1) elliptic baseHaar baseHaar_stationary hd
    (T := T × Equiv.Perm I) (fun a => segmentChart (speed a.1) a.2) (fun a => classLaw (speed a.1) a.2)
    (fun a => segmentChart_preserving _ _) (fun a => segmentChart_ae_continuous _ _)
    (fun a j => B a.1 j) (fun a j => hB a.1 j) (fun a j => class_frontier_null _ _ (hn a.1 j)) hε
  filter_upwards [he] with n hnear t j d x carry h
  let P (p : Equiv.Perm I) := (productLaw (lattice 1) elliptic n (x p)).toMeasure.real
    (segmentChart (speed t) p ⁻¹' B t j)
  let Q (p : Equiv.Perm I) := (classLaw (speed t) p).real (B t j)
  let k : ℝ := Fintype.card (Equiv.Perm I)
  let v : ℝ := Fintype.card (I → Deck d)
  have hk : 0 < k := by dsimp [k]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hsum : |∑ p, (P p-Q p)| < k*ε := by
    apply (abs_sum_le_sum_abs _ _).trans_lt
    have hall : ∀ p : Equiv.Perm I, |P p-Q p| < ε := fun p => hnear (t,p) j (x p)
    simpa [k, nsmul_eq_mul] using Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun p _ => hall p)
  have hmass : actualBinMass (speed t) (B t j) x carry h = (k*v)⁻¹ * ∑ p, P p :=
    pack_single_address_mean (lattice 1) elliptic x carry h _ (fun p => (hB t j).preimage
      (segmentChart_preserving (speed t) p).measurable)
  rw [hmass,real_jointLaw]
  change |(k*v)⁻¹ * ∑ p, P p - k⁻¹ * (∑ p, Q p) / v| < ε/v
  rw [show (k*v)⁻¹ * ∑ p, P p - k⁻¹ * (∑ p, Q p) / v =
    (∑ p, (P p-Q p))/(k*v) from by rw [Finset.sum_sub_distrib]; field_simp,
    abs_div, abs_of_pos (mul_pos hk hv), div_lt_div_iff₀ (mul_pos hk hv) hv]
  nlinarith only [mul_lt_mul_of_pos_right hsum hv]

/-- Summing the per-address errors over the entire growing cover gives a variation
bound that depends only on the fixed number of crossing directions. -/
theorem pack_bin_variation {T B : Type*} [Finite T] [Fintype B] (D : ℕ) (hD : 0 < D)
    (speed : T → I → ℝ) (code : T → (HyperbolicHost I × PiLp 2 (fun _ : I => ℂ)) → B)
    (hB : ∀ t b, MeasurableSet (code t ⁻¹' {b}))
    (hn : ∀ t b, ((productPositions I).prod (idealDirectionLaw (speed t)))
      (frontier (code t ⁻¹' {b})) = 0) :
    ∀ᶠ n in atTop, ∀ t d (x : Equiv.Perm I → I → SL)
      (carry : Equiv.Perm I → ProductSample (lattice 1) elliptic I n → I → Deck d),
      (∑ a : (I → Deck d) × B, |actualBinMass (speed t) (code t ⁻¹' {a.2}) x carry a.1 -
        ((productPositions I).prod (idealDirectionLaw (speed t))).real (code t ⁻¹' {a.2}) /
          Fintype.card (I → Deck d)|) ≤ 1 / (2*(D:ℝ)) := by
  let b : ℝ := Fintype.card B
  let δ := 1 / ((2*(D:ℝ))*(b+1))
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hp : 0 < (D:ℝ) := by exact_mod_cast hD
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have err := pack_address_error speed (fun t b => code t ⁻¹' {b}) hB hn hδ
  filter_upwards [err] with n he t d x carry
  let v : ℝ := Fintype.card (I → Deck d)
  have hv : 0 < v := by dsimp [v]; positivity
  calc
    _ ≤ ∑ _a : (I → Deck d) × B, δ/v := Finset.sum_le_sum fun a _ => (he t a.2 d x carry a.1).le
    _ = b * δ := by simp [v,b,Fintype.card_prod, nsmul_eq_mul]; field_simp
    _ ≤ _ := by dsimp [δ]; field_simp; linarith

end Cover.Frame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPackHeckeLaw
section
/-!
# Marginal counts of the actual quaternion and deck motions

One sample chooses a speed permutation, a Hecke word in each factor, and a
uniform deck post-translation. The same sample moves every cable in its pack.
The bin tag of a particular charged cable uses its own source frame and carry.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PackMotions

open Cover Cover.Frame Hecke Epoch Crossing MeasureTheory Set
open scoped Classical BigOperators

variable {D copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} {B I : Type} [Fintype I]
variable (input : Fin copies → Pack D P bits K) (charged : ∀ i, (input i).layout.Edge → Bool)
variable {depth n : ℕ}

/-- Real probability used for each whole-pack sample, identical for all input copies. -/
noncomputable def sampleProb (depth n : ℕ) (_i : Fin copies) (s : PackSample (lattice 1) elliptic I depth n) : ℝ :=
  (packWeight (lattice 1) elliptic s : ℝ)

/-- The finite weights used on each pack are positive and normalized. -/
theorem sampleProb_probability (depth n : ℕ) (i : Fin copies) :
    (∀ s, 0 < sampleProb (I := I) depth n i s) ∧ ∑ s, sampleProb (I := I) depth n i s = 1 := by
  unfold sampleProb
  constructor
  · intro s
    exact_mod_cast packWeight_pos (lattice 1) elliptic s
  · exact_mod_cast sum_packWeight (lattice 1) elliptic (I := I) depth n

variable (speed : Active input charged → I → ℝ)
variable (code : Active input charged → HyperbolicHost I × PiLp 2 (fun _ : I => ℂ) → B)
variable (frame : Active input charged → Equiv.Perm I → I → SL)
variable (carry : Active input charged → Equiv.Perm I → ProductSample (lattice 1) elliptic I n → I → Deck depth)

/-- The moved cable's actual destination deck address and relative configuration bin. -/
noncomputable def sampleAddress (w : Active input charged) (s : PackSample (lattice 1) elliptic I depth n) :
    (I → Deck depth) × B :=
  (shiftedAddress s.2.2 (carry w s.1 s.2.1),
    code w (segmentChart (speed w) s.1 (productPoint (lattice 1) elliptic n (frame w s.1) s.2.1)))

/-- The sample tags precisely the active old cables. -/
noncomputable def sampledBin (i : Fin copies) (s : PackSample (lattice 1) elliptic I depth n)
    (e : (input i).layout.Edge) : Option ((I → Deck depth) × B) :=
  if h : charged i e then some (sampleAddress input charged speed code frame carry ⟨i,e,h⟩ s) else none

omit [Fintype I] in
/-- Sampling preserves the old charge mask, including frozen cables. -/
theorem sampledBin_mask (i : Fin copies) (s : PackSample (lattice 1) elliptic I depth n)
    (e : (input i).layout.Edge) : (sampledBin input charged speed code frame carry i s e).isSome = charged i e := by
  cases hc : charged i e <;> simp [sampledBin, hc]

/-- A charged cable's exact sample law is the geometric address mass from the Hecke estimate. -/
theorem finiteWireLaw_eq_actualBinMass (w : Active input charged) (a : (I → Deck depth) × B) :
    finiteWireLaw input charged (sampledBin input charged speed code frame carry) (sampleProb depth n) w a =
      actualBinMass (speed w) ((code w) ⁻¹' {a.2}) (frame w) (carry w) a.1 := by
  unfold finiteWireLaw actualBinMass
  apply Finset.sum_congr rfl
  intro s _
  let tag := shiftedAddress s.2.2 (carry w s.1 s.2.1)
  let x := segmentChart (speed w) s.1 (productPoint (lattice 1) elliptic n (frame w s.1) s.2.1)
  have htag : sampledBin input charged speed code frame carry w.1 s w.2.val =
      some (tag,code w x) := by simp [sampledBin,w.2.property]; rfl
  rw [htag]
  simp only [Option.some.injEq, Set.indicator_apply, Set.mem_preimage,
    Set.mem_singleton_iff, Pi.one_apply, mul_ite, mul_one, mul_zero]
  change (if (tag, code w x) = a then _ else 0) =
    if tag = a.1 then if code w x = a.2 then _ else 0 else 0
  rcases a with ⟨t,b⟩
  by_cases ht : tag = t <;> by_cases hx : code w x = b <;> simp [ht,hx,sampleProb]

end Shortening.PackMotions

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDeckMeanSamples
section
/-! # Clearing the actual finite Hecke candidate law

The motion-word tuple and permutation have a rational distribution fixed
before the deck depth. A full pack sample adds an independently uniform
deck translation. Integerizing the nondeck distribution therefore introduces
only one depth-independent denominator in addition to the product deck order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckMean

open BorderVNP.Cover BorderVNP.Hecke
open scoped Classical

variable {G I : Type*} [Group G] (Γ : Subgroup G) (z : G)
variable [Fintype (Cosets (intersection Γ z))] [Fintype I]

/-- The finite pack candidate before any deck translation is chosen. -/
abbrev MotionCandidate (I : Type*) (n : ℕ) := Equiv.Perm I × ProductSample Γ z I n

/-- Exact probability of the candidate's uniform permutation and independently
sampled Hecke words. -/
noncomputable def motionProbability {n : ℕ} (c : MotionCandidate Γ z I n) : ℚ :=
  productWeight Γ z n c.2 / Fintype.card (Equiv.Perm I)

/-- Every actual permutation and word tuple has positive rational probability. -/
theorem motionProbability_pos {n : ℕ} (c : MotionCandidate Γ z I n) : 0 < motionProbability Γ z c :=
  div_pos (productWeight_pos Γ z n _) (by positivity)

/-- The nondeck candidate weights alone sum to one. -/
theorem sum_motionProbability (n : ℕ) :
    ∑ c : MotionCandidate Γ z I n, motionProbability Γ z c = 1 := by
  simp only [motionProbability,Fintype.sum_prod_type,← Finset.sum_div,sum_productWeight,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hp : (Fintype.card (Equiv.Perm I) : ℚ) ≠ 0 := by positivity
  field_simp

/-- The pack law is the product of the finite nondeck probability and the
uniform probability of the specified product deck translation. -/
theorem packWeight_factor {d n : ℕ} (s : PackSample Γ z I d n) :
    packWeight Γ z s = motionProbability Γ z (s.1,s.2.1) / Fintype.card (I → Deck d) := by
  simp only [packWeight,motionProbability,div_eq_mul_inv,mul_inv_rev]
  ring

/-- The actual uniform posttranslation moves old tile `h⁻¹*x` into tile `x`.
Averaging all pack samples gives the exact rational mean used by the scan. -/
theorem pack_mean_eq {B : Type*} {d n : ℕ}
    (counts : MotionCandidate Γ z I n → B → (I → Deck d) → ℕ) (b : B) (x : I → Deck d) :
    (∑ s : PackSample Γ z I d n, packWeight Γ z s *
      (counts (s.1,s.2.1) b (s.2.2⁻¹*x) : ℚ)) =
      mean (motionProbability Γ z) counts b x := by
  simp only [packWeight_factor,mean,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro π _
  apply Finset.sum_congr rfl
  intro w _
  let c : MotionCandidate Γ z I n := (π,w)
  have hi : (∑ h : I → Deck d, (counts c b (h⁻¹*x) : ℚ)) =
      ∑ h : I → Deck d, (counts c b (h*x) : ℚ) :=
    Equiv.sum_comp (Equiv.inv _) (fun h => (counts c b (h*x) : ℚ))
  change (∑ h : I → Deck d, (motionProbability Γ z c / _) * (counts c b (h⁻¹*x) : ℚ)) = _
  rw [← Finset.mul_sum,hi]
  ring

/-- The actual pack expectation after enumerating the finite nondeck catalog
by physical row indices. -/
theorem indexed_pack_mean_eq {B : Type*} {d n m : ℕ}
    (index : Fin m ≃ MotionCandidate Γ z I n)
    (counts : Fin m → B → (I → Deck d) → ℕ) (b : B) (x : I → Deck d) :
    (∑ s : PackSample Γ z I d n, packWeight Γ z s *
      (counts (index.symm (s.1,s.2.1)) b (s.2.2⁻¹*x) : ℚ)) =
      mean (fun j => motionProbability Γ z (index j)) counts b x := by
  rw [pack_mean_eq Γ z (fun c => counts (index.symm c))]
  unfold mean
  simpa only [index.symm_apply_apply] using (Equiv.sum_comp index (fun c =>
    motionProbability Γ z c * ((∑ h, (counts (index.symm c) b (h*x) : ℚ)) / Fintype.card (I → Deck d)))).symm

/-- Reindex the quaternion pack candidates by the finite array used by the
Boolean circuit. The same natural numerators and denominator work at every
depth, including in the full pack probability. -/
theorem quaternion_candidate_numerators {n m : ℕ}
    (index : Fin m ≃ MotionCandidate (Cover.Frame.lattice 1) Cover.Frame.elliptic I n) :
    ∃ (P : ℕ) (pnum : Fin m → ℕ), 0 < P ∧ ∑ j, pnum j = P ∧
      (∀ j, pnum j ≤ P) ∧
      (∀ j, motionProbability (Cover.Frame.lattice 1) Cover.Frame.elliptic (index j) = (pnum j : ℚ)/P) ∧
      ∀ (d : ℕ) (j : Fin m) (h : I → Deck d),
        packWeight (Cover.Frame.lattice 1) Cover.Frame.elliptic ((index j).1,(index j).2,h) =
          (pnum j : ℚ) / (P * Fintype.card (I → Deck d) : ℕ) := by
  let prob (j : Fin m) := motionProbability (Cover.Frame.lattice 1) Cover.Frame.elliptic (index j)
  have hs : ∑ j, prob j = 1 :=
    (Equiv.sum_comp index _).trans (sum_motionProbability (Cover.Frame.lattice 1) Cover.Frame.elliptic n)
  obtain ⟨P,pnum,hP,hS,he,hbound⟩ := common_probability_denominator prob
    (fun j => (motionProbability_pos _ _ (index j)).le) hs
  refine ⟨P,pnum,hP,hS,hbound,he,?_⟩
  intro d j h
  rw [packWeight_factor]
  change prob j / _ = _
  rw [he,Nat.cast_mul,div_div]

end PackedDeckMean

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPackCatalogMean
section
/-!
# Half-mean coverage from a finite catalog of segment types

The type tag records the length and ordered speed tuple; direction bins may
have different cardinalities for different types. The averaging length is
chosen for the whole finite catalog before the cover level, the input
networks, their widths and all carried deck addresses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PackMotions

open Crossing Epoch Cover Cover.Frame Hecke MeasureTheory Set Filter Packing
open scoped Classical BigOperators Topology

universe u v

variable {D : ℕ} [NeZero D] {I T : Type} [Fintype I] [Fintype T]
variable {B : T → Type} [∀ t, Fintype (B t)]
variable (speed : T → I → ℝ) (radiusLength : T → ℝ)
variable (code : ∀ t, HyperbolicHost I × PiLp 2 (fun _ : I => ℂ) → B t)
variable (perm : ∀ t, Fin D → Equiv.Perm (B t))

/-- Public relative address includes the old segment's geometric type. -/
def catalogCode (t : T) (x : HyperbolicHost I × PiLp 2 (fun _ : I => ℂ)) : Σ t, B t :=
  ⟨t, code t x⟩

/-- The crossing-direction permutation retains both the destination tile and the length tag. -/
def catalogPerm (depth : ℕ) (j : Fin D) : Equiv.Perm ((I → Deck depth) × (Σ t, B t)) :=
  (Equiv.refl _).prodCongr (Equiv.sigmaCongrRight fun t => perm t j)

/-- Length field in the tagged public address. -/
def catalogLength (depth : ℕ) (a : (I → Deck depth) × (Σ t, B t)) : ℝ := radiusLength a.2.1

omit [Fintype I] [Fintype T] [∀ t, Fintype (B t)] in
private theorem tagged_preimage (t : T) (b : B t) :
    catalogCode code t ⁻¹' {⟨t,b⟩} = code t ⁻¹' {b} := by
  ext x
  simp [catalogCode]

omit [Fintype I] [Fintype T] [∀ t, Fintype (B t)] in
private theorem tagged_empty {t t' : T} (h : t ≠ t') (b : B t') :
    catalogCode code t ⁻¹' {⟨t',b⟩} = ∅ := by
  ext x
  simp [catalogCode, Sigma.ext_iff, h]

/-- For every sufficiently long common Hecke averaging table, at every output depth and for
every finite collection of physically placed packs, the actual bin mean matches at least half
the normalized charged length. This uses the geometric finite-motion estimate itself, with
no aggregate mean or single-wire variation assumption on the input packs. -/
theorem eventually_catalog_half
    (hB : ∀ t b, MeasurableSet (code t ⁻¹' {b}))
    (hn : ∀ t b, ((productPositions I).prod (idealDirectionLaw (speed t)))
      (frontier (code t ⁻¹' {b})) = 0)
    (hperm : ∀ t j b, ((productPositions I).prod (idealDirectionLaw (speed t)))
      (code t ⁻¹' {perm t j b}) = ((productPositions I).prod (idealDirectionLaw (speed t))) (code t ⁻¹' {b}))
    (hpos : ∀ t, 0 ≤ radiusLength t) :
    ∀ᶠ n in atTop, ∀ {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type u}
      (input : Fin copies → Pack D P bits K) (charged : ∀ i, (input i).layout.Edge → Bool)
      (kind : Active input charged → T) (depth : ℕ)
      (frame : Active input charged → Equiv.Perm I → I → SL)
      (carry : Active input charged → Equiv.Perm I → ProductSample (lattice 1) elliptic I n → I → Deck depth)
      {Q : Type v} [PseudoMetricSpace Q]
      (place : ∀ i, PackSample (lattice 1) elliptic I depth n → (input i).layout.Site → Q)
      (ω : Fin copies → PackSample (lattice 1) elliptic I depth n),
      (∀ (w : Active input charged) s,
        dist (place w.1 s ((input w.1).layout.src w.2.val)) (place w.1 s ((input w.1).layout.dst w.2.val)) =
          radiusLength (kind w)) →
      let mb := sampledBin input charged (speed ∘ kind) (catalogCode code ∘ kind) frame carry
      (chargedLength (parallelPacks input).layout (fun v => place v.1 (ω v.1) v.2)
        (fun c => (jointBin input mb ω c).isSome) / copies) / 2 ≤
        matchedLength (catalogPerm (I := I) perm depth) (catalogLength radiusLength depth)
          (binMean input mb (sampleProb depth n)) := by
  let μ (t : T) := (productPositions I).prod (idealDirectionLaw (speed t))
  have hmeas (t : T) (b : Σ t, B t) : MeasurableSet (catalogCode code t ⁻¹' {b}) := by
    rcases b with ⟨u,b⟩
    by_cases h : t = u
    · subst u; rw [tagged_preimage]; exact hB t b
    · rw [tagged_empty code h b]; exact MeasurableSet.empty
  have hnull (t : T) (b : Σ t, B t) : μ t (frontier (catalogCode code t ⁻¹' {b})) = 0 := by
    rcases b with ⟨u,b⟩
    by_cases h : t = u
    · subst u; rw [tagged_preimage]; exact hn t b
    · rw [tagged_empty code h b, frontier_empty, measure_empty]
  have h := pack_bin_variation D (NeZero.pos D) speed (catalogCode code) hmeas hnull
  filter_upwards [h] with n hmix copies P bits K input charged kind depth frame carry Q inst place ω hmove
  let mb := sampledBin input charged (speed ∘ kind) (catalogCode code ∘ kind) frame carry
  let : ∀ w : Active input charged, IsProbabilityMeasure ((μ ∘ kind) w) := fun _ => by
    dsimp [μ]; infer_instance
  apply half_binMean_of_measure input charged mb (sampleProb depth n) place ω (catalogPerm perm depth)
    (catalogLength radiusLength depth) (radiusLength ∘ kind) (μ ∘ kind) (catalogCode code ∘ kind)
    (sampledBin_mask _ _ _ _ _ _) hmove (fun a => hpos a.2.1) (fun _ _ => rfl) _
    (fun w b => hmeas (kind w) b) (fun _ _ _ => rfl) _ _
  · intro w s a ha
    have he : sampleAddress input charged (speed ∘ kind) (catalogCode code ∘ kind) frame carry w s = a := by
      simpa [mb,sampledBin,w.2.property] using ha
    subst a
    rfl
  · rintro w j ⟨tile, u, b⟩
    change μ (kind w) (catalogCode code (kind w) ⁻¹' {⟨u,perm u j b⟩}) =
      μ (kind w) (catalogCode code (kind w) ⁻¹' {⟨u,b⟩})
    by_cases he : kind w = u
    · subst u; rw [tagged_preimage, tagged_preimage]; exact hperm _ j b
    · rw [tagged_empty code he, tagged_empty code he]
  · intro w
    dsimp only [mb]
    simp_rw [finiteWireLaw_eq_actualBinMass]
    exact hmix (kind w) depth (frame w) (carry w)

end Shortening.PackMotions

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochSampleMean
section
/-!
# Spatial norm of the mean of whole-pack samples

On p. 20 the post-translation makes the tile marginal exactly uniform. Summing over
the relative bins therefore gives the same mean width in every tile, independently
of the pre-translation addresses or coincidences between the moving segments.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open MeasureTheory Set Finset BorderVNP.Cover
open scoped Classical

variable {G I W B : Type*} [Group G] (Γ : Subgroup G) (z : G)
    [Fintype (Cosets (intersection Γ z))] [MeasurableSpace (Cosets Γ)]
    [Fintype I] [Fintype B] {d n : ℕ}

/-- Sum the exact finite-motion bin means over the fibers of a measurable relative
bin classifier. Every wire record contributes one bit divided by the number of tiles. -/
theorem sum_packBinCount_mean_bins (wire : Finset W) (x : W → Equiv.Perm I → I → G)
    (a : W → Equiv.Perm I → ProductSample Γ z I n → I → Deck d) (tile : I → Deck d)
    (code : W → Equiv.Perm I → (I → Cosets Γ) → B)
    (hc : ∀ e π b, MeasurableSet (code e π ⁻¹' {b})) :
    (∑ b, ∑ s : PackSample Γ z I d n, (packWeight Γ z s : ℝ) *
      (packBinCount Γ z wire x a tile (fun e π => code e π ⁻¹' {b}) s : ℝ)) =
      wire.card / Fintype.card (I → Deck d) := by
  have hb (b : B) := packBinCount_mean Γ z wire x a tile
    (fun e π => code e π ⁻¹' {b}) (fun e π => hc e π b)
  push_cast at hb
  simp_rw [hb, ← mul_sum]
  rw [sum_comm]
  have hwire (e : W) :
      (∑ b, ∑ π, (productLaw Γ z n (x e π)).toMeasure.real (code e π ⁻¹' {b})) =
        Fintype.card (Equiv.Perm I) := by
    rw [sum_comm]
    have hπ (π : Equiv.Perm I) :
        (∑ b, (productLaw Γ z n (x e π)).toMeasure.real (code e π ⁻¹' {b})) = 1 := by
      simpa using sum_measureReal_preimage_singleton (μ := (productLaw Γ z n (x e π)).toMeasure)
        univ (f := code e π) (fun b _ => hc e π b)
    simp_rw [hπ]
    simp
  simp_rw [hwire]
  simp only [sum_const, nsmul_eq_mul]
  have hp : (Fintype.card (Equiv.Perm I) : ℝ) ≠ 0 := by positivity
  have ht : (Fintype.card (I → Deck d) : ℝ) ≠ 0 := by positivity
  field_simp

/-- For any finite candidate distribution, a uniform independent post-translation
gives exactly `1 / card T` mass in each tile. The carry and the relative bin may
both depend on the candidate. -/
theorem candidate_tile_marginal {M T : Type*} [Fintype M] [Group T] [Fintype T]
    (prob : M → ℝ) (hp : ∑ c, prob c = 1) (carry : M → T) (relative : M → B) (tile : T) :
    (∑ b : B, ∑ c, ∑ h : T, if (h * carry c, relative c) = (tile,b)
      then prob c / Fintype.card T else 0) = 1 / Fintype.card T := by
  rw [sum_comm]
  have hc (c : M) :
      (∑ b : B, ∑ h : T, if (h * carry c, relative c) = (tile,b)
        then prob c / Fintype.card T else 0) = prob c / Fintype.card T := by
    rw [sum_comm]
    have hh (h : T) :
        (∑ b : B, if (h * carry c, relative c) = (tile,b) then prob c / Fintype.card T else 0) =
          if h * carry c = tile then prob c / Fintype.card T else 0 := by
      by_cases he : h * carry c = tile <;> simp [Prod.mk.injEq, he]
    simp_rw [hh]
    calc
      _ = ∑ h : T, if h = tile then prob c / Fintype.card T else 0 :=
        Equiv.sum_comp (Equiv.mulRight (carry c)) _
      _ = _ := by simp
  simp_rw [hc]
  rw [← sum_div, hp]

end Hecke

namespace Shortening.PackMotions

open Cover Cover.Frame Hecke Epoch Crossing Packing MeasureTheory Set Finset
open scoped Classical BigOperators

variable {D copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} {B I : Type} [Fintype I] [Fintype B]
variable (input : Fin copies → Pack D P bits K) (charged : ∀ i, (input i).layout.Edge → Bool)
section Candidates

variable {M T : Type} [Fintype M] [Group T] [Fintype T]
variable (tag : ∀ i, M × T → (input i).layout.Edge → Option (T × B))
variable (prob : Fin copies → M → ℝ) (carry : Active input charged → M → T)
variable (relative : Active input charged → M → B)

/-- Arbitrary pack-specific candidate distributions with uniform post-translation
give the same exact spatial mean of the actual charged-width tables. -/
theorem candidateBinMean_tile_mass (t : T) (hp : ∀ i, ∑ c, prob i c = 1)
    (hmask : ∀ i s e, (tag i s e).isSome = charged i e)
    (htag : ∀ (w : Active input charged) c h,
      tag w.1 (c,h) w.2.val = some (h * carry w c, relative w c)) :
    (∑ b, binMean input tag (fun i s => prob i s.1 / Fintype.card T) (t,b)) =
      (∑ w : Active input charged, normalizedWidth input charged w) / Fintype.card T := by
  rw [binMean_eq_binCounts input charged _ _ hmask]
  simp only [binCounts]
  rw [sum_comm]
  have hm (w : Active input charged) :
      (∑ b, finiteWireLaw input charged tag (fun i s => prob i s.1 / Fintype.card T) w (t,b)) =
        1 / Fintype.card T := by
    simp only [finiteWireLaw, Fintype.sum_prod_type, htag, Option.some.injEq]
    exact candidate_tile_marginal (prob w.1) (hp w.1) (carry w) (relative w) t
  simp_rw [← mul_sum, hm]
  rw [← sum_mul]
  ring

/-- Uniform post-translation bounds the normalized spatial norm for any finite
candidate distribution, allowing distinct distributions for different packs. -/
theorem candidateBinMean_norm_le_width (hpos : ∀ i c, 0 ≤ prob i c) (hp : ∀ i, ∑ c, prob i c = 1)
    (hmask : ∀ i s e, (tag i s e).isSome = charged i e)
    (htag : ∀ (w : Active input charged) c h,
      tag w.1 (c,h) w.2.val = some (h * carry w c, relative w c)) :
    Real.sqrt (Fintype.card T) *
      Real.sqrt (binEnergy (binMean input tag (fun i s => prob i s.1 / Fintype.card T))) ≤
      ∑ w : Active input charged, normalizedWidth input charged w := by
  apply uniform_tile_mean_norm
  · intro t b
    unfold binMean motionMean
    exact div_nonneg (sum_nonneg fun i _ => sum_nonneg fun s _ => mul_nonneg
      (div_nonneg (hpos i s.1) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · exact sum_nonneg fun w _ => by unfold normalizedWidth; positivity
  · intro t
    exact (candidateBinMean_tile_mass input charged tag prob carry relative t hp hmask htag).le

end Candidates

variable {depth n : ℕ} (speed : Active input charged → I → ℝ)
variable (code : Active input charged → HyperbolicHost I × PiLp 2 (fun _ : I => ℂ) → B)
variable (frame : Active input charged → Equiv.Perm I → I → SL)
variable (carry : Active input charged → Equiv.Perm I → ProductSample (lattice 1) elliptic I n → I → Deck depth)
variable (hc : ∀ w b, MeasurableSet (code w ⁻¹' {b}))
include hc

/-- The actual finite sample's relative-bin masses sum to one tile's share of the
single-wire distribution. This applies `packBinCount_mean` to the one-wire record. -/
theorem sampledWire_tile_mass (w : Active input charged) (t : I → Deck depth) :
    (∑ b : B, finiteWireLaw input charged (sampledBin input charged speed code frame carry)
      (sampleProb depth n) w (t,b)) = 1 / Fintype.card (I → Deck depth) := by
  let f := fun (_ : Unit) π y => code w (segmentChart (speed w) π y)
  have hm (e : Unit) π b : MeasurableSet (f e π ⁻¹' {b}) :=
    (hc w b).preimage (segmentChart_preserving (speed w) π).measurable
  have h := sum_packBinCount_mean_bins (lattice 1) elliptic ({()} : Finset Unit)
    (fun _ => frame w) (fun _ => carry w) t f hm
  simp only [Finset.card_singleton, Nat.cast_one] at h
  rw [← h]
  apply sum_congr rfl
  intro b _
  rw [finiteWireLaw_eq_actualBinMass, actualBinMass]
  apply sum_congr rfl
  intro s _
  congr 1
  simp only [packBinCount, natCast_card_filter, sum_singleton, Set.indicator_apply,
    Set.mem_preimage, Set.mem_singleton_iff, Pi.one_apply, f]
  split_ifs <;> simp_all

/-- The exact tile marginal of the mean in (6.2), including the widths of every
active cable in each input and the normalization by the number of inputs. -/
theorem sampledBinMean_tile_mass (t : I → Deck depth) :
    (∑ b, binMean input (sampledBin input charged speed code frame carry) (sampleProb depth n) (t,b)) =
      (∑ w : Active input charged, normalizedWidth input charged w) / Fintype.card (I → Deck depth) := by
  rw [binMean_eq_binCounts input charged _ _ (sampledBin_mask input charged speed code frame carry)]
  simp only [binCounts]
  rw [sum_comm]
  simp_rw [← mul_sum, sampledWire_tile_mass input charged speed code frame carry hc]
  rw [← sum_mul]
  ring

/-- The true `binMean` satisfies the tile-normalized Euclidean bound used in (6.3). -/
theorem sampledBinMean_norm_le_width :
    Real.sqrt (Fintype.card (I → Deck depth)) * Real.sqrt
      (binEnergy (binMean input (sampledBin input charged speed code frame carry) (sampleProb depth n))) ≤
      ∑ w : Active input charged, normalizedWidth input charged w := by
  apply uniform_tile_mean_norm
  · intro t b
    unfold binMean motionMean
    exact div_nonneg (sum_nonneg fun i _ => sum_nonneg fun s _ => mul_nonneg
      ((sampleProb_probability (I := I) depth n i).1 s).le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · exact sum_nonneg fun w _ => by unfold normalizedWidth; positivity
  · intro t
    exact (sampledBinMean_tile_mass input charged speed code frame carry hc t).le

/-- A positive minimum segment length turns the total width bound into the
normalized charged-length estimate on p. 20. -/
theorem sampledBinMean_norm_le_length (wireLength : Active input charged → ℝ)
    {ellMin : ℝ} (hmin : 0 < ellMin) (hl : ∀ w, ellMin ≤ wireLength w) :
    Real.sqrt (Fintype.card (I → Deck depth)) * Real.sqrt
      (binEnergy (binMean input (sampledBin input charged speed code frame carry) (sampleProb depth n))) ≤
      (∑ w : Active input charged, normalizedWidth input charged w * wireLength w) / ellMin := by
  apply (sampledBinMean_norm_le_width input charged speed code frame carry hc).trans
  rw [le_div_iff₀ hmin, sum_mul]
  exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hl w) (by unfold normalizedWidth; positivity)

/-- The actual mean estimate with the charged length of the moved disjoint union
itself on the right, for every simultaneous choice of the pack motions. -/
theorem sampledBinMean_norm_le_chargedLength {Q : Type*} [PseudoMetricSpace Q]
    (place : ∀ i, PackSample (lattice 1) elliptic I depth n → (input i).layout.Site → Q)
    (ω : Fin copies → PackSample (lattice 1) elliptic I depth n)
    (wireLength : Active input charged → ℝ) {ellMin : ℝ} (hmin : 0 < ellMin)
    (hl : ∀ w, ellMin ≤ wireLength w)
    (hmove : ∀ (w : Active input charged) m, dist (place w.1 m ((input w.1).layout.src w.2.val))
      (place w.1 m ((input w.1).layout.dst w.2.val)) = wireLength w) :
    Real.sqrt (Fintype.card (I → Deck depth)) * Real.sqrt
      (binEnergy (binMean input (sampledBin input charged speed code frame carry) (sampleProb depth n))) ≤
      chargedLength (parallelPacks input).layout (fun v => place v.1 (ω v.1) v.2)
        (fun e => (jointBin input (sampledBin input charged speed code frame carry) ω e).isSome) /
          copies / ellMin := by
  rw [normalized_joint_length input charged _ place ω wireLength
    (sampledBin_mask input charged speed code frame carry) hmove]
  exact sampledBinMean_norm_le_length input charged speed code frame carry hc wireLength hmin hl

end Shortening.PackMotions

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverSiteFiniteMotions
section
/-!
# Finite rational motions for the last rounding of an epoch

For each finite collection of positive lengths, use one rational table of
quaternion motions. Uniform frame mixing controls the open boundary test at
each length. Testing the **actual moved endpoints** against that event bounds
the chance that their rounded sites differ. The coefficient of the length
bound depends only on the base tile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open BorderVNP.Cover.Frame Hecke MeasureTheory Finset Filter Set UpperHalfPlane
open scoped Topology ENNReal BoundedContinuousFunction

/-- Indicator for a wire remaining nonlocal after rounding. -/
noncomputable def roundingFailure (d : ℕ) (x y : Surface (d+1)) : ℝ := by
  classical
  exact if roundedSite d x = roundedSite d y then 0 else 1

private noncomputable def chartPosition (q : Cosets (lattice 1)) : ℍ :=
  (frameCoordinates (quotientRepresentative q)).1

private theorem chartPosition_preserving :
    MeasurePreserving chartPosition baseHaar (positionLaw 0) :=
  (measurePreserving_fst (μ := positionLaw 0) (ν := Epoch.angularHaar)).comp quotient_coordinates_preserving

private theorem chartPosition_continuous : ∀ᵐ q ∂baseHaar, ContinuousAt chartPosition q := by
  filter_upwards [quotientRepresentative_ae_continuous] with q hq
  exact (frameCoordinates.continuous.continuousAt.comp hq).fst

private theorem chartPosition_site (d : ℕ) (g : SL) (x : ℍ) :
    chartPosition (coset (lattice 1) (g*x.toSL2R)) =
      relativePosition d (projectPoint (d+1) (g • x)) := by
  change (gammaSL 1 (toBaseTile ((g*x.toSL2R) • I)) * (g*x.toSL2R)) • I =
    gammaSL 1 (toBaseTile (g • x)) • (g • x)
  simp [mul_smul]

private theorem positive_tolerance {J : Type*} [Fintype J] (r : J → ℝ) (h : ∀ j, 0 < r j) :
    ∃ δ > (0:ℝ), ∀ j, δ ≤ r j := by
  classical
  let s : Finset ℝ := insert (1 : ℝ) (Finset.univ.image r)
  have hn : s.Nonempty := ⟨1,Finset.mem_insert_self ..⟩
  refine ⟨s.min' hn,?_,fun j => min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem r (Finset.mem_univ j)))⟩
  obtain h₁ | h₂ := Finset.mem_insert.mp (s.min'_mem hn)
  · rw [h₁]; norm_num
  · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h₂
    exact hj ▸ h j

/-- One finite rational motion table for a list of segment lengths. In every deeper
cover and for every pair of endpoints at the listed distance or less, the weight of
motions yielding distinct sites is at most the same host constant times the length. -/
theorem finite_rounding_motions : ∃ C ≥ (0:ℝ), ∀ {J : Type} [Fintype J] (r : J → ℝ),
    (∀ j, 0 < r j) → (∀ j, 4*r j ≤ 1) →
    ∃ (a m : ℕ) (w : Fin m → ℚ) (u : Fin m → SL) (hclear : ∀ i, Clears (u i) a),
      (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
      ∀ j d (x y : Surface (d+1+2*a)), dist x y ≤ r j →
        ∑ i, (w i : ℝ) * roundingFailure d (surfaceMotion (hclear i) (d+1) x)
          (surfaceMotion (hclear i) (d+1) y) ≤ C*r j := by
  classical
  obtain ⟨K,hK,hT⟩ := surface_rounding_test
  let A := ((volume : Measure ℍ) (planeTile 0))⁻¹
  have hA : A ≠ ∞ := ENNReal.inv_ne_top.mpr (planeTile_volume_ne_zero 0)
  let C := A.toReal*K
  have hC : 0 ≤ C := mul_nonneg ENNReal.toReal_nonneg hK
  refine ⟨C+1,by positivity,?_⟩
  intro J _ r hr hsmall
  choose S hopen hnull hmass hcover using fun j => hT (r j) (hr j) (hsmall j)
  let B (j : J) := chartPosition ⁻¹' S j
  have hb (j : J) : MeasurableSet (B j) := chartPosition_preserving.measurable (hopen j).measurableSet
  have hfront (j : J) : baseHaar (frontier (B j)) = 0 := by
    apply CoverFrameMixing.chart_frontier_null chartPosition_preserving chartPosition_continuous
    apply le_zero_iff.mp
    exact (positionLaw_le 0 _).trans (by simp [hnull])
  have hm (j : J) : baseHaar.real (B j) ≤ C*r j := by
    have hx := chartPosition_preserving.measure_preimage (hopen j).measurableSet.nullMeasurableSet
    have hm' : baseHaar (B j) ≤ ENNReal.ofReal (C*r j) := by
      calc
        _ = positionLaw 0 (S j) := hx
        _ ≤ A * volume (S j) := positionLaw_le 0 _
        _ ≤ A * ENNReal.ofReal (K*r j) := by gcongr; exact hmass j
        _ = _ := by rw [show C*r j = A.toReal*(K*r j) by dsimp [C]; ring,
          ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hA]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm').trans (by rw [ENNReal.toReal_ofReal (mul_nonneg hC (hr j).le)])
  obtain ⟨δ,hδ,hle⟩ := positive_tolerance r hr
  let I := Cosets (intersection (lattice 1) elliptic)
  have : Nonempty I := ⟨coset _ 1⟩
  have : Finite I := finite_elliptic_indices.1
  have : Finite (Cosets (intersection (lattice 1) elliptic⁻¹)) := finite_elliptic_indices.2
  let : Fintype I := Fintype.ofFinite _
  let : Fintype (Cosets (intersection (lattice 1) elliptic⁻¹)) := Fintype.ofFinite _
  have hstat (f : Cosets (lattice 1) →ᵇ ℝ) :
      ∫ x, operator (lattice 1) elliptic f x ∂baseHaar = ∫ x, f x ∂baseHaar := by
    have hi : Integrable f baseHaar := f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    exact Hecke.integral_average (lattice 1) _ elliptic (exact_position_frame_tile 0).1 (exact_position_frame_tile 0).2
      (positionFrameTile_mass 0) _ f.continuous.measurable hi
  have hden : Dense (Subgroup.closure ((lattice 1 : Set SL) ∪ {elliptic}) : Set SL) := by
    simpa [Set.union_comm, Set.singleton_union] using dense_generated
  obtain ⟨n,hn⟩ := (finite_frame_bins (lattice 1) elliptic baseHaar hstat hden B hb hfront hδ).exists
  let e := Fintype.equivFin (Samples I n)
  let v (s : Samples I n) := motion (step (lattice 1) elliptic) s.1.val s.2
  have hv (s : Samples I n) : Clears (v s) n := (clears_motion _ _).mono (Nat.le_of_lt_succ s.1.isLt)
  refine ⟨n,_,weight I n ∘ e.symm,v ∘ e.symm,fun i => hv _,fun i => weight_pos _ _,?_,?_⟩
  · exact (e.symm.sum_comp (weight I n)).trans (sum_weight _)
  · intro j d x y hxy
    rcases x with ⟨x⟩
    have hs (s : Samples I n) : roundingFailure d (surfaceMotion (hv s) (d+1) (projectPoint _ x))
        (surfaceMotion (hv s) (d+1) y) ≤ (B j).indicator (fun _ => (1:ℝ)) (coset _ (v s*x.toSL2R)) := by
      by_cases he : roundedSite d (surfaceMotion (hv s) (d+1) (projectPoint _ x)) =
          roundedSite d (surfaceMotion (hv s) (d+1) y)
      · simp [roundingFailure,he,Set.indicator]; split <;> norm_num
      · have hb' : coset (lattice 1) (v s*x.toSL2R) ∈ B j := by
          change chartPosition (coset (lattice 1) (v s*x.toSL2R)) ∈ S j
          rw [chartPosition_site d]
          apply hcover j d _ (surfaceMotion (hv s) (d+1) y)
          · exact (surfaceMotion_dist_le (hv s) (d+1) (projectPoint _ x) y).trans hxy
          · exact he
        simp [roundingFailure,he,Set.indicator_of_mem hb']
    have hmean := (abs_lt.mp (hn j x.toSL2R)).2
    have hsum : (∑ s : Samples I n, (weight I n s : ℝ) *
        roundingFailure d (surfaceMotion (hv s) (d+1) (projectPoint _ x)) (surfaceMotion (hv s) (d+1) y))
        ≤ wordMean (lattice 1) elliptic n x.toSL2R ((B j).indicator (fun _ => (1:ℝ))) :=
      sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hs s) (by exact_mod_cast (weight_pos n s).le)
    have reindex := e.symm.sum_comp (fun s => (weight I n s : ℝ) *
      roundingFailure d (surfaceMotion (hv s) (d+1) (projectPoint _ x)) (surfaceMotion (hv s) (d+1) y))
    apply reindex.trans_le
    linarith [hle j,hm j]

end Cover

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverSiteRoundingSelection
section
/-!
# Choosing the final rounding motion of an epoch

The motion list is chosen using only the fixed finite set of lengths. For
any later pack, a joint choice of one listed motion per factor has rounded
nonlocal bit count bounded by a host constant times total charged length.
Zero-length segments contribute no failures, and all wires use the same
joint motion.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Finset BorderVNP.Cover.Frame

/-- The failure of simultaneous site rounding on the product surface. -/
noncomputable def productRoundingFailure {q : ℕ} (d : ℕ) (x y : Fin q → Surface (d+1)) : ℝ := by
  classical
  exact if (fun i => roundedSite d (x i)) = (fun i => roundedSite d (y i)) then 0 else 1

private theorem product_failure_le {q : ℕ} (d : ℕ) (x y : Fin q → Surface (d+1)) :
    productRoundingFailure d x y ≤ ∑ i, roundingFailure d (x i) (y i) := by
  classical
  have hnon (i : Fin q) : 0 ≤ roundingFailure d (x i) (y i) := by
    unfold roundingFailure; split <;> norm_num
  unfold productRoundingFailure
  split_ifs with h
  · exact sum_nonneg fun i _ => hnon i
  · obtain ⟨i,hi⟩ : ∃ i, roundedSite d (x i) ≠ roundedSite d (y i) := by
      by_contra! hall
      exact h (funext hall)
    have hb := single_le_sum (fun k _ => hnon k) (mem_univ i)
    simpa [roundingFailure,hi] using hb

/-- A table chosen before the input network bounds the nonlocal charged width after
rounding. One selected product motion is applied to every endpoint of every wire. -/
theorem exists_rounding_choice : ∃ C ≥ (0:ℝ), ∀ {L : Type} [Fintype L] (r : L → ℝ),
    (∀ l, 0 ≤ r l) → (∀ l, 4*r l ≤ 1) →
    ∃ (a m : ℕ) (u : Fin m → SL) (hclear : ∀ i, Clears (u i) a),
      ∀ {W : Type*} [Fintype W] (q d : ℕ) (lengthClass : W → L) (width : W → ℝ),
        (∀ j, 0 ≤ width j) →
        ∀ x y : W → Fin q → Surface (d+1+2*a),
        (∀ j k, dist (x j k) (y j k) ≤ r (lengthClass j)) →
        ∃ σ : Fin q → Fin m,
          (∑ j, width j * productRoundingFailure d
            (fun k => surfaceMotion (hclear (σ k)) (d+1) (x j k))
            (fun k => surfaceMotion (hclear (σ k)) (d+1) (y j k))) ≤
          q*C * ∑ j, width j * r (lengthClass j) := by
  classical
  obtain ⟨C,hC,table⟩ := finite_rounding_motions
  refine ⟨C,hC,?_⟩
  intro L _ r hr hsmall
  let Pos := {l : L // 0 < r l}
  obtain ⟨a,m,w,u,hclear,hw,hw1,law⟩ := table (fun l : Pos => r l.val)
    (fun l => l.property) (fun l => hsmall l.val)
  refine ⟨a,m,u,hclear,?_⟩
  intro W _ q d lengthClass width hwid x y hdist
  let p (i : Fin m) : ℝ := w i
  have hp (i : Fin m) : 0 ≤ p i := by unfold p; exact_mod_cast (hw i).le
  have hp1 : ∑ i, p i = 1 := by unfold p; exact_mod_cast hw1
  let prob (σ : Fin q → Fin m) : ℝ := ∏ k, p (σ k)
  have hpσ (σ : Fin q → Fin m) : 0 ≤ prob σ := prod_nonneg fun k _ => hp _
  have htotal : ∑ σ, prob σ = 1 := by
    simp [prob, ← Fintype.prod_sum, hp1]
  let X (j : W) (k : Fin q) (i : Fin m) := surfaceMotion (hclear i) (d+1) (x j k)
  let Y (j : W) (k : Fin q) (i : Fin m) := surfaceMotion (hclear i) (d+1) (y j k)
  let F (j : W) (k : Fin q) (i : Fin m) := roundingFailure d (X j k i) (Y j k i)
  let U (j : W) (σ : Fin q → Fin m) :=
    productRoundingFailure d (fun k => X j k (σ k)) (fun k => Y j k (σ k))
  have hfactor (j : W) (k : Fin q) : ∑ i, p i * F j k i ≤ C*r (lengthClass j) := by
    by_cases h : r (lengthClass j) = 0
    · have he : x j k = y j k := dist_le_zero.mp (h ▸ hdist j k)
      simp [F,X,Y,roundingFailure,he,h]
    · exact law ⟨_,(hr _).lt_of_ne' h⟩ d (x j k) (y j k) (hdist j k)
  have hwire (j : W) : ∑ σ, prob σ * U j σ ≤ (q:ℝ)*C*r (lengthClass j) := by
    calc
      _ ≤ ∑ σ, prob σ * ∑ k, F j k (σ k) :=
        sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (product_failure_le _ _ _) (hpσ σ)
      _ = ∑ k, ∑ i, p i * F j k i := by
        simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl
        intro k _
        exact Epoch.single_moment (fun (_ : Fin q) => p) (fun _ => hp1) k (F j k)
      _ ≤ ∑ _ : Fin q, C*r (lengthClass j) := sum_le_sum fun k _ => hfactor j k
      _ = _ := by simp [mul_assoc]
  let cost (σ : Fin q → Fin m) := ∑ j, width j * U j σ
  obtain ⟨σ,_,hσ⟩ := Epoch.exists_le_weighted prob cost hpσ htotal
  refine ⟨σ,hσ.trans ?_⟩
  calc
    _ = ∑ j, width j * ∑ τ, prob τ * U j τ := by
      simp_rw [cost,mul_sum]; rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro τ _
      ring
    _ ≤ ∑ j, width j * ((q:ℝ)*C*r (lengthClass j)) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hwire j) (hwid j)
    _ = _ := by rw [mul_sum]; apply sum_congr rfl; intro j _; ring

end Cover

end BorderVNP
end Computability
end OAI
end
