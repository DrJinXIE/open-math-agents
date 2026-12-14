-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib
import OAI.Fused.B0066
import OAI.Fused.B0065
import OAI.Fused.B0031

-- SOURCE OAI.Probability.Perceptron.Brownian.GaussianField
section
namespace OAI

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators BoundedContinuousFunction
namespace SphericalPerceptronFreeEnergy
open Matrix
open scoped InnerProductSpace
variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
section Replicas
variable {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]

lemma gaussian_replica_integrationByParts {v : S → ℝ} {n : ℕ} {F : (Fin n → S) → ℝ}
    (hv : Measurable v) (hF : Measurable F) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hvC : ∀ x, |v x| ≤ C) (hFD : ∀ x, |F x| ≤ D) :
    (∫ t, t * tiltMean (Measure.pi fun _ : Fin n => μ) (replicaPotential v n) F t
      ∂gaussianReal 0 1) =
    ∫ t, tiltMean (Measure.pi fun _ : Fin n => μ) (replicaPotential v n)
        (fun x => replicaPotential v n x * F x) t - n *
      tiltMean (Measure.pi fun _ : Fin n => μ) (replicaPotential v n) F t *
      tiltMean μ v v t ∂gaussianReal 0 1 := by
  rw [gaussian_tilt_integrationByParts _ (replicaPotential_measurable hv n) hF
    (mul_nonneg (Nat.cast_nonneg n) hC) hD (replicaPotential_bound hvC n) hFD]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    dsimp only
    rw [replica_mean_potential μ hv hC hvC n t]
    ring

end Replicas

section GibbsProducts
variable {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]

lemma tilt_law_apply {v : S → ℝ} (hv : Measurable v)
    {C : ℝ} (hC : 0 ≤ C) (hvC : ∀ x, |v x| ≤ C) (t : ℝ)
    {s : Set S} (hs : MeasurableSet s) :
    tiltLaw μ v t s = (ENNReal.ofReal (tiltPartition μ v t))⁻¹ *
      ENNReal.ofReal (∫ x in s, Real.exp (t * v x) ∂μ) := by
  have hi : Integrable (fun x => Real.exp (t * v x)) μ := by
    simpa only [mul_one] using tilt_integrable μ (F := fun _ => 1) hv measurable_const hC
      (by norm_num : (0:ℝ) ≤ 1) hvC (fun _ => by norm_num) t
  rw [tiltLaw,Measure.smul_apply,smul_eq_mul,withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ fun x => (Real.exp_pos _).le)]

lemma tilt_law_pi {v : S → ℝ} (hv : Measurable v)
    {C : ℝ} (hC : 0 ≤ C) (hvC : ∀ x, |v x| ≤ C) (n : ℕ) (t : ℝ) :
    tiltLaw (Measure.pi fun _ : Fin n => μ) (replicaPotential v n) t =
      Measure.pi (fun _ : Fin n => tiltLaw μ v t) := by
  have := tilt_law_probability μ hv hC hvC t
  symm
  apply Measure.pi_eq
  intro s hs
  rw [tilt_law_apply _ (replicaPotential_measurable hv n)
    (mul_nonneg (Nat.cast_nonneg n) hC) (replicaPotential_bound hvC n) t (MeasurableSet.univ_pi hs),
    replica_partition μ hv n,ENNReal.ofReal_pow (tilt_partition_pos μ hv hC hvC t).le,
    Measure.restrict_pi_pi]
  have he (x : Fin n → S) : Real.exp (t * replicaPotential v n x) =
      ∏ i, Real.exp (t * v (x i)) := by
    simp only [replicaPotential,Finset.mul_sum,Real.exp_sum]
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod (f := fun (_ : Fin n) x => Real.exp (t * v x)),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (fun _ => (Real.exp_pos _).le))]
  simp_rw [tilt_law_apply μ hv hC hvC t (hs _)]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.inv_pow]

lemma tilt_mean_twice {v w F : S → ℝ} (hw : Measurable w)
    {D : ℝ} (hD : 0 ≤ D) (hwD : ∀ x, |w x| ≤ D) (s t : ℝ) :
    tiltMean (tiltLaw μ w s) v F t = tiltMean μ (fun x => s*w x+t*v x) F 1 := by
  have := tilt_law_probability μ hw hD hwD s
  have hp := (tilt_partition_pos μ hw hD hwD s).ne'
  unfold tiltMean tiltIntegral tiltPartition
  rw [tilt_law_integral μ hw hD hwD s,tilt_law_integral μ hw hD hwD s]
  simp only [tiltMean,tiltIntegral,one_mul,Real.exp_add]
  have he (x : S) : Real.exp (s*w x) * (Real.exp (t*v x)*F x) =
      Real.exp (s*w x) * Real.exp (t*v x) * F x := by ring
  simp_rw [he]
  change ((∫ x, Real.exp (s*w x) * Real.exp (t*v x) * F x ∂μ) / tiltPartition μ w s) /
    ((∫ x, Real.exp (s*w x) * Real.exp (t*v x) ∂μ) / tiltPartition μ w s) = _
  rw [div_div_div_cancel_right₀ hp]

end GibbsProducts

lemma gaussian_pi_coordinate_integrationByParts (n : ℕ) (i : Fin (n+1))
    {F D : (Fin (n+1) → ℝ) → ℝ} (hF : Measurable F) (hD : Measurable D)
    {C B : ℝ} (hFC : ∀ g, |F g| ≤ C) (hDB : ∀ g, |D g| ≤ B)
    (hd : ∀ (g : Fin n → ℝ) (t : ℝ),
      HasDerivAt (fun u => F (i.insertNth u g)) (D (i.insertNth t g)) t) :
    (∫ g, g i * F g ∂Measure.pi (fun _ => gaussianReal 0 1)) =
      ∫ g, D g ∂Measure.pi (fun _ => gaussianReal 0 1) := by
  let ν : Measure (Fin n → ℝ) := Measure.pi fun _ => gaussianReal 0 1
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => gaussianReal 0 1) i).symm
  have hmF : Measurable (fun p : ℝ × (Fin n → ℝ) => F (i.insertNth p.1 p.2)) :=
    hF.comp e.measurable
  have hmD : Measurable (fun p : ℝ × (Fin n → ℝ) => D (i.insertNth p.1 p.2)) :=
    hD.comp e.measurable
  have hiF : Integrable (fun p : ℝ × (Fin n → ℝ) => p.1 * F (i.insertNth p.1 p.2))
      ((gaussianReal 0 1).prod ν) := by
    apply ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by norm_num)).comp_fst ν |>.mul_bdd
      hmF.aestronglyMeasurable
    exact ae_of_all _ fun p => by simpa only [Real.norm_eq_abs] using hFC (i.insertNth p.1 p.2)
  have hiD : Integrable (fun p : ℝ × (Fin n → ℝ) => D (i.insertNth p.1 p.2))
      ((gaussianReal 0 1).prod ν) :=
    Integrable.of_bound hmD.aestronglyMeasurable B
      (ae_of_all _ fun p => by simpa only [Real.norm_eq_abs] using hDB (i.insertNth p.1 p.2))
  rw [← he.integral_comp e.measurableEmbedding (fun g => g i * F g),
    ← he.integral_comp e.measurableEmbedding D]
  change (∫ p : ℝ × (Fin n → ℝ), ((i.insertNth p.1 p.2 : Fin (n+1) → ℝ) i) *
    F (i.insertNth p.1 p.2) ∂(gaussianReal 0 1).prod ν) =
      ∫ p : ℝ × (Fin n → ℝ), D (i.insertNth p.1 p.2) ∂(gaussianReal 0 1).prod ν
  simp only [Fin.insertNth_apply_same]
  rw [integral_prod_symm _ hiF,integral_prod_symm _ hiD]
  apply integral_congr_ae
  exact ae_of_all _ fun g => standardGaussian_integrationByParts (hd g)
    (hmD.comp (measurable_id.prodMk measurable_const))
    (fun t => hFC (i.insertNth t g)) (fun t => hDB (i.insertNth t g))

section GaussianField
variable {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]

lemma measurable_tiltMean {Ω : Type*} [MeasurableSpace Ω]
    {v : Ω → S → ℝ} {F : S → ℝ} (hv : Measurable (Function.uncurry v))
    (hF : Measurable F) : Measurable (fun g => tiltMean μ (v g) F 1) := by
  simp only [tiltMean,tiltIntegral,tiltPartition,one_mul]
  exact ((hv.exp.mul (hF.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable).div
      hv.exp.stronglyMeasurable.integral_prod_right'.measurable

def gaussianField (n : ℕ) (v : Fin n → S → ℝ) (g : Fin n → ℝ) (x : S) : ℝ :=
  ∑ i, g i * v i x

lemma gaussianField_measurable {n : ℕ} {v : Fin n → S → ℝ}
    (hv : ∀ i, Measurable (v i)) :
    Measurable (fun p : (Fin n → ℝ) × S => gaussianField n v p.1 p.2) := by
  unfold gaussianField
  fun_prop

omit [MeasurableSpace S] in
lemma gaussianField_bound {n : ℕ} {v : Fin n → S → ℝ} {C : ℝ}
    (hvC : ∀ i x, |v i x| ≤ C) (g : Fin n → ℝ) (x : S) :
    |gaussianField n v g x| ≤ (∑ i, |g i|) * C := by
  unfold gaussianField
  calc
    _ ≤ ∑ i, |g i * v i x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |g i| * C := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hvC i x) (abs_nonneg _)
    _ = _ := (Finset.sum_mul ..).symm

omit [MeasurableSpace S] in
lemma gaussianField_insertNth {n : ℕ} (i : Fin (n+1)) (v : Fin (n+1) → S → ℝ)
    (g : Fin n → ℝ) (t : ℝ) (x : S) :
    gaussianField (n+1) v (i.insertNth t g) x =
      t*v i x + gaussianField n (fun j => v (i.succAbove j)) g x := by
  classical
  rw [gaussianField,Fin.sum_univ_succAbove _ i]
  simp [gaussianField]

omit [IsProbabilityMeasure μ] in
lemma tilt_mean_mulObservable {v F : S → ℝ} (c t : ℝ) :
    tiltMean μ v (fun x => c*F x) t = c * tiltMean μ v F t := by
  unfold tiltMean tiltIntegral
  simp_rw [show ∀ x, Real.exp (t*v x)*(c*F x) = c*(Real.exp (t*v x)*F x) by intro; ring]
  rw [integral_const_mul]
  ring

lemma gaussian_field_coordinate_ibp {n : ℕ} (i : Fin (n+1))
    {v : Fin (n+1) → S → ℝ} {h F : S → ℝ}
    (hv : ∀ j, Measurable (v j)) (hh : Measurable h) (hF : Measurable F)
    {C A D : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hvC : ∀ j x, |v j x| ≤ C) (hhA : ∀ x, |h x| ≤ A) (hFD : ∀ x, |F x| ≤ D)
    (s : ℝ) :
    (∫ g, g i * tiltMean μ (fun x => h x + s*gaussianField (n+1) v g x) F 1
      ∂Measure.pi (fun _ => gaussianReal 0 1)) =
      s * ∫ g, tiltMean μ (fun x => h x + s*gaussianField (n+1) v g x) (fun x => v i x * F x) 1 -
        tiltMean μ (fun x => h x + s*gaussianField (n+1) v g x) F 1 *
          tiltMean μ (fun x => h x + s*gaussianField (n+1) v g x) (v i) 1
      ∂Measure.pi (fun _ => gaussianReal 0 1) := by
  let H (g : Fin (n+1) → ℝ) (x : S) := h x + s*gaussianField (n+1) v g x
  have hHm : Measurable (Function.uncurry H) := hh.comp measurable_snd |>.add
    ((gaussianField_measurable hv).const_mul s)
  have hHb (g : Fin (n+1) → ℝ) (x : S) : |H g x| ≤ A + |s| * ((∑ j, |g j|)*C) := by
    dsimp [H]
    exact (abs_add_le _ _).trans (add_le_add (hhA x) (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (gaussianField_bound hvC g x) (abs_nonneg s)))
  have hm (K : S → ℝ) (hK : Measurable K) := measurable_tiltMean μ hHm hK
  have hb (K : S → ℝ) (hK : Measurable K) {B : ℝ} (hB : 0 ≤ B)
      (hKB : ∀ x, |K x| ≤ B) (g : Fin (n+1) → ℝ) : |tiltMean μ (H g) K 1| ≤ B :=
    tilt_mean_bound μ (hHm.comp (measurable_const.prodMk measurable_id)) hK
      (by positivity) hB (hHb g) hKB 1
  have hvF (x : S) : |v i x * F x| ≤ C * D := by
    rw [abs_mul]; exact mul_le_mul (hvC i x) (hFD x) (abs_nonneg _) hC
  rw [← integral_const_mul]
  apply gaussian_pi_coordinate_integrationByParts n i (hm F hF)
    (measurable_const.mul ((hm _ ((hv i).mul hF)).sub ((hm F hF).mul (hm _ (hv i)))))
    (hb F hF hD hFD) (B := |s| *(2*C*D))
  · intro g
    dsimp only [Pi.mul_apply,Pi.sub_apply]
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg s)
    exact (abs_sub _ _).trans (by
      have h1 := hb _ ((hv i).mul hF) (mul_nonneg hC hD) hvF g
      have h2 := mul_le_mul (hb F hF hD hFD g) (hb _ (hv i) hC (hvC i) g) (abs_nonneg _) hD
      rw [← abs_mul] at h2
      nlinarith)
  · intro g t
    let w (x : S) := h x + s*gaussianField n (fun j => v (i.succAbove j)) g x
    have hwm : Measurable w := hh.add (((gaussianField_measurable (fun j => hv (i.succAbove j))).comp
      (measurable_const.prodMk measurable_id)).const_mul s)
    have hwb (x : S) : |w x| ≤ A+|s| *((∑ j, |g j|)*C) := by
      exact (abs_add_le _ _).trans (add_le_add (hhA x) (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (gaussianField_bound (fun j => hvC (i.succAbove j)) g x)
          (abs_nonneg s)))
    have := tilt_law_probability μ hwm (by positivity) hwb 1
    have hsc (x : S) : |s*v i x| ≤ |s| *C := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hvC i x) (abs_nonneg s)
    have he (K : S → ℝ) (u : ℝ) : tiltMean (tiltLaw μ w 1) (fun x => s*v i x) K u =
        tiltMean μ (H (i.insertNth u g)) K 1 := by
      rw [tilt_mean_twice μ hwm (by positivity) hwb]
      congr 2
      funext x
      dsimp [w,H]
      rw [gaussianField_insertNth]
      ring
    have hd := tilt_mean_deriv (tiltLaw μ w 1) ((hv i).const_mul s) hF
      (mul_nonneg (abs_nonneg s) hC) hD hsc hFD t
    rw [show tiltMean (tiltLaw μ w 1) (fun x => s*v i x) F =
      (fun u => tiltMean μ (H (i.insertNth u g)) F 1) from funext (he F)] at hd
    simp_rw [he] at hd
    convert! hd using 1
    rw [show (fun x => s*v i x * F x) = (fun x => s*(v i x*F x)) by funext x; ring,
      tilt_mean_mulObservable,tilt_mean_mulObservable]
    dsimp only [Pi.mul_apply,Pi.sub_apply]
    rw [show v i * F = (fun x => v i x * F x) from rfl]
    ring

end GaussianField

lemma ennreal_rpow_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) : (∑ i ∈ s, f i)^a ≤ ∑ i ∈ s, (f i)^a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ha]
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (ENNReal.rpow_add_le_add_rpow _ _ ha.le ha1).trans (add_le_add le_rfl ih)

lemma ennreal_rpow_tsum_le (f : ℕ → ℝ≥0∞) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    (∑' i, f i)^a ≤ ∑' i, (f i)^a := by
  apply le_of_tendsto_of_tendsto
    ((ENNReal.continuous_rpow_const).continuousAt.tendsto.comp
      (ENNReal.summable.hasSum.tendsto_sum_nat (f := f)))
    (ENNReal.summable.hasSum.tendsto_sum_nat (f := fun i => (f i)^a))
  exact Filter.Eventually.of_forall fun n => ennreal_rpow_sum_le _ _ ha ha1

lemma finitePoissonLaw_rpow_lintegral_le {S : Type*} [MeasurableSpace S]
    (r : ℝ≥0) (ν : Measure S) {f : S → ℝ≥0∞} (hf : Measurable f)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∀ᵐ η ∂finitePoissonLaw r ν, (∫⁻ x, f x ∂η)^a ≤ ∫⁻ x, (f x)^a ∂η := by
  rw [finitePoissonLaw,Measure.ae_sum_iff]
  intro n
  apply Measure.ae_smul_measure
  rw [ae_map_iff (finitePointMeasure_measurable n).aemeasurable
    (measurableSet_le ((Measure.measurable_lintegral hf).pow_const a)
      (Measure.measurable_lintegral (hf.pow_const a)))]
  apply ae_of_all
  intro y
  simp only [finitePointMeasure,lintegral_finsetSum_measure]
  simp_rw [lintegral_dirac' _ hf,lintegral_dirac' _ (hf.pow_const a)]
  exact ennreal_rpow_sum_le _ _ ha ha1

lemma countablePoissonLaw_rpow_lintegral_le {S : Type*} [MeasurableSpace S]
    (r : ℕ → ℝ≥0) (ν : ℕ → Measure S) [∀ i, IsProbabilityMeasure (ν i)]
    {f : S → ℝ≥0∞} (hf : Measurable f) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∀ᵐ η ∂countablePoissonLaw r ν, (∫⁻ x, f x ∂η)^a ≤ ∫⁻ x, (f x)^a ∂η := by
  rw [countablePoissonLaw,ae_map_iff measureSum_measurable.aemeasurable
    (measurableSet_le ((Measure.measurable_lintegral hf).pow_const a)
      (Measure.measurable_lintegral (hf.pow_const a)))]
  have hi (i : ℕ) : ∀ᵐ η ∂Measure.infinitePi (fun j => finitePoissonLaw (r j) (ν j)),
      (∫⁻ x, f x ∂η i)^a ≤ ∫⁻ x, (f x)^a ∂η i :=
    (measurePreserving_eval_infinitePi (fun j => finitePoissonLaw (r j) (ν j)) i).quasiMeasurePreserving.ae
      (finitePoissonLaw_rpow_lintegral_le (r i) (ν i) hf ha ha1)
  filter_upwards [ae_all_iff.mpr hi] with η hη
  simp only [lintegral_sum_measure]
  exact (ennreal_rpow_tsum_le _ ha ha1).trans (ENNReal.tsum_le_tsum hη)

lemma poissonRandomMeasureLaw_rpow_lintegral_le {S : Type*} [MeasurableSpace S] [Nonempty S]
    (κ : Measure S) [SFinite κ] {f : S → ℝ≥0∞} (hf : Measurable f)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∀ᵐ η ∂poissonRandomMeasureLaw κ, (∫⁻ x, f x ∂η)^a ≤ ∫⁻ x, (f x)^a ∂η :=
  countablePoissonLaw_rpow_lintegral_le _ _ hf ha ha1

lemma ennreal_rpow_le_one_add {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (u : ℝ≥0∞) :
    u^a ≤ 1+u := by
  by_cases h : u ≤ 1
  · exact (ENNReal.rpow_le_one h ha0).trans (le_add_right le_rfl)
  · have hu : u^a ≤ u := by simpa using ENNReal.rpow_le_rpow_of_exponent_le (le_of_not_ge h) ha1
    exact hu.trans (le_add_left le_rfl)

lemma poissonRandomMeasureLaw_fractional_moment {S : Type*} [MeasurableSpace S] [Nonempty S]
    (κ : Measure S) [SFinite κ] {f g : S → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hfin : ∫⁻ x, f x ∂κ ≠ ⊤) (hgin : ∫⁻ x, (g x)^a ∂κ ≠ ⊤) :
    (∫⁻ η, (∫⁻ x, f x+g x ∂η)^a ∂poissonRandomMeasureLaw κ) ≠ ⊤ := by
  have hbound : ∀ᵐ η ∂poissonRandomMeasureLaw κ,
      (∫⁻ x, f x+g x ∂η)^a ≤ 1+(∫⁻ x, f x ∂η)+(∫⁻ x, (g x)^a ∂η) := by
    filter_upwards [poissonRandomMeasureLaw_rpow_lintegral_le κ hg ha ha1] with η hη
    rw [lintegral_add_left hf]
    exact (ENNReal.rpow_add_le_add_rpow _ _ ha.le ha1).trans
      (add_le_add (ennreal_rpow_le_one_add ha.le ha1 _) hη)
  apply ne_top_of_le_ne_top _ (lintegral_mono_ae hbound)
  rw [lintegral_add_left (f := fun η => 1+(∫⁻ x, f x ∂η)) (measurable_const.add (Measure.measurable_lintegral hf)),
    lintegral_add_left (f := fun _ => (1 : ℝ≥0∞)) measurable_const,lintegral_const,measure_univ,one_mul,
    poissonRandomMeasureLaw_campbell κ hf,poissonRandomMeasureLaw_campbell κ (hg.pow_const a)]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨by simp,hfin⟩,hgin⟩

lemma stableLogIntensity_of_integrable {b : ℝ} (hb : 0 ≤ b) {f : ℝ → ℝ}
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hi : Integrable (fun x => b * Real.exp (-b*x) * f x)) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂stableLogIntensity b) ≠ ⊤ := by
  unfold stableLogIntensity
  rw [lintegral_withDensity_eq_lintegral_mul volume (by fun_prop) hf.ennreal_ofReal]
  have he (x : ℝ) : ENNReal.ofReal (b * Real.exp (-b*x)) * ENNReal.ofReal (f x) =
      ENNReal.ofReal (b * Real.exp (-b*x) * f x) :=
    (ENNReal.ofReal_mul (mul_nonneg hb (Real.exp_pos _).le)).symm
  simp only [Pi.mul_apply]
  simp_rw [he]
  exact ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x =>
    mul_nonneg (mul_nonneg hb (Real.exp_pos _).le) (hf0 x))).mp hi.hasFiniteIntegral).ne

lemma stableLogIntensity_small_moment {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    (∫⁻ x, (Iic 0).indicator (fun y => ENNReal.ofReal (Real.exp y)) x
      ∂stableLogIntensity b) ≠ ⊤ := by
  have hi := ((integrableOn_exp_mul_Iic (a := 1-b) (by linarith) 0).integrable_indicator
    measurableSet_Iic).const_mul b
  have he (x : ℝ) : b*Real.exp (-b*x) * (Iic 0).indicator Real.exp x =
      b * (Iic 0).indicator (fun y => Real.exp ((1-b)*y)) x := by
    by_cases hx : x ∈ Iic 0
    · simp only [indicator_of_mem hx]
      rw [mul_assoc,← Real.exp_add]
      congr 2
      ring
    · simp [indicator_of_notMem hx]
  have hh := stableLogIntensity_of_integrable (f := (Iic (0 : ℝ)).indicator Real.exp) hb0.le (Real.measurable_exp.indicator measurableSet_Iic)
    (fun x => indicator_nonneg (fun _ _ => (Real.exp_pos _).le) x) (by simpa only [he] using hi)
  convert hh using 1
  congr 1
  funext x
  by_cases hx : x ∈ Iic 0 <;> simp [hx]

lemma stableLogIntensity_large_moment {b a : ℝ} (hb : 0 ≤ b) (hab : a < b) :
    (∫⁻ x, (Ioi 0).indicator (fun y => ENNReal.ofReal (Real.exp (a*y))) x
      ∂stableLogIntensity b) ≠ ⊤ := by
  have hi := ((integrableOn_exp_mul_Ioi (a := a-b) (by linarith) 0).integrable_indicator
    measurableSet_Ioi).const_mul b
  have he (x : ℝ) : b*Real.exp (-b*x) * (Ioi 0).indicator (fun y => Real.exp (a*y)) x =
      b * (Ioi 0).indicator (fun y => Real.exp ((a-b)*y)) x := by
    by_cases hx : x ∈ Ioi 0
    · simp only [indicator_of_mem hx]
      rw [mul_assoc,← Real.exp_add]
      congr 2
      ring
    · simp [indicator_of_notMem hx]
  have hh := stableLogIntensity_of_integrable (f := (Ioi (0 : ℝ)).indicator (fun y => Real.exp (a*y))) hb ((measurable_const.mul measurable_id).exp.indicator measurableSet_Ioi)
    (fun x => indicator_nonneg (fun _ _ => (Real.exp_pos _).le) x) (by simpa only [he] using hi)
  convert hh using 1
  congr 1
  funext x
  by_cases hx : x ∈ Ioi 0 <;> simp [hx]

lemma stablePoissonTotal_fractional_integrable {b a : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (ha0 : 0 ≤ a) (hab : a < b) :
    Integrable (fun η => (stablePoissonTotal η)^a) (poissonRandomMeasureLaw (stableLogIntensity b)) := by
  rcases ha0.eq_or_lt with h | ha
  · rw [← h]
    simp only [Real.rpow_zero]
    exact integrable_const 1
  have hh := poissonRandomMeasureLaw_fractional_moment (stableLogIntensity b)
    (f := (Iic (0 : ℝ)).indicator (fun y => ENNReal.ofReal (Real.exp y)))
    (g := (Ioi (0 : ℝ)).indicator (fun y => ENNReal.ofReal (Real.exp y)))
    ((Real.measurable_exp.ennreal_ofReal).indicator measurableSet_Iic)
    ((Real.measurable_exp.ennreal_ofReal).indicator measurableSet_Ioi)
    ha (hab.trans hb1).le (stableLogIntensity_small_moment hb0 hb1)
  have he (x : ℝ) : ((Ioi 0).indicator (fun y => ENNReal.ofReal (Real.exp y)) x)^a =
      (Ioi 0).indicator (fun y => ENNReal.ofReal (Real.exp (a*y))) x := by
    by_cases hx : x ∈ Ioi 0
    · simp only [indicator_of_mem hx]
      rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,mul_comm x a]
    · simp [indicator_of_notMem hx,ha]
  simp_rw [he] at hh
  specialize hh (stableLogIntensity_large_moment hb0.le hab)
  have he' (x : ℝ) : (Iic 0).indicator (fun y => ENNReal.ofReal (Real.exp y)) x +
      (Ioi 0).indicator (fun y => ENNReal.ofReal (Real.exp y)) x = ENNReal.ofReal (Real.exp x) := by
    by_cases hx : x ≤ 0 <;> simp [hx,not_lt.mpr,lt_of_not_ge]
  simp_rw [he'] at hh
  apply Integrable.mono' (integrable_toReal_of_lintegral_ne_top
      ((Measure.measurable_lintegral Real.measurable_exp.ennreal_ofReal).pow_const a).aemeasurable hh)
    ((stablePoissonTotal_measurable.pow_const a).aestronglyMeasurable)
  exact ae_of_all _ fun η => by
    simp only [stablePoissonTotal,Real.norm_eq_abs,ENNReal.toReal_rpow]
    rw [abs_of_nonneg ENNReal.toReal_nonneg]

variable {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]

lemma tilt_replica_integral {v : S → ℝ} (hv : Measurable v)
    {C : ℝ} (hC : 0 ≤ C) (hvC : ∀ x, |v x| ≤ C) (n : ℕ) (t : ℝ)
    (F : (Fin n → S) → ℝ) :
    tiltMean (Measure.pi fun _ : Fin n => μ) (replicaPotential v n) F t =
      ∫ x, F x ∂Measure.pi (fun _ : Fin n => tiltLaw μ v t) := by
  rw [← tilt_law_pi μ hv hC hvC n t,tilt_law_integral _
    (replicaPotential_measurable hv n) (mul_nonneg (Nat.cast_nonneg n) hC)
    (replicaPotential_bound hvC n)]

end SphericalPerceptronFreeEnergy
end

end OAI
end


-- SOURCE OAI.Probability.Perceptron.Interpolation.TiltReplicaCoordinate
section
namespace OAI

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators BoundedContinuousFunction
namespace SphericalPerceptronFreeEnergy
open Matrix
open scoped InnerProductSpace
variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
section ReplicaCalculus
variable {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]

lemma tilt_replica_coordinate {v F : S → ℝ} (hv : Measurable v) (hF : Measurable F)
    {C : ℝ} (hC : 0 ≤ C) (hvC : ∀ x, |v x| ≤ C) (n : ℕ) (j : Fin n) (t : ℝ) :
    tiltMean (Measure.pi fun _ : Fin n => μ) (replicaPotential v n) (fun x => F (x j)) t =
      tiltMean μ v F t := by
  have := tilt_law_probability μ hv hC hvC t
  rw [tilt_replica_integral μ hv hC hvC,← tilt_law_integral μ hv hC hvC t]
  have he := measurePreserving_eval (fun _ : Fin n => tiltLaw μ v t) j
  conv_rhs => rw [← he.map_eq,integral_map he.measurable.aemeasurable hF.aestronglyMeasurable]

lemma tilt_mean_sum {ι : Type*} (s : Finset ι) {v : S → ℝ} {F : ι → S → ℝ}
    (hv : Measurable v) (hF : ∀ i ∈ s, Measurable (F i))
    {C : ℝ} {D : ι → ℝ} (hC : 0 ≤ C) (hvC : ∀ x, |v x| ≤ C)
    (hFD : ∀ i ∈ s, ∀ x, |F i x| ≤ D i) (t : ℝ) :
    tiltMean μ v (fun x => ∑ i ∈ s, F i x) t = ∑ i ∈ s, tiltMean μ v (F i) t := by
  have := tilt_law_probability μ hv hC hvC t
  simp_rw [← tilt_law_integral μ hv hC hvC t]
  exact integral_finsetSum s fun i hi => Integrable.of_bound (hF i hi).aestronglyMeasurable
    (D i) (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hFD i hi x)

lemma tilt_replica_sum {v F : S → ℝ} (hv : Measurable v) (hF : Measurable F)
    {C D : ℝ} (hC : 0 ≤ C) (hvC : ∀ x, |v x| ≤ C) (hFD : ∀ x, |F x| ≤ D)
    (n : ℕ) (t : ℝ) :
    tiltMean (Measure.pi fun _ : Fin n => μ) (replicaPotential v n) (replicaPotential F n) t =
      n * tiltMean μ v F t := by
  change tiltMean (Measure.pi fun _ : Fin n => μ) (replicaPotential v n)
    (fun x => ∑ i, F (x i)) t = _
  rw [tilt_mean_sum (Measure.pi fun _ : Fin n => μ) Finset.univ
    (F := fun i (x : Fin n → S) => F (x i)) (replicaPotential_measurable hv n)
    (fun i _ => hF.comp (measurable_pi_apply i)) (mul_nonneg (Nat.cast_nonneg n) hC)
    (replicaPotential_bound hvC n) (fun i _ x => hFD (x i))]
  simp_rw [tilt_replica_coordinate μ hv hF hC hvC]
  simp

lemma tilt_replica_new_product {n : ℕ} {v F : S → ℝ} {G : (Fin n → S) → ℝ}
    (hv : Measurable v) (hF : Measurable F) (hG : Measurable G)
    {C D B : ℝ} (hC : 0 ≤ C) (hvC : ∀ x, |v x| ≤ C)
    (hFD : ∀ x, |F x| ≤ D) (hGB : ∀ x, |G x| ≤ B) (t : ℝ) :
    tiltMean (Measure.pi fun _ : Fin (n+1) => μ) (replicaPotential v (n+1))
      (fun x => F (x 0) * G (fun j => x j.succ)) t =
      tiltMean μ v F t * tiltMean (Measure.pi fun _ : Fin n => μ) (replicaPotential v n) G t := by
  have := tilt_law_probability μ hv hC hvC t
  simp_rw [tilt_replica_integral μ hv hC hvC]
  rw [← tilt_law_integral μ hv hC hvC t]
  let ν := tiltLaw μ v t
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) 0).symm
  rw [← he.integral_comp' (fun x => F (x 0) * G (fun j => x j.succ))]
  change (∫ p : S × (Fin n → S), F ((Fin.insertNth 0 p.1 p.2 : Fin (n+1) → S) 0) *
    G (fun j => (Fin.insertNth 0 p.1 p.2 : Fin (n+1) → S) j.succ)
      ∂ν.prod (Measure.pi fun _ => ν)) = _
  simp only [Fin.insertNth_zero',Fin.cons_zero,Fin.cons_succ]
  have hFi : Integrable F ν := Integrable.of_bound hF.aestronglyMeasurable D
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hFD x)
  have hGi : Integrable G (Measure.pi fun _ : Fin n => ν) := Integrable.of_bound
    hG.aestronglyMeasurable B (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hGB x)
  rw [integral_prod _ (hFi.mul_prod hGi)]
  simp_rw [integral_const_mul]
  rw [integral_mul_const]

omit [MeasurableSpace S] in
lemma gaussianField_replica (m n : ℕ) (v : Fin m → S → ℝ) (g : Fin m → ℝ)
    (x : Fin n → S) :
    replicaPotential (gaussianField m v g) n x =
      gaussianField m (fun i => replicaPotential (v i) n) g x := by
  simp only [gaussianField,replicaPotential,Finset.mul_sum]
  exact Finset.sum_comm

omit [MeasurableSpace S] in
lemma replicaPotential_add_field (m n : ℕ) (v : Fin m → S → ℝ) (h : S → ℝ)
    (s : ℝ) (g : Fin m → ℝ) :
    replicaPotential (fun x => h x+s*gaussianField m v g x) n =
      fun x => replicaPotential h n x +
        s*gaussianField m (fun i => replicaPotential (v i) n) g x := by
  funext x
  simp only [replicaPotential,Finset.sum_add_distrib,Finset.mul_sum,gaussianField]
  congr 1
  exact Finset.sum_comm

end ReplicaCalculus

section ReplicaField
variable {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]

lemma gaussian_replica_coordinate_ibp (m n : ℕ) (i : Fin (m+1)) (j : Fin n)
    {v : Fin (m+1) → S → ℝ} {h : S → ℝ} {G : (Fin n → S) → ℝ}
    (hv : ∀ l, Measurable (v l)) (hh : Measurable h) (hG : Measurable G)
    {C A D : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hvC : ∀ l x, |v l x| ≤ C) (hhA : ∀ x, |h x| ≤ A) (hGD : ∀ x, |G x| ≤ D)
    (s : ℝ) :
    let H := fun (g : Fin (m+1) → ℝ) (x : S) => h x+s*gaussianField (m+1) v g x
    (∫ g, g i * tiltMean (Measure.pi fun _ : Fin n => μ) (replicaPotential (H g) n)
      (fun x => v i (x j)*G x) 1 ∂Measure.pi (fun _ => gaussianReal 0 1)) =
    s * ∫ g,
      tiltMean (Measure.pi fun _ : Fin n => μ) (replicaPotential (H g) n)
        (fun x => replicaPotential (v i) n x * (v i (x j)*G x)) 1 -
      n * tiltMean (Measure.pi fun _ : Fin (n+1) => μ) (replicaPotential (H g) (n+1))
        (fun x => v i (x 0) * (v i (x j.succ)*G (fun l => x l.succ))) 1
      ∂Measure.pi (fun _ => gaussianReal 0 1) := by
  dsimp only
  let H := fun (g : Fin (m+1) → ℝ) (x : S) => h x+s*gaussianField (m+1) v g x
  have hFi : Measurable (fun x : Fin n → S => v i (x j)*G x) :=
    ((hv i).comp (measurable_pi_apply j)).mul hG
  have hFB (x : Fin n → S) : |v i (x j)*G x| ≤ C*D := by
    rw [abs_mul]; exact mul_le_mul (hvC i (x j)) (hGD x) (abs_nonneg _) hC
  have hi := gaussian_field_coordinate_ibp (Measure.pi fun _ : Fin n => μ) (n := m) i
    (fun l => replicaPotential_measurable (hv l) n) (replicaPotential_measurable hh n) hFi
    (mul_nonneg (Nat.cast_nonneg n) hC) (mul_nonneg (Nat.cast_nonneg n) hA)
    (mul_nonneg hC hD) (fun l => replicaPotential_bound (hvC l) n)
    (replicaPotential_bound hhA n) hFB s
  simp_rw [← replicaPotential_add_field] at hi
  refine hi.trans ?_
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun g => ?_
  have hHm : Measurable (H g) := hh.add (((gaussianField_measurable hv).comp
    (measurable_const.prodMk measurable_id)).const_mul s)
  have hHb (x : S) : |H g x| ≤ A+|s| *((∑ l, |g l|)*C) := by
    exact (abs_add_le _ _).trans (add_le_add (hhA x) (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (gaussianField_bound hvC g x) (abs_nonneg s)))
  change _ - _ * tiltMean (Measure.pi fun _ : Fin n => μ) (replicaPotential (H g) n)
    (replicaPotential (v i) n) 1 = _
  rw [tilt_replica_sum μ hHm (hv i) (by positivity) hHb (hvC i)]
  change _ = _ - (n : ℝ) * tiltMean (Measure.pi fun _ : Fin (n+1) => μ)
    (replicaPotential (H g) (n+1))
    (fun x => v i (x 0) * ((fun y : Fin n → S => v i (y j)*G y) (fun l => x l.succ))) 1
  rw [tilt_replica_new_product μ hHm (hv i) hFi (by positivity) hHb (hvC i) hFB]
  ring

end ReplicaField

lemma gamma_lintegral_positive_scale {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (t^(a-1) * Real.exp (-t*r))) =
      ENNReal.ofReal (r^(-a) * Real.Gamma a) := by
  have hi : IntegrableOn (fun t : ℝ => t^(a-1) * Real.exp (-t*r)) (Ioi 0) := by
    convert integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a-1)
      (b := r) (by linarith) (by norm_num) hr using 1
    funext t
    simp only [Real.rpow_one]
    congr 2
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal hi (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)]
  congr 1
  calc
    (∫ t : ℝ in Ioi 0, t^(a-1)*Real.exp (-t*r)) =
      ∫ t : ℝ in Ioi 0, t^(a-1)*Real.exp (-(r*t)) := by
        congr 1; funext t; congr 2; ring
    _ = (1/r)^a * Real.Gamma a := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr
    _ = r^(-a) * Real.Gamma a := by
      rw [one_div,Real.inv_rpow hr.le,Real.rpow_neg hr.le]

lemma integrable_rpow_neg_of_laplace {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {S : Ω → ℝ}
    (hS : Measurable S) (hpos : ∀ᵐ ω ∂P, 0 < S ω)
    {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hLap : ∀ t : ℝ, 0 < t → (∫ ω, Real.exp (-t*S ω) ∂P) = Real.exp (-c*t^b))
    {a : ℝ} (ha : 0 < a) : Integrable (fun ω => S ω ^ (-a)) P := by
  let K := fun (ω : Ω) (t : ℝ) => ENNReal.ofReal (t^(a-1)*Real.exp (-t*S ω))
  have hm : Measurable (Function.uncurry K) := by dsimp [K]; fun_prop
  have hexp (t : ℝ) (ht : 0 < t) : Integrable (fun ω => Real.exp (-t*S ω)) P := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards [hpos] with ω hω
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hinner (t : ℝ) (ht : 0 < t) :
      (∫⁻ ω, K ω t ∂P) = ENNReal.ofReal (t^(a-1)*Real.exp (-c*t^b)) := by
    dsimp [K]
    simp_rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal (hexp t ht) (ae_of_all _ fun _ => (Real.exp_pos _).le),
      hLap t ht]
  have hi : (∫⁻ t : ℝ in Ioi 0, ∫⁻ ω, K ω t ∂P) ≠ ⊤ := by
    have hfinite := (integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := a-1) (p := b) (b := c) (by linarith) hb hc).hasFiniteIntegral
    have hfinite' : (∫⁻ t : ℝ in Ioi 0,
        ENNReal.ofReal (t^(a-1)*Real.exp (-c*t^b))) < ⊤ := by
      apply (hasFiniteIntegral_iff_ofReal _).mp hfinite
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
    apply ne_top_of_le_ne_top hfinite'.ne
    apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hinner t ht
  have hi' : (∫⁻ ω, ENNReal.ofReal (S ω^(-a)*Real.Gamma a) ∂P) ≠ ⊤ := by
    rw [← lintegral_congr_ae (hpos.mono fun ω hω => gamma_lintegral_positive_scale ha hω)]
    change (∫⁻ ω, (∫⁻ t : ℝ in Ioi 0, K ω t) ∂P) ≠ ⊤
    rw [lintegral_lintegral_swap hm.aemeasurable]
    exact hi
  have hnonneg : ∀ᵐ ω ∂P, 0 ≤ S ω^(-a)*Real.Gamma a :=
    hpos.mono fun ω hω => mul_nonneg (Real.rpow_nonneg hω.le _) (Real.Gamma_pos_of_pos ha).le
  have hprod : Integrable (fun ω => S ω^(-a)*Real.Gamma a) P :=
    ⟨(hS.pow_const (-a) |>.mul_const (Real.Gamma a)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnonneg).mpr hi'.lt_top⟩
  have hh := hprod.div_const (Real.Gamma a)
  simpa only [mul_div_assoc, div_self (Real.Gamma_pos_of_pos ha).ne', mul_one] using hh

lemma stablePoissonTotal_negative_integrable {b a : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (ha : 0 < a) : Integrable (fun η => stablePoissonTotal η ^ (-a))
      (poissonRandomMeasureLaw (stableLogIntensity b)) := by
  exact integrable_rpow_neg_of_laplace _ stablePoissonTotal_measurable
    (stablePoissonTotal_pos hb0 hb1) hb0
    (ENNReal.toReal_pos (stableLaplaceConstant_positive hb0).ne' (stableLaplaceConstant_finite hb0 hb1))
    (fun _ ht => stablePoissonTotal_laplace hb0 hb1 ht) ha

section GibbsConvex
variable {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]

lemma tilt_log_partition_deriv {v : S → ℝ} (hv : Measurable v)
    {C : ℝ} (hC : 0 ≤ C) (hvC : ∀ x, |v x| ≤ C) (t : ℝ) :
    HasDerivAt (fun u => Real.log (tiltPartition μ v u)) (tiltMean μ v v t) t := by
  exact (tilt_partition_deriv μ hv hC hvC t).log (tilt_partition_pos μ hv hC hvC t).ne'

lemma tilt_variance_eq {v : S → ℝ} (hv : Measurable v)
    {C : ℝ} (hC : 0 ≤ C) (hvC : ∀ x, |v x| ≤ C) (t : ℝ) :
    tiltMean μ v (fun x => v x * v x) t - tiltMean μ v v t * tiltMean μ v v t =
      variance v (tiltLaw μ v t) := by
  have := tilt_law_probability μ hv hC hvC t
  have hLp : MemLp v 2 (tiltLaw μ v t) := memLp_of_bounded
    (ae_of_all _ fun x => abs_le.mp (hvC x)) hv.aestronglyMeasurable 2
  rw [variance_eq_sub hLp]
  simp_rw [tilt_law_integral μ hv hC hvC t]
  simp only [pow_two]
  rfl

lemma tilt_mean_potential_monotone {v : S → ℝ} (hv : Measurable v)
    {C : ℝ} (hC : 0 ≤ C) (hvC : ∀ x, |v x| ≤ C) : Monotone (tiltMean μ v v) := by
  apply monotone_of_hasDerivAt_nonneg (tilt_mean_deriv μ hv hv hC hC hvC hvC)
  intro t
  change 0 ≤ tiltMean μ v (fun x => v x*v x) t - tiltMean μ v v t*tiltMean μ v v t
  rw [tilt_variance_eq μ hv hC hvC]
  exact variance_nonneg _ _

lemma tilt_log_partition_convex {v : S → ℝ} (hv : Measurable v)
    {C : ℝ} (hC : 0 ≤ C) (hvC : ∀ x, |v x| ≤ C) :
    ConvexOn ℝ Set.univ (fun t => Real.log (tiltPartition μ v t)) := by
  have hd := tilt_log_partition_deriv μ hv hC hvC
  apply Monotone.convexOn_univ_of_deriv (fun t => (hd t).differentiableAt)
  have he : deriv (fun t => Real.log (tiltPartition μ v t)) = tiltMean μ v v :=
    funext fun t => (hd t).deriv
  rw [he]
  exact tilt_mean_potential_monotone μ hv hC hvC

end GibbsConvex

lemma convex_contact_derivative_bound {f A : ℝ → ℝ} {u s d dA C : ℝ}
    (hs : 0 < s) (hf : ConvexOn ℝ Set.univ f) (hd : HasDerivAt f d u)
    (hp : A (u+s)-A u-s*dA ≤ C*s^2)
    (hm : A (u-s)-A u+s*dA ≤ C*s^2) :
    |d-dA| ≤ C*s + (|f (u+s)-A (u+s)| + 2*|f u-A u| + |f (u-s)-A (u-s)|)/s := by
  have hu := hf.le_slope_of_hasDerivAt (Set.mem_univ u) (Set.mem_univ (u+s))
    (by linarith : u < u+s) hd
  have hl := hf.slope_le_of_hasDerivAt (Set.mem_univ (u-s)) (Set.mem_univ u)
    (by linarith : u-s < u) hd
  simp only [slope_def_field] at hu hl
  have he1 : u+s-u = s := by ring
  have he2 : u-(u-s) = s := by ring
  rw [he1,le_div_iff₀ hs] at hu
  rw [he2,div_le_iff₀ hs] at hl
  apply (abs_le).mpr
  constructor
  · apply (mul_le_mul_iff_of_pos_right hs).mp
    rw [neg_mul,add_mul,div_mul_cancel₀ _ hs.ne']
    nlinarith [le_abs_self (f (u-s)-A (u-s)),neg_abs_le (f u-A u),
      abs_nonneg (f (u+s)-A (u+s)),abs_nonneg (f u-A u)]
  · apply (mul_le_mul_iff_of_pos_right hs).mp
    rw [add_mul,div_mul_cancel₀ _ hs.ne']
    nlinarith [le_abs_self (f (u+s)-A (u+s)),neg_abs_le (f u-A u),
      abs_nonneg (f (u-s)-A (u-s)),abs_nonneg (f u-A u)]

lemma poissonRandomMeasureLaw_superposition {S : Type*} [MeasurableSpace S] [Nonempty S]
    (κ ζ : Measure S) [SFinite κ] [SFinite ζ] :
    ((poissonRandomMeasureLaw κ).prod (poissonRandomMeasureLaw ζ)).map
      (fun p => p.1+p.2) = poissonRandomMeasureLaw (κ+ζ) := by
  have hm : Measurable (fun p : Measure S × Measure S => p.1+p.2) := by fun_prop
  apply measureLaw_eq_of_laplace
  intro f hf hf0
  rw [integral_map hm.aemeasurable (poissonLaplace_measurable hf).aestronglyMeasurable]
  have hsum (p : Measure S × Measure S) : poissonLaplace f (p.1+p.2) =
      poissonLaplace f p.1 * poissonLaplace f p.2 := by
    simp only [poissonLaplace,lintegral_add_measure,expNegENNReal_add]
  simp_rw [hsum]
  have hi (ν : Measure S) [SFinite ν] : Integrable (poissonLaplace f) (poissonRandomMeasureLaw ν) :=
    Integrable.of_bound (poissonLaplace_measurable hf).aestronglyMeasurable 1
      (ae_of_all _ fun η => by simpa only [Real.norm_eq_abs,abs_of_nonneg (poissonLaplace_bounds f η).1]
        using (poissonLaplace_bounds f η).2)
  rw [integral_prod _ ((hi κ).mul_prod (hi ζ))]
  simp_rw [integral_const_mul]
  rw [integral_mul_const,poissonRandomMeasureLaw_laplace κ hf hf0,
    poissonRandomMeasureLaw_laplace ζ hf hf0,poissonRandomMeasureLaw_laplace (κ+ζ) hf hf0,
    lintegral_add_measure,expNegENNReal_add]

lemma poissonRandomMeasureLaw_of_finite {S : Type*} [MeasurableSpace S] [Nonempty S]
    (κ : Measure S) [IsFiniteMeasure κ] :
    poissonRandomMeasureLaw κ = finitePoissonLaw (κ univ).toNNReal (finiteIntensityMarks κ) := by
  apply measureLaw_eq_of_laplace
  intro f hf hf0
  rw [poissonRandomMeasureLaw_laplace κ hf hf0,finitePoissonLaw_laplace_nonneg _ _ hf hf0]
  have hi : Integrable (fun x => 1 - Real.exp (-f x)) (finiteIntensityMarks κ) := by
    apply Integrable.of_bound (measurable_const.sub hf.neg.exp).aestronglyMeasurable 1
    exact ae_of_all _ fun x => by
      change |1-Real.exp (-f x)| ≤ 1
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf0 x))))]
      linarith [Real.exp_pos (-f x)]
  congr 1
  calc
    _ = ((κ univ).toNNReal : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (1-Real.exp (-f x))
        ∂finiteIntensityMarks κ := by
      conv_lhs => rw [← finiteIntensityMarks_smul κ]
      rw [lintegral_smul_measure]
      rfl
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        (ae_of_all _ fun x => sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf0 x)))),
        ENNReal.ofReal_mul (NNReal.coe_nonneg _),ENNReal.ofReal_coe_nnreal]

lemma aemeasurable_randomMeasure_lintegral_of_finite {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} {A : Ω → Measure S}
    (hA : Measurable A) (hfinite : ∀ᵐ ω ∂P, A ω univ < ⊤)
    {H : Ω × S → ℝ≥0∞} (hH : Measurable H) :
    AEMeasurable (fun ω => ∫⁻ x, H (ω,x) ∂A ω) P := by
  have hm : Measurable (fun ω => ⨆ n : ℕ, ∫⁻ x, H (ω,x) ∂finiteMeasureCutKernel n (A ω)) := by
    apply Measurable.iSup
    intro n
    exact hH.lintegral_kernel_prod_right' (κ := (finiteMeasureCutKernel n).comap A hA)
  apply hm.aemeasurable.congr
  filter_upwards [hfinite] with ω hω
  apply le_antisymm
  · apply iSup_le
    intro n
    change (∫⁻ x, H (ω,x) ∂(if A ω univ ≤ n then A ω else 0)) ≤ _
    split_ifs <;> simp
  · obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt hω.ne
    calc
      (∫⁻ x, H (ω,x) ∂A ω) = ∫⁻ x, H (ω,x) ∂finiteMeasureCutKernel n (A ω) := by
        change _ = ∫⁻ x, H (ω,x) ∂(if A ω univ ≤ n then A ω else 0)
        rw [ite_eq_left hn.le]
      _ ≤ _ := le_iSup (fun m : ℕ => ∫⁻ x, H (ω,x) ∂finiteMeasureCutKernel m (A ω)) n

lemma poissonRandomMeasureLaw_ae_restrict_finite {S : Type*} [MeasurableSpace S] [Nonempty S]
    (κ : Measure S) [SFinite κ] {E : Set S} (hE : MeasurableSet E) (hκ : κ E < ⊤) :
    ∀ᵐ η ∂poissonRandomMeasureLaw κ, (η.restrict E) univ < ⊤ := by
  have he : (∫⁻ η, η E ∂poissonRandomMeasureLaw κ) = κ E := by
    simpa only [lintegral_indicator hE,lintegral_one,Measure.restrict_apply_univ]
      using poissonRandomMeasureLaw_campbell κ (measurable_const.indicator hE :
        Measurable (E.indicator (fun _ : S => (1 : ℝ≥0∞))))
  simpa only [Measure.restrict_apply_univ] using
    ae_lt_top (Measure.measurable_coe hE) (he ▸ hκ.ne)

lemma poissonRandomMeasureLaw_ae_null {S : Type*} [MeasurableSpace S] [Nonempty S]
    (κ : Measure S) [SFinite κ] {E : Set S} (hE : MeasurableSet E) (hκ : κ E = 0) :
    ∀ᵐ η ∂poissonRandomMeasureLaw κ, η E = 0 := by
  have he : (∫⁻ η, η E ∂poissonRandomMeasureLaw κ) = 0 := by
    rw [← hκ]
    simpa only [lintegral_indicator hE,lintegral_one,Measure.restrict_apply_univ]
      using poissonRandomMeasureLaw_campbell κ (measurable_const.indicator hE :
        Measurable (E.indicator (fun _ : S => (1 : ℝ≥0∞))))
  exact (lintegral_eq_zero_iff (Measure.measurable_coe hE)).mp he

lemma stablePoissonTotal_rpow_integrable {b a : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hab : a < b) : Integrable (fun η => stablePoissonTotal η ^ a)
      (poissonRandomMeasureLaw (stableLogIntensity b)) := by
  by_cases ha : 0 ≤ a
  · exact stablePoissonTotal_fractional_integrable hb0 hb1 ha hab
  · have ha' : 0 < -a := neg_pos.mpr (lt_of_not_ge ha)
    simpa only [neg_neg] using stablePoissonTotal_negative_integrable hb0 hb1 ha'

lemma log_sq_le_two_rpow {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    (Real.log x)^2 ≤ (x^(2*ε)+x^(-(2*ε)))/ε^2 := by
  have hpow : (x^ε/ε)^2 = x^(2*ε)/ε^2 := by
    rw [div_pow,← Real.rpow_two,← Real.rpow_mul hx.le]
    congr 2
    ring
  have hinvpow : ((x⁻¹)^ε/ε)^2 = x^(-(2*ε))/ε^2 := by
    rw [div_pow,← Real.rpow_two,← Real.rpow_mul (inv_nonneg.mpr hx.le),
      Real.inv_rpow hx.le,← Real.rpow_neg hx.le]
    congr 2
    ring
  by_cases hl : 0 ≤ Real.log x
  · have hh := pow_le_pow_left₀ hl (Real.log_le_rpow_div hx.le hε) 2
    rw [hpow] at hh
    exact hh.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right (Real.rpow_nonneg hx.le _)) (sq_nonneg ε))
  · have hh := pow_le_pow_left₀ (le_of_lt (neg_pos.mpr (lt_of_not_ge hl)))
      (show -Real.log x ≤ (x⁻¹)^ε/ε by
        simpa only [Real.log_inv] using Real.log_le_rpow_div (inv_nonneg.mpr hx.le) hε) 2
    rw [neg_sq,hinvpow] at hh
    exact hh.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left (Real.rpow_nonneg hx.le _)) (sq_nonneg ε))

lemma stablePoissonTotal_weighted_log_sq_integrable {b a : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hab : a < b) : Integrable (fun η => stablePoissonTotal η ^ a *
      (Real.log (stablePoissonTotal η))^2) (poissonRandomMeasureLaw (stableLogIntensity b)) := by
  let ε : ℝ := (b-a)/4
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hplus : a+2*ε < b := by dsimp [ε]; linarith
  have hminus : a-2*ε < b := by linarith
  have hI := ((stablePoissonTotal_rpow_integrable hb0 hb1 hplus).add
    (stablePoissonTotal_rpow_integrable hb0 hb1 hminus)).div_const (ε^2)
  apply hI.mono' ((stablePoissonTotal_measurable.pow_const a).mul
    (stablePoissonTotal_measurable.log.pow_const (2 : ℕ))).aestronglyMeasurable
  filter_upwards [stablePoissonTotal_pos hb0 hb1] with η hη
  change |stablePoissonTotal η^a*(Real.log (stablePoissonTotal η))^2| ≤
    (stablePoissonTotal η^(a+2*ε)+stablePoissonTotal η^(a-2*ε))/ε^2
  rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hη.le _) (sq_nonneg _))]
  calc
    _ ≤ stablePoissonTotal η ^ a * ((stablePoissonTotal η ^ (2*ε)+
        stablePoissonTotal η ^ (-(2*ε)))/ε^2) :=
      mul_le_mul_of_nonneg_left (log_sq_le_two_rpow hη hε) (Real.rpow_nonneg hη.le _)
    _ = _ := by
      rw [← mul_div_assoc,mul_add,← Real.rpow_add hη,← Real.rpow_add hη]
      rfl

end SphericalPerceptronFreeEnergy
end

end OAI
end


-- SOURCE OAI.Probability.Perceptron.Cascade.StablePoissonTotalLogMemLpTwo
section
namespace OAI

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators BoundedContinuousFunction
namespace SphericalPerceptronFreeEnergy
open Matrix
open scoped InnerProductSpace
variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma stablePoissonTotal_log_memLp_two {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    MemLp (fun η => Real.log (stablePoissonTotal η)) 2
      (poissonRandomMeasureLaw (stableLogIntensity b)) := by
  apply (memLp_two_iff_integrable_sq stablePoissonTotal_measurable.log.aestronglyMeasurable).mpr
  simpa only [Real.rpow_zero,one_mul] using
    stablePoissonTotal_weighted_log_sq_integrable (a := 0) hb0 hb1 hb0

end SphericalPerceptronFreeEnergy

end

end OAI
end


-- SOURCE OAI.Probability.Perceptron.Cascade.PoissonWeightedTotal
section
namespace OAI

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators BoundedContinuousFunction
namespace SphericalPerceptronFreeEnergy
@[fun_prop] lemma measurable_measure_restrict {S : Type*} [MeasurableSpace S]
    {E : Set S} (hE : MeasurableSet E) : Measurable (fun η : Measure S => η.restrict E) := by
  apply Measure.measurable_of_measurable_coe
  intro t ht
  simp only [Measure.restrict_apply ht]
  exact Measure.measurable_coe (ht.inter hE)

lemma poissonRandomMeasureLaw_mecke_finite {S : Type*} [MeasurableSpace S] [Nonempty S]
    (κ : Measure S) [IsFiniteMeasure κ]
    {H : Measure S × S → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ η, ∫⁻ x, H (η,x) ∂η ∂poissonRandomMeasureLaw κ) =
      ∫⁻ x, ∫⁻ η, H (Measure.dirac x + η,x) ∂poissonRandomMeasureLaw κ ∂κ := by
  rw [poissonRandomMeasureLaw_of_finite κ,finitePoissonLaw_mecke _ _ hH]
  calc
    _ = ∫⁻ x, ∫⁻ η, H (Measure.dirac x+η,x)
        ∂finitePoissonLaw (κ univ).toNNReal (finiteIntensityMarks κ)
        ∂((κ univ).toNNReal : ℝ≥0∞) • finiteIntensityMarks κ := by
      rw [lintegral_smul_measure]; rfl
    _ = _ := by rw [finiteIntensityMarks_smul κ]

lemma poissonRandomMeasureLaw_mecke_restrict {S : Type*} [MeasurableSpace S] [Nonempty S]
    (κ : Measure S) [SFinite κ] {E : Set S} (hE : MeasurableSet E) (hκ : κ E < ⊤)
    {H : Measure S × S → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ η, ∫⁻ x in E, H (η,x) ∂η ∂poissonRandomMeasureLaw κ) =
      ∫⁻ x in E, ∫⁻ η, H (Measure.dirac x + η,x) ∂poissonRandomMeasureLaw κ ∂κ := by
  let ν := κ.restrict E
  let ζ := κ.restrict Eᶜ
  let P := poissonRandomMeasureLaw ν
  let Q := poissonRandomMeasureLaw ζ
  have : IsFiniteMeasure ν := ⟨by simpa [ν] using hκ⟩
  have hsum : ν+ζ = κ := Measure.restrict_add_restrict_compl hE
  have hadd : Measurable (fun p : Measure S × Measure S => p.1+p.2) := by fun_prop
  have hPQ : (P.prod Q).map (fun p => p.1+p.2) = poissonRandomMeasureLaw κ := by
    dsimp [P,Q]
    rw [poissonRandomMeasureLaw_superposition]
    simp only [hsum]
  have hm : AEMeasurable (fun η : Measure S => ∫⁻ x in E, H (η,x) ∂η)
      (poissonRandomMeasureLaw κ) :=
    aemeasurable_randomMeasure_lintegral_of_finite (measurable_measure_restrict hE)
      (poissonRandomMeasureLaw_ae_restrict_finite κ hE hκ) hH
  have hPnull : ∀ᵐ η ∂P, η Eᶜ = 0 := by
    apply poissonRandomMeasureLaw_ae_null ν hE.compl
    simp [ν,Measure.restrict_apply,hE.compl]
  have hQnull : ∀ᵐ η ∂Q, η E = 0 := by
    apply poissonRandomMeasureLaw_ae_null ζ hE
    simp [ζ,Measure.restrict_apply,hE]
  have hPQnull : ∀ᵐ p : Measure S × Measure S ∂P.prod Q,
      p.1 Eᶜ = 0 ∧ p.2 E = 0 := by
    apply (Measure.ae_prod_iff_ae_ae
      ((measurableSet_eq_fun ((Measure.measurable_coe hE.compl).comp measurable_fst) measurable_const).inter
        (measurableSet_eq_fun ((Measure.measurable_coe hE).comp measurable_snd) measurable_const))).mpr
    filter_upwards [hPnull] with η hη
    filter_upwards [hQnull] with ξ hξ
    exact ⟨hη,hξ⟩
  have hrestrict (η ξ : Measure S) (hη : η Eᶜ = 0) (hξ : ξ E = 0) :
      (η+ξ).restrict E = η := by
    rw [Measure.restrict_add,Measure.restrict_eq_zero.mpr hξ,add_zero]
    have hh := Measure.restrict_add_restrict_compl (μ := η) hE
    rwa [Measure.restrict_eq_zero.mpr hη,add_zero] at hh
  have haefin : ∀ᵐ p : Measure S × Measure S ∂P.prod Q, p.1 univ < ⊤ := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_lt ((Measure.measurable_coe MeasurableSet.univ).comp measurable_fst) measurable_const)).mpr
    filter_upwards [poissonRandomMeasureLaw_ae_restrict_finite ν MeasurableSet.univ
      (measure_lt_top ν univ)] with η hη
    exact ae_of_all _ fun _ => by simpa using hη
  have hmeas : AEMeasurable (fun p : Measure S × Measure S =>
      ∫⁻ x, H (p.1+p.2,x) ∂p.1) (P.prod Q) :=
    aemeasurable_randomMeasure_lintegral_of_finite measurable_fst haefin
      (hH.comp (by fun_prop : Measurable (fun p : (Measure S × Measure S) × S => (p.1.1+p.1.2,p.2))))
  calc
    _ = ∫⁻ p : Measure S × Measure S, ∫⁻ x in E, H (p.1+p.2,x) ∂(p.1+p.2) ∂P.prod Q := by
      rw [← hPQ] at hm ⊢
      exact lintegral_map' hm hadd.aemeasurable
    _ = ∫⁻ p : Measure S × Measure S, ∫⁻ x, H (p.1+p.2,x) ∂p.1 ∂P.prod Q := by
      apply lintegral_congr_ae
      filter_upwards [hPQnull] with p hp
      rw [hrestrict p.1 p.2 hp.1 hp.2]
    _ = ∫⁻ ξ, ∫⁻ η, ∫⁻ x, H (η+ξ,x) ∂η ∂P ∂Q := lintegral_prod_symm _ hmeas
    _ = ∫⁻ ξ, ∫⁻ x, ∫⁻ η, H (Measure.dirac x+η+ξ,x) ∂P ∂ν ∂Q := by
      apply lintegral_congr
      intro ξ
      exact poissonRandomMeasureLaw_mecke_finite ν (hH.comp
        (by fun_prop : Measurable (fun p : Measure S × S => (p.1+ξ,p.2))))
    _ = ∫⁻ x, ∫⁻ ξ, ∫⁻ η, H (Measure.dirac x+η+ξ,x) ∂P ∂Q ∂ν := by
      apply lintegral_lintegral_swap
      exact (hH.comp (by fun_prop : Measurable (fun p : (Measure S × S) × Measure S =>
        (Measure.dirac p.1.2+p.2+p.1.1,p.1.2)))).lintegral_prod_right'.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro x
      rw [← lintegral_prod_symm (μ := P) (ν := Q)
        (fun p : Measure S × Measure S => H (Measure.dirac x+p.1+p.2,x)) (hH.comp (by fun_prop : Measurable
        (fun p : Measure S × Measure S => (Measure.dirac x+p.1+p.2,x)))).aemeasurable]
      rw [← hPQ,lintegral_map (f := fun η : Measure S => H (Measure.dirac x+η,x)) (hH.comp (by fun_prop : Measurable
        (fun η : Measure S => (Measure.dirac x+η,x)))) hadd]
      apply lintegral_congr
      intro p
      rw [add_assoc]

lemma poissonRandomMeasureLaw_mecke {S : Type*} [MeasurableSpace S] [Nonempty S]
    (κ : Measure S) [SigmaFinite κ] {H : Measure S × S → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ η, ∫⁻ x, H (η,x) ∂η ∂poissonRandomMeasureLaw κ) =
      ∫⁻ x, ∫⁻ η, H (Measure.dirac x + η,x) ∂poissonRandomMeasureLaw κ ∂κ := by
  have hset (η : Measure S) : (∫⁻ x, H (η,x) ∂η) =
      ⨆ n : ℕ, ∫⁻ x in spanningSets κ n, H (η,x) ∂η := by
    rw [← setLIntegral_iUnion_of_directed _ (monotone_spanningSets κ).directed_le,
      iUnion_spanningSets,Measure.restrict_univ]
  simp_rw [hset]
  rw [lintegral_iSup']
  · simp_rw [poissonRandomMeasureLaw_mecke_restrict κ (measurableSet_spanningSets κ _)
      (measure_spanningSets_lt_top κ _) hH]
    rw [← setLIntegral_iUnion_of_directed _ (monotone_spanningSets κ).directed_le,
      iUnion_spanningSets,Measure.restrict_univ]
  · intro n
    exact aemeasurable_randomMeasure_lintegral_of_finite (measurable_measure_restrict (measurableSet_spanningSets κ n))
      (poissonRandomMeasureLaw_ae_restrict_finite κ (measurableSet_spanningSets κ n)
        (measure_spanningSets_lt_top κ n)) hH
  · exact ae_of_all _ fun η n m hnm => lintegral_mono_set (monotone_spanningSets κ hnm)

def poissonWeightedTotal {S : Type*} [MeasurableSpace S] (F : S → ℝ)
    (η : Measure (ℝ × S)) : ℝ :=
  (∫⁻ p, ENNReal.ofReal (Real.exp (p.1+F p.2)) ∂η).toReal

lemma poissonWeightedTotal_measurable {S : Type*} [MeasurableSpace S]
    {F : S → ℝ} (hF : Measurable F) : Measurable (poissonWeightedTotal F) :=
  (Measure.measurable_lintegral ((measurable_fst.add (hF.comp measurable_snd)).exp.ennreal_ofReal)).ennreal_toReal

lemma poissonWeightedTotal_eq {S : Type*} [MeasurableSpace S]
    {F : S → ℝ} (hF : Measurable F) (η : Measure (ℝ × S)) :
    poissonWeightedTotal F η = stablePoissonTotal (η.map (fun p => p.1+F p.2)) := by
  unfold poissonWeightedTotal stablePoissonTotal
  rw [lintegral_map (by fun_prop) (by fun_prop)]

lemma poissonWeightedTotal_add_const {S : Type*} [MeasurableSpace S]
    {F : S → ℝ} (_hF : Measurable F) (c : ℝ) (η : Measure (ℝ × S)) :
    poissonWeightedTotal (fun x => F x+c) η = Real.exp c * poissonWeightedTotal F η := by
  unfold poissonWeightedTotal
  simp_rw [show ∀ p : ℝ × S, p.1+(F p.2+c) = c+(p.1+F p.2) by intro p; ring,
    Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos c).le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos c).le]

lemma normalized_mark_density_probability {S : Type*} [MeasurableSpace S]
    (ν : Measure S) {b : ℝ} {F : S → ℝ}
    (hI : Integrable (fun x => Real.exp (b*F x)) ν)
    (hM : (∫ x, Real.exp (b*F x) ∂ν) = 1) :
    IsProbabilityMeasure (ν.withDensity (fun x => ENNReal.ofReal (Real.exp (b*F x)))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun x => (Real.exp_pos _).le),hM]
  simp

lemma stablePoisson_normalized_mark_projection {S : Type*} [MeasurableSpace S] [Nonempty S]
    (ν : Measure S) [IsProbabilityMeasure ν] {b : ℝ} (hb : 0 ≤ b)
    {F : S → ℝ} (hF : Measurable F)
    (hI : Integrable (fun x => Real.exp (b*F x)) ν)
    (hM : (∫ x, Real.exp (b*F x) ∂ν) = 1) :
    (poissonRandomMeasureLaw ((stableLogIntensity b).prod ν)).map
      (Measure.map (fun p : ℝ × S => p.1+F p.2)) =
        poissonRandomMeasureLaw (stableLogIntensity b) := by
  have : IsProbabilityMeasure (ν.withDensity (fun x => ENNReal.ofReal (Real.exp (b*F x)))) :=
    normalized_mark_density_probability ν hI hM
  have hm : Measurable (fun p : ℝ × S => p.1+F p.2) := measurable_fst.add (hF.comp measurable_snd)
  have he : (((stableLogIntensity b).prod ν).map (fun p : ℝ × S => p.1+F p.2)) =
      stableLogIntensity b := by
    change Measure.map (Prod.fst ∘ logMarkShift F) ((stableLogIntensity b).prod ν) = _
    rw [← Measure.map_map measurable_fst (logMarkShift_measurable hF),stableLogIntensity_mark_shift ν hb hF,
      Measure.map_fst_prod,measure_univ,one_smul]
  rw [poissonRandomMeasureLaw_map _ hm]
  simp only [he]

lemma poissonWeightedTotal_normalized_log_memLp {S : Type*} [MeasurableSpace S] [Nonempty S]
    (ν : Measure S) [IsProbabilityMeasure ν] {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    {F : S → ℝ} (hF : Measurable F)
    (hI : Integrable (fun x => Real.exp (b*F x)) ν)
    (hM : (∫ x, Real.exp (b*F x) ∂ν) = 1) :
    MemLp (fun η => Real.log (poissonWeightedTotal F η)) 2
      (poissonRandomMeasureLaw ((stableLogIntensity b).prod ν)) := by
  have hpres : MeasurePreserving (Measure.map (fun p : ℝ × S => p.1+F p.2))
      (poissonRandomMeasureLaw ((stableLogIntensity b).prod ν))
      (poissonRandomMeasureLaw (stableLogIntensity b)) :=
    ⟨Measure.measurable_map _ (measurable_fst.add (hF.comp measurable_snd)),
      stablePoisson_normalized_mark_projection ν hb0.le hF hI hM⟩
  simpa only [Function.comp_def,poissonWeightedTotal_eq hF] using
    (stablePoissonTotal_log_memLp_two hb0 hb1).comp_measurePreserving hpres

lemma poissonWeightedTotal_normalized_pos {S : Type*} [MeasurableSpace S] [Nonempty S]
    (ν : Measure S) [IsProbabilityMeasure ν] {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    {F : S → ℝ} (hF : Measurable F)
    (hI : Integrable (fun x => Real.exp (b*F x)) ν)
    (hM : (∫ x, Real.exp (b*F x) ∂ν) = 1) :
    ∀ᵐ η ∂poissonRandomMeasureLaw ((stableLogIntensity b).prod ν), 0 < poissonWeightedTotal F η := by
  have he := stablePoisson_normalized_mark_projection ν hb0.le hF hI hM
  have hh := stablePoissonTotal_pos hb0 hb1
  rw [← he] at hh
  have hh' := (ae_map_iff (Measure.measurable_map _
    (measurable_fst.add (hF.comp measurable_snd))).aemeasurable
      (measurableSet_lt measurable_const stablePoissonTotal_measurable)).mp hh
  simpa only [poissonWeightedTotal_eq hF, Pi.add_def, Function.comp_def] using hh'

lemma poissonWeightedTotal_normalized_log_mean {S : Type*} [MeasurableSpace S] [Nonempty S]
    (ν : Measure S) [IsProbabilityMeasure ν] {b : ℝ} (hb : 0 ≤ b)
    {F : S → ℝ} (hF : Measurable F)
    (hI : Integrable (fun x => Real.exp (b*F x)) ν)
    (hM : (∫ x, Real.exp (b*F x) ∂ν) = 1) :
    (∫ η, Real.log (poissonWeightedTotal F η)
      ∂poissonRandomMeasureLaw ((stableLogIntensity b).prod ν)) =
    ∫ η, Real.log (stablePoissonTotal η) ∂poissonRandomMeasureLaw (stableLogIntensity b) := by
  rw [← stablePoisson_normalized_mark_projection ν hb hF hI hM]
  have h := integral_map (μ := poissonRandomMeasureLaw ((stableLogIntensity b).prod ν))
    (Measure.measurable_map _ (measurable_fst.add (hF.comp measurable_snd))).aemeasurable
    stablePoissonTotal_measurable.log.aestronglyMeasurable
  simp only [Pi.add_def, Function.comp_def] at h
  rw [h]
  simp only [poissonWeightedTotal_eq hF]

lemma stablePoisson_log_recursion {S : Type*} [MeasurableSpace S] [Nonempty S]
    (ν : Measure S) [IsProbabilityMeasure ν] {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    {X : S → ℝ} (hX : Measurable X)
    (hI : Integrable (fun x => Real.exp (b*X x)) ν) :
    (∫ η, Real.log (poissonWeightedTotal X η / poissonWeightedTotal (fun _ => 0) η)
      ∂poissonRandomMeasureLaw ((stableLogIntensity b).prod ν)) =
    Real.log (∫ x, Real.exp (b*X x) ∂ν)/b := by
  let c := Real.log (∫ x, Real.exp (b*X x) ∂ν)/b
  let F := fun x => X x-c
  have hF : Measurable F := hX.sub_const c
  have hMpos := integral_exp_pos hI
  have hfac (x : S) : Real.exp (b*F x) = Real.exp (-b*c)*Real.exp (b*X x) := by
    dsimp [F]
    rw [← Real.exp_add]
    congr 1
    ring
  have hFI : Integrable (fun x => Real.exp (b*F x)) ν := by
    simp_rw [hfac]
    exact hI.const_mul _
  have hFM : (∫ x, Real.exp (b*F x) ∂ν) = 1 := by
    simp_rw [hfac]
    rw [integral_const_mul,show -b*c = -Real.log (∫ x, Real.exp (b*X x) ∂ν) by dsimp [c]; field_simp,
      Real.exp_neg,Real.exp_log hMpos,inv_mul_cancel₀ hMpos.ne']
  have h0I : Integrable (fun _ : S => Real.exp (b*0)) ν := by simp
  have h0M : (∫ _ : S, Real.exp (b*0) ∂ν) = 1 := by simp
  have hlogF := poissonWeightedTotal_normalized_log_memLp ν hb0 hb1 hF hFI hFM
  have hlog0 := poissonWeightedTotal_normalized_log_memLp ν hb0 hb1 measurable_const h0I h0M
  have hEq : (fun η => Real.log (poissonWeightedTotal X η / poissonWeightedTotal (fun _ => 0) η)) =ᵐ[
      poissonRandomMeasureLaw ((stableLogIntensity b).prod ν)]
      (fun η => c+Real.log (poissonWeightedTotal F η)-Real.log (poissonWeightedTotal (fun _ => 0) η)) := by
    filter_upwards [poissonWeightedTotal_normalized_pos ν hb0 hb1 hF hFI hFM,
      poissonWeightedTotal_normalized_pos ν hb0 hb1 measurable_const h0I h0M] with η hηF hη0
    have hs : poissonWeightedTotal X η = Real.exp c*poissonWeightedTotal F η := by
      convert poissonWeightedTotal_add_const hF c η using 1
      congr 1
      funext x
      dsimp [F]
      ring
    rw [Real.log_div (by rw [hs]; positivity) hη0.ne',hs,
      Real.log_mul (Real.exp_pos _).ne' hηF.ne',Real.log_exp]
  have he := integral_sub ((integrable_const c).add (hlogF.integrable (by norm_num)))
    (hlog0.integrable (by norm_num))
  have he' := integral_add (integrable_const c) (hlogF.integrable (by norm_num))
  simp only [Pi.add_apply] at he he'
  rw [integral_congr_ae hEq,he,he',
    poissonWeightedTotal_normalized_log_mean ν hb0.le hF hFI hFM,
    poissonWeightedTotal_normalized_log_mean ν hb0.le measurable_const h0I h0M]
  simp [c]

end SphericalPerceptronFreeEnergy

end

end OAI
end


-- SOURCE OAI.Probability.Perceptron.Pressure.FiniteTerminal
section
namespace OAI

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators BoundedContinuousFunction
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace
open scoped Pointwise
namespace SphericalPerceptronFreeEnergy
open Matrix
open scoped RealInnerProductSpace MatrixOrder
open TopologicalSpace
open scoped Polynomial

lemma le_terminalTrial (m : Trial) (r t : Time) : m t ≤ terminalTrial m r t := by
  change m t ≤ if r ≤ t then 1 else m t
  split_ifs; exact m.le_one t; exact le_rfl

lemma terminalTrial_finite_range (m : Trial) (r : Time) (h : (Set.range m).Finite) :
    (Set.range (terminalTrial m r)).Finite := by
  apply (h.insert 1).subset
  rintro _ ⟨t,rfl⟩
  change (if r ≤ t then 1 else m t) ∈ _
  split_ifs
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ (mem_range_self t)

lemma terminalTrial_tail (m : Trial) {r t : Time} (hrt : r ≤ t) :
    tailIntegral (terminalTrial m r) t = 1 - (t : ℝ) := by
  have he : (fun s : Time => terminalTrial m r s) =ᵐ[timeLaw.restrict (Ici t)] (fun _ => (1 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    simp only [terminalTrial, ite_eq_left (hrt.trans hs)]
  rw [tailIntegral,integral_congr_ae he]
  simp [Measure.real,ENNReal.toReal_ofReal,sub_nonneg.mpr t.property.2]

lemma tailIntegral_antitone (m : Trial) : Antitone (tailIntegral m) := by
  intro s t hst
  apply setIntegral_mono_set (trial_integrable m).integrableOn
    (Eventually.of_forall fun x => m.nonneg x)
  exact Filter.Eventually.of_forall (fun x hx => hst.trans hx)

lemma terminalTrial_entropy_finite (m : Trial) {r : Time} (hr : (r : ℝ) < 1) :
    entropy (terminalTrial m r) < ∞ := by
  have hbound : (∫⁻ t, (ENNReal.ofReal (tailIntegral (terminalTrial m r) t))⁻¹ -
      (ENNReal.ofReal (1-(t : ℝ)))⁻¹ ∂timeLaw) ≤ (ENNReal.ofReal (1-(r : ℝ)))⁻¹ := by
    calc
      _ ≤ ∫⁻ _t : Time, (ENNReal.ofReal (1-(r : ℝ)))⁻¹ ∂timeLaw := by
        apply lintegral_mono
        intro t
        dsimp only
        by_cases ht : r ≤ t
        · rw [terminalTrial_tail m ht,tsub_self]
          exact bot_le
        · have htr : t ≤ r := le_of_not_ge ht
          have hd := tailIntegral_antitone (terminalTrial m r) htr
          rw [terminalTrial_tail m le_rfl] at hd
          exact (tsub_le_self).trans (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hd))
      _ = _ := by simp
  unfold entropy
  apply ENNReal.div_lt_top _ (by norm_num)
  exact (hbound.trans_lt (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (sub_pos.mpr hr)))).ne

lemma terminalTrial_L1_le (m : Trial) (r : Time) :
    (∫ t, |terminalTrial m r t - m t| ∂timeLaw) ≤ 1-(r : ℝ) := by
  calc
    _ ≤ ∫ t, (Ici r).indicator (fun _ => (1 : ℝ)) t ∂timeLaw := by
      apply integral_mono ((trial_integrable _).sub (trial_integrable _)).abs
        ((integrable_const (1 : ℝ)).indicator measurableSet_Ici)
      intro t
      dsimp only [Pi.sub_apply]
      rw [abs_of_nonneg (sub_nonneg.mpr (le_terminalTrial m r t))]
      by_cases ht : r ≤ t
      · simp only [terminalTrial,ite_eq_left ht,Set.indicator_of_mem (show t ∈ Ici r from ht)]
        linarith [m.nonneg t]
      · simp only [terminalTrial,ite_eq_right ht,Set.indicator_of_notMem (show t ∉ Ici r from ht),sub_self]
        exact le_rfl
    _ = 1-(r : ℝ) := by
      rw [integral_indicator measurableSet_Ici]
      simp [Measure.real,ENNReal.toReal_ofReal,sub_nonneg.mpr r.property.2]

lemma upperRoundedTrial_L1_le (m : Trial) (n : ℕ) :
    (∫ t, |upperRoundedTrial m n t - m t| ∂timeLaw) ≤ 1/((n+1 : ℕ) : ℝ) := by
  calc
    _ ≤ ∫ _t : Time, (1 : ℝ)/((n+1 : ℕ) : ℝ) ∂timeLaw := by
      apply integral_mono ((trial_integrable _).sub (trial_integrable _)).abs (integrable_const _)
      intro t
      dsimp only [Pi.sub_apply]
      rw [abs_of_nonneg (sub_nonneg.mpr (le_upperRoundedTrial m n t))]
      exact upperRoundedTrial_sub_le m n t
    _ = _ := by simp

lemma exists_finite_terminal_trial_approx (m : Trial) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Trial, (Set.range q).Finite ∧ (∃ r : Time, (r : ℝ) < 1 ∧ ∀ t, r ≤ t → q t = 1) ∧
      (∀ t, m t ≤ q t) ∧ entropy q ≤ entropy m ∧ entropy q < ∞ ∧
      (∫ t, |q t-m t| ∂timeLaw) < ε := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (half_pos hε)
  let r : Time := ⟨1-min (ε/2) (1/2),by constructor <;> linarith [min_le_left (ε/2) (1/2),min_le_right (ε/2) (1/2),lt_min (half_pos hε) (by norm_num : (0:ℝ)<1/2)]⟩
  have hr : (r : ℝ) < 1 := by dsimp [r]; exact sub_lt_self _ (lt_min (half_pos hε) (by norm_num))
  let q := terminalTrial (upperRoundedTrial m n) r
  have hmq (t : Time) : m t ≤ q t := (le_upperRoundedTrial m n t).trans (le_terminalTrial _ r t)
  refine ⟨q,terminalTrial_finite_range _ r (upperRoundedTrial_finite_range m n),
    ⟨r,hr,fun t ht => by simp [q,terminalTrial,ht]⟩,hmq,entropy_antitone hmq,
    terminalTrial_entropy_finite _ hr,?_⟩
  calc
    _ ≤ (∫ t, |q t-upperRoundedTrial m n t| + |upperRoundedTrial m n t-m t| ∂timeLaw) :=
      integral_mono ((trial_integrable _).sub (trial_integrable _)).abs
        (((trial_integrable _).sub (trial_integrable _)).abs.add
          ((trial_integrable _).sub (trial_integrable _)).abs) (fun t => abs_sub_le _ _ _)
    _ = (∫ t, |q t-upperRoundedTrial m n t| ∂timeLaw) +
        ∫ t, |upperRoundedTrial m n t-m t| ∂timeLaw :=
      integral_add ((trial_integrable _).sub (trial_integrable _)).abs ((trial_integrable _).sub (trial_integrable _)).abs
    _ ≤ 1-(r : ℝ)+1/((n+1 : ℕ) : ℝ) := add_le_add (terminalTrial_L1_le _ r) (upperRoundedTrial_L1_le m n)
    _ < ε := by
      have hn' : 1/((n+1 : ℕ) : ℝ) < ε/2 := by simpa only [Nat.cast_add,Nat.cast_one] using hn
      dsimp [r]
      linarith [min_le_left (ε/2) (1/2)]

def FiniteTerminal (m : Trial) : Prop :=
  (Set.range m).Finite ∧ ∃ r : Time, (r : ℝ) < 1 ∧ ∀ t, r ≤ t → m t = 1

def finiteTerminalVariational (P : Measure BrownianPath) (α : ℝ) (f : ℝ →ᵇ ℝ) : EReal :=
  ⨅ m : {m : Trial // FiniteTerminal m},
    ((α * controlValue P f m.val : ℝ) : EReal) + (entropy m.val).toEReal

lemma finiteTerminal_one : FiniteTerminal oneTrial := by
  constructor
  · change (Set.range (fun _ : Time => (1 : ℝ))).Finite
    simpa only [Set.range_const] using Set.finite_singleton (1 : ℝ)
  · exact ⟨0,by norm_num,fun _ _ => rfl⟩

lemma finiteTerminalVariational_bounds (P : Measure BrownianPath) [IsProbabilityMeasure P]
    (α : ℝ) (hα : 0 ≤ α) (f : ℝ →ᵇ ℝ) :
    ((-α*‖f‖ : ℝ) : EReal) ≤ finiteTerminalVariational P α f ∧
      finiteTerminalVariational P α f ≤ ((α*‖f‖ : ℝ) : EReal) := by
  constructor
  · apply (terminalVariational_bounds P α hα f).1.trans
    apply le_iInf
    intro m
    exact iInf_le _ m.val
  · calc
      _ ≤ ((α*controlValue P f oneTrial : ℝ) : EReal) + (entropy oneTrial).toEReal :=
        iInf_le (fun m : {m : Trial // FiniteTerminal m} =>
          ((α*controlValue P f m.val : ℝ) : EReal)+(entropy m.val).toEReal) ⟨oneTrial,finiteTerminal_one⟩
      _ ≤ ((α*‖f‖ : ℝ) : EReal) := by
        simp only [entropy_oneTrial,EReal.coe_ennreal_zero,add_zero]
        exact EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left (controlValue_le_norm P f _) hα)

lemma finiteTerminalVariational_coe_toReal (P : Measure BrownianPath) [IsProbabilityMeasure P]
    (α : ℝ) (hα : 0 ≤ α) (f : ℝ →ᵇ ℝ) :
    ((finiteTerminalVariational P α f).toReal : EReal) = finiteTerminalVariational P α f := by
  obtain ⟨hlo,hhi⟩ := finiteTerminalVariational_bounds P α hα f
  exact EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hhi)
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hlo)

lemma terminalVariational_eq_finiteTerminal (P : Measure BrownianPath) [IsProbabilityMeasure P]
    (α : ℝ) (hα : 0 ≤ α) (f : ℝ →ᵇ ℝ) (L : ℝ≥0) (hf : LipschitzWith L f) :
    terminalVariational P α f = finiteTerminalVariational P α f := by
  apply le_antisymm
  · apply le_iInf
    intro m
    exact iInf_le _ m.val
  · apply le_iInf
    intro m
    by_cases hm : entropy m = ∞
    · simp only [hm,EReal.coe_ennreal_top,EReal.coe_add_top,le_top]
    · rw [← EReal.coe_ennreal_toReal hm,← EReal.coe_add,
        ← finiteTerminalVariational_coe_toReal P α hα f,EReal.coe_le_coe_iff]
      apply le_of_forall_pos_le_add
      intro ε hε
      let C : ℝ := α*(3/2)*(L : ℝ)^2
      have hC : 0 ≤ C := by dsimp [C]; positivity
      obtain ⟨q,hqfin,hqterm,_,hS,hSf,hL1⟩ :=
        exists_finite_terminal_trial_approx m (div_pos hε (by positivity : 0 < C+1))
      have hi : finiteTerminalVariational P α f ≤
          ((α*controlValue P f q : ℝ) : EReal) + (entropy q).toEReal :=
        iInf_le (fun m : {m : Trial // FiniteTerminal m} =>
            ((α*controlValue P f m.val : ℝ) : EReal)+(entropy m.val).toEReal) ⟨q,hqfin,hqterm⟩
      rw [← EReal.coe_ennreal_toReal hSf.ne,← EReal.coe_add,
        ← finiteTerminalVariational_coe_toReal P α hα f,EReal.coe_le_coe_iff] at hi
      have hc := (abs_le.mp (controlValue_trial_abs_sub_le P f q m L hf)).2
      have hS' := ENNReal.toReal_mono hm hS
      have herror : C*(∫ t, |q t-m t| ∂timeLaw) ≤ ε := by
        have h := mul_le_mul_of_nonneg_left hL1.le hC
        have he : C*(ε/(C+1)) ≤ ε := by
          rw [← mul_div_assoc]
          apply (div_le_iff₀ (by positivity : 0 < C+1)).mpr
          nlinarith
        exact h.trans he
      have hc' := mul_le_mul_of_nonneg_left hc hα
      change (α*(3/2)*(L : ℝ)^2)*(∫ t, |q t-m t| ∂timeLaw) ≤ ε at herror
      nlinarith

open scoped ContDiff

def Jet3.ofCompactSmooth (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) : Jet3 := by
  have h1 : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have h2 : ContDiff ℝ ∞ (deriv (deriv f)) := (contDiff_infty_iff_deriv.mp h1).2
  have h3 : ContDiff ℝ ∞ (deriv (deriv (deriv f))) := (contDiff_infty_iff_deriv.mp h2).2
  exact {
    f := ofCompactSupport f hf.continuous hs
    d1 := ofCompactSupport (deriv f) h1.continuous hs.deriv
    d2 := ofCompactSupport (deriv (deriv f)) h2.continuous hs.deriv.deriv
    d3 := ofCompactSupport (deriv (deriv (deriv f))) h3.continuous hs.deriv.deriv.deriv
    has1 := fun x => (hf.differentiable (by norm_num)).differentiableAt.hasDerivAt
    has2 := fun x => (h1.differentiable (by norm_num)).differentiableAt.hasDerivAt
    has3 := fun x => (h2.differentiable (by norm_num)).differentiableAt.hasDerivAt }

@[simp] lemma Jet3.ofCompactSmooth_apply (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) (x : ℝ) : (Jet3.ofCompactSmooth f hf hs).f x = f x := rfl

lemma exists_bounded_smooth_terminal (f : ℝ →ᵇ ℝ) {R ε : ℝ} (hR : 0 < R)
    (hε : 0 < ε) : ∃ g : Jet3, ‖g.f‖ ≤ ‖f‖+ε ∧
      ∀ x : ℝ, |x| ≤ R → |g.f x-f x| < ε := by
  let ψ : ContDiffBump (0 : ℝ) := ⟨R,R+1,hR,by linarith⟩
  let F : ℝ → ℝ := fun x => ψ x*f x
  have hF : Continuous F := ψ.continuous.mul f.continuous
  have hFs : HasCompactSupport F := ψ.hasCompactSupport.mul_right
  obtain ⟨g,hg,hgf,hgs⟩ := hF.exists_contDiff_approx (⊤ : ℕ∞)
    (ε := fun _ => ε) continuous_const (fun _ => hε)
  have hg' : ContDiff ℝ ∞ g := hg
  have hgs' : HasCompactSupport g := hFs.mono hgs
  refine ⟨Jet3.ofCompactSmooth g hg' hgs',?_,?_⟩
  · rw [BoundedContinuousFunction.norm_le (by positivity : 0 ≤ ‖f‖+ε)]
    intro x
    change |g x| ≤ ‖f‖+ε
    have hFbound : |F x| ≤ ‖f‖ := by
      dsimp [F]
      rw [abs_mul,abs_of_nonneg ψ.nonneg]
      exact (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm x) ψ.nonneg).trans
        (mul_le_of_le_one_left (norm_nonneg f) ψ.le_one)
    have h := hgf x
    rw [Real.dist_eq] at h
    calc
      |g x| = |(g x-F x)+F x| := by congr 1; ring
      _ ≤ |g x-F x|+|F x| := abs_add_le _ _
      _ ≤ ‖f‖+ε := by linarith
  · intro x hx
    have he : ψ x = 1 := ψ.one_of_mem_closedBall (by simpa [Real.dist_eq] using hx)
    simpa only [Jet3.ofCompactSmooth_apply,F,he,one_mul,Real.dist_eq] using hgf x

lemma exists_bounded_smooth_terminal_sequence (f : ℝ →ᵇ ℝ) :
    ∃ g : ℕ → Jet3, (∀ n, ‖(g n).f‖ ≤ ‖f‖+1) ∧
      ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, ∀ n ≥ N, ∀ x : ℝ, |x| ≤ R → |(g n).f x-f x| ≤ ε := by
  have h (n : ℕ) := exists_bounded_smooth_terminal f
    (by positivity : 0 < (n : ℝ)+1) (by positivity : 0 < 1/((n : ℝ)+1))
  choose g hg hcomp using h
  refine ⟨g,?_,?_⟩
  · intro n
    apply (hg n).trans
    have h : 1/((n : ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  · intro R _ ε hε
    obtain ⟨N₁,hR⟩ := exists_nat_ge R
    obtain ⟨N₂,hε'⟩ := exists_nat_one_div_lt hε
    refine ⟨max N₁ N₂,fun n hn x hx => ?_⟩
    have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
    have hn2 : N₂ ≤ n := (le_max_right _ _).trans hn
    have hx' : |x| ≤ (n : ℝ)+1 := by
      have hc : (N₁ : ℝ) ≤ n := Nat.cast_le.mpr hn1
      linarith
    apply (hcomp n x hx').le.trans
    apply le_trans _ hε'.le
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn2 1)

lemma finiteTerminalVariational_toReal_sub_le (P : Measure BrownianPath) [IsProbabilityMeasure P]
    (α : ℝ) (hα : 0 ≤ α) (f g : ℝ →ᵇ ℝ) (δ : ℝ)
    (hfg : ∀ m : Trial, controlValue P f m - controlValue P g m ≤ δ) :
    (finiteTerminalVariational P α f).toReal - (finiteTerminalVariational P α g).toReal ≤ α*δ := by
  have hbound : (((finiteTerminalVariational P α f).toReal - α*δ : ℝ) : EReal) ≤
      finiteTerminalVariational P α g := by
    apply le_iInf
    intro m
    have h : finiteTerminalVariational P α f ≤
        ((α*controlValue P f m : ℝ) : EReal) + (entropy m).toEReal := iInf_le (fun m : {m : Trial // FiniteTerminal m} =>
          ((α*controlValue P f m.val : ℝ) : EReal)+(entropy m.val).toEReal) m
    have hh : (((finiteTerminalVariational P α f).toReal - α*δ : ℝ) : EReal) ≤
        ((α*controlValue P f m - α*δ : ℝ) : EReal) + (entropy m).toEReal := by
      have hs := add_le_add_right h ((-α*δ : ℝ) : EReal)
      rw [← finiteTerminalVariational_coe_toReal P α hα f] at hs
      convert hs using 1 <;> simp only [sub_eq_add_neg, EReal.coe_add, EReal.coe_neg] <;>
        push_cast <;> simp only [neg_mul, add_assoc, add_comm]
    apply hh.trans
    apply add_le_add_left
    apply EReal.coe_le_coe_iff.mpr
    nlinarith [mul_le_mul_of_nonneg_left (hfg m) hα]
  rw [← finiteTerminalVariational_coe_toReal P α hα g, EReal.coe_le_coe_iff] at hbound
  linarith

lemma finiteTerminalVariational_abs_sub_le (P : Measure BrownianPath) [IsProbabilityMeasure P]
    (α : ℝ) (hα : 0 ≤ α) (f g : ℝ →ᵇ ℝ) (δ : ℝ)
    (hfg : ∀ m : Trial, |controlValue P f m - controlValue P g m| ≤ δ) :
    |(finiteTerminalVariational P α f).toReal - (finiteTerminalVariational P α g).toReal| ≤ α*δ := by
  have h₁ := finiteTerminalVariational_toReal_sub_le P α hα f g δ
    (fun m => (abs_le.mp (hfg m)).2)
  have h₂ := finiteTerminalVariational_toReal_sub_le P α hα g f δ
    (fun m => by have hh := (abs_le.mp (hfg m)).1; linarith)
  exact abs_le.mpr ⟨by linarith, h₁⟩

lemma terminalVariational_eq_finiteTerminal_continuous
    (P : Measure BrownianPath) [IsProbabilityMeasure P]
    (hB : IsBrownianReal brownianEval P) (α : ℝ) (hα : 0 ≤ α) (f : ℝ →ᵇ ℝ) :
    terminalVariational P α f = finiteTerminalVariational P α f := by
  rw [← terminalVariational_coe_toReal P α hα f,
    ← finiteTerminalVariational_coe_toReal P α hα f]
  congr 1
  apply le_antisymm
  · apply EReal.coe_le_coe_iff.mp
    rw [terminalVariational_coe_toReal P α hα f,
      finiteTerminalVariational_coe_toReal P α hα f]
    exact le_iInf fun m => iInf_le _ m.val
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨g,hg,hcomp⟩ := exists_bounded_smooth_terminal_sequence f
    let δ := ε/(2*(α+1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨N,hN⟩ := controlValue_uniform_of_compact P hB f (fun n => (g n).f)
      (‖f‖+1) (by positivity) (by linarith) hg hcomp δ hδ
    have hclose : ∀ m : Trial,
        |controlValue P (g N).f m - controlValue P f m| ≤ δ := fun m => (hN N le_rfl m).le
    have h₁ := (abs_le.mp (finiteTerminalVariational_abs_sub_le P α hα (g N).f f δ hclose)).1
    have h₂ := (abs_le.mp (terminalVariational_abs_sub_le P α hα (g N).f f δ hclose)).2
    have hlipschitz : LipschitzWith ‖(g N).d1‖₊ (g N).f := by
      apply lipschitzWith_of_nnnorm_deriv_le (fun point => ((g N).has1 point).differentiableAt)
      intro point
      rw [(g N).deriv_eq]
      exact_mod_cast (g N).d1.norm_coe_le_norm point
    have he := terminalVariational_eq_finiteTerminal P α hα (g N).f ‖(g N).d1‖₊ hlipschitz
    have he' := congrArg EReal.toReal he
    have herr : 2*α*δ ≤ ε := by
      dsimp [δ]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity : 0 < 2*(α+1))).mpr
      nlinarith
    linarith

abbrev RadialSpace (n : ℕ) := EuclideanSpace ℝ (Fin (n+1))

def radialNormalizer (n : ℕ) : ℝ := ((2*Real.pi)^(((n+1 : ℕ) : ℝ)/2))⁻¹

def canonicalRadialDensity (n : ℕ) (b : ℝ) (x : RadialSpace n) : ℝ :=
  radialNormalizer n * Real.exp (-(b/2)*‖x‖^2)

def canonicalRadialMass (n : ℕ) (b : ℝ) : Measure (RadialSpace n) :=
  volume.withDensity (fun x => ENNReal.ofReal (canonicalRadialDensity n b x))

lemma radialNormalizer_pos (n : ℕ) : 0 < radialNormalizer n := by
  unfold radialNormalizer
  positivity

lemma canonicalRadialDensity_pos (n : ℕ) (b : ℝ) (x : RadialSpace n) :
    0 < canonicalRadialDensity n b x := mul_pos (radialNormalizer_pos n) (Real.exp_pos _)

lemma canonicalRadialDensity_continuous (n : ℕ) (b : ℝ) :
    Continuous (canonicalRadialDensity n b) := by unfold canonicalRadialDensity; fun_prop

lemma integrable_exp_neg_norm_sq (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : RadialSpace n => Real.exp (-(b/2)*‖x‖^2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := ((b/2 : ℝ) : ℂ)) (by simpa using half_pos hb) 0 (0 : RadialSpace n)).re
  convert h using 1
  ext x
  simp only [zero_mul,add_zero,← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_neg,
    ]
  exact (Complex.exp_ofReal_re _).symm

lemma canonicalRadialDensity_integrable (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (canonicalRadialDensity n b) :=
  (integrable_exp_neg_norm_sq n hb).const_mul _

lemma canonicalRadialDensity_integral (n : ℕ) {b : ℝ} (hb : 0 < b) :
    (∫ x, canonicalRadialDensity n b x) = b ^ (-((n+1 : ℕ) : ℝ)/2) := by
  simp only [canonicalRadialDensity]
  rw [integral_const_mul,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (half_pos hb)]
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  rw [show Real.pi/(b/2) = (2*Real.pi)/b by ring,Real.div_rpow (by positivity) hb.le]
  unfold radialNormalizer
  rw [show -((n+1 : ℕ) : ℝ)/2 = -(((n+1 : ℕ) : ℝ)/2) by ring, Real.rpow_neg hb.le]
  field_simp

instance (n : ℕ) : IsProbabilityMeasure (canonicalRadialMass n 1) := by
  constructor
  rw [canonicalRadialMass,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,← ofReal_integral_eq_lintegral_ofReal
      (canonicalRadialDensity_integrable n (by norm_num : (0:ℝ)<1))
      (Eventually.of_forall fun x => (canonicalRadialDensity_pos n 1 x).le),
    canonicalRadialDensity_integral n (by norm_num : (0:ℝ)<1)]
  simp

lemma canonicalRadialMass_apply {n : ℕ} {b : ℝ} (hb : 0 < b)
    {A : Set (RadialSpace n)} (hA : MeasurableSet A) :
    canonicalRadialMass n b A = ENNReal.ofReal (∫ x in A, canonicalRadialDensity n b x) := by
  rw [canonicalRadialMass,withDensity_apply _ hA]
  exact (ofReal_integral_eq_lintegral_ofReal (canonicalRadialDensity_integrable n hb).integrableOn
    (Eventually.of_forall fun x => (canonicalRadialDensity_pos n b x).le)).symm

lemma canonicalRadial_mass_le {n : ℕ} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    {A : Set (RadialSpace n)} (hA : MeasurableSet A)
    (hc : ∀ x ∈ A, -(a/2)*‖x‖^2 ≤ c-(b/2)*‖x‖^2) :
    canonicalRadialMass n a A ≤ ENNReal.ofReal (Real.exp c * b ^ (-((n+1 : ℕ) : ℝ)/2)) := by
  rw [canonicalRadialMass_apply ha hA]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∫ x in A, Real.exp c * canonicalRadialDensity n b x := by
      apply setIntegral_mono_on (canonicalRadialDensity_integrable n ha).integrableOn
        ((canonicalRadialDensity_integrable n hb).const_mul _).integrableOn hA
      intro x hx
      unfold canonicalRadialDensity
      calc
        _ ≤ radialNormalizer n * Real.exp (c-(b/2)*‖x‖^2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hc x hx)) (radialNormalizer_pos n).le
        _ = _ := by rw [Real.exp_sub,neg_mul,Real.exp_neg]; ring
    _ ≤ ∫ x, Real.exp c * canonicalRadialDensity n b x := by
      apply setIntegral_le_integral ((canonicalRadialDensity_integrable n hb).const_mul _)
      exact Eventually.of_forall fun x => (mul_pos (Real.exp_pos c) (canonicalRadialDensity_pos n b x)).le
    _ = _ := by rw [integral_const_mul,canonicalRadialDensity_integral n hb]

end SphericalPerceptronFreeEnergy

end

end OAI
end
