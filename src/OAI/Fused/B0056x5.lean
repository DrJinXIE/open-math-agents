-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0044
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import OAI.Fused.B0045
import OAI.Fused.B0046x3

-- SOURCE OAI.LinearAlgebra.SpectralBooks.ProfileBroadcast
section
/-! # Selector cables of a fixed-profile contraction

The center chooses a word with the specified multiplicities. Every endpoint gets one copy of its
binary encoding. Invalid words and inconsistent copies contribute zero.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Crossing

open scoped BigOperators Classical

noncomputable section

variable {W S V F : Type*} [Fintype W] [Fintype S] [Fintype V] [CommSemiring F]

/-- An endpoint reads one selector cable and rejects invalid codes. -/
def readSelector (code : W ↪ S) (g : W → F) (c : S) : F :=
  if h : ∃ w, code w = c then g h.choose else 0

omit [Fintype S] in
@[simp] theorem readSelector_code (code : W ↪ S) (g : W → F) (w : W) :
    readSelector code g (code w) = g w := by
  simp [readSelector]

/-- Sum over independently assigned selector cables. The center enforces a common code. -/
def selectorBroadcast (code : W ↪ S) (g : Option V → W → F) : F :=
  ∑ cable : V → S,
    (∑ w, if cable = fun _ ↦ code w then g none w else 0) *
      ∏ v, readSelector code (g (some v)) (cable v)

theorem selectorBroadcast_eq (code : W ↪ S) (g : Option V → W → F) :
    selectorBroadcast code g = ∑ w, ∏ i, g i w := by
  unfold selectorBroadcast
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [Fintype.prod_option]

/-- Coordinates of the selector cable. Order is the order of the external slots. -/
def profileCode {A : Type*} [DecidableEq A] {π : A → ℕ} {b j : ℕ} (code : A ↪ (Fin b → Bool)) :
    WordsOfContent (Fin j) A π ↪ (Fin j → Fin b → Bool) where
  toFun w i := code (w.1 i)
  inj' := fun _ _ h ↦ Subtype.ext (funext fun i ↦ code.injective (congrFun h i))

end

end Crossing

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StudentTail
section
/-! # Student upper tail as a Gaussian scale mixture

Conditioning on the independent chi radius of the denominator expresses the
Student upper tail as an average of standard normal upper tails.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open MeasureTheory

section

/-- The upper tail for `d` degrees of freedom, obtained by conditioning the
Student ratio on its chi-distributed denominator. -/
def studentTail (d : ℕ) (s : ℝ) : ℝ :=
  ∫ h : ℝ, chiDensity d h * normalTail (s / Real.sqrt d * h)

private lemma norm_chiDensity_mul_normalTail_le {d : ℕ} (hd : 0 < d) (k h : ℝ) :
    ‖chiDensity d h * normalTail (k * h)‖ ≤ chiDensity d h := by
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (chiDensity_nonneg hd h) (normalTail_nonneg _))]
  exact mul_le_of_le_one_right (chiDensity_nonneg hd h) (normalTail_le_one _)

lemma integrable_chiDensity_mul_normalTail {d : ℕ} (hd : 0 < d) (k : ℝ) :
    Integrable (fun h ↦ chiDensity d h * normalTail (k * h)) := by
  apply (integrable_chiDensity hd).mono'
  · exact ((measurable_chiDensity d).mul
      (normalTail_continuous.measurable.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
  · exact ae_of_all _ (norm_chiDensity_mul_normalTail_le hd k)

theorem studentTail_continuous {d : ℕ} (hd : 0 < d) : Continuous (studentTail d) := by
  unfold studentTail
  apply continuous_of_dominated (bound := chiDensity d)
  · exact fun s ↦ (integrable_chiDensity_mul_normalTail hd (s / Real.sqrt d)).aestronglyMeasurable
  · exact fun s ↦ ae_of_all _ (norm_chiDensity_mul_normalTail_le hd (s / Real.sqrt d))
  · exact integrable_chiDensity hd
  · exact ae_of_all _ fun h ↦ continuous_const.mul
      (normalTail_continuous.comp ((continuous_id.div_const _).mul continuous_const))

theorem studentTail_nonneg (d : ℕ) (s : ℝ) : 0 ≤ studentTail d s := by
  rcases d.eq_zero_or_pos with rfl | hd
  · simp [studentTail, chiDensity, chiNormalizer]
  · exact integral_nonneg fun h ↦ mul_nonneg (chiDensity_nonneg hd h) (normalTail_nonneg _)

theorem studentTail_le_one {d : ℕ} (hd : 0 < d) (s : ℝ) : studentTail d s ≤ 1 := by
  rw [← integral_chiDensity hd]
  exact integral_mono (integrable_chiDensity_mul_normalTail hd (s / Real.sqrt d))
    (integrable_chiDensity hd) fun h ↦ mul_le_of_le_one_right (chiDensity_nonneg hd h) (normalTail_le_one _)

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.StudentRatio
section
/-! # Student tails as probabilities of Gaussian ratios -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open MeasureTheory ProbabilityTheory Set

section

/-- The upper tail of the ratio of a standard normal to an independent
normalized Gaussian radius, including the threshold endpoint. -/
theorem gaussianRatio_tail {d : ℕ} (hd : 0 < d) (s : ℝ) :
    ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (gaussianReal 0 1)).real
      {p | s ≤ Real.sqrt d * p.2 / ‖p.1‖} = studentTail d s := by
  let B : Set (EuclideanSpace ℝ (Fin d) × ℝ) := {p | s ≤ Real.sqrt d * p.2 / ‖p.1‖}
  have hB : MeasurableSet B := measurableSet_le measurable_const (by fun_prop)
  let f (r : ℝ) := (gaussianReal 0 1).real {z | s ≤ Real.sqrt d * z / r}
  have hd' : 0 < Real.sqrt d := by positivity
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  calc
    _ = ∫ x : EuclideanSpace ℝ (Fin d), f ‖x‖ ∂stdGaussian _ := by
      change (((stdGaussian _).prod (gaussianReal 0 1)) B).toReal = _
      rw [Measure.prod_apply hB, ← integral_toReal (measurable_measure_prodMk_left hB).aemeasurable
        (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
      rfl
    _ = ∫ r, chiDensity d r * f r := integral_stdGaussian_norm_eq_chi hd _
    _ = studentTail d s := by
      apply integral_congr_ae
      filter_upwards with r
      by_cases hr : 0 < r
      · have hs : {z : ℝ | s ≤ Real.sqrt d * z / r} = Ici (s / Real.sqrt d * r) := by
          ext z
          simp only [mem_ofPred_eq, mem_Ici, le_div_iff₀ hr]
          rw [div_mul_eq_mul_div, div_le_iff₀ hd', mul_comm _ z]
        dsimp only [f]
        rw [hs]
        exact congrArg (chiDensity d r * ·) (measureReal_congr Ioi_ae_eq_Ici.symm)
      · simp [chiDensity, chiKernel, hr]

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end
