-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0059
import OAI.Fused.B0052
import OAI.Fused.B0053
import OAI.LinearAlgebra.SpectralBooks.RawPriceTransport
import OAI.Fused.B0093x1
import OAI.Fused.B0088

-- SOURCE OAI.LinearAlgebra.SpectralBooks.SiteTensor.ExtensionContraction
section
/-! # Contraction prices for the two wires through the new party

A contraction yields an arbitrary matrix on the two old endpoints. Both the
row-label and the column-label wire supply this matrix. When the two label
types agree, the equality covector attains the old wire.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical NNReal
noncomputable section

namespace SiteTensor

variable {I : Type} {K : Type*} [Fintype I] [Nonempty I] [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop))

omit [Nonempty I] in
private theorem contractNew_newStar_eq (a b : I) (A B : Type) [Fintype A] [Fintype B]
    (ξ : A × B → K) :
    (Raw.newStar K a b A B).contractNew ξ =
      Raw.endpointMatrix a b A B (fun s t ↦ ξ (s,t)) := by
  exact congrArg (Raw.mk _ _) (funext (Raw.contractNew_newStar_coeff K a b A B ξ))

/-- Every covector on the two new-party wires yields a matrix supplied by
either old endpoint wire. -/
theorem contractionPrice_newStar_le (a b : I) (A B : Type) [Fintype A] [Fintype B] :
    contractionPrice φ (Raw.newStar K a b A B) ≤
      min (rawLogPrice φ 1 ((Raw.diagonal (Fin 2) K A).group ![a,b]))
          (rawLogPrice φ 1 ((Raw.diagonal (Fin 2) K B).group ![a,b])) := by
  apply ciSup_le
  intro ξ
  rw [contractNew_newStar_eq a b A B ξ]
  exact le_min (rawLogPrice_mono φ zero_le_one (Raw.endpointMatrix_restricts_leftWire a b _))
    (rawLogPrice_mono φ zero_le_one (Raw.endpointMatrix_restricts_rightWire a b _))

/-- Choosing the equality covector on a pair of wires with the same label
space realizes exactly the old wire joining their other endpoints. -/
theorem contractionPrice_newStar_self (a b : I) (A : Type) [Fintype A] :
    contractionPrice φ (Raw.newStar K a b A A) =
      rawLogPrice φ 1 ((Raw.diagonal (Fin 2) K A).group ![a,b]) := by
  apply le_antisymm ((contractionPrice_newStar_le φ a b A A).trans (min_le_left _ _))
  let ξ (s : A × A) : K := if s.1 = s.2 then 1 else 0
  have h := le_contractionPrice φ (Raw.newStar K a b A A) ξ
  rw [contractNew_newStar_eq, rawLogPrice, Raw.ofRaw_endpointMatrix_diagonal] at h
  exact h

private theorem logPrice_wire_power (a b : I) (n : ℕ) :
    rawLogPrice φ 1 ((Raw.diagonal (Fin 2) K (Fin n → Fin 2)).group ![a,b]) =
      n * rawWireDistance φ 1 a b := by
  rw [rawLogPrice, ofRaw_group_diagonal_fun_fin]
  change 1 * Real.logb 2 (normalizedSpectrum.toRingHom φ (_ ^ n) : ℝ≥0) = _
  rw [map_pow, NNReal.coe_pow, Real.logb_pow, one_mul]
  simp [rawWireDistance, rawLogPrice, normalizedSpectrum.toRingHom]

private theorem ofRaw_newStar_words (a b : I) (m n : ℕ) :
    ofRaw (Raw.newStar K a b (Fin m → Fin 2) (Fin n → Fin 2)) =
      ofRaw ((Raw.diagonal (Fin 2) K (Fin 2)).group ![none,some a]) ^ m *
      ofRaw ((Raw.diagonal (Fin 2) K (Fin 2)).group ![none,some b]) ^ n := by
  rw [ofRaw_newStar, ofRaw_group_diagonal_fun_fin, ofRaw_group_diagonal_fun_fin]

/-- The smaller of the two wire multiplicities bounds the old contraction
price in units of the old endpoint distance. -/
theorem classContractionPrice_wire_powers_le (a b : I) (m n : ℕ) :
    classContractionPrice φ
      (ofRaw ((Raw.diagonal (Fin 2) K (Fin 2)).group ![none,some a]) ^ m *
       ofRaw ((Raw.diagonal (Fin 2) K (Fin 2)).group ![none,some b]) ^ n) ≤
      min (m : ℝ) n * rawWireDistance φ 1 a b := by
  rw [← ofRaw_newStar_words]
  have h := contractionPrice_newStar_le φ a b (Fin m → Fin 2) (Fin n → Fin 2)
  have hdist : 0 ≤ rawWireDistance φ 1 a b := rawLogPrice_nonneg φ zero_le_one _
  rw [logPrice_wire_power, logPrice_wire_power, ← min_mul_of_nonneg _ _ hdist] at h
  exact h

/-- Equal powers of the new wires attain the prescribed old distance. -/
theorem classContractionPrice_wire_powers_self (a b : I) (m : ℕ) :
    classContractionPrice φ
      (ofRaw ((Raw.diagonal (Fin 2) K (Fin 2)).group ![none,some a]) ^ m *
       ofRaw ((Raw.diagonal (Fin 2) K (Fin 2)).group ![none,some b]) ^ m) =
      (m : ℝ) * rawWireDistance φ 1 a b := by
  rw [← ofRaw_newStar_words]
  exact (contractionPrice_newStar_self φ a b (Fin m → Fin 2)).trans
    (logPrice_wire_power φ a b m)

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.IntervalPlacement
section
/-! # Wire generators for inserting an interval point -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Classical NNReal
noncomputable section

namespace SiteTensor

variable {I : Type} {K : Type*} [Fintype I] [Nonempty I] [Field K]

/-- The binary wire from the new party to an old site. -/
def intervalWire (K : Type*) [Field K] (a : I) : NonzeroProduct.{0} (Option I) K := by
  let W := Raw.diagonal (Fin 2) K (Fin 2)
  have hn : W.coeff ≠ 0 := by
    intro he
    have h : W.coeff (fun _ => (0 : Fin 2)) = (0 : K) := congrFun he (fun _ => (0 : Fin 2))
    simp [W, Raw.diagonal, funext_iff] at h
  let X := W.group ![none, some a]
  exact Additive.ofMul ⟨ofRaw X, fun h ↦ (W.group_ne_zero_iff _).mpr hn ((ofRaw_eq_zero_iff X).mp h)⟩

@[simp] theorem classOfProduct_intervalWire (a : I) :
    classOfProduct (intervalWire K a) =
      ofRaw ((Raw.diagonal (Fin 2) K (Fin 2)).group ![none, some a]) := rfl

variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop))

theorem contractionPrice_intervalWires_le (a b : I) (m n : ℕ) :
    classContractionPrice φ (classOfProduct (m • intervalWire K a + n • intervalWire K b)) ≤
      min (m : ℝ) n * rawWireDistance φ 1 a b :=
  classContractionPrice_wire_powers_le φ a b m n

theorem contractionPrice_intervalWires_equal (a b : I) (m : ℕ) :
    classContractionPrice φ (classOfProduct (m • intervalWire K a + m • intervalWire K b)) =
      m * rawWireDistance φ 1 a b :=
  classContractionPrice_wire_powers_self φ a b m

/-- Agreement on old products gives agreement on every old raw tensor, including zero. -/
theorem group_some_logPrice_of_old_logPoint
    (ψ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Option I) K → _ → Prop))
    (hold : ∀ X, logPoint ψ (embedOldProduct X) = logPoint φ X) (T : Raw.{0} I K) :
    rawLogPrice ψ 1 (T.group some) = rawLogPrice φ 1 T := by
  by_cases h : T.coeff = 0
  · have hh : (T.group some).coeff = 0 := not_not.mp (fun hn => ((T.group_ne_zero_iff some).mp hn) h)
    rw [rawLogPrice_zero _ _ _ h, rawLogPrice_zero _ _ _ hh]
  let X : NonzeroProduct.{0} I K := Additive.ofMul ⟨ofRaw T, fun he => h ((ofRaw_eq_zero_iff _).mp he)⟩
  have he := hold X
  change Real.logb 2 (ψ.val (ofRaw T.embedOld) : ℝ) = Real.logb 2 (φ.val (ofRaw T) : ℝ) at he
  simpa only [rawLogPrice, one_mul, ofRaw_embedOld_eq_group_some] using he

theorem logPoint_intervalWire_eq
    (ψ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Option I) K → _ → Prop)) (a : I) :
    logPoint ψ (intervalWire K a) = rawWireDistance ψ 1 none (some a) := by
  simp only [rawWireDistance, rawLogPrice, one_mul]
  rfl

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end
