-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0117x5
import OAI.Fused.B0081x5
import OAI.Fused.B0093x0
import OAI.Fused.B0059
import OAI.Fused.B0114x1

-- SOURCE OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedProgramParserCircuit
section
/-! # Parser circuit for the signed universal machine

The raw guess includes the padded table, body length, and a one-hot cursor
row for each field boundary. The parser circuit reads all of them and checks
the program prefix while leaving the arbitrary payload suffix available.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SignedProgram.Hot

open ExactQuantumFactoring BooleanNetwork

variable {n a : ℕ}

/-- A disabled table coordinate must contain the zero code. -/
def paddingNet (read : CellReader n a) : BooleanNetwork a 1 :=
  Unary.andOver fun c : Cell n => (activeNet read c).bor (read c 0)

theorem paddingNet_correct {read : CellReader n a} {x : Basis a} {t : Table n}
    (h : read.Agrees x t) : (paddingNet read).eval x 0 = true ↔ t.Canonical := by
  rw [paddingNet, Unary.andOver_eval, ← zeroPadding_iff]
  apply forall_congr'
  intro c
  rw [eval_bor, activeNet_correct h, h]
  cases ha : c.active t <;> simp

def paddingBudget (n C : ℕ) := (2+n*(8+5*n))*(activeBudget n C+C+5)+1

theorem paddingNet_count {read : CellReader n a} {C : ℕ} (h : read.Bounded C) :
    (paddingNet read).net.count ≤ paddingBudget n C := by
  apply (Unary.andOver_count _ (C := activeBudget n C+C+4) ?_).trans
  · unfold paddingBudget
    gcongr
    exact cells_card_le n
  · intro c
    simp only [count_bor]
    have := activeNet_count h c
    have := h c 0
    omega

/-- Connect the input bits, one-hot fields and cursor guesses to the unary scanner. -/
def wires (n : ℕ) : Unary.Wires (n+decodeGuessWidth n) n (slotsCount n) where
  input i := bit (i.castAdd _)
  field := slotNet (fieldBit n) (frameWire n)
  cursor := cursorWire n

/-- All syntax, padding, and duplicate-key tests for the signed program prefix. -/
def parseNet (n : ℕ) : BooleanNetwork (n+decodeGuessWidth n) 1 :=
  (codeNet n).band <| (frameCodeNet n).band <| (paddingNet (fieldBit n)).band <|
    (distinctRows (fieldBit n)).band <| (fitsNet (fieldBit n)).band <|
    (Unary.check (wires n)).band (Unary.frameTest (frameWire n) (cursorWire n (Fin.last (slotsCount n))))

private theorem readBound (n : ℕ) : CellReader.Bounded (fieldBit n) 1 := fieldBit_count n

/-- Gate complexity of the concrete decoder as a function only of the input length. -/
theorem parseNet_count (n : ℕ) : (parseNet n).net.count ≤ 1000000*(n+2)^6 := by
  have hc := codeNet_count n
  have hf := frameCodeNet_count n
  have hp := paddingNet_count (readBound n)
  have hd := distinctRows_count (readBound n)
  have hfit := fitsNet_count (readBound n)
  have hcurs := Unary.check_count (wires n) (slotBudget n 1)
    (fun _ => Nat.zero_le _)
    (slotNet_count (readBound n) (frameWire n) (fun _ => Nat.zero_le 1))
    (fun _ _ => Nat.zero_le _)
  have hlast := Unary.frameTest_count (frameWire n) (cursorWire n (Fin.last (slotsCount n))) (C := 0)
    (fun _ => le_rfl) (fun _ => le_rfl)
  rw [parseNet]
  simp only [count_band]
  calc
    _ ≤ ((2+n*(8+5*n))*((n+3)*((n+3)*2+5)+2)+1) +
        (((n+1)*((n+1)*2+5)+1) + (paddingBudget n 1 + (distinctRowsBound n 1 +
          (fitsBudget n 1 + (200*(slotsCount n+1)*(n+2)^3*(slotBudget n 1+1) + ((n+1)*(2*0+5)+1) + 1)
          + 1) + 1) + 1) + 1) + 1 := by omega
    _ ≤ _ := by
      dsimp only [paddingBudget, distinctRowsBound, rowMatchBudget, fitsBudget, activeBudget,
        slotBudget, slotsCount]
      zify
      rw [← sub_nonneg]
      ring_nf
      positivity

end SignedProgram.Hot

end

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedProgramParser
section
/-! # Parsimonious Boolean decoder for the signed universal witness

The public input is the entire machine input, including its program prefix.
On success exactly one private bit string passes the decoder. This string
recovers the returned program through the table accessor used by execution.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedProgram.Hot

open SignedMachine ExactQuantumFactoring BooleanNetwork
variable {n : ℕ}

private theorem check_and_frame {x : Basis n} {g : Basis (decodeGuessWidth n)}
    (hcode : WellCoded g) (hframe : FrameValid g) :
    ((Unary.check (wires n)).eval (Fin.append x g) 0 = true ∧
     (Unary.frameTest (frameWire n) (cursorWire n (Fin.last (slotsCount n)))).eval (Fin.append x g) 0 = true) ↔
    Unary.LocalCheck x ((tableOfBits g).slot (frameOfBits g)) (fun i j ↦ marksOfBits g i j = true) ∧
      ∀ j, marksOfBits g (Fin.last _) j = true → j.val = 2*(frameOfBits g).val+1 := by
  have hfr (v : Fin (n+1)) : (frameWire n v).eval (Fin.append x g) 0 = true ↔ v = frameOfBits g := by
    simpa only [frameWire,guessBit_eval] using frameOfBits_spec hframe v
  have hs := Unary.check_correct (wires n) (Fin.append x g) ((tableOfBits g).slot (frameOfBits g))
    (slotNet_correct (fieldBit_agrees x g hcode) (frameWire n) (frameOfBits g) hfr)
  simp only [wires, eval_bit, Fin.append_left, cursorWire, guessBit_eval] at hs
  change (Unary.check (wires n)).eval (Fin.append x g) 0 = true ↔ Unary.LocalCheck x _ (fun i j ↦ marksOfBits g i j = true) at hs
  rw [hs]
  apply and_congr_right
  intro hlocal
  obtain ⟨e,_,hmarks⟩ := (Unary.localCheck_iff _ _ _).mp hlocal
  have hend (v : Fin (n+1)) :
      (cursorWire n (Fin.last (slotsCount n)) v).eval (Fin.append x g) 0 = true ↔ v = e (Fin.last _) := by
    simpa [cursorWire,marksOfBits] using hmarks (Fin.last _) v
  rw [Unary.frameTest_correct _ _ _ _ _ hfr hend]
  constructor
  · intro h j hj
    exact (congrArg Fin.val ((hmarks _ _).mp hj)).trans h
  · intro h
    exact h _ ((hmarks _ _).mpr rfl)

/-- The Boolean network accepts exactly the normalized typed certificates, with
every private bit checked. -/
theorem parseNet_correct (x : Basis n) (g : Basis (decodeGuessWidth n)) :
    (parseNet n).eval (Fin.append x g) 0 = true ↔
      WellCoded g ∧ FrameValid g ∧ Accepts x (unpack g) := by
  simp only [parseNet,eval_band,Bool.and_eq_true,codeNet_correct,frameCodeNet_correct]
  apply and_congr_right
  intro hcode
  apply and_congr_right
  intro hf
  have hread := fieldBit_agrees x g hcode
  rw [paddingNet_correct hread,distinctRows_correct hread, distinct_iff,
    fitsNet_correct hread (frameOfBits g), check_and_frame hcode hf]
  rfl

/-- Invalid prefixes have no accepting assignment. -/
theorem parseNet_decode {x : Basis n} {g : Basis (decodeGuessWidth n)}
    (hg : (parseNet n).eval (Fin.append x g) 0 = true) :
    ProgramCode.decode (List.ofFn x) = some (tableOfBits g).program :=
  ((parseNet_correct _ _).mp hg).2.2.decode

theorem parseNet_wellCoded {x : Basis n} {g : Basis (decodeGuessWidth n)}
    (hg : (parseNet n).eval (Fin.append x g) 0 = true) : WellCoded g :=
  ((parseNet_correct _ _).mp hg).1

theorem parse_guesses_equal {x : Basis n} {g h : Basis (decodeGuessWidth n)}
    (hg : (parseNet n).eval (Fin.append x g) 0 = true)
    (hh : (parseNet n).eval (Fin.append x h) 0 = true) : g = h := by
  obtain ⟨cg,fg,ag⟩ := (parseNet_correct _ _).mp hg
  obtain ⟨ch,fh,ah⟩ := (parseNet_correct _ _).mp hh
  calc
    g = encodeGuess (unpack g).1 (unpack g).2.1 (unpack g).2.2 := (encode_unpack cg fg).symm
    _ = encodeGuess (unpack h).1 (unpack h).2.1 (unpack h).2.2 :=
      congrArg (fun u : DecodeWitness n ↦ encodeGuess u.1 u.2.1 u.2.2) (accepts_unique ag ah)
    _ = h := encode_unpack ch fh

/-- A successful parse has precisely one accepting Boolean guess, and that guess
supplies exactly the program appearing in the referee's interpreter. -/
theorem unique_parse (x : Basis n) (p : Program) :
    ProgramCode.decode (List.ofFn x) = some p ↔
      ∃! g : Basis (decodeGuessWidth n),
        (parseNet n).eval (Fin.append x g) 0 = true ∧ (tableOfBits g).program = p := by
  refine ⟨fun hp ↦ ?_, ?_⟩
  · obtain ⟨u,⟨hu,hp'⟩,_⟩ := (decode_iff_unique_witness x p).mp hp
    let g := encodeGuess u.1 u.2.1 u.2.2
    have hg : (parseNet n).eval (Fin.append x g) 0 = true :=
      (parseNet_correct x g).mpr ⟨wellCoded_encodeGuess u.1 u.2.1 u.2.2,frameValid_encode u,(unpack_encode u) ▸ hu⟩
    refine ⟨g, ⟨hg, ?_⟩, fun k hk ↦ parse_guesses_equal hk.1 hg⟩
    simpa only [g,tableOfBits_encodeGuess] using hp'
  · rintro ⟨g,⟨hg,rfl⟩,_⟩
    exact parseNet_decode hg

/-- The decoder works on the original public string, leaving its payload accessible to simulation. -/
theorem invalid_iff_no_parse (x : Basis n) :
    ProgramCode.decode (List.ofFn x) = none ↔
      ∀ g : Basis (decodeGuessWidth n), (parseNet n).eval (Fin.append x g) 0 = false := by
  constructor
  · intro h g
    cases hg : (parseNet n).eval (Fin.append x g) 0 with
    | false => rfl
    | true =>
      have he := parseNet_decode hg
      rw [h] at he
      contradiction
  · intro h
    cases hp : ProgramCode.decode (List.ofFn x) with
    | none => rfl
    | some p =>
      obtain ⟨g,⟨hg,_⟩,_⟩ := (unique_parse x p).mp hp
      simp [h g] at hg

end SignedProgram.Hot

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedVerifierFamily
section
/-! # Assembling polynomial-size families of clocked signed verifiers -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedProgram
open ExactQuantumFactoring Filter

/-- Polynomial bounds for parsing and a single local tick suffice for the
full verifier. The tick estimate is used only inside the actual clock. -/
theorem polynomialSignedVerifier_of_fullVerifier
    (accept : (n : ℕ) → BooleanNetwork (n+Hot.decodeGuessWidth n) 1)
    (step : (n r : ℕ) → BooleanNetwork ((n+Hot.decodeGuessWidth n+1)+frameWidth n (r+1)) (frameWidth n r))
    {P a C b : ℕ}
    (haccept : ∀ᶠ n : ℕ in atTop, (accept n).net.count ≤ P*(n+2)^a)
    (hstep : ∀ᶠ n : ℕ in atTop, ∀ r < n^100, (step n r).net.count ≤ C*(n+r+2)^b)
    (hcoeff : ∀ᶠ n : ℕ in atTop, ∀ x, BooleanChoice.pathCoefficient (fullVerifier (step n) (accept n)) x =
      signedWitness x) : BooleanChoice.PolynomialSignedVerifier := by
  refine ⟨3000+C*4^b+2*P*3^a, 100*(4+a+b), by omega, by positivity, ?_⟩
  filter_upwards [haccept, hstep, hcoeff, eventually_ge_atTop 1] with n hparse ht hc hn
  exact ⟨Hot.decodeGuessWidth n + n^100, fullVerifier (step n) (accept n),
    verifierBudget_le hn (fun r => (step n r.val).net.count) (Hot.decodeGuessWidth_le_cubic n)
      hparse (fun r => ht r r.isLt) (fullVerifier_count (step n) (accept n)), hc⟩

end SignedProgram

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedPackedBudget
section
/-! # Polynomial bound for a packed signed computation step -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedProgram

/-- The entire packed step, including row selection and every tape cell, uses
at most a fixed polynomial in the program input length and window radius. -/
theorem packedStep_count (n r : ℕ) :
    (packedStep n r).net.count ≤ 100000 * (n+r+2)^6 := by
  apply (packedStep_count_budget n r).trans
  rw [frameWire_card]
  unfold frameTickBitBudget lookupBitBudget rowMatchBudget packedStepSignalBudget
  ring_nf
  omega

end SignedProgram

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SpectralCrossingShortening
section
/-! # Shortening the actual crossing from a spectral price gap -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped BigOperators NNReal Classical
noncomputable section

namespace Crossing

open SiteTensor

variable {F : Type*} [Field F]

/-- A semiring inequality with a sum of wires on the right gives ordinary
matrix restriction in the coordinate format used by the network expansion. -/
theorem restrictsWirePower_of_le {I : Type*} [Fintype I] [Nonempty I] {E : Type} [Fintype E]
    (R : Raw.{0} I F) (wires : E → Wire I) (k j : ℕ)
    (h : ofRaw R ≤ k • (∑ e, ofRaw ((wires e).raw F)) ^ j) :
    RestrictsWirePower R.coeff wires k j := by
  rw [← ofRaw_copiesOfWirePower F wires k j] at h
  exact ofRaw_le_iff.mp h

/-- Normalized spectral evaluations on the concrete `2D+1`-site tensor semiring. -/
abbrev AxisSpectrum (F : Type*) [Field F] (D : ℕ) :=
  normalizedSpectrum (S := TensorClass.{0} (AxisSite D) F) (· ≤ ·)

/-- The log price of a binary identity wire at the indicated pair of sites. -/
def pairLogPrice {D : ℕ} (e : AxisPair D) (φ : AxisSpectrum F D) : ℝ :=
  Real.logb 2 (φ.val (ofRaw ((axisWire e 1).raw F)) : ℝ)

/-- The log price of the crossing with one bit on every diameter. -/
def crossingLogPrice {D : ℕ} (φ : AxisSpectrum F D) : ℝ :=
  Real.logb 2 (φ.val (ofRaw (crossingRaw F D 1)) : ℝ)

/-- Strict comparison on the normalized spectrum supplies the concrete copy/power
restriction once the integral widths give a price gap. -/
theorem wirePower_restriction_of_log_cover {D : ℕ} [Nonempty (AxisPair D)]
    (m : ℕ) (b : AxisPair D → ℕ)
    (hcover : ∀ φ : AxisSpectrum F D, ∃ e, (m : ℝ) * crossingLogPrice φ < b e * pairLogPrice e φ) :
    ∃ k : ℕ, 0 < k ∧ ∀ j : ℕ, 0 < j →
      RestrictsWirePower (crossingTensor F D (m * j)) (fun e => axisWire e (b e)) k j := by
  have hn : ofRaw (crossingRaw F D 1) ≠ 0 :=
    fun h => crossingRaw_coeff_ne_zero F D 1 ((ofRaw_eq_zero_iff _).mp h)
  have hw (e : AxisPair D) : ofRaw ((axisWire e 1).raw F) ≠ 0 :=
    fun h => Wire.raw_coeff_ne_zero F _ ((ofRaw_eq_zero_iff _).mp h)
  obtain ⟨k, hk, h⟩ := strict_comparison_of_log_power_cover
    (strictSpectralComparison (AxisSite D) F) _ hn hw m b hcover
  refine ⟨k, hk, fun j hj => restrictsWirePower_of_le (crossingRaw F D (m * j)) _ k j ?_⟩
  have he (e : AxisPair D) : ofRaw ((axisWire e (b e)).raw F) =
      ofRaw ((axisWire e 1).raw F) ^ b e := Wire.ofRaw_setWidth_eq_pow F (axisWire e 1) _
  simpa only [ofRaw_crossingRaw_mul_width, ofRaw_crossingRaw_eq_pow F D m, he] using h j hj

/-- The shortening half of the missing-flat construction needs only strict
spectral comparison and the stated geometric gap at every normalized point. -/
theorem exists_shortenedCrossing_of_spectral_gap {D : ℕ} (hD : 2 ≤ D)
    (gap : ∀ φ : AxisSpectrum F D, ∃ e, crossingLogPrice φ < (2 * D / axisLength e) * pairLogPrice e φ) :
    ∃ n : ℕ, 0 < n ∧ ShortenedCrossing F D n := by
  let _ : CompactSpace (AxisSpectrum F D) := isCompact_iff_compactSpace.mp isCompact_spectrum
  let i : Fin D := ⟨0, by omega⟩
  have : Nonempty (AxisPair D) := ⟨⟨Sym2.mk none (some (i, true)), by simp⟩⟩
  apply exists_shortenedCrossing hD pairLogPrice crossingLogPrice _ _ _ gap
  · exact fun m _ b _ => wirePower_restriction_of_log_cover m b
  · exact fun e => continuous_log_price (ofRaw_one_le_of_nonzero _ (Wire.raw_coeff_ne_zero F _))
  · exact continuous_log_price (ofRaw_one_le_of_nonzero _ (crossingRaw_coeff_ne_zero F D 1))
  · intro e φ
    apply Real.logb_nonneg (by norm_num)
    exact_mod_cast one_le_raw_spectralValue φ _ (Wire.raw_coeff_ne_zero F _)

end Crossing

end

end SpectralBooks
end LinearAlgebra
end OAI
end
