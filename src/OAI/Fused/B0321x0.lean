-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0307x3
import OAI.Fused.B0300x0
import OAI.Fused.B0292x1
import OAI.Fused.B0312
import OAI.Fused.B0308x0a
import OAI.Fused.B0293x0
import OAI.Fused.B0263x1
import OAI.Fused.B0263x0
import OAI.Fused.B0278x0

-- SOURCE OAI.Computability.BorderVNP.CellPrivateTranslateBudget
section
/-! # Operational cost decomposition for the fixed private packet translator

This decomposition charges the true finite-stack runs on the actual input. It
does not substitute a composed worst-case polynomial for the costs of its
individual small local tables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- The four data-dependent private passes, each on the isolated typed directory. -/
noncomputable def passMeters (D : Directory) : ℕ :=
  getRecordGuards.meter D + factorSweep.meter D + rangeSweep.meter D +
    (subtotalGuardsStmt (Procedure.identity Typed.directory)).meter D

/-- The three sequencing operations between the four directory passes add only
a fixed linear factor. -/
theorem meter_checkStmt (D : Directory) : checkStmt.meter D ≤ 10^36*passMeters D := by
  let totals := subtotalGuardsStmt (Procedure.identity Typed.directory)
  let count := seqStmt rangeSweep totals
  let signed := seqStmt factorSweep count
  have h₁ := meter_seqStmt rangeSweep totals D
  have h₂ := meter_seqStmt factorSweep count D
  have h₃ := meter_seqStmt getRecordGuards signed D
  change count.meter D ≤ _ at h₁
  change signed.meter D ≤ _ at h₂
  change checkStmt.meter D ≤ _ at h₃
  change _ ≤ 10^36*(getRecordGuards.meter D+factorSweep.meter D+rangeSweep.meter D+totals.meter D)
  omega

/-- The guessed wire count is a single binary word. Both the source and the
fixed address-layout padding are included in the actual printer cost. -/
theorem meter_guessPrefix (k : ℕ) :
    guessPrefix.meter k ≤ 10^41*(k.bits.length+layoutSize (.lit 0)+(CellMacro.Generator.serialized 8 (.fixed .guess)).length+1) := by
  have h := meter_loopStmt (litAddr (Procedure.identity Nat.bits)) (constStmt Nat.bits (.fixed .guess)) k
  have hl := meter_litAddr (Procedure.identity Nat.bits) k
  have hi := Procedure.meter_identity Nat.bits k
  have hc := meter_constStmt Nat.bits (.fixed .guess) k
  exact h.trans (by omega)

/-- Printing the top-level program adds the binary guessing prefix and projects
the typed directory once. -/
theorem meter_programStmt (D : Directory) (k : ℕ) :
    programStmt.meter (k,D) ≤ 10^51*(passMeters D + guessPrefix.meter k + (Typed.input (k,D)).length+1) := by
  let p := Procedure.first Nat.bits Typed.directory
  let q := Procedure.second Nat.bits Typed.directory
  have hs := meter_seqStmt (guessPrefix.comp p) (checkStmt.comp q) (k,D)
  have hp := Procedure.meter_comp guessPrefix p (k,D)
  have hq := Procedure.meter_comp checkStmt q (k,D)
  have h₁ := Procedure.meter_first Nat.bits Typed.directory (k,D)
  have h₂ := Procedure.meter_second Nat.bits Typed.directory (k,D)
  have h₃ := meter_checkStmt D
  change p.meter (k,D) ≤ _ at h₁
  change q.meter (k,D) ≤ _ at h₂
  change (guessPrefix.comp p).meter (k,D) ≤ 6*(p.meter (k,D)+guessPrefix.meter k) at hp
  change (checkStmt.comp q).meter (k,D) ≤ 6*(q.meter (k,D)+checkStmt.meter D) at hq
  change _ ≤ 10^51*(passMeters D + guessPrefix.meter k + (prodCode Nat.bits Typed.directory (k,D)).length+1)
  exact hs.trans (by omega)

/-- The typed decoder's actual charge is uniformly quadratic in the literal
wire packet length, including the complete decoded tuple. -/
theorem meter_decoder : ∃ C : ℕ, ∀ (D : Directory) (k : ℕ),
    Native.decoder.meter (k,D) ≤ C*((bits D k).length+1)^2 := by
  obtain ⟨C,hC⟩ := Native.decoder_quadratic
  refine ⟨2*C+3,fun D k => ?_⟩
  have hc := Native.decoder.cost_le_bound (k,D)
  have hl := Native.decoder.output_length_le (k,D)
  change _ ≤ Native.decoder.bound.eval (bits D k).length at hc
  change (Typed.input (k,D)).length ≤ (bits D k).length + Native.decoder.bound.eval (bits D k).length at hl
  rw [hC] at hc hl
  change Native.decoder.cost (k,D)+(bits D k).length+(Typed.input (k,D)).length+1 ≤ _
  have h : (bits D k).length+1 ≤ ((bits D k).length+1)^2 := by nlinarith
  nlinarith

end CellSparse.Packet.Emit

namespace CellPrivate

open CellSparse ExactQuantumFactoring.BitStackProgram

/-- All remaining compiler charges are the four explicit sparse passes. Packet
decoding is quadratic and the guessing-prefix fields contribute linearly. -/
theorem translateClock_le_passes : ∃ C : ℕ, ∀ D k,
    translateClock D k ≤ C*(Packet.Emit.passMeters D + ((Packet.bits D k).length+1)^2 + k.bits.length+1) := by
  obtain ⟨A,hA⟩ := Packet.Emit.meter_decoder
  let pad := Packet.Emit.layoutSize (.lit 0) + (CellMacro.Generator.serialized 8 (.fixed .guess)).length
  refine ⟨10^96*(A+pad+2),fun D k => ?_⟩
  have ht : translateClock D k ≤ 32*Packet.Emit.compiler.meter (k,D) := by
    simp only [translateClock,Procedure.meter,id_eq]
    omega
  have h := Procedure.meter_comp Packet.Emit.programStmt Packet.Native.decoder (k,D)
  have hp := Packet.Emit.meter_programStmt D k
  have hg := Packet.Emit.meter_guessPrefix k
  have hd := hA D k
  have hz := Packet.Native.decoder.words_le_meter (k,D)
  change _ ≤ 6*(Packet.Native.decoder.meter (k,D)+Packet.Emit.programStmt.meter (k,D)) at h
  change (Packet.bits D k).length + (Packet.Typed.input (k,D)).length + 1 ≤ Packet.Native.decoder.meter (k,D) at hz
  change Packet.Emit.guessPrefix.meter k ≤ 10^41*(k.bits.length+Packet.Emit.layoutSize (.lit 0)+
    (CellMacro.Generator.serialized 8 (.fixed .guess)).length+1) at hg
  have hg' : Packet.Emit.guessPrefix.meter k ≤ 10^41*(k.bits.length+pad+1) := by simpa [pad,Nat.add_assoc] using hg
  let s := Packet.Emit.passMeters D + ((Packet.bits D k).length+1)^2 + k.bits.length+1
  have hs : ((Packet.bits D k).length+1)^2 ≤ s := by dsimp [s]; omega
  have hs' : 1 ≤ s := by dsimp [s]; omega
  have hA' := Nat.mul_le_mul_left A hs
  have hpad := Nat.mul_le_mul_left pad hs'
  change translateClock D k ≤ 10^96*(A+pad+2)*s
  change _ ≤ 6*(Packet.Native.decoder.meter (k,D)+Packet.Emit.programStmt.meter (k,D)) at h
  change Packet.Emit.compiler.meter (k,D) ≤ _ at h
  have hp' : Packet.Emit.passMeters D + k.bits.length+1 ≤ s := by dsimp [s]; omega
  nlinarith only [ht,h,hp,hg',hd,hz,hs,hs',hA',hpad,hp']

end CellPrivate

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPrivateTranslateScale
section
/-! # Combining source-scale bounds for the private translator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

/-- The first packet field contains the entire private wire count in binary. -/
theorem privateBits_le_packet (D : Directory) (k : ℕ) : k.bits.length ≤ (bits D k).length := by
  obtain ⟨tail,ht⟩ : ∃ tail : List Bool, bits D k = true :: (RationalHitting.StackLanguage.codeWord k.bits ++ tail) :=
    ⟨_,rfl⟩
  rw [ht,List.length_cons,List.length_append,RationalHitting.StackLanguage.codeWord_length]
  omega

/-- A bound for the packed burst also bounds the separately extracted sparse packet. -/
theorem packet_le_input (D : Directory) (k : ℕ) (external : List Bool) :
    (bits D k).length ≤ (input D k external).length := by
  simp only [input,List.length_append,RationalHitting.StackLanguage.codeWord_length]
  omega

open private scalar_records_le from OAI.Computability.BorderVNP.CellPacketInputSize

/-- A common load and numerical bit bound control both the public transport
packet and the internal typed directory on which the four private passes run. -/
theorem compiler_input_sizes (A B j : ℕ) : ∃ C : ℕ, ∀ (D : Directory) k M E U L,
    1 ≤ L → D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D k U →
    U.size+1 ≤ B*L^j →
    (bits D k).length ≤ C*(M+E+1)^2*L^j ∧
    (Typed.directory D).length ≤ C*(M+E+1)^2*L^j := by
  refine ⟨320*(8*A+4)*(B+3),fun D k M E U L hL hs hm hr hu => ?_⟩
  have hw := words_length_from_static D k hs hm
  have ht := typed_directory_length D k hr
  have hp := scalar_records_le (words D k) (L:=(max 3 U).size)
    (fun x hx => Nat.size_le_size (words_bounded D k hr x hx))
  have hwidth : (max 3 U).size ≤ U.size+2 := by
    by_cases h : 3 ≤ U
    · rw [max_eq_right h]; omega
    · rw [max_eq_left (by omega)]
      have h3 : (3:ℕ).size = 2 := by decide
      omega
  have h1 := Nat.one_le_pow j L hL
  have hfield : 2*(max 3 U).size+2 ≤ 2*(B+3)*L^j := by nlinarith
  have hwords : (words D k).length ≤ (8*A+4)*(M+E+1)^2 :=
    hw.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  let core := (8*A+4)*(B+3)*(M+E+1)^2*L^j
  constructor
  · calc
      (bits D k).length ≤ _ := hp
      _ ≤ ((8*A+4)*(M+E+1)^2)*(2*(B+3)*L^j) := Nat.mul_le_mul hwords hfield
      _ = 2*core := by dsimp [core]; ring
      _ ≤ 320*core := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by dsimp [core]; ring
  · calc
      (Typed.directory D).length ≤ _ := ht
      _ ≤ 300*((8*A+4)*(M+E+1)^2)*((B+3)*L^j) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hwords) (hu.trans (Nat.mul_le_mul_right _ (by omega)))
      _ = 300*core := by dsimp [core]; ring
      _ ≤ 320*core := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by dsimp [core]; ring

end CellSparse.Packet

namespace CellPrivate

open CellSparse

/-- With one common expanded-size bound `W` and a separate field bit length
`L`, the four actual sparse passes and a quadratic-size packet give the stated
full translator clock. The exponent of `W` is preserved. -/
theorem translateClock_of_degree (d : ℕ) (hd : 4 ≤ d) : ∃ C : ℕ, ∀ (D : Directory) k B W L j,
    1 ≤ W → 1 ≤ L →
    Packet.Emit.passMeters D ≤ B*W^d*L^j →
    (Packet.bits D k).length ≤ B*W^2*L^j →
    translateClock D k ≤ C*(B+1)^2*W^d*L^(j+j+2) := by
  obtain ⟨C,hC⟩ := translateClock_le_passes
  refine ⟨3*C,fun D k B W L j hW hL hpasses hpacket => ?_⟩
  let T := (B+1)^2*W^d*L^(j+j+2)
  have hB : B ≤ (B+1)^2 := by nlinarith
  have hp : Packet.Emit.passMeters D ≤ T := hpasses.trans (by
    dsimp [T]
    gcongr; omega)
  have hW2 : 1 ≤ W^2 := Nat.one_le_pow _ _ hW
  have hLj := Nat.one_le_pow j L hL
  have hl : (Packet.bits D k).length+1 ≤ (B+1)*W^2*L^j := by
    have := Nat.mul_le_mul hW2 hLj
    nlinarith
  have hlen : ((Packet.bits D k).length+1)^2 ≤ T := calc
    _ ≤ ((B+1)*W^2*L^j)^2 := Nat.pow_le_pow_left hl 2
    _ = (B+1)^2*W^4*L^(j+j) := by rw [pow_add]; ring
    _ ≤ T := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_left ((B+1)^2)
        (Nat.pow_le_pow_right hW hd)) (Nat.pow_le_pow_right hL (show j+j ≤ j+j+2 by omega))
  have hpriv := Packet.privateBits_le_packet D k
  have hlin : (Packet.bits D k).length+1 ≤ ((Packet.bits D k).length+1)^2 := by nlinarith
  have hsum : Packet.Emit.passMeters D+((Packet.bits D k).length+1)^2+k.bits.length+1 ≤ 3*T := by omega
  calc
    translateClock D k ≤ _ := hC D k
    _ ≤ C*(3*T) := Nat.mul_le_mul_left C hsum
    _ = _ := by dsimp [T]; ring

/-- The exponent accepted by the complete private multitape clock. -/
theorem translateClock_of_passBounds : ∃ C : ℕ, ∀ (D : Directory) k B W L j,
    1 ≤ W → 1 ≤ L →
    Packet.Emit.passMeters D ≤ B*W^96*L^j →
    (Packet.bits D k).length ≤ B*W^2*L^j →
    translateClock D k ≤ C*(B+1)^2*W^96*L^(j+j+2) := translateClock_of_degree 96 (by decide)

end CellPrivate

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSignedRangeSweepCost
section
/-! # Physical clocks for the signed and range passes on the isolated directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

set_option maxHeartbeats 1800000
set_option maxRecDepth 30000

private theorem prepared_sweep_width {ps : Directory → Local.Params} (mode : Local.Pass)
    (hp : Procedure Typed.directory Local.paramsCode ps)
    (measured : Procedure.Measured blockSpan 30 (hp.pair (Procedure.identity Typed.directory)) id)
    (hw : ∀ (D : Directory) {p U : ℕ}, RawFields D p U → Local.ParamsWidth (ps D) (U.size+1))
    (A T B j : ℕ) :
    ∃ C k : ℕ, 0 < C ∧ 0 < k ∧ ∀ (D : Directory) (p M U L : ℕ), 0 < L →
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U.size+1 ≤ B*L^j →
      (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) →
      (Local.sweepStmt mode (Procedure.identity Typed.directory) hp).meter D ≤ C*(M+1)^62*L^k := by
  obtain ⟨P,hP,prep⟩ := meter_width_of_blockSpan measured A B j
  obtain ⟨S,k,hS,hk,sweep⟩ := Local.sweepPrinter_meter_static_width mode A T B j
  refine ⟨6*(P+S),max (j*30) k,by positivity,lt_max_of_lt_right hk,?_⟩
  intro D p M U L hL hs hstore hraw hu ht
  have hp' := prep D p M U L hL hs hstore hraw hu
  have hd := hw D hraw
  have hw' : Local.ParamsWidth (ps D) (B*L^j) :=
    ⟨hd.1.trans hu,hd.2.1.trans hu,hd.2.2.trans hu⟩
  have hs' := sweep (ps D) D p M U L hL hs hstore hraw hu hw' ht
  let t := (M+1)^62*L^(max (j*30) k)
  have h₁ : (hp.pair (Procedure.identity Typed.directory)).meter D ≤ P*t := by
    calc _ ≤ P*(M+1)^(2*30)*L^(j*30) := hp'
      _ ≤ P*(M+1)^62*L^(max (j*30) k) := Nat.mul_le_mul
        (Nat.mul_le_mul_left P (Nat.pow_le_pow_right (by omega) (by decide)))
        (Nat.pow_le_pow_right hL (le_max_left ..))
      _ = P*t := Nat.mul_assoc ..
  have h₂ : (Local.sweepPrinter mode).meter (ps D,D) ≤ S*t := by
    calc _ ≤ S*(M+1)^62*L^k := hs'
      _ ≤ S*(M+1)^62*L^(max (j*30) k) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (le_max_right ..))
      _ = S*t := Nat.mul_assoc ..
  have hcomp := Procedure.meter_comp (Local.sweepPrinter mode) (hp.pair (Procedure.identity Typed.directory)) D
  change (Local.sweepStmt mode (Procedure.identity Typed.directory) hp).meter D ≤
    6*((hp.pair (Procedure.identity Typed.directory)).meter D+(Local.sweepPrinter mode).meter (ps D,D)) at hcomp
  exact hcomp.trans (by
    calc 6*((hp.pair (Procedure.identity Typed.directory)).meter D+(Local.sweepPrinter mode).meter (ps D,D))
        ≤ 6*(P*t+S*t) := Nat.mul_le_mul_left _ (Nat.add_le_add h₁ h₂)
      _ = _ := by dsimp only [t]; ring)

/-- The real signed-factor pass prepares the zero parameter tuple, retains the typed
directory, and prints every original signed factor with a uniform physical clock. -/
theorem factorSweep_meter_width (A T B j : ℕ) :
    ∃ C k : ℕ, 0 < C ∧ 0 < k ∧ ∀ (D : Directory) (p M U L : ℕ), 0 < L →
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U.size+1 ≤ B*L^j →
      (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) →
      factorSweep.meter D ≤ C*(M+1)^62*L^k := by
  unfold factorSweep
  apply prepared_sweep_width
  · exact Procedure.Measured.of_degree _ _ (by decide) _ _ (by cqf_degree) (H:=1) (by simp [blockSpan])
  · intro D p U _
    change Nat.size 0+1 ≤ U.size+1 ∧ Nat.size 0+1 ≤ U.size+1 ∧ Nat.size 0+1 ≤ U.size+1
    simp

/-- The real range pass computes the length of the reported-count list in binary
before printing the identifier checks. Its scalar arguments obey the same clock
regardless of the numerical magnitudes of the global identifiers. -/
theorem rangeSweep_meter_width (A T B j : ℕ) :
    ∃ C k : ℕ, 0 < C ∧ 0 < k ∧ ∀ (D : Directory) (p M U L : ℕ), 0 < L →
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U.size+1 ≤ B*L^j →
      (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) →
      rangeSweep.meter D ≤ C*(M+1)^62*L^k := by
  unfold rangeSweep
  apply prepared_sweep_width
  · exact Procedure.Measured.of_degree _ _ (by decide) _ _ (by cqf_degree) (H:=1) (by simp [blockSpan])
  · intro D p U h
    change D.reportedCounts.length.size+1 ≤ U.size+1 ∧ Nat.size 0+1 ≤ U.size+1 ∧ Nat.size 0+1 ≤ U.size+1
    simpa using Nat.size_le_size h.lengths.2.2

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPrivateCompilePhysical
section
/-! # Resource bound for the real sparse private packet compiler

The coefficients and binary-width exponent depend on the fixed table alphabet
and public record formats. The expanded-load exponent is at most 63 for every
compiled cell. This theorem bounds the finite program that actually receives
the original typed packet.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPrivate

set_option maxHeartbeats 1200000

open CellSparse
open CellSparse.Packet.Emit

private theorem enlarge {x C W W' L a b d e : ℕ} (h : x ≤ C*W^a*L^b)
    (hW : W ≤ W') (hp : 1 ≤ W') (hL : 1 ≤ L) (ha : a ≤ d) (hb : b ≤ e) :
    x ≤ C*(W'^d*L^e) := by
  rw [← Nat.mul_assoc]
  exact h.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hW a).trans
    (Nat.pow_le_pow_right hp ha))) (Nat.pow_le_pow_right hL hb))

/-- Uniform true-clock bound for original typed data, including all four
data-dependent passes, binary packet decoding, and clean transfers. Large
global identifiers are charged by their bit length. -/
theorem translateClock_physical (A T B j G g H R k : ℕ) :
    ∃ K e : ℕ, 0 < K ∧ 0 < e ∧ ∀ (D : Directory) (p M E U V L : ℕ),
      1 ≤ L → D.StaticBounds A M → Packet.storedMass D ≤ A*(M+1)^2 →
      Packet.RawFields D p U → U.size+1 ≤ B*L^j →
      D.CompactFields p V → V.size+1 ≤ G*L^g →
      (∀ r ∈ D.records, (Packet.record r).length ≤ H) →
      (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) →
      (∀ bs ∈ D.reportedCounts, bs.length ≤ R*L^k) →
      translateClock D p ≤ K*(M+E+1)^63*L^e := by
  obtain ⟨C,hC⟩ := translateClock_of_degree 63 (by decide)
  obtain ⟨Cp,hp⟩ := Packet.compiler_input_sizes A B j
  obtain ⟨Cw,jw,_,_,hw⟩ := getRecordGuards_meter_of_width A B j H
  obtain ⟨Cf,jf,_,_,hf⟩ := factorSweep_meter_width A T B j
  obtain ⟨Cr,jr,_,_,hr⟩ := rangeSweep_meter_width A T B j
  obtain ⟨Ct,jt,_,_,ht⟩ := subtotalGuards_meter_static_width A T B j G g R k
  let J := jw+jf+jr+jt+j+1
  let coeff := Cw+Cf+Cr+Ct+Cp
  refine ⟨(C+1)*(coeff+1)^2,J+J+2,by positivity,by omega,?_⟩
  intro D p M E U V L hL hstatic hstore hraw hu hcompact hv hrecords hfactors hreports
  let W := M+E+1
  have hW : 1 ≤ W := by dsimp [W]; omega
  have hm : M+1 ≤ W := by dsimp [W]; omega
  let T₀ := W^63*L^J
  have w : getRecordGuards.meter D ≤ Cw*T₀ :=
    enlarge (hw D p M E U L hstatic hstore hraw hL hu hrecords) (le_refl _) hW hL (by decide) (by dsimp [J]; omega)
  have f : factorSweep.meter D ≤ Cf*T₀ :=
    enlarge (hf D p M U L hL hstatic hstore hraw hu hfactors) hm hW hL (by decide) (by dsimp [J]; omega)
  have r : rangeSweep.meter D ≤ Cr*T₀ :=
    enlarge (hr D p M U L hL hstatic hstore hraw hu hfactors) hm hW hL (by decide) (by dsimp [J]; omega)
  have t : (subtotalGuardsStmt (ExactQuantumFactoring.BitStackProgram.Procedure.identity Packet.Typed.directory)).meter D ≤ Ct*T₀ :=
    enlarge (ht D p M E U V L hstatic hstore hraw hcompact hL hu hv hfactors hreports) (le_refl _)
      hW hL (le_refl _) (by dsimp [J]; omega)
  have hpass : passMeters D ≤ coeff*W^63*L^J := calc
    _ ≤ Cw*T₀+Cf*T₀+Cr*T₀+Ct*T₀ := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add w f) r) t
    _ = (Cw+Cf+Cr+Ct)*T₀ := by simp only [Nat.add_mul]
    _ ≤ coeff*T₀ := Nat.mul_le_mul_right _ (by dsimp [coeff]; omega)
    _ = _ := (Nat.mul_assoc ..).symm
  have hb : (Packet.bits D p).length ≤ coeff*W^2*L^J :=
    (hp D p M E U L hL hstatic hstore hraw hu).1.trans (Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (show Cp ≤ coeff by dsimp [coeff]; omega))
      (Nat.pow_le_pow_right hL (by dsimp [J]; omega)))
  exact (hC D p coeff W L J hW hL hpass hb).trans (by gcongr; omega)

end CellPrivate

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATypedNativeValue
section
/-! # The native cell procedure on the sparse typed source packet

Routine zero now contains the actual finite decoder and compiler, followed by the
bounded-depth generator and signed evaluator. Its clock is measured on the original
sparse directory. The argument table, native choice histories, and signed value
refer to the same shared-memory computation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open VPVNP.BurstRAM CellMacro CellMacro.Generator CellSparse CellDispatch CompactMachine

/-- The fixed private driver on every raw typed cell input. -/
noncomputable def cellDriver : Fragment IO := CompactPacket.driver CellPrivate.translate 8 3

/-- The cost of the actual typed translator, physical packet read, generator and bytecode. -/
noncomputable def cellClock (w : ℕ) (c : CellInput) : ℕ :=
  2*CompactPacket.allowance w 8 c (CellPrivate.translateClock c.directory c.privateWires)

private theorem translation {w n : ℕ} (c : CellInput) (widths : c.directory.ProfileWidths)
    (clock : cellClock w c ≤ n^25) :
    ∃ t, CellPrivate.translate.Runs t (io (Packet.bits c.directory c.privateWires) c.external [])
        (io [] c.external (serialized 8 (c.directory.program c.privateWires))) ∧
      2*CompactPacket.allowance w 8 c t ≤ n^25 := by
  obtain ⟨t,ht,run⟩ := CellPrivate.translate_run c.directory c.privateWires c.external widths
  refine ⟨t,run,?_⟩
  unfold cellClock at clock
  simp only [CompactPacket.allowance_eq] at clock ⊢
  omega

/-- The real sparse packet machine contracts all internal signed choices, including
zero-weight halts, for the actual supplied external wire assignment. -/
theorem cell_value {w n : ℕ} (c : CellInput) (hw : 0 < w) (widths : c.directory.ProfileWidths)
    (clock : cellClock w c ≤ n^25) :
    ∑ o ∈ choices cellDriver n (CompactFrame.pack w (Packet.input c.directory c.privateWires c.external)),
      o.2.value = c.weight := by
  obtain ⟨t,run,ht⟩ := translation c widths clock
  exact CompactPacket.typed_cell_sum CellPrivate.translate c.directory c.privateWires c.external hw
    (c.directory.program_fitsDepth _) run ht

/-- Concrete packed-row witness for use by the subsequent weighted continuation
on the live, prepared memory. No abstract translator is supplied to this result. -/
theorem concretePackedRows {w table count n : ℕ} {pub : Arg → Word w} {m : Memory w}
    {tasks : ℕ → Task} {cells : ℕ → CellInput} (hw : 0 < w)
    (placed : PlacedRows pub m tasks count n cells) (layout : Allocated w table count tasks)
    (room : ∀ j < count, (tasks j).cell.Room w) (control : ControlLayout pub m tasks count)
    (privateData : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val=(Frame.ofMemory pub m).team →
      (cells i).directory.ProfileWidths ∧ cellClock w (cells i) ≤ n^25) :
    CompactMachine.PackedRows (Frame.ofMemory pub m) (written m tasks count) cellDriver n
      (fun i => Packet.input (cells i).directory (cells i).privateWires (cells i).external)
      (fun i => (cells i).stmt.expand []) :=
  packedRows CellPrivate.translate hw placed layout room control
    (fun i _ _ => (cells i).directory.program_fitsDepth _)
    (fun i hi own => translation (cells i) (privateData i hi own).1 (privateData i hi own).2)

/-- Native path sum and resource bounds for the team's batch of physically prepared
cell packets, with the real fixed private translator installed in the table. -/
theorem native_team_value {w table count n : ℕ} (pub : Arg → Word w) (s : Bank w) (m : Memory w)
    (tasks : ℕ → Task) (cells : ℕ → CellInput) (routines : TeamOpcode.Macros w 8)
    (frame : (pub 0).val+90 < 2^w) (width : (m ((pub 0).val+30)).val=w)
    (base : (m ((pub 0).val+89)).val=table) (len : (m ((pub 0).val+90)).val=count)
    (space : table+7*count ≤ 2^w) (layout : Allocated w table count tasks)
    (source : ∀ i < count, (tasks i).Stored m table i ∧ (tasks i).cell.Stored m)
    (room : ∀ i < count, (tasks i).callRow+2 < 2^w ∧ (tasks i).cell.Room w)
    (control : ControlLayout pub m tasks count) (placed : PlacedRows pub m tasks count n cells)
    (directory : (Frame.ofMemory pub m).base+3*(Frame.ofMemory pub m).count ≤ 2^w)
    (privateData : ∀ i < (Frame.ofMemory pub m).count,
      (m ((Frame.ofMemory pub m).address i)).val=(Frame.ofMemory pub m).team →
      (cells i).directory.ProfileWidths ∧ cellClock w (cells i) ≤ n^25) :
    let mac := install cellDriver n routines
    let f := Frame.ofMemory pub m
    let mt := written m tasks count
    ∃ pre t, Runs pub mac entry s m pre t mt ∧
      traceCost pre ≤ loadDirectory.slots+setup.slots+(∑ j ∈ Finset.range count, rowCharge (fun k => (tasks k).cell.cost w) j)+1 ∧
      let paths := CompactBatch.preparedHistories pre f pub mt (choices cellDriver n)
      (∀ bits es, TeamRAM.execute (runCells.program.fetch pub mac) ⟨0,s⟩ m bits = some es ↔
        es ∈ paths ∧ es.map TeamRAM.Event.choices = bits) ∧
      (∀ es ∈ paths, TeamContraction.Within (traceCost pre + (17+7*f.count+4*(f.ownedRows mt 0 f.count).length +
        ∑ j ∈ Finset.range count, ((tasks j).cell.burst w).length)) (TeamScales.width n (1/2)) (n^25) es) ∧
      ∑ es ∈ paths, (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
        ((f.ownedRows m 0 f.count).map (fun i => (cells i).weight)).prod := by
  obtain ⟨pre,t,prep,cost,accept,val⟩ := team_sum (d:=8) (h:=3) pub s m tasks cells CellPrivate.translate routines
    frame width base len space layout source room control placed directory
    (fun i _ _ => (cells i).directory.program_fitsDepth _)
    (fun i hi own => translation (cells i) (privateData i hi own).1 (privateData i hi own).2)
  exact ⟨pre,t,prep,cost,accept,prepared_within cellDriver routines placed layout (fun i hi => (room i hi).2) control prep,val⟩

open Filter TeamScales

/-- At one uniform small exponent in the batch scale, the cap and clock hypotheses
for the concrete native routine follow from the stated cell sizes and the measured
running time of its deterministic typed translator. -/
theorem eventually_cell_resources (A B j : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r M E w : ℕ, 1 ≤ r →
      (r:ℝ) ≤ 2^((n:ℝ)^ω) → M ≤ width n (1/5) → E ≤ width n (1/4) → 0 < w → w ≤ n →
      ∀ c : CellInput, c.external.length ≤ E →
      c.directory.StaticBounds A M → c.directory.CompactFields c.privateWires (4*(M+E+1)^3) →
      c.directory.records.length ≤ 4*(M+E+1)^3 → c.directory.reportedCounts.length ≤ 4*(M+E+1)^3 →
      Packet.storedMass c.directory ≤ A*(M+1)^2 →
      (∀ v ∈ Packet.words c.directory c.privateWires, v.size ≤ B*(logWidth r n+1)^j) →
      CellPrivate.translateClock c.directory c.privateWires ≤ B*(M+E+1)^96*(logWidth r n+1)^j →
      (CompactFrame.pack w (Packet.input c.directory c.privateWires c.external)).length ≤ width n (1/2) ∧
      cellClock w c ≤ n^25 := by
  obtain ⟨ω,hω,h⟩ := CompactPacket.eventually_global_clock A B j
  refine ⟨ω,hω,?_⟩
  filter_upwards [h] with n hn
  intro r M E w hr hrω hM hE hw hwn c hExt hStatic hFields hRows hReports hMass hRaw hCost
  exact hn r M E w c.privateWires (CellPrivate.translateClock c.directory c.privateWires) hr hrω hM hE hw hwn
    c.directory c.external hExt hStatic hFields hRows hReports hMass hRaw hCost

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATypedPrivateClock
section
/-! # Uniform clock of the concrete private machine on genuine sparse cells

The typed compiler, private generator and bytecode execution all use their
measured finite-code bounds. A threshold and stretching exponent are chosen
before the batch, the public directory, the exterior bits and the field values.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open Filter TeamScales CellMacro CellMacro.Generator CellSparse CompactMachine VPVNP.BurstRAM

private theorem small_width {n : ℕ} (hn : 1 ≤ n) (x : ℝ) (hx : x ≤ 1) : width n x ≤ n := by
  have h := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (n:ℝ) by exact_mod_cast hn) hx)
  simpa only [width,Real.rpow_one,Nat.floor_natCast] using h

private theorem compact_digits {n r M E : ℕ} (hr : 1 ≤ r) (hM : M ≤ n) (hE : E ≤ n) :
    (4*(M+E+1)^3).size+1 ≤ 10*(logWidth r n+1) := by
  have le : 4*(M+E+1)^3 ≤ 32*(n+2)^3 := by
    have a := Nat.pow_le_pow_left (show M+E+1 ≤ 2*(n+2) by omega) 3
    rw [mul_pow] at a
    omega
  have h := size_of_polynomial_field le
  have d := size_le_logWidth n r hr
  norm_num [show (32:ℕ).size=6 by decide] at h
  omega

/-- The real typed routine fits both private limits, and its exact path sum equals
the cell contraction, solely from the public format, raw field width and actual
cell size constraints. No execution-clock or compiler-run premise is needed. -/
theorem eventually_private_cell (A T B j H R k : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r M E w U : ℕ, 1 ≤ r →
      (r:ℝ) ≤ 2^((n:ℝ)^ω) → M ≤ width n (1/5) → E ≤ width n (1/4) → 0 < w → w ≤ n →
      ∀ c : CellInput, c.external.length ≤ E →
      c.directory.StaticBounds A M → c.directory.CompactFields c.privateWires (4*(M+E+1)^3) →
      c.directory.records.length ≤ 4*(M+E+1)^3 → c.directory.reportedCounts.length ≤ 4*(M+E+1)^3 →
      Packet.storedMass c.directory ≤ A*(M+1)^2 →
      Packet.RawFields c.directory c.privateWires U → U.size+1 ≤ B*(logWidth r n+1)^j →
      (∀ rec ∈ c.directory.records, (Packet.record rec).length ≤ H) →
      (∀ fs ∈ c.directory.boxes, ∀ f ∈ fs, f.TableBound T) →
      (∀ bs ∈ c.directory.reportedCounts, bs.length ≤ R*(logWidth r n+1)^k) →
      c.directory.ProfileWidths →
      (CompactFrame.pack w (Packet.input c.directory c.privateWires c.external)).length ≤ width n (1/2) ∧
        cellClock w c ≤ n^25 ∧
        ∑ o ∈ choices cellDriver n (CompactFrame.pack w (Packet.input c.directory c.privateWires c.external)),
          o.2.value = c.weight := by
  obtain ⟨K,e,_,_,compile⟩ := CellPrivate.translateClock_physical A T B j 10 1 H R k
  let coeff := K+B+2
  let degree := max j e
  obtain ⟨ω,hω,physical⟩ := eventually_cell_resources A coeff degree
  refine ⟨ω,hω,?_⟩
  filter_upwards [physical,eventually_ge_atTop 1] with n bound hn
  intro r M E w U hr hrω hM hE hw hwn c hext hs hc hrec hrep hmass hraw hU hformat htable hbits hwidth
  let L := logWidth r n+1
  let X := M+E+1
  have hL : 1 ≤ L := by dsimp only [L]; omega
  have hX : 1 ≤ X := by dsimp only [X]; omega
  have bigJ := Nat.pow_le_pow_right hL (show j ≤ degree from le_max_left ..)
  have bigE := Nat.pow_le_pow_right hL (show e ≤ degree from le_max_right ..)
  have cubic := compact_digits hr (hM.trans (small_width hn _ (by norm_num))) (hE.trans (small_width hn _ (by norm_num)))
  have time := compile c.directory c.privateWires M E U (4*X^3) L hL hs hmass hraw hU hc
    (by simpa only [pow_one,X,L] using cubic) hformat htable hbits
  have boundTime : CellPrivate.translateClock c.directory c.privateWires ≤ coeff*X^96*L^degree :=
    time.trans (Nat.mul_le_mul (Nat.mul_le_mul (by dsimp [coeff]; omega)
      (Nat.pow_le_pow_right hX (show 63 ≤ 96 by decide))) bigE)
  have rawWords (v : ℕ) (hv : v ∈ Packet.words c.directory c.privateWires) : v.size ≤ coeff*L^degree := by
    have val := Packet.words_bounded _ _ hraw v hv
    rcases (max_choice 3 U) with eq|eq
    · rw [eq] at val
      have s := Nat.size_le_size val
      have hp : 1 ≤ L^degree := Nat.one_le_pow _ _ hL
      have cmin : 2 ≤ coeff := by dsimp [coeff]; omega
      exact s.trans ((show (3:ℕ).size ≤ coeff by exact cmin).trans (Nat.le_mul_of_pos_right _ hp))
    · rw [eq] at val
      have u : U.size ≤ B*L^j := (Nat.le_succ _).trans hU
      exact (Nat.size_le_size val).trans (u.trans (Nat.mul_le_mul (by dsimp [coeff]; omega) bigJ))
  obtain ⟨q,clock⟩ := bound r M E w hr hrω hM hE hw hwn c hext hs hc hrec hrep hmass rawWords boundTime
  exact ⟨q,clock,cell_value c hw hwidth clock⟩

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorDriver
section
/-! # Actual private path sum for an RLE cell burst on the original dense logical bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open VPVNP.BurstRAM CellMacro CellMacro.Generator CellSparse CompactMachine CellDispatch

/-- The true, relatively addressed external slices of one prepared cell. -/
structure Field where
  /-- Number of supplied logical wire bits before the reports. -/
  width : ℕ
  /-- Ordered occupied intervals of that logical bank. -/
  spans : List Span
  /-- Raw reported counts and any source-use bits. -/
  tail : List Bool

/-- Bytes actually staged and fetched at the shared external interface. -/
def Field.bytes (e : Field) := encode e.width e.tail 0 e.spans

/-- The logical values presented to all original sparse directory operations. -/
def Field.values (e : Field) := expand e.width e.tail 0 e.spans

/-- The complete fixed private machine first restores the dense external slots, then
invokes the actual typed compiler, sparse generator and signed bytecode. -/
noncomputable def driver := CompactPacket.driver (Private.restore.seq CellPrivate.translate) 8 3

/-- The private work spent on restoring and reversing the logical bank. -/
def Field.restoreCost (e : Field) := Private.cost e.width e.tail 0 e.spans+2*e.values.length+1

/-- All true private work plus the actual sized burst reads. -/
noncomputable def clock (w : ℕ) (D : Directory) (k : ℕ) (e : Field) :=
  let payload := Packet.input D k e.bytes
  let ops := (withExternal e.values (D.program k)).expand []
  2*(3*((CompactFrame.pack w payload).length*w) +
    CompactPacket.generationCost 8 (Packet.bits D k) e.values (D.program k) (e.restoreCost+CellPrivate.translateClock D k) +
    (2*(stream ops).length+1)+budget ops)

/-- Real execution on the sparse supplied payload returns the original logical
external directory's code, including its signed terms and all private choices. -/
theorem driver_run (D : Directory) (k : ℕ) (e : Field) (widths : D.ProfileWidths) :
    ∃ t ≤ CompactPacket.generationCost 8 (Packet.bits D k) e.values (D.program k)
        (e.restoreCost+CellPrivate.translateClock D k),
      driver.Runs t (io (Packet.input D k e.bytes) [] [])
        (io [] [] (stream ((withExternal e.values (D.program k)).expand [])).reverse) := by
  obtain ⟨s,hs,restore⟩ := Private.restore_run e.width 0 e.tail e.spans (Packet.bits D k) []
  obtain ⟨t,ht,translated⟩ := CellPrivate.translate_run D k e.values widths
  have full := Fragment.runs_seq _ _ restore translated
  obtain ⟨u,hu,run⟩ := CompactPacket.driver_run_external (Private.restore.seq CellPrivate.translate) 8 3
    (Packet.bits D k) e.bytes e.values (D.program k) (D.program_fitsDepth _) full
  change s ≤ e.restoreCost at hs
  refine ⟨u,?_,run⟩
  dsimp only [CompactPacket.generationCost] at hu ⊢
  omega

/-- The signed sum on the actual fetched burst is the true directory value on the
zero-restored external assignment. -/
theorem cell_value {w n : ℕ} (D : Directory) (k : ℕ) (e : Field) (hw : 0<w) (widths : D.ProfileWidths)
    (room : clock w D k e ≤ n^25) :
    ∑ o ∈ choices driver n (CompactFrame.pack w (Packet.input D k e.bytes)), o.2.value =
      ∑ x : Fin k → Bool, D.weight (lookup (List.ofFn x++e.values)) := by
  obtain ⟨t,ht,run⟩ := driver_run D k e widths
  apply Eq.trans (sum_choices_packed driver n hw (Packet.input D k e.bytes) _ run ?_)
    (value_external_directory ..)
  dsimp only [clock] at room
  omega

/-- Physical packed-row certification for the prepared RLE driver and the logical
cells consumed by the signed continuation. The actual seven-word task postimage
supplies the compact bytes, while each bytecode reads the restored logical values. -/
theorem packedRows {w table count n : ℕ} {pub : Arg → Word w} {m : Memory w}
    {tasks : ℕ → TypedBatch.Task} (D : ℕ → Directory) (k : ℕ → ℕ) (ext : ℕ → Field) (hw : 0 < w)
    (placed : TypedBatch.PlacedRows pub m tasks count n (fun i => ⟨D i,k i,(ext i).bytes⟩))
    (layout : TypedBatch.Allocated w table count tasks) (room : ∀ j < count, (tasks j).cell.Room w)
    (control : TypedBatch.ControlLayout pub m tasks count)
    (data : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val=(Frame.ofMemory pub m).team →
      (D i).ProfileWidths ∧ clock w (D i) (k i) (ext i) ≤ n^25) :
    PackedRows (Frame.ofMemory pub m) (TypedBatch.written m tasks count) driver n
      (fun i => Packet.input (D i) (k i) (ext i).bytes)
      (fun i => (withExternal (ext i).values ((D i).program (k i))).expand []) := by
  have args := placed.arguments layout room control
  refine ⟨hw,fun i hi ho => (args i hi ho).1,fun i hi ho => (args i hi ho).2.1,
    fun i hi ho => (args i hi ho).2.2,?_⟩
  intro i hi ho
  obtain ⟨widths,bound⟩ := data i hi (by rw [←control.survives.2 i hi]; exact ho)
  obtain ⟨t,ht,run⟩ := driver_run (D i) (k i) (ext i) widths
  refine ⟨t,run,?_⟩
  dsimp only [clock] at bound
  omega

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorBatch
section
/-! # Replacing the live external pointer in the seven-word typed call rows

The original logical cell bank and its report tail stay at their physical
addresses. The scanner reads the compact cell and span directories, encodes
only the true live data at the reserved compressed address, and publishes the
two fields consumed by the subsequent typed initializer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open VPVNP.BurstRAM CellPacketEncode

/-- Absolute pointers of the real compact task table and the sparse argument arenas. -/
structure Layout where
  /-- Base address of the team frame. -/
  frame : ℕ
  /-- Address of the extended geometry control header. -/
  control : ℕ
  /-- Number of compact rows owned by the team. -/
  count : ℕ
  /-- Address of the seven-word task array. -/
  tasks : ℕ
  /-- Address of the six-word owned-cell metadata. -/
  six : ℕ
  /-- Start of the per-cell fragment offset and count pairs. -/
  pairs : ℕ
  /-- Start of the stable fragment descriptor triples. -/
  triples : ℕ
  /-- Start of the reserved compressed external buffers. -/
  compact : ℕ
  /-- Reserved external-buffer words per global cell. -/
  stride : ℕ
  /-- Address of the used external lengths indexed by global cell. -/
  counts : ℕ

/-- The global host ordinal, dense bank and owned section of one typed row. -/
structure Owned where
  /-- Global cell ordinal in the full call directory. -/
  global : ℕ
  /-- Address of its logical supplied bank in team memory. -/
  dense : ℕ
  /-- Index of its first live fragment in the bucket. -/
  first : ℕ
  /-- Live fragment and report data for this cell. -/
  field : Field

/-- The original typed row and six-word header name the same supplied region. -/
structure Owned.Stored (o : Owned) (l : Layout) (i : ℕ) (m : ℕ → ℕ) : Prop where
  number : m (l.six+6*i)=o.global
  width : m (l.six+6*i+2)=o.field.width
  base : m (l.tasks+7*i+2)=o.dense
  size : m (l.tasks+7*i+3)=o.field.width+o.field.tail.length
  start : m (l.pairs+2*o.global)=o.first
  length : m (l.pairs+2*o.global+1)=o.field.spans.length

/-- The finite set of scalar addresses used by the batch row loader. -/
def Owned.addresses (o : Owned) (l : Layout) (i : ℕ) :=
  [l.six+6*i,l.six+6*i+2,l.tasks+7*i+2,l.tasks+7*i+3,l.pairs+2*o.global,l.pairs+2*o.global+1]

/-- Actual compressed field address in this team's workspace. -/
def Owned.dest (o : Owned) (l : Layout) := l.compact+o.global*l.stride

/-- Logical source intervals and staging destinations all lie in machine address space. -/
structure Owned.Fits (o : Owned) (l : Layout) (i w : ℕ) : Prop where
  constants : 7 < 2^w
  header : l.six+6*i+2 < 2^w
  task : l.tasks+7*i+3 < 2^w
  pair : l.pairs+2*o.global+1 < 2^w
  triples : l.triples+3*(o.first+o.field.spans.length) < 2^w
  tail : o.dense+o.field.width+o.field.tail.length < 2^w
  output : o.dest l+o.field.bytes.length < 2^w
  counter : l.counts+o.global < 2^w
  advance : i+1 < 2^w

/-- Numeric memory image of one native compression and publication. -/
def Owned.image (o : Owned) (l : Layout) (i : ℕ) (m : ℕ → ℕ) :=
  let z := putDigits m (o.dest l) o.field.bytes
  let z := Function.update z (l.tasks+7*i+2) (o.dest l)
  let z := Function.update z (l.tasks+7*i+3) o.field.bytes.length
  Function.update z (l.counts+o.global) o.field.bytes.length

/-- Read an indirect sparse arena control word; register 61 retains the actual header. -/
private def controlWord (r : Reg) (offset : Word 8) :=
  Code.block [.constant 63 offset,.binary .add 62 61 63,.load r 62]

/-- Load the ordinary owned-task and six-word bases, bucket starts and reserved
compressed output. The task loop only iterates over physically owned cells. -/
def setup : Code := .block [
  readFrame 40 62 63 90,readFrame 41 62 63 89,readFrame 61 62 63 92,
  controlWord 42 17,controlWord 43 31,controlWord 44 32,controlWord 45 34,
  controlWord 46 35,controlWord 47 36,.constant 48 0,.constant 53 1]

/-- Set the single-cell writer's six input registers from the actual table words. -/
def readOwned : Code := .block [
  .constant 54 6,.binary .mul 54 48 54,.binary .add 54 42 54,.load 50 54,
  .constant 55 2,.binary .add 54 54 55,.load 23 54,
  .constant 54 7,.binary .mul 54 48 54,.binary .add 49 41 54,
  .binary .add 49 49 55,.load 24 49,.binary .add 54 49 53,.load 25 54,
  .binary .add 24 24 23,.binary .sub 25 25 23,
  .binary .mul 54 50 55,.binary .add 54 43 54,.load 56 54,.binary .add 54 54 53,.load 57 54,
  .constant 55 3,.binary .mul 21 56 55,.binary .add 21 44 21,.binary .mul 22 57 55,.binary .add 22 21 22,
  .binary .mul 51 50 46,.binary .add 51 45 51,.copy 20 51,.binary .add 52 47 50]

/-- Publish the encoded external base and length in the original typed row,
plus the actual used length at the sparse-arena count word. -/
def publish : Code := .block [.binary .sub 54 20 51,.store 49 51,.binary .add 49 49 53,
  .store 49 54,.store 52 54,.binary .add 48 48 53]

/-- Compress one genuine cell and advance the compact task row. -/
def step : Code := .seq readOwned (.seq Native.write publish)

/-- The fixed native sparse exterior stage. Invoke it after the supplemental
descriptor prepass and immediately before the true typed initializer. -/
def prepare : Code := .seq setup (.whileLt 48 40 step)

/-- No private choices or premature halts occur in the sparse serialization stage. -/
theorem ordinary : prepare.deterministic=true ∧ prepare.withoutAccept=true := by decide

/-- Registers held across the scan and each invocation of the private-burst writer. -/
def Layout.Ready (l : Layout) (i : ℕ) (s : Reg → ℕ) : Prop :=
  s 40=l.count ∧ s 41=l.tasks ∧ s 42=l.six ∧ s 43=l.pairs ∧ s 44=l.triples ∧ s 45=l.compact ∧
  s 46=l.stride ∧ s 47=l.counts ∧ s 48=i ∧ s 53=1

/-- Live native operands on entry to the RLE writer, including registers retained
for subsequent publication into the current typed row. -/
def Owned.Ready (o : Owned) (l : Layout) (i : ℕ) (s : Reg → ℕ) : Prop :=
  l.Ready i s ∧ s 21=l.triples+3*o.first ∧ s 22=l.triples+3*(o.first+o.field.spans.length) ∧
  s 23=o.field.width ∧ s 24=o.dense+o.field.width ∧ s 25=o.field.tail.length ∧ s 20=o.dest l ∧
  s 49=l.tasks+7*i+2 ∧ s 51=o.dest l ∧ s 52=l.counts+o.global

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI
end
