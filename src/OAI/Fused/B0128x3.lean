-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.VPVNP.RAMBitLocality
import OAI.Computability.VPVNP.UniversalMachine
import OAI.Fused.B0009x0
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import OAI.Fused.B0105x1
import OAI.Fused.B0098x2

-- SOURCE OAI.Computability.VPVNP.RAMSiteInput
section
/-!
# Input string of a live or primed site

Section 9.2 uses a literal self-delimiting program prefix, the site's address,
four header bits, its incident communication bits, and zeros. The full string
is an input to the coefficient machine. The prescribed header word and address
are recovered from exactly the fields that appear on its input tape.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM.ProcessorInput

open RAMLayout RAMSerialization

variable {d H w n : ℕ}

/-- Four header bits for a site, in the order group index, advice, incoming cut, and outgoing
cut. -/
abbrev Header := Fin 4 → Bool

/-- The four header bits are group index, advice, incoming cut, outgoing cut. -/
def header (index advice incoming outgoing : Bool) : Header := ![index, advice, incoming, outgoing]

/-- The low four bits of the site's initialized word hold its header. -/
def headerWord (_hw : 4 ≤ w) (hdr : Header) : Word w :=
  (wordBits w).symm fun i => if h : i.val < 4 then hdr ⟨i.val, h⟩ else false

theorem headerWord_bit (hw : 4 ≤ w) (hdr : Header) (j : Fin 4) :
    wordBits w (headerWord hw hdr) (j.castLE hw) = hdr j := by
  simp [headerWord]

theorem headerWord_padding (hw : 4 ≤ w) (hdr : Header) (j : Fin w) (hj : 4 ≤ j.val) :
    wordBits w (headerWord hw hdr) j = false := by simp [headerWord, Nat.not_lt.mpr hj]

/-- Address, literal index/advice and cut bits, and incident communication fields. -/
def payload (v : Fin (2^d)) (hdr : Header) (inc : Fin (width d H w) → Bool) : List Bool :=
  List.ofFn (wordBits d v) ++ List.ofFn hdr ++ List.ofFn inc

@[simp] theorem length_payload (v : Fin (2^d)) (hdr : Header) (inc : Fin (width d H w) → Bool) :
    (payload v hdr inc).length = d + 4 + width d H w := by simp only [payload, List.length_append, List.length_ofFn]

/-- The self-delimiting program prefix, site address, four header bits, and all incident
communication bits fit within the input length. -/
abbrev Fits (program : UniversalMachine.Program) (n d H w : ℕ) :=
  (UniversalMachine.programPrefix program).length + (d + 4 + width d H w) ≤ n

/-- Construct the site’s literal input by concatenating the program prefix, address, header,
and incident bits, then filling the available suffix with zeros. -/
def tape (program : UniversalMachine.Program) (n : ℕ) (v : Fin (2^d)) (hdr : Header)
    (inc : Fin (width d H w) → Bool) : List Bool :=
  let used := (UniversalMachine.programPrefix program).length + (d + 4 + width d H w)
  UniversalMachine.programPrefix program ++ (payload v hdr inc ++ List.replicate (n-used) false)

theorem length_tape (p : UniversalMachine.Program) (v : Fin (2^d)) (hdr : Header)
    (inc : Fin (width d H w) → Bool) (hf : Fits p n d H w) :
    (tape p n v hdr inc).length = n := by
  simp only [tape, List.length_append, length_payload, List.length_replicate]
  unfold Fits at hf
  omega

/-- Index the fitted site input tape by its n positions to obtain a Boolean coefficient input. -/
def encode (program : UniversalMachine.Program) (n : ℕ) (v : Fin (2^d)) (hdr : Header)
    (inc : Fin (width d H w) → Bool) (hf : Fits program n d H w) : Fin n → Bool :=
  fun j => (tape program n v hdr inc)[j.val]'(by rw [length_tape _ _ _ _ hf]; exact j.isLt)

@[simp] theorem ofFn_encode (p : UniversalMachine.Program) (n : ℕ) (v : Fin (2^d)) (hdr : Header)
    (inc : Fin (width d H w) → Bool) (hf : Fits p n d H w) :
    List.ofFn (encode p n v hdr inc hf) = tape p n v hdr inc := by
  apply List.ext_getElem
  · rw [List.length_ofFn, length_tape _ _ _ _ hf]
  · intro i _ _
    simp [encode]

/-- The first field really is the self-delimiting prefix accepted by the
universal coefficient machine, independently of all other sites' choices. -/
theorem decode (p : UniversalMachine.Program) (n : ℕ) (v : Fin (2^d)) (hdr : Header)
    (inc : Fin (width d H w) → Bool) (hf : Fits p n d H w) :
    UniversalMachine.decode (List.ofFn (encode p n v hdr inc hf)) = some p := by
  rw [ofFn_encode, tape, UniversalMachine.decode_programPrefix]

theorem coefficient (p : UniversalMachine.Program) (n : ℕ) (v : Fin (2^d)) (hdr : Header)
    (inc : Fin (width d H w) → Bool) (hf : Fits p n d H w) :
    acceptingCount (encode p n v hdr inc hf) =
      UniversalMachine.paths p (n^clockExponent) (UniversalMachine.initial p (tape p n v hdr inc)) := by
  dsimp only [acceptingCount]
  rw [decode, ofFn_encode]

/-- The exact suffix after the literal prefix, including zero padding. -/
theorem drop_prefix (p : UniversalMachine.Program) (n : ℕ) (v : Fin (2^d)) (hdr : Header)
    (inc : Fin (width d H w) → Bool) :
    (tape p n v hdr inc).drop (UniversalMachine.programPrefix p).length =
      payload v hdr inc ++ List.replicate (n - ((UniversalMachine.programPrefix p).length +
        (d + 4 + width d H w))) false := by simp [tape]

/-- Every designated address, header, and communication bit can be read
directly at its own offset. -/
theorem payload_address (v : Fin (2^d)) (hdr : Header) (inc : Fin (width d H w) → Bool)
    (i : Fin d) : (payload v hdr inc)[i.val]? = some (wordBits d v i) := by
  simp only [payload, List.append_assoc]
  rw [List.getElem?_append_left (by simpa only [List.length_ofFn] using i.isLt)]
  rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using i.isLt)]
  simp only [List.getElem_ofFn]

theorem payload_header (v : Fin (2^d)) (hdr : Header) (inc : Fin (width d H w) → Bool)
    (i : Fin 4) : (payload v hdr inc)[d+i.val]? = some (hdr i) := by
  simp only [payload, List.append_assoc]
  rw [List.getElem?_append_right (by simp), List.length_ofFn, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simpa only [List.length_ofFn] using i.isLt)]
  rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using i.isLt)]
  simp only [List.getElem_ofFn]

theorem payload_incident (v : Fin (2^d)) (hdr : Header) (inc : Fin (width d H w) → Bool)
    (i : Fin (width d H w)) : (payload v hdr inc)[d+4+i.val]? = some (inc i) := by
  simp only [payload, List.append_assoc]
  rw [List.getElem?_append_right (by simp only [List.length_ofFn]; omega), List.length_ofFn,
    show d+4+i.val-d = 4+i.val by omega]
  rw [List.getElem?_append_right (by simp only [List.length_ofFn]; omega), List.length_ofFn,
    Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using i.isLt)]
  simp only [List.getElem_ofFn]

end BurstRAM.ProcessorInput

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMSiteBounds
section
/-!
# Processor strings and counters at large lengths

The logarithmic address and quartic word width can be fixed before selecting
a successful circuit length. The shared messages fit in the processor input
under the live bucket's strictly sublinear growth. The same word width holds
every counter bounded by a fixed polynomial in the input length.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open Filter RAMLayout

theorem polynomial_lt_wordModulus {n r a : ℕ} (hn : 0 < n) (hr : n.log2 ≤ r) (ha : a ≤ r+1) :
    n^a < 2^((r+10)^4) := by
  have h := (Nat.log2_lt hn.ne').mp (Nat.lt_succ_self n.log2)
  have he : (n.log2+1)*a < (r+10)^4 := by
    have hle := Nat.mul_le_mul (Nat.succ_le_succ hr) ha
    have hsq : (r+1)^2 < (r+10)^2 := Nat.pow_lt_pow_left (by omega) (by decide)
    have hsq' : (r+1)*(r+1) < (r+10)^2 := by simpa only [pow_two] using hsq
    exact lt_of_le_of_lt hle (hsq'.trans_le
      (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4)))
  exact (Nat.pow_le_pow_left h.le a).trans_lt (by
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) he)

/-- Any fixed power eventually fits a word, uniformly in all address
widths at least `log₂ n`. -/
theorem eventually_polynomial_lt_wordModulus (a : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r, n.log2 ≤ r → n^a < 2^((r+10)^4) := by
  filter_upwards [eventually_ge_atTop (2^a)] with n hn
  have hn0 : 0 < n := (Nat.two_pow_pos _).trans_le hn
  intro r hr
  apply polynomial_lt_wordModulus hn0 hr
  have := (Nat.le_log2 hn0.ne').mpr hn
  omega

/-- Any fixed log-polynomial factor fits inside an arbitrarily small
positive power. This handles the overhead from words, stages and field tags. -/
theorem eventually_polylog_le_rpow (A k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ((A * (n.log2+1)^k : ℕ) : ℝ) ≤ (n : ℝ)^δ := by
  obtain ⟨m, hm⟩ := exists_nat_gt δ⁻¹
  have hm' : 0 < (m : ℝ) := lt_trans (inv_pos.mpr hδ) hm
  have hmd : 1 < δ * m := by
    have := mul_lt_mul_of_pos_left hm hδ
    rwa [mul_inv_cancel₀ hδ.ne'] at this
  filter_upwards [eventually_polylog_le (A^m) (k*m), eventually_ge_atTop 1] with n hp hn
  have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ ((A * (n.log2 + 1)^k : ℕ) : ℝ)^m)
    (show ((A * (n.log2+1)^k : ℕ) : ℝ)^m ≤ n from by
      exact_mod_cast (show (A * (n.log2+1)^k)^m ≤ n from by simpa [mul_pow, ← pow_mul] using hp))
    (inv_nonneg.mpr hm'.le)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc
    ((A * (n.log2+1)^k : ℕ) : ℝ) = (((A * (n.log2+1)^k : ℕ) : ℝ)^m)^((m:ℝ)⁻¹) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hm'.ne', Real.rpow_one]
    _ ≤ _ := h
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn' ((inv_le_iff_one_le_mul₀ hm').mpr
      (by simpa [mul_comm] using hmd.le))

/-- A whole site uses only a fixed log-polynomial overhead per bucket
entry. Here `L` is the program-prefix length. -/
private theorem site_length_bound (L B d H t : ℕ) (ht : 1 ≤ t) (hH : 1 ≤ H) (hd : d ≤ B*t) :
    L + (d+4+width d H ((d+10)^4)) ≤
      (L+B+4 + 16*(B+10)^4 + 40*(B+10)^4*(B+1)^2) * H * t^6 := by
  have hl : 1 ≤ H * t^6 := Nat.mul_pos hH (Nat.pow_pos ht)
  have ht6 : t ≤ H*t^6 :=
    (Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_left _ hH)
  have hs : d+10 ≤ (B+10)*t := by rw [Nat.add_mul]; omega
  have h1 : d+1 ≤ (B+1)*t := by rw [Nat.add_mul]; omega
  have hw : (d+10)^4 ≤ (B+10)^4 * t^4 := by simpa [mul_pow] using Nat.pow_le_pow_left hs 4
  have h4 : t^4 ≤ H*t^6 := (Nat.pow_le_pow_right ht (by decide : 4 ≤ 6)).trans
    (Nat.le_mul_of_pos_left _ hH)
  have hch : (d+1).choose 2 ≤ (B+1)^2 * t^2 := by
    rw [Nat.choose_two_right, ← mul_pow, pow_two]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul h1 (by omega))
  have hd' := hd.trans (Nat.mul_le_mul_left B ht6)
  have hw' := hw.trans (Nat.mul_le_mul_left _ h4)
  rw [width_eq]
  calc
    _ ≤ L*(H*t^6) + (B*(H*t^6)+4*(H*t^6) +
      (16*((B+10)^4*(H*t^6)) + 40*H*((B+10)^4*t^4)*((B+1)^2*t^2))) := by
        gcongr
        · exact Nat.le_mul_of_pos_right _ hl
        · exact Nat.le_mul_of_pos_right _ hl
    _ = _ := by ring

/-- Section 10's live processor layout fits all its fields in `n` input
bits, for any fixed `δ > 0`, prefix, and logarithmic address multiplier. -/
theorem eventually_processorInputFits (p : UniversalMachine.Program) (B : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ d e : ℕ, d ≤ B * (n.log2+1) →
      (2:ℝ)^e ≤ 2*(n:ℝ)^(1-δ) → ProcessorInput.Fits p n d (2^e) ((d+10)^4) := by
  let L := (UniversalMachine.programPrefix p).length
  let K := L+B+4 + 16*(B+10)^4 + 40*(B+10)^4*(B+1)^2
  filter_upwards [eventually_polylog_le_rpow (2*K) 6 hδ, eventually_ge_atTop 1] with n hpoly hn
  intro d e hd hH
  have hlen := site_length_bound L B d (2^e) (n.log2+1) (by omega) (Nat.two_pow_pos e) hd
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have htotal : ((K * 2^e * (n.log2+1)^6 : ℕ) : ℝ) ≤ n := by
    push_cast
    calc
      _ ≤ (K : ℝ)*(2*n^(1-δ))*(n.log2+1)^6 := by gcongr
      _ = (((2*K)*(n.log2+1)^6 : ℕ) : ℝ) * (n:ℝ)^(1-δ) := by push_cast; ring
      _ ≤ n^δ * (n:ℝ)^(1-δ) := mul_le_mul_of_nonneg_right hpoly (by positivity)
      _ = n := by rw [← Real.rpow_add hn', add_sub_cancel, Real.rpow_one]
  exact hlen.trans (by exact_mod_cast htotal)

end BurstRAM

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeInput
section
/-!
# Uniform finite-stack parsing of the physical site tape

After the public field lengths are available as unary scratch counters, the
control copies the self-delimiting prefix, the site address, its four header
bits and the whole incident vector, then consumes the zero padding. The control
and its register set are fixed across all lengths.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputReader

open BurstRAM ProcessorInput RAMLayout RAMSerialization UniversalMachine

private def headerMarks :=
  let mark := Routine.push InputPort.count true
  ((mark.followedBy mark).followedBy mark).followedBy mark

private theorem headerMarks_runs (s : Stacks InputPort) :
    headerMarks.Runs 4 s (Function.update s .count (List.replicate 4 true ++ s .count)) := by
  let push := fun t : Stacks InputPort => Function.update t .count (true :: t .count)
  have one (t : Stacks InputPort) : (Routine.push .count true).Runs 1 t (push t) :=
    Routine.runs_push ..
  have h := (((one s).followedBy (one (push s))).followedBy (one (push (push s)))).followedBy
    (one (push (push (push s))))
  have he : push (push (push (push s))) = Function.update s .count (List.replicate 4 true ++ s .count) := by
    simp [push, Function.update_idem, List.replicate_succ]
  exact he ▸ h

/-- Sequential reader. The address and incident lengths are popped from their
own counters and the fixed four header marks are written by the control. -/
def parse := (((((prefixRoutine.followedBy (readField .address)).followedBy headerMarks).followedBy
  (readField .header)).followedBy (readField .incident)).followedBy padding)

/-- Bank after parsing, with the prefix, address, header, and incident bits on separate stacks
and the measured size preserved. -/
def result (s : Stacks InputPort) (pref addr hdr inc : List Bool) : Stacks InputPort
  | .input | .tmp | .count | .addressCount | .incidentCount => []
  | .prefix => pref
  | .address => addr
  | .header => hdr
  | .incident => inc
  | .size => s .size

/-- Correct on all data-field values and all lengths of zero padding. Unused
scratch data are cleared, while the full literal prefix is saved in order. -/
theorem parse_runs (s : Stacks InputPort) (table addr hdr inc : List Bool) (z : ℕ)
    (hlen : hdr.length = 4)
    (hin : s .input = (unary table.length ++ table) ++ (addr ++ hdr ++ inc ++ List.replicate z false))
    (ht : s .tmp = []) (hc : s .count = []) (hp : s .prefix = [])
    (ha : s .address = []) (hh : s .header = []) (hi : s .incident = [])
    (hac : s .addressCount = List.replicate addr.length true)
    (hic : s .incidentCount = List.replicate inc.length true) :
    parse.Runs (10*table.length + 5*addr.length + 5*hdr.length + 5*inc.length + 2*z + 17) s
      (result s (unary table.length ++ table) addr hdr inc) := by
  let pref := unary table.length ++ table
  let pad := List.replicate z false
  let u := Function.update (Function.update s .input (addr ++ hdr ++ inc ++ pad)) .prefix pref
  let a := fieldResult u .address addr (hdr ++ inc ++ pad)
  let m := Function.update a .count (List.replicate 4 true ++ a .count)
  let b := fieldResult m .header hdr (inc ++ pad)
  let c := fieldResult b .incident inc pad
  have h₁ := prefixRoutine_runs s table (addr ++ hdr ++ inc ++ pad) hin ht hc hp
  change prefixRoutine.Runs _ s u at h₁
  have h₂ : (readField .address).Runs _ u a := readField_runs u .address addr (hdr ++ inc ++ pad)
    (by simp [u, List.append_assoc]) (by simpa [u, Field.counter] using hac) (by simpa [u] using ht)
  have h₃ := headerMarks_runs a
  change headerMarks.Runs 4 a m at h₃
  have h₄ : (readField .header).Runs _ m b := readField_runs m .header hdr (inc ++ pad)
    (by simp [m, a, fieldResult, Field.counter, Field.output, List.append_assoc])
    (by simp [m, a, u, fieldResult, Field.counter, Field.output, hc, hlen])
    (by simp [m, a, u, fieldResult, Field.counter, Field.output, ht])
  have h₅ : (readField .incident).Runs _ b c := readField_runs b .incident inc pad
    (by simp [b, fieldResult, Field.counter, Field.output])
    (by simp [b, m, a, u, fieldResult, Field.counter, Field.output, hic])
    (by simp [b, m, a, u, fieldResult, Field.counter, Field.output, ht])
  have h₆ := padding_runs c z (by simp [c, fieldResult, Field.counter, Field.output, pad])
  have he : Function.update c .input [] = result s pref addr hdr inc := by
    funext j
    cases j <;> simp [c, b, m, a, u, fieldResult, Field.counter, Field.output, result, ha, hh, hi, ht]
  rw [he] at h₆
  have run := ((((h₁.followedBy h₂).followedBy h₃).followedBy h₄).followedBy h₅).followedBy h₆
  exact (show 10*table.length+6 + (5*addr.length+2) + 4 + (5*hdr.length+2) + (5*inc.length+2) +
    (2*z+1) = 10*table.length + 5*addr.length + 5*hdr.length + 5*inc.length + 2*z + 17 by omega) ▸ run

/-- The local parser begins with its entire tape at the input head. The size
and field counts can have been produced by previous routines on these stacks. -/
def prepared (raw : List Bool) (d width : ℕ) (size : List Bool) : Stacks InputPort
  | .input => raw
  | .addressCount => List.replicate d true
  | .incidentCount => List.replicate width true
  | .size => size
  | _ => []

/-- A linear stack-instruction bound for parsing the literal physical tape.
The successful run exposes the exact incident vector used by the word machine. -/
theorem parse_processorTape {d H w : ℕ} (program : UniversalMachine.Program) (n : ℕ)
    (v : Fin (2^d)) (hdr : Header) (inc : Fin (width d H w) → Bool) (size : List Bool)
    (hfit : Fits program n d H w) :
    let s := prepared (ProcessorInput.tape program n v hdr inc) d (width d H w) size
    ∃ t ≤ 5*n+17, parse.Runs t s (result s (programPrefix program)
      (List.ofFn (RAMSerialization.wordBits d v)) (List.ofFn hdr) (List.ofFn inc)) := by
  let s := prepared (ProcessorInput.tape program n v hdr inc) d (width d H w) size
  let t := tableBits program
  let a := List.ofFn (RAMSerialization.wordBits d v)
  let h := List.ofFn hdr
  let c := List.ofFn inc
  let z := n - ((programPrefix program).length + (d+4+width d H w))
  have run := parse_runs s t a h c z (List.length_ofFn)
    (by simp only [s, prepared, ProcessorInput.tape, ProcessorInput.payload, programPrefix, t, a, h, c, z,
      List.append_assoc]) rfl rfl rfl rfl rfl rfl (by simp [s, prepared, a]) (by simp [s, prepared, c])
  refine ⟨_, ?_, run⟩
  have hpre : (programPrefix program).length = 2*t.length+1 := by
    simp [programPrefix, unary, t]; omega
  have hf : (programPrefix program).length + (d+4+width d H w) ≤ n := hfit
  dsimp only [a, h, c, z]
  simp only [List.length_ofFn]
  omega

end RAMTape.InputReader

end VPVNP
end Computability
end OAI
end
