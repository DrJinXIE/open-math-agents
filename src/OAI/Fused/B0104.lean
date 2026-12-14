-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0080x4
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Bitwise
import OAI.Computability.VPVNP.RAMPrivateLog
import OAI.Fused.B0007x4
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Nat.ModEq
import OAI.Computability.VPVNP.RAMProgram
import Mathlib.Tactic.Ring

-- SOURCE OAI.Computability.VPVNP.RAMWordBits
section
/-!
# Reading one RAM word from a bit stream

The private choices for a reported RAM call contain fixed-width read answers.
They use the same least-significant-bit-first encoding as the shared messages.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

variable {w : ℕ}

/-- The `w` consecutive bits of a word, in increasing order of significance. -/
def wordBits (a : Word w) : List Bool := List.ofFn (RAMSerialization.wordBits w a)

@[simp] theorem length_wordBits (a : Word w) : (wordBits a).length = w :=
  List.length_ofFn

private def pushLow (b : Bool) (hi : Word w) : Word (w + 1) :=
  ⟨(finTwoEquiv.symm b).val + 2 * hi.val, by
    have hb := (finTwoEquiv.symm b).isLt
    have hh := hi.isLt
    rw [pow_succ]
    omega⟩

private theorem decode_digits (d : Fin w → Bool) :
    ((RAMSerialization.wordBits w).symm d).val = ∑ i, (finTwoEquiv.symm (d i)).val * 2 ^ i.val :=
  finFunctionFinEquiv_apply _

private theorem decode_cons (b : Bool) (d : Fin w → Bool) :
    (RAMSerialization.wordBits (w + 1)).symm (Fin.cons b d) =
      pushLow b ((RAMSerialization.wordBits w).symm d) := by
  apply Fin.ext
  rw [decode_digits, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.val_zero, pow_zero, mul_one, Fin.cons_succ, Fin.val_succ, pow_succ,
    ← Nat.mul_assoc, ← Finset.sum_mul]
  simp [pushLow, decode_digits, Nat.mul_comm]

private theorem wordBits_pushLow (b : Bool) (hi : Word w) :
    wordBits (pushLow b hi) = b :: wordBits hi := by
  have he := decode_cons b (RAMSerialization.wordBits w hi)
  rw [Equiv.symm_apply_apply] at he
  simp [wordBits, ← he, List.ofFn_succ]

/-- Consume one bit per iteration. Each return computes the word by a single
left shift and the addition of its low bit, without inspecting the suffix. -/
def takeWord : (w : ℕ) → List Bool → Option (Word w × List Bool)
  | 0, xs => some (0, xs)
  | _ + 1, [] => none
  | k + 1, b :: xs => (takeWord k xs).map (fun (a, tail) => (pushLow b a, tail))

private theorem takeWord_sound (xs : List Bool) (a : Word w) (tail : List Bool)
    (h : takeWord w xs = some (a, tail)) : xs = wordBits a ++ tail := by
  induction w generalizing xs with
  | zero =>
    have he : ((0 : Word 0), xs) = (a, tail) := Option.some.inj h
    obtain ⟨_, rfl⟩ := Prod.mk.inj he
    simp [wordBits]
  | succ w ih =>
    cases xs with
    | nil => simp [takeWord] at h
    | cons b xs =>
      simp only [takeWord, Option.map_eq_some_iff] at h
      obtain ⟨⟨hi, ts⟩, hh, he⟩ := h
      cases he
      rw [wordBits_pushLow, List.cons_append, ih _ _ hh]

private theorem takeWord_wordBits (a : Word w) (tail : List Bool) :
    takeWord w (wordBits a ++ tail) = some (a, tail) := by
  induction w with
  | zero =>
    have ha : a = 0 := by
      apply Fin.ext
      have h := a.isLt
      simp at h
      omega
    simp [wordBits, takeWord, ha]
  | succ w ih =>
    let d := RAMSerialization.wordBits (w + 1) a
    have he := decode_cons (d 0) (Fin.tail d)
    rw [Fin.cons_self_tail, Equiv.symm_apply_apply] at he
    rw [he, wordBits_pushLow, List.cons_append, takeWord, ih]
    rfl

theorem takeWord_eq_some_iff (xs : List Bool) (a : Word w) (tail : List Bool) :
    takeWord w xs = some (a, tail) ↔ xs = wordBits a ++ tail :=
  ⟨takeWord_sound xs a tail, fun he => he ▸ takeWord_wordBits a tail⟩

/-- Meter the width test, list dispatch, low-bit conversion, shift and addition.
On a short stream, including when the first missing bit is the last requested
bit, the parser returns within the same bound as on a complete word. -/
def meteredTakeWord : (w : ℕ) → List Bool → Option (Word w × List Bool) × ℕ
  | 0, xs => (some (0, xs), 1)
  | _ + 1, [] => (none, 2)
  | k + 1, b :: xs =>
    let (out, work) := meteredTakeWord k xs
    (out.map (fun (a, tail) => (pushLow b a, tail)), 5 + work)

/-- The metered stream parser realizes the decoder used by local calls. -/
theorem meteredTakeWord_spec (w : ℕ) (xs : List Bool) :
    (meteredTakeWord w xs).1 = takeWord w xs ∧ (meteredTakeWord w xs).2 ≤ 5 * w + 1 := by
  induction w generalizing xs with
  | zero => simp [meteredTakeWord, takeWord]
  | succ k ih =>
    cases xs with
    | nil => simp [meteredTakeWord, takeWord]; omega
    | cons b xs =>
      obtain ⟨ho, hw⟩ := ih xs
      simp only [meteredTakeWord, takeWord, ho, true_and]
      omega

end BurstRAM

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeWord
section
/-!
# Little-endian bit scans for the word RAM

A word occupies one stack cell per bit. The elementary binary transducers
scan two equal-length stacks from low to high, remembering one carry or
borrow bit in their finite control. The final carry or borrow certifies the
arithmetic even when the result wraps around.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord

/-- Unsigned value of a little-endian list of bits, with the empty list representing zero. -/
def value : List Bool → ℕ
  | [] => 0
  | b :: xs => b.toNat + 2 * value xs

theorem value_lt (xs : List Bool) : value xs < 2 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    cases b <;> simp only [value, Bool.toNat_true, Bool.toNat_false, List.length_cons, pow_succ] <;> omega

theorem value_ofFn (w : ℕ) (d : Fin w → Bool) :
    value (List.ofFn d) = ∑ i, (d i).toNat * 2 ^ i.val := by
  induction w with
  | zero => simp [value]
  | succ w ih =>
    rw [List.ofFn_succ, value, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, ← Nat.mul_assoc,
      ← Finset.sum_mul]
    rw [Nat.mul_comm]

theorem value_wordBits {w : ℕ} (a : BurstRAM.Word w) : value (BurstRAM.wordBits a) = a.val := by
  let d := RAMSerialization.wordBits w a
  have he : ((RAMSerialization.wordBits w).symm d).val =
      ∑ i, (finTwoEquiv.symm (d i)).val * 2 ^ i.val := finFunctionFinEquiv_apply _
  have hd (i : Fin w) : (finTwoEquiv.symm (d i)).val = (d i).toNat := by cases d i <;> rfl
  rw [show (RAMSerialization.wordBits w).symm d = a from Equiv.symm_apply_apply _ _] at he
  simpa only [BurstRAM.wordBits, value_ofFn, hd] using he.symm

theorem eq_of_length_value {xs ys : List Bool} (hlen : xs.length = ys.length)
    (hval : value xs = value ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using hlen.symm
  | cons b xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons d ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      cases b <;> cases d <;> simp only [value, Bool.toNat_true, Bool.toNat_false] at hval <;>
        first | exact congrArg (_ :: ·) (ih hlen (by omega)) | omega

/-- A synchronous transducer. When the inputs are equally long it reads one
bit from each stack per emitted bit and leaves its final control state. -/
def scan (step : Bool → Bool → Bool → Bool × Bool) : Bool → List Bool → List Bool → List Bool × Bool
  | c, b :: bs, d :: ds =>
    let (out, next) := step c b d
    let (rest, final) := scan step next bs ds
    (out :: rest, final)
  | c, _, _ => ([], c)

theorem length_scan (step : Bool → Bool → Bool → Bool × Bool) (c : Bool) (x y : List Bool)
    (hlen : x.length = y.length) : (scan step c x y).1.length = x.length := by
  induction x generalizing c y with
  | nil => rfl
  | cons b bs ih =>
    cases y with
    | nil => simp at hlen
    | cons d ds => simp [scan, ih _ _ (Nat.succ.inj hlen)]

/-- Compute the sum bit and outgoing carry for two operand bits and an incoming carry. -/
def addBit (c b d : Bool) : Bool × Bool :=
  ((b ^^ d) ^^ c, (b && d) || (c && (b ^^ d)))

/-- Compute the difference bit and outgoing borrow for two operand bits and an incoming borrow. -/
def subBit (c b d : Bool) : Bool × Bool :=
  ((b ^^ d) ^^ c, (!b && d) || (c && !(b ^^ d)))

/-- Scan paired little-endian bits with a carry and return the sum bits and final carry when
either input ends. -/
abbrev addScan := scan addBit
/-- Scan paired little-endian bits with a borrow and return the difference bits and final
borrow when either input ends. -/
abbrev subScan := scan subBit

theorem length_addScan {c : Bool} {x y : List Bool} (hlen : x.length = y.length) :
    (addScan c x y).1.length = x.length := length_scan _ _ _ _ hlen

theorem length_subScan {c : Bool} {x y : List Bool} (hlen : x.length = y.length) :
    (subScan c x y).1.length = x.length := length_scan _ _ _ _ hlen

theorem addScan_spec {c : Bool} {x y : List Bool} (hlen : x.length = y.length) :
    value (addScan c x y).1 + 2 ^ x.length * (addScan c x y).2.toNat =
      value x + value y + c.toNat := by
  induction x generalizing c y with
  | nil => cases y <;> simp_all [addScan, scan, value]
  | cons b bs ih =>
    cases y with
    | nil => simp at hlen
    | cons d ds =>
      have h := ih (c := (addBit c b d).2) (Nat.succ.inj hlen)
      have hlow : (addBit c b d).1.toNat + 2 * (addBit c b d).2.toNat =
          b.toNat + d.toNat + c.toNat := by cases c <;> cases b <;> cases d <;> decide
      simp only [addScan] at h
      simp only [addScan, scan, value, List.length_cons, pow_succ, Nat.mul_right_comm _ 2 _]
      omega

theorem subScan_spec {c : Bool} {x y : List Bool} (hlen : x.length = y.length) :
    value (subScan c x y).1 + value y + c.toNat =
      value x + 2 ^ x.length * (subScan c x y).2.toNat := by
  induction x generalizing c y with
  | nil => cases y <;> simp_all [subScan, scan, value]
  | cons b bs ih =>
    cases y with
    | nil => simp at hlen
    | cons d ds =>
      have h := ih (c := (subBit c b d).2) (Nat.succ.inj hlen)
      have hlow : (subBit c b d).1.toNat + d.toNat + c.toNat =
          b.toNat + 2 * (subBit c b d).2.toNat := by cases c <;> cases b <;> cases d <;> decide
      simp only [subScan] at h
      simp only [subScan, scan, value, List.length_cons, pow_succ, Nat.mul_right_comm _ 2 _]
      omega

/-- Parallel Boolean operations use the same scan with a single dummy state. -/
abbrev logicScan (op : Bool → Bool → Bool) := scan (fun _ b d => (op b d, false)) false

theorem logicScan_spec {op : Bool → Bool → Bool} (hzero : op false false = false)
    {x y : List Bool} (hlen : x.length = y.length) :
    value (logicScan op x y).1 = Nat.bitwise op (value x) (value y) := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [value, logicScan, scan]
  | cons b bs ih =>
    cases y with
    | nil => simp at hlen
    | cons d ds =>
      have hbit (e : Bool) (n : ℕ) : Nat.bit e n = e.toNat + 2 * n := by
        cases e <;> simp [Nat.bit, Nat.add_comm]
      simp only [logicScan, scan, value]
      rw [← hbit b, ← hbit d, Nat.bitwise_bit hzero, hbit, ← ih (Nat.succ.inj hlen)]

end TapeWord

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeAddressLogControl
section
/-!
# Finite bit-stack control for a private RAM write log

Parallel streams store the newest-first addresses, values, and one occupancy
bit per entry. The query stack itself sets the word width. Even width zero
therefore permits distinct entries. Bits visited during lookup are saved and
restored before return.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AddressLog

open BurstRAM BurstRAM.PrivateRAM

/-- Stack labels for a private write-log lookup, including the address, result, three log
streams, and five restoration stacks. -/
inductive Port where
  | query | out | keys | values | occupied | keySave | valueSave | querySave | countSave | resultSave
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Contents of the lookup stacks, with parallel streams for addresses, written values, and
entry marks. -/
structure Bank where
  /-- Bits of the query address. Its length determines how many bits to read per log word. -/
  q : List Bool
  /-- Output stack onto which the lookup restores the selected value. -/
  o : List Bool
  /-- Address words of the private write log in newest-first order. -/
  ks : List Bool
  /-- Written values in the same entry order as the address stream. -/
  vs : List Bool
  /-- One occupancy mark per log entry, including entries with zero-width words. -/
  marks : List Bool
  /-- Address bits saved in reverse order during the lookup. -/
  sk : List Bool
  /-- Written-value bits saved for restoration after the scan. -/
  sv : List Bool
  /-- Query bits temporarily removed while comparing an address. -/
  sq : List Bool
  /-- Occupancy marks removed from entries already visited. -/
  sm : List Bool
  /-- Bits of the selected value staged for transfer to the output. -/
  so : List Bool

/-- Select the bit stack of a lookup bank by its port. -/
def Bank.stacks (s : Bank) : Stacks Port
  | .query => s.q
  | .out => s.o
  | .keys => s.ks
  | .values => s.vs
  | .occupied => s.marks
  | .keySave => s.sk
  | .valueSave => s.sv
  | .querySave => s.sq
  | .countSave => s.sm
  | .resultSave => s.so

/-- Replace the bit stack at one lookup port. -/
def Bank.set (s : Bank) (p : Port) (x : List Bool) : Bank :=
  match p with
  | .query => {s with q := x}
  | .out => {s with o := x}
  | .keys => {s with ks := x}
  | .values => {s with vs := x}
  | .occupied => {s with marks := x}
  | .keySave => {s with sk := x}
  | .valueSave => {s with sv := x}
  | .querySave => {s with sq := x}
  | .countSave => {s with sm := x}
  | .resultSave => {s with so := x}

@[simp] theorem Bank.update_stacks (s : Bank) (p : Port) (x : List Bool) :
    Function.update s.stacks p x = (s.set p x).stacks := by
  funext k
  cases p <;> cases k <;> rfl

variable {w : ℕ}

/-- Store every key in increasing order of bit significance. -/
def keys (log : WriteLog w) : List Bool := log.flatMap fun e => wordBits e.1

/-- Concatenate the bit encodings of the written values in log order. -/
def values (log : WriteLog w) : List Bool := log.flatMap fun e => wordBits e.2

/-- Initialize lookup with the query, output tail, encoded write log, one mark per entry, and
empty restoration stacks. -/
def bank (a : Word w) (out : List Bool) (log : WriteLog w) : Bank :=
  ⟨wordBits a, out, keys log, values log, List.replicate log.length true, [], [], [], [], []⟩

/-- The common rewind loop specializes to each saved stream. -/
inductive Rewind where
  | query | keys | values | marks | result
  deriving DecidableEq

instance : Fintype Rewind := derive_fintype% _

/-- Finite lookup control for comparing keys, selecting a value or zero, and restoring the
scanned stacks. -/
inductive State where
  | record | saveMark
  | key (eq : Bool) | saveQ (eq b : Bool) | getK (eq b : Bool) | saveK (eq bit : Bool)
  | value (hit : Bool) | putQ (hit b : Bool) | getV (hit : Bool) | saveV (hit bit : Bool)
  | copyV (bit : Bool)
  | zero | saveZeroQ (bit : Bool) | emitZero
  | rewind (phase : Rewind) | put (phase : Rewind) (bit : Bool)
  | done | reject
  deriving DecidableEq, Fintype

/-- Scratch port holding the reversed bits for the current restoration pass. -/
def Rewind.src : Rewind → Port
  | .query => .querySave | .keys => .keySave | .values => .valueSave
  | .marks => .countSave | .result => .resultSave

/-- Port that receives the bits restored in the current pass. -/
def Rewind.dst : Rewind → Port
  | .query => .query | .keys => .keys | .values => .values
  | .marks => .occupied | .result => .out

/-- Advance through restoration of the query, keys, values, occupancy marks, and result, then
finish. -/
def Rewind.next : Rewind → State
  | .query => .rewind .keys | .keys => .rewind .values | .values => .rewind .marks
  | .marks => .rewind .result | .result => .done

/-- A load stops at the first matching full word. The key and value scans
both have width determined by the query, independently of its numeric value. -/
def loadCode : StackCode Port State
  | .record => .pop .occupied fun | none => .zero | some true => .saveMark | some false => .reject
  | .saveMark => .push .countSave true (.key true)
  | .key eq => .pop .query fun | none => .value eq | some b => .saveQ eq b
  | .saveQ eq b => .push .querySave b (.getK eq b)
  | .getK eq b => .pop .keys fun | none => .reject | some d => .saveK (eq && (b == d)) d
  | .saveK eq d => .push .keySave d (.key eq)
  | .value hit => .pop .querySave fun
    | none => if hit then .rewind .keys else .record
    | some b => .putQ hit b
  | .putQ hit b => .push .query b (.getV hit)
  | .getV hit => .pop .values fun | none => .reject | some v => .saveV hit v
  | .saveV hit v => .push .valueSave v (if hit then .copyV v else .value false)
  | .copyV v => .push .resultSave v (.value true)
  | .zero => .pop .query fun | none => .rewind .query | some b => .saveZeroQ b
  | .saveZeroQ b => .push .querySave b .emitZero
  | .emitZero => .push .resultSave false .zero
  | .rewind phase => .pop phase.src fun | none => phase.next | some b => .put phase b
  | .put phase b => .push phase.dst b (.rewind phase)
  | .done => .halt true
  | .reject => .halt false

/-- Elementary instruction proofs can be stated directly in terms of a bank. -/
theorem stepPush {Q : Type*} {code : StackCode Port Q} (s : Bank) {u v p b}
    (h : code u = .push p b v) :
    StackStep code u s.stacks v (s.set p (b :: s.stacks p)).stacks := by
  simpa only [Bank.update_stacks] using StackStep.push (s := s.stacks) h

theorem stepPop {Q : Type*} {code : StackCode Port Q} (s : Bank) {u p f}
    (h : code u = .pop p f) :
    StackStep code u s.stacks (f (s.stacks p).head?) (s.set p (s.stacks p).tail).stacks := by
  simpa only [Bank.update_stacks] using StackStep.pop (s := s.stacks) h

end RAMTape.AddressLog

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeWordShiftControl
section
/-!
# Finite control for a bounded variable shift

The loop removes a bit from the data and tries to subtract one from the shift
amount. Each successful subtraction fills a vacated slot with zero. If the
amount is zero, the machine puts the current bit back and copies the remaining
data to the output. If the data runs out, it discards the unused amount.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.Shift

open RAMTape

/-- Stacks for the remaining shift amount, data word, reversed temporary data, output and
scratch bits. -/
inductive Reg
  | amount | data | temp | output | scratch
  deriving DecidableEq

instance : Fintype Reg :=
  ⟨{.amount, .data, .temp, .output, .scratch}, fun k => by cases k <;> simp⟩

/-- Control for the bounded shift loop, decrementing the amount, inserting zeros, and reversing
data when implementing a left shift. -/
inductive State
  | start | prepare | putPrepare (b : Bool)
  | loop | borrow (b : Bool) | borrowFalse (b : Bool) | borrowOne
  | restore | putTrue | clear (b : Bool) | zero (b : Bool) | consume | discard
  | reverseData | putTemp (b : Bool) | restoreData | putOut (b : Bool)
  | finish | reverseOut | putFinal (b : Bool) | done
  deriving DecidableEq, Fintype

/-- Fixed control that discards at most one data bit per successful decrement and preserves the
word width by filling vacated positions with zeros. -/
def code (left : Bool) : StackCode Reg State
  | .start => .goto (if left then .prepare else .loop)
  | .prepare => .pop .temp fun b => b.elim .loop .putPrepare
  | .putPrepare b => .push .data b .prepare
  | .loop => .pop .data fun b => b.elim .discard .borrow
  | .borrow b => .pop .amount fun a => a.elim (.clear b) fun v =>
      if v then .borrowOne else .borrowFalse b
  | .borrowFalse b => .push .scratch true (.borrow b)
  | .borrowOne => .push .amount false .restore
  | .restore => .pop .scratch fun t => t.elim .consume (fun _ => .putTrue)
  | .putTrue => .push .amount true .restore
  | .clear b => .pop .scratch fun t => t.elim (.zero b) (fun _ => .clear b)
  | .zero b => .push .data b .reverseData
  | .consume => .push .output false .loop
  | .discard => .pop .amount fun a => a.elim .finish (fun _ => .discard)
  | .reverseData => .pop .data fun b => b.elim .restoreData .putTemp
  | .putTemp b => .push .temp b .reverseData
  | .restoreData => .pop .temp fun b => b.elim .finish .putOut
  | .putOut b => .push .output b .restoreData
  | .finish => .goto (if left then .reverseOut else .done)
  | .reverseOut => .pop .output fun b => b.elim .done .putFinal
  | .putFinal b => .push .temp b .reverseOut
  | .done => .halt true

/-- Place the five supplied lists on the shift amount, data, temporary, output and scratch
ports. -/
def store (amount data temp output scratch : List Bool) : Stacks Reg
  | .amount => amount
  | .data => data
  | .temp => temp
  | .output => output
  | .scratch => scratch

theorem update_store (a d t o s bits : List Bool) (k : Reg) :
    Function.update (store a d t o s) k bits = match k with
      | .amount => store bits d t o s
      | .data => store a bits t o s
      | .temp => store a d bits o s
      | .output => store a d t bits s
      | .scratch => store a d t o bits := by
  funext i
  cases k <;> cases i <;> simp [store]

end TapeWord.Shift

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeWordSlice
section
/-!
# Low and high parts of a little-endian word
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord

theorem value_append (xs ys : List Bool) :
    value (xs ++ ys) = value xs + 2 ^ xs.length * value ys := by
  induction xs with
  | nil => simp [value]
  | cons b xs ih =>
    simp only [List.cons_append, value, List.length_cons, pow_succ, ih]
    ring

@[simp] theorem value_zeros (n : ℕ) : value (List.replicate n false) = 0 := by
  induction n <;> simp [List.replicate_succ, value, *]

theorem value_take_mod (xs : List Bool) (n : ℕ) :
    value (xs.take n) = value xs % (2 ^ n) := by
  by_cases hn : n ≤ xs.length
  · have hlen : (xs.take n).length = n := by simp [List.length_take, hn]
    rw [← List.take_append_drop n xs, value_append, List.take_left' hlen, hlen,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by simpa [hlen] using value_lt (xs.take n))]
  · have htake : xs.take n = xs := List.take_of_length_le (by omega)
    rw [htake, Nat.mod_eq_of_lt ((value_lt xs).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem value_take_of_lt {xs : List Bool} {n : ℕ} (h : value xs < 2 ^ n) :
    value (xs.take n) = value xs := by rw [value_take_mod, Nat.mod_eq_of_lt h]

end TapeWord

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeWordMulValue
section
/-!
# Multiplication on fixed-width bit tapes

In each round the multiplier supplies its next low bit. A single synchronous
scan of the other two words shifts the multiplicand and adds its selected
bits to the accumulator. Discarding the last shifted bit and the last carry
implements the word RAM's multiplication modulo its word size.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord

/-- Emit the previous multiplicand bit and the current accumulator sum bit.
The finite control retains the shifted-out bit and the adder carry. -/
def mulScan (use : Bool) : Bool → Bool → List Bool → List Bool → List Bool × List Bool
  | carry, prev, b :: xs, d :: ds =>
    let sum := addBit carry (use && b) d
    let out := mulScan use sum.2 b xs ds
    (prev :: out.1, sum.1 :: out.2)
  | _, _, _, _ => ([], [])

/-- Start one shift-and-add scan with zero incoming shift bit and carry. -/
def mulRound (use : Bool) (x acc : List Bool) : List Bool × List Bool :=
  mulScan use false false x acc

/-- Consume the multiplier from low to high, retaining the two output words
between rounds. -/
def mulFold : List Bool → List Bool → List Bool → List Bool
  | [], _, acc => acc
  | use :: bits, x, acc =>
    let out := mulRound use x acc
    mulFold bits out.1 out.2

theorem length_mulScan (use carry prev : Bool) {x acc : List Bool}
    (hlen : acc.length = x.length) :
    (mulScan use carry prev x acc).1.length = x.length ∧
      (mulScan use carry prev x acc).2.length = x.length := by
  induction x generalizing carry prev acc with
  | nil => cases acc <;> simp [mulScan]
  | cons b xs ih =>
    cases acc with
    | nil => simp at hlen
    | cons d ds =>
      obtain ⟨hx, ha⟩ := ih (addBit carry (use && b) d).2 b (Nat.succ.inj hlen)
      simp [mulScan, hx, ha]

theorem length_mulRound (use : Bool) {x acc : List Bool} (hlen : acc.length = x.length) :
    (mulRound use x acc).1.length = x.length ∧ (mulRound use x acc).2.length = x.length :=
  length_mulScan use false false hlen

theorem length_mulFold (bits : List Bool) {x acc : List Bool} (hlen : acc.length = x.length) :
    (mulFold bits x acc).length = x.length := by
  induction bits generalizing x acc with
  | nil => exact hlen
  | cons b bits ih =>
    obtain ⟨hx, ha⟩ := length_mulRound b hlen
    exact (ih (ha.trans hx.symm)).trans hx

/-- Each finite scan discards whole multiples of the word modulus. -/
private theorem mulScan_overflow (use carry prev : Bool) {x acc : List Bool}
    (hlen : acc.length = x.length) :
    ∃ shiftOverflow addOverflow : ℕ,
      2 * value x + prev.toNat =
        value (mulScan use carry prev x acc).1 + 2 ^ x.length * shiftOverflow ∧
      value acc + use.toNat * value x + carry.toNat =
        value (mulScan use carry prev x acc).2 + 2 ^ x.length * addOverflow := by
  induction x generalizing acc carry prev with
  | nil =>
    cases acc with
    | nil => exact ⟨prev.toNat, carry.toNat, by simp [mulScan, value]⟩
    | cons => simp at hlen
  | cons b xs ih =>
    cases acc with
    | nil => simp at hlen
    | cons d ds =>
      let sum := addBit carry (use && b) d
      obtain ⟨shiftOverflow, addOverflow, hx, ha⟩ := ih sum.2 b (Nat.succ.inj hlen)
      have hbit : d.toNat + use.toNat * b.toNat + carry.toNat =
          sum.1.toNat + 2 * sum.2.toNat := by
        cases use <;> cases b <;> cases d <;> cases carry <;> decide
      refine ⟨shiftOverflow, addOverflow, ?_, ?_⟩
      · change 2 * (b.toNat + 2 * value xs) + prev.toNat =
          prev.toNat + 2 * value (mulScan use sum.2 b xs ds).1 +
            2 ^ (xs.length + 1) * shiftOverflow
        rw [pow_succ, Nat.mul_right_comm _ 2 shiftOverflow]
        omega
      · change (d.toNat + 2 * value ds) + use.toNat * (b.toNat + 2 * value xs) +
          carry.toNat = sum.1.toNat + 2 * value (mulScan use sum.2 b xs ds).2 +
            2 ^ (xs.length + 1) * addOverflow
        rw [pow_succ, Nat.mul_right_comm _ 2 addOverflow, Nat.mul_add,
          ← Nat.mul_assoc use.toNat 2, Nat.mul_right_comm use.toNat 2]
        omega

theorem value_mulRound (use : Bool) {x acc : List Bool} (hlen : acc.length = x.length) :
    value (mulRound use x acc).1 = (2 * value x) % 2 ^ x.length ∧
      value (mulRound use x acc).2 = (value acc + use.toNat * value x) % 2 ^ x.length := by
  obtain ⟨sx, sa, hx, ha⟩ := mulScan_overflow use false false hlen
  simp only [Bool.toNat_false, Nat.add_zero] at hx ha
  obtain ⟨hxl, hal⟩ := length_mulRound use hlen
  have bx := value_lt (mulRound use x acc).1
  have ba := value_lt (mulRound use x acc).2
  rw [hxl] at bx
  rw [hal] at ba
  unfold mulRound at bx ba
  rw [hx, ha, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt bx, Nat.mod_eq_of_lt ba]
  exact ⟨rfl, rfl⟩

/-- The full shift-and-add computation, including an arbitrary initial
accumulator, is the low word of the mathematical product plus that accumulator. -/
theorem value_mulFold (bits : List Bool) {x acc : List Bool} (hlen : acc.length = x.length) :
    value (mulFold bits x acc) = (value acc + value x * value bits) % 2 ^ x.length := by
  induction bits generalizing x acc with
  | nil =>
    have hb := value_lt acc
    rw [hlen] at hb
    simp [mulFold, value, Nat.mod_eq_of_lt hb]
  | cons b bits ih =>
    obtain ⟨hx, ha⟩ := length_mulRound b hlen
    obtain ⟨hvx, hva⟩ := value_mulRound b hlen
    rw [mulFold, ih (ha.trans hx.symm), hx, hvx, hva, value]
    have h := (Nat.mod_modEq (value acc + b.toNat * value x) (2 ^ x.length)).add
      ((Nat.mod_modEq (2 * value x) (2 ^ x.length)).mul_right (value bits))
    calc
      _ = (value acc + b.toNat * value x + (2 * value x) * value bits) % 2 ^ x.length := h
      _ = _ := by congr 1; ring

private theorem value_replicate_false (w : ℕ) : value (List.replicate w false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [List.replicate_succ, value, ih]

/-- Starting with a zero tape produces the canonical bit string of the
word product, including when the word multiplication wraps around. -/
theorem mulFold_wordBits {w : ℕ} (a b : BurstRAM.Word w) :
    mulFold (BurstRAM.wordBits b) (BurstRAM.wordBits a) (List.replicate w false) =
      BurstRAM.wordBits (a * b) := by
  have hlen : (List.replicate w false).length = (BurstRAM.wordBits a).length := by simp
  apply eq_of_length_value
  · simp [length_mulFold _ hlen]
  · rw [value_mulFold _ hlen, value_replicate_false, Nat.zero_add, value_wordBits,
      value_wordBits, value_wordBits, BurstRAM.length_wordBits]
    rfl

end TapeWord

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeWordMul
section
/-!
# Fixed bit-stack control for word multiplication

The multiplier is read from least to most significant bit. Each round
simultaneously shifts the multiplicand and conditionally adds it into the
accumulator, discarding overflow at the width of the input stacks. Two
scratch stacks restore both words to least-significant-bit-first order.
The number of control states and stacks is independent of the word width.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.Mul

open RAMTape

/-- Bit stacks for the multiplier, multiplicand, running accumulator and temporary shifted and
summed words. -/
inductive Reg
  | multiplier | multiplicand | accumulator | shifted | sum
  deriving DecidableEq

instance : Fintype Reg :=
  ⟨{.multiplier, .multiplicand, .accumulator, .shifted, .sum},
    fun k => by cases k <;> simp⟩

/-- Control states for initialization and for the shift-and-add rounds that consume successive
multiplier bits. -/
inductive State
  | init | saveInit (bit : Bool) | zeroInit | restoreInit | pushInit (bit : Bool)
  | loop | scanX (use carry previous : Bool) | scanAcc (use carry previous x : Bool)
  | saveX (use next previous x out : Bool) | saveSum (use next x out : Bool)
  | reverseX | reverseSum (x : Bool) | putX (x a : Bool) | putSum (a : Bool)
  | discard | done | fail
  deriving DecidableEq, Fintype

/-- The only data in finite control are the handful of bits between pop and
push instructions. Inputs are copied into these stacks by the caller. -/
def code : StackCode Reg State
  | .init => .pop .multiplicand fun b => b.elim .restoreInit .saveInit
  | .saveInit b => .push .shifted b .zeroInit
  | .zeroInit => .push .accumulator false .init
  | .restoreInit => .pop .shifted fun b => b.elim .loop .pushInit
  | .pushInit b => .push .multiplicand b .restoreInit
  | .loop => .pop .multiplier fun b => b.elim .discard (fun use => .scanX use false false)
  | .scanX use carry previous =>
    .pop .multiplicand fun b => b.elim .reverseX (.scanAcc use carry previous)
  | .scanAcc use carry previous b => .pop .accumulator fun d =>
    d.elim .fail fun bit =>
      let step := addBit carry (use && b) bit
      .saveX use step.2 previous b step.1
  | .saveX use next previous b out => .push .shifted previous (.saveSum use next b out)
  | .saveSum use next b out => .push .sum out (.scanX use next b)
  | .reverseX => .pop .shifted fun b => b.elim .loop .reverseSum
  | .reverseSum b => .pop .sum fun a => a.elim .fail (.putX b)
  | .putX b a => .push .multiplicand b (.putSum a)
  | .putSum a => .push .accumulator a .reverseX
  | .discard => .pop .multiplicand fun b => b.elim .done (fun _ => .discard)
  | .done => .halt true
  | .fail => .halt false

/-- Install the five bit lists as the current multiplication operands, accumulator and
temporary words. -/
def store (bits x acc xr ar : List Bool) : Stacks Reg
  | .multiplier => bits
  | .multiplicand => x
  | .accumulator => acc
  | .shifted => xr
  | .sum => ar

private theorem update_store (bits x acc xr ar word : List Bool) (k : Reg) :
    Function.update (store bits x acc xr ar) k word = match k with
      | .multiplier => store word x acc xr ar
      | .multiplicand => store bits word acc xr ar
      | .accumulator => store bits x word xr ar
      | .shifted => store bits x acc word ar
      | .sum => store bits x acc xr word := by
  funext i
  cases k <;> cases i <;> simp [store]

-- The instruction choice must reduce to a literal push or pop.
local macro "mul_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_)
  <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
    Option.elim_some, Option.elim_none, update_store])

private theorem scan_run (use carry prev : Bool) (bits x acc xr ar : List Bool)
    (hlen : acc.length = x.length) :
    StackRuns code (4 * x.length + 1) (.scanX use carry prev) (store bits x acc xr ar)
      .reverseX (store bits [] [] ((mulScan use carry prev x acc).1.reverse ++ xr)
        ((mulScan use carry prev x acc).2.reverse ++ ar)) := by
  induction x generalizing carry prev acc xr ar with
  | nil =>
    have he : acc = [] := List.length_eq_zero_iff.mp hlen
    subst acc
    mul_step
    exact .nil ..
  | cons b x ih =>
    cases acc with
    | nil => simp at hlen
    | cons d acc =>
      have ht := ih (addBit carry (use && b) d).2 b acc (prev :: xr)
        ((addBit carry (use && b) d).1 :: ar) (Nat.succ.inj hlen)
      simp only [List.length_cons, Nat.mul_succ, mulScan, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      mul_step
      mul_step
      mul_step
      mul_step
      exact ht

private theorem reverse_run (bits x acc xr ar : List Bool) (hlen : ar.length = xr.length) :
    StackRuns code (4 * xr.length + 1) .reverseX (store bits x acc xr ar)
      .loop (store bits (xr.reverse ++ x) (ar.reverse ++ acc) [] []) := by
  induction xr generalizing x acc ar with
  | nil =>
    have he : ar = [] := List.length_eq_zero_iff.mp hlen
    subst ar
    mul_step
    exact .nil ..
  | cons b xr ih =>
    cases ar with
    | nil => simp at hlen
    | cons d ar =>
      simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      mul_step
      mul_step
      mul_step
      mul_step
      exact ih (b :: x) (d :: acc) ar (Nat.succ.inj hlen)

private theorem discard_run (x acc : List Bool) :
    StackRuns code (x.length + 1) .discard (store [] x acc [] []) .done (store [] [] acc [] []) := by
  induction x with
  | nil => mul_step; exact .nil ..
  | cons b x ih => simp only [List.length_cons]; mul_step; exact ih

/-- Consume the multiplier and compute a multiply-add, with wraparound. -/
theorem loop_run (bits x acc : List Bool) (hlen : acc.length = x.length) :
    StackRuns code (bits.length * (8 * x.length + 3) + (x.length + 2))
      .loop (store bits x acc [] []) .done (store [] [] (mulFold bits x acc) [] []) := by
  induction bits generalizing x acc with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul, Nat.zero_add, mulFold]
    mul_step
    exact discard_run x acc
  | cons use bits ih =>
    let p := mulRound use x acc
    obtain ⟨hx, ha⟩ := length_mulRound use hlen
    have scan := scan_run use false false bits x acc [] [] hlen
    have rev := reverse_run bits [] [] p.1.reverse p.2.reverse (by simp [p, hx, ha])
    have h1 : StackRuns code (4 * x.length + 1) (.scanX use false false)
        (store bits x acc [] []) .reverseX (store bits [] [] p.1.reverse p.2.reverse) := by
      simpa [p, mulRound] using scan
    have h2 : StackRuns code (4 * x.length + 1) .reverseX
        (store bits [] [] p.1.reverse p.2.reverse) .loop (store bits p.1 p.2 [] []) := by
      simpa [p, hx] using rev
    have h3 := ih p.1 p.2 (ha.trans hx.symm)
    rw [show p.1.length = x.length from hx] at h3
    have htotal : (use :: bits).length * (8 * x.length + 3) + (x.length + 2) =
        ((4 * x.length + 1) + (4 * x.length + 1) +
        (bits.length * (8 * x.length + 3) + (x.length + 2))) + 1 := by
      simp only [List.length_cons]
      ring
    rw [htotal]
    mul_step
    exact (h1.trans h2).trans h3

private theorem init_run (bits x acc xr : List Bool) :
    StackRuns code (3 * x.length + 1) .init (store bits x acc xr [])
      .restoreInit (store bits [] (List.replicate x.length false ++ acc) (x.reverse ++ xr) []) := by
  induction x generalizing acc xr with
  | nil => mul_step; exact .nil ..
  | cons b x ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.replicate_succ']
    mul_step
    mul_step
    mul_step
    exact ih (false :: acc) (b :: xr)

private theorem init_restore (bits x acc xr : List Bool) :
    StackRuns code (2 * xr.length + 1) .restoreInit (store bits x acc xr [])
      .loop (store bits (xr.reverse ++ x) acc [] []) := by
  induction xr generalizing x with
  | nil => mul_step; exact .nil ..
  | cons b xr ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    mul_step
    mul_step
    exact ih (b :: x)

/-- Start with two words and empty work stacks. The accumulator is initialized
to a zero word of the multiplicand's width. All four other stacks are empty at
exit. For equal widths `w` the time is `8*w² + 9*w + 4`. -/
theorem multiply_run (bits x : List Bool) :
    StackRuns code (bits.length * (8 * x.length + 3) + (6 * x.length + 4))
      .init (store bits x [] [] []) .done
      (store [] [] (mulFold bits x (List.replicate x.length false)) [] []) := by
  let acc := List.replicate x.length false
  have h1 := init_run bits x [] []
  have h2 := init_restore bits [] acc x.reverse
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h1 h2
  have h3 := loop_run bits x acc (by simp [acc])
  convert (h1.trans h2).trans h3 using 1
  ring

/-- The multiplication opcode, at every word width, is implemented by this
single finite control. Each input and output uses the RAM word bit encoding. -/
theorem multiply_word_run {w : ℕ} (a b : BurstRAM.Word w) :
    StackRuns code (8 * w ^ 2 + 9 * w + 4) .init
      (store (BurstRAM.wordBits b) (BurstRAM.wordBits a) [] [] []) .done
      (store [] [] (BurstRAM.wordBits (BurstRAM.PrivateRAM.BinaryOp.mul.eval a b)) [] []) := by
  have h := multiply_run (BurstRAM.wordBits b) (BurstRAM.wordBits a)
  simp only [BurstRAM.length_wordBits, mulFold_wordBits] at h
  rw [show 8 * w ^ 2 + 9 * w + 4 = w * (8 * w + 3) + (6 * w + 4) by ring]
  exact h

end TapeWord.Mul

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeWordDivision
section
/-!
# Restoring binary division on a word tape

Process the dividend from its most significant bit to its least significant
bit. At each iteration one subtract-with-borrow scan of width `w+1`
determines the quotient bit. The next remainder is the low `w` bits of the
difference or of the restored candidate. Zero divisor follows the natural
word convention of the RAM instruction table.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord

/-- Return the quotient bit and new remainder. The high zero on the divisor
allows the left-shifted candidate to use its carry bit. -/
def divideStep (d : List Bool) (b : Bool) (r : List Bool) : Bool × List Bool :=
  let candidate := b :: r
  let trial := subScan false candidate (d ++ [false])
  if trial.2 then (false, candidate.take d.length) else (true, trial.1.take d.length)

theorem divideStep_spec {d r : List Bool} (b : Bool)
    (hlen : r.length = d.length) (hr : value r < value d) :
    let t := divideStep d b r
    t.2.length = d.length ∧ value t.2 < value d ∧
      value d * t.1.toNat + value t.2 = b.toNat + 2 * value r := by
  let x := b :: r
  let y := d ++ [false]
  let trial := subScan false x y
  have hxy : x.length = y.length := by simp [x, y, hlen]
  have ht : trial.1.length = d.length + 1 := by simpa [trial, x, hlen] using length_subScan hxy
  have he := subScan_spec (c := false) hxy
  change value trial.1 + value y + false.toNat = value x + 2 ^ x.length * trial.2.toNat at he
  have hy : value y = value d := by simp [y, value_append, value]
  have hx : value x = b.toNat + 2 * value r := rfl
  have hbl : b.toNat ≤ 1 := by cases b <;> decide
  have htrial := value_lt trial.1
  have hd := value_lt d
  rw [ht] at htrial
  rw [hy, show x.length = d.length + 1 by simp [x, hlen]] at he
  dsimp only
  cases hb : trial.2 with
  | false =>
    simp only [hb, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at he
    have hv : value trial.1 < value d := by omega
    have hout : divideStep d b r = (true, trial.1.take d.length) := by
      unfold divideStep
      change (if trial.2 then _ else _ : Bool × List Bool) = _
      simp [hb]; rfl
    rw [hout]
    rw [value_take_of_lt (hv.trans hd)]
    exact ⟨by simp [ht], hv, by simp only [Bool.toNat_true, Nat.mul_one]; omega⟩
  | true =>
    simp only [hb, Bool.toNat_false, Nat.add_zero, Bool.toNat_true, Nat.mul_one] at he
    have hv : value x < value d := by omega
    have hout : divideStep d b r = (false, x.take d.length) := by
      unfold divideStep
      change (if trial.2 then _ else _ : Bool × List Bool) = _
      simp [hb]; rfl
    rw [hout]
    have hlen' : d.length ≤ x.length := by simp [x, hlen]
    rw [value_take_of_lt (hv.trans hd)]
    exact ⟨by simp [hlen'], hv, by simp [hx]⟩

/-- The recursive result on the tail is the result on the already consumed
higher-order prefix. Quotient bits are consed in little-endian order. -/
def dividePass (d : List Bool) : List Bool → List Bool × List Bool
  | [] => ([], List.replicate d.length false)
  | b :: xs =>
    let old := dividePass d xs
    let next := divideStep d b old.2
    (next.1 :: old.1, next.2)

theorem dividePass_spec (d xs : List Bool) (hd : 0 < value d) :
    let t := dividePass d xs
    t.1.length = xs.length ∧ t.2.length = d.length ∧ value t.2 < value d ∧
      value d * value t.1 + value t.2 = value xs := by
  induction xs with
  | nil => simp [dividePass, value, hd]
  | cons b xs ih =>
    obtain ⟨hq, hr, hlt, he⟩ := ih
    obtain ⟨hlen, hlt', hstep⟩ := divideStep_spec b hr hlt
    simp only [dividePass, List.length_cons, hq, hlen, hlt', value, true_and, Nat.mul_add]
    rw [← he]
    simp only [Nat.mul_add, Nat.mul_left_comm (value d) 2]
    omega

theorem anyBit_iff (xs : List Bool) : xs.any id = true ↔ 0 < value xs := by
  induction xs with
  | nil => simp [value]
  | cons b xs ih => cases b <;> simp [value, ih]

/-- Both outputs have the width of the input words. For division by zero the
quotient is all zeros and the remainder is the original dividend. -/
def divideWords (x d : List Bool) : List Bool × List Bool :=
  if d.any id then dividePass d x else (List.replicate x.length false, x)

theorem divideWords_spec (x d : List Bool) (hlen : x.length = d.length) :
    let t := divideWords x d
    t.1.length = x.length ∧ t.2.length = x.length ∧
      value t.1 = value x / value d ∧ value t.2 = value x % value d := by
  unfold divideWords
  split
  · rename_i h
    have hd := (anyBit_iff d).mp h
    obtain ⟨hq, hr, hlt, he⟩ := dividePass_spec d x hd
    refine ⟨hq, hr.trans hlen.symm, ?_, ?_⟩
    · rw [← he, Nat.mul_add_div hd, Nat.div_eq_of_lt hlt, Nat.add_zero]
    · rw [← he, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  · rename_i h
    have hd : value d = 0 := by have := (anyBit_iff d).not.mp h; omega
    simp [hd]

open BurstRAM PrivateRAM in
/-- The output bit stacks are the words returned by the RAM's division and
remainder opcodes, including at zero width. -/
theorem divideWords_wordBits {w : ℕ} (x d : Word w) :
    divideWords (wordBits x) (wordBits d) =
      (wordBits (BinaryOp.div.eval x d), wordBits (BinaryOp.mod.eval x d)) := by
  obtain ⟨hq, hr, hdiv, hmod⟩ := divideWords_spec (wordBits x) (wordBits d) (by simp)
  simp only [value_wordBits] at hdiv hmod
  have hd : x.val / d.val < 2 ^ w := (Nat.div_le_self ..).trans_lt x.isLt
  have hm : x.val % d.val < 2 ^ w := (Nat.mod_le ..).trans_lt x.isLt
  apply Prod.ext
  · apply eq_of_length_value (by simpa using hq)
    simpa [value_wordBits, BinaryOp.eval, Fin.ofNat, Nat.mod_eq_of_lt hd] using hdiv
  · apply eq_of_length_value (by simpa using hr)
    simpa [value_wordBits, BinaryOp.eval, Fin.ofNat, Nat.mod_eq_of_lt hm] using hmod

end TapeWord

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeWordScan
section
/-!
# Finite stack controls for binary word scans

The first pass pops matching bits of the operands, applies the one-bit
transition, and pushes each result onto a temporary stack. The second pass
reverses that stack onto the output. The same fixed table works at every word
width. Its final control remembers the carry, borrow, or other Boolean flag.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord

open RAMTape

/-- The two operand stacks, reversed temporary result and final output stack for a binary word
scan. -/
inductive ScanPort where
  | left | right | tmp | out
  deriving DecidableEq

instance : Fintype ScanPort := derive_fintype% _

/-- Control for reading paired operand bits, carrying the Boolean flag, emitting a temporary
result and reversing it onto the output. -/
inductive ScanState where
  | left (flag : Bool)
  | right (flag bit : Bool)
  | emit (out flag : Bool)
  | restore (flag : Bool)
  | put (flag bit : Bool)
  | done (flag : Bool)
  | reject
  deriving DecidableEq, Fintype

/-- Run the one-bit operation on corresponding bits and return the result in word order with
the final flag in control. -/
def scanCode (step : Bool → Bool → Bool → Bool × Bool) : StackCode ScanPort ScanState
  | .left c => .pop .left (fun | none => .restore c | some b => .right c b)
  | .right c b => .pop .right (fun | none => .reject | some d => .emit (step c b d).1 (step c b d).2)
  | .emit bit c => .push .tmp bit (.left c)
  | .restore c => .pop .tmp (fun | none => .done c | some b => .put c b)
  | .put c bit => .push .out bit (.restore c)
  | .done _ => .halt true
  | .reject => .halt false

/-- Install the supplied bit lists on the left, right, temporary and output ports of the scan. -/
def scanStacks (x y tmp out : List Bool) : Stacks ScanPort
  | .left => x
  | .right => y
  | .tmp => tmp
  | .out => out

private theorem write_left (x y t o l : List Bool) :
    Function.update (scanStacks x y t o) .left l = scanStacks l y t o := by
  funext k; cases k <;> simp [Function.update, scanStacks]

private theorem write_right (x y t o l : List Bool) :
    Function.update (scanStacks x y t o) .right l = scanStacks x l t o := by
  funext k; cases k <;> simp [Function.update, scanStacks]

private theorem write_tmp (x y t o l : List Bool) :
    Function.update (scanStacks x y t o) .tmp l = scanStacks x y l o := by
  funext k; cases k <;> simp [Function.update, scanStacks]

private theorem write_out (x y t o l : List Bool) :
    Function.update (scanStacks x y t o) .out l = scanStacks x y t l := by
  funext k; cases k <;> simp [Function.update, scanStacks]

private theorem scan_first (step : Bool → Bool → Bool → Bool × Bool) (c : Bool)
    (x y t o : List Bool) (hlen : x.length = y.length) :
    StackRuns (scanCode step) (3 * x.length + 1) (.left c) (scanStacks x y t o)
      (.restore (scan step c x y).2) (scanStacks [] [] ((scan step c x y).1.reverse ++ t) o) := by
  induction x generalizing c y t with
  | nil =>
    have hy : y = [] := List.length_eq_zero_iff.mp hlen.symm
    subst y
    have hp : StackStep (scanCode step) (.left c) (scanStacks [] [] t o)
        (.restore c) (scanStacks [] [] t o) := by
      simpa [write_left, scanStacks] using (StackStep.pop (s := scanStacks [] [] t o)
        (show scanCode step (.left c) = _ from rfl))
    exact .cons hp (.nil ..)
  | cons b xs ih =>
    cases y with
    | nil => simp at hlen
    | cons d ys =>
      have hleft : StackStep (scanCode step) (.left c) (scanStacks (b :: xs) (d :: ys) t o)
          (.right c b) (scanStacks xs (d :: ys) t o) := by
        simpa [write_left, scanStacks] using (StackStep.pop (s := scanStacks (b :: xs) (d :: ys) t o)
          (show scanCode step (.left c) = _ from rfl))
      have hright : StackStep (scanCode step) (.right c b) (scanStacks xs (d :: ys) t o)
          (.emit (step c b d).1 (step c b d).2) (scanStacks xs ys t o) := by
        simpa [write_right, scanStacks] using (StackStep.pop (s := scanStacks xs (d :: ys) t o)
          (show scanCode step (.right c b) = _ from rfl))
      have hemit : StackStep (scanCode step) (.emit (step c b d).1 (step c b d).2) (scanStacks xs ys t o)
          (.left (step c b d).2) (scanStacks xs ys ((step c b d).1 :: t) o) := by
        simpa [write_tmp, scanStacks] using (StackStep.push (s := scanStacks xs ys t o)
          (show scanCode step (.emit (step c b d).1 (step c b d).2) = _ from rfl))
      simpa only [scan, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
        List.length_cons, Nat.mul_succ, Nat.add_assoc] using
          StackRuns.cons hleft (.cons hright (.cons hemit (ih _ _ _ (Nat.succ.inj hlen))))

private theorem scan_restore (step : Bool → Bool → Bool → Bool × Bool) (c : Bool)
    (t o : List Bool) :
    StackRuns (scanCode step) (2 * t.length + 1) (.restore c) (scanStacks [] [] t o)
      (.done c) (scanStacks [] [] [] (t.reverse ++ o)) := by
  induction t generalizing o with
  | nil =>
    have hpop : StackStep (scanCode step) (.restore c) (scanStacks [] [] [] o)
        (.done c) (scanStacks [] [] [] o) := by
      simpa [write_tmp, scanStacks] using (StackStep.pop (s := scanStacks [] [] [] o)
        (show scanCode step (.restore c) = _ from rfl))
    exact .cons hpop (.nil ..)
  | cons b t ih =>
    have hpop : StackStep (scanCode step) (.restore c) (scanStacks [] [] (b :: t) o)
        (.put c b) (scanStacks [] [] t o) := by
      simpa [write_tmp, scanStacks] using (StackStep.pop (s := scanStacks [] [] (b :: t) o)
        (show scanCode step (.restore c) = _ from rfl))
    have hpush : StackStep (scanCode step) (.put c b) (scanStacks [] [] t o)
        (.restore c) (scanStacks [] [] t (b :: o)) := by
      simpa [write_out, scanStacks] using (StackStep.push (s := scanStacks [] [] t o)
        (show scanCode step (.put c b) = _ from rfl))
    simpa only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
      List.length_cons, Nat.mul_succ, Nat.add_assoc] using StackRuns.cons hpop (.cons hpush (ih _))

/-- Both inputs are consumed. The output stack receives the little-endian
result. The scratch stack is empty and the final flag is retained. -/
theorem scanRuns (step : Bool → Bool → Bool → Bool × Bool) (c : Bool)
    (x y o : List Bool) (hlen : x.length = y.length) :
    StackRuns (scanCode step) (5 * x.length + 2) (.left c) (scanStacks x y [] o)
      (.done (scan step c x y).2) (scanStacks [] [] [] ((scan step c x y).1 ++ o)) := by
  have hf := scan_first step c x y [] o hlen
  simp only [List.append_nil] at hf
  have hr := scan_restore step (scan step c x y).2 (scan step c x y).1.reverse o
  simp only [List.reverse_reverse, List.length_reverse, length_scan step c x y hlen] at hr
  convert hf.trans hr using 1
  omega

end TapeWord

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeWordShiftValue
section
/-!
# Logical shifts on fixed-width bit tapes

A right shift drops the low bits and fills the high end with zeros. For a
left shift the tape is reversed before and after the same operation. The
number of zeros is capped at the width, so an overshift clears the tape.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.Shift

open BurstRAM

/-- Drop and fill in the orientation determined by the shift direction. -/
def result (left : Bool) (x : List Bool) (n : ℕ) : List Bool :=
  let z := if left then x.reverse else x
  let y := z.drop n ++ List.replicate (min n z.length) false
  if left then y.reverse else y

@[simp] theorem length_result (left : Bool) (x : List Bool) (n : ℕ) :
    (result left x n).length = x.length := by
  cases left <;> simp [result] <;> omega

private theorem value_drop {xs : List Bool} {n : ℕ} (hn : n ≤ xs.length) :
    value (xs.drop n) = value xs / 2 ^ n := by
  have hlen : (xs.take n).length = n := by simp [hn]
  have hlow : value (xs.take n) < 2 ^ n := by simpa only [hlen] using value_lt (xs.take n)
  have h := congrArg value (List.take_append_drop n xs)
  rw [value_append, hlen] at h
  rw [← h, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hlow, Nat.zero_add]

/-- The bit-string shift computes the RAM shift for every width and amount. -/
theorem result_wordBits {w : ℕ} (left : Bool) (x y : Word w) :
    result left (wordBits x) y.val =
      wordBits ((if left then PrivateRAM.BinaryOp.shiftLeft else .shiftRight).eval x y) := by
  apply eq_of_length_value
  · simp
  rw [value_wordBits]
  by_cases hn : y.val < w
  · have hlen : y.val ≤ (wordBits x).length := by simpa using hn.le
    cases left with
    | false =>
      have hsmall : x.val / 2 ^ y.val < 2 ^ w :=
        (Nat.div_le_self _ _).trans_lt x.isLt
      simp [result, value_append, value_drop hlen, value_wordBits, PrivateRAM.BinaryOp.eval,
        hn, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hsmall]
    | true =>
      have hpow : 2 ^ w = 2 ^ y.val * 2 ^ (w - y.val) := by
        rw [← pow_add, Nat.add_sub_of_le hn.le]
      simp [result, List.drop_reverse, value_append, value_take_mod, value_wordBits, hn.le,
        PrivateRAM.BinaryOp.eval, hn, Nat.shiftLeft_eq, Nat.mul_comm x.val, hpow,
        Nat.mul_mod_mul_left]
  · have hdrop : (wordBits x).length ≤ y.val := by simpa using Nat.le_of_not_gt hn
    have hrev : (wordBits x).reverse.length ≤ y.val := by simpa using hdrop
    cases left <;> simp [result, List.drop_of_length_le hdrop, List.drop_of_length_le hrev,
      PrivateRAM.BinaryOp.eval, hn]

end TapeWord.Shift

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeWordSimple
section
/-!
# Arithmetic and logical RAM opcodes in the finite scan control

Addition and subtraction discard the final overflow bit. Parallel Boolean
operations use a dummy flag. The same subtraction run retains the unsigned
comparison result in its final state.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord

open RAMTape BurstRAM BurstRAM.PrivateRAM

/-- RAM operations computable by scanning pairs of corresponding bits with a single Boolean
carry or borrow. -/
inductive ScanOp where
  | add | sub | bitAnd | bitOr | bitXor
  deriving DecidableEq

/-- Identify the bit-scan operation with the corresponding binary RAM opcode. -/
def ScanOp.opcode : ScanOp → BinaryOp
  | .add => .add
  | .sub => .sub
  | .bitAnd => .bitAnd
  | .bitOr => .bitOr
  | .bitXor => .bitXor

/-- Compute one output bit and the next carry or borrow. Bitwise logical operations compute the
output without a carry. -/
def ScanOp.step : ScanOp → Bool → Bool → Bool → Bool × Bool
  | .add => addBit
  | .sub => subBit
  | .bitAnd => fun _ a b => (a && b, false)
  | .bitOr => fun _ a b => (a || b, false)
  | .bitXor => fun _ a b => (a ^^ b, false)

private theorem addScan_wordBits {w : ℕ} (a b : Word w) :
    (addScan false (wordBits a) (wordBits b)).1 = wordBits (a + b) := by
  have hlen : (wordBits a).length = (wordBits b).length := by simp
  have hr := length_addScan (c := false) hlen
  simp only [length_wordBits] at hr
  have hv := addScan_spec (c := false) hlen
  simp only [length_wordBits, value_wordBits, Bool.toNat_false, Nat.add_zero] at hv
  have hlo := value_lt (addScan false (wordBits a) (wordBits b)).1
  rw [hr] at hlo
  apply eq_of_length_value (by simpa using hr)
  rw [value_wordBits, Fin.val_add, ← hv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]

private theorem subScan_wordBits {w : ℕ} (a b : Word w) :
    (subScan false (wordBits a) (wordBits b)).1 = wordBits (a - b) := by
  have hlen : (wordBits a).length = (wordBits b).length := by simp
  have hr := length_subScan (c := false) hlen
  simp only [length_wordBits] at hr
  have hv := subScan_spec (c := false) hlen
  simp only [length_wordBits, value_wordBits, Bool.toNat_false, Nat.add_zero] at hv
  have hlo := value_lt (subScan false (wordBits a) (wordBits b)).1
  rw [hr] at hlo
  apply eq_of_length_value (by simpa using hr)
  rw [value_wordBits, Fin.val_sub]
  have hb := b.isLt
  cases h : (subScan false (wordBits a) (wordBits b)).2
  · simp only [h, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at hv
    have he : 2^w - b.val + a.val = value (subScan false (wordBits a) (wordBits b)).1 + 2^w := by omega
    rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt hlo]
  · simp only [h, Bool.toNat_true, Nat.mul_one] at hv
    have he : 2^w - b.val + a.val = value (subScan false (wordBits a) (wordBits b)).1 := by omega
    rw [he, Nat.mod_eq_of_lt hlo]

private theorem logic_wordBits {w : ℕ} (op : Bool → Bool → Bool) (hzero : op false false = false)
    (a b : Word w) : (logicScan op (wordBits a) (wordBits b)).1 =
      wordBits (Fin.ofNat (2^w) (Nat.bitwise op a.val b.val)) := by
  have hlen : (wordBits a).length = (wordBits b).length := by simp
  have hr := length_scan (fun _ x y => (op x y, false)) false _ _ hlen
  have hs := logicScan_spec hzero hlen
  have hlo := value_lt (logicScan op (wordBits a) (wordBits b)).1
  change (logicScan op (wordBits a) (wordBits b)).1.length = _ at hr
  rw [hr, length_wordBits] at hlo
  simp only [value_wordBits] at hs
  apply eq_of_length_value (by simpa using hr)
  rw [value_wordBits, Fin.val_ofNat, ← hs, Nat.mod_eq_of_lt hlo]

theorem ScanOp.result_wordBits {w : ℕ} (op : ScanOp) (a b : Word w) :
    (scan op.step false (wordBits a) (wordBits b)).1 = wordBits (op.opcode.eval a b) := by
  cases op with
  | add => exact addScan_wordBits ..
  | sub => exact subScan_wordBits ..
  | bitAnd => exact logic_wordBits (· && ·) rfl a b
  | bitOr => exact logic_wordBits (· || ·) rfl a b
  | bitXor => exact logic_wordBits (· ^^ ·) rfl a b

/-- Literal bit-stack executions of all five linear-time binary opcodes. -/
theorem ScanOp.word_run {w : ℕ} (op : ScanOp) (a b : Word w) :
    StackRuns (scanCode op.step) (5 * w + 2) (.left false) (scanStacks (wordBits a) (wordBits b) [] [])
      (.done (scan op.step false (wordBits a) (wordBits b)).2)
      (scanStacks [] [] [] (wordBits (op.opcode.eval a b))) := by
  simpa only [length_wordBits, op.result_wordBits, List.append_nil] using
    scanRuns op.step false (wordBits a) (wordBits b) [] (by simp)

/-- Unsigned comparison of the operands can branch directly on the final
borrow of the subtraction scan. -/
theorem subScan_borrow {c : Bool} {x y : List Bool} (hlen : x.length = y.length) :
    (subScan c x y).2 = true ↔ value x < value y + c.toNat := by
  have hv := subScan_spec (c := c) hlen
  have hz := value_lt (subScan c x y).1
  rw [length_subScan hlen] at hz
  cases h : (subScan c x y).2 <;> simp only [h, Bool.toNat_false, Bool.toNat_true, Nat.mul_zero,
    Nat.mul_one, Nat.add_zero] at hv <;> simp <;> omega

end TapeWord

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeWordOperands
section
/-!
# Loading register, public-word and fixed-literal operands

A finite-state scan copies one bit per source cell, restoring the original
word and overwriting the destination. Its finite output transition may copy
the input bits unchanged, or ignore them and emit the low bits of a fixed
literal. In the latter case the source supplies only the word width.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.Operand

open RAMTape BurstRAM

/-- Control for clearing the destination, scanning a source word with a finite bit
transformation, and restoring the source. -/
inductive State (A : Type*)
  | clear (a : A) | read (a : A) | save (b out : Bool) (a : A) | emit (out : Bool) (a : A)
  | restore (a : A) | takeOut (b : Bool) (a : A) | putSrc (b out : Bool) (a : A)
  | putOut (out : Bool) (a : A) | done (a : A) | reject
  deriving DecidableEq, Fintype

variable {A : Type*}

/-- Load an operand word using the given bit transition, overwrite the destination and restore
the source in its original order. -/
def code (step : A → Bool → Bool × A) : StackCode ScanPort (State A)
  | .clear a => .pop .out fun b => b.elim (.read a) fun _ => .clear a
  | .read a => .pop .left fun b => b.elim (.restore a) fun x => .save x (step a x).1 (step a x).2
  | .save b out a => .push .right b (.emit out a)
  | .emit out a => .push .tmp out (.read a)
  | .restore a => .pop .right fun b => b.elim (.done a) fun x => .takeOut x a
  | .takeOut b a => .pop .tmp fun d => d.elim .reject fun x => .putSrc b x a
  | .putSrc b out a => .push .left b (.putOut out a)
  | .putOut out a => .push .out out (.restore a)
  | .done _ => .halt true
  | .reject => .halt false

/-- Output bit list and final finite state obtained by applying the operand transformation once
per input bit. -/
def emitted (step : A → Bool → Bool × A) : A → List Bool → List Bool × A
  | a, [] => ([], a)
  | a, b :: xs =>
    let (out, next) := step a b
    let (rest, final) := emitted step next xs
    (out :: rest, final)

private theorem emitted_length (step : A → Bool → Bool × A) (a : A) (xs : List Bool) :
    (emitted step a xs).1.length = xs.length := by
  induction xs generalizing a with
  | nil => rfl
  | cons _ _ ih => simp [emitted, ih]

private theorem update_stacks (x s t o word : List Bool) (k : ScanPort) :
    Function.update (scanStacks x s t o) k word = match k with
      | .left => scanStacks word s t o
      | .right => scanStacks x word t o
      | .tmp => scanStacks x s word o
      | .out => scanStacks x s t word := by
  funext j; cases k <;> cases j <;> simp [scanStacks]

local macro "operand_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_)
  <;> simp only [scanStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
    Option.elim_some, Option.elim_none, update_stacks])

private theorem clear_run (step : A → Bool → Bool × A) (a : A) (x s t o : List Bool) :
    StackRuns (code step) (o.length + 1) (.clear a) (scanStacks x s t o) (.read a) (scanStacks x s t []) := by
  induction o with
  | nil => operand_step; exact .nil ..
  | cons b o ih => operand_step; exact ih

private theorem read_run (step : A → Bool → Bool × A) (a : A) (x s t o : List Bool) :
    StackRuns (code step) (3 * x.length + 1) (.read a) (scanStacks x s t o)
      (.restore (emitted step a x).2) (scanStacks [] (x.reverse ++ s) ((emitted step a x).1.reverse ++ t) o) := by
  induction x generalizing a s t with
  | nil => operand_step; exact .nil ..
  | cons b x ih =>
    simp only [List.length_cons, Nat.mul_succ, emitted, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    operand_step
    operand_step
    operand_step
    exact ih _ _ _

private theorem restore_run (step : A → Bool → Bool × A) (a : A) (x s t o : List Bool)
    (hlen : s.length = t.length) :
    StackRuns (code step) (4 * s.length + 1) (.restore a) (scanStacks x s t o)
      (.done a) (scanStacks (s.reverse ++ x) [] [] (t.reverse ++ o)) := by
  induction s generalizing x t o with
  | nil =>
    have ht : t = [] := List.length_eq_zero_iff.mp hlen.symm
    subst t
    operand_step
    exact .nil ..
  | cons b s ih =>
    cases t with
    | nil => simp at hlen
    | cons d t =>
      simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      operand_step
      operand_step
      operand_step
      operand_step
      exact ih _ _ _ (Nat.succ.inj hlen)

/-- The source is preserved, the destination is overwritten, and both
scratch stacks are empty on return. -/
theorem run (step : A → Bool → Bool × A) (a : A) (x old : List Bool) :
    StackRuns (code step) (old.length + 7 * x.length + 3) (.clear a) (scanStacks x [] [] old)
      (.done (emitted step a x).2) (scanStacks x [] [] (emitted step a x).1) := by
  have hc := clear_run step a x [] [] old
  have hr := read_run step a x [] [] []
  simp only [List.append_nil] at hr
  have hs := restore_run step (emitted step a x).2 [] x.reverse (emitted step a x).1.reverse []
    (by simp [emitted_length])
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at hs
  convert (hc.trans hr).trans hs using 1
  omega

/-- Load any saved word from a register, the persistent input, or public data. -/
def copyBit (_ : Unit) (b : Bool) : Bool × Unit := (b, ())

private theorem emitted_copy (x : List Bool) : emitted copyBit () x = (x, ()) := by
  induction x <;> simp [emitted, copyBit, *]

theorem copy_run (x old : List Bool) :
    StackRuns (code copyBit) (old.length + 7 * x.length + 3) (.clear ()) (scanStacks x [] [] old)
      (.done ()) (scanStacks x [] [] x) := by simpa [emitted_copy] using run copyBit () x old

/-- A fixed literal is compiled into a finite family of control states for
its successively halved values. Word width affects only the input stack. -/
def literalBit (k : ℕ) (a : Fin (k + 1)) (_ : Bool) : Bool × Fin (k + 1) :=
  (decide (a.val % 2 = 1), ⟨a.val / 2, (Nat.div_le_self _ _).trans_lt a.isLt⟩)

private theorem emitted_literal (k : ℕ) (a : Fin (k + 1)) (x : List Bool) :
    value (emitted (literalBit k) a x).1 + 2^x.length * (emitted (literalBit k) a x).2.val = a.val := by
  induction x generalizing a with
  | nil => simp [emitted, value]
  | cons b x ih =>
    have h := ih (literalBit k a b).2
    have hl : (literalBit k a b).1.toNat = a.val % 2 := by
      by_cases hz : a.val % 2 = 1 <;> simp [literalBit, hz]
      omega
    simp only [emitted, value, hl, List.length_cons, pow_succ, Nat.mul_right_comm _ 2 _]
    change _ + _ = a.val / 2 at h
    omega

/-- Load a width-dependent residue of a fixed constant. -/
theorem literal_run {w : ℕ} (k : ℕ) (widthTemplate : Word w) (old : List Bool) :
    ∃ final : Fin (k + 1), StackRuns (code (literalBit k)) (old.length + 7*w + 3)
      (.clear (Fin.last k)) (scanStacks (wordBits widthTemplate) [] [] old) (.done final)
      (scanStacks (wordBits widthTemplate) [] [] (wordBits (Fin.ofNat (2^w) k))) := by
  let x := wordBits widthTemplate
  let a := Fin.last k
  let z := emitted (literalBit k) a x
  have hx : x.length = w := length_wordBits _
  have hz : z.1.length = w := (emitted_length _ _ _).trans hx
  have hv := emitted_literal k a x
  change value z.1 + 2^x.length * z.2.val = k at hv
  have hlo := value_lt z.1
  rw [hz] at hlo
  have he : z.1 = wordBits (Fin.ofNat (2^w) k) := by
    apply eq_of_length_value (by simpa using hz)
    have hm := congrArg (fun n => n % 2^w) hv
    simpa only [value_wordBits, Fin.val_ofNat, hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo] using hm
  refine ⟨z.2, ?_⟩
  have hr := run (literalBit k) a x old
  change StackRuns _ _ (State.clear a) (scanStacks x [] [] old) (State.done z.2) (scanStacks x [] [] z.1) at hr
  simpa only [hx, he] using hr

end TapeWord.Operand

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeDivisionCore
section
/-!
# Fixed stack control for restoring division

The control reverses the dividend to expose its most significant bit, tests
the divisor for zero, and initializes a zero remainder of the same width. A
forward scan saves the divisor, candidate bits and trial difference on three
scratch stacks. The restore scan puts the divisor back and uses the final
borrow to choose the new remainder.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.DivisionStack

open RAMTape

/-- Ports for the dividend, its reversed feed, divisor, quotient, remainder, and three
trial-subtraction stacks. -/
inductive Port where
  | input | feed | divisor | remainder | quotient | saved | original | difference
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Control of restoring division, including dividend reversal, zero-divisor handling, trial
subtraction, and quotient-bit emission. -/
inductive State where
  | reverseInput | saveInput (b : Bool)
  | init (nonzero : Bool) | saveInit (d nonzero : Bool) | initZero (nonzero : Bool)
  | restoreInit (nonzero : Bool) | putInit (d nonzero : Bool)
  | clearRemainder | zeroLoop | zeroQuot (b : Bool) | zeroRem (b : Bool)
  | outer
  | forward (borrow prev : Bool) | readR (borrow prev d : Bool)
  | saveD (d orig result borrow prev : Bool) | saveOrig (orig result borrow prev : Bool)
  | saveDiff (result borrow prev : Bool)
  | restore (borrow : Bool) | putD (d borrow : Bool)
  | readOrig (borrow : Bool) | readDiff (orig borrow : Bool)
  | putR (b borrow : Bool) | digit (borrow : Bool)
  | done | reject
  deriving DecidableEq, Fintype

/-- Perform binary restoring division from the most significant dividend bit. For a zero
divisor emit a zero quotient and return the dividend as the remainder. -/
def code : StackCode Port State
  | .reverseInput => .pop .input (fun | none => .init false | some b => .saveInput b)
  | .saveInput b => .push .feed b .reverseInput
  | .init nonzero => .pop .divisor
      (fun | none => .restoreInit nonzero | some d => .saveInit d (nonzero || d))
  | .saveInit d nonzero => .push .saved d (.initZero nonzero)
  | .initZero nonzero => .push .remainder false (.init nonzero)
  | .restoreInit nonzero => .pop .saved
      (fun | none => if nonzero then .outer else .clearRemainder | some d => .putInit d nonzero)
  | .putInit d nonzero => .push .divisor d (.restoreInit nonzero)
  | .clearRemainder => .pop .remainder (fun | none => .zeroLoop | some _ => .clearRemainder)
  | .zeroLoop => .pop .feed (fun | none => .done | some b => .zeroQuot b)
  | .zeroQuot b => .push .quotient false (.zeroRem b)
  | .zeroRem b => .push .remainder b .zeroLoop
  | .outer => .pop .feed (fun | none => .done | some b => .forward false b)
  | .forward borrow prev => .pop .divisor
      (fun | none => .restore (subBit borrow prev false).2 | some d => .readR borrow prev d)
  | .readR borrow prev d => .pop .remainder (fun
      | none => .reject
      | some r =>
        let t := subBit borrow prev d
        .saveD d prev t.1 t.2 r)
  | .saveD d orig result borrow prev => .push .saved d (.saveOrig orig result borrow prev)
  | .saveOrig orig result borrow prev => .push .original orig (.saveDiff result borrow prev)
  | .saveDiff result borrow prev => .push .difference result (.forward borrow prev)
  | .restore borrow => .pop .saved (fun | none => .digit borrow | some d => .putD d borrow)
  | .putD d borrow => .push .divisor d (.readOrig borrow)
  | .readOrig borrow => .pop .original (fun | none => .reject | some b => .readDiff b borrow)
  | .readDiff orig borrow => .pop .difference (fun
      | none => .reject
      | some diff => .putR (if borrow then orig else diff) borrow)
  | .putR b borrow => .push .remainder b (.restore borrow)
  | .digit borrow => .push .quotient (!borrow) .outer
  | .done => .halt true
  | .reject => .halt false

/-- Bit stacks for restoring division, including the trial remainder and difference used to
resolve each quotient digit. -/
structure Data where
  /-- Dividend bits before reversal into most-significant-first order. -/
  input : List Bool
  /-- Remaining dividend bits in the order in which division consumes them. -/
  feed : List Bool
  /-- Divisor word restored after every trial subtraction. -/
  divisor : List Bool
  /-- Current partial remainder of the division. -/
  remainder : List Bool
  /-- Quotient digits accumulated as the dividend bits are consumed. -/
  quotient : List Bool
  /-- Divisor bits held temporarily during initialization or trial subtraction. -/
  saved : List Bool
  /-- Candidate remainder bits saved before subtraction for the borrow case. -/
  original : List Bool
  /-- Trial-difference bits saved for the case in which subtraction succeeds. -/
  difference : List Bool

/-- Read the division bank by its stack port. -/
def Data.stacks (s : Data) : Stacks Port
  | .input => s.input
  | .feed => s.feed
  | .divisor => s.divisor
  | .remainder => s.remainder
  | .quotient => s.quotient
  | .saved => s.saved
  | .original => s.original
  | .difference => s.difference

/-- Replace one of the eight division stacks. -/
def Data.set (s : Data) : Port → List Bool → Data
  | .input, x => {s with input := x}
  | .feed, x => {s with feed := x}
  | .divisor, x => {s with divisor := x}
  | .remainder, x => {s with remainder := x}
  | .quotient, x => {s with quotient := x}
  | .saved, x => {s with saved := x}
  | .original, x => {s with original := x}
  | .difference, x => {s with difference := x}

theorem Data.set_stacks (s : Data) (i : Port) (xs : List Bool) :
    (s.set i xs).stacks = Function.update s.stacks i xs := by
  funext j
  cases i <;> cases j <;> rfl

/-- One deterministic transition, written using concrete record projections
to simplify the verified word-level macros. -/
def tick (q : State) (s : Data) : Option (State × Data) :=
  match code q with
  | .pop k f => some (f (s.stacks k).head?, s.set k (s.stacks k).tail)
  | .push k b next => some (next, s.set k (b :: s.stacks k))
  | .goto next => some (next, s)
  | .choose _ _ | .halt _ => none

/-- An execution of the division control between two states and banks in exactly the given
number of stack steps. -/
abbrev Run (n : ℕ) (q : State) (s : Data) (q' : State) (t : Data) :=
  StackRuns code n q s.stacks q' t.stacks

theorem stepOfTick {q q' : State} {s t : Data} (h : tick q s = some (q', t)) :
    StackStep code q s.stacks q' t.stacks := by
  unfold tick at h
  cases hc : code q with
  | push k b next =>
    rw [hc] at h
    cases h
    rw [Data.set_stacks]
    exact .push hc
  | pop k f =>
    rw [hc] at h
    cases h
    rw [Data.set_stacks]
    exact .pop hc
  | goto next => rw [hc] at h; cases h; exact .goto hc
  | choose | halt => simp [hc] at h

theorem prepend {q q' t : State} {s s' u : Data} {n : ℕ}
    (h : tick q s = some (q', s')) (tail : Run n q' s' t u) : Run (n + 1) q s t u :=
  .cons (stepOfTick h) tail

end TapeWord.DivisionStack

end VPVNP
end Computability
end OAI
end
