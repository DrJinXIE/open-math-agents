-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.VPVNP.RAMRecordBlocks
import OAI.Fused.B0006
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import OAI.Fused.B0005x0

-- SOURCE OAI.Computability.VPVNP.RAMWordBounds
section
/-!
# Word bounds for burst RAM records

The address of a probe is already a word. Its starting cost and ordinal are
bounded by the total cost of the calls, including the one unit charged per
call. Initialization at site `a` uses `a` for both address and timestamp.
These bounds hold throughout every permutation of the padded input blocks.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open RAMMemory

variable {w : ℕ}

/-- All three natural-valued fields of an occupied record fit in words. -/
def RecordFitsWord (r : Record (Word w)) : Prop :=
  r.address < 2 ^ w ∧ r.startCost < 2 ^ w ∧ r.ordinal < 2 ^ w

theorem eventRecords_bounds {start j : ℕ} {es : List (Event w)} {r : Record (Word w)}
    (hr : r ∈ eventRecords start j es) :
    r.address < 2 ^ w ∧ r.ordinal < j + countProbes es := by
  induction es generalizing j with
  | nil => simp [eventRecords] at hr
  | cons e es ih =>
    cases e with
    | tick | choice => exact ih hr
    | read a v | write a v =>
      rcases List.mem_cons.mp hr with rfl | ht
      · exact ⟨a.isLt, by change j < j + (1 + countProbes es); omega⟩
      · simpa only [countProbes, Nat.add_assoc] using ih ht

/-- The start and ordinal of a chronological probe are jointly bounded by the
ending cost. This estimate holds even for the final call at the budget cap. -/
theorem probeRecords_bounds {start : ℕ} {rs : List (Report w)} {r : Record (Word w)}
    (hr : r ∈ probeRecords start rs) :
    r.address < 2 ^ w ∧ r.startCost + r.ordinal < start + RAMBuckets.cost Report.probes rs := by
  induction rs generalizing start with
  | nil => simp [probeRecords] at hr
  | cons s rs ih =>
    rcases List.mem_append.mp hr with hs | ht
    · obtain ⟨ha, hj⟩ := eventRecords_bounds hs
      have he := (mem_eventRecords hs).2.1
      refine ⟨ha, ?_⟩
      simp only [RAMBuckets.cost, Report.probes, he]
      omega
    · simpa only [RAMBuckets.cost, Nat.add_assoc] using ih ht

theorem probeRecords_fitsWord {start : ℕ} {rs : List (Report w)} {r : Record (Word w)}
    (hcost : start + RAMBuckets.cost Report.probes rs ≤ 2 ^ w)
    (hr : r ∈ probeRecords start rs) : RecordFitsWord r := by
  obtain ⟨ha, ht⟩ := probeRecords_bounds hr
  exact ⟨ha, by omega, by omega⟩

theorem initialRecords_fitsWord (header : ℕ → Word w) {S : ℕ} {r : Record (Word w)}
    (hS : S ≤ 2 ^ w) (hr : r ∈ initialRecords S header) : RecordFitsWord r := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
  have h := (List.mem_range.mp ha).trans_le hS
  exact ⟨h, h, Nat.two_pow_pos w⟩

theorem canonicalRecordBlocks_fitsWord (header : ℕ → Word w) {S H : ℕ} {rs : List (Report w)}
    {r : Record (Word w)} (hH : 0 < H) (hcap : RAMBuckets.cost Report.probes rs ≤ S * H)
    (hword : S * H < 2 ^ w) (hr : some r ∈ (canonicalRecordBlocks header S H rs).flatten) :
    RecordFitsWord r := by
  have hp := canonicalRecordBlocks_perm header hcap
  have hm := hp.mem_iff.mpr (List.mem_filterMap.mpr ⟨_, hr, rfl⟩)
  rcases List.mem_append.mp hm with hi | ht
  · exact initialRecords_fitsWord header ((Nat.le_mul_of_pos_right S hH).trans hword.le) hi
  · exact probeRecords_fitsWord (by simpa only [Nat.zero_add] using hcap.trans hword.le) ht

/-- Every occupied slot still fits in words after any sorting-network permutation. -/
theorem perm_canonicalRecordBlocks_fitsWord (header : ℕ → Word w) {S H : ℕ}
    {rs : List (Report w)} {out : List (Option (Record (Word w)))} {r : Record (Word w)}
    (hH : 0 < H) (hcap : RAMBuckets.cost Report.probes rs ≤ S * H) (hword : S * H < 2 ^ w)
    (hp : (canonicalRecordBlocks header S H rs).flatten.Perm out) (hr : some r ∈ out) :
    RecordFitsWord r :=
  canonicalRecordBlocks_fitsWord header hH hcap hword (hp.mem_iff.mpr hr)

end BurstRAM

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMSerialization
section
/-!
# Binary messages of the RAM transcript

Lemma 10.1 sends an eight-word successor message and a block of `4H`
five-word records at each cross-site sorting layer. Each word occupies exactly
`w` bits in little-endian order. The parsers below decode fixed-size fields and
check the input against the canonical encoding. This rejects unknown tags,
nonzero padding, and nonzero state fields for halted calls.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSerialization

open BurstRAM RAMMemory

/-- Least significant bit first. -/
def wordBits (w : ℕ) : Word w ≃ (Fin w → Bool) :=
  finFunctionFinEquiv.symm.trans ((Equiv.refl _).arrowCongr finTwoEquiv)

/-- Concatenate `k` fixed-width words in their given order. -/
def arrayBits (k w : ℕ) : (Fin k → Word w) ≃ (Fin (k * w) → Bool) :=
  (((Equiv.refl _).arrowCongr (wordBits w)).trans (Equiv.curry _ _ _).symm).trans
    (finProdFinEquiv.arrowCongr (Equiv.refl _))

variable {w k : ℕ}

theorem arrayBits_at (a : Fin k → Word w) (i : Fin k) (j : Fin w) :
    arrayBits k w a (finProdFinEquiv (i, j)) = wordBits w (a i) j := by
  simp [arrayBits, Equiv.curry]

theorem wordBits_zero (j : Fin w) : wordBits w 0 j = false := by
  change (finFunctionFinEquiv.symm (0 : Word w) j == 1) = false
  have hz : finFunctionFinEquiv.symm (0 : Word w) j = 0 := by
    apply Fin.ext
    simp [finFunctionFinEquiv_symm_apply_val]
  simp [hz]

/-- Natural-valued records from the trace, with their word range enforced
for all three counter/address fields. -/
structure WordRecord (w : ℕ) where
  /-- Whether this serialized record describes initialization, an external read, or an external
  write. -/
  kind : Kind
  /-- External word address of the recorded initialization or probe. -/
  address : Word w
  /-- Word initialized, returned by a read, or supplied to a write. -/
  value : Word w
  /-- Word-sized start-cost field used with the ordinal to order probes from the same address. -/
  startCost : Word w
  /-- Word-sized ordinal giving a probe’s position among the external accesses in its call. -/
  ordinal : Word w
  deriving DecidableEq

/-- Widen the address, start cost, and ordinal to natural numbers to obtain the memory record
used by the ordering and read checks. -/
def WordRecord.record (r : WordRecord w) : Record (Word w) :=
  ⟨r.kind, r.address.val, r.value, r.startCost.val, r.ordinal.val⟩

/-- Convert a memory record to word fields using bounds on its address, start cost, and
ordinal. -/
def WordRecord.ofRecord (r : Record (Word w))
    (h : RecordFitsWord r) : WordRecord w :=
  ⟨r.kind, ⟨r.address, h.1⟩, r.value, ⟨r.startCost, h.2.1⟩, ⟨r.ordinal, h.2.2⟩⟩

@[simp] theorem WordRecord.ofRecord_record (r : Record (Word w)) (h) :
    (WordRecord.ofRecord r h).record = r := rfl

theorem WordRecord.record_injective : Function.Injective (WordRecord.record (w := w)) := by
  rintro ⟨_, ⟨_, _⟩, _, ⟨_, _⟩, ⟨_, _⟩⟩ ⟨_, ⟨_, _⟩, _, ⟨_, _⟩, ⟨_, _⟩⟩ h
  cases h
  rfl

/-- A fixed-length word format with a left inverse. On arbitrary bit strings the
public decoder checks that re-encoding reproduces every bit. -/
structure Format (w k : ℕ) (α : Type*) where
  /-- The fixed array of width-w words that canonically represents a message. -/
  words : α → Fin k → Word w
  /-- Recover a candidate message from a fixed word array, with exact recovery on arrays
  produced by the encoder. -/
  parse : (Fin k → Word w) → α
  parse_words : ∀ a, parse (words a) = a

variable {α : Type*}

/-- Concatenate the message’s word fields in order, with each field written least significant
bit first. -/
def Format.encode (f : Format w k α) (a : α) : Fin (k * w) → Bool := arrayBits k w (f.words a)

/-- Parse the input bits as a word array and accept the resulting message exactly when
re-encoding it reproduces the input. -/
def Format.decode (f : Format w k α) (b : Fin (k * w) → Bool) : Option α :=
  let x := f.parse ((arrayBits k w).symm b)
  if f.encode x = b then some x else none

theorem Format.decode_iff (f : Format w k α) (b : Fin (k * w) → Bool) (x : α) :
    f.decode b = some x ↔ b = f.encode x := by
  constructor
  · simp only [Format.decode]
    split
    · rename_i h
      intro he
      cases he
      exact h.symm
    · simp
  · rintro rfl
    simp [Format.decode, Format.encode, f.parse_words]

theorem Format.encode_injective (f : Format w k α) : Function.Injective f.encode := by
  intro x y h
  exact Option.some.inj (((f.decode_iff _ x).2 rfl).symm.trans ((f.decode_iff _ y).2 h))

/-- The valid binary patterns are in bijection with the typed messages. -/
def Format.canonicalEquiv (f : Format w k α) : α ≃ {b // (f.decode b).isSome} where
  toFun a := ⟨f.encode a, by rw [(f.decode_iff _ a).2 rfl]; rfl⟩
  invFun b := (f.decode b.val).get b.property
  left_inv a := by
    apply Option.some.inj
    exact (Option.some_get _).trans ((f.decode_iff _ a).2 rfl)
  right_inv b := Subtype.ext ((f.decode_iff _ _).mp (Option.some_get _).symm).symm

private def kindTag : Kind → Fin 4
  | .init => 1
  | .read => 2
  | .write => 3

private def tagWord (hw : 2 ≤ w) (tag : Fin 4) : Word w :=
  ⟨tag.val, tag.isLt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hw)⟩

/-- `(kind, address, value, start cost, ordinal)`. The all-zero tuple alone
encodes the empty record. The other tags are 1 for init, 2 for read, 3 for write. -/
def recordFormat (hw : 2 ≤ w) : Format w 5 (Option (WordRecord w)) where
  words
    | none => fun _ ↦ 0
    | some r => ![tagWord hw (kindTag r.kind), r.address, r.value, r.startCost, r.ordinal]
  parse a :=
    let mk := fun k ↦ some (WordRecord.mk k (a 1) (a 2) (a 3) (a 4))
    match (a 0).val with
    | 1 => mk .init
    | 2 => mk .read
    | 3 => mk .write
    | _ => none
  parse_words := by
    rintro (_ | ⟨k, a, v, c, j⟩)
    · rfl
    · cases k <;> rfl

theorem recordFormat_empty (hw : 2 ≤ w) : (recordFormat hw).encode none = fun _ ↦ false := by
  funext i
  obtain ⟨⟨j, t⟩, rfl⟩ := finProdFinEquiv.surjective i
  exact (arrayBits_at _ j t).trans (wordBits_zero t)

/-- Consecutive copies of the same format. Each record occupies its own
complete five-word interval in a sorting block. -/
def Format.replicate (f : Format w k α) (m : ℕ) : Format w (m * k) (Fin m → α) where
  words a i :=
    let p := finProdFinEquiv.symm i
    f.words (a p.1) p.2
  parse a i := f.parse (fun j ↦ a (finProdFinEquiv (i, j)))
  parse_words a := by
    funext i
    simp [f.parse_words]

/-- Format for a sorting block of 4H slots, each occupying five words and holding either a word
record or canonical padding. -/
def blockFormat (H : ℕ) (hw : 2 ≤ w) : Format w (4 * H * 5) (Fin (4 * H) → Option (WordRecord w)) :=
  (recordFormat hw).replicate (4 * H)

theorem block_decode_iff (H : ℕ) (hw : 2 ≤ w) (b : Fin (RAMLayout.blockBits H w) → Bool)
    (r : Fin (4 * H) → Option (WordRecord w)) :
    (blockFormat H hw).decode b = some r ↔ b = (blockFormat H hw).encode r :=
  Format.decode_iff ..

/-- Narrow a padded slot once its three natural-valued fields have been
checked against the word width. -/
def narrowSlot (r : Option (Record (Word w))) (h : ∀ t ∈ r, RecordFitsWord t) :
    Option (WordRecord w) :=
  match r with
  | none => none
  | some t => some (WordRecord.ofRecord t (h t rfl))

@[simp] theorem widen_narrowSlot (r : Option (Record (Word w))) (h) :
    (narrowSlot r h).map WordRecord.record = r := by cases r <;> rfl

private theorem widenSlot_injective :
    Function.Injective (Option.map (WordRecord.record (w := w))) := by
  intro x y h
  cases x <;> cases y <;> simp_all [WordRecord.record_injective.eq_iff]

/-- Decoding a block produces the same padded-record type that the network sorts. -/
def decodeBlock (H : ℕ) (hw : 2 ≤ w) (b : Fin (RAMLayout.blockBits H w) → Bool) :
    Option (Fin (4 * H) → Option (Record (Word w))) :=
  ((blockFormat H hw).decode b).map fun a i ↦ (a i).map WordRecord.record

/-- Every representable sorting block has just one accepted bit pattern. -/
theorem decodeBlock_iff (H : ℕ) (hw : 2 ≤ w) (r : Fin (4 * H) → Option (Record (Word w)))
    (hr : ∀ i t, t ∈ r i → RecordFitsWord t) (b : Fin (RAMLayout.blockBits H w) → Bool) :
    decodeBlock H hw b = some r ↔
      b = (blockFormat H hw).encode (fun i ↦ narrowSlot (r i) (hr i)) := by
  rw [decodeBlock, Option.map_eq_some_iff]
  constructor
  · rintro ⟨a, ha, h⟩
    have he : a = fun i ↦ narrowSlot (r i) (hr i) := by
      funext i
      apply widenSlot_injective
      exact (congrFun h i).trans (widen_narrowSlot _ _).symm
    rw [← he]
    exact (block_decode_iff H hw _ _).mp ha
  · intro h
    exact ⟨_, (block_decode_iff H hw _ _).mpr h, funext fun i ↦ widen_narrowSlot _ _⟩

/-- In a capped run the representability condition follows from membership
in the padded input array. It therefore holds in every permuted intermediate
sorting array. -/
theorem permuted_block_encoding {S H : ℕ} (hw : 2 ≤ w) (header : ℕ → Word w)
    {rs : List (Report w)} {out : List (Option (Record (Word w)))}
    (hH : 0 < H) (hc : RAMBuckets.cost Report.probes rs ≤ S * H) (hword : S * H < 2 ^ w)
    (hp : (canonicalRecordBlocks header S H rs).flatten.Perm out)
    (r : Fin (4 * H) → Option (Record (Word w))) (hm : ∀ i, r i ∈ out) :
    ∃! b, decodeBlock H hw b = some r := by
  have hr (i : Fin (4 * H)) (t : Record (Word w)) (ht : t ∈ r i) : RecordFitsWord t :=
    perm_canonicalRecordBlocks_fitsWord header hH hc hword hp (ht ▸ hm i)
  exact ⟨_, (decodeBlock_iff H hw r hr _).2 rfl, fun _ h ↦ (decodeBlock_iff H hw r hr _).1 h⟩

/-- The paper sets `w = (r+10)^4`, where `r = B ⌈log₂ n⌉`. A polynomial
site/call budget gives `d+e = log₂ (SH) ≤ K(r+1)` for some fixed `K`.
Already at `r+1 ≥ K`, all four tags and the final cost `SH` fit. -/
theorem word_capacity (r d e K : ℕ) (hsize : d + e ≤ K * (r + 1)) (hr : K ≤ r + 1) :
    2 ≤ (r + 10) ^ 4 ∧ 2 ^ d * 2 ^ e < 2 ^ ((r + 10) ^ 4) := by
  have hpow : 2 ≤ (r + 10) ^ 4 := by
    calc
      2 ≤ 10 ^ 4 := by decide
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  refine ⟨hpow, ?_⟩
  rw [← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  have hquad := hsize.trans (Nat.mul_le_mul_right (r + 1) hr)
  calc
    d + e ≤ (r + 1) ^ 2 := by simpa [pow_two] using hquad
    _ < (r + 10) ^ 2 := Nat.pow_lt_pow_left (by omega) (by decide)
    _ ≤ (r + 10) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)

/-- The status distinguishes a running state word from an accepted halt.
The actual cumulative cost may equal the global cap. -/
structure Successor (w cap : ℕ) where
  /-- Persistent word passed to a running successor, or the empty option for an accepted halt. -/
  state : Option (Word w)
  /-- Cumulative cost transmitted across the site boundary, bounded inclusively by the global
  cap. -/
  cost : Fin (cap + 1)
  /-- Last padded slot of the sender’s sorted block, transmitted for the predecessor check
  across the site boundary. -/
  lastRecord : Option (WordRecord w)

variable {cap : ℕ}

private def controlWords (hw : 2 ≤ w) (hc : cap < 2 ^ w) (s : Successor w cap) : Fin 3 → Word w :=
  ![tagWord hw (if s.state.isSome then 1 else 2),
    ⟨s.cost.val, lt_of_le_of_lt (Nat.le_of_lt_succ s.cost.isLt) hc⟩, s.state.getD 0]

/-- `(status, cost, state)` followed by the last sorted record. Status 1 means
running and 2 means accepted. On a halt the state word is zero. The whole cost,
including a final cost exactly `SH`, fits when `SH < 2^w`. -/
def successorFormat (hw : 2 ≤ w) (hc : cap < 2 ^ w) : Format w 8 (Successor w cap) where
  words s := Fin.append (controlWords hw hc s) ((recordFormat hw).words s.lastRecord)
  parse a :=
    let status := a (Fin.castAdd 5 (0 : Fin 3))
    let cost := a (Fin.castAdd 5 (1 : Fin 3))
    let state := a (Fin.castAdd 5 (2 : Fin 3))
    ⟨if status.val = 1 then some state else none,
      if h : cost.val ≤ cap then ⟨cost.val, Nat.lt_succ_of_le h⟩ else 0,
      (recordFormat hw).parse (fun i ↦ a (Fin.natAdd 3 i))⟩
  parse_words := by
    rintro ⟨state, cost, last⟩
    have h := Nat.le_of_lt_succ cost.isLt
    simp only [Fin.append_left, Fin.append_right, Format.parse_words]
    cases state <;> simp [controlWords, tagWord, h]

theorem successor_decode_iff (hw : 2 ≤ w) (hc : cap < 2 ^ w) (b : Fin (8 * w) → Bool)
    (s : Successor w cap) :
    (successorFormat hw hc).decode b = some s ↔ b = (successorFormat hw hc).encode s :=
  Format.decode_iff ..

/-- The prescribed all-zero end field cannot be misread as a successor
message. A validator handles the boundary locally using its site identifier. -/
theorem clamped_successor (hw : 2 ≤ w) (hc : cap < 2 ^ w) :
    (successorFormat hw hc).decode (fun _ ↦ false) = none := by
  cases h : (successorFormat hw hc).decode (fun _ ↦ false) with
  | none => rfl
  | some s =>
    have he := (successor_decode_iff hw hc _ s).mp h
    have hz : arrayBits 8 w (fun _ ↦ 0) = fun _ ↦ false := by
      funext i
      obtain ⟨⟨j, t⟩, rfl⟩ := finProdFinEquiv.surjective i
      exact (arrayBits_at _ j t).trans (wordBits_zero t)
    have heq := (arrayBits 8 w).injective (hz.trans he)
    have htag := congrArg (fun f : Fin 8 → Word w ↦ (f (Fin.castAdd 5 (0 : Fin 3))).val) heq
    change 0 = (tagWord hw (if s.state.isSome then 1 else 2)).val at htag
    cases hs : s.state <;> simp [hs, tagWord] at htag

end RAMSerialization

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMSortBlockSlices
section
/-!
# Consecutive record intervals in a sorting exchange

Each site sends a block of `4H` five-word records. A validator can parse and
check its incident sorting field one record at a time, by reading the bit
interval beginning at offset `i * 5 * w`. This gives the same records and
canonicality check as the serialized block format.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSerialization

/-- The physical interval occupied by the five words of the `i`th record. -/
def recordSlice (H w : ℕ) (bits : Fin (RAMLayout.blockBits H w) → Bool) (i : Fin (4 * H))
    (j : Fin (5 * w)) : Bool :=
  bits ⟨i.val * 5 * w + j.val, by
    calc
      i.val * 5 * w + j.val < (i.val + 1) * (5 * w) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        exact Nat.add_lt_add_left j.isLt _
      _ ≤ (4 * H) * (5 * w) := Nat.mul_le_mul_right _ i.isLt
      _ = RAMLayout.blockBits H w := (Nat.mul_assoc ..).symm⟩

theorem recordSlice_at (H w : ℕ) (bits : Fin (RAMLayout.blockBits H w) → Bool) (i : Fin (4 * H))
    (j : Fin 5) (t : Fin w) :
    recordSlice H w bits i (finProdFinEquiv (j, t)) =
      bits (finProdFinEquiv (finProdFinEquiv (i, j), t)) := by
  apply congrArg bits
  apply Fin.ext
  change i.val * 5 * w + (t.val + w * j.val) = t.val + w * (j.val + 5 * i.val)
  ring

/-- Parsing the physical slice reads the corresponding entry of the full
block parser on every input, including malformed encodings. -/
theorem blockParse_slice (H : ℕ) {w : ℕ} (hw : 2 ≤ w)
    (bits : Fin (RAMLayout.blockBits H w) → Bool) (i : Fin (4 * H)) :
    (recordFormat hw).parse ((arrayBits 5 w).symm (recordSlice H w bits i)) =
      (blockFormat H hw).parse ((arrayBits (4 * H * 5) w).symm bits) i := by
  unfold RAMLayout.blockBits at bits
  simp only [blockFormat, Format.replicate]
  apply congrArg (recordFormat hw).parse
  funext j
  apply (wordBits w).injective
  funext t
  rw [← arrayBits_at, Equiv.apply_symm_apply, recordSlice_at H w bits i j t, ← arrayBits_at,
    Equiv.apply_symm_apply]

/-- Slicing an encoded block gives the encoding of its corresponding slot. -/
theorem blockEncode_slice (H : ℕ) {w : ℕ} (hw : 2 ≤ w)
    (records : Fin (4 * H) → Option (WordRecord w)) (i : Fin (4 * H)) :
    recordSlice H w ((blockFormat H hw).encode records) i = (recordFormat hw).encode (records i) := by
  funext u
  obtain ⟨⟨j, t⟩, rfl⟩ := finProdFinEquiv.surjective u
  refine (recordSlice_at H w ((blockFormat H hw).encode records) i j t).trans ?_
  simp only [Format.encode, arrayBits_at, blockFormat, Format.replicate, Equiv.symm_apply_apply]

/-- A block passes its re-encoding test precisely when every physical slice
is the canonical encoding of a record or an empty slot. -/
theorem blockCanonical_iff (H : ℕ) {w : ℕ} (hw : 2 ≤ w)
    (bits : Fin (RAMLayout.blockBits H w) → Bool) :
    bits = (blockFormat H hw).encode ((blockFormat H hw).parse ((arrayBits _ w).symm bits)) ↔
      ∀ i, ∃ r, recordSlice H w bits i = (recordFormat hw).encode r := by
  let records := (blockFormat H hw).parse ((arrayBits (4 * H * 5) w).symm bits)
  constructor
  · intro he i
    refine ⟨records i, ?_⟩
    exact (congrArg (fun b ↦ recordSlice H w b i) he).trans (blockEncode_slice H hw records i)
  · intro hs
    have sameSlice (i : Fin (4 * H)) :
        recordSlice H w bits i = recordSlice H w ((blockFormat H hw).encode records) i := by
      rw [blockEncode_slice, show records i = _ from (blockParse_slice H hw bits i).symm]
      obtain ⟨r, hr⟩ := hs i
      rw [hr]
      simp [Format.encode, Format.parse_words]
    funext u
    obtain ⟨⟨p, t⟩, rfl⟩ := finProdFinEquiv.surjective u
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
    exact (recordSlice_at H w bits i j t).symm.trans <|
      (congrFun (sameSlice i) (finProdFinEquiv (j, t))).trans (recordSlice_at H w _ i j t)

end RAMSerialization

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMSortDecodeCost
section
/-!
# Word work to decode a sorting record

The validator of Lemma 10.1 receives five little-endian words per record. The scan below
visits the most significant remaining bit, doubles the accumulator, and adds the bit.
The decoder retains the five results, parses their tag and checks the resulting canonical
words. Its bound applies to every bit field, including unknown tags and malformed padding.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

open BurstRAM RAMSerialization

variable {w : ℕ}

/-- The first component is the decoded value. The second counts word operations. At each
bit charge the loop test, decrement, offset arithmetic, bit load, doubling, addition and
loop branch. Offset arithmetic has two operations, giving eight in total. The final zero
counter test costs one. -/
private def scanFrom (b : Fin w → Bool) : (k : ℕ) → k ≤ w → ℕ → ℕ × ℕ
  | 0, _, acc => (acc, 1)
  | k + 1, hk, acc =>
    let bit := b ⟨k, hk⟩
    let r := scanFrom b k (by omega) (acc + acc + bit.toNat)
    (r.1, 8 + r.2)

private theorem scanFrom_steps (b : Fin w → Bool) (k : ℕ) (hk : k ≤ w) (acc : ℕ) :
    (scanFrom b k hk acc).2 = 8 * k + 1 := by
  induction k generalizing acc with
  | zero => rfl
  | succ k ih => simp only [scanFrom, ih]; omega

/-- After `w-k-1` bits, doubling the accumulator and adding a bit fits in `w-k` bits.
Thus all intermediate results of the scan from zero fit in a single `w`-bit word. -/
theorem scan_digit_fits {k acc : ℕ} (hk : k + 1 ≤ w) (ha : acc < 2 ^ (w - (k + 1))) (bit : Bool) :
    acc + acc + bit.toNat < 2 ^ (w - k) := by
  rw [show w - k = (w - (k + 1)) + 1 by omega, Nat.pow_succ]
  cases bit <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

private theorem scanFrom_value (b : Fin w → Bool) (k : ℕ) (hk : k ≤ w) (acc : ℕ) :
    (scanFrom b k hk acc).1 = acc * 2 ^ k + ∑ i : Fin k, (b ⟨i, i.isLt.trans_le hk⟩).toNat * 2 ^ (i : ℕ) := by
  induction k generalizing acc with
  | zero => simp [scanFrom]
  | succ k ih =>
    rw [scanFrom, ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.pow_succ, Nat.add_mul, ← Nat.mul_assoc]
    omega

private theorem inverse_word_value (b : Fin w → Bool) :
    ((wordBits w).symm b).val = ∑ i, (b i).toNat * 2 ^ (i : ℕ) := by
  change (finFunctionFinEquiv (fun i ↦ finTwoEquiv.symm (b i)) : ℕ) = _
  rw [finFunctionFinEquiv_apply]
  apply Finset.sum_congr rfl
  intro i _
  cases h : b i <;> rfl

/-- Decode a word once. Charge the initialization of the cursor and accumulator. -/
def scanWord (b : Fin w → Bool) : Word w × ℕ :=
  let result := scanFrom b w le_rfl 0
  (⟨result.1, by
      rw [scanFrom_value, Nat.zero_mul, Nat.zero_add, ← inverse_word_value b]
      exact ((wordBits w).symm b).isLt⟩, result.2 + 2)

theorem scanWord_eq (b : Fin w → Bool) : (scanWord b).1 = (wordBits w).symm b := by
  apply Fin.ext
  simp [scanWord, scanFrom_value, inverse_word_value]

@[simp] theorem scanWord_steps (b : Fin w → Bool) : (scanWord b).2 = 8 * w + 3 := by
  simp [scanWord, scanFrom_steps, Nat.add_assoc]

/-- Read the tag register, compare against up to three known tags, and copy four
payload registers into the parsed record. Each failed comparison costs a compare and a
branch. Unknown tags reach the empty-record candidate and are checked below. -/
private def parseSaved (a : Fin 5 → Word w) : Option (WordRecord w) × ℕ :=
  let tag := (a 0).val
  let mk := fun k ↦ some (WordRecord.mk k (a 1) (a 2) (a 3) (a 4))
  if tag = 1 then (mk .init, 8)
  else if tag = 2 then (mk .read, 10)
  else if tag = 3 then (mk .write, 12)
  else (none, 8)

private theorem parseSaved_eq (hw : 2 ≤ w) (a : Fin 5 → Word w) :
    (parseSaved a).1 = (recordFormat hw).parse a := by
  simp only [parseSaved, recordFormat]
  generalize (a 0).val = tag
  match tag with
  | 0 | 1 | 2 | 3 | _ + 4 => rfl

private theorem parseSaved_steps (a : Fin 5 → Word w) : (parseSaved a).2 ≤ 12 := by
  dsimp only [parseSaved]
  split_ifs <;> dsimp <;> decide

/-- Check canonical fields from the highest remaining register downwards. A failed word
comparison exits immediately. Charge the loop test, decrement, two loads, equality and
branch on each iteration, and one test for an empty prefix. -/
private def checkPrefix (a b : Fin 5 → Word w) : (k : ℕ) → k ≤ 5 → Bool × ℕ
  | 0, _ => (true, 1)
  | k + 1, hk =>
    if a ⟨k, hk⟩ = b ⟨k, hk⟩ then
      let r := checkPrefix a b k (by omega)
      (r.1, 6 + r.2)
    else (false, 6)

private theorem checkPrefix_spec (a b : Fin 5 → Word w) (k : ℕ) (hk : k ≤ 5) :
    (checkPrefix a b k hk).1 = true ↔ ∀ i : Fin 5, i.val < k → a i = b i := by
  induction k with
  | zero => simp [checkPrefix]
  | succ k ih =>
    rw [checkPrefix]
    split
    · rename_i he
      rw [ih]
      constructor
      · intro hall i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
        · exact hall i h
        · exact (Fin.ext h : i = ⟨k, hk⟩) ▸ he
      · exact fun hall i hi ↦ hall i (Nat.lt_succ_of_lt hi)
    · rename_i hne
      simp only [Bool.false_eq_true, false_iff]
      exact fun hall ↦ hne (hall ⟨k, hk⟩ (Nat.lt_succ_self k))

private theorem checkPrefix_steps (a b : Fin 5 → Word w) (k : ℕ) (hk : k ≤ 5) :
    (checkPrefix a b k hk).2 ≤ 6 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [checkPrefix]
    split <;> dsimp
    · have := ih (by omega)
      omega
    · omega

/-- The `5*w` physical bits split into five successive word streams. -/
private def readField (b : Fin (5 * w) → Bool) (i : Fin 5) : Word w × ℕ :=
  scanWord (fun j ↦ b (finProdFinEquiv (i, j)))

private theorem readField_eq (b : Fin (5 * w) → Bool) (i : Fin 5) :
    (readField b i).1 = (arrayBits 5 w).symm b i := by
  rw [readField, scanWord_eq]
  apply (wordBits w).injective
  funext j
  rw [Equiv.apply_symm_apply]
  rw [← arrayBits_at, Equiv.apply_symm_apply]

/-- Scan the five words into registers and run the tag and canonical-field checks.
In addition to their measured costs, charge five register writes, ten operations for
dispatch and writing the five canonical words, and two for the final branch and return.
`some none` is the canonical empty record, and `none` rejects. -/
def decodeSlot (hw : 2 ≤ w) (b : Fin (5 * w) → Bool) : Option (Option (WordRecord w)) × ℕ :=
  let f₀ := readField b 0
  let f₁ := readField b 1
  let f₂ := readField b 2
  let f₃ := readField b 3
  let f₄ := readField b 4
  let a := ![f₀.1, f₁.1, f₂.1, f₃.1, f₄.1]
  let parsed := parseSaved a
  let check := checkPrefix ((recordFormat hw).words parsed.1) a 5 le_rfl
  (if check.1 then some parsed.1 else none,
    f₀.2 + f₁.2 + f₂.2 + f₃.2 + f₄.2 + 5 + parsed.2 + 10 + check.2 + 2)

/-- The bounded decoder and the message format agree for every input bit string. -/
theorem decodeSlot_eq (hw : 2 ≤ w) (b : Fin (5 * w) → Bool) :
    (decodeSlot hw b).1 = (recordFormat hw).decode b := by
  let a := (arrayBits 5 w).symm b
  have hv : ![(readField b 0).1, (readField b 1).1, (readField b 2).1, (readField b 3).1,
      (readField b 4).1] = a := by
    funext i
    fin_cases i <;> apply readField_eq
  have hcheck (u v : Fin 5 → Word w) : (checkPrefix u v 5 le_rfl).1 = true ↔ u = v := by
    rw [checkPrefix_spec]
    exact ⟨fun h ↦ funext (fun i ↦ h i i.isLt), fun h _ _ ↦ congrFun h _⟩
  simp only [decodeSlot, hv, Format.decode, hcheck, parseSaved_eq hw, Format.encode]
  have hc (x : Fin 5 → Word w) : arrayBits 5 w x = b ↔ x = a :=
    (arrayBits 5 w).eq_symm_apply.symm
  simp only [hc]
  rfl

theorem decodeSlot_cost (hw : 2 ≤ w) (b : Fin (5 * w) → Bool) :
    (decodeSlot hw b).2 ≤ 64 * (w + 1) := by
  simp only [decodeSlot, readField, scanWord_steps]
  have hp := parseSaved_steps (w := w)
  have hc (a b : Fin 5 → Word w) := checkPrefix_steps a b 5 le_rfl
  grw [hp, hc]
  omega

end RAMSort

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMSortCompareCost
section
/-!
# Word program for one sorting comparison

The fixed five-word format is ordered first by address, then by the
initialization flag, start cost and probe ordinal. Ties are broken by kind
and value. Empty records follow every occupied record. The comparator below
uses only fixed-offset reads, word constants, comparisons and conditional
selection. Each expression node costs one elementary operation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

open BurstRAM RAMMemory RAMSerialization

namespace WordCompare

/-- Word expressions. A conditional selection is evaluated after its three
operands, so the operation count is independent of the input. -/
inductive Expr where
  | field (right : Bool) (index : Fin 5)
  | const (n : Fin 4)
  | eq (a b : Expr)
  | lt (a b : Expr)
  | le (a b : Expr)
  | select (test yes no : Expr)

/-- Two five-word comparison operands indexed by side and by field within each record. -/
abbrev Input := Bool → Fin 5 → ℕ

/-- Evaluate a comparison expression on the two input records, encoding truth by one and
selecting the false arm on a zero test. -/
def Expr.eval (x : Input) : Expr → ℕ
  | .field right index => x right index
  | .const n => n.val
  | .eq a b => if a.eval x = b.eval x then 1 else 0
  | .lt a b => if a.eval x < b.eval x then 1 else 0
  | .le a b => if a.eval x ≤ b.eval x then 1 else 0
  | .select test yes no => if test.eval x = 0 then no.eval x else yes.eval x

/-- Word-operation count for a comparison expression, charging field accesses, constants,
comparisons, and both arms of a select. -/
def Expr.steps : Expr → ℕ
  | .field .. | .const _ => 1
  | .eq a b | .lt a b | .le a b => a.steps + b.steps + 1
  | .select test yes no => test.steps + yes.steps + no.steps + 1

/-- Each intermediate result fits one word when both operands fit.
The immediate constants use at most two bits. -/
theorem Expr.eval_lt {w : ℕ} (hw : 2 ≤ w) {x : Input} (hx : ∀ b i, x b i < 2 ^ w) (e : Expr) :
    e.eval x < 2 ^ w := by
  have hsize : 4 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  induction e with
  | field b i => exact hx b i
  | const n => exact n.isLt.trans_le hsize
  | eq | lt | le => simp only [Expr.eval]; split <;> omega
  | select => simp only [Expr.eval]; split <;> assumption

private def occupied (right : Bool) : Expr :=
  .select (.lt (.const 3) (.field right 0)) (.const 0) (.lt (.const 0) (.field right 0))

private def lexStep (a b tail : Expr) : Expr := .select (.eq a b) tail (.lt a b)

private def compareField (i : Fin 5) (tail : Expr) : Expr :=
  lexStep (.field false i) (.field true i) tail

private def probeFlag (right : Bool) : Expr := .lt (.const 1) (.field right 0)

/-- The straight-line word comparison for two encoded slots. Tags outside
the occupied range 1--3 compare as empty, as in the parser. -/
def program : Expr :=
  .select (occupied true)
    (.select (occupied false)
      (compareField 1 (lexStep (probeFlag false) (probeFlag true)
        (compareField 3 (compareField 4 (compareField 0 (.le (.field false 2) (.field true 2)))))))
      (.const 0))
    (.const 1)

private def tag : Kind → ℕ
  | .init => 1
  | .read => 2
  | .write => 3

/-- Word values of the paper's physical record, viewed as naturals. -/
def slotWords {w : ℕ} (s : OrderedSlot (Word w)) : Fin 5 → ℕ :=
  match s.record with
  | none => fun _ ↦ 0
  | some r => ![tag r.kind, r.address, r.value.val, r.startCost, r.ordinal]

/-- Assemble the comparator input from two five-word arrays, choosing the right array on true
and the left array on false. -/
def inputs (l r : Fin 5 → ℕ) : Input := fun side ↦ if side then r else l

private def kindIndex : Kind → ℕ
  | .init => 0
  | .read => 1
  | .write => 2

private abbrev Code (V : Type*) :=
  WithTop (Lex (Lex (ℕ × Lex (ℕ × Lex (ℕ × ℕ))) × Lex (ℕ × V)))

private def key {V : Type*} (s : OrderedSlot V) : Code V :=
  match s.record with
  | none => ⊤
  | some r => ↑(toLex (toLex (r.address, r.timestamp), toLex (kindIndex r.kind, r.value)))

private theorem le_iff_key {V : Type*} [LinearOrder V] (s t : OrderedSlot V) :
    s ≤ t ↔ key s ≤ key t := Iff.rfl

private theorem program_slots {w : ℕ} (s t : OrderedSlot (Word w)) :
    program.eval (inputs (slotWords s) (slotWords t)) ≠ 0 ↔ s ≤ t := by
  rcases s with ⟨_ | ⟨k, a, v, c, j⟩⟩ <;> rcases t with ⟨_ | ⟨k', a', v', c', j'⟩⟩
  all_goals rw [le_iff_key]
  all_goals first | cases k | skip
  all_goals first | cases k' | skip
  all_goals simp [program, occupied, compareField, lexStep, probeFlag, Expr.eval, inputs,
    slotWords, tag, key, kindIndex, Record.timestamp, Prod.Lex.toLex_le_toLex,
    Prod.Lex.toLex_lt_toLex]
  all_goals try split_ifs
  all_goals (try simp_all) <;> omega

end WordCompare

/-- Result and elementary word count of the fixed comparator. Natural field
values represent one word for every slot supplied by the word-format parser. -/
def compareSlots {w : ℕ} (s t : OrderedSlot (Word w)) : Bool × ℕ :=
  (decide (WordCompare.program.eval (WordCompare.inputs (WordCompare.slotWords s)
    (WordCompare.slotWords t)) ≠ 0), WordCompare.program.steps)

theorem compareSlots_result {w : ℕ} (s t : OrderedSlot (Word w)) :
    (compareSlots s t).1 = decide (s ≤ t) :=
  decide_eq_decide.mpr (WordCompare.program_slots s t)

@[simp] theorem compareSlots_steps {w : ℕ} (s t : OrderedSlot (Word w)) :
    (compareSlots s t).2 = 66 := rfl

/-- The word-level representation supplied by the five-word parser, including
its convention for unknown tags and noncanonical padding. Canonicality is
checked separately by `Format.decode`. -/
def parsedSlot {w : ℕ} (hw : 2 ≤ w) (x : Fin 5 → Word w) : OrderedSlot (Word w) :=
  ⟨((recordFormat hw).parse x).map WordRecord.record⟩

namespace WordCompare

private def Occupied (x : Fin 5 → ℕ) : Prop := 0 < x 0 ∧ x 0 ≤ 3

private instance (x : Fin 5 → ℕ) : Decidable (Occupied x) :=
  inferInstanceAs (Decidable (0 < x 0 ∧ x 0 ≤ 3))

private def normalize (x : Fin 5 → ℕ) : Fin 5 → ℕ := if Occupied x then x else fun _ ↦ 0

private theorem occupied_eval (x : Input) (side : Bool) :
    (occupied side).eval x = if Occupied (x side) then 1 else 0 := by
  by_cases hi : 3 < x side 0
  · simp [occupied, Expr.eval, Occupied, hi, Nat.not_le_of_lt hi]
  · have hle := Nat.le_of_not_gt hi
    by_cases hpos : 0 < x side 0 <;> simp [occupied, Expr.eval, Occupied, hi, hle, hpos]

private theorem program_normalize (x y : Fin 5 → ℕ) :
    program.eval (inputs x y) = program.eval (inputs (normalize x) (normalize y)) := by
  by_cases hy : Occupied y
  · by_cases hx : Occupied x
    · simp [normalize, hx, hy]
    · have hz : ¬Occupied (fun _ ↦ 0) := by simp [Occupied]
      simp [program, Expr.eval, occupied_eval, inputs, normalize, hx, hy, hz]
  · have hz : ¬Occupied (fun _ ↦ 0) := by simp [Occupied]
    simp [program, Expr.eval, occupied_eval, inputs, normalize, hy, hz]

private theorem slotWords_parse {w : ℕ} (hw : 2 ≤ w) (a : Fin 5 → Word w) :
    slotWords (parsedSlot hw a) = normalize (fun i ↦ (a i).val) := by
  by_cases hv : Occupied (fun i ↦ (a i).val)
  · rw [normalize, ite_eq_left hv]
    change 0 < (a 0).val ∧ (a 0).val ≤ 3 at hv
    have ht : (a 0).val = 1 ∨ (a 0).val = 2 ∨ (a 0).val = 3 := by omega
    rcases ht with h | h | h <;> funext i <;> fin_cases i <;>
      simp [slotWords, parsedSlot, recordFormat, WordRecord.record, tag, h]
  · rw [normalize, ite_eq_right hv]
    change ¬(0 < (a 0).val ∧ (a 0).val ≤ 3) at hv
    have h₁ : (a 0).val ≠ 1 := by omega
    have h₂ : (a 0).val ≠ 2 := by omega
    have h₃ : (a 0).val ≠ 3 := by omega
    simp [slotWords, parsedSlot, recordFormat]

end WordCompare

namespace WordCompare

private def flag {w : ℕ} (hw : 2 ≤ w) (p : Prop) [Decidable p] : Word w :=
  if p then ⟨1, by have := Nat.pow_le_pow_right (by decide : 0 < 2) hw; omega⟩ else 0

private theorem flag_val {w : ℕ} (hw : 2 ≤ w) (p : Prop) [Decidable p] :
    (flag hw p).val = if p then 1 else 0 := by
  by_cases h : p <;> simp [flag, h]

/-- Execute the syntax using genuine `w`-bit words. Each operand is evaluated
before its instruction, including all three inputs of conditional selection. -/
def Expr.runWord {w : ℕ} (hw : 2 ≤ w) (x : Bool → Fin 5 → Word w) : Expr → Word w × ℕ
  | .field b i => (x b i, 1)
  | .const n => (⟨n.val, n.isLt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hw)⟩, 1)
  | .eq a b =>
    let l := a.runWord hw x
    let r := b.runWord hw x
    (flag hw (l.1 = r.1), l.2 + r.2 + 1)
  | .lt a b =>
    let l := a.runWord hw x
    let r := b.runWord hw x
    (flag hw (l.1 < r.1), l.2 + r.2 + 1)
  | .le a b =>
    let l := a.runWord hw x
    let r := b.runWord hw x
    (flag hw (l.1 ≤ r.1), l.2 + r.2 + 1)
  | .select t a b =>
    let test := t.runWord hw x
    let l := a.runWord hw x
    let r := b.runWord hw x
    (if test.1.val = 0 then r.1 else l.1, test.2 + l.2 + r.2 + 1)

theorem Expr.runWord_spec {w : ℕ} (hw : 2 ≤ w) (x : Bool → Fin 5 → Word w) (e : Expr) :
    (e.runWord hw x).1.val = e.eval (fun b i ↦ (x b i).val) ∧ (e.runWord hw x).2 = e.steps := by
  induction e with
  | field | const => exact ⟨rfl, rfl⟩
  | eq a b ha hb =>
    simp only [runWord, eval, steps, flag_val, Fin.ext_iff, ha.1, hb.1, ha.2, hb.2, and_self]
  | lt a b ha hb =>
    simp only [runWord, eval, steps, flag_val, Fin.lt_def, ha.1, hb.1, ha.2, hb.2, and_self]
  | le a b ha hb =>
    simp only [runWord, eval, steps, flag_val, Fin.le_def, ha.1, hb.1, ha.2, hb.2, and_self]
  | select t a b ht ha hb =>
    simp only [runWord, eval, steps, ht.1, ht.2, ha.2, hb.2, and_true]
    split
    · exact hb.1
    · exact ha.1

end WordCompare

/-- Evaluation directly on the two received five-word tuples. -/
def compareWords {w : ℕ} (hw : 2 ≤ w) (l r : Fin 5 → Word w) : Bool × ℕ :=
  let output := WordCompare.program.runWord hw (fun side ↦ if side then r else l)
  (decide (output.1.val ≠ 0), output.2)

/-- The direct word computation gives exactly the abstract slot order and
cost, even on arbitrary tag values that the raw parser interprets as empty. -/
theorem compareWords_eq {w : ℕ} (hw : 2 ≤ w) (l r : Fin 5 → Word w) :
    compareWords hw l r = compareSlots (parsedSlot hw l) (parsedSlot hw r) := by
  have spec := WordCompare.program.runWord_spec hw (fun side ↦ if side then r else l)
  simp only [compareWords, spec.1, spec.2, compareSlots, WordCompare.slotWords_parse]
  change (decide (WordCompare.program.eval (WordCompare.inputs (fun i ↦ (l i).val)
    (fun i ↦ (r i).val)) ≠ 0), _) = _
  rw [WordCompare.program_normalize]

/-- Every valid record, including an initialization or empty record, can be
compared in the physical representation with the same result and step count. -/
theorem compareWords_encoded {w : ℕ} (hw : 2 ≤ w) (l r : Option (WordRecord w)) :
    compareWords hw ((recordFormat hw).words l) ((recordFormat hw).words r) =
      compareSlots ⟨l.map WordRecord.record⟩ ⟨r.map WordRecord.record⟩ := by
  simp [compareWords_eq, parsedSlot, Format.parse_words]

namespace WordCompare

/-- Lexicographic step on ordinary unsigned word values. -/
def lexBit (a b : ℕ) (tail : Bool) : Bool := if a = b then tail else decide (a < b)

private theorem lex_eval (x : Input) (a b tail : Expr) :
    decide ((lexStep a b tail).eval x ≠ 0) =
      lexBit (a.eval x) (b.eval x) (decide (tail.eval x ≠ 0)) := by
  by_cases he : a.eval x = b.eval x <;> by_cases hl : a.eval x < b.eval x <;>
    simp [lexStep, lexBit, Expr.eval, he, hl]

/-- The bit-level sorting comparator can compute each lexicographic step
as soon as it has classified the two unsigned word values. -/
theorem compareWords_lex {w : ℕ} (hw : 2 ≤ w) (a b : Fin 5 → Word w) :
    (compareWords hw a b).1 =
      if 0 < (b 0).val ∧ (b 0).val ≤ 3 then
        if 0 < (a 0).val ∧ (a 0).val ≤ 3 then
          lexBit (a 1).val (b 1).val (lexBit (if 1 < (a 0).val then 1 else 0)
            (if 1 < (b 0).val then 1 else 0) (lexBit (a 3).val (b 3).val
            (lexBit (a 4).val (b 4).val (lexBit (a 0).val (b 0).val (decide (a 2 ≤ b 2)))))) else false
      else true := by
  have spec := program.runWord_spec hw (fun side ↦ if side then b else a)
  simp only [compareWords, spec.1]
  let x : Input := inputs (fun i ↦ (a i).val) (fun i ↦ (b i).val)
  change decide (program.eval x ≠ 0) = _
  have ha : (occupied false).eval x = if 0 < (a 0).val ∧ (a 0).val ≤ 3 then 1 else 0 :=
    occupied_eval x false
  have hb : (occupied true).eval x = if 0 < (b 0).val ∧ (b 0).val ≤ 3 then 1 else 0 :=
    occupied_eval x true
  let body := compareField 1 (lexStep (probeFlag false) (probeFlag true)
    (compareField 3 (compareField 4 (compareField 0 (.le (.field false 2) (.field true 2))))))
  change decide ((if (occupied true).eval x = 0 then 1 else if (occupied false).eval x = 0 then 0
    else body.eval x) ≠ 0) = _
  rw [ha,hb]
  by_cases vb : 0 < (b 0).val ∧ (b 0).val ≤ 3
  · rw [ite_eq_left vb, ite_eq_right (by decide : (1:ℕ) ≠ 0), ite_eq_left vb]
    by_cases va : 0 < (a 0).val ∧ (a 0).val ≤ 3
    · rw [ite_eq_left va, ite_eq_right (by decide : (1:ℕ) ≠ 0), ite_eq_left va]
      dsimp only [body, compareField]
      erw [lex_eval, lex_eval, lex_eval, lex_eval, lex_eval]
      apply congrArg (fun bit ↦ lexBit (a 1).val (b 1).val (lexBit (if 1 < (a 0).val then 1 else 0)
        (if 1 < (b 0).val then 1 else 0) (lexBit (a 3).val (b 3).val (lexBit (a 4).val (b 4).val
        (lexBit (a 0).val (b 0).val bit)))))
      apply decide_eq_decide.mpr
      change (if (a 2).val ≤ (b 2).val then 1 else 0) ≠ 0 ↔ _
      by_cases hv : (a 2).val ≤ (b 2).val <;> simp [hv, show (a 2 ≤ b 2) ↔ _ from Fin.le_def]
    · rw [ite_eq_right va, ite_eq_left rfl, ite_eq_right va]
      rfl
  · rw [ite_eq_right vb, ite_eq_left rfl, ite_eq_right vb]
    rfl

end WordCompare
end RAMSort

end VPVNP
end Computability
end OAI
end
