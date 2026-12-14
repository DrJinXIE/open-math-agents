-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0005x0
import OAI.Computability.VPVNP.RAMValidatorBoundaryWord
import OAI.Fused.B0006
import OAI.Fused.B0080x4
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import OAI.Fused.B0072x13
import OAI.Fused.B0074x0
import OAI.Fused.B0009x0
import OAI.Computability.VPVNP.HardnessCNF
import OAI.Fused.B0077x1
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

-- SOURCE OAI.Computability.VPVNP.RAMValidatorBoundary
section
/-!
# A single pass over the local sorted RAM block

The predecessor register starts at the received last record. At each physical
slot the validator checks a possible read, latches the status, and replaces
the predecessor even if the current slot is padding. At the end it compares
this register with the outgoing field on sites that have a successor.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMBoundary

open RAMMemory BurstRAM

variable {B S w : ℕ} {α β V : Type*}

private def finish (equal : α → α → Bool × ℕ) (expected : Option α) (previous : α)
    (ok : Bool) (work : ℕ) : Bool × ℕ :=
  match expected with
  | none => (ok, work + 3)
  | some sent =>
    let checked := equal sent previous
    (ok && checked.1, work + checked.2 + 4)

/-- The address argument counts the slots *after* the next slot, decreasing
from `B - 1` to zero. The physical offset is its reversal in `Fin B`. This
passes a constant-size index into a fixed buffer on each iteration. -/
private def loop (read equal : α → α → Bool × ℕ) (expected : Option α) (get : Fin B → α) :
    (k : ℕ) → k ≤ B → α → Bool → ℕ → Bool × ℕ
  | 0, _, previous, ok, work => finish equal expected previous ok work
  | k + 1, hk, previous, ok, work =>
    let current := get ⟨k, hk⟩
    let checked := read previous current
    -- Offset subtraction, record loads and register copies, status and loop control.
    loop read equal expected get k (by omega) current (ok && checked.1) (work + checked.2 + 16)

private def remaining (get : Fin B → α) (k : ℕ) (hk : k ≤ B) : List α :=
  List.ofFn fun i : Fin k ↦ get (i.rev.castLE hk)

private theorem remaining_succ (get : Fin B → α) (k : ℕ) (hk : k+1 ≤ B) :
    remaining get (k+1) hk = get ⟨k, hk⟩ :: remaining get k (by omega) := by
  rw [remaining, List.ofFn_succ, Fin.rev_zero]
  simp only [remaining, Fin.rev_succ]
  rfl

private theorem remaining_full (block : Fin B → α) :
    remaining (fun i ↦ block i.rev) B le_rfl = List.ofFn block := by
  simp [remaining]

private theorem loop_spec [Zero V]
    (read equal : Option (Record V) → Option (Record V) → Bool × ℕ)
    (hr : ∀ p c, (read p c).1 = true ↔ ∀ r ∈ c, r.kind = .read → r.value = previousValue p r.address)
    (he : ∀ a b, (equal a b).1 = true ↔ a = b)
    (expected : Option (Option (Record V))) (get : Fin B → Option (Record V))
    (k : ℕ) (hk : k ≤ B) (previous : Option (Record V)) (ok : Bool) (work : ℕ) :
    (loop read equal expected get k hk previous ok work).1 = true ↔
      ok = true ∧ PaddedCheck previous (remaining get k hk) ∧
        ∀ x ∈ expected, x = (remaining get k hk).getLast?.getD previous := by
  induction k generalizing previous ok work with
  | zero =>
    cases expected <;> simp [loop, finish, remaining, PaddedCheck, he]
  | succ k ih =>
    rw [loop, ih, remaining_succ, List.getLast?_cons, Option.getD_some, Bool.and_eq_true, hr]
    cases hc : get ⟨k, hk⟩ <;> simp [PaddedCheck, and_assoc]

private theorem loop_cost (read equal : α → α → Bool × ℕ)
    (hr : ∀ p c, (read p c).2 ≤ 48) (he : ∀ a b, (equal a b).2 ≤ 60)
    (expected : Option α) (get : Fin B → α) (k : ℕ) (hk : k ≤ B)
    (previous : α) (ok : Bool) (work : ℕ) :
    (loop read equal expected get k hk previous ok work).2 ≤ work + 64 * k + 64 := by
  induction k generalizing previous ok work with
  | zero =>
    cases expected with
    | none => simp [loop, finish]
    | some s =>
      simp only [loop, finish, Nat.mul_zero, Nat.add_zero]
      have := he s previous
      omega
  | succ k ih =>
    rw [loop]
    have := hr previous (get ⟨k, hk⟩)
    exact (ih (by omega) _ _ _).trans (by omega)

private theorem loop_map (f : α → β) (read equal : α → α → Bool × ℕ)
    (read' equal' : β → β → Bool × ℕ) (hr : ∀ p c, read p c = read' (f p) (f c))
    (he : ∀ a b, equal a b = equal' (f a) (f b))
    (expected : Option α) (get : Fin B → α) (k : ℕ) (hk : k ≤ B)
    (previous : α) (ok : Bool) (work : ℕ) :
    loop read equal expected get k hk previous ok work =
      loop read' equal' (expected.map f) (fun i ↦ f (get i)) k hk (f previous) ok work := by
  induction k generalizing previous ok work with
  | zero => cases expected <;> simp [loop, finish, he]
  | succ k ih => simp only [loop, hr, ih]

/-- The loop counter is decremented by one in the machine word type. -/
private def decrement (hw : 2 ≤ w) (counter : Word w) : Word w :=
  let one : Word w := ⟨1, by have := Nat.pow_le_pow_right (by decide : 0 < 2) hw; omega⟩
  counter - one

private theorem decrement_val (hw : 2 ≤ w) (counter : Word w) (hn : counter.val ≠ 0) :
    (decrement hw counter).val = counter.val - 1 :=
  Fin.sub_val_of_le (by change 1 ≤ counter.val; omega)

/-- Machine-word offset of the next record in the allocated local array. -/
private def wordOffset (width counter : Word w) (hc : counter ≤ width) (hn : counter.val ≠ 0) :
    Fin width.val :=
  ⟨(width - counter).val, by rw [Fin.sub_val_of_le hc]; change counter.val ≤ width.val at hc; omega⟩

private theorem wordOffset_val (width counter : Word w) (hc : counter ≤ width) (hn : counter.val ≠ 0) :
    (wordOffset width counter hc hn).val = width.val - counter.val := Fin.sub_val_of_le hc

/-- An executable loop over a materialized array. The counter, the decrement,
and the subtraction that produces the next array offset use the machine word
type. Loop termination follows from the counter value. -/
private def wordLoop (hw : 2 ≤ w) (read equal : α → α → Bool × ℕ) (expected : Option α)
    (buffer : Array α) (width : Word w) (hwidth : width.val = buffer.size)
    (counter : Word w) (hc : counter ≤ width) (previous : α) (ok : Bool) (work : ℕ) : Bool × ℕ :=
  if hz : counter.val = 0 then finish equal expected previous ok work else
    let offset := wordOffset width counter hc hz
    let current := buffer[offset.val]'(hwidth ▸ offset.isLt)
    let checked := read previous current
    wordLoop hw read equal expected buffer width hwidth (decrement hw counter)
      (by change (decrement hw counter).val ≤ width.val; rw [decrement_val _ _ hz]
          exact (Nat.sub_le ..).trans hc) current (ok && checked.1) (work + checked.2 + 16)
termination_by counter.val
decreasing_by rw [decrement_val _ _ hz]; omega

private theorem wordLoop_eq (hw : 2 ≤ w) (read equal : α → α → Bool × ℕ) (expected : Option α)
    (buffer : Array α) (width : Word w) (hwidth : width.val = buffer.size)
    (k : ℕ) (hk : k ≤ buffer.size) (counter : Word w) (hc : counter ≤ width) (hcount : counter.val = k)
    (previous : α) (ok : Bool) (work : ℕ) :
    wordLoop hw read equal expected buffer width hwidth counter hc previous ok work =
      loop read equal expected (fun i : Fin buffer.size ↦ buffer[i.rev.val]) k hk previous ok work := by
  induction k generalizing counter previous ok work with
  | zero => rw [wordLoop, dite_eq_left hcount, loop]
  | succ k ih =>
    have hn : counter.val ≠ 0 := by omega
    rw [wordLoop, dite_eq_right hn, loop]
    have hn' : (decrement hw counter).val = k := by rw [decrement_val _ _ hn]; omega
    have hoff : (wordOffset width counter hc hn).val = (⟨k, hk⟩ : Fin buffer.size).rev.val := by
      rw [wordOffset_val, Fin.val_rev, hwidth, hcount]
    simp only [hoff]
    exact ih _ _ _ hn' _ _ _

/-- Scan the site's sorted slots in increasing order. The second argument is
absent at the final site. A present field can itself contain padding. -/
def scan (previous : Slot w) (expected : Option (Slot w)) (block : Fin B → Slot w) : Bool × ℕ :=
  loop readOK equalSlot expected (fun i ↦ block i.rev) B le_rfl previous true 0

/-- The status for independently supplied incoming and outgoing fields. -/
theorem scan_ok_iff (hB : 0 < B) (previous : Slot w) (expected : Option (Slot w))
    (block : Fin B → Slot w) :
    (scan previous expected block).1 = true ↔
      PaddedCheck previous (List.ofFn block) ∧ ∀ x ∈ expected, x = lastSlot hB block := by
  have hlast : (List.ofFn block).getLast? = some (lastSlot hB block) := by
    rw [List.getLast?_eq_some_getLast (mt List.ofFn_eq_nil_iff.mp (Nat.ne_of_gt hB)), List.getLast_ofFn]
    rfl
  simpa only [scan, remaining_full, hlast, Option.getD_some, true_and] using
    loop_spec readOK equalSlot readOK_spec equalSlot_spec expected (fun i ↦ block i.rev) B
      le_rfl previous true 0

/-- The counted local scan implements the boundary predicate of Lemma 10.1
on all message and record assignments. -/
theorem scan_spec (hB : 0 < B) (sent : Sends S (Word w)) (v : Fin S) (block : Fin B → Slot w) :
    (scan (receive sent v) (if v.val + 1 < S then some (outgoing sent v) else none) block).1 = true ↔
      checkAt hB sent v block := by
  rw [scan_ok_iff hB]
  by_cases hv : v.val + 1 < S <;> simp [checkAt, hv]

/-- Every slot is visited once, including slots after a failing read check. -/
theorem scan_cost (previous : Slot w) (expected : Option (Slot w)) (block : Fin B → Slot w) :
    (scan previous expected block).2 ≤ 64 * B + 64 := by
  simpa only [scan, Nat.zero_add] using
    loop_cost readOK equalSlot (fun p c ↦ (readOK_cost p c).trans (by decide))
      (fun a b ↦ (equalSlot_cost a b).trans (by decide)) expected (fun i ↦ block i.rev) B
      le_rfl previous true 0

/-- The five fields of a physical slot occupy a fixed-size array. -/
abbrev WordTuple (w : ℕ) := Vector (Word w) 5

/-- Execute the same pass directly on a finite array of five-word tuples.
The bound on the buffer length is the representability of the initial word
counter. Every subsequent counter and offset fits by construction. -/
def scanWords (hw : 2 ≤ w) (previous : WordTuple w) (expected : Option (WordTuple w))
    (buffer : Array (WordTuple w)) (hfit : buffer.size < 2 ^ w) : Bool × ℕ :=
  let width : Word w := ⟨buffer.size, hfit⟩
  wordLoop hw (fun p c ↦ readRaw hw p.get c.get) (fun a b ↦ equalRaw hw a.get b.get)
    expected buffer width rfl width le_rfl previous true 0

/-- Both decision and work agree with the parsed-slot scan. Unknown tags and
noncanonical payloads are included, with the parser's interpretation of each
tuple. Canonicality is enforced when loading shared messages. -/
theorem scanWords_eq (hw : 2 ≤ w) (previous : WordTuple w) (expected : Option (WordTuple w))
    (buffer : Array (WordTuple w)) (hfit : buffer.size < 2 ^ w) :
    let parse := fun r : WordTuple w ↦ (RAMSort.parsedSlot hw r.get).record
    scanWords hw previous expected buffer hfit =
      scan (parse previous) (expected.map parse) (fun i : Fin buffer.size ↦ parse buffer[i.val]) := by
  let width : Word w := ⟨buffer.size, hfit⟩
  let read := fun p c : WordTuple w ↦ readRaw hw p.get c.get
  let equal := fun a b : WordTuple w ↦ equalRaw hw a.get b.get
  exact (wordLoop_eq hw read equal expected buffer width rfl buffer.size
    le_rfl width le_rfl rfl previous true 0).trans
    (loop_map (fun r : WordTuple w ↦ (RAMSort.parsedSlot hw r.get).record) read equal readOK
      equalSlot (fun p c ↦ readRaw_eq hw p.get c.get) (fun a b ↦ equalRaw_eq hw a.get b.get)
      expected (fun i : Fin buffer.size ↦ buffer[i.rev.val]) buffer.size le_rfl previous true 0)

theorem scanWords_cost (hw : 2 ≤ w) (previous : WordTuple w) (expected : Option (WordTuple w))
    (buffer : Array (WordTuple w)) (hfit : buffer.size < 2 ^ w) :
    (scanWords hw previous expected buffer hfit).2 ≤ 64 * buffer.size + 64 := by
  rw [scanWords_eq]
  exact scan_cost ..

end RAMBoundary

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMSortCost
section
/-!
# Word work of the local bitonic validator

A site materializes its next block in a second array, scanning every local
offset once per layer. At a cross-site stride it reads both five-word fields
from the site's incident bit array. It validates both encodings, checks the
send against the current record, and uses the receive in the comparator.
Malformed fields set a failure flag. All loop lengths are public, including
on paths that have already set this flag.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

open BurstRAM RAMSerialization RAMMemory

variable {h d w : ℕ}

private abbrev Slot (w : ℕ) := OrderedSlot (Word w)

private def orderedRecord (r : Option (WordRecord w)) : Slot w := ⟨r.map WordRecord.record⟩

/-- Parse one record at its exact linear address in the incident bit array.
In addition to the word scan, each of its `5*w` reads adds the record's base
to the within-record bit index. -/
def readSlot (hw : 2 ≤ w) (incident : ℕ → Bool) (s : Stage (h+d)) (dir : Fin 2)
    (i : Fin (2 ^ h)) : Option (OrderedSlot (Word w)) × ℕ :=
  let start := fieldStart h w s.phase s.stride dir.val i.val
  let decoded := decodeSlot hw (fun bit ↦ incident (start.eval + bit.val))
  (decoded.1.map orderedRecord, start.work + 5*w + decoded.2)

theorem readSlot_cost (hw : 2 ≤ w) (incident : ℕ → Bool) (s : Stage (h+d)) (dir : Fin 2)
    (i : Fin (2 ^ h)) : (readSlot hw incident s dir i).2 ≤ 21 + 5*w + 64*(w+1) := by
  unfold readSlot
  simp only [fieldStart_work]
  exact Nat.add_le_add_left (decodeSlot_cost ..) _

private def emptySlot : Slot w := ⟨none⟩

private def exchange (keepMin : Bool) (x y : Slot w) : Slot w × ℕ :=
  let cmp := compareSlots x y
  -- One Boolean equality, a branch and five word copies.
  (if cmp.1 == keepMin then x else y, cmp.2 + 7)

private theorem exchange_value (keepMin : Bool) (x y : Slot w) :
    (exchange keepMin x y).1 = if keepMin then min x y else max x y := by
  by_cases hle : x ≤ y
  · cases keepMin <;> simp [exchange, compareSlots_result, hle]
  · have hy := le_of_not_ge hle
    cases keepMin <;> simp [exchange, compareSlots_result, hle, min_eq_right hy, max_eq_left hy]

/-- Result of processing one wire offset in a local sorting layer, with its selected record,
validation flag, and work charge. -/
structure SiteRow (w : ℕ) where
  /-- Padded record selected by the comparator for this wire in the next layer. -/
  slot : OrderedSlot (Word w)
  /-- Per-offset validation flag. At a cross-site layer it checks both encodings and agreement
  of the outgoing record with the current wire. -/
  ok : Bool
  /-- Word operations charged to addressing, reading, checking, and comparing the records at
  this offset. -/
  steps : ℕ

/-- One bounded per-offset operation. Local strides have no incident fields.
The additional constant steps cover tag-presence checks, Boolean operations,
five output writes and offset-loop control. -/
def scanRow (hw : 2 ≤ w) (incident : ℕ → Bool) (s : Stage (h+d)) (v : Fin (2^d))
    (current : Wires h (Slot w)) (i : Fin (2^h)) : SiteRow w :=
  let g := wireIndex h v.val i.val
  let p := wirePartner h v.val i.val s.stride
  let dir := directionBit h v.val i.val s.phase
  let keepMin := decide (g.eval < p.eval) == decide (dir.eval = 0)
  let addressWork := g.work + p.work + dir.work + 2
  if hc : h ≤ s.stride then
    let out := readSlot hw incident s 0 i
    let inc := readSlot hw incident s 1 i
    let sent := out.1.getD emptySlot
    let ab := compareSlots sent (current i)
    let ba := compareSlots (current i) sent
    let next := exchange keepMin (current i) (inc.1.getD emptySlot)
    ⟨next.1, out.1.isSome && inc.1.isSome && ab.1 && ba.1,
      addressWork + out.2 + inc.2 + ab.2 + ba.2 + next.2 + 20⟩
  else
    let other := current ⟨partner s.stride i, partner_lt i.isLt (Nat.lt_of_not_ge hc)⟩
    let next := exchange keepMin (current i) other
    -- Shift/xor for the local partner, plus writes and loop control.
    ⟨next.1, true, addressWork + next.2 + 12⟩

/-- What the local send and receive field parsers return for this layer.
The receive field comes from the unique designated partner. -/
def Loads (hw : 2 ≤ w) (incident : ℕ → Bool) (s : Stage (h+d)) (send : Sends h d s (Slot w))
    (v : Fin (2^d)) : Prop :=
  ∀ hc : h ≤ s.stride, ∀ i,
    (readSlot hw incident s 0 i).1 = some (send hc v i) ∧
    (readSlot hw incident s 1 i).1 = some (send hc (sourceSite s hc v) i)

private theorem exchange_orientation (first up : Bool) (x y : Slot w) :
    (exchange (first == up) x y).1 = if first then lower up x y else upper up y x := by
  rw [exchange_value]
  cases first <;> cases up <;> simp [lower, upper, min_comm, max_comm]

private theorem scanRow_spec (hw : 2 ≤ w) (incident : ℕ → Bool) (s : Stage (h+d))
    (send : Sends h d s (Slot w)) (v : Fin (2^d)) (current : Wires h (Slot w))
    (i : Fin (2^h)) (hs : Loads hw incident s send v) :
    (scanRow hw incident s v current i).slot = localLayer s send v current i ∧
      ((scanRow hw incident s v current i).ok = true ↔ ∀ hc, send hc v i = current i) := by
  by_cases hc : h ≤ s.stride
  · obtain ⟨h₀, h₁⟩ := hs hc i
    simp only [scanRow, localLayer, hc, dite_true, h₀, h₁, Option.getD_some, Option.isSome_some,
      wireIndex_eval, wirePartner_eval, directionBit_eval, exchange_orientation, compareSlots_result,
      Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    simp only [true_and]
    exact ⟨fun h _ ↦ le_antisymm h.1 h.2, fun he ↦ ⟨(he trivial).le, (he trivial).ge⟩⟩
  · simp [scanRow, localLayer, hc, exchange_orientation]

/-- Output array, status flag and work accumulated during a materialized
scan of one site block or of several consecutive layers. -/
structure Scan (h w : ℕ) where
  /-- The site’s array of padded records after the scanned sorting layers. -/
  block : Wires h (Slot w)
  /-- Conjunction of the per-offset validation flags over the layers processed by the scan. -/
  ok : Bool
  /-- Accumulated word work of the site’s scan, including the row charges and public loop
  overhead. -/
  steps : ℕ

/-- Tabulate all offsets into the next buffer, retaining the conjunction of
their flags. Each row is computed once. The two buffers can swap roles. -/
def scanLayer (hw : 2 ≤ w) (incident : ℕ → Bool) (s : Stage (h+d))
    (v : Fin (2^d)) (current : Wires h (Slot w)) : Scan h w :=
  let rows := Vector.ofFn (scanRow hw incident s v current)
  ⟨fun i ↦ rows[i.val].slot, (List.ofFn (fun i : Fin (2^h) ↦ rows[i.val].ok)).all id,
    (∑ i : Fin (2^h), rows[i.val].steps) + 4⟩

/-- Public phase and stride loops. Rejection is latched, so the upper bound
also covers arbitrary messages after the first failing check. -/
def scanStages (hw : 2 ≤ w) (incident : ℕ → Bool) (v : Fin (2^d)) :
    List (Stage (h+d)) → Wires h (Slot w) → Scan h w
  | [], current => ⟨current, true, 1⟩
  | s :: ss, current =>
    let step := scanLayer hw incident s v current
    let rest := scanStages hw incident v ss step.block
    ⟨rest.block, step.ok && rest.ok, step.steps + rest.steps + 5⟩

/-- Successful raw parsing of all chronological send/receive fields into
the corresponding records of a replay assignment. -/
def LoadsStages (hw : 2 ≤ w) (incident : ℕ → Bool) (v : Fin (2^d)) :
    (ss : List (Stage (h+d))) → Fields h d (Slot w) ss → Prop
  | [], _ => True
  | s :: ss, fields => Loads hw incident s fields.1 v ∧ LoadsStages hw incident v ss fields.2

/-- Whenever the physical fields parse, this costed scan runs exactly the
local validator: it gives the same resulting records and the same decision. -/
theorem scanStages_spec (hw : 2 ≤ w) (incident : ℕ → Bool) (v : Fin (2^d))
    (ss : List (Stage (h+d))) (fields : Fields h d (Slot w) ss) (current : Wires h (Slot w))
    (hs : LoadsStages hw incident v ss fields) :
    (scanStages hw incident v ss current).block = replay v ss fields current ∧
      ((scanStages hw incident v ss current).ok = true ↔ checks v ss fields current) := by
  induction ss generalizing current with
  | nil => simp [scanStages, replay, checks]
  | cons s ss ih =>
    have hr := fun i ↦ scanRow_spec hw incident s fields.1 v current i hs.1
    have hblock : (scanLayer hw incident s v current).block = localLayer s fields.1 v current :=
      funext fun i ↦ by simpa [scanLayer] using (hr i).1
    have hok : (scanLayer hw incident s v current).ok = true ↔ ∀ hc, fields.1 hc v = current := by
      simp only [scanLayer, Vector.getElem_ofFn, List.all_eq_true, List.mem_ofFn, id_eq]
      constructor
      · intro hh hc
        funext i
        exact ((hr i).2.mp (hh _ ⟨i, rfl⟩)) hc
      · rintro hh _ ⟨i, rfl⟩
        exact (hr i).2.mpr fun hc ↦ congrFun (hh hc) i
    have ht := ih fields.2 (localLayer s fields.1 v current) hs.2
    simp only [scanStages, replay, checks, hblock, Bool.and_eq_true, hok, ht.1, ht.2, true_and]

private theorem canonical_of_readSlot (hw : 2 ≤ w) (incident : ℕ → Bool) (s : Stage (h+d))
    (dir : Fin 2) (i : Fin (2 ^ h)) (hp : (readSlot hw incident s dir i).1.isSome = true) :
    ∃ r : Option (WordRecord w),
      (fun bit : Fin (5*w) ↦ incident ((fieldStart h w s.phase s.stride dir.val i.val).eval +
        bit.val)) = (recordFormat hw).encode r := by
  let bits := fun bit : Fin (5*w) ↦
    incident ((fieldStart h w s.phase s.stride dir.val i.val).eval + bit.val)
  change ((decodeSlot hw bits).1.map orderedRecord).isSome = true at hp
  rw [decodeSlot_eq] at hp
  cases hp' : (recordFormat hw).decode bits with
  | none => simp [hp'] at hp
  | some r => exact ⟨r, ((recordFormat hw).decode_iff bits r).mp hp'⟩

/-- Passing the costed scan forces every raw send and receive field used by
this site to be a canonical encoding. A malformed tag or noncanonical
padding at any layer prevents acceptance. -/
theorem scanStages_canonical (hw : 2 ≤ w) (incident : ℕ → Bool) (v : Fin (2^d))
    (ss : List (Stage (h+d))) (current : Wires h (Slot w))
    (hp : (scanStages hw incident v ss current).ok = true) :
    ∀ s ∈ ss, h ≤ s.stride → ∀ dir : Fin 2, ∀ i : Fin (2^h), ∃ r : Option (WordRecord w),
      (fun bit : Fin (5*w) ↦ incident ((fieldStart h w s.phase s.stride dir.val i.val).eval +
        bit.val)) = (recordFormat hw).encode r := by
  induction ss generalizing current with
  | nil => simp
  | cons s ss ih =>
    obtain ⟨hfirst, htail⟩ := Bool.and_eq_true_iff.mp hp
    intro t ht hc dir i
    rcases List.mem_cons.mp ht with rfl | hmem
    · have hr : (scanRow hw incident t v current i).ok = true := by
        simp only [scanLayer, Vector.getElem_ofFn] at hfirst
        exact List.all_eq_true.mp hfirst _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
      simp only [scanRow, hc, dite_true, Bool.and_eq_true] at hr
      apply canonical_of_readSlot
      have hdir : dir = 0 ∨ dir = 1 := by
        have hv : dir.val = 0 ∨ dir.val = 1 := by have := dir.isLt; omega
        rcases hv with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases hdir with rfl | rfl
      · exact hr.1.1.1
      · exact hr.1.1.2
    · exact ih _ htail t hmem hc dir i

/-- Work bound for one offset, including two arbitrary five-word fields on
a cross-site layer. -/
theorem scanRow_cost (hw : 2 ≤ w) (incident : ℕ → Bool) (s : Stage (h+d)) (v : Fin (2^d))
    (current : Wires h (Slot w)) (i : Fin (2^h)) :
    (scanRow hw incident s v current i).steps ≤ 1000 * (w+1) := by
  by_cases hc : h ≤ s.stride
  · have ho := readSlot_cost hw incident s 0 i
    have hi := readSlot_cost hw incident s 1 i
    simp only [scanRow, hc, dite_true, wireAddress_work, exchange, compareSlots_steps]
    omega
  · simp only [scanRow, hc, dite_false, wireAddress_work, exchange, compareSlots_steps]
    omega

theorem scanStages_cost (hw : 2 ≤ w) (incident : ℕ → Bool) (v : Fin (2^d))
    (ss : List (Stage (h+d))) (current : Wires h (Slot w)) :
    (scanStages hw incident v ss current).steps ≤ 1 + ss.length * (2^h * (1000*(w+1)) + 9) := by
  induction ss generalizing current with
  | nil => simp [scanStages]
  | cons s ss ih =>
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ scanRow_cost hw incident s v current i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at hsum
    have ht := ih (scanLayer hw incident s v current).block
    simp only [scanStages, scanLayer, Vector.getElem_ofFn, List.length_cons, Nat.add_mul,
      Nat.one_mul, Fin.eta] at ht ⊢
    omega

/-- Exact public loop bound. The slot bound applies even when a field
encodes a bad tag or nonzero padding. -/
theorem sortScan_cost (hw : 2 ≤ w) (incident : ℕ → Bool) (v : Fin (2^d))
    (current : Wires h (Slot w)) :
    (scanStages hw incident v (phases (h+d) (h+d) le_rfl) current).steps ≤
      1 + (h+d+1).choose 2 * (2^h * (1000*(w+1)) + 9) := by
  simpa using scanStages_cost hw incident v (phases (h+d) (h+d) le_rfl) current

/-- Emit the `k` stride entries of a phase directly onto a supplied suffix.
Each iteration tests and decrements the counter, writes the two stage words,
and links the new entry. -/
def emitStrides (b a : ℕ) (ha : a ≤ b) :
    (k : ℕ) → k ≤ a → List (Stage b) → List (Stage b) × ℕ
  | 0, _, tail => (tail, 1)
  | k+1, hk, tail =>
    let rest := emitStrides b a ha k (Nat.le_of_succ_le hk) tail
    (⟨a,k,hk,ha⟩ :: rest.1, rest.2 + 5)

private theorem emitStrides_spec (b a : ℕ) (ha : a ≤ b) (k : ℕ) (hk : k ≤ a)
    (tail : List (Stage b)) :
    emitStrides b a ha k hk tail = (strides b a ha k hk ++ tail, 1 + 5*k) := by
  induction k with
  | zero => simp [emitStrides, strides]
  | succ k ih => simp [emitStrides, strides, ih, Nat.mul_add, Nat.add_assoc]

/-- Generate the public chronological layer schedule in a single pass,
using a suffix accumulator. The construction copies each stage only once. -/
def emitPhases (b : ℕ) : (a : ℕ) → a ≤ b → List (Stage b) → List (Stage b) × ℕ
  | 0, _, tail => (tail, 1)
  | a+1, ha, tail =>
    let suffix := emitStrides b (a+1) ha (a+1) le_rfl tail
    let result := emitPhases b a (Nat.le_of_succ_le ha) suffix.1
    (result.1, suffix.2 + result.2 + 4)

/-- Exact word charge for emitting the public phase and stride schedule. -/
theorem emitPhases_spec (b a : ℕ) (ha : a ≤ b) (tail : List (Stage b)) :
    emitPhases b a ha tail = (phases b a ha ++ tail, 1 + 5*a + 5*(a+1).choose 2) := by
  induction a generalizing tail with
  | zero => simp [emitPhases, phases]
  | succ a ih =>
    simp only [emitPhases, emitStrides_spec, ih, phases, List.append_assoc,
      Nat.choose_succ_succ (a+1) 1, Nat.choose_one_right, Nat.reduceSucc, Prod.mk.injEq, true_and]
    omega

/-- Complete costed sorting subroutine, including the linear-time generation
of all comparator layers. -/
def scanSort (hw : 2 ≤ w) (incident : ℕ → Bool) (v : Fin (2^d))
    (current : Wires h (Slot w)) : Scan h w :=
  if h+d = 0 then ⟨current, true, 1⟩
  else
    let stages := emitPhases (h+d) (h+d) le_rfl []
    let run := scanStages hw incident v stages.1 current
    ⟨run.block, run.ok, stages.2 + run.steps + 1⟩

@[simp] theorem scanSort_block (hw : 2 ≤ w) (incident : ℕ → Bool) (v : Fin (2^d))
    (current : Wires h (Slot w)) :
    (scanSort hw incident v current).block =
      (scanStages hw incident v (phases (h+d) (h+d) le_rfl) current).block := by
  by_cases hb : h+d = 0
  · obtain ⟨rfl, rfl⟩ : h = 0 ∧ d = 0 := by omega
    rfl
  · simp only [scanSort, hb, ite_false, emitPhases_spec, List.append_nil]

@[simp] theorem scanSort_ok (hw : 2 ≤ w) (incident : ℕ → Bool) (v : Fin (2^d))
    (current : Wires h (Slot w)) :
    (scanSort hw incident v current).ok =
      (scanStages hw incident v (phases (h+d) (h+d) le_rfl) current).ok := by
  by_cases hb : h+d = 0
  · obtain ⟨rfl, rfl⟩ : h = 0 ∧ d = 0 := by omega
    rfl
  · simp only [scanSort, hb, ite_false, emitPhases_spec, List.append_nil]

private theorem layers_ge_phase (b : ℕ) : b ≤ (b+1).choose 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.choose_succ_succ (b+1) 1, Nat.choose_one_right]
    exact Nat.le_add_right ..

/-- All parsing, address computations, comparator applications and public
schedule generation in the sorting subroutine have a uniform word bound. -/
theorem scanSort_cost (hw : 2 ≤ w) (incident : ℕ → Bool) (v : Fin (2^d))
    (current : Wires h (Slot w)) :
    (scanSort hw incident v current).steps ≤
      1 + (h+d+1).choose 2 * (2^h * (1024*(w+1)) + 9) := by
  by_cases hb : h+d = 0
  · obtain ⟨rfl, rfl⟩ : h = 0 ∧ d = 0 := by omega
    simp [scanSort]
  · let L := (h+d+1).choose 2
    have hL : h+d ≤ L := layers_ge_phase (h+d)
    have hwork := sortScan_cost hw incident v current
    have hscale : 1 ≤ 2^h * (w+1) := Nat.mul_pos (Nat.two_pow_pos h) (Nat.succ_pos _)
    have hslack : 2^h * (1000*(w+1)) + 9 + 12 ≤ 2^h * (1024*(w+1)) + 9 := by
      rw [Nat.mul_left_comm (2^h) 1000, Nat.mul_left_comm (2^h) 1024]
      omega
    have hmain := Nat.mul_le_mul_left L hslack
    rw [Nat.mul_add L _ 12] at hmain
    simp only [scanSort, hb, ite_false, emitPhases_spec, List.append_nil]
    change _ ≤ 1 + L * (2^h * (1024*(w+1)) + 9)
    change _ ≤ 1 + L * (2^h * (1000*(w+1)) + 9) at hwork
    change 1 + 5*(h+d) + 5*L + _ + 1 ≤ _
    omega

end RAMSort

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMSuccessorDecodeCost
section
/-!
# Word work to decode a successor message

The successor field of Lemma 10.1 comprises three control words and a five-word
record. The validator scans each word into a register once. It returns the parsed
successor together with a flag for equality with the canonical eight registers.
This separates parsing from rejection, including when the input is a clamped field.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSerialization

open BurstRAM RAMSort

variable {w cap : ℕ}

private def scanFieldWord (b : Fin (8 * w) → Bool) (i : Fin 8) : Word w × ℕ :=
  scanWord fun j ↦ b (finProdFinEquiv (i, j))

private theorem scanFieldWord_value (b : Fin (8 * w) → Bool) (i : Fin 8) :
    (scanFieldWord b i).1 = (arrayBits 8 w).symm b i := by
  rw [scanFieldWord, scanWord_eq]
  apply (wordBits w).injective
  funext j
  rw [Equiv.apply_symm_apply, ← arrayBits_at, Equiv.apply_symm_apply]

/-- Each scan returns its word and operation count. The eight register writes are
charged once when saving the results. -/
private def scanEight (b : Fin (8 * w) → Bool) : (Fin 8 → Word w) × ℕ :=
  let f₀ := scanFieldWord b 0
  let f₁ := scanFieldWord b 1
  let f₂ := scanFieldWord b 2
  let f₃ := scanFieldWord b 3
  let f₄ := scanFieldWord b 4
  let f₅ := scanFieldWord b 5
  let f₆ := scanFieldWord b 6
  let f₇ := scanFieldWord b 7
  (![f₀.1, f₁.1, f₂.1, f₃.1, f₄.1, f₅.1, f₆.1, f₇.1],
    f₀.2 + f₁.2 + f₂.2 + f₃.2 + f₄.2 + f₅.2 + f₆.2 + f₇.2 + 8)

private theorem scanEight_value (b : Fin (8 * w) → Bool) :
    (scanEight b).1 = (arrayBits 8 w).symm b := by
  funext i
  fin_cases i <;> apply scanFieldWord_value

private def checkEight (a c : Fin 8 → Word w) : Bool :=
  (List.finRange 8).all fun i ↦ decide (a i = c i)

private theorem checkEight_valid (a c : Fin 8 → Word w) :
    checkEight a c = true ↔ a = c := by
  simp [checkEight, funext_iff]

/-- Parse the saved control and record fields and compare with the canonical words.
Allow 24 operations for dispatch (status, cost cap and up to three record tags)
and copying the payload. Allow 24 for forming the canonical control and record
words. Comparing eight registers costs at most six operations per register
(loop test, advance, two loads, equality and branch) plus the final test.
Returning the successor and flag costs two more writes. -/
def scanSuccessor (hw : 2 ≤ w) (hc : cap < 2 ^ w) (b : Fin (8 * w) → Bool) :
    (Successor w cap × Bool) × ℕ :=
  let saved := scanEight b
  let f := successorFormat hw hc
  let parsed := f.parse saved.1
  ((parsed, checkEight saved.1 (f.words parsed)), saved.2 + 24 + 24 + (6 * 8 + 1) + 2)

theorem scanSuccessor_value (hw : 2 ≤ w) (hc : cap < 2 ^ w) (b : Fin (8 * w) → Bool) :
    (scanSuccessor hw hc b).1.1 = (successorFormat hw hc).parse ((arrayBits 8 w).symm b) := by
  simp only [scanSuccessor, scanEight_value]

theorem scanSuccessor_valid (hw : 2 ≤ w) (hc : cap < 2 ^ w) (b : Fin (8 * w) → Bool) :
    (scanSuccessor hw hc b).1.2 = true ↔
      b = (successorFormat hw hc).encode ((successorFormat hw hc).parse ((arrayBits 8 w).symm b)) := by
  simp only [scanSuccessor, scanEight_value, checkEight_valid, Format.encode]
  exact (arrayBits 8 w).symm_apply_eq

theorem scanSuccessor_cost (hw : 2 ≤ w) (hc : cap < 2 ^ w) (b : Fin (8 * w) → Bool) :
    (scanSuccessor hw hc b).2 ≤ 224 * (w + 1) := by
  simp only [scanSuccessor, scanEight, scanFieldWord, scanWord_steps]
  omega

end RAMSerialization

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeInputFields
section
/-!
# Reading fixed-width fields with a finite stack control

The reader consumes one unary count mark and one input bit at a time. It
collects the bits in reverse order and restores them to their destination in
a second pass. Both passes use the same finite control at every input length.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputReader

open Routine

/-- Fixed-width fields following the prefix on a site tape, namely the address, four-bit
header, and incident vector. -/
inductive Field where
  | address | header | incident
  deriving DecidableEq

/-- Select the unary width counter for the address, header, or incident vector. -/
def Field.counter : Field → InputPort
  | .address => .addressCount
  | .header => .count
  | .incident => .incidentCount

/-- Select the stack on which the reader deposits the requested field. -/
def Field.output : Field → InputPort
  | .address => .address
  | .header => .header
  | .incident => .incident

private def copyBit :=
  popCase InputPort.input (Routine.halt false) (Routine.push .tmp false) (Routine.push .tmp true)

/-- Consume one input bit per true width mark, pushing the bits onto a temporary stack in
reverse order. -/
def collect (f : Field) :=
  popLoop f.counter (fun _ => true) (Routine.halt false) copyBit

/-- Move the collected field bits from the temporary stack to their output stack in original
order. -/
def restore (f : Field) :=
  popLoop .tmp (fun _ => true) (Routine.push f.output false) (Routine.push f.output true)

/-- Read one fixed-width field by collecting its bits and then restoring their order. -/
def readField (f : Field) := (collect f).followedBy (restore f)

/-- The unrelated registers are carried through all field instructions. -/
private def frame (s : Stacks InputPort) (f : Field) (input count tmp output : List Bool) :
    Stacks InputPort := fun j =>
  if j = .input then input else if j = f.counter then count else
    if j = .tmp then tmp else if j = f.output then output else s j

private theorem frame_eq (s : Stacks InputPort) (f : Field) :
    frame s f (s .input) (s f.counter) (s .tmp) (s f.output) = s := by
  funext j
  cases j <;> cases f <;> rfl

private theorem write_in (s : Stacks InputPort) (f : Field) (x c t o x' : List Bool) :
    Function.update (frame s f x c t o) .input x' = frame s f x' c t o := by
  funext j
  cases j <;> cases f <;> rfl

private theorem write_count (s : Stacks InputPort) (f : Field) (x c t o c' : List Bool) :
    Function.update (frame s f x c t o) f.counter c' = frame s f x c' t o := by
  funext j
  cases j <;> cases f <;> rfl

private theorem write_tmp (s : Stacks InputPort) (f : Field) (x c t o t' : List Bool) :
    Function.update (frame s f x c t o) .tmp t' = frame s f x c t' o := by
  funext j
  cases j <;> cases f <;> rfl

private theorem write_out (s : Stacks InputPort) (f : Field) (x c t o o' : List Bool) :
    Function.update (frame s f x c t o) f.output o' = frame s f x c t o' := by
  funext j
  cases j <;> cases f <;> rfl

private theorem at_count (s : Stacks InputPort) (f : Field) (x c t o : List Bool) :
    frame s f x c t o f.counter = c := by cases f <;> rfl

private theorem at_tmp (s : Stacks InputPort) (f : Field) (x c t o : List Bool) :
    frame s f x c t o .tmp = t := by cases f <;> rfl

private theorem at_out (s : Stacks InputPort) (f : Field) (x c t o : List Bool) :
    frame s f x c t o f.output = o := by cases f <;> rfl

private theorem copyBit_runs (s : Stacks InputPort) (f : Field) (b : Bool) (x c t o : List Bool) :
    copyBit.Runs 2 (frame s f (b::x) c t o) (frame s f x c (b::t) o) := by
  have put := runs_push InputPort.tmp b (frame s f x c t o)
  rw [at_tmp, write_tmp] at put
  have hi : frame s f (b::x) c t o .input = b :: x := rfl
  cases b with
  | false => exact runs_popCase_false InputPort.input _ _ _ hi (by rw [write_in]; exact put)
  | true => exact runs_popCase_true InputPort.input _ _ _ hi (by rw [write_in]; exact put)

private theorem collect_runs (s : Stacks InputPort) (f : Field) (xs suffix t o : List Bool) :
    (collect f).Runs (3*xs.length+1) (frame s f (xs++suffix) (List.replicate xs.length true) t o)
      (frame s f suffix [] (xs.reverse ++ t) o) := by
  induction xs generalizing t with
  | nil =>
    exact Runs.popLoop_empty f.counter (fun _ => true) (Routine.halt false) copyBit (at_count s f suffix [] t o)
  | cons b bs ih =>
    let c := List.replicate bs.length true
    let x := bs ++ suffix
    have h := Runs.popLoop_true_continue (mid := frame s f x c (b::t) o) (n := 2) f.counter (fun _ => true) (Routine.halt false) copyBit
      (at_count s f (b::x) (true::c) t o) rfl
      (by rw [write_count]; exact copyBit_runs s f b x c t o) (ih (b::t))
    simpa [collect, c, x, List.replicate_succ, List.reverse_cons, List.append_assoc,
      Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

private theorem restore_runs (s : Stacks InputPort) (f : Field) (x c t o : List Bool) :
    (restore f).Runs (2*t.length+1) (frame s f x c t o) (frame s f x c [] (t.reverse++o)) := by
  induction t generalizing o with
  | nil => exact Runs.popLoop_empty .tmp (fun _ => true) (Routine.push f.output false) (Routine.push f.output true) (at_tmp s f x c [] o)
  | cons b bs ih =>
    have put : (Routine.push f.output b).Runs 1 (frame s f x c bs o) (frame s f x c bs (b::o)) := by
      rw [← write_out s f x c bs o (b::o)]
      have hs : StackStep (Routine.push f.output b).standalone (some ()) (frame s f x c bs o)
          none (Function.update (frame s f x c bs o) f.output (b :: frame s f x c bs o f.output)) :=
        .push rfl
      rw [at_out] at hs
      exact .cons hs (.nil ..)
    have h := Runs.popLoop_continue (mid := frame s f x c bs (b::o)) (n := 1) InputPort.tmp (fun _ => true) (Routine.push f.output false) (Routine.push f.output true)
      (at_tmp s f x c (b::bs) o) rfl (by rw [write_tmp]; cases b <;> exact put) (ih (b::o))
    simpa [restore, List.reverse_cons, List.append_assoc, Nat.mul_succ, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm] using h

/-- Deterministic stack update after a field has been read. -/
def fieldResult (s : Stacks InputPort) (f : Field) (data suffix : List Bool) : Stacks InputPort :=
  Function.update (Function.update (Function.update s .input suffix) f.counter []) f.output (data ++ s f.output)

/-- One counter mark and one input bit are consumed in three stack steps,
then two steps restore each bit to its original order. -/
theorem readField_runs (s : Stacks InputPort) (f : Field) (data suffix : List Bool)
    (hin : s .input = data ++ suffix) (hc : s f.counter = List.replicate data.length true)
    (ht : s .tmp = []) :
    (readField f).Runs (5*data.length+2) s (fieldResult s f data suffix) := by
  have h₁ := collect_runs s f data suffix [] (s f.output)
  simp only [List.append_nil] at h₁
  have h₂ := restore_runs s f suffix [] data.reverse (s f.output)
  simp only [List.length_reverse, List.reverse_reverse] at h₂
  have hs := frame_eq s f
  rw [hin, hc, ht] at hs
  have he : frame s f suffix [] [] (data ++ s f.output) = fieldResult s f data suffix := by
    funext i
    cases f <;> cases i <;> first | rfl | exact ht.symm
  rw [hs] at h₁
  rw [he] at h₂
  exact (show 3*data.length+1+(2*data.length+1) = 5*data.length+2 by omega) ▸ h₁.followedBy h₂

/-- A zero padding bit consumes a pop and a return. A one in this region
executes a rejecting halt. -/
def padding := popLoop InputPort.input (fun _ => true) Routine.ret (Routine.halt false)

theorem padding_runs (s : Stacks InputPort) (n : ℕ) (hi : s .input = List.replicate n false) :
    padding.Runs (2*n+1) s (Function.update s .input []) := by
  induction n generalizing s with
  | zero =>
    change s .input = [] at hi
    have he : Function.update s .input [] = s := by rw [← hi]; exact Function.update_eq_self _ _
    rw [he]
    exact Runs.popLoop_empty InputPort.input _ _ _ hi
  | succ n ih =>
    rw [List.replicate_succ] at hi
    let t := Function.update s InputPort.input (List.replicate n false)
    have hh := Runs.popLoop_false_continue InputPort.input (fun _ => true) Routine.ret (Routine.halt false)
      hi rfl (runs_ret t) (ih t (Function.update_self ..))
    have he : Function.update t .input [] = Function.update s .input [] := by
      simp [t, Function.update_idem]
    rw [he] at hh
    exact (show 1+1+(2*n+1) = 2*(n+1)+1 by omega) ▸ hh

end RAMTape.InputReader

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PrimedInputRAMLayout
section
/-!
# The rectangle of primed input positions

Sections 9.2 and 11 fix two consecutive groups with the same literal program
prefix. Every row of the rectangle consists of that prefix, the site address,
four header and cut bits, the incident ports, and zero padding. Only a middle
cut bit at the first group or an existing send port is a branch location.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM

open RAMLayout RAMSerialization

/-- Lengths of the pair's supplied header arrays. -/
structure Lengths where
  /-- Number of bits in the index of each of the two consecutive groups. -/
  index : ℕ
  /-- Number of advice bits supplied in the pair's common header. -/
  advice : ℕ
  /-- Number of supplied cut bits on the incoming side of the first group. -/
  leftCut : ℕ
  /-- Number of shared cut bits chosen between the first and second groups. -/
  middleCut : ℕ
  /-- Number of supplied cut bits on the outgoing side of the second group. -/
  rightCut : ℕ
  /-- Number of header words reserved for each of the left and right cut arrays. -/
  cutCapacity : ℕ
  leftFit : leftCut ≤ cutCapacity
  rightFit : rightCut ≤ cutCapacity

/-- Public fixed offsets of one-bit-per-word header fields. -/
inductive Header (L : Lengths)
  | group (g : Fin 2) (i : Fin L.index)
  | advice (i : Fin L.advice)
  | leftCut (i : Fin L.leftCut)
  | rightCut (i : Fin L.rightCut)
  deriving DecidableEq

/-- Size of the reserved header in words. Three cut lengths precede two group indices, the
advice and two outer cut arrays. -/
def Header.count (L : Lengths) := 3 + 2*L.index + L.advice + 2*L.cutCapacity

/-- Physical word address of a supplied header bit, using one word per bit and the reserved
stride between the outer cuts. -/
def Header.address {L : Lengths} (j : Header L) : Fin (Header.count L) :=
  match j with
  | .group g i => ⟨3 + g.val * L.index + i.val, by
      rcases (show g.val = 0 ∨ g.val = 1 by have := g.isLt; omega) with hg | hg <;>
        simp [hg, Header.count] <;> omega⟩
  | .advice i => ⟨3 + 2*L.index + i.val, by unfold Header.count; omega⟩
  | .leftCut i => ⟨3 + 2*L.index + L.advice + i.val, by have := L.leftFit; unfold Header.count; omega⟩
  | .rightCut i => ⟨3 + 2*L.index + L.advice + L.cutCapacity + i.val, by have := L.rightFit; unfold Header.count; omega⟩

/-- Index a complete internal assignment, allowing every value on all
directed transcript bits as well as on the middle cut. -/
abbrev Internal (L : Lengths) (r H w : ℕ) :=
  (Fin L.middleCut) ⊕ (Fin 2 × RAMLayout.SharedBit r H w)

/-- A site in the pair of primed groups, identified by its group and its `r`-bit site index. -/
abbrev Site (r : ℕ) := Fin 2 × Fin (2^r)

/-- The five parts of a row, in the paper's order. -/
abbrev Field (P r H w pad : ℕ) :=
  Fin P ⊕ Fin r ⊕ Fin 4 ⊕ RAMLayout.Slot r H w ⊕ Fin pad

/-- One bit position in the input rectangle, specified by a group, a site and a field within
that site's row. -/
abbrev Cell (P r H w pad : ℕ) := Site r × Field P r H w pad

/-- The position within a row has exactly the arithmetic offset obtained by
concatenating its fields. -/
def fieldIndex (P r H w pad : ℕ) :
    Field P r H w pad ≃ Fin (P+(r+(4+(width r H w+pad)))) :=
  let ports := ((offset r H w).sumCongr (Equiv.refl (Fin pad))).trans finSumFinEquiv
  let header := ((Equiv.refl (Fin 4)).sumCongr ports).trans finSumFinEquiv
  let address := ((Equiv.refl (Fin r)).sumCongr header).trans finSumFinEquiv
  ((Equiv.refl (Fin P)).sumCongr address).trans finSumFinEquiv

/-- Row-major flattening for the two groups, all their sites and all their
bit positions. -/
def cellIndex (P r H w pad : ℕ) : Cell P r H w pad ≃
    Fin ((2 * 2^r) * (P+(r+(4+(width r H w+pad))))) :=
  (finProdFinEquiv.prodCongr (fieldIndex P r H w pad)).trans finProdFinEquiv

variable {P r H w pad : ℕ} {L : Lengths}

/-- Prefix and address are private literals. The only external probes in a
row position are a prescribed header read or a read at a chosen endpoint. -/
inductive Ref (L : Lengths) (r H w : ℕ)
  | literal (value : Bool)
  | header (j : Header L)
  | shared (b : Internal L r H w)

/-- Resolve the four bits following the address. Beyond a supplied field's
length the bit is a literal zero. -/
def headerRef (L : Lengths) (g : Fin 2) (v : Fin (2^r)) (i : Fin 4) : Ref L r H w :=
  match i.val with
  | 0 => if h : v.val < L.index then .header (.group g ⟨v.val,h⟩) else .literal false
  | 1 => if h : v.val < L.advice then .header (.advice ⟨v.val,h⟩) else .literal false
  | 2 => if g = 0 then
      if h : v.val < L.leftCut then .header (.leftCut ⟨v.val,h⟩) else .literal false
    else if h : v.val < L.middleCut then .shared (.inl ⟨v.val,h⟩) else .literal false
  | _ => if g = 0 then
      if h : v.val < L.middleCut then .shared (.inl ⟨v.val,h⟩) else .literal false
    else if h : v.val < L.rightCut then .header (.rightCut ⟨v.val,h⟩) else .literal false

/-- Resolve a row bit to a literal, a supplied header bit or an internal shared bit. Padding
and missing ports resolve to zero. -/
def cellRef (L : Lengths) (prefixBits : Fin P → Bool) (c : Cell P r H w pad) : Ref L r H w :=
  match c.2 with
  | .inl p => .literal (prefixBits p)
  | .inr (.inl a) => .literal (RAMSerialization.wordBits r c.1.2 a)
  | .inr (.inr (.inl i)) => headerRef L c.1.1 c.1.2 i
  | .inr (.inr (.inr (.inl port))) =>
    match hs : source (c.1.2, port) with
    | none => .literal false
    | some u => .shared (.inr (c.1.1, ⟨u, source_shared hs⟩))
  | .inr (.inr (.inr (.inr _))) => .literal false

/-- Read the Boolean value of a row reference using the supplied header and the assignment to
internal bits. -/
def Ref.value (hdr : Header L → Bool) (bits : Internal L r H w → Bool) : Ref L r H w → Bool
  | .literal b => b
  | .header j => hdr j
  | .shared j => bits j

/-- Only the outgoing middle-cut slot of group zero and existing send slots
are visited as binary branches during the first pass. -/
def cellOwner (L : Lengths) (c : Cell P r H w pad) : Bool :=
  match c.2 with
  | .inr (.inr (.inl j)) => decide (j = 3 ∧ c.1.1 = 0 ∧ c.1.2.val < L.middleCut)
  | .inr (.inr (.inr (.inl port))) => decide (IsSend (c.1.2, port))
  | _ => false

private def owner (hmid : L.middleCut ≤ 2^r) (b : Internal L r H w) : Cell P r H w pad :=
  match b with
  | .inl v => ((0, ⟨v.val, v.isLt.trans_le hmid⟩), .inr (.inr (.inl 3)))
  | .inr (g, port) => ((g, port.val.1), .inr (.inr (.inr (.inl port.val.2))))

private theorem owner_designated (hmid : L.middleCut ≤ 2^r) (b : Internal L r H w) :
    cellOwner L (owner (P := P) (pad := pad) hmid b) = true := by
  rcases b with v | ⟨g, port⟩
  · simp [owner, cellOwner, v.isLt]
  · simpa [owner, cellOwner] using port.property

private def ownerBit (c : {c : Cell P r H w pad // cellOwner L c = true}) : Internal L r H w := by
  rcases c with ⟨⟨⟨g,v⟩, p | (a | (i | (port | padbit)))⟩, hc⟩
  · simp [cellOwner] at hc
  · simp [cellOwner] at hc
  · simp [cellOwner] at hc
    exact .inl ⟨v.val,hc.2.2⟩
  · exact .inr (g, ⟨(v,port), by simpa [cellOwner] using hc⟩)
  · simp [cellOwner] at hc

/-- A bijection, including multiplicities, from the bits in (9.4) to the
exact cells where the first-pass RAM makes a branch. -/
def ownerEquiv (P pad : ℕ) (hmid : L.middleCut ≤ 2^r) :
    Internal L r H w ≃ {c : Cell P r H w pad // cellOwner L c = true} where
  toFun b := ⟨owner hmid b, owner_designated hmid b⟩
  invFun := ownerBit
  left_inv b := by
    rcases b with v | ⟨g, port⟩
    · rfl
    · rfl
  right_inv c := by
    rcases c with ⟨⟨⟨g,v⟩, p | (a | (i | (port | padbit)))⟩, hc⟩
    · simp [cellOwner] at hc
    · simp [cellOwner] at hc
    · obtain ⟨rfl,rfl,hv⟩ : i = 3 ∧ g = 0 ∧ v.val < L.middleCut := by simpa [cellOwner] using hc
      rfl
    · rfl
    · simp [cellOwner] at hc

/-- Physical cell that stores one chosen bit, for second-pass random access. -/
def chosenAddress (P pad : ℕ) (hmid : L.middleCut ≤ 2^r) (b : Internal L r H w) :=
  cellIndex P r H w pad ((ownerEquiv P pad hmid b).val)

end PrimedInputRAM

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ParseIncidenceCNF
section
/-! # Boolean clauses for the local incidence of an ordered parse

Each candidate production has one selection bit. Clauses require a root and both children
of each selected split, exclude ill-typed or conflicting events, and give every nonroot
production a parent. The clauses refer only to selection bits.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar

open HardnessCNF

variable {k : ℕ} {V H : Type*}

private noncomputable def positives (p : Fin k → Prop) : List (Literal k) := by
  classical exact ((List.finRange k).filter (fun i => decide (p i))).map (fun i => (i, true))

private noncomputable def whenClause (p : Prop) (c : List (Literal k)) : CNF k := by
  classical exact if p then [c] else []

private def targets (e : ParseEvent V H) : List (ℕ × ℕ × H) :=
  match e.production with
  | .inl _ => []
  | .inr (b, i, j) => [(e.start, b, i), (e.start + b + 1, e.layer - b - 1, j)]

private theorem mem_targets (e : ParseEvent V H) (l d : ℕ) (h : H) :
    (l, d, h) ∈ targets e ↔ e.Requests l d h := by
  rcases e with ⟨a, t, s, v | ⟨b,i,j⟩⟩ <;> simp [targets, ParseEvent.Requests]

/-- Clauses for a designated root and a finite enumeration of candidate productions. -/
noncomputable def incidenceCNF (event : Fin k → ParseEvent V H) (l d : ℕ) (h : H) : CNF k :=
  [positives (fun i => (event i).Matches l d h)] ++
    (List.finRange k).flatMap fun i =>
      whenClause (¬ (event i).WellFormed) [(i, false)] ++
      ((List.finRange k).flatMap fun j =>
        whenClause ((event i).start = (event j).start ∧ (event i).layer = (event j).layer ∧
          event i ≠ event j) [(i, false), (j, false)]) ++
      ((targets (event i)).map fun t =>
        (i, false) :: positives fun j => (event j).Matches t.1 t.2.1 t.2.2) ++
      whenClause (¬ (event i).Matches l d h) ((i, false) :: positives fun j =>
        (event j).Requests (event i).start (event i).layer (event i).state)

/-- The table whose events have selected flags. -/
noncomputable def selectedEvents (event : Fin k → ParseEvent V H) (x : Fin k → Bool) :
    Finset (ParseEvent V H) := by
  classical exact (Finset.univ.filter fun i => x i = true).image event

@[simp] theorem mem_selectedEvents (event : Fin k → ParseEvent V H) (x : Fin k → Bool)
    (e : ParseEvent V H) : e ∈ selectedEvents event x ↔ ∃ i, x i = true ∧ event i = e := by
  classical simp [selectedEvents]

private def satClause (x : Fin k → Bool) (c : List (Literal k)) : Prop :=
  ∃ a ∈ c, x a.1 = a.2

private theorem sat_positives (p : Fin k → Prop) (x : Fin k → Bool) :
    satClause x (positives p) ↔ ∃ i, p i ∧ x i = true := by
  classical simp [satClause, positives]

private theorem sat_cons_neg (i : Fin k) (c : List (Literal k)) (x : Fin k → Bool) :
    satClause x ((i, false) :: c) ↔ (x i = true → satClause x c) := by
  cases h : x i <;> simp [satClause, h]

private theorem sat_append (p q : CNF k) (x : Fin k → Bool) :
    Satisfies (p ++ q) x ↔ Satisfies p x ∧ Satisfies q x := by
  simp [Satisfies]; aesop

private theorem sat_flatMap {α : Type*} (s : List α) (f : α → CNF k) (x : Fin k → Bool) :
    Satisfies (s.flatMap f) x ↔ ∀ a ∈ s, Satisfies (f a) x := by
  simp [Satisfies]; aesop

private theorem sat_map {α : Type*} (s : List α) (f : α → List (Literal k))
    (x : Fin k → Bool) : Satisfies (s.map f) x ↔ ∀ a ∈ s, satClause x (f a) := by
  simp [Satisfies, satClause]

private theorem sat_single (c : List (Literal k)) (x : Fin k → Bool) :
    Satisfies [c] x ↔ satClause x c := by simp [Satisfies, satClause]

private theorem sat_when (p : Prop) (c : List (Literal k)) (x : Fin k → Bool) :
    Satisfies (whenClause p c) x ↔ (p → satClause x c) := by
  classical by_cases h : p <;> simp [whenClause, h, Satisfies, satClause]

/-- The satisfying assignments select exactly the locally valid tables with the given root. -/
theorem satisfies_incidenceCNF_iff (event : Fin k → ParseEvent V H) (l d : ℕ) (h : H)
    (x : Fin k → Bool) :
    Satisfies (incidenceCNF event l d h) x ↔ IsParseTable (selectedEvents event x) l d h := by
  classical
  simp only [incidenceCNF, sat_append, sat_flatMap, sat_map, sat_single, sat_when,
    sat_cons_neg, sat_positives, List.mem_finRange, true_implies]
  have empty : ¬ satClause x [] := by simp [satClause]
  constructor
  · rintro ⟨⟨r, hr, xr⟩, hy⟩
    constructor
    · exact ⟨event r, (mem_selectedEvents ..).mpr ⟨r, xr, rfl⟩, hr⟩
    · intro e he
      obtain ⟨i, xi, rfl⟩ := (mem_selectedEvents ..).mp he
      exact Classical.byContradiction fun hn => empty ((hy i).1.1.1 hn xi)
    · intro e he f hf hs ht
      obtain ⟨i, xi, rfl⟩ := (mem_selectedEvents ..).mp he
      obtain ⟨j, xj, rfl⟩ := (mem_selectedEvents ..).mp hf
      exact Classical.byContradiction fun hn => empty ((hy i).1.1.2 j ⟨hs, ht, hn⟩ xi xj)
    · intro e he a t v req
      obtain ⟨i, xi, rfl⟩ := (mem_selectedEvents ..).mp he
      obtain ⟨j, hj, xj⟩ := (hy i).1.2 (a,t,v) ((mem_targets ..).mpr req) xi
      exact ⟨event j, (mem_selectedEvents ..).mpr ⟨j, xj, rfl⟩, hj⟩
    · intro e he
      obtain ⟨i, xi, rfl⟩ := (mem_selectedEvents ..).mp he
      by_cases hr : (event i).Matches l d h
      · exact Or.inl hr
      · obtain ⟨j, hj, xj⟩ := (hy i).2 hr xi
        exact Or.inr ⟨event j, (mem_selectedEvents ..).mpr ⟨j, xj, rfl⟩, hj⟩
  · intro table
    obtain ⟨e, he, hr⟩ := table.root
    obtain ⟨i, xi, rfl⟩ := (mem_selectedEvents ..).mp he
    refine ⟨⟨i, hr, xi⟩, fun i => ?_⟩
    have mem (j : Fin k) (xj : x j = true) := (mem_selectedEvents event x (event j)).mpr ⟨j, xj, rfl⟩
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro hn xi
      exact (hn (table.typed _ (mem _ xi))).elim
    · rintro j ⟨hs, ht, hn⟩ xi xj
      exact (hn (table.unique _ (mem _ xi) _ (mem _ xj) hs ht)).elim
    · rintro ⟨a,t,v⟩ hreq xi
      obtain ⟨f, hf, hm⟩ := table.children _ (mem _ xi) a t v ((mem_targets ..).mp hreq)
      obtain ⟨j, xj, rfl⟩ := (mem_selectedEvents ..).mp hf
      exact ⟨j, hm, xj⟩
    · intro hn xi
      obtain ⟨f, hf, hr⟩ := (table.parent _ (mem _ xi)).resolve_left hn
      obtain ⟨j, xj, rfl⟩ := (mem_selectedEvents ..).mp hf
      exact ⟨j, hr, xj⟩



@[simp] private theorem literalCount_zero : literalCount ([] : CNF k) = 0 := rfl

@[simp] private theorem literalCount_singleton (c : List (Literal k)) : literalCount [c] = c.length := by
  simp [literalCount]

private theorem literalCount_append (p q : CNF k) :
    literalCount (p ++ q) = literalCount p + literalCount q := by
  simp [literalCount]

private theorem literalCount_flatMap_le {α : Type*} (xs : List α) (f : α → CNF k) (M : ℕ)
    (h : ∀ a ∈ xs, literalCount (f a) ≤ M) :
    literalCount (xs.flatMap f) ≤ xs.length * M := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a List.mem_cons_self
    have hx := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simpa [literalCount_append, Nat.succ_mul, Nat.add_comm] using Nat.add_le_add ha hx

private theorem positives_length_le (p : Fin k → Prop) : (positives p).length ≤ k := by
  classical
  simp only [positives, List.length_map]
  simpa using List.length_filter_le (fun i => decide (p i)) (List.finRange k)

private theorem when_count_le (p : Prop) (c : List (Literal k)) :
    literalCount (whenClause p c) ≤ c.length := by
  classical by_cases h : p <;> simp [whenClause, h]

private theorem child_count_le (e : ParseEvent V H) (i : Fin k)
    (p : ℕ × ℕ × H → Fin k → Prop) :
    literalCount ((targets e).map fun t => (i, false) :: positives (p t)) ≤ 2 * (k + 1) := by
  cases he : e.production with
  | inl _ => simp [targets, he]
  | inr v =>
    obtain ⟨b, j, j'⟩ := v
    simp only [targets, he, List.map_cons, List.map_nil, literalCount, List.length_cons,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    have h₁ := positives_length_le (p (e.start, b, j))
    have h₂ := positives_length_le (p (e.start + b + 1, e.layer - b - 1, j'))
    omega

/-- Quadratic bound on the number of literal occurrences read by the query program. -/
theorem literalCount_incidenceCNF_le (event : Fin k → ParseEvent V H) (l d : ℕ) (h : H) :
    literalCount (incidenceCNF event l d h) ≤ k + k * (5 * k + 4) := by
  classical
  rw [incidenceCNF, literalCount_append, literalCount_singleton]
  apply Nat.add_le_add (positives_length_le _)
  refine (literalCount_flatMap_le _ _ (5 * k + 4) ?_).trans (by simp)
  intro i _
  simp only [literalCount_append]
  have h₁ := when_count_le (¬ (event i).WellFormed) [(i, false)]
  have h₂ := literalCount_flatMap_le (List.finRange k) (fun j =>
    whenClause ((event i).start = (event j).start ∧ (event i).layer = (event j).layer ∧
      event i ≠ event j) [(i, false), (j, false)]) 2
      (fun j _ => when_count_le _ _)
  have h₃ := child_count_le (event i) i (fun t j => (event j).Matches t.1 t.2.1 t.2.2)
  have h₄ := when_count_le (¬ (event i).Matches l d h) ((i, false) :: positives fun j =>
    (event j).Requests (event i).start (event i).layer (event i).state)
  have h₅ := positives_length_le (fun j => (event j).Requests (event i).start
    (event i).layer (event i).state)
  simp only [List.length_cons, List.length_nil, List.length_finRange] at h₁ h₂ h₄
  omega

private theorem length_flatMap_le {α β : Type*} (xs : List α) (f : α → List β) (M : ℕ)
    (h : ∀ a ∈ xs, (f a).length ≤ M) : (xs.flatMap f).length ≤ xs.length * M := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hx := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simpa [Nat.succ_mul, Nat.add_comm] using Nat.add_le_add (h a List.mem_cons_self) hx

private theorem when_length_le (p : Prop) (c : List (Literal k)) : (whenClause p c).length ≤ 1 := by
  classical by_cases h : p <;> simp [whenClause, h]

/-- Guarding each clause costs at most this many extra literals. -/
theorem length_incidenceCNF_le (event : Fin k → ParseEvent V H) (l d : ℕ) (h : H) :
    (incidenceCNF event l d h).length ≤ 1 + k * (k + 4) := by
  classical
  rw [incidenceCNF, List.length_append]
  apply Nat.add_le_add_left
  refine (length_flatMap_le _ _ (k + 4) ?_).trans (by simp)
  intro i _
  simp only [List.length_append, List.length_map]
  have h₁ := when_length_le (¬ (event i).WellFormed) [(i, false)]
  have h₂ := length_flatMap_le (List.finRange k) (fun j =>
    whenClause ((event i).start = (event j).start ∧ (event i).layer = (event j).layer ∧
      event i ≠ event j) [(i, false), (j, false)]) 1
      (fun j _ => when_length_le _ _)
  have h₃ : (targets (event i)).length ≤ 2 := by
    cases he : (event i).production with
    | inl _ => simp [targets, he]
    | inr v => obtain ⟨b,u,v⟩ := v; simp [targets, he]
  have h₄ := when_length_le (¬ (event i).Matches l d h) ((i, false) :: positives fun j =>
    (event j).Requests (event i).start (event i).layer (event i).state)
  simp only [List.length_finRange, Nat.mul_one] at h₂
  omega

end ParseGrammar

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ParseTreeBits
section
/-! # Parsimonious Boolean encoding of an ordered parse

The flags selected by a satisfying assignment are precisely the occurrences of
one tree. Conversely, the characteristic function of a tree's occurrences
satisfies every incidence clause. Thus summation over accepted Boolean witnesses
counts each ordered tree exactly once.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar.EventCode

variable (V H : Type*) [Fintype V] [Fintype H] (D : ℕ) (d : Fin D) (h : H)

/-- The finite Boolean word recording exactly the occurrences of the parse. -/
noncomputable def treeBits (t : OrderedParse V H d.val) :
    Fin (Fintype.card (EventCode V H D)) → Bool :=
  (selectedEquiv V H D).symm ⟨t.events 0 h, fun e he => by
    have hb := t.event_bounds 0 h he
    have hd := d.isLt
    exact e.bounded_of_wellFormed ((t.events_isParseTable 0 h).typed e he) (by omega) (by omega)⟩

@[simp] theorem selected_treeBits (t : OrderedParse V H d.val) :
    selected V H D (treeBits V H D d h t) = t.events 0 h :=
  congrArg Subtype.val ((selectedEquiv V H D).apply_symm_apply _)

theorem treeBits_satisfies (t : OrderedParse V H d.val) :
    HardnessCNF.Satisfies (incidenceCNF (enumerate V H D) 0 d.val h) (treeBits V H D d h t) := by
  apply (satisfies_incidenceCNF_iff ..).mpr
  change IsParseTable (selected V H D (treeBits V H D d h t)) 0 d.val h
  rw [selected_treeBits]
  exact t.events_isParseTable 0 h

private theorem unique_tree
    (x : {x // HardnessCNF.Satisfies (incidenceCNF (enumerate V H D) 0 d.val h) x}) :
    ∃! t : OrderedParse V H d.val, t.events 0 h = selected V H D x.1 :=
  ((satisfies_incidenceCNF_iff ..).mp x.2).existsUnique_parse

/-- For a fixed root degree and state, the accepting words are in bijection
with the ordered parse trees. -/
noncomputable def satisfyingEquiv :
    {x // HardnessCNF.Satisfies (incidenceCNF (enumerate V H D) 0 d.val h) x} ≃
      OrderedParse V H d.val where
  toFun x := (unique_tree V H D d h x).exists.choose
  invFun t := ⟨treeBits V H D d h t, treeBits_satisfies V H D d h t⟩
  left_inv x := by
    apply Subtype.ext
    apply (selectedEquiv V H D).injective
    apply Subtype.ext
    rw [selectedEquiv_apply, selectedEquiv_apply, selected_treeBits]
    exact (unique_tree V H D d h x).exists.choose_spec
  right_inv t := by
    let x := (⟨treeBits V H D d h t, treeBits_satisfies V H D d h t⟩ :
      {x // HardnessCNF.Satisfies (incidenceCNF (enumerate V H D) 0 d.val h) x})
    exact (unique_tree V H D d h x).unique (unique_tree V H D d h x).exists.choose_spec
      (selected_treeBits V H D d h t).symm

theorem events_satisfyingEquiv
    (x : {x // HardnessCNF.Satisfies (incidenceCNF (enumerate V H D) 0 d.val h) x}) :
    (satisfyingEquiv V H D d h x).events 0 h = selected V H D x.val :=
  (unique_tree V H D d h x).exists.choose_spec

end ParseGrammar.EventCode

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SectorSpeeds
section
/-!
# Directional speeds on an affine sector

In Section 4.1 of *VP and VNP differ over every field*, the sector map takes
affine segments to constant-speed geodesics. The distance per unit step in
a direction is independent of the step length. Fraction transport toward a
point beyond a second interior base point shows that the speed is independent
of the base point as well.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Set
open scoped Topology

variable {D : Set (ℝ × ℝ)} {X : Type*} [PseudoMetricSpace X] {H : (ℝ × ℝ) → X}

/-- A sufficiently short positive step from an interior point stays in the domain. -/
theorem exists_positive_step_mem {p : ℝ × ℝ} (hp : p ∈ interior D) (v : ℝ × ℝ) :
    ∃ t : ℝ, 0 < t ∧ p + t • v ∈ D := by
  have hc : Continuous (fun t : ℝ ↦ p + t • v) := by fun_prop
  have hN : (fun t : ℝ ↦ p + t • v) ⁻¹' D ∈ 𝓝 0 := by
    apply hc.continuousAt.preimage_mem_nhds
    simpa using mem_interior_iff_mem_nhds.mp hp
  obtain ⟨r, hr, hrD⟩ := exists_Ico_subset_of_mem_nhds hN (exists_gt 0)
  exact ⟨r / 2, by linarith, hrD ⟨by linarith, by linarith⟩⟩

variable (hD : Convex ℝ D) (ht : FractionTransport X)
  (hH : ∀ {x y}, x ∈ D → y ∈ D → ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
    AtFraction (H x) (H y) t (H ((1 - t) • x + t • y)))

private def RadialSpeedAt (D : Set (ℝ × ℝ)) (H : (ℝ × ℝ) → X) (p v : ℝ × ℝ) (a : ℝ) : Prop :=
  ∀ (t : ℝ), 0 < t → p + t • v ∈ D → dist (H p) (H (p + t • v)) = t * a

include hH in
private theorem radial_distance_mul {p v : ℝ × ℝ} (hp : p ∈ D) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) (hy : p + t • v ∈ D) :
    t * dist (H p) (H (p + s • v)) = s * dist (H p) (H (p + t • v)) := by
  have htpos : 0 < t := hs.trans_le hst
  have hr := (hH hp hy (div_nonneg hs.le htpos.le) ((div_le_one htpos).mpr hst)).1
  have heq : (1 - s / t) • p + (s / t) • (p + t • v) = p + s • v := by
    match_scalars <;> field_simp
    all_goals ring
  rw [heq] at hr
  rw [hr]
  field_simp

include hH in
private theorem exists_local_speed {p : ℝ × ℝ} (hp : p ∈ interior D) (v : ℝ × ℝ) :
    ∃ a, RadialSpeedAt D H p v a := by
  obtain ⟨r, hr, hrD⟩ := exists_positive_step_mem hp v
  refine ⟨dist (H p) (H (p + r • v)) / r, fun t ht' htv ↦ ?_⟩
  rw [← mul_div_assoc, eq_div_iff hr.ne']
  rcases le_total t r with h | h
  · simpa only [mul_comm (dist _ _) r] using radial_distance_mul hH (interior_subset hp) ht' h hrD
  · simpa only [mul_comm (dist _ _) r] using
      (radial_distance_mul hH (interior_subset hp) hr h htv).symm

include hD ht hH in
private theorem radial_speed_le {p q v : ℝ × ℝ} (hp : p ∈ interior D) (hq : q ∈ interior D)
    {a b : ℝ} (ha : RadialSpeedAt D H p v a) (hb : RadialSpeedAt D H q v b) : b ≤ a := by
  obtain ⟨r, hr, hrv⟩ := exists_positive_step_mem hp v
  obtain ⟨e, he, hze⟩ := exists_positive_step_mem hq (q - p)
  let z := q + e • (q - p)
  let k : ℝ := (1 + e)⁻¹
  have hden : 0 < 1 + e := by linarith
  have hk : 0 < k := inv_pos.mpr hden
  have hk' : k < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hqeq : (1 - k) • p + k • z = q := by
    dsimp [z, k]
    match_scalars <;> field_simp
    all_goals ring
  have hveq : (1 - k) • (p + r • v) + k • z = q + ((1 - k) * r) • v := by
    rw [← hqeq]
    module
  have hmem : q + ((1 - k) * r) • v ∈ D := hveq ▸
    hD hrv hze (sub_nonneg.mpr hk'.le) hk.le (by ring)
  have h := ht hk.le hk'.le (hH (interior_subset hp) hze hk.le hk'.le)
    (hH hrv hze hk.le hk'.le)
  rw [hqeq, hveq, dist_self, mul_zero, add_zero, ha r hr hrv,
    hb ((1 - k) * r) (mul_pos (sub_pos.mpr hk') hr) hmem, ← mul_assoc] at h
  exact (mul_le_mul_iff_right₀ (mul_pos (sub_pos.mpr hk') hr)).mp h

include hD ht hH in
/-- A single directional speed applies to all positive steps from all interior
base points, including steps that end on the boundary of the domain. -/
theorem exists_sector_speed {p : ℝ × ℝ} (hp : p ∈ interior D) :
    ∃ speed : (ℝ × ℝ) → ℝ, ∀ x ∈ interior D, ∀ (v : ℝ × ℝ) (t : ℝ),
      0 < t → x + t • v ∈ D → dist (H x) (H (x + t • v)) = t * speed v := by
  choose speed hs using fun v ↦ exists_local_speed hH hp v
  refine ⟨speed, fun x hx v t ht' htv ↦ ?_⟩
  obtain ⟨b, hb⟩ := exists_local_speed hH hx v
  have heq : b = speed v := le_antisymm (radial_speed_le hD ht hH hp hx (hs v) hb)
    (radial_speed_le hD ht hH hx hp hb (hs v))
  rw [← heq]
  exact hb t ht' htv

end WireGeometry

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SpectralSectorSeminorm
section
/-!
# The pullback seminorm of a spectral sector

In Section 4.1 the speeds of parallel affine segments agree at every
interior base point. The triangle inequality on a small translated triangle
gives subadditivity of the common speed. Reversing and rescaling small
segments gives absolute homogeneity. Moving endpoints towards an interior
point and taking a one-sided limit extends the distance formula to the
entire convex sector, including its boundary.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Filter Topology

variable {X : Type*} [PseudoMetricSpace X] {D : Set (ℝ × ℝ)} {H : (ℝ × ℝ) → X}

private theorem eventually_interior_step {p : ℝ × ℝ} (hp : p ∈ interior D) (v : ℝ × ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), p + t • v ∈ interior D := by
  have hc : Continuous (fun t : ℝ ↦ p + t • v) := by fun_prop
  have hlim : Tendsto (fun t : ℝ ↦ p + t • v) (𝓝[>] 0) (𝓝 p) := by
    simpa using (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  exact hlim (isOpen_interior.mem_nhds hp)

private theorem seminorm_of_sector_speed {p : ℝ × ℝ} (hp : p ∈ interior D)
    (speed : (ℝ × ℝ) → ℝ)
    (hs : ∀ x ∈ interior D, ∀ (v : ℝ × ℝ) (t : ℝ), 0 < t → x + t • v ∈ D →
      dist (H x) (H (x + t • v)) = t * speed v) :
    ∃ P : Seminorm ℝ (ℝ × ℝ), (P : (ℝ × ℝ) → ℝ) = speed := by
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hadd (v w : ℝ × ℝ) : speed (v + w) ≤ speed v + speed w := by
    obtain ⟨t, ht, hv, hvw⟩ := (hpos.and ((eventually_interior_step hp v).and
      (eventually_interior_step hp (v + w)))).exists
    have hpath : p + t • v + t • w = p + t • (v + w) := by module
    have hw := hs (p + t • v) hv w t ht (hpath ▸ interior_subset hvw)
    rw [hpath] at hw
    have htri := dist_triangle (H p) (H (p + t • v)) (H (p + t • (v + w)))
    rw [hs p hp v t ht (interior_subset hv), hw,
      hs p hp (v + w) t ht (interior_subset hvw), ← mul_add] at htri
    exact (mul_le_mul_iff_right₀ ht).mp htri
  have hzero : speed 0 = 0 := by
    have hz := hs p hp 0 1 zero_lt_one (by simpa using interior_subset hp)
    simpa using hz.symm
  have hsmul (r : ℝ) (v : ℝ × ℝ) : speed (r • v) = ‖r‖ * speed v := by
    obtain ⟨t, ht, hv⟩ := (hpos.and (eventually_interior_step hp (r • v))).exists
    have hbase := hs p hp (r • v) t ht (interior_subset hv)
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · have hend : p + t • (r • v) + (-(t * r)) • v = p := by module
      have he := hs (p + t • (r • v)) hv v (-(t * r)) (neg_pos.mpr (mul_neg_of_pos_of_neg ht hr))
        (by rw [hend]; exact interior_subset hp)
      rw [hend, dist_comm, hbase] at he
      rw [Real.norm_eq_abs, abs_of_neg hr]
      apply mul_left_cancel₀ ht.ne'
      linarith only [he]
    · simp [hzero]
    · have he := hs p hp v (t * r) (mul_pos ht hr) (by simpa [mul_smul] using interior_subset hv)
      rw [mul_smul, hbase, mul_assoc] at he
      rw [Real.norm_eq_abs, abs_of_pos hr]
      exact mul_left_cancel₀ ht.ne' he
  exact ⟨Seminorm.of speed hadd hsmul, rfl⟩

private theorem sector_distance_boundary (hD : Convex ℝ D)
    (hH : ∀ {x y}, x ∈ D → y ∈ D → ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
      AtFraction (H x) (H y) t (H ((1 - t) • x + t • y)))
    {p : ℝ × ℝ} (hp : p ∈ interior D) (P : Seminorm ℝ (ℝ × ℝ))
    (hi : ∀ x ∈ interior D, ∀ y ∈ D, dist (H x) (H y) = P (y - x))
    {x y : ℝ × ℝ} (hx : x ∈ D) (hy : y ∈ D) :
    dist (H x) (H y) = P (y - x) := by
  let f (t : ℝ) := dist (dist (H x) (H y)) ((1 - t) * P (y - x))
  let g (t : ℝ) := t * (dist (H x) (H p) + dist (H y) (H p))
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ g t := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
      with t ht ht'
    have htpos : 0 < t := ht
    have hs : 0 ≤ 1 - t := sub_nonneg.mpr ht'.le
    let u := (1 - t) • x + t • p
    let v := (1 - t) • y + t • p
    have hu : u ∈ interior D := hD.combo_self_interior_mem_interior hx hp hs htpos (by ring)
    have hv : v ∈ interior D := hD.combo_self_interior_mem_interior hy hp hs htpos (by ring)
    have hd := hi u hu v (interior_subset hv)
    have hsub : v - u = (1 - t) • (y - x) := by dsimp [v, u]; module
    rw [hsub, map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hs] at hd
    have hxu : dist (H x) (H u) = t * dist (H x) (H p) :=
      (hH hx (interior_subset hp) htpos.le ht'.le).1
    have hyv : dist (H y) (H v) = t * dist (H y) (H p) :=
      (hH hy (interior_subset hp) htpos.le ht'.le).1
    simpa only [f, g, hd, hxu, hyv, mul_add] using dist_dist_dist_le (H x) (H y) (H u) (H v)
  have hcf : Continuous f := by dsimp [f]; fun_prop
  have hcg : Continuous g := by dsimp [g]; fun_prop
  have h0 := le_of_tendsto_of_tendsto hcf.continuousWithinAt.tendsto hcg.continuousWithinAt.tendsto he
  exact dist_le_zero.mp (by simpa [f, g] using h0)

/-- The pullback distances of an affine geodesic parametrization on a convex
sector with nonempty interior are given by a single seminorm on the plane.
The conclusion includes pairs of boundary points. -/
theorem exists_sector_seminorm (hD : Convex ℝ D) (htr : FractionTransport X)
    (hH : ∀ {x y}, x ∈ D → y ∈ D → ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
      AtFraction (H x) (H y) t (H ((1 - t) • x + t • y)))
    {p : ℝ × ℝ} (hp : p ∈ interior D) :
    ∃ P : Seminorm ℝ (ℝ × ℝ), ∀ x ∈ D, ∀ y ∈ D, dist (H x) (H y) = P (y - x) := by
  obtain ⟨speed, hs⟩ := exists_sector_speed hD htr hH hp
  obtain ⟨P, hP⟩ := seminorm_of_sector_speed hp speed hs
  have hi (x : ℝ × ℝ) (hx : x ∈ interior D) (y : ℝ × ℝ) (hy : y ∈ D) :
      dist (H x) (H y) = P (y - x) := by
    have hv := hs x hx (y - x) 1 zero_lt_one (by simpa using hy)
    simpa [← hP] using hv
  exact ⟨P, fun _ hx _ hy ↦ sector_distance_boundary hD hH hp P hi hx hy⟩

end WireGeometry

end VPVNP
end Computability
end OAI
end
