-- Local amalgamation of OpenAI/math sources. Original notices follow.
import Mathlib.Data.List.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Order.WithBot
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic

-- SOURCE OAI.Computability.VPVNP.RAMMemory
section
/-!
# Memory checks in the distributed RAM transcript

In Lemma 10.1, the guessed values of external reads are checked using only the
previous record in address-sorted order. Initialization records are writes.
The chronological semantics below leaves memory unchanged on a read, and
checks the guessed value against the actual current memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMMemory

/-- Memory transcript operation, distinguished as a header initialization, an external read or
an external write. -/
inductive Kind where
  | init | read | write
  deriving DecidableEq

/-- Nonempty five-word records. Padding is represented by `none`. -/
structure Record (Word : Type*) where
  /-- Operation that produced this record, used to give header initialization priority over
  later probes. -/
  kind : Kind
  /-- External address to which this initialization or probe refers. -/
  address : ℕ
  /-- Word installed by an initialization or write, or the value claimed by a read. -/
  value : Word
  /-- Cumulative cost at the start of the issuing call. Initialization records use their own
  address in this timestamp field. -/
  startCost : ℕ
  /-- Probe index within its issuing call, used with the start cost to order probes
  chronologically. -/
  ordinal : ℕ
  deriving DecidableEq

variable {Word : Type*}

/-- Initialization precedes every probe. Probes are ordered by the starting
cost of their call and their ordinal within that call. -/
def Record.timestamp (r : Record Word) : Lex (ℕ × Lex (ℕ × ℕ)) :=
  toLex (if r.kind = .init then 0 else 1, toLex (r.startCost, r.ordinal))

/-- The order of events in the RAM computation. -/
def Chronological (records : List (Record Word)) : Prop :=
  records.Pairwise fun x y => x.timestamp < y.timestamp

/-- Strict order of the nonempty keys in the sorted probe array. -/
def AddressSorted (records : List (Record Word)) : Prop :=
  records.Pairwise fun x y => x.address < y.address ∨
    x.address = y.address ∧ x.timestamp < y.timestamp

/-- Execute one probe. A read does not modify memory. -/
def afterRecord (mem : ℕ → Word) (r : Record Word) : ℕ → Word :=
  fun a => if r.kind = .read then mem a else Function.update mem r.address r.value a

/-- Correctness of the claimed read values under ordinary sequential RAM
execution from the given memory. Writes may overwrite any previous value. -/
def ReadsCorrect (mem : ℕ → Word) : List (Record Word) → Prop
  | [] => True
  | r :: rs => (r.kind = .read → r.value = mem r.address) ∧
      ReadsCorrect (afterRecord mem r) rs

variable [Zero Word]

/-- Previous value if the previous record addresses this cell, and zero
otherwise. This needs only the predecessor site's last record at a block edge. -/
def previousValue (previous : Option (Record Word)) (address : ℕ) : Word :=
  match previous with
  | none => 0
  | some r => if r.address = address then r.value else 0

/-- The local predecessor test on all reads of one block. -/
def PredecessorCheck (previous : Option (Record Word)) : List (Record Word) → Prop
  | [] => True
  | r :: rs => (r.kind = .read → r.value = previousValue previous r.address) ∧
      PredecessorCheck (some r) rs

private def atAddress (a : ℕ) (records : List (Record Word)) :=
  records.filter fun r => r.address == a

private def cellCheck (v : Word) : List (Record Word) → Prop
  | [] => True
  | r :: rs => (r.kind = .read → r.value = v) ∧
      cellCheck (if r.kind = .read then v else r.value) rs

omit [Zero Word] in
private theorem readsCorrect_iff_cells (mem : ℕ → Word) (records : List (Record Word)) :
    ReadsCorrect mem records ↔ ∀ a, cellCheck (mem a) (atAddress a records) := by
  induction records generalizing mem with
  | nil => simp [ReadsCorrect, atAddress, cellCheck]
  | cons r rs ih =>
    rw [ReadsCorrect, ih]
    have hsame : afterRecord mem r r.address =
        if r.kind = .read then mem r.address else r.value := by
      split <;> simp_all [afterRecord]
    have hother (a : ℕ) (ha : r.address ≠ a) : afterRecord mem r a = mem a := by
      simp [afterRecord, Function.update_of_ne ha.symm]
    constructor
    · rintro ⟨hread, htail⟩ a
      by_cases ha : r.address = a
      · subst a
        simpa [atAddress, cellCheck, hsame] using And.intro hread (htail r.address)
      · simpa [atAddress, ha, hother a ha] using htail a
    · intro hall
      have h := hall r.address
      simp [atAddress, cellCheck] at h
      refine ⟨h.1, fun a => ?_⟩
      by_cases ha : r.address = a
      · subst a
        simpa [hsame, atAddress] using h.2
      · simpa [atAddress, ha, hother a ha] using hall a

omit [Zero Word] in
/-- Sorting groups each address while preserving its complete probe history,
including intermediate reads. Strict timestamps prevent tie ambiguities. -/
private theorem address_histories_eq {chron sorted : List (Record Word)}
    (hp : chron.Perm sorted) (hc : Chronological chron) (hs : AddressSorted sorted) (a : ℕ) :
    atAddress a chron = atAddress a sorted := by
  let p := fun (r : Record Word) => r.address == a
  have hchron := hc.filter p
  have hsorted := hs.filter p
  have htime : (sorted.filter p).Pairwise fun x y => x.timestamp < y.timestamp := by
    apply hsorted.imp_of_mem
    intro x y hx hy hxy
    have hxa : x.address = a := by simpa [p] using (List.mem_filter.mp hx).2
    have hya : y.address = a := by simpa [p] using (List.mem_filter.mp hy).2
    simpa [hxa, hya] using hxy
  exact (hp.filter p).eq_of_pairwise (fun _ _ _ _ hxy hyx => (lt_asymm hxy hyx).elim)
    hchron htime

private theorem predecessorCheck_iff_sorted {previous : Option (Record Word)}
    {mem : ℕ → Word} {sorted : List (Record Word)} (hs : AddressSorted sorted)
    (hp : ∀ p ∈ previous, ∀ r ∈ sorted, p.address ≤ r.address)
    (hm : ∀ r ∈ sorted, mem r.address = previousValue previous r.address) :
    PredecessorCheck previous sorted ↔ ReadsCorrect mem sorted := by
  induction sorted generalizing previous mem with
  | nil => simp [PredecessorCheck, ReadsCorrect]
  | cons r rs ih =>
    obtain ⟨hr, htail⟩ := List.pairwise_cons.mp hs
    have hle (s : Record Word) (hsr : s ∈ rs) : r.address ≤ s.address :=
      (hr s hsr).elim le_of_lt (fun h => h.1.le)
    rw [PredecessorCheck, ReadsCorrect, hm r (List.mem_cons_self ..)]
    apply and_congr_right
    intro hread
    apply ih htail
    · simpa using hle
    · intro s hsr
      by_cases heq : r.address = s.address
      · rw [← heq]
        simp only [previousValue, afterRecord]
        by_cases hk : r.kind = .read
        · simpa [hk, hm r (List.mem_cons_self ..)] using (hread hk).symm
        · simp [hk]
      · have hzero : previousValue previous s.address = 0 := by
          cases previous with
          | none => rfl
          | some p =>
            have hpr := hp p (by simp) r (List.mem_cons_self ..)
            have hps : p.address ≠ s.address :=
              (lt_of_le_of_lt hpr (lt_of_le_of_ne (hle s hsr) heq)).ne
            simp [previousValue, hps]
        simp [afterRecord, Function.update_of_ne (Ne.symm heq), previousValue, heq,
          (hm s (List.mem_cons_of_mem _ hsr)).trans hzero]

/-- The neighboring-record tests on the actual sorted permutation accept
exactly the chronological histories whose read answers are correct. -/
theorem predecessorCheck_iff_readsCorrect {chron sorted : List (Record Word)}
    (hp : chron.Perm sorted) (hc : Chronological chron) (hs : AddressSorted sorted) :
    PredecessorCheck none sorted ↔ ReadsCorrect (fun _ => 0) chron := by
  rw [predecessorCheck_iff_sorted (mem := fun _ => 0) hs (by simp) (by simp [previousValue])]
  rw [readsCorrect_iff_cells, readsCorrect_iff_cells]
  exact forall_congr' fun a => by rw [address_histories_eq hp hc hs a]

/-- Successor messages suffice for blockwise checking, including the case
of an empty block. -/
theorem predecessorCheck_append (previous : Option (Record Word)) (xs ys : List (Record Word)) :
    PredecessorCheck previous (xs ++ ys) ↔
      PredecessorCheck previous xs ∧ PredecessorCheck (xs.getLast?.or previous) ys := by
  induction xs generalizing previous with
  | nil => simp [PredecessorCheck]
  | cons r rs ih =>
    rw [List.cons_append, PredecessorCheck, PredecessorCheck, ih]
    cases rs <;> simp [and_assoc, List.getLast?_cons]

/-- The initialization writes specified by the headers at addresses below S. -/
def initRecord (header : ℕ → Word) (a : ℕ) : Record Word := ⟨.init, a, header a, a, 0⟩

/-- Header initialization writes for the consecutive addresses from zero through `S - 1`,
listed in address order. -/
def initialRecords (S : ℕ) (header : ℕ → Word) : List (Record Word) :=
  (List.range S).map (initRecord header)

/-- External memory with the supplied header words below `S` and zero at every higher address. -/
def initialMemory (S : ℕ) (header : ℕ → Word) (a : ℕ) : Word :=
  if a < S then header a else 0

/-- Processing the synthetic initialization writes installs exactly the header
memory, retaining zero on all other addresses. -/
theorem readsCorrect_initialRecords_append (S : ℕ) (header : ℕ → Word)
    (probes : List (Record Word)) :
    ReadsCorrect (fun _ => 0) (initialRecords S header ++ probes) ↔
      ReadsCorrect (initialMemory S header) probes := by
  induction S generalizing probes with
  | zero =>
    have hz : initialMemory 0 header = fun _ => 0 := by funext a; simp [initialMemory]
    simp [initialRecords, hz]
  | succ S ih =>
    have hlist : initialRecords (S + 1) header = initialRecords S header ++ [initRecord header S] := by
      simp [initialRecords, List.range_succ]
    rw [hlist, List.append_assoc, List.singleton_append, ih, ReadsCorrect]
    have hmem : afterRecord (initialMemory S header) (initRecord header S) =
        initialMemory (S + 1) header := by
      funext a
      by_cases h : a = S
      · subst a
        simp [afterRecord, initRecord, initialMemory]
      · have hequiv : a < S + 1 ↔ a < S := by omega
        simp [afterRecord, initRecord, Function.update_of_ne h, initialMemory, hequiv]
    rw [hmem]
    simp [initRecord]

omit [Zero Word] in
theorem chronological_initialRecords_append {S : ℕ} {header : ℕ → Word}
    {probes : List (Record Word)} (ht : Chronological probes)
    (hprobe : ∀ r ∈ probes, r.kind ≠ .init) :
    Chronological (initialRecords S header ++ probes) := by
  apply List.pairwise_append.mpr
  refine ⟨?_, ht, ?_⟩
  · apply List.pairwise_map.mpr
    exact List.pairwise_lt_range.imp fun h => by
      simp [initRecord, Record.timestamp, Prod.Lex.toLex_lt_toLex, h]
  · intro r hr s hs
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
    simp [initRecord, Record.timestamp, Prod.Lex.toLex_lt_toLex, hprobe s hs]

/-- The nonempty key has four components: address, initialization priority,
starting cost, and ordinal. A padding record is larger than every such key. -/
def paddedKey : Option (Record Word) → WithTop (Lex (ℕ × Lex (ℕ × Lex (ℕ × ℕ))))
  | none => ⊤
  | some r => ↑(toLex (r.address, r.timestamp))

omit [Zero Word] in
theorem addressSorted_of_padded_sort {chron : List (Record Word)}
    {sorted : List (Option (Record Word))} (hp : chron.Perm (sorted.filterMap id))
    (hc : Chronological chron) (hs : sorted.Pairwise fun x y => paddedKey x ≤ paddedKey y) :
    AddressSorted (sorted.filterMap id) := by
  have hle : (sorted.filterMap id).Pairwise fun x y =>
      x.address < y.address ∨ x.address = y.address ∧ x.timestamp ≤ y.timestamp := by
    apply hs.filterMap id
    intro x y h s hx t hy
    change x = some s at hx
    change y = some t at hy
    subst x
    subst y
    simpa [paddedKey, Prod.Lex.toLex_le_toLex] using h
  have hn : (chron.map Record.timestamp).Nodup :=
    List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr (hc.imp fun h => h.ne))
  have hn' := (hp.map Record.timestamp).nodup_iff.mp hn
  have hne := List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp hn')
  exact (hle.and hne).imp fun ⟨hord, hd⟩ => hord.imp_right fun ⟨ha, ht⟩ =>
    ⟨ha, lt_of_le_of_ne ht hd⟩

/-- Validation after sorting and removing padding agrees with executing the
probes against the specified headers. The premises on the sort are its usual
permutation and non-strict ordering postconditions. -/
theorem padded_predecessorCheck_iff {S : ℕ} {header : ℕ → Word}
    {probes : List (Record Word)} {raw sorted : List (Option (Record Word))}
    (hrecords : (initialRecords S header ++ probes).Perm (raw.filterMap id))
    (hperm : raw.Perm sorted) (hsorted : sorted.Pairwise fun x y => paddedKey x ≤ paddedKey y)
    (ht : Chronological probes) (hprobe : ∀ r ∈ probes, r.kind ≠ .init) :
    PredecessorCheck none (sorted.filterMap id) ↔ ReadsCorrect (initialMemory S header) probes := by
  have hp := hrecords.trans (hperm.filterMap id)
  have hc := chronological_initialRecords_append (S := S) (header := header) ht hprobe
  exact (predecessorCheck_iff_readsCorrect hp hc (addressSorted_of_padded_sort hp hc hsorted)).trans
    (readsCorrect_initialRecords_append S header probes)

/-- The site validator scans its physical slots, including empties. Its
incoming predecessor field is the final physical slot of the preceding site. -/
def PaddedCheck (previous : Option (Record Word)) : List (Option (Record Word)) → Prop
  | [] => True
  | none :: rs => PaddedCheck none rs
  | some r :: rs => (r.kind = .read → r.value = previousValue previous r.address) ∧
      PaddedCheck (some r) rs

theorem paddedCheck_append (previous : Option (Record Word))
    (xs ys : List (Option (Record Word))) :
    PaddedCheck previous (xs ++ ys) ↔
      PaddedCheck previous xs ∧ PaddedCheck (xs.getLast?.getD previous) ys := by
  induction xs generalizing previous with
  | nil => simp [PaddedCheck]
  | cons r rs ih =>
    cases r with
    | none =>
      rw [List.cons_append, PaddedCheck, PaddedCheck, ih]
      simp [List.getLast?_cons]
    | some r =>
      rw [List.cons_append, PaddedCheck, PaddedCheck, ih]
      simp [List.getLast?_cons, and_assoc]

/-- In a sorted array a padding record cannot interrupt an address history. -/
theorem paddedCheck_iff_filter {sorted : List (Option (Record Word))}
    (hs : sorted.Pairwise fun x y => paddedKey x ≤ paddedKey y) (previous : Option (Record Word)) :
    PaddedCheck previous sorted ↔ PredecessorCheck previous (sorted.filterMap id) := by
  induction sorted generalizing previous with
  | nil => simp [PaddedCheck, PredecessorCheck]
  | cons r rs ih =>
    obtain ⟨hh, ht⟩ := List.pairwise_cons.mp hs
    cases r with
    | none =>
      have hempty : rs.filterMap id = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro x hx
        obtain ⟨r, hr, he⟩ := List.mem_filterMap.mp hx
        change r = some x at he
        subst r
        simpa [paddedKey] using hh _ hr
      rw [PaddedCheck, ih ht none, List.filterMap_cons_none (by rfl), hempty]
      rfl
    | some r => simp [PaddedCheck, PredecessorCheck, ih ht]

/-- Physical site checks, with actual empty slots, recover precisely the
valid RAM reads starting from the headers. -/
theorem paddedCheck_iff_readsCorrect {S : ℕ} {header : ℕ → Word}
    {probes : List (Record Word)} {raw sorted : List (Option (Record Word))}
    (hrecords : (initialRecords S header ++ probes).Perm (raw.filterMap id))
    (hperm : raw.Perm sorted) (hsorted : sorted.Pairwise fun x y => paddedKey x ≤ paddedKey y)
    (ht : Chronological probes) (hprobe : ∀ r ∈ probes, r.kind ≠ .init) :
    PaddedCheck none sorted ↔ ReadsCorrect (initialMemory S header) probes :=
  (paddedCheck_iff_filter hsorted none).trans
    (padded_predecessorCheck_iff hrecords hperm hsorted ht hprobe)

end RAMMemory

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMRecordOrder
section
/-!
# Deterministic comparison of complete RAM record slots

The sorting network moves a whole five-word record at each comparison.
The address and timestamp decide the primary order. When keys tie, the
kind and value distinguish the remaining payload using fields already in
the record. The unique empty slot sorts after every nonempty one.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMMemory

variable {Word : Type*}

/-- Tie-breaking rank of an initialization, read, or write in the sort order, numbered zero,
one, and two respectively. -/
def Kind.code : Kind → ℕ
  | .init => 0
  | .read => 1
  | .write => 2

private theorem kind_code_injective : Function.Injective Kind.code := by
  intro a b h
  cases a <;> cases b <;> simp_all [Kind.code]

/-- Physical record with the network's deterministic total order. -/
structure OrderedSlot (Word : Type*) where
  /-- Optional memory record at a sorting wire, with the empty option representing a padding
  slot. -/
  record : Option (Record Word)

/-- Lexicographic sorting key for an occupied slot, using address and timestamp followed by
kind rank and value. Padding sorts above every record. -/
def OrderedSlot.code (s : OrderedSlot Word) :
    WithTop (Lex (Lex (ℕ × Lex (ℕ × Lex (ℕ × ℕ))) × Lex (ℕ × Word))) :=
  match s.record with
  | none => ⊤
  | some r => ↑(toLex (toLex (r.address, r.timestamp), toLex (Kind.code r.kind, r.value)))

private theorem slot_code_injective : Function.Injective (@OrderedSlot.code Word) := by
  rintro ⟨a⟩ ⟨b⟩ h
  cases a with
  | none =>
    cases b <;> simp_all [OrderedSlot.code]
  | some r =>
    cases b with
    | none => simp [OrderedSlot.code] at h
    | some s =>
      simp [OrderedSlot.code, Record.timestamp] at h
      obtain ⟨⟨ha, _, hc, hj⟩, hk, hv⟩ := h
      have he := kind_code_injective hk
      cases r
      cases s
      simp_all

instance [LinearOrder Word] : LinearOrder (OrderedSlot Word) :=
  LinearOrder.lift' OrderedSlot.code slot_code_injective

/-- Every ascending comparator output is ascending in the paper's primary
key even when a tie required consulting the remaining fields. -/
theorem paddedKey_mono [LinearOrder Word] : Monotone (fun s : OrderedSlot Word => paddedKey s.record) := by
  rintro ⟨a⟩ ⟨b⟩ h
  change OrderedSlot.code ⟨a⟩ ≤ OrderedSlot.code ⟨b⟩ at h
  cases a with
  | none =>
    cases b <;> simp_all [OrderedSlot.code, paddedKey]
  | some r =>
    cases b with
    | none => simp [paddedKey]
    | some s =>
      simp only [OrderedSlot.code, WithTop.coe_le_coe, Prod.Lex.toLex_le_toLex] at h
      simpa [paddedKey] using h.elim le_of_lt (fun e => e.1.le)

end RAMMemory

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMBoundary
section
/-!
# Last-record fields in the distributed RAM transcript

In Lemma 10.1 each interior successor link carries the final physical slot of its
source's sorted block. The receiving validator uses this slot as the predecessor
of its first record. Flattening the blocks gives precisely the same read checks.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMBoundary

open RAMMemory

variable {S B : ℕ} {Word : Type*}

/-- Each interior successor edge has one shared last-record field. -/
abbrev Sends (S : ℕ) (Word : Type*) := Fin (S - 1) → Option (Record Word)

/-- Physical slots in site-major order. -/
def flat (blocks : Fin S → Fin B → Option (Record Word)) : List (Option (Record Word)) :=
  (List.ofFn fun v ↦ List.ofFn (blocks v)).flatten

/-- Last slot of a nonempty block, including its padding if present. -/
def lastSlot (hB : 0 < B) (block : Fin B → Option (Record Word)) : Option (Record Word) :=
  block ⟨B - 1, by omega⟩

/-- The fields prescribed by the final sorted blocks. -/
def actual (hB : 0 < B) (blocks : Fin S → Fin B → Option (Record Word)) : Sends S Word :=
  fun i ↦ lastSlot hB (blocks ⟨i.val, by have := i.isLt; omega⟩)

/-- The physical send at the final site is clamped. -/
def outgoing (sent : Sends S Word) (v : Fin S) : Option (Record Word) :=
  if h : v.val + 1 < S then sent ⟨v.val, by omega⟩ else none

private def receiveFrom (initial : Option (Record Word)) (sent : Sends S Word) :
    Fin S → Option (Record Word)
  | ⟨0, _⟩ => initial
  | ⟨i + 1, _⟩ => sent ⟨i, by omega⟩

/-- An incoming field is the preceding site's shared send. The first receive
has the clamped value, so a read with no preceding write must return zero. -/
def receive (sent : Sends S Word) (v : Fin S) : Option (Record Word) :=
  receiveFrom none sent v

@[simp] theorem receive_first (sent : Sends (S + 1) Word) : receive sent 0 = none := rfl

@[simp] theorem outgoing_last (sent : Sends (S + 1) Word) :
    outgoing sent (Fin.last S) = none := by simp [outgoing]

theorem receive_succ (sent : Sends (S + 1) Word) (v : Fin S) :
    receive sent v.succ = outgoing sent v.castSucc := by
  simp only [outgoing, Fin.val_castSucc, Nat.add_lt_add_iff_right, v.isLt, dite_true]
  rfl

/-- At a singleton site both endpoint fields are clamped and there are no interior sends. -/
theorem singleton_clamps (sent : Sends 1 Word) :
    outgoing sent 0 = none ∧ receive sent 0 = none := ⟨rfl, rfl⟩

variable [Zero Word]

/-- The validator checks each read using its incoming field and, when a successor
exists, checks its outgoing field against its own final physical slot. -/
def checkAt (hB : 0 < B) (sent : Sends S Word) (v : Fin S)
    (block : Fin B → Option (Record Word)) : Prop :=
  PaddedCheck (receive sent v) (List.ofFn block) ∧
    (v.val + 1 < S → outgoing sent v = lastSlot hB block)

/-- Apply the one-site validator to the corresponding block of the sorted array. -/
def checks (hB : 0 < B) (blocks : Fin S → Fin B → Option (Record Word))
    (sent : Sends S Word) (v : Fin S) : Prop := checkAt hB sent v (blocks v)

omit [Zero Word] in
private theorem block_last (hB : 0 < B) (block : Fin B → Option (Record Word)) :
    (List.ofFn block).getLast? = some (lastSlot hB block) := by
  have hne : List.ofFn block ≠ [] := mt List.ofFn_eq_nil_iff.mp (Nat.ne_of_gt hB)
  rw [List.getLast?_eq_some_getLast hne, List.getLast_ofFn]
  rfl

private theorem paddedCheck_flat_iff (hB : 0 < B) (blocks : Fin S → Fin B → Option (Record Word))
    (previous : Option (Record Word)) :
    PaddedCheck previous (flat blocks) ↔
      ∀ v, PaddedCheck (receiveFrom previous (actual hB blocks) v) (List.ofFn (blocks v)) := by
  induction S generalizing previous with
  | zero => simp [flat, PaddedCheck]
  | succ S ih =>
    let rest := fun v : Fin S ↦ blocks v.succ
    have hflat : flat blocks = List.ofFn (blocks 0) ++ flat rest := by
      unfold flat
      rw [List.ofFn_succ, List.flatten_cons]
    rw [hflat, paddedCheck_append, block_last hB, Option.getD_some, ih rest, Fin.forall_fin_succ]
    refine and_congr Iff.rfl (forall_congr' fun v ↦ ?_)
    have hreceive : receiveFrom (lastSlot hB (blocks 0)) (actual hB rest) v =
        receiveFrom previous (actual hB blocks) v.succ := by
      rcases v with ⟨i, hi⟩
      cases i <;> rfl
    rw [hreceive]

/-- The outgoing checks force the complete assignment of interior fields.
The remaining site checks are equivalent to one scan of the physical array. -/
theorem checks_iff (hB : 0 < B) (blocks : Fin S → Fin B → Option (Record Word))
    (sent : Sends S Word) :
    (∀ v, checks hB blocks sent v) ↔ PaddedCheck none (flat blocks) ∧ sent = actual hB blocks := by
  constructor
  · intro hv
    have he : sent = actual hB blocks := by
      funext i
      have hi : i.val + 1 < S := by have := i.isLt; omega
      let v : Fin S := ⟨i.val, by omega⟩
      simpa only [v, outgoing, hi, dite_eq_left, actual] using (hv v).2 hi
    subst sent
    exact ⟨(paddedCheck_flat_iff hB blocks none).mpr (fun v ↦ (hv v).1), rfl⟩
  · rintro ⟨hp, rfl⟩ v
    refine ⟨(paddedCheck_flat_iff hB blocks none).mp hp v, fun hv ↦ ?_⟩
    simp [outgoing, hv, actual]

/-- Exactly one shared last-record assignment passes all the local checks
when the flattened physical array passes its global predecessor check. -/
theorem existsUnique_checks_iff (hB : 0 < B) (blocks : Fin S → Fin B → Option (Record Word)) :
    (∃! sent : Sends S Word, ∀ v, checks hB blocks sent v) ↔ PaddedCheck none (flat blocks) := by
  constructor
  · rintro ⟨sent, h, _⟩
    exact ((checks_iff hB blocks sent).mp h).1
  · intro h
    exact ⟨actual hB blocks, (checks_iff ..).mpr ⟨h, rfl⟩,
      fun sent hs ↦ ((checks_iff ..).mp hs).2⟩

end RAMBoundary

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMBuckets
section
/-!
# Partitioning RAM calls by cumulative cost

In Lemma 10.1 of *VP and VNP differ over every field*, the site of a call is
determined by its starting cost. A call costs one plus its number of external
probes. The construction below preserves the full sequence of calls, so calls
with identical costs but different nondeterministic choices remain distinct.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMBuckets

variable {Call : Type*}

/-- Cost of a contiguous sequence of calls. -/
def cost (probes : Call → ℕ) : List Call → ℕ
  | [] => 0
  | a :: xs => (1 + probes a) + cost probes xs

@[simp] theorem cost_append (probes : Call → ℕ) (xs ys : List Call) :
    cost probes (xs ++ ys) = cost probes xs + cost probes ys := by
  induction xs with
  | nil => simp [cost]
  | cons a xs ih => simp [cost, ih, Nat.add_assoc]

@[simp] theorem cost_eq_zero_iff (probes : Call → ℕ) (xs : List Call) :
    cost probes xs = 0 ↔ xs = [] := by
  cases xs <;> simp [cost]

/-- All calls start before the boundary, including a last call that may finish
on or beyond the boundary. -/
def StartsBefore (probes : Call → ℕ) (boundary : ℕ) : ℕ → List Call → Prop
  | _, [] => True
  | start, a :: xs =>
    start < boundary ∧ StartsBefore probes boundary (start + (1 + probes a)) xs

/-- Split immediately before the first call that starts on or beyond the boundary. -/
def split (probes : Call → ℕ) (boundary : ℕ) : ℕ → List Call → List Call × List Call
  | _, [] => ([], [])
  | start, a :: xs =>
    if start < boundary then
      let rest := split probes boundary (start + (1 + probes a)) xs
      (a :: rest.1, rest.2)
    else ([], a :: xs)

/-- The site takes an initial segment. It can stop with work left only after
reaching its boundary. -/
structure IsSplit (probes : Call → ℕ) (boundary start : ℕ) (xs front rest : List Call) : Prop where
  append_eq : front ++ rest = xs
  before : StartsBefore probes boundary start front
  stopped : rest ≠ [] → boundary ≤ start + cost probes front

theorem split_spec (probes : Call → ℕ) (boundary start : ℕ) (xs : List Call) :
    IsSplit probes boundary start xs (split probes boundary start xs).1
      (split probes boundary start xs).2 := by
  induction xs generalizing start with
  | nil => exact ⟨rfl, trivial, by simp [split]⟩
  | cons a xs ih =>
    by_cases h : start < boundary
    · simp only [split, h, ↓reduceIte]
      have hr := ih (start + (1 + probes a))
      exact ⟨by simp [hr.append_eq], ⟨h, hr.before⟩,
        fun hn => by simpa [cost, Nat.add_assoc] using hr.stopped hn⟩
    · simp only [split, h, ↓reduceIte]
      exact ⟨rfl, trivial, fun _ => by simpa [cost] using Nat.le_of_not_gt h⟩

theorem IsSplit.eq_split {probes : Call → ℕ} {boundary start : ℕ} {xs front rest : List Call}
    (h : IsSplit probes boundary start xs front rest) :
    split probes boundary start xs = (front, rest) := by
  rcases h with ⟨rfl, hbefore, hstop⟩
  induction front generalizing start with
  | nil =>
    cases rest with
    | nil => rfl
    | cons a rest =>
      have hc := hstop (by simp)
      simp only [cost, Nat.add_zero] at hc
      simp [split, Nat.not_lt.mpr hc]
  | cons a front ih =>
    obtain ⟨hlt, htail⟩ := hbefore
    simp [split, hlt, ih htail (by simpa [cost, Nat.add_assoc] using hstop)]

/-- Starting with site `v`, run the successive start-cost cutoffs. Sites after a
halt receive empty lists. -/
def partition (probes : Call → ℕ) (H : ℕ) : ℕ → ℕ → ℕ → List Call → List (List Call)
  | _, 0, _, _ => []
  | v, sites + 1, start, xs =>
    let parts := split probes ((v + 1) * H) start xs
    parts.1 :: partition probes H (v + 1) sites (start + cost probes parts.1) parts.2

/-- The local cost checks on the successor chain. -/
def Valid (probes : Call → ℕ) (H : ℕ) : ℕ → ℕ → List (List Call) → Prop
  | _, _, [] => True
  | v, start, front :: blocks =>
    (front ≠ [] → v * H ≤ start) ∧
    StartsBefore probes ((v + 1) * H) start front ∧
    (blocks.flatten ≠ [] → (v + 1) * H ≤ start + cost probes front) ∧
    Valid probes H (v + 1) (start + cost probes front) blocks

@[simp] theorem length_partition (probes : Call → ℕ) (H v sites start : ℕ) (xs : List Call) :
    (partition probes H v sites start xs).length = sites := by
  induction sites generalizing v start xs with
  | zero => rfl
  | succ k ih => simp [partition, ih]

theorem partition_spec {probes : Call → ℕ} {H v sites start : ℕ} {xs : List Call}
    (hlower : xs ≠ [] → v * H ≤ start)
    (hcap : start + cost probes xs ≤ (v + sites) * H) :
    (partition probes H v sites start xs).flatten = xs ∧
      Valid probes H v start (partition probes H v sites start xs) := by
  induction sites generalizing v start xs with
  | zero =>
    have hempty : xs = [] := by
      by_contra hn
      have h := hlower hn
      have hp := (cost_eq_zero_iff probes xs).not.mpr hn
      simp only [Nat.add_zero] at hcap
      omega
    exact ⟨hempty.symm, trivial⟩
  | succ k ih =>
    let p := split probes ((v + 1) * H) start xs
    have hs : IsSplit probes ((v + 1) * H) start xs p.1 p.2 := split_spec ..
    have htotal : cost probes p.1 + cost probes p.2 = cost probes xs := by
      rw [← cost_append, hs.append_eq]
    obtain ⟨hflat, hvalid⟩ := ih (v := v + 1) (xs := p.2) hs.stopped (by
      rw [Nat.add_assoc, htotal]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcap)
    refine ⟨?_, ?_⟩
    · change p.1 ++ (partition probes H (v + 1) k _ p.2).flatten = xs
      rw [hflat, hs.append_eq]
    · refine ⟨fun h => hlower ?_, hs.before, ?_, hvalid⟩
      · rw [← hs.append_eq]
        exact fun he => h (List.append_eq_nil_iff.mp he).1
      · change (partition probes H (v + 1) k _ p.2).flatten ≠ [] → _
        rw [hflat]
        exact hs.stopped

theorem Valid.eq_partition {probes : Call → ℕ} {H v start : ℕ} {blocks : List (List Call)}
    (h : Valid probes H v start blocks) :
    partition probes H v blocks.length start blocks.flatten = blocks := by
  induction blocks generalizing v start with
  | nil => rfl
  | cons front blocks ih =>
    obtain ⟨_, hbefore, hstop, htail⟩ := h
    have hs : IsSplit probes ((v + 1) * H) start (front ++ blocks.flatten) front blocks.flatten :=
      ⟨rfl, hbefore, hstop⟩
    simp [partition, hs.eq_split, ih htail]

/-- There is exactly one contiguous grouping into the given number of sites
that recovers the original path and passes the local start/stop cost checks. -/
theorem existsUnique_partition (probes : Call → ℕ) (S H : ℕ) (xs : List Call)
    (hcap : cost probes xs ≤ S * H) :
    ∃! blocks : List (List Call), blocks.length = S ∧ blocks.flatten = xs ∧
      Valid probes H 0 0 blocks := by
  have hs := partition_spec (v := 0) (start := 0) (sites := S) (xs := xs)
    (fun _ => by simp) (by simpa using hcap)
  refine ⟨partition probes H 0 S 0 xs, ⟨length_partition .., hs⟩, ?_⟩
  rintro blocks ⟨hlen, hxs, hv⟩
  simpa [hlen, hxs] using hv.eq_partition.symm

/-- Inspect the start cost of a specified call after a prefix of its block. -/
theorem StartsBefore.start_lt {probes : Call → ℕ} {boundary start : ℕ}
    {front rest : List Call} {a : Call}
    (h : StartsBefore probes boundary start (front ++ a :: rest)) :
    start + cost probes front < boundary := by
  induction front generalizing start with
  | nil => simpa [cost] using h.1
  | cons b front ih =>
    simpa [cost, Nat.add_assoc] using ih h.2

/-- Every call in a valid site block has exactly the site number prescribed by
the floor of its starting cost divided by the bucket size. -/
theorem call_site {probes : Call → ℕ} {H v start : ℕ} {front rest : List Call} {a : Call}
    (hH : 0 < H) (hlower : v * H ≤ start)
    (hb : StartsBefore probes ((v + 1) * H) start (front ++ a :: rest)) :
    (start + cost probes front) / H = v := by
  have hlo : v ≤ (start + cost probes front) / H :=
    (Nat.le_div_iff_mul_le hH).mpr (Nat.le_trans hlower (Nat.le_add_right ..))
  have hhi : (start + cost probes front) / H < v + 1 :=
    (Nat.div_lt_iff_lt_mul hH).mpr hb.start_lt
  omega

/-- A permitted call can only stay in its bucket or advance one bucket. -/
theorem next_bucket {H start charge : ℕ} (hH : 0 < H) (hc : charge ≤ H) :
    (start + charge) / H = start / H ∨ (start + charge) / H = start / H + 1 := by
  have hl : start / H ≤ (start + charge) / H := Nat.div_le_div_right (Nat.le_add_right ..)
  have hb : start < (start / H + 1) * H :=
    (Nat.div_lt_iff_lt_mul hH).mp (Nat.lt_succ_self _)
  have hu : (start + charge) / H < (start / H + 1 + 1) := by
    apply (Nat.div_lt_iff_lt_mul hH).mpr
    rw [Nat.succ_mul]
    omega
  omega

theorem StartsBefore.finish_lt {probes : Call → ℕ} {boundary H start : ℕ} {xs : List Call}
    (hb : StartsBefore probes boundary start xs) (hne : xs ≠ [])
    (hc : ∀ a ∈ xs, 1 + probes a ≤ H) :
    start + cost probes xs < boundary + H := by
  induction xs generalizing start with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨hs, ht⟩ := hb
    have ha := hc a (by simp)
    by_cases he : xs = []
    · subst xs
      simp only [cost, Nat.add_zero]
      omega
    · simpa [cost, Nat.add_assoc] using ih ht he (fun b hm => hc b (by simp [hm]))

/-- The last call starts before the upper boundary and costs at most `H`. -/
theorem site_cost_lt {probes : Call → ℕ} {H v start : ℕ} {xs : List Call}
    (hH : 0 < H) (hlower : xs ≠ [] → v * H ≤ start)
    (hb : StartsBefore probes ((v + 1) * H) start xs)
    (hc : ∀ a ∈ xs, 1 + probes a ≤ H) :
    cost probes xs < 2 * H := by
  by_cases he : xs = []
  · simp [he, cost, hH]
  have hf := hb.finish_lt he hc
  have hl := hlower he
  rw [Nat.succ_mul] at hf
  omega

/-- One record is emitted per probe, independently of its kind and value. -/
def probeCount (probes : Call → ℕ) : List Call → ℕ
  | [] => 0
  | a :: xs => probes a + probeCount probes xs

theorem cost_eq_length_add_probes (probes : Call → ℕ) (xs : List Call) :
    cost probes xs = xs.length + probeCount probes xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [cost, ih, List.length_cons, probeCount]; omega

/-- The one initialization record and all probe records fit in the site's block. -/
theorem records_fit {probes : Call → ℕ} {H : ℕ} {xs : List Call}
    (hcost : cost probes xs < 2 * H) :
    1 + probeCount probes xs ≤ 4 * H := by
  rw [cost_eq_length_add_probes] at hcost
  omega

theorem Valid.block_bounds {probes : Call → ℕ} {H v start : ℕ} {blocks : List (List Call)}
    (hH : 0 < H) (hv : Valid probes H v start blocks)
    (hc : ∀ a ∈ blocks.flatten, 1 + probes a ≤ H) :
    ∀ xs ∈ blocks, cost probes xs < 2 * H ∧ 1 + probeCount probes xs ≤ 4 * H := by
  induction blocks generalizing v start with
  | nil => simp
  | cons xs blocks ih =>
    obtain ⟨hl, hb, _, ht⟩ := hv
    intro ys hm
    rcases List.mem_cons.mp hm with rfl | hm
    · have h := site_cost_lt hH hl hb (fun a ha => hc a (by simp [ha]))
      exact ⟨h, records_fit h⟩
    · exact ih ht (fun a ha => hc a (by simp [ha])) ys hm

/-- With both of the paper's caps, the canonical site grouping satisfies the
local cost and record capacity bounds simultaneously. -/
theorem partition_block_bounds {probes : Call → ℕ} {S H : ℕ} {xs : List Call}
    (hH : 0 < H) (hcap : cost probes xs ≤ S * H) (hc : ∀ a ∈ xs, 1 + probes a ≤ H) :
    ∀ ys ∈ partition probes H 0 S 0 xs,
      cost probes ys < 2 * H ∧ 1 + probeCount probes ys ≤ 4 * H := by
  obtain ⟨hflat, hv⟩ := partition_spec (v := 0) (start := 0) (sites := S)
    (xs := xs) (fun _ => by simp) (by simpa using hcap)
  exact hv.block_bounds hH (by rw [hflat]; exact hc)

/-- If the final call consumes the entire cap, its start still belongs to
the last site. This applies equally to an accepting final call. -/
theorem last_site_at_cap {S H start probes : ℕ}
    (hcall : 1 + probes ≤ H) (hcap : start + (1 + probes) = (S + 1) * H) :
    start / H = S := by
  have hH : 0 < H := by omega
  have hl : S ≤ start / H := (Nat.le_div_iff_mul_le hH).mpr (by
    rw [Nat.succ_mul] at hcap
    omega)
  have hu : start / H < S + 1 := (Nat.div_lt_iff_lt_mul hH).mpr (by omega)
  omega

/-- At the last available unit, starting a call is possible exactly when
there are no subsequent probes in it. -/
theorem final_unit_iff {cap start probes : ℕ} (h : start + 1 = cap) :
    start + (1 + probes) ≤ cap ↔ probes = 0 := by omega

/-- A running continuation at the cap cannot start even a probe-free call. -/
theorem next_call_exceeds_cap (cap probes : ℕ) : cap < cap + (1 + probes) := by omega

end RAMBuckets

end VPVNP
end Computability
end OAI
end
