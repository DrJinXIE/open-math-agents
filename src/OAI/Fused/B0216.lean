-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0135
import OAI.Fused.B0204
import OAI.Fused.B0137
import OAI.Computability.VPVNP.RAMTapeSuccessorRecord
import OAI.Fused.B0102x1
import OAI.Fused.B0195
import OAI.Fused.B0105x1
import OAI.Fused.B0006

-- SOURCE OAI.Computability.BorderVNP.TeamTapeSortingFields
section
/-! # Raw exchange assignments for the team memory sort

One five-word message crosses each list boundary. On every sorting layer one binary
block travels from each source to its XOR partner. The old parser's three auxiliary
control words are filled with a fixed bit pattern and are absent from the assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeSorting

open VPVNP BurstRAM RAMLayout RAMMemory RAMSerialization RAMSort RAMTape RAMBoundary

/-- Raw shared link assignments. A raw slot is five fixed-width words, equivalently
`5*w` independently supplied bits via `RAMSerialization.arrayBits`. -/
abbrev Fields (d e w : ℕ) :=
  (Fin (2^d - 1) → RawSlot w) × (Layer d → Word d → Fin (blockBits (2^e) w) → Bool)

variable {d e w : ℕ}

/-- Fixed-width input array read by the existing named-stack post-pass. -/
def embedFields (a : Fields d e w) : SendArrays d (2^e) w :=
  (fun i => arrayBits 8 w (Fin.append (fun _ : Fin 3 => 0) (a.1 i)), a.2)

/-- Predecessor payload, clamped to zero before the first block. -/
def incoming (a : Fields d e w) (v : Word d) : RawSlot w :=
  if h : 0 < v.val then a.1 ⟨v.val-1, by have := v.isLt; omega⟩ else fun _ => 0

/-- Outgoing last-slot payload, clamped to zero after the last block. -/
def outgoing (a : Fields d e w) (v : Word d) : RawSlot w :=
  if h : v.val+1 < 2^d then a.1 ⟨v.val, by omega⟩ else fun _ => 0

/-- Parsed memory links at the physical sorting and boundary positions. -/
def memory (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (a : Fields d e w) :=
  (unpackMessages (parseMessages hw hc (embedFields a))).memory

private theorem parseBoundary (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (a : Fields d e w)
    (i : Fin (2^d-1)) :
    (memory hw hc a).lastRecords i = (parsedSlot hw (a.1 i)).record := by
  change ((successorFormat hw hc).parse ((arrayBits 8 w).symm ((embedFields a).1 i))).lastRecord.map _ = _
  simp [embedFields, successorFormat, parsedSlot]

/-- Raw boundary positions decode to the successor and predecessor in the shared assignment. -/
theorem parsed_edges (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (a : Fields d e w) (v : Word d) :
    (parsedSlot hw (incoming a v)).record = RAMBoundary.receive (memory hw hc a).lastRecords v ∧
    (parsedSlot hw (outgoing a v)).record = RAMBoundary.outgoing (memory hw hc a).lastRecords v := by
  constructor
  · rcases v with ⟨i, hi⟩
    cases i with
    | zero => rfl
    | succ i =>
      change _ = (memory hw hc a).lastRecords ⟨i, by omega⟩
      rw [parseBoundary]
      simp [incoming]
  · by_cases hv : v.val+1 < 2^d
    · simp [outgoing, RAMBoundary.outgoing, hv, parseBoundary]
    · simp [outgoing, RAMBoundary.outgoing, hv]; rfl

/-- A raw assignment passes all format checks at this site. The two endpoint checks
include empty records with nonzero payload or unrecognized tags. -/
def FormatAt (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (a : Fields d e w) (v : Word d) : Prop :=
  SortReplay.Canonical hw (incoming a v) ∧ SortReplay.Canonical hw (outgoing a v) ∧
    SortCanonical hw hc (embedFields a) v

/-- Encode all typed messages, using the exact format of a boundary record and of a
sorting block, with every empty slot canonically zero. -/
def encodeFields (hw : 2 ≤ w) (m : MemoryMessages (2+e) d w) (hf : m.FitsWord) : Fields d e w :=
  (fun i => (recordFormat hw).words (narrowSlot (m.lastRecords i) (hf.2 i)),
   fun l v => (blockFormat (2^e) hw).encode (fun i =>
     narrowSlot (m.sortSends l v ((recordPosition e).symm i)).record (hf.1 l v _)))

/-- Packing and parsing recover both families of messages exactly. -/
theorem memory_encode (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w)
    (m : MemoryMessages (2+e) d w) (hf : m.FitsWord) :
    memory hw hc (encodeFields hw m hf) = m := by
  apply MemoryMessages.ext
  · funext l v i
    apply congrArg OrderedSlot.mk
    change (((blockFormat (2^e) hw).parse ((arrayBits _ w).symm
      ((encodeFields hw m hf).2 l v))) (recordPosition e i)).map _ = _
    simp only [encodeFields, Format.encode, Equiv.symm_apply_apply, Format.parse_words,
      Equiv.symm_apply_apply, widen_narrowSlot]
  · funext i
    rw [parseBoundary]
    simp only [parsedSlot, encodeFields, Format.parse_words, widen_narrowSlot]

/-- Every true typed exchange has a well-formed encoding at every owner and peer. -/
theorem format_encode (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w)
    (m : MemoryMessages (2+e) d w) (hf : m.FitsWord) (v : Word d) :
    FormatAt hw hc (encodeFields hw m hf) v := by
  constructor
  · by_cases hv : 0 < v.val
    · simp [SortReplay.Canonical, incoming, hv, encodeFields, Format.parse_words]
    · simp only [incoming, dite_eq_right hv]; rfl
  constructor
  · by_cases hv : v.val+1 < 2^d
    · simp [SortReplay.Canonical, outgoing, hv, encodeFields, Format.parse_words]
    · simp only [outgoing, dite_eq_right hv]; rfl
  · intro l
    simp only [messageBits, parseMessages, embedFields, encodeFields, Format.encode,
      Equiv.symm_apply_apply, Format.parse_words]
    exact ⟨rfl, rfl⟩

/-- Sender canonicality and equality of the parsed data determine every individual link
bit. In particular a malformed last-slot message cannot create a second transcript. -/
theorem fields_eq_encode (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w)
    (a : Fields d e w) (m : MemoryMessages (2+e) d w) (hf : m.FitsWord)
    (ha : ∀ v, FormatAt hw hc a v) (hm : memory hw hc a = m) : a = encodeFields hw m hf := by
  subst m
  apply Prod.ext
  · funext i
    have hi := i.isLt
    let v : Word d := ⟨i.val, by omega⟩
    have ho : outgoing a v = a.1 i := by simp [outgoing, v, show i.val+1 < 2^d by omega]
    have hcan := (ha v).2.1
    rw [ho] at hcan
    have hword := parseBoundary hw hc a i
    let parsed := (recordFormat hw).parse (a.1 i)
    have hparsed : narrowSlot ((memory hw hc a).lastRecords i) (hf.2 i) = parsed := by
      have he := widen_narrowSlot ((memory hw hc a).lastRecords i) (hf.2 i)
      exact (Option.map_injective WordRecord.record_injective) (he.trans hword)
    change a.1 i = (recordFormat hw).words _
    exact hcan.symm.trans (congrArg (recordFormat hw).words hparsed.symm)
  · funext l v
    have hcan := ((ha v).2.2 l).1
    change a.2 l v = (blockFormat (2^e) hw).encode _ at hcan ⊢
    rw [hcan]
    apply congrArg (blockFormat (2^e) hw).encode
    funext i
    apply Option.map_injective WordRecord.record_injective
    rw [widen_narrowSlot]
    simp [memory, unpackMessages]

end TeamTapeSorting

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeSortingGuard
section
/-! # Named-stack canonicality checks on the two boundary records

Before running the existing complete sort/scan, the processor copies each five-word
boundary payload to the physical comparator's two operand stacks. Its equality verifier
then checks every word against the canonical record format, retaining the verdict on the
same flag stack inspected by the terminal pass. Every copy and scan is timed on arbitrary
input bits, including malformed tags and nonzero padding.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeSorting

open VPVNP BurstRAM RAMTape RAMBoundary SuccessorFields

/-- Physical named ports for the boundary guards and the sorting/terminal routine. -/
abbrev Port := Sorter.Port ⊕ SitePost.Port

/-- Decidable equality on the two sets of named ports. -/
@[implicit_reducible] def portDecidableEq : DecidableEq Port :=
  @instDecidableEqSum Sorter.Port SitePost.Port inferInstance inferInstance

attribute [local instance] portDecidableEq

private def guardPort : Sorter.Port → Port
  | .valid => .inr SitePost.flagPort
  | k => .inl k

private theorem guardPort_inj : Function.Injective guardPort := by
  intro i j he
  cases i <;> cases j <;> simp_all [guardPort]

/-- Copy one five-word field to both operand stacks, then use the fixed raw equality verifier. -/
def checkBoundary (src : SitePost.Port) : FiniteRoutine Port :=
  (prependCopy (.inr src) (.inl .left) (.inl .tmp)).followedBy
    ((prependCopy (.inr src) (.inl .right) (.inl .tmp)).followedBy (Sorter.verify.onPorts guardPort))

/-- Stage the unary word width and check both physical boundary fields. -/
def guard : FiniteRoutine Port :=
  (prependCopy (.inr SitePost.widthPort) (.inl .width) (.inl .tmp)).followedBy
    ((checkBoundary SitePost.previousPort).followedBy (checkBoundary SitePost.sentPort))

/-- Complete named-stack checker. The post-pass consumes the canonicality flags. -/
def program : FiniteRoutine Port :=
  guard.followedBy (SitePost.complete.onPorts Sum.inr)

/-- At entry the original data occupies the post-pass ports and all auxiliary ports are empty. -/
def inputBank (p : Stacks SitePost.Port) : Stacks Port := Sum.elim (fun _ => []) p

private def bank (p : Stacks SitePost.Port) (w : ℕ) (left right : List Bool) : Stacks Port
  | .inr k => p k
  | .inl .left => left
  | .inl .right => right
  | .inl .width => List.replicate w true
  | .inl _ => []

private theorem checkBoundary_runs {w : ℕ} (src : SitePost.Port) (a : RawSlot w)
    (p : Stacks SitePost.Port) (ha : p src = Boundary.recordBytes a) :
    (checkBoundary src).Runs (100*w+22) (bank p w [] [])
      (bank (Function.update p SitePost.flagPort (Sorter.verifyOK a a :: p SitePost.flagPort)) w [] []) := by
  let bs := Boundary.recordBytes a
  have copyLeft : (prependCopy (.inr src) (.inl .left) (.inl .tmp)).Runs (25*w+2)
      (bank p w [] []) (bank p w bs []) := by
    have h := prependCopy_runs (K := Port) (.inr src) (.inl .left) (.inl .tmp)
      (by simp) (by simp) (by decide) (bank p w [] []) rfl
    rw [show bank p w [] [] (.inr src) = bs from ha, Boundary.length_recordBytes] at h
    convert h using 1
    · omega
    · funext k
      rcases k with k | k
      · cases k <;> simp [bank, Function.update]
      · simp [bank, Function.update]
  have copyRight : (prependCopy (.inr src) (.inl .right) (.inl .tmp)).Runs (25*w+2)
      (bank p w bs []) (bank p w bs bs) := by
    have h := prependCopy_runs (.inr src : Port) (.inl .right) (.inl .tmp)
      (by simp) (by simp) (by decide) (bank p w bs []) rfl
    rw [show bank p w bs [] (.inr src) = bs from ha, Boundary.length_recordBytes] at h
    convert h using 1
    · omega
    · funext k
      rcases k with k | k
      · cases k <;> simp [bank, Function.update]
      · simp [bank, Function.update]
  let z : Sorter.Bank := ⟨[],[],[],[],[],[],[],[],p SitePost.flagPort⟩
  let q := Function.update p SitePost.flagPort (Sorter.verifyOK a a :: p SitePost.flagPort)
  have verify : (Sorter.verify.onPorts guardPort).Runs (50*w+18) (bank p w bs bs) (bank q w [] []) := by
    apply Sorter.verify.runs_onPorts_framed guardPort_inj (Sorter.verify_runs a a z)
    · intro k; cases k <;> first | rfl | simp [bank, guardPort, Sorter.ready, Sorter.Bank.stacks, bs, z]
    · intro k; cases k <;> rfl
    · intro k hk
      rcases k with k | k
      · cases k <;> first | rfl | exact (hk .left rfl).elim | exact (hk .right rfl).elim
      · exact Function.update_of_ne (fun e => hk .valid (congrArg Sum.inr e.symm)) ..
  simpa only [checkBoundary, show 25*w+2+(25*w+2+(50*w+18)) = 100*w+22 by omega]
    using copyLeft.followedBy (copyRight.followedBy verify)

private theorem initWidth_runs (p : Stacks SitePost.Port) (w : ℕ)
    (hw : p SitePost.widthPort = List.replicate w true) :
    (prependCopy (.inr SitePost.widthPort) (.inl .width) (.inl .tmp)).Runs (5*w+2)
      (inputBank p) (bank p w [] []) := by
  have h := prependCopy_runs (.inr SitePost.widthPort : Port) (.inl .width) (.inl .tmp)
    (by decide) (by decide) (by decide) (inputBank p) rfl
  rw [show inputBank p (.inr SitePost.widthPort) = List.replicate w true from hw, List.length_replicate] at h
  convert h using 1
  funext k
  rcases k with k | k
  · cases k <;> simp [bank, inputBank, Function.update]
  · simp [bank, inputBank, Function.update]

private theorem replaceFlags {h d w : ℕ} (v : Word d) (prev sent : RawSlot w)
    (x : SortReplay.State h w) (tail flags : List Bool) :
    Function.update (SitePost.prestate v prev sent x tail) SitePost.flagPort flags =
      SitePost.prestate v prev sent (x.1, flags) tail := by
  simp only [SitePost.prestate_eq_raw]
  funext p
  rcases p with (c | (((r|e)|o)|u)) | extra
  · cases c <;> rfl
  · cases r <;> rfl
  · cases e <;> rfl
  · cases o <;> rfl
  · cases u; rfl
  · cases extra <;> rfl

/-- Both checks read the actual retained edge records and return before sorting,
contributing a verdict bit each. No well-formedness premise is needed. -/
theorem guard_runs {h d w : ℕ} (v : Word d) (prev sent : RawSlot w)
    (x : SortReplay.State h w) (tail : List Bool) :
    let flags := Sorter.verifyOK sent sent :: Sorter.verifyOK prev prev :: x.2
    ∃ out, guard.Runs (205*w+46) (inputBank (SitePost.prestate v prev sent x tail)) out ∧
      out ∘ Sum.inr = SitePost.prestate v prev sent (x.1, flags) tail := by
  let p := SitePost.prestate v prev sent x tail
  let q := Function.update p SitePost.flagPort (Sorter.verifyOK prev prev :: p SitePost.flagPort)
  let z := Function.update q SitePost.flagPort (Sorter.verifyOK sent sent :: q SitePost.flagPort)
  have a := initWidth_runs p w rfl
  have b := checkBoundary_runs SitePost.previousPort prev p rfl
  have c := checkBoundary_runs SitePost.sentPort sent q rfl
  refine ⟨bank z w [] [], ?_, ?_⟩
  · simpa only [guard, show 5*w+2+(100*w+22+(100*w+22)) = 205*w+46 by omega]
      using a.followedBy (b.followedBy c)
  · change Function.update q SitePost.flagPort _ = _
    simp only [q, Function.update_self, Function.update_idem]
    exact replaceFlags ..

end TeamTapeSorting

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeSorting
section
/-! # Physical team sorter and boundary verifier

Each companion-paper probe contributes two old memory records, a read and a write.
The fixed named-stack table consumes their canonical five-word encodings, checks the
two boundary payloads, runs every Batcher layer, and scans its sorted block.
For any arrangement of the pairs among the processors and any arbitrary link bits,
it terminates within the same polynomial clock. A correct chronological memory trace
has a unique accepted exchange assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeSorting

open VPVNP BurstRAM RAMTape RAMLayout RAMMemory RAMSerialization RAMSort RAMBoundary

attribute [local instance] portDecidableEq

variable {d e w : ℕ}

/-- Local block of canonical pairs after the emitter closes its buffer with empty slots. -/
def rawBlock (hw : 2 ≤ w) (e : ℕ) (v : Word d) (x : ℕ → Option (WordRecord w)) :
    Wires (2+e) (RawSlot w) :=
  fun i => (recordFormat hw).words (block (2+e) v.val x i)

private theorem decoded_rawBlock (hw : 2 ≤ w) (e : ℕ) (v : Word d)
    (x : ℕ → Option (WordRecord w)) :
    SortReplay.decoded hw (rawBlock hw e v x) = block (2+e) v.val (wire x) := by
  funext i
  simp [rawBlock, SortReplay.decoded, parsedSlot, Format.parse_words, block, wire]

/-- Initial physical bank for one virtual block. Each shared endpoint is supplied once. -/
def siteInput (hw : 2 ≤ w) (a : Fields d e w) (v : Word d) (x : ℕ → Option (WordRecord w)) :
    Stacks Port :=
  inputBank (SitePost.prestate v (incoming a v) (outgoing a v) (rawBlock hw e v x, [])
    ((List.ofFn (incidentBits (embedFields a) v)).drop (16*w)))

/-- Number of steps covering the boundary canonicality guard and the complete physical
memory post-pass with its two accumulated verdict bits. -/
def siteBudget (d e w : ℕ) := 205*w+46 + SitePost.budget d e w 2

/-- The actual finite table counts exactly one path on local success and zero otherwise.
All paths halt at the stated time, for arbitrary messages and malformed field contents. -/
theorem program_spec (hw : 2 ≤ w) (hc : 2^d*2^e < 2^w) (a : Fields d e w)
    (v : Word d) (x : ℕ → Option (WordRecord w)) (t : ℕ) (ht : siteBudget d e w ≤ t) :
    let ok := FormatAt hw hc a v ∧ MemoryAt (memory hw hc a) v (block (2+e) v.val (wire x))
    (∀ c, program.body.count c t (siteInput hw a v x) = @ite ℕ ok (Classical.propDecidable _) 1 0) ∧
      (∀ c, program.body.AllStops c t (siteInput hw a v x)) := by
  classical
  intro ok
  let prev := incoming a v
  let sent := outgoing a v
  let flags := [Sorter.verifyOK sent sent, Sorter.verifyOK prev prev]
  let raw := rawBlock hw e v x
  let tail := (List.ofFn (incidentBits (embedFields a) v)).drop (16*w)
  obtain ⟨out, run, hout⟩ := guard_runs v prev sent (raw, []) tail
  change guard.Runs (205*w+46) (siteInput hw a v x) out at run
  change out ∘ Sum.inr = SitePost.prestate v prev sent (raw, flags) tail at hout
  have hcan : SortReplay.CanonicalBlock hw raw := fun i =>
    (SortReplay.canonical_iff hw _).mpr ⟨_, rfl⟩
  have zeroBytes : (Boundary.recordBytes (fun _ : Fin 5 => (0 : Word w))).all (!·) = true := by
    change (Boundary.recordBytes ((recordFormat hw).words none)).all (!·) = true
    rw [SortReplay.recordBytes_words, recordFormat_empty]
    simp
  obtain ⟨hp, hs⟩ := parsed_edges hw hc a v
  let remaining := t - (205*w+46)
  have htime : t = remaining + (205*w+46) := by unfold siteBudget at ht; dsimp [remaining]; omega
  have hbudget : SitePost.budget d e w flags.length ≤ remaining := by
    change SitePost.budget d e w 2 ≤ _
    unfold siteBudget at ht; dsimp [remaining]; omega
  have post := SitePost.complete_spec hw hc (embedFields a) v (raw, flags) hcan prev sent hp
    (fun _ => hs) (fun hv => by simpa [prev, incoming, hv] using zeroBytes)
    (fun hv => by simpa [sent, outgoing, Nat.not_lt.mpr hv] using zeroBytes) remaining hbudget
  have hok : (flags.all id = true ∧ SortCanonical hw hc (embedFields a) v ∧
      MemoryAt (memory hw hc a) v (SortReplay.decoded hw raw)) ↔ ok := by
    simp only [flags, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, id_eq,
      Sorter.verifyOK_iff hw, and_true, ← SortReplay.canonical_iff, raw, decoded_rawBlock,
      ok, FormatAt, prev, sent]
    tauto
  constructor
  · intro c
    change (guard.body.followedBy (SitePost.complete.onPorts Sum.inr).body).count _ _ _ = _
    rw [Routine.count_followedBy, htime, run.count_eq, FiniteRoutine.count_onPorts _ _ Sum.inr_injective, hout]
    apply (post.1 _).trans
    split <;> split <;> first | rfl | (rename_i hy hn; exact (hn (hok.mp hy)).elim) | (rename_i hn hy; exact (hn (hok.mpr hy)).elim)
  · intro c
    change (guard.body.followedBy (SitePost.complete.onPorts Sum.inr).body).AllStops _ _ _
    rw [Routine.allStops_followedBy, htime, run.allStops_iff, FiniteRoutine.allStops_onPorts _ _ Sum.inr_injective, hout]
    exact post.2 _

/-- The local stack clock, including the two canonicality checks, is eventually at most
`n^8` on every input. The first parameter is the padded block capacity and the second is
the total index width for the XOR comparators. -/
theorem siteBudget_le {n d e w : ℕ} (hn : 4000010 ≤ n) (hH : 2^e ≤ 2*n)
    (hd : 2+e+d ≤ n) (hw : w ≤ n) : siteBudget d e w ≤ n^8 := by
  have hp := SitePost.budget_le hn hH hd hw
  have add : SitePost.budget d e w 2 = SitePost.budget d e w 0 + 2 := by
    unfold SitePost.budget; omega
  have hn7 : n ≤ n^7 := by simpa only [pow_one] using
    (Nat.pow_le_pow_right (show 0 < n by omega) (show 1 ≤ 7 by decide))
  have scale : 254*n^7 ≤ n^8 := by
    rw [show n^8 = n*n^7 by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold siteBudget
  rw [add]
  omega

/-- For the companion's four-word records and arbitrarily interleaved padded input wires,
one and only one raw assignment makes every physical named-stack table accept exactly
when the chronological record list agrees with execution of the fixed path. -/
theorem existsUnique_bits_iff_transcript (hw : 2 ≤ w) (hc : 2^d*2^e < 2^w)
    (x : ℕ → Option (WordRecord w)) {es : List (TeamRecords.Access (Word w))}
    {rs : List (TeamRecords.Record (Word w))}
    (he : TeamRecords.Matches es rs) (ht : TeamRecords.Timed es)
    (hp : (rs.flatMap TeamRecords.pair).Perm (occupied ((2+e)+d) x)) (t : ℕ)
    (hclock : siteBudget d e w ≤ t) :
    (∃! a : Fields d e w, ∀ v, program.body.count (fun _ _ => 0) t (siteInput hw a v x) = 1) ↔
      rs = TeamRecords.transcript (fun _ => 0) es := by
  classical
  let m := actualMemoryMessages (2+e) d (wire x)
  have hf : m.FitsWord := actualFits x
  have iff (a : Fields d e w) :
      (∀ v, program.body.count (fun _ _ => 0) t (siteInput hw a v x) = 1) ↔
        (∀ v, FormatAt hw hc a v) ∧ memory hw hc a = m ∧ rs = TeamRecords.transcript (fun _ => 0) es := by
    have hi (v : Word d) := (program_spec hw hc a v x t hclock).1 (fun _ _ => 0)
    simp_rw [hi]
    simp only [ite_eq_left_iff, Nat.zero_ne_one, imp_false, not_not, forall_and]
    rw [pairedMemory_iff_transcript x (memory hw hc a) he ht hp]
  constructor
  · rintro ⟨a, ha, _⟩
    exact ((iff a).mp ha).2.2
  · intro hs
    exact ⟨encodeFields hw m hf, (iff _).mpr ⟨format_encode hw hc m hf, memory_encode hw hc m hf, hs⟩,
      fun a ha => fields_eq_encode hw hc a m hf ((iff a).mp ha).1 ((iff a).mp ha).2.1⟩

end TeamTapeSorting

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeSortingLayout
section
/-! # Per-processor layout of the physical team sorter

Each processor stages its own bounded probe records as successive read/write pairs, then
pads its block with the canonical empty slot. The global input address is the ordinary
row-major index. Extra power-of-two blocks start empty. These definitions identify the
block emitted by the physical buffer with the one consumed by the named-stack post-pass.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeSorting

open VPVNP BurstRAM RAMTape RAMMemory RAMSerialization RAMSort

attribute [local instance] portDecidableEq

variable {w e d : ℕ}

/-- Pack all probes in one local row into their bounded physical read/write slots. -/
def packRow : (rs : List (TeamRecords.Record (Word w))) →
    (∀ r ∈ rs, ProbeFits r) → List (WordRecord w)
  | [], _ => []
  | r :: rs, hf => wordPair r (hf r (by simp)) ++ packRow rs (fun z hz => hf z (List.mem_cons_of_mem _ hz))

/-- Doubling the number of slots accounts for every old-word check, including writes. -/
theorem length_packRow (rs : List (TeamRecords.Record (Word w))) (hf) :
    (packRow rs hf).length = 2*rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [packRow, wordPair, ih]; omega

/-- Widening the serialized slots gives the exact chronology-preserving expansion. -/
theorem packRow_decode (rs : List (TeamRecords.Record (Word w))) (hf) :
    (packRow rs hf).map WordRecord.record = rs.flatMap TeamRecords.pair := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [packRow, wordPair_decode, ih]

/-- Row-major packed record array. Missing positions within a block, and addresses past
the last virtual block, have the unique empty slot. -/
def rowInput (e : ℕ) (rows : Word d → List (WordRecord w)) (i : ℕ) : Option (WordRecord w) :=
  if hv : i / 2^(2+e) < 2^d then (rows ⟨i / 2^(2+e), hv⟩)[i % 2^(2+e)]? else none

private theorem rowInput_at (rows : Word d → List (WordRecord w)) (v : Word d)
    (i : Word (2+e)) : block (2+e) v.val (rowInput e rows) i = (rows v)[i.val]? := by
  simp [block, rowInput, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt i.isLt,
    Nat.mul_comm v.val, Nat.mod_eq_of_lt i.isLt, v.isLt]

/-- After closing the local pair buffer the physical post-pass reads its bytes verbatim. -/
theorem rawBlock_eq_emitted (hw : 2 ≤ w) (rows : Word d → List (WordRecord w)) (v : Word d) :
    rawBlock hw e v (rowInput e rows) = SortReplay.emittedBlock hw e (rows v) := by
  funext i
  rw [rawBlock, rowInput_at]
  rfl

private theorem row_occupied (rows : Word d → List (WordRecord w)) (v : Word d)
    (hfit : (rows v).length ≤ 4*2^e) :
    (List.ofFn (block (2+e) v.val (wire (rowInput e rows)))).filterMap OrderedSlot.record =
      (rows v).map WordRecord.record := by
  have eq : block (2+e) v.val (wire (rowInput e rows)) = fun i =>
      OrderedSlot.mk (((RecordBuffer.slots (2^e) (rows v)) (recordPosition e i)).map WordRecord.record) := by
    funext i
    apply congrArg OrderedSlot.mk
    apply congrArg (Option.map WordRecord.record)
    exact rowInput_at rows v i
  rw [eq, List.ofFn_congr (record_width e)]
  have hl : (List.ofFn fun i : Fin (4*2^e) =>
      OrderedSlot.mk (((RecordBuffer.slots (2^e) (rows v)) i).map WordRecord.record)) =
      (List.ofFn (RecordBuffer.slots (2^e) (rows v))).map
        (fun r => OrderedSlot.mk (r.map WordRecord.record)) := by rw [List.map_ofFn]; rfl
  change (List.ofFn fun i : Fin (4*2^e) =>
    OrderedSlot.mk (((RecordBuffer.slots (2^e) (rows v)) i).map WordRecord.record)).filterMap _ = _
  rw [hl, RecordBuffer.slots_list _ _ hfit, List.filterMap_map]
  simp [List.filterMap_append, List.filterMap_map]

/-- Recover every active slot exactly once and erase all padding in the global input. -/
theorem occupied_rowInput (rows : Word d → List (WordRecord w)) (hfit : ∀ v, (rows v).length ≤ 4*2^e) :
    occupied ((2+e)+d) (rowInput e rows) = (List.ofFn rows).flatten.map WordRecord.record := by
  rw [occupied, ← flatten_ofFn_blocks, List.filterMap_flatten, List.map_flatten]
  simp only [List.map_ofFn, Function.comp_def, row_occupied rows _ (hfit _)]

/-- The layout assigns each real processor its own original row and every virtual padding
processor an empty row. -/
def padRows {r : ℕ} {α : Type*} (rows : Fin r → List α) (v : Word (Nat.clog 2 r)) : List α :=
  if hv : v.val < r then rows ⟨v.val, hv⟩ else []

/-- Power-of-two padding adds no occupied records to the chronological concatenation. -/
theorem flatten_padRows {r : ℕ} {α : Type*} (rows : Fin r → List α) :
    (List.ofFn (padRows rows)).flatten = (List.ofFn rows).flatten := by
  let extra := 2 ^ Nat.clog 2 r - r
  have heq : 2 ^ Nat.clog 2 r = r+extra := by have := Nat.le_pow_clog (b := 2) (by decide) r; dsimp [extra]; omega
  rw [List.ofFn_congr heq, List.ofFn_add, List.flatten_append]
  have lhs : (fun i : Fin r => padRows rows (Fin.cast heq.symm (Fin.castAdd extra i))) = rows := by
    funext i; simp [padRows, i.isLt]
  have rhs : (fun i : Fin extra => padRows rows (Fin.cast heq.symm (Fin.natAdd r i))) =
      fun _ => [] := by funext i; simp [padRows]
  have he : ∀ k : ℕ, (List.replicate k ([] : List α)).flatten = [] := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih]
  simp only [rhs, List.ofFn_const, he, List.append_nil]
  exact congrArg (fun f : Fin r → List α => (List.ofFn f).flatten) lhs

/-- Per-processor raw memory sort, for any positive number of real processors. No
permutation of packed physical slots is required as a premise. Only the chronology
of the locally emitted probes is compared with the original RAM path. -/
theorem existsUnique_rowBits {r : ℕ} (hw : 2 ≤ w) (hc : 2^(Nat.clog 2 r)*2^e < 2^w)
    (rows : Fin r → List (TeamRecords.Record (Word w))) (hf : ∀ v, ∀ z ∈ rows v, ProbeFits z)
    (hfit : ∀ v, 2*(rows v).length ≤ 4*2^e)
    {es : List (TeamRecords.Access (Word w))} {rs : List (TeamRecords.Record (Word w))}
    (he : TeamRecords.Matches es rs) (ht : TeamRecords.Timed es)
    (hp : rs.Perm (List.ofFn rows).flatten) (t : ℕ) (hclock : siteBudget (Nat.clog 2 r) e w ≤ t) :
    let bytes := rowInput e (padRows (fun v => packRow (rows v) (hf v)))
    (∃! a : Fields (Nat.clog 2 r) e w, ∀ v,
      program.body.count (fun _ _ => 0) t (siteInput hw a v bytes) = 1) ↔
      rs = TeamRecords.transcript (fun _ => 0) es := by
  let packed := fun v => packRow (rows v) (hf v)
  let virtual := padRows packed
  have cap (v) : (virtual v).length ≤ 4*2^e := by
    by_cases hv : v.val < r
    · simpa [virtual, padRows, hv, packed, length_packRow] using hfit ⟨v.val,hv⟩
    · simp [virtual, padRows, hv]
  have hp' : (rs.flatMap TeamRecords.pair).Perm (occupied ((2+e)+Nat.clog 2 r) (rowInput e virtual)) := by
    rw [occupied_rowInput virtual cap, flatten_padRows, List.map_flatten]
    have eq : ((List.ofFn rows).flatten.flatMap TeamRecords.pair) =
        ((List.ofFn packed).map (List.map WordRecord.record)).flatten := by
      simp only [List.flatMap_def, List.map_flatten, List.map_ofFn, Function.comp_def, packed,
        packRow_decode, List.flatten_flatten]
    rw [← eq]
    exact hp.flatMap (fun _ _ => .refl _)
  exact existsUnique_bits_iff_transcript hw hc (rowInput e virtual) he ht hp' t hclock

end TeamTapeSorting

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeSortingLanes
section
/-! # Checking two virtual sorting blocks on one processor

The primary block always runs. On processors assigned a second, initially empty block,
an accepting halt of the first checker transfers to the second. A rejection terminates
immediately. The two sets of stacks are disjoint, so both terminal decisions are checked
on the same raw physical assignment, and the two clocks add.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeSorting.Lanes

open VPVNP RAMTape

private def onAccept {K Q : Type} (r : Routine K Q) : Routine K Q where
  entry := r.entry
  code q := match r.code q with
    | .halt true => .goto none
    | op => op

private theorem return_count {K Q : Type} [DecidableEq K] (r : Routine K Q)
    (n m weight : ℕ) (q : Option Q) (s : Stacks K) (hc : r.AllStopsFrom (fun _ _ => False) n q s)
    (c : ℕ → Stacks K → ℕ) (hnext : ∀ t ≥ m, ∀ z, c t z = weight) :
    (onAccept r).countFrom c (n+m) q s = r.countFrom (fun _ _ => 0) n q s * weight := by
  induction n generalizing q s with
  | zero => cases q <;> exact hc.elim
  | succ n ih =>
    cases q with
    | none => exact hc.elim
    | some q =>
      rw [Nat.succ_add, Routine.countFrom, Routine.countFrom]
      simp only [Routine.AllStopsFrom] at hc
      cases op : r.code q with
      | halt b => cases b <;> simp [onAccept, op, hnext _ (Nat.le_add_left ..)]
      | choose l u =>
        simp only [onAccept, op] at hc ⊢
        exact (congrArg₂ (·+·) (ih _ _ hc.1) (ih _ _ hc.2)).trans (Nat.add_mul ..).symm
      | _ => simp only [onAccept, op] at hc ⊢; exact ih _ _ hc

private theorem return_stops {K Q : Type} [DecidableEq K] (r : Routine K Q)
    (n m : ℕ) (q : Option Q) (s : Stacks K) (hc : r.AllStopsFrom (fun _ _ => False) n q s)
    (c : ℕ → Stacks K → Prop) (hnext : ∀ t ≥ m, ∀ z, c t z) :
    (onAccept r).AllStopsFrom c (n+m) q s := by
  induction n generalizing q s with
  | zero => cases q <;> exact hc.elim
  | succ n ih =>
    cases q with
    | none => exact hc.elim
    | some q =>
      rw [Nat.succ_add, Routine.AllStopsFrom]
      simp only [Routine.AllStopsFrom] at hc
      cases op : r.code q with
      | halt b => cases b <;> simp [onAccept, op, hnext _ (Nat.le_add_left ..)]
      | choose l u => simp only [onAccept, op] at hc ⊢; exact ⟨ih _ _ hc.1, ih _ _ hc.2⟩
      | _ => simp only [onAccept, op] at hc ⊢; exact ih _ _ hc

variable {K : Type} [DecidableEq K]

/-- Sequential conjunction of two closed finite checkers on distinct banks, with the
accepting first checker handing off normally to the second. -/
def both (r : FiniteRoutine K) : FiniteRoutine (Bool × K) :=
  ((FiniteRoutine.ofRoutine (onAccept r.body)).onPorts (Prod.mk false)).followedBy
    (r.onPorts (Prod.mk true))

/-- On an owner of two virtual blocks the two observed path counts multiply, and all
branches finish within the sum of the clocks. Counts are uniform over caller continuations. -/
theorem both_spec (r : FiniteRoutine K) (s : Stacks (Bool × K)) (n m a b : ℕ)
    (hfirst : (∀ c, r.body.count c n (s ∘ Prod.mk false) = a) ∧
      (∀ c, r.body.AllStops c n (s ∘ Prod.mk false)))
    (hsecond : ∀ t ≥ m, (∀ c, r.body.count c t (s ∘ Prod.mk true) = b) ∧
      (∀ c, r.body.AllStops c t (s ∘ Prod.mk true))) :
    (∀ c, (both r).body.count c (n+m) s = a*b) ∧ (∀ c, (both r).body.AllStops c (n+m) s) := by
  have inj (flag : Bool) : Function.Injective (Prod.mk flag : K → Bool × K) := fun _ _ h => (Prod.mk.inj h).2
  have rest (z : Stacks K) : installStacks (Prod.mk false) s z ∘ Prod.mk true = s ∘ Prod.mk true := by
    funext k
    exact installStacks_outside _ _ (by simp)
  constructor
  · intro c
    change (((FiniteRoutine.ofRoutine (onAccept r.body)).onPorts (Prod.mk false)).body.followedBy
      (r.onPorts (Prod.mk true)).body).count c (n+m) s = _
    rw [Routine.count_followedBy, FiniteRoutine.count_onPorts _ _ (inj false)]
    exact (return_count r.body n m b _ _ (hfirst.2 _) _ (fun t ht z => by
      rw [FiniteRoutine.count_onPorts _ _ (inj true), rest]
      exact (hsecond t ht).1 _)).trans (congrArg (· * b) (hfirst.1 _))
  · intro c
    change (((FiniteRoutine.ofRoutine (onAccept r.body)).onPorts (Prod.mk false)).body.followedBy
      (r.onPorts (Prod.mk true)).body).AllStops c (n+m) s
    rw [Routine.allStops_followedBy, FiniteRoutine.allStops_onPorts _ _ (inj false)]
    apply return_stops r.body n m _ _ (hfirst.2 _)
    intro t ht z
    rw [FiniteRoutine.allStops_onPorts _ _ (inj true), rest]
    exact (hsecond t ht).2 _

attribute [local instance] TeamTapeSorting.portDecidableEq

/-- In particular the paired read/write checker validates both sorted blocks, including
the extra block at a non-power-of-two team size, in twice the single-block time. -/
theorem pairedSites {d e w : ℕ} (hw : 2 ≤ w) (hc : 2^d*2^e < 2^w)
    (fields : TeamTapeSorting.Fields d e w) (v₀ v₁ : BurstRAM.Word d)
    (x : ℕ → Option (RAMSerialization.WordRecord w)) (t : ℕ) (ht : siteBudget d e w ≤ t) :
    let s : Stacks (Bool × TeamTapeSorting.Port) := fun p => siteInput hw fields (if p.1 then v₁ else v₀) x p.2
    let ok (v : BurstRAM.Word d) := FormatAt hw hc fields v ∧
      BurstRAM.MemoryAt (memory hw hc fields) v (RAMSort.block (2+e) v.val (wire x))
    (∀ c, (both TeamTapeSorting.program).body.count c (t+t) s =
        @ite ℕ (ok v₀ ∧ ok v₁) (Classical.propDecidable _) 1 0) ∧
      (∀ c, (both TeamTapeSorting.program).body.AllStops c (t+t) s) := by
  classical
  intro s ok
  have h₀ := program_spec hw hc fields v₀ x t ht
  have h₁ (u) (hu : t ≤ u) := program_spec hw hc fields v₁ x u (ht.trans hu)
  obtain ⟨h, stops⟩ := both_spec TeamTapeSorting.program s t t _ _ h₀ h₁
  refine ⟨fun c => (h c).trans ?_, stops⟩
  change (@ite ℕ (ok v₀) (Classical.propDecidable _) 1 0) *
    (@ite ℕ (ok v₁) (Classical.propDecidable _) 1 0) = _
  by_cases h₀ : ok v₀ <;> by_cases h₁ : ok v₁ <;> simp [h₀, h₁]

end TeamTapeSorting.Lanes

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeInputRouteCut
section
/-! # Routing a processor's interior bits to its physical sort registers

A real owner handles at most two virtual blocks. For each block the routing stream
contains its previous record, sent record, and the Batcher send/receive bits in schedule
order. The cutter stages these disjoint fields while retaining the rest of the stream and
all registers of the processor's initialization and instruction verifier.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute

open VPVNP BurstRAM RAMTape

/-- Input parser and initialized record buffer, public comparison-bit count, input-cutter
workspaces, and two post-pass banks for the virtual blocks of a single owner. -/
inductive Port where
  | entry (p : TeamTapeInput.Entry.Port)
  | suffixSize
  | work (p : InputPort)
  | post (lane : Bool) (p : SitePost.Port)
  deriving DecidableEq, Fintype

/-- The actual interior link stream retained by the input splitter. -/
abbrev source : Port := .entry (.inl (.cut .incident))

/-- The preserved padded address word also supplies the sorter-word width. -/
abbrev widthSource : Port := .entry (.inr .start)

private abbrev count := Port.work .count
private abbrev scratch := Port.work .tmp

/-- Three serialized fields of one virtual post-pass. -/
inductive Field where
  | previous | sent | comparisons
  deriving DecidableEq

/-- The exact post-pass destination used by the boundary and sorting checks. -/
def Field.sink : Field → SitePost.Port
  | .previous => SitePost.previousPort
  | .sent => SitePost.sentPort
  | .comparisons => SitePost.incidentPort

/-- Width source for a boundary field or comparison payload. -/
def template : Field → Port
  | .previous | .sent => widthSource
  | .comparisons => .suffixSize

/-- A boundary field has five words; a comparison payload uses one bit tally. -/
def copies : Field → ℕ
  | .previous | .sent => 5
  | .comparisons => 1

private def marks (f : Field) : ℕ → FiniteRoutine Port
  | 0 => .ret
  | k+1 => (WordCopy.mapWord scratch count (fun _ => true) (template f)).followedBy (marks f k)

private theorem marks_runs (f : Field) (k : ℕ) (s : Stacks Port) (hs : s scratch = []) :
    (marks f k).Runs (k*(5*(s (template f)).length+2)+1) s
      (Function.update s count (List.replicate (k*(s (template f)).length) true ++ s count)) := by
  induction k generalizing s with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add, List.replicate_zero, List.nil_append, Function.update_eq_self]
    exact Routine.runs_ret s
  | succ k ih =>
    let L := (s (template f)).length
    let mid := Function.update s count (List.replicate L true ++ s count)
    have h₁ : (WordCopy.mapWord scratch count (fun _ => true) (template f)).Runs (5*L+2) s mid := by
      simpa [mid,L,List.map_const'] using WordCopy.mapWord_run scratch count (fun _ => true)
        (by cases f <;> decide : template f ≠ scratch) (by cases f <;> decide) (by decide) s hs
    have h₂ := ih mid (by simpa [mid] using hs)
    have eq : mid (template f) = s (template f) := by cases f <;> rfl
    rw [eq] at h₂
    change (marks f k).Runs (k*(5*L+2)+1) mid
      (Function.update mid count (List.replicate (k*L) true ++ mid count)) at h₂
    change (marks f (k+1)).Runs ((k+1)*(5*L+2)+1) s
      (Function.update s count (List.replicate ((k+1)*L) true ++ s count))
    rw [show (k+1)*(5*L+2)+1 = (5*L+2)+(k*(5*L+2)+1) by ring, Nat.succ_mul k L, List.replicate_add]
    simpa only [marks, mid, Function.update_self, Function.update_idem, List.append_assoc]
      using h₁.followedBy h₂

private def readerPorts (lane : Bool) (f : Field) : InputPort → Port
  | .input => source
  | .header => .post lane f.sink
  | p => .work p

private theorem reader_inj (lane : Bool) (f : Field) : Function.Injective (readerPorts lane f) := by
  intro i j h; cases i <;> cases j <;> simp_all [readerPorts]

/-- Extract one raw field in its original bit order; the sizes of endpoint records are five
times the physical word width. -/
def take (lane : Bool) (f : Field) : FiniteRoutine Port :=
  (marks f (copies f)).followedBy
    ((FiniteRoutine.ofRoutine (InputReader.readField .header)).onPorts (readerPorts lane f))

/-- Full poststate after one extraction. This specifies exactly which two stacks change. -/
def putField (s : Stacks Port) (lane : Bool) (f : Field) (data suffix : List Bool) : Stacks Port :=
  Function.update (Function.update s source suffix) (.post lane f.sink)
    (data ++ s (.post lane f.sink))

/-- Bound-independent run on arbitrary raw bits, including malformed record tags. -/
theorem take_runs (lane : Bool) (f : Field) (s : Stacks Port) (data suffix : List Bool)
    (hin : s source = data ++ suffix) (hlen : data.length = copies f * (s (template f)).length)
    (hc : s count = []) (ht : s scratch = []) :
    (take lane f).Runs (10*data.length+2*copies f+3) s (putField s lane f data suffix) := by
  let mid := Function.update s count (List.replicate data.length true)
  have hm := marks_runs f (copies f) s ht
  rw [← hlen, hc, List.append_nil] at hm
  have hd := InputReader.readField_runs (mid ∘ readerPorts lane f) .header data suffix hin
    (by change mid count = _; exact Function.update_self ..) ht
  have hr : ((FiniteRoutine.ofRoutine (InputReader.readField .header)).onPorts (readerPorts lane f)).Runs
      (5*data.length+2) mid (putField s lane f data suffix) := by
    apply (FiniteRoutine.ofRoutine (InputReader.readField .header)).runs_onPorts_framed (reader_inj lane f) hd
    · intro p; rfl
    · intro p
      cases p <;> simp [putField, InputReader.fieldResult, InputReader.Field.counter, InputReader.Field.output,
        readerPorts, mid, hc]
    · intro p hp
      have h₁ : p ≠ source := fun e => hp .input e.symm
      have h₂ : p ≠ .post lane f.sink := fun e => hp .header e.symm
      have h₃ : p ≠ count := fun e => hp .count e.symm
      simp [putField,mid,h₁,h₂,h₃]
  have he : copies f*(5*(s (template f)).length+2)+1+(5*data.length+2) =
      10*data.length+2*copies f+3 := by rw [hlen]; ring
  simpa only [take, he] using hm.followedBy hr

end TeamTapeInputRoute

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeInputRoute
section
/-! # Extracting the Batcher and boundary fields of the virtual blocks at a real owner

The comparison suffix has exactly forty bits per bucket unit, word bit, and cross-site
sorting layer. The two boundary records each have five words. Absent boundaries use the
canonical zero clamp. All supplied link bits are data for the actual post-pass, including
malformed encodings. A real owner with two virtual blocks uses the same cutter twice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute

open VPVNP BurstRAM RAMTape RAMLayout RAMBoundary TeamTapeSorting
open RAMTape.Boundary (recordBytes)

variable {d e w : ℕ}

/-- Comparator suffix in the exact layer/direction/record/bit order inspected by SitePost. -/
def comparisonBits (a : Fields d e w) (v : Word d) : List Bool :=
  (List.ofFn (incidentBits (embedFields a) v)).drop (16*w)

/-- Public size of the comparison payload, in bits. -/
def comparisonSize (d e w : ℕ) : ℕ := 40*2^e*w*(d+1).choose 2

@[simp] theorem comparisonBits_length (a : Fields d e w) (v : Word d) :
    (comparisonBits a v).length = comparisonSize d e w := by
  simp [comparisonBits, width_eq, comparisonSize]

/-- Serialized virtual-block link segment cut from the owner's interior stream. -/
def rowBits (a : Fields d e w) (v : Word d) : List Bool :=
  recordBytes (incoming a v) ++ (recordBytes (outgoing a v) ++ comparisonBits a v)

@[simp] theorem rowBits_length (a : Fields d e w) (v : Word d) :
    (rowBits a v).length = 10*w + comparisonSize d e w := by simp [rowBits]; omega

/-- Consume precisely one virtual block's routing segment. -/
def row (lane : Bool) : FiniteRoutine Port :=
  ((take lane .previous).followedBy (take lane .sent)).followedBy (take lane .comparisons)

/-- All time for the physical field cutters, including formation of their unary counters. -/
def rowTime (w L : ℕ) := 100*w+10*L+31

/-- The source advances, the three post-pass ports receive their bit streams, and all
other stacks keep their exact contents. -/
def routed (lane : Bool) (a : Fields d e w) (v : Word d) (rest : List Bool) (s : Stacks Port) : Stacks Port :=
  let prev := recordBytes (incoming a v)
  let sent := recordBytes (outgoing a v)
  let cmp := comparisonBits a v
  let x := putField s lane .previous prev (sent ++ (cmp ++ rest))
  let y := putField x lane .sent sent (cmp ++ rest)
  putField y lane .comparisons cmp rest

/-- Starting from any raw assignment, this virtual site receives exactly its predecessor,
successor and comparator payloads. A trailing second virtual block or any other fields
remain available to the owner's continuation. -/
theorem row_runs (lane : Bool) (a : Fields d e w) (v : Word d) (s : Stacks Port) (rest : List Bool)
    (hin : s source = rowBits a v ++ rest) (hw : (s widthSource).length = w)
    (hc : (s .suffixSize).length = comparisonSize d e w) (hmarks : s (.work .count) = [])
    (ht : s (.work .tmp) = []) :
    (row lane).Runs (rowTime w (comparisonSize d e w)) s (routed lane a v rest s) := by
  let prev := recordBytes (incoming a v)
  let sent := recordBytes (outgoing a v)
  let cmp := comparisonBits a v
  let x := putField s lane .previous prev (sent ++ (cmp ++ rest))
  let y := putField x lane .sent sent (cmp ++ rest)
  have h₁ := take_runs lane .previous s prev (sent ++ (cmp ++ rest))
    (by simpa [rowBits,prev,sent,cmp,List.append_assoc] using hin)
    (by simp [copies,template,prev,hw]) hmarks ht
  have h₂ := take_runs lane .sent x sent (cmp ++ rest)
    (by simp [x,putField]) (by simp [copies,template,x,putField,sent,hw])
    (by simpa [x,putField] using hmarks) (by simpa [x,putField] using ht)
  have h₃ := take_runs lane .comparisons y cmp rest
    (by simp [y,putField]) (by simp [copies,template,y,x,putField,cmp,hc])
    (by simpa [y,x,putField] using hmarks) (by simpa [y,x,putField] using ht)
  have h := (h₁.followedBy h₂).followedBy h₃
  simp only [prev,sent,cmp, Boundary.length_recordBytes,comparisonBits_length,copies] at h
  convert h using 1 <;> first | rfl | (unfold rowTime; omega)

/-- The source and public layout after routing. -/
theorem routed_frame (lane : Bool) (a : Fields d e w) (v : Word d) (rest : List Bool) (s : Stacks Port) :
    routed lane a v rest s source = rest ∧ routed lane a v rest s widthSource = s widthSource ∧
    routed lane a v rest s .suffixSize = s .suffixSize ∧
    ∀ p, routed lane a v rest s (.work p) = s (.work p) := by simp [routed, putField]

/-- Each named sorting port receives exactly its field. These equations allow the verifier
to identify its initial bank after a raw extraction, even when boundary tags are malformed. -/
theorem routed_fields (lane : Bool) (a : Fields d e w) (v : Word d) (rest : List Bool) (s : Stacks Port) :
    let r := routed lane a v rest s
    r (.post lane SitePost.previousPort) = recordBytes (incoming a v) ++ s (.post lane SitePost.previousPort) ∧
    r (.post lane SitePost.sentPort) = recordBytes (outgoing a v) ++ s (.post lane SitePost.sentPort) ∧
    r (.post lane SitePost.incidentPort) = comparisonBits a v ++ s (.post lane SitePost.incidentPort) := by
  have h₁ : SitePost.incidentPort ≠ SitePost.previousPort := by decide
  have h₂ : SitePost.incidentPort ≠ SitePost.sentPort := by decide
  have h₃ : SitePost.sentPort ≠ SitePost.previousPort := by decide
  simp [routed, putField, Field.sink, h₁, h₂, h₃, h₁.symm, h₂.symm, h₃.symm]

/-- If two virtual blocks share an owner, one table dispatches their separate field banks
in succession. -/
def twoRows : FiniteRoutine Port := (row false).followedBy (row true)

/-- The two fields of each boundary and all Batcher records reach the correct virtual banks
with the same uniform clock, leaving any unrelated routing suffix in place. -/
theorem twoRows_runs (a : Fields d e w) (first second : Word d) (s : Stacks Port) (rest : List Bool)
    (hin : s source = rowBits a first ++ (rowBits a second ++ rest)) (hw : (s widthSource).length = w)
    (hc : (s .suffixSize).length = comparisonSize d e w) (hmarks : s (.work .count) = [])
    (ht : s (.work .tmp) = []) :
    twoRows.Runs (2*rowTime w (comparisonSize d e w)) s
      (routed true a second rest (routed false a first (rowBits a second ++ rest) s)) := by
  have h₁ := row_runs false a first s _ hin hw hc hmarks ht
  obtain ⟨hsource,hwidth,hsize,hwork⟩ := routed_frame false a first (rowBits a second ++ rest) s
  have h₂ := row_runs true a second _ rest hsource (hwidth ▸ hw) (hsize ▸ hc)
    ((hwork .count).trans hmarks) ((hwork .tmp).trans ht)
  simpa only [twoRows, two_mul] using h₁.followedBy h₂

end TeamTapeInputRoute

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeInputRouteSize
section
/-! # Decoding the public comparator suffix size on the saved literal

The row cutter obtains its sole extra numerical parameter from a tagged binary field
immediately following the public buffer parameters. Its unary working tally is constructed
by the same finite binary-to-tally table used by the physical input splitter. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute

open VPVNP BurstRAM RAMTape TeamTapeSorting

/-- Install the existing public-length reader in the parser's scratch bank, directing its
decoded unary output to the comparator size register. -/
def sizePort : TeamTapeInput.Port → Port
  | .cut .incidentCount => .suffixSize
  | p => .entry (.inl p)

private theorem sizePort_inj : Function.Injective sizePort := by
  intro i j h
  rcases i with i | i | _ | _ | _ <;> rcases j with j | j | _ | _ | _ <;>
    first | cases i <;> cases j <;> simp_all [sizePort] | cases i <;> simp_all [sizePort] |
      cases j <;> simp_all [sizePort] | simp_all [sizePort]

/-- Read the next tagged parameter from the still-retained literal prefix. -/
def readSize : FiniteRoutine Port := (TeamTapeInput.readLength .routing).onPorts sizePort

/-- Public binary parameter as it is written on the processor's literal tape. -/
def sizeBits (n d e w : ℕ) : List Bool :=
  Evaluator.InputBank.fieldBits (TeamTapeInput.digits n (comparisonSize d e w))

/-- After reading the tagged length, the literal remainder is preserved, the unary count
matches the actual Batcher suffix, and all other parser registers remain in place. -/
theorem readSize_runs (n d e w : ℕ) (hsize : comparisonSize d e w ≤ n)
    (s : Stacks Port) (rest : List Bool)
    (hin : s (.entry (.inl (.peek .input))) = sizeBits n d e w ++ rest)
    (hb : s (.entry (.inl .bits)) = []) (hh : s (.entry (.inl .high)) = [])
    (hs : s (.entry (.inl .scratch)) = []) (hc : s .suffixSize = []) :
    ∃ t ≤ 7*comparisonSize d e w + 9*Nat.clog 2 (n+1)+3,
      readSize.Runs t s (Function.update (Function.update s (.entry (.inl (.peek .input))) rest)
        .suffixSize (List.replicate (comparisonSize d e w) true)) := by
  let L := comparisonSize d e w
  let bs := TeamTapeInput.digits n L
  let out := Function.update (Function.update s (.entry (.inl (.peek .input))) rest) .suffixSize (List.replicate L true)
  obtain ⟨t,ht,run⟩ := TeamTapeInput.readLength_runs .routing (s ∘ sizePort) bs rest hin hb hh hs hc
  have eq : TapeWord.value bs = L := TeamTapeInput.digits_value hsize
  rw [eq] at ht run
  have hl : bs.length = Nat.clog 2 (n+1) := length_wordBits _
  rw [hl] at ht
  refine ⟨t,ht,?_⟩
  apply (TeamTapeInput.readLength .routing).runs_onPorts_framed sizePort_inj run
  · intro i; rfl
  · intro i; rcases i with i | i | _ | _ | _ <;> first | cases i <;> rfl | rfl
  · intro i hi
    have h₁ : i ≠ .entry (.inl (.peek .input)) := fun e => hi (.peek .input) e.symm
    have h₂ : i ≠ .suffixSize := fun e => hi (.cut .incidentCount) e.symm
    simp [h₁,h₂]

end TeamTapeInputRoute

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamContractionWiresSort
section
/-! # Exact wire positions of the virtual sorting exchanges

There is one variable per internal boundary-record bit and one per source/layer/block bit.
The opposite endpoint names the same XOR-partner send. Missing boundary ports are physical
zero fields and introduce no summation variable. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.Wires

open VPVNP BurstRAM RAMLayout RAMTape RAMSerialization RAMBoundary
open TeamTapeSorting (Fields embedFields incoming outgoing)
open TeamTapeInputRoute (comparisonSize comparisonBits rowBits)
open RAMTape.Boundary (recordBytes)

/-- One actual sender for each physical sorting or interblock boundary bit. -/
abbrev SortEdge (d e W : ℕ) :=
  (Fin (2^d-1) × Fin (5*W)) ⊕ (Layer d × (Word d × Fin (blockBits (2^e) W)))

variable {d e W : ℕ}

/-- Unrestricted assignments to precisely the real sorting wires are in bijection with
the two typed families of raw fields, including invalid record tags. -/
def sortEquiv : (SortEdge d e W → Bool) ≃ Fields d e W where
  toFun f := (fun u => (arrayBits 5 W).symm (fun i => f (.inl (u,i))),
    fun l v j => f (.inr (l,v,j)))
  invFun a
    | .inl (u,j) => arrayBits 5 W (a.1 u) j
    | .inr (l,v,j) => a.2 l v j
  left_inv f := by
    funext i; rcases i with ⟨u,j⟩ | ⟨l,v,j⟩
    · change arrayBits 5 W ((arrayBits 5 W).symm _) j = _
      rw [Equiv.apply_symm_apply]
    · rfl
  right_inv a := by
    apply Prod.ext
    · funext u; exact (arrayBits 5 W).symm_apply_apply _
    · rfl

/-- Incoming predecessor and outgoing successor boundary slots, including their zero clamps. -/
def boundarySlot (before : Bool) (v : Word d) (j : Fin (5*W)) : Option (SortEdge d e W) :=
  if before then
    if h : 0 < v.val then some (.inl (⟨v.val-1,by have := v.isLt; omega⟩,j)) else none
  else if h : v.val+1 < 2^d then some (.inl (⟨v.val,by omega⟩,j)) else none

private theorem recordBytes_raw (s : Fin 5 → Word W) :
    recordBytes s = List.ofFn (arrayBits 5 W s) := by
  have h := (SuccessorFields.raw_eq_flatten_words (arrayBits 5 W s)).symm
  simpa only [Boundary.recordBytes,Boundary.recordWords,Equiv.symm_apply_apply] using h

private theorem zeros_at (i : Fin (5*W)) : arrayBits 5 W (fun _ => 0) i = false := by
  obtain ⟨⟨j,k⟩,rfl⟩ := finProdFinEquiv.surjective i
  rw [arrayBits_at,wordBits_zero]

private theorem boundary_read (f : SortEdge d e W → Bool) (before : Bool) (v : Word d) :
    List.ofFn (fun j => (boundarySlot before v j).elim false f) =
      recordBytes (if before then incoming (sortEquiv f) v else outgoing (sortEquiv f) v) := by
  rw [recordBytes_raw]
  apply congrArg List.ofFn
  funext i
  cases before
  · by_cases h : v.val+1 < 2^d
    · simp [boundarySlot,TeamTapeSorting.outgoing,h,sortEquiv]
    · simp [boundarySlot,TeamTapeSorting.outgoing,h,zeros_at]
  · by_cases h : 0 < v.val
    · simp [boundarySlot,incoming,h,sortEquiv]
    · simp [boundarySlot,incoming,h,zeros_at]

private def incidentIndex (i : Fin (comparisonSize d e W)) : Fin (width d (2^e) W) :=
  ⟨16*W+i.val, by rw [width_eq]; exact Nat.add_lt_add_left i.isLt _⟩

/-- Each retained comparator bit refers to the sending site in its physical XOR exchange. -/
def comparisonSlot (v : Word d) (i : Fin (comparisonSize d e W)) : Option (SortEdge d e W) :=
  match (offset d (2^e) W).symm (incidentIndex i) with
  | .inl _ => none
  | .inr (l,dir,j) => some (.inr (l,if dir = 0 then v else l.partner v,j))

private theorem comparison_at (f : SortEdge d e W → Bool) (v : Word d) (i : Fin (comparisonSize d e W)) :
    (comparisonSlot v i).elim false f = incidentBits (embedFields (sortEquiv f)) v (incidentIndex i) := by
  generalize hk : (offset d (2^e) W).symm (incidentIndex i) = k
  have he : offset d (2^e) W k = incidentIndex i := by rw [← hk,Equiv.apply_symm_apply]
  unfold comparisonSlot
  rw [hk,← he,incidentBits_offset]
  rcases k with ⟨dir,j⟩ | ⟨l,dir,j⟩
  · have hval := congrArg Fin.val he
    rw [offset_successor] at hval
    change 8*W*dir.val+j.val = 16*W+i.val at hval
    have hj := j.isLt
    fin_cases dir <;> simp only [Nat.mul_zero,Nat.mul_one] at hval <;> omega
  · fin_cases dir
    · exact (incident_send (embedFields (sortEquiv f)) (.inr (l,v,j))).symm
    · exact (incident_receive_sort (embedFields (sortEquiv f)) l v j).symm

private theorem comparisons_read (f : SortEdge d e W → Bool) (v : Word d) :
    List.ofFn (fun i => (comparisonSlot v i).elim false f) = comparisonBits (sortEquiv f) v := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    have hi' : i < comparisonSize d e W := by simpa using hi
    simp only [List.getElem_ofFn,comparisonBits,List.getElem_drop]
    exact comparison_at f v ⟨i,hi'⟩

/-- Literal slot names for one virtual bank in exactly the order read by the physical
sorter, including the predecessor and successor record fields. -/
def sortSlots (v : Word d) : List (Option (SortEdge d e W)) :=
  List.ofFn (boundarySlot true v) ++ (List.ofFn (boundarySlot false v) ++ List.ofFn (comparisonSlot v))

/-- Real boundary fields and raw comparator messages are recovered from one assignment
of the actual physical wires. -/
theorem sortSlots_read (f : SortEdge d e W → Bool) (v : Word d) :
    (sortSlots v).map (fun k => k.elim false f) = rowBits (sortEquiv f) v := by
  simp only [sortSlots,List.map_append,List.map_ofFn,Function.comp_def,rowBits]
  rw [boundary_read f true v,boundary_read f false v,comparisons_read]
  rfl

@[simp] theorem sortSlots_length (v : Word d) :
    (sortSlots v : List (Option (SortEdge d e W))).length = 10*W+comparisonSize d e W := by
  simp [sortSlots]; omega

end TeamContraction.Wires

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamTapeInputRouteBank
section
/-! # Identification of the extracted bit fields with the physical sorting bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute

open VPVNP BurstRAM RAMTape RAMLayout RAMBoundary TeamTapeSorting
open RAMTape.Boundary (recordBytes blockBytes)

variable {d e w : ℕ}

/-- Only the parser's retained incident source and the three specified post-pass ports
can change. This also frames the complete ordinary RAM and private-call verification. -/
theorem routed_other (lane : Bool) (a : Fields d e w) (v : Word d) (rest : List Bool) (s : Stacks Port)
    (k : Port) (hi : k ≠ source) (hp : k ≠ .post lane SitePost.previousPort)
    (hs : k ≠ .post lane SitePost.sentPort) (hc : k ≠ .post lane SitePost.incidentPort) :
    routed lane a v rest s k = s k := by simp [routed,putField,Field.sink,hi,hp,hs,hc]

/-- A complete sorting bank with its three routed fields initially vacant becomes the
bank of the original post-pass, bit for bit. -/
theorem routed_post_bank (lane : Bool) (a : Fields d e w) (v : Word d) (rest : List Bool)
    (s : Stacks Port) (slots : ℕ) (addr block flags : List Bool)
    (hbank : s ∘ Port.post lane = SitePost.rawBank d w slots addr block [] flags [] []) :
    routed lane a v rest s ∘ Port.post lane = SitePost.rawBank d w slots addr block
      (comparisonBits a v) flags (recordBytes (incoming a v)) (recordBytes (outgoing a v)) := by
  have he (i : SitePost.Port) : s (.post lane i) = SitePost.rawBank d w slots addr block [] flags [] [] i :=
    congrFun hbank i
  obtain ⟨hprev,hsent,hcmp⟩ := routed_fields lane a v rest s
  funext i
  by_cases hp : i = SitePost.previousPort
  · subst i; rw [he, show SitePost.rawBank d w slots addr block [] flags [] [] SitePost.previousPort = [] from rfl, List.append_nil] at hprev; exact hprev
  by_cases ho : i = SitePost.sentPort
  · subst i; rw [he, show SitePost.rawBank d w slots addr block [] flags [] [] SitePost.sentPort = [] from rfl, List.append_nil] at hsent; exact hsent
  by_cases hc : i = SitePost.incidentPort
  · subst i; rw [he, show SitePost.rawBank d w slots addr block [] flags [] [] SitePost.incidentPort = [] from rfl, List.append_nil] at hcmp; exact hcmp
  rw [Function.comp_apply, routed_other _ _ _ _ _ _ (by simp) (by simpa) (by simpa) (by simpa), he]
  rcases i with (c | (((r|z)|o)|u)) | extra
  · cases c <;> rfl
  · cases r <;> first | rfl | exact (hc rfl).elim
  · cases z <;> rfl
  · cases o <;> rfl
  · cases u; rfl
  · cases extra <;> first | rfl | exact (hp rfl).elim | exact (ho rfl).elim

/-- After routing, the concrete post-pass bank is precisely the typed prestate used in
the correctness theorem of the sort and boundary checker. -/
theorem routed_prestate {h : ℕ} (lane : Bool) (a : Fields d e w) (v : Word d) (rest : List Bool)
    (s : Stacks Port) (x : SortReplay.State h w)
    (hb : s ∘ Port.post lane = SitePost.rawBank d w (2^h) (wordBits v)
      (blockBytes (List.ofFn x.1)) [] x.2 [] []) :
    routed lane a v rest s ∘ Port.post lane = SitePost.prestate v (incoming a v)
      (outgoing a v) x (comparisonBits a v) := by
  rw [SitePost.prestate_eq_raw]
  exact routed_post_bank lane a v rest s _ _ _ _ hb

end TeamTapeInputRoute

end BorderVNP
end Computability
end OAI
end
