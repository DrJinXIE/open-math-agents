-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0098x0
import OAI.Fused.B0128x3
import OAI.Fused.B0175x1
import OAI.Fused.B0072x13
import OAI.Fused.B0137
import OAI.Fused.B0075x0
import OAI.Fused.B0074x0
import OAI.Fused.B0182
import OAI.Fused.B0159x2
import OAI.Fused.B0128x0
import OAI.Fused.B0159x0

-- SOURCE OAI.Computability.VPVNP.RAMTapeInputParameters
section
/-!
# Preparing the physical reader's field lengths

Copy the unary input length before computing the address width and the live
bucket on separate passes. The incident width calculation reads both results,
after which the bucket tally can be erased. The raw input and the reader's data
fields are carried through every pass.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputParameters

/-- Work ports for the saved length, unary bucket, and the separate bucket and incident-width
computations. -/
inductive Work (K L : Type) where
  | lengthCopy | bucket | bucketWork (k : K) | widthWork (l : L)
  deriving DecidableEq, Fintype

private abbrev Registers (K L : Type) := InputPort ⊕ Work K L
private abbrev ones (k : ℕ) := List.replicate k true

variable {K L : Type} [DecidableEq K] [DecidableEq L]

private def frame (base : Stacks InputPort) (size copy address bucket incident : ℕ) :
    Stacks (Registers K L)
  | .inl .size => ones size
  | .inl .addressCount => ones address
  | .inl .incidentCount => ones incident
  | .inl .tmp => []
  | .inl i => base i
  | .inr .lengthCopy => ones copy
  | .inr .bucket => ones bucket
  | .inr (.bucketWork _) | .inr (.widthWork _) => []

private def copyPort : CeilLog.Port → Registers K L
  | .src => .inl .size
  | .tmp => .inl .tmp
  | .out => .inr .lengthCopy

private def addressPort : CeilLog.Port → Registers K L
  | .src => .inr .lengthCopy
  | .tmp => .inl .tmp
  | .out => .inl .addressCount

private def copyLength : FiniteRoutine (Registers K L) :=
  (FiniteRoutine.ofRoutine (Tally.copyAdd CeilLog.Port.src .out .tmp)).onPorts copyPort

private def addressWidth (B : ℕ) : FiniteRoutine (Registers K L) :=
  FiniteRoutine.ofStackCode (CeilLog.code B) addressPort .scan (· == .done)

private theorem copy_run (base : Stacks InputPort) (n : ℕ) :
    (copyLength (K := K) (L := L)).Runs (5*n+2) (frame base n 0 0 0 0) (frame base n n 0 0 0) := by
  let s : Tally.State CeilLog.Port := fun i => if i = .src then n else 0
  have run := Tally.copyAdd_runs CeilLog.Port.src .out .tmp (by decide) (by decide) (by decide) s rfl
  apply FiniteRoutine.runs_onPorts_framed _ (by intro a b h; cases a <;> cases b <;> simp_all [copyPort]) run
  · intro i; cases i <;> rfl
  · intro i; cases i <;> simp [frame, copyPort, Tally.encode, s, Function.update]
  · rintro (i | u) h
    · cases i <;> rfl
    · cases u <;> first | rfl | exact (h .out rfl).elim

private theorem address_run (B n : ℕ) (base : Stacks InputPort) :
    (addressWidth (K := K) (L := L) B).Runs (CeilLog.cost B n)
      (frame base n n 0 0 0) (frame base n 0 (B * Nat.clog 2 n) 0 0) := by
  apply FiniteRoutine.runs_ofStackCode_framed
    (by intro a b h; cases a <;> cases b <;> simp_all [addressPort])
    rfl rfl (fun z hz => by simp only [beq_iff_eq] at hz; subst z; rfl) (CeilLog.runs B n [])
  · intro i; cases i <;> rfl
  · intro i; cases i <;> simp [frame, CeilLog.store, addressPort]
  · rintro (i | u) h
    · cases i <;> first | rfl | exact (h .out rfl).elim
    · cases u <;> first | rfl | exact (h .src rfl).elim

private def clearCode : StackCode Unit Bool
  | false => .pop () (fun b => b.isNone)
  | true => .halt true

private def clearBucket : FiniteRoutine (Registers K L) :=
  FiniteRoutine.ofStackCode clearCode (fun _ => .inr .bucket) false id

private theorem clear_run (base : Stacks InputPort) (d H width : ℕ) :
    (clearBucket (K := K) (L := L)).Runs (H+1) (frame base 0 0 d H width) (frame base 0 0 d 0 width) := by
  have hh (h : ℕ) : StackRuns clearCode (h+1) false (fun _ => ones h) true (fun _ => []) := by
    induction h with
    | zero => exact .cons (.pop rfl) (.nil ..)
    | succ h ih =>
      refine .cons (.pop rfl) ?_
      convert ih using 1
      · simp [ones, List.replicate_succ]
      · funext j; cases j; simp [ones, List.replicate_succ]
  apply FiniteRoutine.runs_ofStackCode_framed (fun _ _ _ => Subsingleton.elim ..) rfl rfl
    (by intro z hz; cases z <;> simp_all [clearCode]) (hh H)
  · intro i; cases i; rfl
  · intro i; cases i; rfl
  · rintro (i | u) h
    · cases i <;> rfl
    · cases u <;> first | rfl | exact (h () rfl).elim

private def bucketPort : InputBucketFromSize.Port → Registers InputBucketFromSize.Port L
  | .size => .inl .size
  | .bucket => .inr .bucket
  | r => .inr (.bucketWork r)

private def computeBucket (p q : ℕ) (hq : 0 < q) :
    FiniteRoutine (Registers InputBucketFromSize.Port L) :=
  (InputBucketFromSize.routine p q hq).onPorts bucketPort

private theorem computeBucket_run (base : Stacks InputPort) (d p q n : ℕ)
    (hq : 0 < q) (hpq : p ≤ q) (hn : 1 ≤ n) :
    ∃ t ≤ InputBucketFromSize.clockCoefficient p q * (n+1)^2,
      (computeBucket (L := L) p q hq).Runs t (frame base n 0 d 0 0)
        (frame base 0 0 d (2^BurstRAM.roundedUp p q n) 0) := by
  obtain ⟨t, ht, run⟩ := InputBucketFromSize.runs p q n hq hpq hn
  refine ⟨t, ht, ?_⟩
  apply FiniteRoutine.runs_onPorts_framed _ (by intro a b h; cases a <;> cases b <;> simp_all [bucketPort]) run
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · rintro (i | u) h
    · cases i <;> first | rfl | exact (h .size rfl).elim
    · cases u <;> first | rfl | exact (h .bucket rfl).elim

/-- Scratch bank for preparing the physical input fields with the bucket and width subroutines. -/
abbrev Scratch := Work InputBucketFromSize.Port InputWidth.Port

private def widthPort : InputWidth.Port → InputPort ⊕ Scratch
  | .address => .inl .addressCount
  | .bucket => .inr .bucket
  | .incident => .inl .incidentCount
  | r => .inr (.widthWork r)

private def incidentWidth : FiniteRoutine (InputPort ⊕ Scratch) :=
  (FiniteRoutine.ofRoutine InputWidth.program.code).onPorts widthPort

private theorem incident_run (base : Stacks InputPort) (d H : ℕ) :
    incidentWidth.Runs (InputWidth.program.work (InputWidth.initial d H))
      (frame base 0 0 d H 0) (frame base 0 0 d H (RAMLayout.width d H ((d+10)^4))) := by
  apply FiniteRoutine.runs_onPorts_framed _ (by intro a b h; cases a <;> cases b <;> simp_all [widthPort])
    (InputWidth.runs d H)
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · rintro (i | u) h
    · cases i <;> first | rfl | exact (h .incident rfl).elim
    · cases u <;> rfl

/-- The only length-dependent data are on stacks. The finite control depends
on the fixed address multiplier and rational exponent. -/
def routineKeep (B p q : ℕ) (hq : 0 < q) : FiniteRoutine (InputPort ⊕ Scratch) :=
  ((copyLength.followedBy (addressWidth B)).followedBy (computeBucket p q hq)).followedBy incidentWidth

/-- A parser-only run erases the bucket tally after preparing the two lengths. -/
def routine (B p q : ℕ) (hq : 0 < q) : FiniteRoutine (InputPort ⊕ Scratch) :=
  (routineKeep B p q hq).followedBy clearBucket

/-- The parameter stage preserves all reader stacks outside its working registers. -/
def readerFrame (base : Stacks InputPort) (size copy d H width : ℕ) : Stacks (InputPort ⊕ Scratch) :=
  frame base size copy d H width

/-- Parser stacks with their literal input and the unary counters. -/
def bank (raw : List Bool) (size copy d H width : ℕ) : Stacks (InputPort ⊕ Scratch) :=
  readerFrame (InputReader.prepared raw 0 0 []) size copy d H width

theorem bank_inl (raw : List Bool) (size copy d H width : ℕ) (i : InputPort) :
    bank raw size copy d H width (.inl i) =
      InputReader.prepared raw d width (List.replicate size true) i := by cases i <;> rfl

@[simp] theorem bank_bucket (raw : List Bool) (size copy d H width : ℕ) :
    bank raw size copy d H width (.inr .bucket) = List.replicate H true := rfl

theorem bank_inr_other (raw : List Bool) (size d H width : ℕ) (i : Scratch) (hi : i ≠ .bucket) :
    bank raw size 0 d H width (.inr i) = [] := by cases i <;> first | rfl | contradiction

theorem bank_inr_empty (raw : List Bool) (size d width : ℕ) (i : Scratch) :
    bank raw size 0 d 0 width (.inr i) = [] := by cases i <;> rfl

/-- Sum of instruction bounds for the five passes. -/
private def prepBudget (B p q n : ℕ) : ℕ :=
  let d := B * Nat.clog 2 n
  let H := 2^BurstRAM.roundedUp p q n
  5*n+2 + CeilLog.cost B n + InputBucketFromSize.clockCoefficient p q * (n+1)^2 +
    InputWidth.program.work (InputWidth.initial d H)

/-- Step budget for preparing field widths, including erasure of the unary bucket copy. -/
def budget (B p q n : ℕ) := prepBudget B p q n + (2^BurstRAM.roundedUp p q n + 1)

set_option maxHeartbeats 1000000 in
private theorem keep_framed (B p q n : ℕ) (hq : 0 < q) (hpq : p ≤ q) (hn : 1 ≤ n)
    (base : Stacks InputPort) :
    let d := B * Nat.clog 2 n
    let H := 2^BurstRAM.roundedUp p q n
    ∃ t ≤ prepBudget B p q n, (routineKeep B p q hq).Runs t (readerFrame base n 0 0 0 0)
      (readerFrame base 0 0 d H (RAMLayout.width d H ((d+10)^4))) := by
  let d := B * Nat.clog 2 n
  let H := 2^BurstRAM.roundedUp p q n
  obtain ⟨t, ht, hb⟩ := computeBucket_run (L := InputWidth.Port) base d p q n hq hpq hn
  have copy := copy_run (K := InputBucketFromSize.Port) (L := InputWidth.Port) base n
  have addr := address_run (K := InputBucketFromSize.Port) (L := InputWidth.Port) B n base
  have first := FiniteRoutine.Runs.followedBy copy addr
  have second := FiniteRoutine.Runs.followedBy first hb
  have third := FiniteRoutine.Runs.followedBy second (incident_run base d H)
  refine ⟨_, ?_, third⟩
  unfold prepBudget
  exact Nat.add_le_add_right (Nat.add_le_add_left ht _) _

/-- Keep the bucket tally for subsequent validation after parsing the address and incident fields. -/
theorem runs_keep (B p q n : ℕ) (hq : 0 < q) (hpq : p ≤ q) (hn : 1 ≤ n) (raw : List Bool) :
    let d := B * Nat.clog 2 n
    let H := 2^BurstRAM.roundedUp p q n
    ∃ t ≤ budget B p q n, (routineKeep B p q hq).Runs t (bank raw n 0 0 0 0)
      (bank raw 0 0 d H (RAMLayout.width d H ((d+10)^4))) := by
  obtain ⟨t, ht, h⟩ := keep_framed B p q n hq hpq hn (InputReader.prepared raw 0 0 [])
  exact ⟨t, ht.trans (Nat.le_add_right ..), h⟩

theorem runs_framed (B p q n : ℕ) (hq : 0 < q) (hpq : p ≤ q) (hn : 1 ≤ n)
    (base : Stacks InputPort) :
    let d := B * Nat.clog 2 n
    let H := 2^BurstRAM.roundedUp p q n
    ∃ t ≤ budget B p q n, (routine B p q hq).Runs t (readerFrame base n 0 0 0 0)
      (readerFrame base 0 0 d 0 (RAMLayout.width d H ((d+10)^4))) := by
  let d := B * Nat.clog 2 n
  let H := 2^BurstRAM.roundedUp p q n
  obtain ⟨t, ht, h⟩ := keep_framed B p q n hq hpq hn base
  exact ⟨_, Nat.add_le_add_right ht _, FiniteRoutine.Runs.followedBy h
    (clear_run base d H (RAMLayout.width d H ((d+10)^4)))⟩

/-- On the physical input tape the address and incident counts become available
to the parser and all private scratch stacks finish empty. -/
theorem runs (B p q n : ℕ) (hq : 0 < q) (hpq : p ≤ q) (hn : 1 ≤ n) (raw : List Bool) :
    let d := B * Nat.clog 2 n
    let H := 2^BurstRAM.roundedUp p q n
    ∃ t ≤ budget B p q n, (routine B p q hq).Runs t (bank raw n 0 0 0 0)
      (bank raw 0 0 d 0 (RAMLayout.width d H ((d+10)^4))) :=
  runs_framed B p q n hq hpq hn _

/-- A constant depending only on the address multiplier and fixed exponent. -/
def clockCoefficient (B p q : ℕ) : ℕ :=
  7 + (B+32) + InputBucketFromSize.clockCoefficient p q + 917*(B+13)^7 + 3

/-- A polynomial clock for preparing both input fields, uniform in the tape length. -/
theorem budget_le (B p q n : ℕ) (hq : 0 < q) (hpq : p ≤ q) (hn : 1 ≤ n) :
    budget B p q n ≤ clockCoefficient B p q * (n+1)^7 := by
  let d := B * Nat.clog 2 n
  let H := 2^BurstRAM.roundedUp p q n
  have hc : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide : 1 < 2)).le
  have hd : d ≤ B*n := Nat.mul_le_mul_left _ hc
  have hH : H ≤ 2*n := InputBucketFromSize.bucket_le hq hpq hn
  have hw : d+H+11 ≤ (B+13)*(n+1) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
    omega
  have h₁ : n+1 ≤ (n+1)^7 := by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos n) (by decide : 1 ≤ 7)
  have h₂ : (n+1)^2 ≤ (n+1)^7 := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)
  have hcopy : 5*n+2 ≤ 7*(n+1)^7 := by
    apply (show 5*n+2 ≤ 7*(n+1) by omega).trans
    exact Nat.mul_le_mul_left _ h₁
  have hlog := (CeilLog.cost_le B n).trans (Nat.mul_le_mul_left _ h₁)
  have hwidth := (InputWidth.work_le_seventh d H).trans
    (Nat.mul_le_mul_left 917 (Nat.pow_le_pow_left hw 7))
  rw [Nat.mul_pow, ← Nat.mul_assoc] at hwidth
  have hclear : H+1 ≤ 3*(n+1)^7 := (show H+1 ≤ 3*(n+1) by omega).trans (Nat.mul_le_mul_left _ h₁)
  have hsum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hcopy hlog)
    (Nat.mul_le_mul_left (InputBucketFromSize.clockCoefficient p q) h₂)) hwidth) hclear
  simpa only [budget, prepBudget, clockCoefficient, d, H, Nat.add_mul] using hsum

end RAMTape.InputParameters

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortLayerRowsModel
section
/-!
# Streams after a prefix of sorting rows

The local record array is immutable during one layer. The selected records
accumulate in reverse bit order and the row checks accumulate in reverse
row order. At a cross-site stride the unread messages are suffixes of the
supplied outgoing and incoming fields.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortLayerRows

open BurstRAM RAMSort RAMBoundary Boundary

variable {h d w : ℕ}

/-- Right comparator operand at a row, obtained from the partner in the local block for a local
stride and from the received row for a cross-site stride. -/
def other (s : Stage (h+d)) (current recv : Wires h (RawSlot w)) (i : Word h) : RawSlot w :=
  if s.stride < h then current (peerIndex s i) else recv i

/-- Output record at this row after comparing it with its partner and applying the stage's
minimum-or-maximum orientation. -/
def selected (s : Stage (h+d)) (v : Word d) (current recv : Wires h (RawSlot w))
    (i : Word h) : RawSlot w :=
  SortRow.chosen (keepMin s v i) (current i) (other s current recv i)

/-- Per-row validity bits checking both operands' formats and, on a cross-site stride, equality
of the sent record with the current row. -/
def checks (s : Stage (h+d)) (current send recv : Wires h (RawSlot w)) (i : Word h) : List Bool :=
  SortRow.selectOK (current i) (other s current recv i) ::
    (if s.stride < h then [] else [SortRow.verifyOK (current i) (send i)])

/-- The pending suffix for a given direction. On a local stride the following
fields have not been consumed. -/
def pending (s : Stage (h+d)) (field : Wires h (RawSlot w)) (tail : List Bool) (k : ℕ) : List Bool :=
  if s.stride < h then tail else blockBytes ((List.ofFn field).drop k) ++ tail

/-- Bits of the first k chosen records in reverse order prepended to the existing next-block
stack. -/
def pushed (f : Wires h (RawSlot w)) (next : List Bool) (k : ℕ) : List Bool :=
  (blockBytes ((List.ofFn f).take k)).reverse ++ next

/-- Flags for the first k completed rows, stacked in reverse row order ahead of earlier flags. -/
def latched (f : Word h → List Bool) (flags : List Bool) (k : ℕ) : List Bool :=
  ((List.ofFn f).take k).reverse.flatten ++ flags

theorem pending_cross {s : Stage (h+d)} (hj : ¬s.stride < h) (field : Wires h (RawSlot w))
    (tail : List Bool) (i : Word h) :
    pending s field tail i.val = recordBytes (field i) ++ pending s field tail (i.val+1) := by
  have hi : i.val < (List.ofFn field).length := by simp
  simp [pending, hj, List.drop_eq_getElem_cons hi, blockBytes, List.append_assoc]

theorem pushed_succ (f : Wires h (RawSlot w)) (next : List Bool) (i : Word h) :
    pushed f next (i.val+1) = (recordBytes (f i)).reverse ++ pushed f next i.val := by
  have hi : i.val < (List.ofFn f).length := by simp
  simp [pushed, List.take_succ_eq_append_getElem hi, blockBytes, List.append_assoc]

theorem latched_succ (f : Word h → List Bool) (flags : List Bool) (i : Word h) :
    latched f flags (i.val+1) = f i ++ latched f flags i.val := by
  have hi : i.val < (List.ofFn f).length := by simp
  simp [latched, List.take_succ_eq_append_getElem hi, List.append_assoc]

/-- Ambient state between callbacks, with all address and record scratch free. -/
def prefixBank (s : Stage (h+d)) (v : Word d) (current send recv : Wires h (RawSlot w))
    (next sendTail recvTail flags : List Bool) (k : ℕ) : Stacks Data :=
  bank v s.phase s.stride w (blockBytes (List.ofFn current)) (pushed (selected s v current recv) next k)
    (pending s send sendTail k) (pending s recv recvTail k) (latched (checks s current send recv) flags k)

/-- The incident stream at layer entry, beginning with the stage's record block exactly when
the stride crosses sites. -/
def fieldsBefore (s : Stage (h+d)) (field : Wires h (RawSlot w)) (tail : List Bool) :=
  if s.stride < h then tail else blockBytes (List.ofFn field) ++ tail

theorem prefixBank_zero (s : Stage (h+d)) (v : Word d) (current send recv : Wires h (RawSlot w))
    (next sendTail recvTail flags : List Bool) :
    prefixBank s v current send recv next sendTail recvTail flags 0 =
      bank v s.phase s.stride w (blockBytes (List.ofFn current)) next
        (fieldsBefore s send sendTail) (fieldsBefore s recv recvTail) flags := by
  simp [prefixBank, pushed, pending, latched, fieldsBefore, blockBytes]

theorem prefixBank_all (s : Stage (h+d)) (v : Word d) (current send recv : Wires h (RawSlot w))
    (next sendTail recvTail flags : List Bool) :
    prefixBank s v current send recv next sendTail recvTail flags (2^h) =
      bank v s.phase s.stride w (blockBytes (List.ofFn current))
        ((blockBytes (List.ofFn (selected s v current recv))).reverse ++ next) sendTail recvTail
        ((List.ofFn (checks s current send recv)).reverse.flatten ++ flags) := by
  have ht {α : Type} (f : Word h → α) : (List.ofFn f).take (2^h) = List.ofFn f :=
    List.take_of_length_le (by simp)
  have hd {α : Type} (f : Word h → α) : (List.ofFn f).drop (2^h) = [] :=
    List.drop_eq_nil_of_le (by simp)
  simp [prefixBank, pushed, pending, latched, ht, hd, blockBytes]

/-- The counter pass and the two physical record lookups per row have a quadratic
bound in the local row count, with linear dependence on the two widths. -/
def budget (h d w a j : ℕ) : ℕ :=
  6*h+7 + 2^h*(SortRowAddress.budget h d a j + 4096*(2^h+1)*(w+1) + 4*h+6)

theorem budget_le (s : Stage (h+d)) :
    budget h d w s.phase s.stride ≤ 8192*(2^h+1)^2*(h+d+w+1) := by
  let N := 2^h
  let m := h+d+w+1
  have ha := s.phase_le
  have hj := s.stride_lt
  have hm : 1 ≤ m := by dsimp [m]; omega
  let C := (N+1)*m
  have hn : 1 ≤ N+1 := Nat.succ_pos _
  have hnm : h+d+w+1 ≤ C := Nat.le_mul_of_pos_left m hn
  have hnn : N ≤ C := (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hm)
  have hmul : (N+1)*(w+1) ≤ C := Nat.mul_le_mul_left _ (by dsimp [m]; omega)
  have hstep : SortRowAddress.budget h d s.phase s.stride + 4096*(N+1)*(w+1) + 4*h+6 ≤
      8192*((N+1)*m) := by
    unfold SortRowAddress.budget
    rw [Nat.mul_assoc 4096]
    change 28*h+16*d+6*s.phase+12*s.stride+7*N+29 + 4096*((N+1)*(w+1)) + 4*h+6 ≤ 8192*C
    omega
  have hsmall : 6*h+7 ≤ 8192*C := by omega
  calc
    budget h d w s.phase s.stride ≤ 8192*((N+1)*m) + N*(8192*((N+1)*m)) :=
      Nat.add_le_add hsmall (Nat.mul_le_mul_left N hstep)
    _ = 8192*(N+1)^2*m := by ring

end RAMTape.SortLayerRows

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortOneStageModel
section
/-! # The incident stream and cost of one physical sorting layer -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortOneStage

open BurstRAM RAMSort RAMBoundary Boundary

variable {h d w : ℕ}

/-- The next two physical blocks precede the remaining stream at a cross-site layer. -/
def stream (s : Stage (h+d)) (send recv : Wires h (RawSlot w)) (tail : List Bool) : List Bool :=
  if s.stride < h then tail else blockBytes (List.ofFn send) ++ (blockBytes (List.ofFn recv) ++ tail)

theorem prepare_runs (s : Stage (h+d)) (v : Word d) (current send recv : Wires h (RawSlot w))
    (tail flags : List Bool) :
    ∃ t ≤ 6*h+8+SortBoundary.splitCost (2^h) w,
      prepare.Runs t (bank v s.phase s.stride w h (blockBytes (List.ofFn current)) [] []
        (stream s send recv tail) flags)
        (bank v s.phase s.stride w h (blockBytes (List.ofFn current)) []
          (SortLayerRows.fieldsBefore s send []) (SortLayerRows.fieldsBefore s recv tail) flags) := by
  by_cases hl : s.stride < h
  · simp only [stream, SortLayerRows.fieldsBefore, hl, ↓reduceIte]
    exact ⟨_, by omega, prepare_local v s.phase s.stride w h _ _ _ hl⟩
  · simp only [stream, SortLayerRows.fieldsBefore, hl, ↓reduceIte, List.append_nil]
    exact ⟨_, by omega, prepare_cross v s.phase s.stride w h _ _ _ _ (by omega) (by simp)⟩

/-- A common bound for all stages, covering split, row visits, and block reversal. -/
def budget (h d w : ℕ) :=
  6*h+8 + SortBoundary.splitCost (2^h) w + 8192*(2^h+1)^2*(h+d+w+1) + 3*(2^h*(5*w)) + 2

theorem budget_le (h d w : ℕ) : budget h d w ≤ 16384*(2^h+1)^2*(h+d+w+1) := by
  let n := 2^h
  let m := h+d+w+1
  have hnm : n*(w+1) ≤ (n+1)^2*m := by
    gcongr
    · calc
        n ≤ (n+1)*1 := by simp
        _ ≤ (n+1)*(n+1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le _))
        _ = _ := (pow_two _).symm
    · dsimp [m]; omega
  have hbase : m ≤ (n+1)^2*m := Nat.le_mul_of_pos_left _ (by positivity)
  have hn : n ≤ n*(w+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hw : n*w ≤ n*(w+1) := Nat.mul_le_mul_left _ (by omega)
  change 6*h+8 + (n*(40*w+17)+4) + 8192*(n+1)^2*m + 3*(n*(5*w)) + 2 ≤ 16384*(n+1)^2*m
  rw [Nat.mul_add, show n*(40*w) = 40*(n*w) by ring, show n*(5*w) = 5*(n*w) by ring,
    Nat.mul_assoc 8192, Nat.mul_assoc 16384, Nat.mul_comm n 17]
  dsimp only [m] at hbase ⊢
  dsimp only [m] at hnm
  omega

end RAMTape.SortOneStage

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortClock
section
/-! # Pathwise clock for the physical sorting passes -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortStages

open BurstRAM Filter

/-- Includes every phase update, row scan, split and array reversal. -/
def ticks (h d w : ℕ) :=
  (h+d)*((SortOneStage.budget h d w+6)*(h+d)+5)+1

/-- The sorting part of the physical stack computation fits a fixed power
when the address and word lengths fit in `n` and the block has at most
eight records per input bit. -/
theorem ticks_le {n h d w : ℕ} (hn : 4000010 ≤ n) (hb : 2^h ≤ 8*n)
    (ha : h+d ≤ n) (hw : w ≤ n) : ticks h d w ≤ n^6 := by
  have h₁ : (2^h+1)^2 ≤ (9*n)^2 := Nat.pow_le_pow_left (by omega) _
  have h₂ : h+d+w+1 ≤ 3*n := by omega
  have hl := (SortOneStage.budget_le h d w).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left 16384 h₁) h₂)
  have hp : SortOneStage.budget h d w + 6 ≤ 4000000*n^3 := by
    rw [show 16384*(9*n)^2*(3*n)=3981312*n^3 by ring] at hl
    have hpos : 0 < n^3 := pow_pos (by omega) _
    omega
  calc
    ticks h d w ≤ n*((4000000*n^3)*n+5)+1 :=
      Nat.add_le_add_right (Nat.mul_le_mul ha (Nat.add_le_add_right (Nat.mul_le_mul hp ha) _)) _
    _ = 4000000*n^5 + 5*n + 1 := by ring
    _ ≤ 4000010*n^5 := by
      have hsmall : n ≤ n^5 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<n) (by decide : 1 ≤ 5)
      omega
    _ ≤ n^6 := by rw [show n^6=n*n^5 by ring]; exact Nat.mul_le_mul_right _ hn

/-- In the paper's live construction the constant `B` only affects the
length threshold. The bound applies to every raw incident assignment. -/
theorem eventually_ticks_le (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ e, 2^e ≤ 2*n →
      ticks (2+e) (addressWidth B n) ((addressWidth B n + 10)^4) ≤ n^6 := by
  filter_upwards [eventually_word_stage_le B (B+4), eventually_ge_atTop 4000010] with n hstage hn e he
  have hd : addressWidth B n ≤ B*(n.log2+1) := Nat.mul_le_mul_left _ (clog_le_log2_succ n)
  have hpower : 2^e ≤ 2^(Nat.clog 2 n + 1) :=
    he.trans (by rw [pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right 2 (Nat.le_pow_clog (by decide : 1 < 2) n))
  have hbits := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpower
  have hst : 2+e+addressWidth B n ≤ (B+4)*(n.log2+1) := by
    rw [Nat.add_mul]
    have := clog_le_log2_succ n
    omega
  obtain ⟨hw, ha⟩ := hstage _ _ hd hst
  exact ticks_le hn (by rw [pow_add]; omega) ha hw

end RAMTape.SortStages

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortReplayRow
section
/-! # Comparison outcomes and flags on one physical sorting row -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortReplay

open BurstRAM RAMSort RAMMemory RAMBoundary

variable {h d w : ℕ}

/-- Return the operand chosen by a minimum or maximum comparison, with the
same equality convention as the finite comparator. -/
def pick (keepMin : Bool) (a b : OrderedSlot (Word w)) : OrderedSlot (Word w) :=
  if decide (a ≤ b) == keepMin then a else b

theorem parsed_chosen (hw : 2 ≤ w) (keepMin : Bool) (a b : RawSlot w) :
    parsedSlot hw (SortRow.chosen keepMin a b) = pick keepMin (parsedSlot hw a) (parsedSlot hw b) := by
  simp only [SortRow.chosen, Sorter.leDecision_eq hw, pick]
  split <;> rfl

theorem chosen_canonical (hw : 2 ≤ w) (keepMin : Bool) {a b : RawSlot w}
    (ha : Canonical hw a) (hb : Canonical hw b) : Canonical hw (SortRow.chosen keepMin a b) := by
  unfold SortRow.chosen
  split <;> assumption

theorem selectOK_iff (hw : 2 ≤ w) (a b : RawSlot w) :
    SortRow.selectOK a b = true ↔ Canonical hw a ∧ Canonical hw b := by
  simp only [SortRow.selectOK, Bool.and_eq_true, canonical_observed hw]

theorem verifyOK_iff (hw : 2 ≤ w) (a b : RawSlot w) :
    SortRow.verifyOK a b = true ↔ (Canonical hw a ∧ Canonical hw b) ∧ a = b := by
  simp only [SortRow.verifyOK, Bool.and_eq_true, selectOK_iff hw, Sorter.equalDecision_eq, decide_eq_true_eq]

private def rowBit (s : Stage (h+d)) (v : Fin (2^d)) (i : Fin (2^h)) : Bool :=
  let g := v.val*2^h+i.val
  g.testBit s.stride == g.testBit s.phase

private theorem bit_eq (s : Stage (h+d)) (v : Fin (2^d)) (i : Fin (2^h)) :
    (decide ((wireIndex h v.val i.val).eval < (wirePartner h v.val i.val s.stride).eval) ==
      decide ((directionBit h v.val i.val s.phase).eval = 0)) = rowBit s v i := by
  rw [wireIndex_eval, wirePartner_eval, directionBit_eval, orientation]
  rfl

variable (hw : 2 ≤ w) (raw : ℕ → Bool) (s : Stage (h+d)) (v : Fin (2^d))
  (cur : Wires h (OrderedSlot (Word w))) (i : Fin (2^h))

theorem cross_ok (hc : h ≤ s.stride) :
    (scanRow hw raw s v cur i).ok = true ↔
      Canonical hw (fieldWords w raw s 0 i) ∧ Canonical hw (fieldWords w raw s 1 i) ∧
      parsedSlot hw (fieldWords w raw s 0 i) = cur i := by
  simp only [scanRow, hc, dite_true, readSlot_eq, compareSlots_result]
  by_cases ho : Canonical hw (fieldWords w raw s 0 i) <;>
    by_cases hi : Canonical hw (fieldWords w raw s 1 i) <;>
    simp [ho, hi, Bool.and_eq_true]
  rw [ite_eq_left ho, Option.getD_some]
  exact ⟨fun h => ⟨ho,hi,le_antisymm h.1.2 h.2⟩,
    fun h => ⟨⟨⟨ho,hi⟩,h.2.2.le⟩,h.2.2.ge⟩⟩

theorem cross_value (hc : h ≤ s.stride) (hi : Canonical hw (fieldWords w raw s 1 i)) :
    (scanRow hw raw s v cur i).slot =
      pick ((v.val*2^h+i.val).testBit s.stride == (v.val*2^h+i.val).testBit s.phase)
        (cur i) (parsedSlot hw (fieldWords w raw s 1 i)) := by
  simp only [scanRow, hc, dite_true, readSlot_eq]
  change (if (compareSlots _ _).1 == _ then cur i else _) = _
  rw [compareSlots_result, bit_eq, ite_eq_left hi, Option.getD_some]
  rfl

theorem local_ok (hc : s.stride < h) : (scanRow hw raw s v cur i).ok = true := by
  simp [scanRow, Nat.not_le.mpr hc]

theorem local_value (hc : s.stride < h) :
    (scanRow hw raw s v cur i).slot =
      pick ((v.val*2^h+i.val).testBit s.stride == (v.val*2^h+i.val).testBit s.phase)
        (cur i) (cur ⟨partner s.stride i, partner_lt i.isLt hc⟩) := by
  simp only [scanRow, Nat.not_le.mpr hc, dite_false]
  change (if (compareSlots _ _).1 == _ then cur i else _) = _
  rw [compareSlots_result, bit_eq]
  rfl

end RAMTape.SortReplay

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortReplayLayer
section
/-! # One materialized sorting layer agrees with the checked RAM replay

The machine compares arbitrary fixed-width record fields. Its initially
canonical local block supplies the left operand at every row. If every
new row flag passes, the next block is canonical and parses to the checked
replay's next block. The acceptance test also covers malformed incident fields.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortReplay

open BurstRAM RAMMemory RAMSort RAMBoundary SortLayerRows

variable {h d w : ℕ}

/-- The current block of raw five-word rows and the accumulated Boolean validity flags of the
physical replay. -/
abbrev State (h w : ℕ) := Wires h (RawSlot w) × List Bool

/-- Replay one bitonic stage using its incident send and receive fields, replacing the local
block by the selected rows and accumulating their checks. -/
def update (raw : ℕ → Bool) (v : Word d) (x : State h w) (s : Stage (h+d)) : State h w :=
  let send := fieldWords w raw s 0
  let recv := fieldWords w raw s 1
  (selected s v x.1 recv, (List.ofFn (SortLayerRows.checks s x.1 send recv)).reverse.flatten ++ x.2)

/-- Parse every raw five-word row in a physical block to the ordered slot used in the checked
sorting replay. -/
abbrev decoded (hw : 2 ≤ w) (x : Wires h (RawSlot w)) : Wires h (OrderedSlot (Word w)) :=
  fun i => parsedSlot hw (x i)

/-- Each raw row of this block is exactly the canonical encoding of its parsed slot. -/
abbrev CanonicalBlock (hw : 2 ≤ w) (x : Wires h (RawSlot w)) := ∀ i, Canonical hw (x i)

private theorem checks_row (hw : 2 ≤ w) (raw : ℕ → Bool) (s : Stage (h+d)) (v : Word d)
    (cur : Wires h (RawSlot w)) (hcur : CanonicalBlock hw cur) (i : Word h) :
    (SortLayerRows.checks s cur (fieldWords w raw s 0) (fieldWords w raw s 1) i).all id = true ↔
      (scanRow hw raw s v (decoded hw cur) i).ok = true := by
  by_cases hc : s.stride < h
  · rw [local_ok hw raw s v _ i hc]
    simp only [SortLayerRows.checks, other, hc, ite_true, List.all_cons, List.all_nil,
      id_eq, Bool.and_true, selectOK_iff hw]
    exact ⟨fun _ => trivial, fun _ => ⟨hcur _, hcur _⟩⟩
  · rw [cross_ok hw raw s v _ i (Nat.le_of_not_gt hc)]
    simp only [SortLayerRows.checks, other, hc, ite_false, List.all_cons, List.all_nil,
      id_eq, Bool.and_true, Bool.and_eq_true, selectOK_iff hw, verifyOK_iff hw]
    constructor
    · rintro ⟨⟨_, hi⟩, ⟨_, ho⟩, he⟩
      exact ⟨ho, hi, congrArg (parsedSlot hw) he.symm⟩
    · rintro ⟨ho, hi, he⟩
      exact ⟨⟨hcur i, hi⟩, ⟨hcur i, ho⟩, ((parsed_eq_iff hw ho (hcur i)).mp he).symm⟩

private theorem accepted_row (hw : 2 ≤ w) (raw : ℕ → Bool) (s : Stage (h+d)) (v : Word d)
    (cur : Wires h (RawSlot w)) (i : Word h)
    (hp : (SortLayerRows.checks s cur (fieldWords w raw s 0) (fieldWords w raw s 1) i).all id = true) :
    let result := selected s v cur (fieldWords w raw s 1) i
    Canonical hw result ∧ parsedSlot hw result = (scanRow hw raw s v (decoded hw cur) i).slot := by
  have hsel := (selectOK_iff hw ..).mp (Bool.and_eq_true_iff.mp hp).1
  refine ⟨chosen_canonical hw _ hsel.1 hsel.2, ?_⟩
  by_cases hc : s.stride < h
  · rw [local_value hw raw s v _ i hc]
    simp only [selected, parsed_chosen, other, hc, ite_true, peerIndex, dite_true, keepMin]
  · have hi : Canonical hw (fieldWords w raw s 1 i) := by simpa only [other, hc, ite_false] using hsel.2
    rw [cross_value hw raw s v _ i (Nat.le_of_not_gt hc) hi]
    simp only [selected, parsed_chosen, other, hc, ite_false, keepMin]

private theorem all_rows {α : Type} {n : ℕ} (f : Fin n → α) (p : α → Bool) :
    (List.ofFn f).all p = true ↔ ∀ i, p (f i) = true := by
  simp [List.all_eq_true, List.mem_ofFn]

private theorem new_flags (hw : 2 ≤ w) (raw : ℕ → Bool) (s : Stage (h+d)) (v : Word d)
    (cur : Wires h (RawSlot w)) (hcur : CanonicalBlock hw cur) :
    (List.ofFn (SortLayerRows.checks s cur (fieldWords w raw s 0) (fieldWords w raw s 1))).reverse.flatten.all id =
      (scanLayer hw raw s v (decoded hw cur)).ok := by
  apply Bool.eq_iff_iff.mpr
  rw [List.all_flatten, List.all_reverse, all_rows]
  simp only [scanLayer, Vector.getElem_ofFn, all_rows, id_eq]
  exact forall_congr' (checks_row hw raw s v cur hcur)

/-- Existing failure flags are retained even when this layer sees arbitrary bits. -/
theorem update_retains (raw : ℕ → Bool) (v : Word d) (x : State h w) (s : Stage (h+d))
    (hp : (update raw v x s).2.all id = true) : x.2.all id = true := by
  simp only [update, List.all_append, Bool.and_eq_true] at hp
  exact hp.2

theorem update_flags (hw : 2 ≤ w) (raw : ℕ → Bool) (v : Word d) (x : State h w)
    (s : Stage (h+d)) (hcur : CanonicalBlock hw x.1) :
    (update raw v x s).2.all id =
      (x.2.all id && (scanLayer hw raw s v (decoded hw x.1)).ok) := by
  simp only [update, List.all_append, new_flags hw raw s v x.1 hcur]
  exact Bool.and_comm ..

theorem update_output (hw : 2 ≤ w) (raw : ℕ → Bool) (v : Word d) (x : State h w)
    (s : Stage (h+d)) (hp : (update raw v x s).2.all id = true) :
    CanonicalBlock hw (update raw v x s).1 ∧
      decoded hw (update raw v x s).1 = (scanLayer hw raw s v (decoded hw x.1)).block := by
  simp only [update, List.all_append, Bool.and_eq_true, List.all_flatten, List.all_reverse, all_rows] at hp
  have rows := fun i => accepted_row hw raw s v x.1 i (hp.1 i)
  exact ⟨fun i => (rows i).1, funext fun i => by simp only [scanLayer, Vector.getElem_ofFn, update, decoded]; exact (rows i).2⟩

end RAMTape.SortReplay

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortReplay
section
/-! # Acceptance and output of the chronological physical sorting replay

A failed check is retained through every remaining stage, irrespective of
the later messages. On a successful prefix the physical block is canonical,
so the next stage starts from the exact block of the checked word-work scan.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortReplay

open BurstRAM RAMSort RAMMemory RAMBoundary

variable {h d w : ℕ}

theorem fold_retains (raw : ℕ → Bool) (v : Word d) (ss : List (Stage (h+d))) (x : State h w)
    (hp : (ss.foldl (update raw v) x).2.all id = true) : x.2.all id = true := by
  induction ss generalizing x with
  | nil => exact hp
  | cons s ss ih => exact update_retains raw v x s (ih _ hp)

/-- Starting from any canonical local block and any saved check flags, both
sort scans have the same acceptance. When they pass, parsing the physical
output gives the replayed record array. -/
theorem fold_spec (hw : 2 ≤ w) (raw : ℕ → Bool) (v : Word d) (ss : List (Stage (h+d)))
    (x : State h w) (hcur : CanonicalBlock hw x.1) :
    let final := ss.foldl (update raw v) x
    let checked := scanStages hw raw v ss (decoded hw x.1)
    (final.2.all id = (x.2.all id && checked.ok)) ∧
      (final.2.all id = true → CanonicalBlock hw final.1 ∧ decoded hw final.1 = checked.block) := by
  induction ss generalizing x with
  | nil =>
    exact ⟨(Bool.and_true _).symm, fun _ => ⟨hcur,rfl⟩⟩
  | cons s ss ih =>
    let y := update raw v x s
    let layer := scanLayer hw raw s v (decoded hw x.1)
    have hy : y.2.all id = (x.2.all id && layer.ok) := update_flags hw raw v x s hcur
    change ((ss.foldl (update raw v) y).2.all id =
        (x.2.all id && (layer.ok && (scanStages hw raw v ss layer.block).ok))) ∧
      ((ss.foldl (update raw v) y).2.all id = true →
        CanonicalBlock hw (ss.foldl (update raw v) y).1 ∧
        decoded hw (ss.foldl (update raw v) y).1 = (scanStages hw raw v ss layer.block).block)
    rw [← Bool.and_assoc, ← hy]
    by_cases hgood : y.2.all id = true
    · obtain ⟨hcanon, hblock⟩ := update_output hw raw v x s hgood
      have ht := ih y hcanon
      change decoded hw y.1 = layer.block at hblock
      rw [← hblock]
      exact ht
    · have hfinal : (ss.foldl (update raw v) y).2.all id = false := by
        cases he : (ss.foldl (update raw v) y).2.all id
        · rfl
        · exact (hgood (fold_retains raw v ss y he)).elim
      have hold : y.2.all id = false := by cases he : y.2.all id <;> simp_all
      simp only [hold, hfinal, Bool.false_and, Bool.false_eq_true, false_implies, and_self]

variable {e : ℕ}

/-- For the actual incident messages, passing the physical rows checks both
canonicality and the typed send constraints at this site. -/
theorem fold_messages (hw : 2 ≤ w) (hc : 2^d*2^e < 2^w) (b : RAMLayout.SendArrays d (2^e) w)
    (v : Word d) (x : State (2+e) w) (hcur : CanonicalBlock hw x.1) :
    let ss := phases ((2+e)+d) ((2+e)+d) le_rfl
    (ss.foldl (update (sortIncident b v) v) x).2.all id = true ↔
      x.2.all id = true ∧ SortCanonical hw hc b v ∧ RAMSort.checks v ss
        (physicalFieldsEquiv.{0,0} (2+e) d _ (unpackMessages (parseMessages hw hc b)).memory.sortSends)
        (decoded hw x.1) := by
  dsimp only
  rw [(fold_spec hw (sortIncident b v) v _ x hcur).1, Bool.and_eq_true, sortScan_messages hw hc b v]

/-- On passing physical messages the output supplied to the predecessor
test is the sorted record block of the typed distributed validator. -/
theorem fold_messages_output (hw : 2 ≤ w) (hc : 2^d*2^e < 2^w) (b : RAMLayout.SendArrays d (2^e) w)
    (v : Word d) (x : State (2+e) w) (hcur : CanonicalBlock hw x.1) :
    let ss := phases ((2+e)+d) ((2+e)+d) le_rfl
    let final := ss.foldl (update (sortIncident b v) v) x
    final.2.all id = true →
      (fun i => (parsedSlot hw (final.1 i)).record) =
        outputAt (unpackMessages (parseMessages hw hc b)).memory v (decoded hw x.1) := by
  intro ss final hp
  have hblock := ((fold_spec hw (sortIncident b v) v ss x hcur).2 hp).2
  have hcan := ((fold_messages hw hc b v x hcur).mp hp).2.1
  exact (congrArg (fun f : Wires (2+e) (OrderedSlot (Word w)) => fun i => (f i).record) hblock).trans
    (sortScan_output hw hc b v (decoded hw x.1) hcan)

end RAMTape.SortReplay

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortReplayInput
section
/-! # Initial physical records of the sorting replay

A completed local transcript contributes its initialization and probe records
in their original order. The emitter then fills every remaining slot with
the canonical empty record. Its output bytes are exactly the input block for
the finite layer traversal.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortReplay

open BurstRAM RAMMemory RAMSort RAMSerialization RAMBoundary Boundary

variable {w : ℕ}

/-- Initial five-word records at all row indices of a site, including empty slots. -/
def emittedBlock (hw : 2 ≤ w) (e : ℕ) (records : List (WordRecord w)) : Wires (2+e) (RawSlot w) :=
  fun i => (recordFormat hw).words (RecordBuffer.slots (2^e) records (recordPosition e i))

theorem emittedBlock_canonical (hw : 2 ≤ w) (e : ℕ) (records : List (WordRecord w)) :
    CanonicalBlock hw (emittedBlock hw e records) := by
  intro i
  simp [Canonical, emittedBlock, Format.parse_words]

theorem recordBytes_words (hw : 2 ≤ w) (r : Option (WordRecord w)) :
    recordBytes ((recordFormat hw).words r) = List.ofFn ((recordFormat hw).encode r) := by
  have h := (SuccessorFields.raw_eq_flatten_words ((recordFormat hw).encode r)).symm
  simpa only [recordBytes, recordWords, Format.encode, Equiv.symm_apply_apply] using h

theorem emittedBlock_bytes (hw : 2 ≤ w) (e : ℕ) (records : List (WordRecord w)) :
    blockBytes (List.ofFn (emittedBlock hw e records)) =
      List.ofFn ((blockFormat (2^e) hw).encode (RecordBuffer.slots (2^e) records)) := by
  rw [RecordBuffer.block_serialized]
  simp only [blockBytes, RecordBuffer.serialized, List.flatMap_def, List.map_ofFn]
  apply congrArg List.flatten
  apply List.ext_getElem (by simp [record_width])
  intro j hj hk
  simp only [List.getElem_ofFn, Function.comp_apply, emittedBlock, recordBytes_words]
  rfl

/-- The exact physical output of the record-emission routine supplies the
initial block of the finite sort without any data conversion. -/
theorem close_emittedBlock {hw : 2 ≤ w} {e : ℕ} {records : List (WordRecord w)}
    {s : Stacks RecordBuffer.Port} (h : RecordBuffer.Holds hw (2^e) records s) :
    RecordBuffer.close.Runs ((4*2^e-records.length)*(25*w+12)+1+(2*(4*2^e*5*w)+1)) s
      (Function.update (Function.update (Function.update s .remaining []) .reverseBuffer [])
        .output (blockBytes (List.ofFn (emittedBlock hw e records)))) := by
  rw [emittedBlock_bytes]
  exact h.close

/-- When the records came from this site's report stream, their checked
parse is the typed validator's local input array. -/
theorem decoded_emittedBlock (hw : 2 ≤ w) {e v start : ℕ} (header : ℕ → Word w)
    (rs : List (Report w)) (records : List (WordRecord w))
    (he : records.map WordRecord.record = initRecord header v :: probeRecords start rs) :
    decoded hw (emittedBlock hw e records) = localRecords header e v start rs := by
  funext i
  have hh := RecordBuffer.slots_eq_localRecords header rs records he i
  cases eqn : localRecords header e v start rs i with
  | mk r =>
    rw [eqn] at hh
    simp only [decoded, emittedBlock, parsedSlot, Format.parse_words]
    exact congrArg OrderedSlot.mk hh

end RAMTape.SortReplay

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortLayerRowsPost
section
/-!
# Installing a record comparison in the row traversal

The partner offset and decision bits produced by the address routine satisfy
the record routine's input conditions. A comparison changes the pending
output, exchange streams and flags. The traversal retains its binary and
unary row indices for the subsequent increment.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortLayerRows

open BurstRAM RAMSort RAMBoundary Boundary

/-- The address computation has prepared all record operands and scratch stacks. -/
theorem prepared_ready {h d w : ℕ} (s : Stage (h+d)) (v : Word d) (i : Word h)
    (block : Word h → RawSlot w) (next send recv flags : List Bool) :
    SortRow.Ready
      (prepared s v i (bank v s.phase s.stride w (blockBytes (List.ofFn block)) next send recv flags) ∘ rowPorts)
      block i (peerIndex s i) (decide (s.stride < h)) (keepMin s v i) := by
  constructor <;> first | rfl | constructor <;> rfl

/-- Install a record routine's execution on the layer ports. The next row
will see the selected record and flags at the heads of their reverse streams. -/
theorem row_run {h d w t : ℕ} (s : Stage (h+d)) (v : Word d) (i : Word h)
    (cur next send recv flags : List Bool) (a b : RawSlot w) (sent : Option (RawSlot w))
    (sendTail recvTail : List Bool) (prog : FiniteRoutine SortRow.Port)
    (hr : let rs := prepared s v i (bank v s.phase s.stride w cur next send recv flags) ∘ rowPorts
          prog.Runs t rs (SortRow.result rs (keepMin s v i) a b sent sendTail recvTail)) :
    (prog.onPorts rowPorts).Runs t
      (prepared s v i (bank v s.phase s.stride w cur next send recv flags))
      (SortOffsets.visit (bank v s.phase s.stride w cur
        ((recordBytes (SortRow.chosen (keepMin s v i) a b)).reverse ++ next) sendTail recvTail
        (SortRow.selectOK a b :: sent.elim flags (fun x => SortRow.verifyOK a x :: flags))) i) := by
  apply FiniteRoutine.runs_onPorts_framed _ rowPorts_injective hr
  · intro p; rfl
  · intro p; cases p <;> rfl
  · intro p hp
    rcases p with (r | e) | f
    · cases r <;> first | rfl | exact (hp .next rfl).elim
                            | exact (hp .crossSend rfl).elim | exact (hp .crossReceive rfl).elim
                            | exact (hp .partner rfl).elim | exact (hp .orientation rfl).elim
                            | exact (hp .localFlag rfl).elim | exact (hp .flags rfl).elim
    · cases e <;> rfl
    · rfl

end RAMTape.SortLayerRows

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortLayerRowsProgram
section
/-!
# Composing the address, record and counter controls for one sorting layer
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortLayerRows

open BurstRAM RAMSort RAMBoundary Boundary

/-- Compute the partner and comparison direction from the row address, then execute the record
routine on that row. -/
def row : FiniteRoutine Port :=
  (SortRowAddress.routine.onPorts addressPorts).followedBy (SortRow.program.onPorts rowPorts)

/-- Use the finite row iterator to execute the address and record routines at every row in the
layer. -/
def program : FiniteRoutine Port := SortOffsets.routine row

variable {h d w : ℕ} (s : Stage (h+d)) (v : Word d) (current send recv : Wires h (RawSlot w))
  (next sendTail recvTail flags : List Bool)

/-- The physical record subroutine consumes the two field heads precisely on
a nonlocal stride. The next unread message offsets are the suffixes at `i+1`. -/
def recordVisit (i : Word h) : Prop :=
  let data := prefixBank s v current send recv next sendTail recvTail flags i.val
  let rs := prepared s v i data ∘ rowPorts
  ∃ t ≤ 4096*(2^h+1)*(w+1), SortRow.program.Runs t rs
    (SortRow.result rs (keepMin s v i) (current i) (other s current recv i)
      (if s.stride < h then none else some (send i))
      (pending s send sendTail (i.val+1)) (pending s recv recvTail (i.val+1)))

/-- Each address preparation reaches the exact inputs of the record routine.
The outputs update all four streams for the subsequent row. -/
theorem visit_run (i : Word h) (hr : recordVisit s v current send recv next sendTail recvTail flags i) :
    let data := prefixBank s v current send recv next sendTail recvTail flags
    ∃ t ≤ SortRowAddress.budget h d s.phase s.stride + 4096*(2^h+1)*(w+1),
      row.Runs t (SortOffsets.visit (data i.val) i) (SortOffsets.visit (data (i.val+1)) i) := by
  let cur := blockBytes (List.ofFn current)
  let output := pushed (selected s v current recv) next i.val
  let ss := pending s send sendTail i.val
  let rr := pending s recv recvTail i.val
  let fs := latched (checks s current send recv) flags i.val
  obtain ⟨t,ht,ha⟩ := address_run s v i cur output ss rr fs
  obtain ⟨u,hu,hrec⟩ := hr
  have hrun := row_run s v i cur output ss rr fs (current i) (other s current recv i)
    (if s.stride < h then none else some (send i)) (pending s send sendTail (i.val+1))
    (pending s recv recvTail (i.val+1)) SortRow.program hrec
  have he :
      SortRow.selectOK (current i) (other s current recv i) ::
        (if s.stride < h then none else some (send i)).elim fs (fun x => SortRow.verifyOK (current i) x :: fs) =
      checks s current send recv i ++ fs := by
    by_cases hj : s.stride < h <;> simp [checks,hj]
  rw [he] at hrun
  refine ⟨_, Nat.add_le_add ht hu, ?_⟩
  simpa only [row, cur, output, ss, rr, fs, prefixBank, pushed_succ, latched_succ, selected] using
    (FiniteRoutine.Runs.followedBy ha hrun)

/-- The concrete counter traversal consumes the message blocks and accumulates
the selected rows and their flags. -/
theorem runs_of_visits
    (hr : ∀ i, recordVisit s v current send recv next sendTail recvTail flags i) :
    ∃ t ≤ budget h d w s.phase s.stride, program.Runs t
      (SortOffsets.idle (bank v s.phase s.stride w (blockBytes (List.ofFn current)) next
        (fieldsBefore s send sendTail) (fieldsBefore s recv recvTail) flags) h)
      (SortOffsets.idle (bank v s.phase s.stride w (blockBytes (List.ofFn current))
        ((blockBytes (List.ofFn (selected s v current recv))).reverse ++ next) sendTail recvTail
        ((List.ofFn (checks s current send recv)).reverse.flatten ++ flags)) h) := by
  have hrun := SortOffsets.runs row (prefixBank s v current send recv next sendTail recvTail flags) h
    (SortRowAddress.budget h d s.phase s.stride + 4096*(2^h+1)*(w+1))
    (fun i => visit_run s v current send recv next sendTail recvTail flags i (hr i))
  simpa only [budget, program, prefixBank_zero, prefixBank_all] using hrun

end RAMTape.SortLayerRows

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortRowCompare
section
/-!
# Executing a comparator at a local or cross-site sorting row

The selected source determines which physical stream supplies the right
record. Verification consumes the outgoing copy. Selection prepends the
chosen record in reverse bit order to the next block, and both operations
push their validity bit.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRow

open RAMBoundary Boundary

/-- The comparator starts with w unary width markers and empty width scratch, saved operand
buffers and selection staging. -/
structure CompareReady (w : ℕ) (s : Stacks Port) : Prop where
  width : s .width = List.replicate w true
  widthBack : s .widthBack = []
  savedLeft : s .savedLeft = []
  savedRight : s .savedRight = []
  selectTmp : s .selectTmp = []

/-- The caller retains the unread part of both operands. -/
def compareResult (s : Stacks Port) (src : RightSource) (lt rt chunk : List Bool) (flag : Bool) :
    Stacks Port := fun p =>
  if p = .left then lt else if p = src.port then rt else if p = .next then chunk ++ s .next else
    if p = .flags then flag :: s .flags else s p

private def bank (s : Stacks Port) (lt rt : List Bool) : Sorter.Bank :=
  ⟨lt, rt, [], [], [], [], [], s .next, s .flags⟩

private theorem lift_compare {w n : ℕ} (r : FiniteRoutine Sorter.Port) (src : RightSource)
    (s : Stacks Port) (a b : RawSlot w) (lt rt chunk : List Bool) (flag : Bool) (ready : CompareReady w s)
    (hl : s .left = recordBytes a ++ lt) (hr : s src.port = recordBytes b ++ rt)
    (run : r.Runs n (Sorter.ready a b (bank s lt rt)).stacks
      (Sorter.returned w (bank s lt rt) flag chunk).stacks) :
    (r.onPorts (comparePorts src)).Runs n s (compareResult s src lt rt chunk flag) := by
  obtain ⟨hw, hwb, hsl, hsr, ht⟩ := ready
  apply FiniteRoutine.runs_onPorts_framed r (comparePorts_injective src) run
  · intro p
    cases p <;> first | rfl | assumption
  · intro p
    cases src <;> cases p <;> first | rfl | assumption
  · intro p h
    have h₁ : p ≠ .left := Ne.symm (h .left)
    have h₂ : p ≠ src.port := Ne.symm (h .right)
    have h₃ : p ≠ .next := Ne.symm (h .next)
    have h₄ : p ≠ .flags := Ne.symm (h .valid)
    simp only [compareResult, h₁, h₂, h₃, h₄, ite_false]

/-- Verify a cross-site send against the local slot, retaining its unread tail. -/
theorem verify_runs {w : ℕ} (s : Stacks Port) (a b : RawSlot w) (lt rt : List Bool)
    (ready : CompareReady w s) (hl : s .left = recordBytes a ++ lt)
    (hr : s .crossSend = recordBytes b ++ rt) :
    verify.Runs (50*w+18) s (compareResult s .outgoing lt rt [] (verifyOK a b)) :=
  lift_compare Sorter.verify .outgoing s a b lt rt [] (verifyOK a b) ready hl hr
    (Sorter.verify_runs a b (bank s lt rt))

/-- Execute a known comparator orientation on two prepared operand streams. -/
theorem select_runs {w : ℕ} (src : RightSource) (s : Stacks Port) (keepMin : Bool) (a b : RawSlot w)
    (lt rt : List Bool) (ready : CompareReady w s) (hl : s .left = recordBytes a ++ lt)
    (hr : s src.port = recordBytes b ++ rt) :
    (select src keepMin).Runs (65*w+19) s
      (compareResult s src lt rt (recordBytes (chosen keepMin a b)).reverse (selectOK a b)) :=
  lift_compare (Sorter.select keepMin) src s a b lt rt (recordBytes (chosen keepMin a b)).reverse
    (selectOK a b) ready hl hr (Sorter.select_runs keepMin a b (bank s lt rt))

/-- Reading the public orientation takes one instruction before selection. -/
theorem oriented_runs {w : ℕ} (src : RightSource) (s : Stacks Port) (keepMin : Bool) (a b : RawSlot w)
    (lt rt : List Bool) (ready : CompareReady w s) (hkeep : s .orientation = [keepMin])
    (hl : s .left = recordBytes a ++ lt) (hr : s src.port = recordBytes b ++ rt) :
    (oriented src).Runs (65*w+20) s (compareResult (Function.update s .orientation []) src lt rt
      (recordBytes (chosen keepMin a b)).reverse (selectOK a b)) := by
  let t := Function.update s .orientation []
  have ht : CompareReady w t :=
    ⟨ready.width, ready.widthBack, ready.savedLeft, ready.savedRight, ready.selectTmp⟩
  have hr' : t src.port = recordBytes b ++ rt := by cases src <;> exact hr
  have hs := select_runs src t keepMin a b lt rt ht hl hr'
  cases keepMin with
  | false => exact Routine.runs_popCase_false Port.orientation _ _ _ hkeep hs
  | true => exact Routine.runs_popCase_true Port.orientation _ _ _ hkeep hs

end RAMTape.SortRow

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortRowBranch
section
/-!
# Dispatching and closing a comparison row

The public local-stride bit selects the corresponding row pass. The
private partner cursor is emptied when that pass returns.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRow

theorem program_of_local {s m : Stacks Port} {t : ℕ} (hflag : s .localFlag = [true])
    (h : localPass.Runs t (Function.update s .localFlag []) m) :
    program.Runs (t+1+(2*(m .partner).length+1)) s (Function.update m .partner []) := by
  apply FiniteRoutine.Runs.followedBy (a := _) (b := clearPartner) (s := s) (t := m)
  · exact Routine.runs_popCase_true Port.localFlag (Routine.halt false) crossPass.body localPass.body hflag h
  · exact clearPartner_runs m

theorem program_of_cross {s m : Stacks Port} {t : ℕ} (hflag : s .localFlag = [false])
    (h : crossPass.Runs t (Function.update s .localFlag []) m) :
    program.Runs (t+1+(2*(m .partner).length+1)) s (Function.update m .partner []) := by
  apply FiniteRoutine.Runs.followedBy (a := _) (b := clearPartner) (s := s) (t := m)
  · exact Routine.runs_popCase_false Port.localFlag (Routine.halt false) crossPass.body localPass.body hflag h
  · exact clearPartner_runs m

/-- One row visits at most two records of its block, verifies at most one
outgoing field, and selects one of its two operands. -/
theorem rowCost_le {i j B w : ℕ} (hi : i ≤ B) (hj : j ≤ B) :
    (5*i+2+SortGather.cost i w) + (50*w+18) + (5*j+2+SortGather.cost j w) +
      (65*w+20) + 1 + (2*B+1) ≤ 4096*(B+1)*(w+1) := by
  have hiw := Nat.mul_le_mul_right (40*w+12) hi
  have hjw := Nat.mul_le_mul_right (40*w+12) hj
  unfold SortGather.cost
  ring_nf at hiw hjw ⊢
  omega

end RAMTape.SortRow

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortRowCrossPass
section
/-!
# Two physical record comparisons for a cross-site row

The first local fetch is compared with the next outgoing field. After that
check consumes the two operands, the routine fetches the local slot again
and compares it with the incoming field to form the layer output.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRow

open RAMBoundary Boundary

theorem crossPass_runs {w B : ℕ} (s : Stacks Port) (block : Fin B → RawSlot w)
    (i j : Fin B) (keepMin : Bool) (sent peer : RawSlot w) (st rt : List Bool)
    (h : Ready s block i j false keepMin) (hs : s .crossSend = recordBytes sent ++ st)
    (hr : s .crossReceive = recordBytes peer ++ rt) :
    let f := 5*i.val+2+SortGather.cost i.val w
    crossPass.Runs (f + (50*w+18 + (f + (65*w+20)))) (Function.update s .localFlag [])
      (Function.update (result s keepMin (block i) peer (some sent) st rt) .partner (s .partner)) := by
  let t := Function.update s Port.localFlag []
  let a := block i
  let f := 5*i.val+2+SortGather.cost i.val w
  let r₁ := Function.update t Port.left (recordBytes a)
  have ht : FetchReady w t := ⟨h.width, h.lookup, h.widthBack, h.saved, h.recordBack⟩
  have h₁ : (fetch .first).Runs f t r₁ := by
    have he := fetch_runs .first t block i ht h.block_eq h.row_eq
    change (fetch .first).Runs f t (Function.update t Port.left (recordBytes a ++ t .left)) at he
    simpa only [show t .left = [] from h.left, List.append_nil] using he
  let r₂ := compareResult r₁ .outgoing [] st [] (verifyOK a sent)
  have hcmp₁ : CompareReady w r₁ := ⟨h.width,h.widthBack,h.savedLeft,h.savedRight,h.selectTmp⟩
  have h₂ : verify.Runs (50*w+18) r₁ r₂ := verify_runs r₁ a sent [] st hcmp₁ (by
    change recordBytes a = recordBytes a ++ []
    rw [List.append_nil]) hs
  let r₃ := Function.update r₂ Port.left (recordBytes a)
  have ht₂ : FetchReady w r₂ := ⟨h.width, h.lookup, h.widthBack, h.saved, h.recordBack⟩
  have h₃ : (fetch .first).Runs f r₂ r₃ := by
    have he := fetch_runs .first r₂ block i ht₂ h.block_eq h.row_eq
    change (fetch .first).Runs f r₂ (Function.update r₂ Port.left (recordBytes a ++ [])) at he
    simpa only [List.append_nil] using he
  have hcmp₃ : CompareReady w r₃ := ⟨h.width,h.widthBack,h.savedLeft,h.savedRight,h.selectTmp⟩
  have h₄ := oriented_runs .incoming r₃ keepMin a peer [] rt hcmp₃ h.orientation (by
    change recordBytes a = recordBytes a ++ []
    rw [List.append_nil]) hr
  have hrun := h₁.followedBy (h₂.followedBy (h₃.followedBy h₄))
  have he :
      compareResult (Function.update r₃ .orientation []) .incoming [] rt
        (recordBytes (chosen keepMin a peer)).reverse (selectOK a peer) =
      Function.update (result s keepMin a peer (some sent) st rt) .partner (s .partner) := by
    funext p
    cases p <;> first | rfl | exact h.left.symm
  rw [he] at hrun
  exact hrun

end RAMTape.SortRow

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortRowCross
section
/-! # The cross-site branch of the physical sorting row -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRow

open RAMBoundary Boundary

theorem program_cross_runs {w B : ℕ} (s : Stacks Port) (block : Fin B → RawSlot w)
    (i j : Fin B) (keepMin : Bool) (sent peer : RawSlot w) (st rt : List Bool)
    (h : Ready s block i j false keepMin) (hs : s .crossSend = recordBytes sent ++ st)
    (hr : s .crossReceive = recordBytes peer ++ rt) :
    ∃ t ≤ 4096*(B+1)*(w+1), program.Runs t s
      (result s keepMin (block i) peer (some sent) st rt) := by
  let out := result s keepMin (block i) peer (some sent) st rt
  have hp := crossPass_runs s block i j keepMin sent peer st rt h hs hr
  have run := program_of_cross h.localFlag hp
  simp only [Function.update_self, Function.update_idem, h.partner_eq, List.length_replicate] at run
  have hclear : Function.update out Port.partner [] = out := by
    change Function.update out Port.partner (out .partner) = out
    exact Function.update_eq_self ..
  rw [hclear] at run
  have hc := rowCost_le (w := w) i.isLt.le i.isLt.le
  have hj := j.isLt
  refine ⟨_, ?_, run⟩
  omega

end RAMTape.SortRow

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortRowLocal
section
/-!
# The local branch of a physical sorting row

Both comparator operands are read from the current materialized array.
The next block receives the selected record and the validity register
receives its canonical-format check.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRow

open RAMBoundary Boundary

theorem program_local_runs {w B : ℕ} (s : Stacks Port) (block : Fin B → RawSlot w)
    (i j : Fin B) (keepMin : Bool) (h : Ready s block i j true keepMin) :
    ∃ t ≤ 4096*(B+1)*(w+1), program.Runs t s
      (result s keepMin (block i) (block j) none (s .crossSend) (s .crossReceive)) := by
  let t := Function.update s Port.localFlag []
  let a := block i
  let b := block j
  let u := Function.update t Port.left (recordBytes a)
  let v := Function.update u Port.right (recordBytes b)
  have ht : FetchReady w t := ⟨h.width, h.lookup, h.widthBack, h.saved, h.recordBack⟩
  have hu : FetchReady w u := ⟨h.width, h.lookup, h.widthBack, h.saved, h.recordBack⟩
  have h₁ : (fetch .first).Runs (5*i.val+2+SortGather.cost i.val w) t u := by
    have he := fetch_runs .first t block i ht h.block_eq h.row_eq
    change (fetch .first).Runs _ t (Function.update t .left (recordBytes a ++ t .left)) at he
    simpa only [show t .left = [] from h.left, List.append_nil] using he
  have h₂ : (fetch .other).Runs (5*j.val+2+SortGather.cost j.val w) u v := by
    have he := fetch_runs .other u block j hu h.block_eq h.partner_eq
    change (fetch .other).Runs _ u (Function.update u .right (recordBytes b ++ u .right)) at he
    simpa only [show u .right = [] from h.right, List.append_nil] using he
  have hcmp : CompareReady w v := ⟨h.width, h.widthBack, h.savedLeft, h.savedRight, h.selectTmp⟩
  have h₃ := oriented_runs .localRegister v keepMin a b [] [] hcmp h.orientation
    (by change recordBytes a = recordBytes a ++ []; rw [List.append_nil])
    (by change recordBytes b = recordBytes b ++ []; rw [List.append_nil])
  let out := result s keepMin a b none (s .crossSend) (s .crossReceive)
  have hpass := h₁.followedBy (h₂.followedBy h₃)
  have he : compareResult (Function.update v .orientation []) .localRegister [] []
      (recordBytes (chosen keepMin a b)).reverse (selectOK a b) =
      Function.update out .partner (s .partner) := by
    funext p
    cases p <;> first | rfl | exact h.left.symm | exact h.right.symm
  rw [he] at hpass
  have run := program_of_local h.localFlag hpass
  simp only [Function.update_self, Function.update_idem, h.partner_eq, List.length_replicate] at run
  have hclear : Function.update out Port.partner [] = out := by
    change Function.update out Port.partner (out .partner) = out
    exact Function.update_eq_self ..
  rw [hclear] at run
  have hc := rowCost_le (w := w) i.isLt.le j.isLt.le
  have hj := j.isLt
  exact ⟨_, by omega, run⟩

end RAMTape.SortRow

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortLayerRows
section
/-!
# Physical execution of a complete sorting layer

The fixed row traversal implements the local and cross-site comparators on
arbitrary five-word inputs. It preserves the input block, consumes exactly
the two exchange fields when the stride crosses sites, and accumulates the
selected records and every canonicality and outgoing-copy check.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortLayerRows

open BurstRAM RAMSort RAMBoundary Boundary

variable {h d w : ℕ}

theorem recordVisit_all (s : Stage (h+d)) (v : Word d) (current send recv : Wires h (RawSlot w))
    (next sendTail recvTail flags : List Bool) (i : Word h) :
    recordVisit s v current send recv next sendTail recvTail flags i := by
  let cur := blockBytes (List.ofFn current)
  let output := pushed (selected s v current recv) next i.val
  let ss := pending s send sendTail i.val
  let rr := pending s recv recvTail i.val
  let fs := latched (checks s current send recv) flags i.val
  let data := bank v s.phase s.stride w cur output ss rr fs
  let rs := prepared s v i data ∘ rowPorts
  have hready := prepared_ready s v i current output ss rr fs
  change SortRow.Ready rs current i (peerIndex s i) (decide (s.stride < h)) (keepMin s v i) at hready
  change ∃ t ≤ _, SortRow.program.Runs t rs (SortRow.result rs _ _ _ _ _ _)
  have hs : rs .crossSend = pending s send sendTail i.val := rfl
  have hr : rs .crossReceive = pending s recv recvTail i.val := rfl
  by_cases hj : s.stride < h
  · rw [decide_eq_true hj] at hready
    have run := SortRow.program_local_runs rs current i (peerIndex s i) (keepMin s v i) hready
    simpa only [other, hj, ↓reduceIte, hs, hr, pending] using run
  · rw [decide_eq_false hj] at hready
    have hsend := hs.trans (pending_cross hj send sendTail i)
    have hrecv := hr.trans (pending_cross hj recv recvTail i)
    have run := SortRow.program_cross_runs rs current i (peerIndex s i) (keepMin s v i) (send i) (recv i)
      (pending s send sendTail (i.val+1)) (pending s recv recvTail (i.val+1)) hready hsend hrecv
    simpa only [other, hj, ↓reduceIte] using run


/-- Complete row traversal at the word width of the five-word record format. -/
theorem runs (_hw : 2 ≤ w) (s : Stage (h+d)) (v : Word d) (current send recv : Wires h (RawSlot w))
    (next sendTail recvTail flags : List Bool) :
    ∃ t ≤ budget h d w s.phase s.stride, program.Runs t
      (SortOffsets.idle (bank v s.phase s.stride w (blockBytes (List.ofFn current)) next
        (fieldsBefore s send sendTail) (fieldsBefore s recv recvTail) flags) h)
      (SortOffsets.idle (bank v s.phase s.stride w (blockBytes (List.ofFn current))
        ((blockBytes (List.ofFn (selected s v current recv))).reverse ++ next) sendTail recvTail
        ((List.ofFn (checks s current send recv)).reverse.flatten ++ flags)) h) :=
  runs_of_visits s v current send recv next sendTail recvTail flags
    (recordVisit_all s v current send recv next sendTail recvTail flags)

end RAMTape.SortLayerRows

end VPVNP
end Computability
end OAI
end
