-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0104
import OAI.Fused.B0007x4
import OAI.Fused.B0098x0

-- SOURCE OAI.Computability.VPVNP.RAMTapeDivisionInit
section
/-!
# Initialization and division by zero on bit stacks

Reversing the input exposes the dividend in most-significant-bit order.
While saving the divisor the machine records whether any bit is set and
allocates a zero remainder cell for each divisor bit. Restoring the saved
divisor then branches on the computed nonzero flag.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.DivisionStack

open RAMTape

private theorem reverseInputRun (x feed d : List Bool) :
    Run (2 * x.length + 1) .reverseInput ⟨x, feed, d, [], [], [], [], []⟩
      (.init false) ⟨[], x.reverse ++ feed, d, [], [], [], [], []⟩ := by
  induction x generalizing feed with
  | nil =>
    apply prepend (by rfl)
    exact .nil ..
  | cons b xs ih =>
    rw [List.length_cons, Nat.mul_succ,
      show 2 * xs.length + 2 + 1 = (2 * xs.length + 1 + 1) + 1 by omega]
    apply prepend (by rfl)
    apply prepend (by rfl)
    simpa [Data.set, Data.stacks, List.append_assoc] using ih (b :: feed)

private theorem saveInitRun (flag : Bool) (feed d rem saved : List Bool) :
    Run (3 * d.length + 1) (.init flag) ⟨[], feed, d, rem, [], saved, [], []⟩
      (.restoreInit (flag || d.any id))
      ⟨[], feed, [], List.replicate d.length false ++ rem, [], d.reverse ++ saved, [], []⟩ := by
  induction d generalizing flag rem saved with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, List.any_nil,
      Bool.or_false, List.replicate_zero, List.nil_append, List.reverse_nil]
    apply prepend (by rfl)
    exact .nil ..
  | cons b ds ih =>
    rw [List.length_cons, Nat.mul_succ,
      show 3 * ds.length + 3 + 1 = ((3 * ds.length + 1 + 1) + 1) + 1 by omega]
    apply prepend (by rfl)
    apply prepend (by rfl)
    apply prepend (by rfl)
    simpa [Data.set, Data.stacks, List.any_cons, Bool.or_assoc, List.append_assoc, List.replicate_succ']
      using ih (flag || b) (false :: rem) (b :: saved)

private theorem restoreInitRun (flag : Bool) (feed d rem saved : List Bool) :
    Run (2 * saved.length + 1) (.restoreInit flag) ⟨[], feed, d, rem, [], saved, [], []⟩
      (if flag then .outer else .clearRemainder) ⟨[], feed, saved.reverse ++ d, rem, [], [], [], []⟩ := by
  induction saved generalizing d with
  | nil =>
    apply prepend (by rfl)
    exact .nil ..
  | cons b ds ih =>
    rw [List.length_cons, Nat.mul_succ,
      show 2 * ds.length + 2 + 1 = (2 * ds.length + 1 + 1) + 1 by omega]
    apply prepend (by rfl)
    apply prepend (by rfl)
    simpa [Data.set, Data.stacks, List.append_assoc] using ih (b :: d)

/-- The initial scans detect a zero divisor at every width, including zero.
They consume the dividend stack, restore the divisor, and prepare a zero
remainder of exactly the divisor's width. -/
theorem initRun (x d : List Bool) :
    Run (2 * x.length + 5 * d.length + 3) .reverseInput ⟨x, [], d, [], [], [], [], []⟩
      (if d.any id then .outer else .clearRemainder)
      ⟨[], x.reverse, d, List.replicate d.length false, [], [], [], []⟩ := by
  have h₁ := reverseInputRun x [] d
  have h₂ := saveInitRun false x.reverse d [] []
  have h₃ := restoreInitRun (d.any id) x.reverse [] (List.replicate d.length false) d.reverse
  simp only [List.append_nil, List.length_reverse, List.reverse_reverse, Bool.false_or] at h₁ h₂ h₃
  convert (h₁.trans h₂).trans h₃ using 1
  omega

private theorem clearRemainderRun (feed d rem : List Bool) :
    Run (rem.length + 1) .clearRemainder ⟨[], feed, d, rem, [], [], [], []⟩
      .zeroLoop ⟨[], feed, d, [], [], [], [], []⟩ := by
  induction rem with
  | nil =>
    apply prepend (by rfl)
    exact .nil ..
  | cons b rs ih =>
    apply prepend (by rfl)
    exact ih

private theorem zeroLoopRun (feed d rem quot : List Bool) :
    Run (3 * feed.length + 1) .zeroLoop ⟨[], feed, d, rem, quot, [], [], []⟩
      .done ⟨[], [], d, feed.reverse ++ rem, List.replicate feed.length false ++ quot, [], [], []⟩ := by
  induction feed generalizing rem quot with
  | nil =>
    apply prepend (by rfl)
    exact .nil ..
  | cons b bs ih =>
    rw [List.length_cons, Nat.mul_succ,
      show 3 * bs.length + 3 + 1 = ((3 * bs.length + 1 + 1) + 1) + 1 by omega]
    apply prepend (by rfl)
    apply prepend (by rfl)
    apply prepend (by rfl)
    simpa [Data.set, Data.stacks, List.append_assoc, List.replicate_succ'] using ih (b :: rem) (false :: quot)

/-- After zero-divisor detection the machine returns an all-zero quotient
and the original dividend as remainder, both at the dividend's width. -/
theorem zeroRun (x d : List Bool) :
    Run (d.length + 3 * x.length + 2) .clearRemainder
      ⟨[], x.reverse, d, List.replicate d.length false, [], [], [], []⟩
      .done ⟨[], [], d, x, List.replicate x.length false, [], [], []⟩ := by
  have h₁ := clearRemainderRun x.reverse d (List.replicate d.length false)
  have h₂ := zeroLoopRun x.reverse d [] []
  simp only [List.length_replicate, List.length_reverse, List.reverse_reverse,
    List.append_nil] at h₁ h₂
  convert h₁.trans h₂ using 1
  omega

end TapeWord.DivisionStack

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeDivisionForward
section
/-!
# Forward scan of a restoring division step

The control holds the next shifted candidate bit in `prev`. For each low
position it saves the divisor, candidate and difference bits. At the high
position it subtracts the zero extension of the divisor to obtain the final
borrow. Only the low positions occupy the three scratch stacks.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.DivisionStack

private theorem forwardBit (feed q d r saved orig diff : List Bool) (c prev a b : Bool) :
    Run 5 (.forward c prev) ⟨[], feed, a :: d, b :: r, q, saved, orig, diff⟩
      (.forward (subBit c prev a).2 b)
      ⟨[], feed, d, r, q, a :: saved, prev :: orig, (subBit c prev a).1 :: diff⟩ := by
  apply prepend (by rfl)
  apply prepend (by rfl)
  apply prepend (by rfl)
  apply prepend (by rfl)
  apply prepend (by rfl)
  exact .nil ..

private theorem forwardAux (feed q d r saved orig diff : List Bool)
    (c prev : Bool) (hlen : r.length = d.length) :
    let candidate := prev :: r
    let trial := subScan c candidate (d ++ [false])
    Run (5 * d.length + 1) (.forward c prev) ⟨[], feed, d, r, q, saved, orig, diff⟩
      (.restore trial.2)
      ⟨[], feed, [], [], q, d.reverse ++ saved, (candidate.take d.length).reverse ++ orig,
        (trial.1.take d.length).reverse ++ diff⟩ := by
  induction d generalizing r c prev saved orig diff with
  | nil =>
    have hr : r = [] := List.length_eq_zero_iff.mp hlen
    subst r
    apply prepend (by rfl)
    exact .nil ..
  | cons a d ih =>
    cases r with
    | nil => simp at hlen
    | cons b r =>
      have tail := ih r (a :: saved) (prev :: orig) ((subBit c prev a).1 :: diff)
        (subBit c prev a).2 b (Nat.succ.inj hlen)
      have run := (forwardBit feed q d r saved orig diff c prev a b).trans tail
      dsimp only at run ⊢
      simpa only [List.length_cons, Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm,
        Nat.add_comm, List.cons_append, subScan, scan, List.take_succ_cons, List.reverse_cons,
        List.append_assoc, List.nil_append] using run

/-- A full forward pass saves the three reversed low words and branches on
the same final borrow as subtraction of the zero-extended divisor. -/
theorem forwardRun (feed q d r : List Bool) (b : Bool) (hlen : r.length = d.length) :
    let cand := b :: r
    let tr := subScan false cand (d ++ [false])
    Run (5 * d.length + 1) (.forward false b) ⟨[], feed, d, r, q, [], [], []⟩
      (.restore tr.2)
      ⟨[], feed, [], [], q, d.reverse, (cand.take d.length).reverse, (tr.1.take d.length).reverse⟩ := by
  simpa only [List.append_nil] using forwardAux feed q d r [] [] [] false b hlen

end TapeWord.DivisionStack

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeDivisionRestore
section
/-!
# Restore scan for binary division

Each iteration restores one divisor bit and consumes the corresponding bits
of both possible remainders. The borrow from the forward scan determines
which bit is written. Reversing the three scratch stacks in this way puts
the resulting words back in least-significant-bit-first order.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.DivisionStack

private theorem restoreAux (feed q ds os ts d r : List Bool) (borrow : Bool)
    (ho : os.length = ds.length) (ht : ts.length = ds.length) :
    Run (5 * ds.length + 1) (.restore borrow) ⟨[], feed, d, r, q, ds, os, ts⟩
      (.digit borrow) ⟨[], feed, ds.reverse ++ d,
        (if borrow then os else ts).reverse ++ r, q, [], [], []⟩ := by
  induction ds generalizing os ts d r with
  | nil =>
    have hos : os = [] := List.length_eq_zero_iff.mp ho
    have hts : ts = [] := List.length_eq_zero_iff.mp ht
    subst os ts
    simp only [ite_self, List.reverse_nil, List.nil_append]
    exact prepend rfl (.nil ..)
  | cons b bs ih =>
    cases os with
    | nil => simp at ho
    | cons a as =>
      cases ts with
      | nil => simp at ht
      | cons c cs =>
        have tail := ih as cs (b :: d) ((if borrow then a else c) :: r)
          (Nat.succ.inj ho) (Nat.succ.inj ht)
        have selected : (if borrow then a :: as else c :: cs) =
            (if borrow then a else c) :: (if borrow then as else cs) := by cases borrow <;> rfl
        simp only [selected, List.reverse_cons, List.append_assoc, List.singleton_append,
          List.length_cons, Nat.mul_succ]
        exact prepend rfl (prepend rfl (prepend rfl (prepend rfl (prepend rfl tail))))

/-- Restore the divisor and select the low word of the old or trial
remainder. The final empty pop transfers control to the quotient digit. -/
theorem restoreRun (feed q d original diff : List Bool) (borrow : Bool)
    (h₁ : original.length = d.length) (h₂ : diff.length = d.length) :
    Run (5 * d.length + 1) (.restore borrow)
      ⟨[], feed, [], [], q, d.reverse, original.reverse, diff.reverse⟩
      (.digit borrow) ⟨[], feed, d, if borrow then original else diff, q, [], [], []⟩ := by
  have h := restoreAux feed q d.reverse original.reverse diff.reverse [] [] borrow
    (by simpa using h₁) (by simpa using h₂)
  cases borrow <;> simpa using h

end TapeWord.DivisionStack

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeDivision
section
/-!
# Restoring division in quadratic bit-stack time

This fixed finite control computes both outputs of the word RAM's unsigned
division and remainder instructions. It preserves the divisor and leaves all
temporary stacks empty. The separate zero-divisor path also works at zero
width. Every input has exactly one accepting path with the stated clock.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.DivisionStack

open RAMTape

private theorem divideStep_length (d r : List Bool) (b : Bool) (hlen : r.length = d.length) :
    (divideStep d b r).2.length = d.length := by
  have hx : (b :: r).length = (d ++ [false]).length := by simp [hlen]
  unfold divideStep
  dsimp only
  split <;> simp [length_subScan hx, hlen]

/-- One complete quotient-digit loop, including the shift, subtraction and
the restoration of the divisor and selected remainder. -/
theorem digitRun (feed q d r : List Bool) (b : Bool) (hlen : r.length = d.length) :
    let t := divideStep d b r
    Run (10 * d.length + 4) .outer ⟨[], b :: feed, d, r, q, [], [], []⟩
      .outer ⟨[], feed, d, t.2, t.1 :: q, [], [], []⟩ := by
  let candidate := b :: r
  let trial := subScan false candidate (d ++ [false])
  let orig := candidate.take d.length
  let diff := trial.1.take d.length
  let selected := if trial.2 then orig else diff
  have hx : candidate.length = (d ++ [false]).length := by simp [candidate, hlen]
  have ho : orig.length = d.length := by simp [orig, candidate, hlen]
  have ht : diff.length = d.length := by simp [diff, trial, length_subScan hx, candidate, hlen]
  have hstep : divideStep d b r = (!trial.2, selected) := by
    unfold divideStep
    change (if trial.2 then (false, orig) else (true, diff)) = _
    dsimp only [selected]
    cases trial.2 <;> rfl
  have hfinish : Run 1 (.digit trial.2) ⟨[],feed,d,selected,q,[],[],[]⟩
      .outer ⟨[],feed,d,selected,(!trial.2)::q,[],[],[]⟩ :=
    prepend rfl (.nil ..)
  have hbody := ((forwardRun feed q d r b hlen).trans
    (restoreRun feed q d orig diff trial.2 ho ht)).trans hfinish
  dsimp only
  rw [hstep, show 10 * d.length + 4 = ((5*d.length + 1) + (5*d.length + 1) + 1) + 1 by omega]
  exact prepend rfl hbody

private def divideFeed (d : List Bool) : List Bool → List Bool → List Bool → List Bool × List Bool
  | [], q, r => (q, r)
  | b :: feed, q, r =>
    let t := divideStep d b r
    divideFeed d feed (t.1 :: q) t.2

private theorem divideFeed_reverse (d x feed : List Bool) :
    divideFeed d (x.reverse ++ feed) [] (List.replicate d.length false) =
      divideFeed d feed (dividePass d x).1 (dividePass d x).2 := by
  induction x generalizing feed with
  | nil => rfl
  | cons b xs ih =>
    simpa only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append, dividePass, divideFeed]
      using ih (b :: feed)

private theorem outerRun (feed q d r : List Bool) (hlen : r.length = d.length) :
    let out := divideFeed d feed q r
    Run (feed.length * (10*d.length+4) + 1) .outer ⟨[],feed,d,r,q,[],[],[]⟩
      .done ⟨[],[],d,out.2,out.1,[],[],[]⟩ := by
  induction feed generalizing q r with
  | nil =>
    simp only [divideFeed, List.length_nil, Nat.zero_mul, Nat.zero_add]
    exact prepend rfl (.nil ..)
  | cons b feed ih =>
    let t := divideStep d b r
    have hr := ih (t.1 :: q) t.2 (divideStep_length d r b hlen)
    have h := (digitRun feed q d r b hlen).trans hr
    simpa only [t, divideFeed, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_left_comm,
      Nat.add_assoc, Nat.add_comm] using h

/-- Exact running time of the restoring word macro. -/
def ticks (x d : List Bool) : ℕ :=
  2 * x.length + 5 * d.length + 3 +
    if d.any id then x.length * (10 * d.length + 4) + 1 else d.length + 3 * x.length + 2

theorem divideRun (x d : List Bool) :
    let out := divideWords x d
    Run (ticks x d) .reverseInput ⟨x,[],d,[],[],[],[],[]⟩
      .done ⟨[],[],d,out.2,out.1,[],[],[]⟩ := by
  have hi := initRun x d
  cases hz : d.any id with
  | false =>
    simp only [hz, Bool.false_eq_true, ↓reduceIte] at hi
    simpa only [divideWords, ticks, hz, Bool.false_eq_true, ↓reduceIte] using
      hi.trans (zeroRun x d)
  | true =>
    simp only [hz, ↓reduceIte] at hi
    have ho := outerRun x.reverse [] d
      (List.replicate d.length false) (by simp)
    have he := divideFeed_reverse d x []
    simp only [List.append_nil, divideFeed] at he
    simp only [he, List.length_reverse] at ho
    simpa only [divideWords, ticks, hz, ↓reduceIte] using hi.trans ho

theorem ticks_le {x d : List Bool} (hlen : x.length = d.length) :
    ticks x d ≤ 12 * (x.length + 1)^2 := by
  unfold ticks
  rw [← hlen]
  split <;> ring_nf <;> omega

open BurstRAM PrivateRAM in
/-- Both RAM opcode results in little-endian bit-stack format. The same fixed
program table applies to every word width. -/
theorem divideWordRun {w : ℕ} (x d : Word w) :
    Run (ticks (wordBits x) (wordBits d)) .reverseInput
      ⟨wordBits x,[],wordBits d,[],[],[],[],[]⟩ .done
      ⟨[],[],wordBits d,wordBits (BinaryOp.mod.eval x d),wordBits (BinaryOp.div.eval x d),[],[],[]⟩ := by
  simpa only [divideWords_wordBits] using divideRun (wordBits x) (wordBits d)

/-- An extra instruction beyond the transition bound visits the accepting
halt. The deterministic division routine has exactly one accepting path. -/
theorem dividePaths {x d : List Bool} (hlen : x.length = d.length) :
    stackPaths code (12 * (x.length + 1)^2 + 1) .reverseInput
      (Data.mk x [] d [] [] [] [] []).stacks = 1 := by
  have hle := ticks_le hlen
  let spare := 12 * (x.length + 1)^2 - ticks x d
  have hfuel : 12 * (x.length + 1)^2 + 1 = (spare + 1) + ticks x d := by
    dsimp [spare]; omega
  rw [hfuel, (divideRun x d).paths (spare + 1)]
  rfl

end TapeWord.DivisionStack

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeWordShiftBorrow
section
/-!
# Subtracting one from the binary shift amount

A leading zero in the little-endian amount creates a pending one on the
scratch stack. At the first set bit, the machine clears it and restores
the pending ones. Reaching the end signals zero and clears the scratch.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.Shift

open RAMTape

local macro "borrow_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_)
  <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
    Option.elim_some, Option.elim_none, update_store, Bool.false_eq_true, ite_false, ite_true])

private theorem clear_run (left b : Bool) (d t o s : List Bool) :
    StackRuns (code left) (s.length + 1) (.clear b) (store [] d t o s)
      (.zero b) (store [] d t o []) := by
  induction s with
  | nil => borrow_step; exact .nil ..
  | cons x s ih =>
    simp only [List.length_cons]
    borrow_step
    exact ih

private theorem restore_run (left : Bool) (a d t o s : List Bool) :
    StackRuns (code left) (2 * s.length + 1) .restore (store a d t o s)
      .consume (store (List.replicate s.length true ++ a) d t o []) := by
  induction s generalizing a with
  | nil => borrow_step; exact .nil ..
  | cons x s ih =>
    simp only [List.length_cons, Nat.mul_succ, List.replicate_succ', List.append_assoc,
      List.singleton_append]
    borrow_step
    borrow_step
    exact ih (true :: a)

private theorem borrow_pending (left b : Bool) (a d t o s : List Bool) :
    ∃ k ≤ 4 * a.length + 2 * s.length + 3,
      if value a = 0 then
        StackRuns (code left) k (.borrow b) (store a d t o s) (.zero b) (store [] d t o [])
      else ∃ a', a'.length = a.length ∧ value a' = value a - 1 ∧
        StackRuns (code left) k (.borrow b) (store a d t o s) .consume
          (store (List.replicate s.length true ++ a') d t o []) := by
  induction a generalizing s with
  | nil =>
    refine ⟨s.length + 1 + 1, by simp only [List.length_nil]; omega, ?_⟩
    simp only [value, ite_true]
    borrow_step
    exact clear_run left b d t o s
  | cons x a ih =>
    cases x with
    | true =>
      refine ⟨2 * s.length + 1 + 1 + 1, by simp only [List.length_cons]; omega, ?_⟩
      have hn : value (true :: a) ≠ 0 := by simp [value]
      simp only [hn, ↓reduceIte]
      refine ⟨false :: a, rfl, by simp [value], ?_⟩
      borrow_step
      borrow_step
      exact restore_run left (false :: a) d t o s
    | false =>
      obtain ⟨k, hk, run⟩ := ih (true :: s)
      refine ⟨k + 1 + 1, by simp only [List.length_cons] at *; omega, ?_⟩
      by_cases hz : value a = 0
      · have hz' : value (false :: a) = 0 := by simp [value, hz]
        simp only [hz', ↓reduceIte]
        simp only [hz, ↓reduceIte] at run
        borrow_step
        borrow_step
        exact run
      · have hn : value (false :: a) ≠ 0 := by simp [value, hz]
        simp only [hn, ↓reduceIte]
        simp only [hz, ↓reduceIte] at run
        obtain ⟨a', hlen, hval, hr⟩ := run
        refine ⟨true :: a', by simp [hlen], ?_, ?_⟩
        · simp only [value, Bool.toNat_true, Bool.toNat_false]
          omega
        · borrow_step
          borrow_step
          simpa only [List.length_cons, List.replicate_succ', List.append_assoc,
          List.singleton_append] using hr

/-- A positive binary shift amount decreases by one with its width preserved.
For a zero amount, the zero branch is reached with both amount and scratch empty. -/
theorem borrow_run (left b : Bool) (a d t o : List Bool) :
    ∃ k ≤ 5 * (a.length + 1) + 5,
      if value a = 0 then
        StackRuns (code left) k (.borrow b) (store a d t o []) (.zero b) (store [] d t o [])
      else ∃ a', a'.length = a.length ∧ value a' = value a - 1 ∧
        StackRuns (code left) k (.borrow b) (store a d t o []) .consume (store a' d t o []) := by
  obtain ⟨k, hk, run⟩ := borrow_pending left b a d t o []
  exact ⟨k, by simp only [List.length_nil] at hk; omega, by simpa using run⟩

end TapeWord.Shift

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeWordComparison
section
/-!
# Conditional jumps on staged RAM words

The equality scan remembers whether all pairs of bits have agreed so far.
For an unsigned less-than test, the subtraction scan's final borrow gives
the answer. The machine clears the emitted word before returning, keeping
the branch bit in finite control. The two staged inputs may contain copies
of the same register.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.Comparison

open RAMTape BurstRAM

/-- Equality and unsigned less-than operations used by word-RAM conditional branches. -/
inductive Op where
  | eq | lt
  deriving DecidableEq

/-- Initialize the equality flag to true or the subtraction borrow to false. -/
def Op.initial : Op → Bool
  | .eq => true
  | .lt => false

/-- Update the equality flag and emit zero, or perform a subtraction bit step to update the
less-than borrow. -/
def Op.step : Op → Bool → Bool → Bool → Bool × Bool
  | .eq => fun c x y => (false, c && (x == y))
  | .lt => subBit

/-- Evaluate the selected equality or unsigned less-than test directly on two fixed-width
words. -/
def Op.eval {w : ℕ} : Op → Word w → Word w → Bool
  | .eq, a, b => decide (a = b)
  | .lt, a, b => decide (a < b)

/-- Control states for executing the comparison bit scan and returning its branch decision. -/
inductive State where
  | scan (q : ScanState) | done (branch : Bool)
  deriving DecidableEq, Fintype

/-- Install the word scan, using its terminal flag while draining the output. -/
def code (op : Op) : StackCode ScanPort State
  | .scan (.done f) => .pop .out fun b => b.elim (.done f) fun _ => .scan (.done f)
  | .scan q => (scanCode op.step q).rename id State.scan
  | .done _ => .halt true

private theorem eq_flag (c : Bool) (xs ys : List Bool) (hlen : xs.length = ys.length) :
    (TapeWord.scan Op.eq.step c xs ys).2 = (c && decide (xs = ys)) := by
  induction xs generalizing c ys with
  | nil =>
    have hnil : ys = [] := List.length_eq_zero_iff.mp hlen.symm
    subst ys
    simp [TapeWord.scan]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      rw [TapeWord.scan, ih _ ys (Nat.succ.inj hlen)]
      cases x <;> cases y <;> simp [Op.step]

private theorem flag {w : ℕ} (op : Op) (a b : Word w) :
    (TapeWord.scan op.step op.initial (wordBits a) (wordBits b)).2 = op.eval a b := by
  have hlen : (wordBits a).length = (wordBits b).length := by simp
  cases op with
  | eq =>
    have he : wordBits a = wordBits b ↔ a = b := by
      refine ⟨fun h => Fin.ext ?_, congrArg wordBits⟩
      simpa only [value_wordBits] using congrArg value h
    simp [eq_flag _ _ _ hlen, Op.initial, Op.eval, he]
  | lt =>
    apply Bool.eq_iff_iff.mpr
    change (subScan false (wordBits a) (wordBits b)).2 = true ↔ decide (a.val < b.val) = true
    simpa only [value_wordBits, Bool.toNat_false, Nat.add_zero, decide_eq_true_eq] using
      subScan_borrow (c := false) hlen

private theorem install_id (base small : Stacks ScanPort) : installStacks id base small = small := by
  funext i
  exact installStacks_at Function.injective_id base small i

private theorem drain (op : Op) (f : Bool) (out : List Bool) :
    StackRuns (code op) (out.length + 1) (.scan (.done f)) (scanStacks [] [] [] out)
      (.done f) (scanStacks [] [] [] []) := by
  have updateOut (x y : List Bool) : Function.update (scanStacks [] [] [] x) .out y =
      scanStacks [] [] [] y := by funext p; cases p <;> simp [scanStacks]
  induction out with
  | nil =>
    refine .cons (.pop rfl) ?_
    simp only [scanStacks, List.head?_nil, List.tail_nil, Option.elim_none, updateOut]
    exact .nil ..
  | cons b out ih =>
    refine .cons (.pop rfl) ?_
    simp only [scanStacks, List.head?_cons, List.tail_cons, Option.elim_some, updateOut]
    exact ih

/-- From two operand copies, return the exact conditional-jump decision and
empty all four ports in a width-independent control. -/
theorem word_run {w : ℕ} (op : Op) (a b : Word w) :
    StackRuns (code op) (6 * w + 3) (.scan (.left op.initial))
      (scanStacks (wordBits a) (wordBits b) [] [])
      (.done (op.eval a b)) (scanStacks [] [] [] []) := by
  have hlen : (wordBits a).length = (wordBits b).length := by simp
  let u := TapeWord.scan op.step op.initial (wordBits a) (wordBits b)
  have hs := scanRuns op.step op.initial (wordBits a) (wordBits b) [] hlen
  have rows (q : ScanState) (h : (scanCode op.step q).returns = false) :
      code op (.scan q) = (scanCode op.step q).rename id State.scan := by
    cases q <;> first | rfl | contradiction
  have run := hs.lift id Function.injective_id State.scan (fun _ => []) rows
  simp only [install_id, length_wordBits, List.append_nil, flag] at run
  have hw : u.1.length = w := (length_scan op.step op.initial _ _ hlen).trans (length_wordBits a)
  have clear := drain op (op.eval a b) u.1
  rw [hw] at clear
  convert run.trans clear using 1
  omega

end TapeWord.Comparison

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeAddressLogPhases
section
/-!
# Exact runs for private-log comparison and restoration
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AddressLog

/-- Compare exactly one complete key, saving both bit streams. -/
theorem keyRuns (eq : Bool) (qbits kbits tail : List Bool) (s : Bank)
    (hlen : qbits.length = kbits.length) :
    StackRuns loadCode (4 * qbits.length + 1) (.key eq)
      ({s with q := qbits, ks := kbits ++ tail} : Bank).stacks (.value (eq && (qbits == kbits)))
      ({s with q := [], ks := tail, sq := qbits.reverse ++ s.sq, sk := kbits.reverse ++ s.sk} : Bank).stacks := by
  induction qbits generalizing eq kbits s with
  | nil =>
    have hk : kbits = [] := List.length_eq_zero_iff.mp hlen.symm
    subst kbits
    simp only [List.nil_append, List.reverse_nil, List.length_nil, Nat.mul_zero, Nat.zero_add,
      beq_self_eq_true, Bool.and_true]
    exact .cons (stepPop _ (show loadCode (.key eq) = _ from rfl)) (.nil ..)
  | cons b bs ih =>
    cases kbits with
    | nil => simp at hlen
    | cons d ds =>
      let st : Bank := {s with sq := b :: s.sq, sk := d :: s.sk}
      have rest := ih (eq && (b == d)) ds st (Nat.succ.inj hlen)
      have first :
          StackRuns loadCode (4 * bs.length + 1 + 1 + 1 + 1 + 1) (.key eq)
            ({s with q := b :: bs, ks := d :: (ds ++ tail)} : Bank).stacks
            (.value ((eq && (b == d)) && (bs == ds)))
            ({st with q := [], ks := tail, sq := bs.reverse ++ st.sq, sk := ds.reverse ++ st.sk} : Bank).stacks :=
        .cons (stepPop _ (show loadCode (.key eq) = _ from rfl))
          (.cons (stepPush _ (show loadCode (.saveQ eq b) = _ from rfl))
            (.cons (stepPop _ (show loadCode (.getK eq b) = _ from rfl))
              (.cons (stepPush _ (show loadCode (.saveK (eq && (b == d)) d) = _ from rfl)) rest)))
      simpa [st, List.reverse_cons, List.append_assoc, Nat.mul_succ, Nat.add_assoc,
        Bool.and_assoc, List.beq_cons_cons] using first

private def Rewind.pair (ph : Rewind) (s : Bank) (x y : List Bool) : Bank :=
  (s.set ph.src x).set ph.dst y

private theorem pair_src (ph : Rewind) (s : Bank) (x y : List Bool) :
    (ph.pair s x y).stacks ph.src = x := by cases ph <;> rfl

private theorem pair_dst (ph : Rewind) (s : Bank) (x y : List Bool) :
    (ph.pair s x y).stacks ph.dst = y := by cases ph <;> rfl

private theorem set_src (ph : Rewind) (s : Bank) (x y z : List Bool) :
    (ph.pair s x y).set ph.src z = ph.pair s z y := by cases ph <;> rfl

private theorem set_dst (ph : Rewind) (s : Bank) (x y z : List Bool) :
    (ph.pair s x y).set ph.dst z = ph.pair s x z := by cases ph <;> rfl

private theorem rewindPair (ph : Rewind) (s : Bank) (x y : List Bool) :
    StackRuns loadCode (2 * x.length + 1) (.rewind ph) (ph.pair s x y).stacks
      ph.next (ph.pair s [] (x.reverse ++ y)).stacks := by
  induction x generalizing y with
  | nil =>
    have h := stepPop (ph.pair s [] y) (show loadCode (.rewind ph) = _ from rfl)
    rw [pair_src, set_src] at h
    exact .cons h (.nil ..)
  | cons b bs ih =>
    have h := stepPop (ph.pair s (b :: bs) y) (show loadCode (.rewind ph) = _ from rfl)
    rw [pair_src, set_src] at h
    have hp := stepPush (ph.pair s bs y) (show loadCode (.put ph b) = _ from rfl)
    rw [pair_dst, set_dst] at hp
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append, Nat.mul_succ, Nat.add_assoc] using StackRuns.cons h (.cons hp (ih (b :: y)))

/-- Consume a saved stream and prepend its reverse to the corresponding live stream. -/
theorem rewindRuns (ph : Rewind) (s : Bank) :
    StackRuns loadCode (2 * (s.stacks ph.src).length + 1) (.rewind ph) s.stacks
      ph.next ((s.set ph.src []).set ph.dst ((s.stacks ph.src).reverse ++ s.stacks ph.dst)).stacks := by
  have h := rewindPair ph s (s.stacks ph.src) (s.stacks ph.dst)
  have he : ph.pair s (s.stacks ph.src) (s.stacks ph.dst) = s := by cases ph <;> rfl
  rwa [he] at h

/-- Produce one zero bit per address bit on an unsuccessful search. -/
theorem zeroRuns (bits : List Bool) (s : Bank) :
    StackRuns loadCode (3 * bits.length + 1) .zero ({s with q := bits} : Bank).stacks
      (.rewind .query)
      ({s with q := [], sq := bits.reverse ++ s.sq, so := List.replicate bits.length false ++ s.so} : Bank).stacks := by
  induction bits generalizing s with
  | nil =>
    exact .cons (stepPop _ (show loadCode .zero = _ from rfl)) (.nil ..)
  | cons b bs ih =>
    let st : Bank := {s with sq := b :: s.sq, so := false :: s.so}
    have h : StackRuns loadCode (3 * bs.length + 1 + 1 + 1 + 1) .zero
        ({s with q := b :: bs} : Bank).stacks (.rewind .query)
        ({st with q := [], sq := bs.reverse ++ st.sq, so := List.replicate bs.length false ++ st.so} : Bank).stacks :=
      .cons (stepPop _ (show loadCode .zero = _ from rfl))
        (.cons (stepPush _ (show loadCode (.saveZeroQ b) = _ from rfl))
          (.cons (stepPush _ (show loadCode .emitZero = _ from rfl)) (ih st)))
    have rep : List.replicate bs.length false ++ false :: s.so =
        List.replicate (bs.length + 1) false ++ s.so := by
      rw [List.replicate_succ', List.append_assoc]
      rfl
    simpa only [st, rep, List.length_cons, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append, Nat.mul_succ, Nat.add_assoc] using h

end RAMTape.AddressLog

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeAddressLogRestore
section
/-!
# Rewinding the private write log

A load returns the visited key bits, value bits, and occupancy markers to
three independent streams. The final pass transfers the saved result onto
the output stack. Each stream requires one empty test and two steps per bit.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AddressLog

/-- The four final rewind passes restore the log and deliver the read result. -/
theorem restoreRuns (s : Bank) :
    StackRuns loadCode (2 * (s.sk.length + s.sv.length + s.sm.length + s.so.length) + 4)
      (.rewind .keys) s.stacks .done ({s with
        ks := s.sk.reverse ++ s.ks, vs := s.sv.reverse ++ s.vs,
        marks := s.sm.reverse ++ s.marks, o := s.so.reverse ++ s.o,
        sk := [], sv := [], sm := [], so := []} : Bank).stacks := by
  let k : Bank := {s with ks := s.sk.reverse ++ s.ks, sk := []}
  let v : Bank := {k with vs := s.sv.reverse ++ s.vs, sv := []}
  let m : Bank := {v with marks := s.sm.reverse ++ s.marks, sm := []}
  have run := (((rewindRuns .keys s).trans (rewindRuns .values k)).trans
    (rewindRuns .marks v)).trans (rewindRuns .result m)
  convert run using 1 <;> first | rfl | (dsimp [Rewind.src, Bank.stacks, k, v, m]; omega)

end RAMTape.AddressLog

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PrimedCounterBits
section
/-!
# Fixed-width binary choices for a primed node

The root degree on the stack determines how many words to read. Each location,
split or child state has one little-endian encoding. A choice word outside its
required range, or a call with excess or missing bits, is rejected.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedCounter

open BurstRAM ParseGrammar

variable {n m s w : ℕ}

/-- Canonical little-endian representation of an in-range natural. -/
def digits (w k : ℕ) : List Bool := wordBits (Fin.ofNat (2^w) k)

/-- Consume a word and check the upper bound on its value. -/
def takeBounded (w bound : ℕ) (bits : List Bool) : Option (Fin bound × List Bool) := do
  let (v, tail) ← takeWord w bits
  if hv : v.val < bound then return (⟨v.val, hv⟩, tail) else none

theorem takeBounded_eq (bound : ℕ) (hfit : bound ≤ 2^w) (bits : List Bool)
    (i : Fin bound) (tail : List Bool) :
    takeBounded w bound bits = some (i, tail) ↔ bits = digits w i.val ++ tail := by
  constructor
  · intro h
    cases hr : takeWord w bits with
    | none => simp [takeBounded, hr] at h
    | some v =>
      obtain ⟨v, rest⟩ := v
      by_cases hv : v.val < bound
      · simp [takeBounded, hr, hv] at h
        obtain ⟨rfl, rfl⟩ := h
        simpa [digits] using (takeWord_eq_some_iff ..).1 hr
      · simp [takeBounded, hr, hv] at h
  · rintro rfl
    let a : Word w := ⟨i.val, i.isLt.trans_le hfit⟩
    have ha : Fin.ofNat (2^w) i.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
    have hr : takeWord w (digits w i.val ++ tail) = some (a,tail) :=
      (takeWord_eq_some_iff ..).2 (by rw [digits, ha])
    simp [takeBounded, hr, a, i.isLt]

/-- Exactly the branch bits consumed in one node call. No discriminator is guessed. -/
def encodeToken (w : ℕ) : Token m (Fin s) → List Bool
  | .terminal j => digits w j.val
  | .binary b i j => digits w b ++ digits w i.val ++ digits w j.val

theorem length_encodeToken_le (t : Token m (Fin s)) : (encodeToken w t).length ≤ 3 * w := by
  cases t <;> simp [encodeToken, digits] <;> omega

/-- The dynamic range check at a node. -/
def Legal (d : ℕ) : Token m (Fin s) → Prop
  | .terminal _ => d = 0
  | .binary b _ _ => b < d

/-- Each call must exhaust precisely the choices for its pending node. -/
def readToken (w m s d : ℕ) (bits : List Bool) : Option (Token m (Fin s)) := do
  if d = 0 then
    let (j, rest) ← takeBounded w m bits
    if rest.isEmpty then return .terminal j else none
  else
    let (b, bits) ← takeBounded w d bits
    let (i, bits) ← takeBounded w s bits
    let (j, rest) ← takeBounded w s bits
    if rest.isEmpty then return .binary b.val i j else none

theorem readToken_sound (hm : m ≤ 2^w) (hs : s ≤ 2^w) {d : ℕ} (hd : d ≤ 2^w)
    {bs : List Bool} {t : Token m (Fin s)} (hr : readToken w m s d bs = some t) :
    Legal d t ∧ bs = encodeToken w t := by
  by_cases hz : d = 0
  · cases hh : takeBounded w m bs with
    | none => simp [readToken, hz, hh] at hr
    | some v =>
      obtain ⟨j, rest⟩ := v
      simp [readToken, hz, hh] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact ⟨hz, by simpa [encodeToken] using (takeBounded_eq m hm bs j []).1 hh⟩
  · cases hb : takeBounded w d bs with
    | none => simp [readToken, hz, hb] at hr
    | some v =>
      obtain ⟨b, xs⟩ := v
      cases hi : takeBounded w s xs with
      | none => simp [readToken, hz, hb, hi] at hr
      | some v =>
        obtain ⟨i, ys⟩ := v
        cases hj : takeBounded w s ys with
        | none => simp [readToken, hz, hb, hi, hj] at hr
        | some v =>
          obtain ⟨j, rest⟩ := v
          simp [readToken, hz, hb, hi, hj] at hr
          obtain ⟨rfl, rfl⟩ := hr
          rw [(takeBounded_eq d hd bs b xs).1 hb, (takeBounded_eq s hs xs i ys).1 hi,
            (takeBounded_eq s hs ys j []).1 hj]
          simp [Legal, encodeToken]

theorem readToken_encode (hm : m ≤ 2^w) (hs : s ≤ 2^w) {d : ℕ} (hd : d ≤ 2^w)
    (t : Token m (Fin s)) (hl : Legal d t) :
    readToken w m s d (encodeToken w t) = some t := by
  cases t with
  | terminal j =>
    subst d
    have hr := (takeBounded_eq m hm (digits w j.val) j []).2 (by simp)
    simp [readToken, encodeToken, hr]
  | binary b i j =>
    let split : Fin d := ⟨b, hl⟩
    have hz : d ≠ 0 := by change b < d at hl; omega
    have hb := (takeBounded_eq d hd (encodeToken w (.binary b i j : Token m (Fin s))) split
      (digits w i.val ++ digits w j.val)).2 (by simp [encodeToken, split, List.append_assoc])
    have hi := (takeBounded_eq s hs (digits w i.val ++ digits w j.val) i (digits w j.val)).2 rfl
    have hj := (takeBounded_eq s hs (digits w j.val) j []).2 (by simp)
    simp [readToken, hz, hb, hi, hj, split]

/-- A successful stack operation requires a legal node choice. -/
theorem legal_of_step {x : Fin m → Bool} {f : Frame n (Fin s)} {t : Token m (Fin s)}
    {out : Label n m (Fin s) × List (Frame n (Fin s))} (hh : step x f t = some out) : Legal f.1.val t := by
  obtain ⟨⟨k, hk⟩, h⟩ := f
  cases k <;> cases t <;> simp_all [step, Legal]
  exact hh.choose

/-- Binary decoding and stack traversal together, with one branch-bit list per call. -/
def decodeVisits (w : ℕ) (x : Fin m → Bool) :
    List (Frame n (Fin s)) → List (List Bool) → Option (List (Token m (Fin s)))
  | [], [] => some []
  | [], _ :: _ | _ :: _, [] => none
  | f :: stack, bs :: more => do
    let t ← readToken w m s f.1.val bs
    let (_, children) ← step x f t
    let ts ← decodeVisits w x (children ++ stack) more
    return t :: ts

theorem decodeVisits_sound (hm : m ≤ 2^w) (hs : s ≤ 2^w) (hn : n ≤ 2^w)
    (x : Fin m → Bool) (stack : List (Frame n (Fin s))) (bs : List (List Bool))
    (ts : List (Token m (Fin s))) (hd : decodeVisits w x stack bs = some ts) :
    bs = ts.map (encodeToken w) ∧ (scan x stack ts).isSome := by
  induction bs generalizing stack ts with
  | nil =>
    cases stack <;> simp [decodeVisits] at hd
    subst ts
    exact ⟨rfl, rfl⟩
  | cons b bs ih =>
    cases stack with
    | nil => simp [decodeVisits] at hd
    | cons f stack =>
      cases hr : readToken w m s f.1.val b with
      | none => simp [decodeVisits, hr] at hd
      | some t =>
        cases hstep : step x f t with
        | none => simp [decodeVisits, hr, hstep] at hd
        | some v =>
          obtain ⟨a, children⟩ := v
          cases hrest : decodeVisits w x (children ++ stack) bs with
          | none => simp [decodeVisits, hr, hstep, hrest] at hd
          | some rest =>
            simp [decodeVisits, hr, hstep, hrest] at hd
            subst ts
            obtain ⟨he, hscan⟩ := ih _ _ hrest
            have he' := (readToken_sound hm hs (f.1.isLt.le.trans hn) hr).2
            refine ⟨by simp [he', he], ?_⟩
            cases hsc : scan x (children ++ stack) rest <;> simp_all [scan]

theorem decodeVisits_encode (hm : m ≤ 2^w) (hs : s ≤ 2^w) (hn : n ≤ 2^w)
    (x : Fin m → Bool) (stack : List (Frame n (Fin s))) (ts : List (Token m (Fin s)))
    (hsc : (scan x stack ts).isSome) : decodeVisits w x stack (ts.map (encodeToken w)) = some ts := by
  induction ts generalizing stack with
  | nil => cases stack <;> simp_all [scan, decodeVisits]
  | cons t ts ih =>
    cases stack with
    | nil => simp [scan] at hsc
    | cons f stack =>
      cases hh : step x f t with
      | none => simp [scan, hh] at hsc
      | some v =>
        obtain ⟨a, children⟩ := v
        have hs' : (scan x (children ++ stack) ts).isSome := by
          cases h : scan x (children ++ stack) ts <;> simp_all [scan]
        have hr := readToken_encode hm hs (f.1.isLt.le.trans hn) t (legal_of_step hh)
        simp [decodeVisits, hr, hh, ih _ hs']

end PrimedCounter

end VPVNP
end Computability
end OAI
end
