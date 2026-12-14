-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0007x4
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import OAI.Fused.B0009x0
import OAI.Computability.VPVNP.RAMProgram

-- SOURCE OAI.Computability.VPVNP.RAMTapeBoundaryField
section
/-!
# Scanning one field of adjacent boundary records

A unary stack determines the field width. The control reads one pair of bits
per mark, saves the right bit, and moves the mark to a second stack. On reaching
the end of the width stack, it restores all marks for the next field.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Boundary.Field

/-- Ports for two field streams, the unary width and its temporary copy, and saved right-hand
bits. -/
inductive Port where
  | width | widthBack | left | right | saved
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Construct the field-scanner bank from the width, restoration, input, and saved-bit stacks. -/
def store (width widthBack left right saved : List Bool) : Stacks Port
  | .width => width
  | .widthBack => widthBack
  | .left => left
  | .right => right
  | .saved => saved

/-- Field-scanning control carrying a comparison accumulator through paired reads, bit saving,
and width restoration. -/
inductive State (F : Type*) where
  | tick (f : F)
  | readLeft (f : F)
  | readRight (f : F) (a : Bool)
  | save (f : F) (b : Bool)
  | mark (f : F)
  | rewindWidth (f : F)
  | restoreMark (f : F)
  | done (f : F)
  | reject
  deriving DecidableEq, Fintype

variable {F : Type*} (step : F → Bool → Bool → F)

/-- Consume one bit pair per width mark, apply the comparison update, save the right bit, and
restore the width for the next field. -/
def code : StackCode Port (State F)
  | .tick f => .pop .width fun x => x.elim (.rewindWidth f) fun _ => .readLeft f
  | .readLeft f => .pop .left fun x => x.elim .reject (.readRight f)
  | .readRight f a => .pop .right fun x => x.elim .reject fun b => .save (step f a b) b
  | .save f b => .push .saved b (.mark f)
  | .mark f => .push .widthBack true (.tick f)
  | .rewindWidth f => .pop .widthBack fun x => x.elim (.done f) fun _ => .restoreMark f
  | .restoreMark f => .push .width true (.rewindWidth f)
  | .done _ => .halt true
  | .reject => .halt false

/-- Apply the field comparison update to consecutive bit pairs until either list ends. -/
def fold : F → List Bool → List Bool → F
  | f, a :: xs, b :: ys => fold (step f a b) xs ys
  | f, _, _ => f

private theorem update_width (w v l r s u : List Bool) :
    Function.update (store w v l r s) .width u = store u v l r s := by
  funext p; cases p <;> rfl

private theorem update_back (w v l r s u : List Bool) :
    Function.update (store w v l r s) .widthBack u = store w u l r s := by
  funext p; cases p <;> rfl

private theorem update_left (w v l r s u : List Bool) :
    Function.update (store w v l r s) .left u = store w v u r s := by
  funext p; cases p <;> rfl

private theorem update_right (w v l r s u : List Bool) :
    Function.update (store w v l r s) .right u = store w v l u s := by
  funext p; cases p <;> rfl

private theorem update_saved (w v l r s u : List Bool) :
    Function.update (store w v l r s) .saved u = store w v l r u := by
  funext p; cases p <;> rfl

private theorem readPair (f : F) (a b : Bool) (w v l r s : List Bool) :
    StackRuns (code step) 5 (.tick f) (store (true :: w) v (a :: l) (b :: r) s)
      (.tick (step f a b)) (store w (true :: v) l r (b :: s)) := by
  refine .cons (.pop rfl) ?_
  simp only [store, List.head?_cons, List.tail_cons, Option.elim_some, update_width]
  refine .cons (.pop rfl) ?_
  simp only [store, List.head?_cons, List.tail_cons, Option.elim_some, update_left]
  refine .cons (.pop rfl) ?_
  simp only [store, List.head?_cons, List.tail_cons, Option.elim_some, update_right]
  refine .cons (.push rfl) ?_
  simp only [store, update_saved]
  refine .cons (.push rfl) ?_
  simp only [store, update_back]
  exact .nil ..

private theorem collect (f : F) (xs ys l r s : List Bool) (n : ℕ)
    (h : xs.length = ys.length) :
    StackRuns (code step) (5 * xs.length + 1) (.tick f)
      (store (List.replicate xs.length true) (List.replicate n true) (xs ++ l) (ys ++ r) s)
      (.rewindWidth (fold step f xs ys))
      (store [] (List.replicate (xs.length + n) true) l r (ys.reverse ++ s)) := by
  induction xs generalizing f ys n s with
  | nil =>
    have hy : ys = [] := List.length_eq_zero_iff.mp h.symm
    subst ys
    simp only [List.length_nil, List.replicate_zero, List.nil_append, Nat.zero_add, Nat.mul_zero,
      List.reverse_nil, fold]
    refine .cons (.pop rfl) ?_
    simp only [store, List.head?_nil, List.tail_nil, Option.elim_none, update_width]
    exact .nil ..
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      have h₁ := readPair step f a b (List.replicate xs.length true) (List.replicate n true)
        (xs ++ l) (ys ++ r) s
      have h₂ := ih (step f a b) ys (b :: s) (n+1) (Nat.succ.inj h)
      rw [List.replicate_succ (n := n)] at h₂
      simpa [List.replicate_succ, fold, Nat.mul_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm,
        List.reverse_cons, List.append_assoc] using h₁.trans h₂

private theorem rewind (f : F) (n : ℕ) (w l r s : List Bool) :
    StackRuns (code step) (2 * n + 1) (.rewindWidth f) (store w (List.replicate n true) l r s)
      (.done f) (store (List.replicate n true ++ w) [] l r s) := by
  induction n generalizing w with
  | zero =>
    refine .cons (.pop rfl) ?_
    simp only [store, List.replicate_zero, List.head?_nil, List.tail_nil, Option.elim_none, update_back,
      List.nil_append]
    exact .nil ..
  | succ n ih =>
    have hh : 2 * (n + 1) + 1 = (2 * n + 1 + 1) + 1 := by omega
    rw [hh, List.replicate_succ]
    refine .cons (.pop rfl) ?_
    simp only [store, List.head?_cons, List.tail_cons, Option.elim_some, update_back]
    refine .cons (.push rfl) ?_
    simp only [store, update_width]
    have hr := ih (true :: w)
    rw [← List.singleton_append (x := true), ← List.append_assoc, ← List.replicate_succ'] at hr
    exact hr

/-- A field of width `xs.length` takes five instructions per pair and two per
restored mark. The two additional pops detect the ends of the width stacks. -/
theorem runs (f : F) (xs ys leftTail rightTail saved : List Bool) (h : xs.length = ys.length) :
    StackRuns (code step) (7 * xs.length + 2) (.tick f)
      (store (List.replicate xs.length true) [] (xs ++ leftTail) (ys ++ rightTail) saved)
      (.done (fold step f xs ys))
      (store (List.replicate xs.length true) [] leftTail rightTail (ys.reverse ++ saved)) := by
  have h₁ := collect step f xs ys leftTail rightTail saved 0 h
  have h₂ := rewind step (fold step f xs ys) xs.length [] leftTail rightTail (ys.reverse ++ saved)
  simp only [List.replicate_zero, Nat.add_zero] at h₁
  simp only [List.append_nil] at h₂
  exact (show 5 * xs.length + 1 + (2 * xs.length + 1) = 7 * xs.length + 2 by omega) ▸ h₁.trans h₂

end RAMTape.Boundary.Field

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeStackScan
section
/-!
# Seeking an addressed bit stack

The finite counter counts delimiters. Every saved cell, including an internal
blank, takes exactly three physical transitions and two scratch cells.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.StackCompiler

open UniversalMachine

variable {k : ℕ} {Q : Type*} (code : StackCode (Fin k) Q)

private theorem scan_cell (q : Q) (i : Fin (k+1)) (hi : i.val ≠ 0) (x : Symbol)
    (data saved : List Symbol) :
    Runs (rows code) 3 (.seek q i) (tapeList (x :: data)) (tapeList (scratch saved))
      (.seek q (remaining i x)) (tapeList data) (tapeList (scratch (x :: saved))) := by
  apply Runs.cons (show rows code (.seek q i) (tapeList (x :: data)).head
    (tapeList (scratch saved)).head = .one (.next (.stash q (remaining i x) x) 0 2
    (tapeList (scratch saved)).head 1) by simp [rows, hi])
  simp only [pop_cell, left_for_push]
  apply Runs.cons rfl
  simp only [update_stay, write_left]
  apply Runs.cons rfl
  simp only [update_stay, replace_top]
  exact .nil ..

private theorem scan_field (q : Q) (i : Fin (k+1)) (hi : i.val ≠ 0) (s : List Bool)
    (data saved : List Symbol) :
    Runs (rows code) (3 * (s.length + 1)) (.seek q i) (tapeList (s.map bit ++ 0 :: data))
      (tapeList (scratch saved)) (.seek q (remaining i 0)) (tapeList data)
      (tapeList (scratch (0 :: (s.map bit).reverse ++ saved))) := by
  induction s generalizing saved with
  | nil => exact scan_cell code q i hi 0 data saved
  | cons b s ih =>
    have hcell := scan_cell code q i hi (bit b) (s.map bit ++ 0 :: data) saved
    have hbit : remaining i (bit b) = i := by cases b <;> simp [bit, remaining]
    rw [hbit] at hcell
    have h := hcell.trans (ih (bit b :: saved))
    simpa [Nat.mul_succ, Nat.add_comm, Nat.add_left_comm, List.append_assoc] using h

/-- The target stack follows the explicitly listed prefix of stacks. -/
theorem seek_run (q : Q) (ss : List (List Bool)) (hs : ss.length ≤ k) (data saved : List Symbol) :
    Runs (rows code) (3 * (fields ss).length) (.seek q ⟨ss.length, by omega⟩)
      (tapeList (fields ss ++ data)) (tapeList (scratch saved))
      (.seek q 0) (tapeList data) (tapeList (scratch ((fields ss).reverse ++ saved))) := by
  induction ss generalizing saved with
  | nil => exact .nil ..
  | cons s ss ih =>
    let i : Fin (k+1) := ⟨ss.length+1, by simp only [List.length_cons] at hs; omega⟩
    have hr : remaining i 0 = ⟨ss.length, by simp at hs; omega⟩ := by
      apply Fin.ext
      simp [remaining, i]
    have hfield := scan_field code q i (by simp [i]) s (fields ss ++ data) saved
    rw [hr] at hfield
    have htail := ih (by simp at hs; omega) (0 :: (s.map bit).reverse ++ saved)
    simpa [i, Nat.mul_add, Nat.mul_succ, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hfield.trans htail

end RAMTape.StackCompiler

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeStackAccess
section
/-!
# A literal stack operation at any address

The machine returns to the beginning of the packed stack bank with empty
scratch. The exact cost depends on the number of preceding cells, not on
the value stored in the addressed stack.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.StackCompiler

open UniversalMachine

variable {k : ℕ} {Q : Type*} (code : StackCode (Fin k) Q)

/-- The primary tape's complete representation of a finite stack bank. -/
def packed (s : Stacks (Fin k)) := fields (List.ofFn s)

/-- Stack fields before the selected ordinal in the packed bank. -/
def before (s : Stacks (Fin k)) (i : Fin k) := (List.ofFn s).take i.val
/-- Stack fields after the selected ordinal in the packed bank. -/
def later (s : Stacks (Fin k)) (i : Fin k) := (List.ofFn s).drop (i.val+1)

theorem length_before (s : Stacks (Fin k)) (i : Fin k) : (before s i).length = i.val := by
  simp [before]

private theorem fields_append (ss tt : List (List Bool)) :
    fields (ss ++ tt) = fields ss ++ fields tt := List.flatMap_append ..

private theorem ofFn_set (s : Stacks (Fin k)) (i : Fin k) (a : List Bool) :
    List.ofFn (Function.update s i a) = (List.ofFn s).set i.val a := by
  apply List.ext_getElem (by simp)
  intro j hj _
  rw [List.getElem_ofFn, List.getElem_set]
  by_cases he : i.val = j
  · subst j
    simp
  · simp [he, Function.update_of_ne (show (⟨j, by simpa using hj⟩ : Fin k) ≠ i by
      intro h; exact he (congrArg Fin.val h).symm)]

theorem packed_set (s : Stacks (Fin k)) (i : Fin k) (a : List Bool) :
    packed (Function.update s i a) = fields (before s i) ++ a.map bit ++ 0 :: fields (later s i) := by
  simp only [packed, ofFn_set, List.set_eq_take_append_cons_drop, List.length_ofFn,
    i.isLt, ↓reduceIte, fields_append, fields_cons, List.append_assoc, before, later]

theorem packed_split (s : Stacks (Fin k)) (i : Fin k) :
    packed s = fields (before s i) ++ (s i).map bit ++ 0 :: fields (later s i) := by
  simpa using packed_set s i (s i)

private theorem reach (q : Q) (s : Stacks (Fin k)) (i : Fin k)
    (h : ∀ a b, rows code (.ready q) a b = .one (.next (.seek q i.castSucc) a 0 b 0)) :
    Runs (rows code) (3 * (fields (before s i)).length + 1) (.ready q) (tapeList (packed s))
      (tapeList []) (.seek q 0) (tapeList ((s i).map bit ++ 0 :: fields (later s i)))
      (tapeList (scratch (fields (before s i)).reverse)) := by
  apply Runs.cons (h _ _)
  simp only [update_stay]
  rw [packed_split s i, List.append_assoc]
  have hp := seek_run code q (before s i) (by simp [length_before]) ((s i).map bit ++ 0 :: fields (later s i)) []
  have hi : (⟨(before s i).length, by rw [length_before]; omega⟩ : Fin (k+1)) = i.castSucc :=
    Fin.ext (length_before s i)
  rw [hi] at hp
  simpa [scratch] using hp

theorem push_run {q q' : Q} {i : Fin k} {b : Bool} (h : code q = .push i b q')
    (s : Stacks (Fin k)) :
    Runs (rows code) (6 * (fields (before s i)).length + 4) (.ready q) (tapeList (packed s)) (tapeList [])
      (.ready q') (tapeList (packed (Function.update s i (b :: s i)))) (tapeList []) := by
  let pre := fields (before s i)
  let data := (s i).map bit ++ 0 :: fields (later s i)
  have hr := reach code q s i (by simp [rows, h])
  have hp : Runs (rows code) 2 (.seek q 0) (tapeList data) (tapeList (scratch pre.reverse))
      (.restore q') (tapeList (bit b :: data)) (tapeList (scratch pre.reverse)) := by
    apply Runs.cons (show rows code (.seek q 0) _ _ = .one (.next (.pushing q' b) (tapeList data).head 1 (tapeList (scratch pre.reverse)).head 0)
      by simp [rows, h])
    simp only [left_for_push, update_stay]
    apply Runs.cons rfl
    simp only [replace_top, update_stay]
    exact .nil ..
  have hs := (hr.trans hp).trans (restore_run code q' pre.reverse (bit b :: data))
  simp only [List.length_reverse, List.reverse_reverse] at hs
  rw [packed_set, List.append_assoc, List.map_cons, List.cons_append]
  convert hs using 1
  dsimp [pre]
  omega

theorem pop_run {q : Q} {i : Fin k} {f : Option Bool → Q} (h : code q = .pop i f)
    (s : Stacks (Fin k)) :
    Runs (rows code) (6 * (fields (before s i)).length + 3) (.ready q) (tapeList (packed s)) (tapeList [])
      (.ready (f (s i).head?)) (tapeList (packed (Function.update s i (s i).tail))) (tapeList []) := by
  let pre := fields (before s i)
  let suffix := 0 :: fields (later s i)
  have hr := reach code q s i (by simp [rows, h])
  have hp : Runs (rows code) 1 (.seek q 0) (tapeList ((s i).map bit ++ suffix))
      (tapeList (scratch pre.reverse)) (.restore (f (s i).head?))
      (tapeList ((s i).tail.map bit ++ suffix)) (tapeList (scratch pre.reverse)) := by
    cases hh : s i with
    | nil =>
      have hs := Runs.single (code := rows code) (q := .seek q 0) (t := tapeList suffix)
        (u := tapeList (scratch pre.reverse))
        (show rows code (.seek q 0) _ _ = .one (.next (.restore (f none)) (tapeList suffix).head 0 (tapeList (scratch pre.reverse)).head 0) by simp [rows, h, suffix])
      simpa [update_stay] using hs
    | cons b bs =>
      have hs := Runs.single (code := rows code) (q := .seek q 0)
        (t := tapeList (bit b :: (bs.map bit ++ suffix))) (u := tapeList (scratch pre.reverse))
        (show rows code (.seek q 0) _ _ = .one (.next (.restore (f (some b))) 0 2 (tapeList (scratch pre.reverse)).head 0)
          by cases b <;> simp [rows, h, bit])
      simpa [pop_cell, update_stay] using hs
  have hs := (hr.trans hp).trans (restore_run code (f (s i).head?) pre.reverse ((s i).tail.map bit ++ suffix))
  simp only [List.length_reverse, List.reverse_reverse] at hs
  rw [packed_set, List.append_assoc]
  convert hs using 1
  dsimp [pre]
  omega

end RAMTape.StackCompiler

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeStackClock
section
/-!
# Path counts and clock of the physical stack interpreter

At most one packed cell is added by each stack instruction. Seeking and
restoring any stack costs at most six transitions per preceding cell, plus
four for dispatch and the operation itself. Every virtual choice is a
single literal two-record row.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.StackCompiler

open UniversalMachine

variable {k : ℕ} {Q : Type*} (code : StackCode (Fin k) Q)

private theorem before_le (s : Stacks (Fin k)) (i : Fin k) :
    (fields (before s i)).length ≤ (packed s).length := by
  rw [packed_split s i]
  simp

theorem step_size {s s' : Stacks (Fin k)} {q q' : Q} (h : StackStep code q s q' s') :
    (packed s').length ≤ (packed s).length + 1 := by
  cases h with
  | goto => omega
  | push =>
    rename_i i b _
    rw [packed_set, packed_split s i]
    simp
    omega
  | pop =>
    rename_i i _ _
    rw [packed_set, packed_split s i]
    simp
    omega

theorem step_run {s s' : Stacks (Fin k)} {q q' : Q} (h : StackStep code q s q' s') :
    ∃ ticks ≤ 6*(packed s).length+4, Runs (rows code) ticks
      (.ready q) (tapeList (packed s)) (tapeList []) (.ready q') (tapeList (packed s')) (tapeList []) := by
  cases h with
  | push h =>
    exact ⟨_, Nat.add_le_add_right (Nat.mul_le_mul_left 6 (before_le ..)) _, push_run code h s⟩
  | pop h =>
    rename_i i f
    have hb := before_le s i
    exact ⟨_, by omega, pop_run code h s⟩
  | goto h =>
    refine ⟨1, by omega, ?_⟩
    apply Runs.cons (show rows code (.ready q) _ _ =
      .one (.next (.ready q') (tapeList (packed s)).head 0 (tapeList []).head 0) by simp [rows, h])
    simp only [update_stay]
    exact .nil ..

variable [Fintype Q]

/-- Accepting path count on the packed primary tape and initially empty scratch tape. -/
noncomputable abbrev physical (start : Q) (ticks : ℕ) (q : Q) (s : Stacks (Fin k)) :=
  count (.ready start) (rows code) ticks (.ready q) (tapeList (packed s)) (tapeList [])

private theorem count_step (start : Q) {t B ticks : ℕ} {q s q' s'}
    (h : StackStep code q s q' s') (hsize : (packed s).length+t+1 ≤ B)
    (hclock : (t+1)*(6*B+4) ≤ ticks)
    (ih : ∀ left, (packed s').length+t ≤ B → t*(6*B+4) ≤ left →
      physical code start left q' s' = stackPaths code t q' s') :
    physical code start ticks q s = stackPaths code t q' s' := by
  obtain ⟨d, hd, run⟩ := step_run code h
  have hg := step_size code h
  have hb : d ≤ 6*B+4 := by omega
  rw [Nat.succ_mul] at hclock
  have he : ticks - d + d = ticks := by omega
  have hr := run.count (.ready start) (ticks-d)
  rw [he] at hr
  exact hr.trans (ih _ (by omega) (by omega))

/-- All virtual leaves have been reached by the indicated physical clock.
This compares the actual integer path counts, with repeated targets counted
once per incoming branch slot. -/
theorem physical_eq (start : Q) (t : ℕ) (q : Q) (s : Stacks (Fin k)) (B ticks : ℕ)
    (stops : StopsWithin code t q s) (hsize : (packed s).length+t ≤ B)
    (hclock : t*(6*B+4) ≤ ticks) :
    physical code start ticks q s = stackPaths code t q s := by
  induction t generalizing q s ticks with
  | zero => exact stops.elim
  | succ t ih =>
    cases h : code q with
    | push i b r =>
      simp only [StopsWithin, h] at stops
      simp only [stackPaths, h]
      exact count_step code start (.push h) (by omega) hclock (fun _ => ih _ _ _ stops)
    | pop i f =>
      simp only [StopsWithin, h] at stops
      simp only [stackPaths, h]
      exact count_step code start (.pop h) (by omega) hclock (fun _ => ih _ _ _ stops)
    | goto r =>
      simp only [StopsWithin, h] at stops
      simp only [stackPaths, h]
      exact count_step code start (.goto h) (by omega) hclock (fun _ => ih _ _ _ stops)
    | choose low high =>
      simp only [StopsWithin, h] at stops
      rw [Nat.succ_mul] at hclock
      obtain ⟨ticks, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ticks ≠ 0)
      change count _ _ (ticks+1) _ _ _ = _
      rw [paths_step]
      simp only [rows, h, after, update_stay, stackPaths]
      exact congrArg₂ Nat.add (ih low s ticks stops.1 (by omega) (by omega))
        (ih high s ticks stops.2 (by omega) (by omega))
    | halt b =>
      rw [Nat.succ_mul] at hclock
      obtain ⟨ticks, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ticks ≠ 0)
      change count _ _ (ticks+1) _ _ _ = _
      rw [paths_step]
      simp only [rows, h, after, stackPaths]

end RAMTape.StackCompiler

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeCeilLog
section
/-!
# A finite stack control for the physical site address width

The source stack holds the input length in unary. A round consumes pairs
of marks, returning one mark per pair, including a final singleton. Every
round with at least two source marks prepends a fixed number of output
marks. The last round consumes zero or one source mark and returns.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.CeilLog

/-- Stack labels for the unary length, its rounded half, and accumulated address-width marks. -/
inductive Port where
  | src | tmp | out
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Control of the repeated ceiling-halving rounds, with a finite counter for the fixed output
marks per nontrivial round. -/
inductive Phase (B : ℕ) where
  | scan | second | firstHalf
  | pair | save | skip
  | emit (marks : Fin (B+1))
  | transfer | put | done
  deriving DecidableEq, Fintype

/-- Each nontrivial round emits the fixed `B` bits. The changing count is
stored in unary on the stacks. -/
def code (B : ℕ) : StackCode Port (Phase B)
  | .scan => .pop .src fun b ↦ b.elim .done (fun _ ↦ .second)
  | .second => .pop .src fun b ↦ b.elim .done (fun _ ↦ .firstHalf)
  | .firstHalf => .push .tmp true .pair
  | .pair => .pop .src fun b ↦ b.elim (.emit (Fin.last B)) (fun _ ↦ .save)
  | .save => .push .tmp true .skip
  | .skip => .pop .src fun b ↦ b.elim (.emit (Fin.last B)) (fun _ ↦ .pair)
  | .emit i => if h : i.val = 0 then .goto .transfer
    else .push .out true (.emit ⟨i.val - 1, by have := i.isLt; omega⟩)
  | .transfer => .pop .tmp fun b ↦ b.elim .scan (fun _ ↦ .put)
  | .put => .push .src true .transfer
  | .done => .halt true

/-- Place the supplied bit lists on the length, intermediate, and width-output stacks. -/
def store (src tmp out : List Bool) : Stacks Port
  | .src => src
  | .tmp => tmp
  | .out => out

private abbrev ones (n : ℕ) := List.replicate n true

private theorem update_store (x t o v : List Bool) (k : Port) :
    Function.update (store x t o) k v = match k with
      | .src => store v t o
      | .tmp => store x v o
      | .out => store x t v := by
  funext i
  cases k <;> cases i <;> simp [store]

local macro "stack_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_)
  <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
    Option.elim_some, Option.elim_none, update_store])

private theorem pairs_run (B n : ℕ) (t o : List Bool) :
    StackRuns (code B) (n + (n+1)/2 + 1) .pair (store (ones n) t o)
      (.emit (Fin.last B)) (store [] (ones ((n+1)/2) ++ t) o) := by
  induction n using Nat.twoStepInduction generalizing t with
  | zero => stack_step; exact .nil ..
  | one => stack_step; stack_step; stack_step; exact .nil ..
  | more n ih _ =>
    have hhalf : (n+2+1)/2 = (n+1)/2 + 1 := by omega
    rw [hhalf, show n+2+((n+1)/2+1)+1 = (n+(n+1)/2+1)+1+1+1 by omega]
    change StackRuns _ _ _ (store (true :: true :: ones n) t o) _ _
    stack_step
    stack_step
    stack_step
    simpa only [ones, List.replicate_succ', List.append_assoc, List.singleton_append] using
      ih (true :: t)

private theorem emit_run (B : ℕ) (k : ℕ) (hk : k ≤ B) (t o : List Bool) :
    StackRuns (code B) (k+1) (.emit ⟨k, by omega⟩) (store [] t o)
      .transfer (store [] t (ones k ++ o)) := by
  induction k generalizing o with
  | zero => exact .cons (.goto (by simp [code])) (.nil ..)
  | succ k ih =>
    have h : code B (.emit ⟨k+1, by omega⟩) = .push .out true (.emit ⟨k, by omega⟩) := by
      simp [code]
    refine .cons (.push h) ?_
    simpa only [ones, store, update_store, List.replicate_succ', List.append_assoc, List.singleton_append]
      using ih (by omega) (true :: o)

private theorem transfer_run (B k : ℕ) (x o : List Bool) :
    StackRuns (code B) (2*k+1) .transfer (store x (ones k) o) .scan (store (ones k ++ x) [] o) := by
  induction k generalizing x with
  | zero => stack_step; exact .nil ..
  | succ k ih =>
    simp only [Nat.mul_succ]
    change StackRuns _ _ _ (store x (true :: ones k) o) _ _
    stack_step
    stack_step
    simpa only [ones, List.replicate_succ', List.append_assoc, List.singleton_append] using ih (true :: x)

private theorem round_run (B n : ℕ) (o : List Bool) :
    let m := (n+2+1)/2
    StackRuns (code B) (n+2 + 3*m + B + 3) .scan (store (ones (n+2)) [] o)
      .scan (store (ones m) [] (ones B ++ o)) := by
  let m := (n+2+1)/2
  have hp := pairs_run B n [true] o
  have hstack : ones ((n+1)/2) ++ [true] = ones m := by
    rw [show m = (n+1)/2+1 by dsimp [m]; omega]
    exact List.replicate_succ'.symm
  rw [hstack] at hp
  have he := emit_run B B le_rfl (ones m) o
  have ht := transfer_run B m [] (ones B ++ o)
  rw [List.append_nil] at ht
  have h := (hp.trans he).trans ht
  change StackRuns _ (n+2+3*m+B+3) _ (store (true :: true :: ones n) [] o) _ _
  rw [show n+2+3*m+B+3 = ((n+(n+1)/2+1 + (B+1)) + (2*m+1))+1+1+1 by dsimp [m]; omega]
  stack_step
  stack_step
  stack_step
  exact h

/-- The output stack receives exactly the site's address width
`B * Nat.clog 2 n` in unary. The source and temporary stacks finish empty.
The exact instruction count is `cost B n`, bounded by `cost_le`. -/
theorem runs (B n : ℕ) (out : List Bool) :
    StackRuns (code B) (cost B n) .scan (store (List.replicate n true) [] out)
      .done (store [] [] (List.replicate (B * Nat.clog 2 n) true ++ out)) := by
  induction n using Nat.strong_induction_on generalizing out with
  | h n ih =>
    match n with
    | 0 =>
      simp only [cost_zero, Nat.clog_zero_right, Nat.mul_zero, List.replicate_zero, List.nil_append]
      stack_step
      exact .nil ..
    | 1 =>
      simp only [cost_one, Nat.clog_one_right, Nat.mul_zero, List.replicate_zero, List.nil_append]
      stack_step
      stack_step
      exact .nil ..
    | n + 2 =>
      let m := (n+2+1)/2
      have h := (round_run B n out).trans (ih m (by dsimp [m]; omega) (ones B ++ out))
      rw [cost_step B (by omega : 2 ≤ n+2), clog_step (by omega : 2 ≤ n+2), Nat.mul_succ,
        List.replicate_add (B * Nat.clog 2 m) B, List.append_assoc]
      exact h

end RAMTape.CeilLog

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMUniform
section
/-!
# A single burst instruction table at different word widths

The public parameters and the machine word width depend on the input length.
The instruction destinations, operand registers, and literal constants of a
fixed program do not. A table in the finite literal format can be instantiated
at every width. Increasing the width past the literal width preserves each
constant's natural value.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM.PrivateRAM

variable {p r k v w : ℕ}

/-- Resize just the immediate constants of an instruction. No opcode, register,
public-data location, jump target, or branch order is changed. -/
def Instr.resize (w : ℕ) : Instr v p r k → Instr w p r k
  | .constant dst value next => .constant dst (Fin.ofNat _ value.val) next
  | .publicWord dst i next => .publicWord dst i next
  | .stateWord dst next => .stateWord dst next
  | .copy dst src next => .copy dst src next
  | .binary op dst x y next => .binary op dst x y next
  | .loadPrivate dst a next => .loadPrivate dst a next
  | .storePrivate a src next => .storePrivate a src next
  | .jumpEq x y yes no => .jumpEq x y yes no
  | .jumpLt x y yes no => .jumpLt x y yes no
  | .choose yes no => .choose yes no
  | .readExternal dst a next => .readExternal dst a next
  | .writeExternal a src next => .writeExternal a src next
  | .returnState src => .returnState src
  | .accept => .accept
  | .reject => .reject

theorem resize_literal (hv : v ≤ w) (a : Word v) :
    (Fin.ofNat (2^w) a.val).val = a.val :=
  Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) hv))

/-- The finite, length-independent part of a call program. -/
structure Template (p r k : ℕ) where
  /-- Bit width in which the fixed instruction table stores its literal constants. -/
  literalWidth : ℕ
  /-- First instruction address of this table, shared by all word-width instantiations. -/
  entry : Fin p
  /-- Instruction stored at each bounded program counter, with constants encoded at the
  template's literal width. -/
  code : Fin p → Instr literalWidth p r k

/-- Resize the table's literal constants to the runtime word width and install the supplied
public operands. -/
def Template.instantiate (t : Template p r k) (w : ℕ) (pub : Fin k → Word w) : Machine w p r k where
  entry := t.entry
  code i := (t.code i).resize w
  publicData := pub

theorem Template.constant_value (t : Template p r k) (w : ℕ) (pub : Fin k → Word w)
    (i : Fin p) (dst : Fin r) (a : Word t.literalWidth) (next : Fin p)
    (h : t.code i = .constant dst a next) (hw : t.literalWidth ≤ w) :
    (t.instantiate w pub).code i = .constant dst
      ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) hw)⟩ next := by
  simp [instantiate, h, Instr.resize, Fin.ext_iff, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) hw))]

end BurstRAM.PrivateRAM

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PrimedStackRAMCode
section
/-!
# Straight-line word code for the preorder counter

Each operation emits one instruction of the finite burst machine. Guards jump to
the program's reject instruction. The same block may occupy any prescribed
sequence of program counters, so stack and counter operations can be inserted
between the loops which read nondeterministic grammar choices.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedStackRAM

open BurstRAM BurstRAM.PrivateRAM

variable {p r k w : ℕ}

/-- Operands of a straight-line instruction, with a two-bit literal format. -/
inductive Op (r k : ℕ) where
  | constant (dst : Fin r) (value : Word 2)
  | publicWord (dst : Fin r) (i : Fin k)
  | stateWord (dst : Fin r)
  | copy (dst src : Fin r)
  | binary (op : BinaryOp) (dst lhs rhs : Fin r)
  | read (dst addr : Fin r)
  | write (addr src : Fin r)
  | guardEq (lhs rhs : Fin r)
  | guardLt (lhs rhs : Fin r)

/-- Translate one line using the successor and rejecting program counters. -/
def Op.emit (next bad : Fin p) : Op r k → Instr 2 p r k
  | .constant dst v => .constant dst v next
  | .publicWord dst i => .publicWord dst i next
  | .stateWord dst => .stateWord dst next
  | .copy dst src => .copy dst src next
  | .binary op dst x y => .binary op dst x y next
  | .read dst a => .readExternal dst a next
  | .write a s => .writeExternal a s next
  | .guardEq x y => .jumpEq x y next bad
  | .guardLt x y => .jumpLt x y next bad

/-- Contents of the `r` private registers, each holding a width-`w` word. -/
abbrev Regs (w r : ℕ) := Fin r → Word w
/-- Continuation that takes the current register file and external memory and returns an
optional burst report. -/
abbrev Cont (w r : ℕ) := Regs w r → Memory w → Option (Report w)

/-- Register, external-memory and event semantics of one line. -/
def Op.effect (pub : Fin k → Word w) (state : Word w) (op : Op r k)
    (regs : Regs w r) (mem : Memory w) : Option (Event w × Regs w r × Memory w) :=
  match op with
  | .constant dst v => some (.tick, Function.update regs dst (Fin.ofNat _ v.val), mem)
  | .publicWord dst i => some (.tick, Function.update regs dst (pub i), mem)
  | .stateWord dst => some (.tick, Function.update regs dst state, mem)
  | .copy dst src => some (.tick, Function.update regs dst (regs src), mem)
  | .binary op dst x y => some (.tick, Function.update regs dst (op.eval (regs x) (regs y)), mem)
  | .read dst a =>
    let v := mem (regs a).val
    some (.read (regs a) v, Function.update regs dst v, mem)
  | .write a s => some (.write (regs a) (regs s), regs, writeMemory mem (regs a) (regs s))
  | .guardEq x y => if regs x = regs y then some (.tick, regs, mem) else none
  | .guardLt x y => if regs x < regs y then some (.tick, regs, mem) else none

/-- Execute one straight-line operation, pass the resulting registers and memory to the
continuation, and prepend its event to a successful report. -/
def Op.run (pub : Fin k → Word w) (state : Word w) (op : Op r k) (next : Cont w r) :
    Cont w r := fun regs mem ↦ (op.effect pub state regs mem).bind fun (e, rs, m) =>
      (next rs m).map (Report.prepend e)

/-- Execute the straight-line block in list order before invoking the continuation with its
final registers and memory. -/
def run (ops : List (Op r k)) (pub : Fin k → Word w) (state : Word w) (next : Cont w r) :
    Cont w r := ops.foldr (Op.run pub state) next

theorem run_append (a b : List (Op r k)) (pub : Fin k → Word w) (state : Word w) (next : Cont w r) :
    run (a ++ b) pub state next = run a pub state (run b pub state next) := by simp [run]

/-- Evaluate a whole block, retaining the post-state for a subsequent block. -/
def trace (pub : Fin k → Word w) (state : Word w) :
    List (Op r k) → Regs w r → Memory w → Option (List (Event w) × Regs w r × Memory w)
  | [], rs, m => some ([], rs, m)
  | op :: rest, rs, m => do
    let (e, rs, m) ← op.effect pub state rs m
    let (es, rs, m) ← trace pub state rest rs m
    return (e :: es, rs, m)

theorem run_eq_trace (ops : List (Op r k)) (pub : Fin k → Word w) (state : Word w)
    (next : Cont w r) (regs : Regs w r) (mem : Memory w) :
    run ops pub state next regs mem =
      (trace pub state ops regs mem).bind fun (es, rs, m) =>
        (next rs m).map fun t => ⟨es ++ t.events, t.result⟩ := by
  induction ops generalizing regs mem with
  | nil => simp [run, trace]
  | cons op ops ih =>
    change op.run pub state (run ops pub state next) regs mem = _
    cases he : op.effect pub state regs mem with
    | none => simp [Op.run, trace, he]
    | some a =>
      obtain ⟨e, rs, m⟩ := a
      cases ht : trace pub state ops rs m with
      | none => simp [Op.run, trace, he, ih rs m, ht]
      | some a =>
        obtain ⟨es, rs', m'⟩ := a
        cases hn : next rs' m' <;> simp [Op.run, trace, he, ih rs m, ht, hn, Report.prepend]

/-- Concatenation runs the two blocks with the actual intermediate registers and memory. -/
theorem trace_append (pub : Fin k → Word w) (state : Word w) (a b : List (Op r k))
    (regs : Regs w r) (mem : Memory w) :
    trace pub state (a ++ b) regs mem =
      (trace pub state a regs mem).bind fun (es, rs, m) =>
        (trace pub state b rs m).map fun (fs, rs', m') => (es ++ fs, rs', m') := by
  induction a generalizing regs mem with
  | nil => simp [trace]
  | cons op a ih =>
    cases he : op.effect pub state regs mem with
    | none => simp [trace, he]
    | some t =>
      obtain ⟨e, rs, m⟩ := t
      cases ht : trace pub state a rs m with
      | none => simp [trace, he, ih, ht]
      | some t =>
        obtain ⟨es, rs', m'⟩ := t
        cases hf : trace pub state b rs' m' <;> simp [trace, he, ih, ht, hf]

/-- Registers available to surrounding blocks when no line names them as its destination. -/
def Op.destination : Op r k → Option (Fin r)
  | .constant i _ | .publicWord i _ | .stateWord i | .copy i _
  | .binary _ i _ _ | .read i _ => some i
  | .write .. | .guardEq .. | .guardLt .. => none

theorem trace_preserves {pub : Fin k → Word w} {state : Word w} {ops : List (Op r k)}
    {regs rs : Regs w r} {mem m : Memory w} {es : List (Event w)} {i : Fin r}
    (hw : ∀ op ∈ ops, op.destination ≠ some i)
    (ht : trace pub state ops regs mem = some (es, rs, m)) : rs i = regs i := by
  induction ops generalizing regs mem es with
  | nil => simp [trace] at ht; rw [ht.2.1]
  | cons op ops ih =>
    cases he : op.effect pub state regs mem with
    | none => simp [trace, he] at ht
    | some t =>
      obtain ⟨e, r₁, m₁⟩ := t
      cases hs : trace pub state ops r₁ m₁ with
      | none => simp [trace, he, hs] at ht
      | some t =>
        obtain ⟨es', r₂, m₂⟩ := t
        simp [trace, he, hs] at ht
        obtain ⟨_, rfl, rfl⟩ := ht
        rw [ih (fun a ha => hw a (List.mem_cons_of_mem _ ha)) hs]
        have hd := hw op (List.mem_cons_self ..)
        cases op <;> simp [Op.effect, Op.destination] at he hd
        all_goals first
          | exact congrFun he.2.1.symm i
          | rw [← he.2.1]; exact Function.update_of_ne (Ne.symm hd) _ _
          | exact congrFun he.2.2.1.symm i

/-- Occurrence of a block inside a possibly larger, looping instruction table. -/
inductive Contains (M : Machine w p r k) (bad : Fin p) : Fin p → List (Op r k) → Fin p → Prop
  | nil (pc : Fin p) : Contains M bad pc [] pc
  | cons {pc next stop op ops}
      (head : M.code pc = (Op.emit next bad op).resize w)
      (tail : Contains M bad next ops stop) : Contains M bad pc (op :: ops) stop

private theorem execute_reject (M : Machine w p r k) (c : Config w p r) (mem : Memory w)
    (bits : List Bool) (f : ℕ) (hb : M.code c.pc = .reject) :
    execute M.program f c mem bits = none := by
  cases f <;> simp [execute, Machine.program, hb, Instr.run]

private theorem program_step (M : Machine w p r k) (c : Config w p r) :
    M.program.step c = (M.code c.pc).run M.publicData c := rfl

/-- Native execution consumes one instruction of fuel per line and agrees
with the block semantics on registers, external memory and every event. -/
theorem Contains.execute {M : Machine w p r k} {bad start stop : Fin p} {ops : List (Op r k)}
    (h : Contains M bad start ops stop) (hb : M.code bad = .reject)
    (state : Word w) (regs : Regs w r) (priv : Word w → Word w)
    (mem : Memory w) (bits : List Bool) (f : ℕ) :
    BurstRAM.execute M.program (f + ops.length) ⟨start, state, regs, priv⟩ mem bits =
      run ops M.publicData state
        (fun regs mem ↦ BurstRAM.execute M.program f ⟨stop, state, regs, priv⟩ mem bits) regs mem := by
  induction h generalizing regs mem with
  | nil => rfl
  | @cons pc next stop op ops hhead htail ih =>
    have hre : BurstRAM.execute M.program (f + ops.length) ⟨bad, state, regs, priv⟩ mem bits = none :=
      execute_reject _ _ _ _ _ hb
    cases op <;>
      simp only [List.length_cons, BurstRAM.execute, program_step, hhead,
        Op.emit, Instr.resize, Instr.run, Config.put, run, List.foldr_cons, Op.run, Op.effect, Option.bind_some]
    all_goals first | exact congrArg (fun z => Option.map _ z) (ih _ _) | split <;> simp_all [run]

/-- Compile a whole block into a fixed table with a return and a reject instruction. -/
def template (ops : List (Op r k)) (result : Fin r) : Template (ops.length + 2) r k where
  literalWidth := 2
  entry := ⟨0, by omega⟩
  code i := if hi : i.val < ops.length then
      (ops[i.val]).emit ⟨i.val + 1, by omega⟩ ⟨ops.length + 1, by omega⟩
    else if i.val = ops.length then .returnState result else .reject

private theorem contains_indexed (M : Machine w p r k) (bad : Fin p) (ops : List (Op r k))
    (pc : Fin (ops.length+1) → Fin p)
    (hc : ∀ i : Fin ops.length, M.code (pc i.castSucc) =
      (Op.emit (pc i.succ) bad ops[i.val]).resize w) :
    Contains M bad (pc 0) ops (pc (Fin.last ops.length)) := by
  induction ops with
  | nil => exact .nil _
  | cons o ops ih =>
    apply Contains.cons (next := pc (⟨0, by simp⟩ : Fin (o :: ops).length).succ) (hc ⟨0, by simp⟩)
    exact ih (fun i => pc i.succ) (fun i => hc i.succ)

/-- The compiler places the complete block before its two terminal instructions. -/
theorem template_contains (ops : List (Op r k)) (result : Fin r) (pub : Fin k → Word w) :
    Contains ((template ops result).instantiate w pub) ⟨ops.length + 1, by omega⟩
      ⟨0, by omega⟩ ops ⟨ops.length, by omega⟩ := by
  apply contains_indexed _ _ ops (fun i => ⟨i.val, by have := i.isLt; omega⟩)
  intro i
  simp [template, Template.instantiate, i.isLt]

/-- Start at the entry of the actual opcode table. Registers may be supplied
by a preceding part of the same call. A standalone call supplies all zeros. -/
theorem execute_template (ops : List (Op r k)) (result : Fin r) (pub : Fin k → Word w)
    (state : Word w) (regs : Regs w r) (priv : Word w → Word w) (mem : Memory w) :
    let M := (template ops result).instantiate w pub
    BurstRAM.execute M.program (1 + ops.length) ⟨M.entry, state, regs, priv⟩ mem [] =
      run ops pub state (fun rs _ => some ⟨[], some (rs result)⟩) regs mem := by
  let M := (template ops result).instantiate w pub
  have hb : M.code ⟨ops.length + 1, by omega⟩ = .reject := by
    simp [M, template, Template.instantiate, Instr.resize, show ¬ops.length+1 < ops.length by omega]
  have he := (template_contains ops result pub).execute hb state regs priv mem [] 1
  have hret : M.code ⟨ops.length, by omega⟩ = .returnState result := by
    simp [M, template, Template.instantiate, Instr.resize]
  change _ = run ops M.publicData state _ regs mem
  apply he.trans
  congr 1
  funext rs m
  change BurstRAM.execute M.program 1 ⟨_, state, rs, priv⟩ m [] = _
  simp [BurstRAM.execute, program_step, hret, Instr.run]

end PrimedStackRAM

end VPVNP
end Computability
end OAI
end
