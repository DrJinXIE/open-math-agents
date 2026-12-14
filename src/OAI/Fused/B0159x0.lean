-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0134
import OAI.Fused.B0074x0
import Mathlib.Tactic.DeriveFintype
import OAI.Fused.B0137
import OAI.Fused.B0080x4
import Mathlib.Data.List.FinRange
import OAI.Computability.VPVNP.RAMBitTranscript
import OAI.Fused.B0138
import OAI.Fused.B0104
import Mathlib.Tactic.Linarith
import OAI.Fused.B0007x4

-- SOURCE OAI.Computability.VPVNP.UniversalCountStack
section
/-!
# Deterministic enumeration of fixed-length Boolean witnesses

Section 8.1 queries an integer coefficient by counting all canonical witnesses.
Two little-endian counters hold the current witness and the number accepted.
The control invokes a verifier, adds its one-bit result to the count, and
increments the witness. Overflow of the witness counter ends the enumeration,
including the case of a zero-bit witness.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalCountStack

open RAMTape TapeWord RAMTape.UnaryWord

/-- The witness and total counters, temporary digit stack, verifier result flag, and auxiliary
ports used by the witness enumerator. -/
inductive Port (K : Type*) where
  | choice | total | scratch | flag | aux (k : K)
  deriving DecidableEq, Fintype

/-- Selects the binary counter holding the current witness or the number of witnesses accepted
so far. -/
inductive Register where
  | choice | total
  deriving DecidableEq

instance : Fintype Register := derive_fintype% _

/-- The stack port storing the selected witness or total counter. -/
def Register.port {K : Type*} : Register → Port K
  | .choice => .choice
  | .total => .total

/-- The local states for invoking the verifier, collecting its result, and propagating a carry
through either counter before restoring its digit order. -/
inductive Control (Q : Type*) where
  | verify (q : Q) | collect
  | scan (r : Register) (carry : Bool)
  | emit (r : Register) (digit carry : Bool)
  | restore (r : Register) (overflow : Bool)
  | put (r : Register) (overflow digit : Bool)
  deriving DecidableEq, Fintype

variable {K Q : Type*}

private def resume (entry : Q) : Register → Bool → Option (Control Q)
  | .total, _ => some (.scan .choice true)
  | .choice, false => some (.verify entry)
  | .choice, true => none

/-- The finite control and ports are independent of the width of either counter. -/
def enumerate (v : Routine (Port K) Q) : Routine (Port K) (Control Q) where
  entry := .verify v.entry
  code
    | .verify q => v.install Control.verify (some .collect) q
    | .collect => .pop .flag (fun b => some (.scan .total (b.getD false)))
    | .scan r c => .pop r.port (fun b => some (b.elim (.restore r c) (fun d => .emit r (d ^^ c) (d && c))))
    | .emit r d c => .push .scratch d (some (.scan r c))
    | .restore r c => .pop .scratch (fun b => b.elim (resume v.entry r c) (fun d => some (.put r c d)))
    | .put r c d => .push r.port d (some (.restore r c))

/-- Call boundary for the verifier. Its private work and its persistent input
are all located at `aux` ports. A normal return places one Boolean in `flag`. -/
def bank (aux : Stacks K) (choice total scratch flag : List Bool) : Stacks (Port K)
  | .choice => choice
  | .total => total
  | .scratch => scratch
  | .flag => flag
  | .aux k => aux k

private def scanBank (r : Register) (aux : Stacks K) (active other scratch : List Bool) :=
  match r with
  | .choice => bank aux active other scratch []
  | .total => bank aux other active scratch []

private theorem scanBank_active (r : Register) (aux : Stacks K) (a o s : List Bool) :
    scanBank r aux a o s r.port = a := by cases r <;> rfl

private theorem scanBank_scratch (r : Register) (aux : Stacks K) (a o s : List Bool) :
    scanBank r aux a o s .scratch = s := by cases r <;> rfl

variable [DecidableEq K]

private theorem active_update (r : Register) (aux : Stacks K) (a o s b : List Bool) :
    Function.update (scanBank r aux a o s) r.port b = scanBank r aux b o s := by
  funext i
  cases r <;> cases i <;> simp [Register.port, scanBank, bank]

private theorem scratch_update (r : Register) (aux : Stacks K) (a o s b : List Bool) :
    Function.update (scanBank r aux a o s) .scratch b = scanBank r aux a o b := by
  funext i
  cases r <;> cases i <;> simp [scanBank, bank]

local macro "counter_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_)
  <;> simp only [scanBank_active, scanBank_scratch, active_update, scratch_update,
    List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none])

variable (v : Routine (Port K) Q) (aux : Stacks K)

private theorem scan_run (r : Register) (carry : Bool) (active other scratch : List Bool) :
    StackRuns (enumerate v).standalone (2 * active.length + 1) (some (.scan r carry))
      (scanBank r aux active other scratch) (some (.restore r (incScan carry active).2))
      (scanBank r aux [] other ((incScan carry active).1.reverse ++ scratch)) := by
  induction active generalizing carry scratch with
  | nil => counter_step; exact .nil ..
  | cons b bs ih =>
    simp only [List.length_cons, Nat.mul_succ, incScan, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    counter_step
    counter_step
    exact ih (b && carry) ((b ^^ carry) :: scratch)

private theorem restore_run (r : Register) (carry : Bool) (active other scratch : List Bool) :
    StackRuns (enumerate v).standalone (2 * scratch.length + 1) (some (.restore r carry))
      (scanBank r aux active other scratch) (resume v.entry r carry)
      (scanBank r aux (scratch.reverse ++ active) other []) := by
  induction scratch generalizing active with
  | nil => counter_step; exact .nil ..
  | cons b bs ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc, List.singleton_append]
    counter_step
    counter_step
    exact ih (b :: active)

private theorem increment_run (r : Register) (carry : Bool) (active other : List Bool) :
    StackRuns (enumerate v).standalone (4 * active.length + 2) (some (.scan r carry))
      (scanBank r aux active other []) (resume v.entry r (incScan carry active).2)
      (scanBank r aux (incScan carry active).1 other []) := by
  have h := (scan_run v aux r carry active other []).trans
    (restore_run v aux r (incScan carry active).2 [] other ((incScan carry active).1.reverse ++ []))
  simp only [List.append_nil, List.length_reverse, List.reverse_reverse, incScan_length] at h
  convert h using 1
  omega

/-- The next call starts with the incremented counters. On the last witness
the normal return has exactly the same layout, with the witness reset to zero. -/
theorem iteration_run {v : Routine (Port K) Q} {aux : Stacks K} {work : ℕ}
    {choice total : List Bool} {ok : Bool}
    (hv : v.Runs work (bank aux choice total [] []) (bank aux choice total [] [ok])) :
    StackRuns (enumerate v).standalone (work + 4 * total.length + 4 * choice.length + 5)
      (some (enumerate v).entry) (bank aux choice total [] [])
      (if (incScan true choice).2 then none else some (enumerate v).entry)
      (bank aux (incScan true choice).1 (incScan ok total).1 [] []) := by
  have verified := hv.link (enumerate v) Control.verify (some .collect) (fun _ => rfl)
  have hf : Function.update (bank aux choice total [] [ok]) .flag [] = bank aux choice total [] [] := by
    funext i
    cases i <;> simp [bank]
  have pop : StackRuns (enumerate v).standalone 1 (some .collect) (bank aux choice total [] [ok])
      (some (.scan .total ok)) (bank aux choice total [] []) := by
    refine .cons (.pop rfl) ?_
    simp only [bank, List.head?_cons, List.tail_cons, hf, Option.getD_some]
    exact .nil ..
  have add := increment_run v aux .total ok total choice
  have next := increment_run v aux .choice true choice (incScan ok total).1
  have h := ((verified.trans pop).trans add).trans next
  have he : resume v.entry .choice (incScan true choice).2 =
      (if (incScan true choice).2 then none else some (enumerate v).entry) := by
    cases (incScan true choice).2 <;> rfl
  rw [he] at h
  convert h using 1 <;> first | rfl | omega

end UniversalCountStack

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.UniversalCountStackBounds
section
/-!
# Time and space for the witness enumerator

For a verifier using at most `B` steps per witness, the counter makes exactly
one call per binary word. The bound on the height of every stack is independent
of the number of calls. This follows by restarting the space estimate at each
call boundary, where the counters have their original widths and the auxiliary
stacks have their original contents.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalCountStack

open RAMTape TapeWord RAMTape.UnaryWord BurstRAM

variable {K Q : Type*} [DecidableEq K]

/-- Every stack in every intermediate configuration has length at most `cap`. -/
inductive SpaceRun (code : StackCode K Q) (cap : ℕ) : ℕ → Q → Stacks K → Q → Stacks K → Prop
  | nil (q : Q) (s : Stacks K) (hs : ∀ k, (s k).length ≤ cap) : SpaceRun code cap 0 q s q s
  | cons {q s q' s' n t u} (hs : ∀ k, (s k).length ≤ cap) :
      StackStep code q s q' s' → SpaceRun code cap n q' s' t u →
      SpaceRun code cap (n + 1) q s t u

theorem SpaceRun.runs {code : StackCode K Q} {cap n q s t u} (h : SpaceRun code cap n q s t u) :
    StackRuns code n q s t u := by
  induction h with
  | nil => exact .nil ..
  | cons _ step _ ih => exact .cons step ih

theorem SpaceRun.trans {code : StackCode K Q} {cap a b q s q' s' t u}
    (h : SpaceRun code cap a q s q' s') (g : SpaceRun code cap b q' s' t u) :
    SpaceRun code cap (a + b) q s t u := by
  induction h with
  | nil => simpa using g
  | cons hs step _ ih => simpa only [Nat.succ_add] using SpaceRun.cons hs step (ih g)

private theorem step_length {code : StackCode K Q} {q s q' s'}
    (h : StackStep code q s q' s') (k : K) : (s' k).length ≤ (s k).length + 1 := by
  cases h with
  | push =>
    rename_i j b _
    by_cases e : k = j <;> simp [e]
  | pop =>
    rename_i j f _
    by_cases e : k = j <;> simp [e]
    omega
  | goto => omega

theorem spaceRun_of_steps {code : StackCode K Q} {cap n q s t u}
    (h : StackRuns code n q s t u) (hs : ∀ k, (s k).length + n ≤ cap) : SpaceRun code cap n q s t u := by
  induction h with
  | nil => exact .nil _ _ (by simpa using hs)
  | cons step _ ih =>
    refine .cons (fun k => by have := hs k; omega) step (ih fun k => ?_)
    have := step_length step k
    have := hs k
    omega

/-- The low `w` bits in the same order as the finite Boolean witness. -/
def digits (w i : ℕ) : List Bool := wordBits (Fin.ofNat (2 ^ w) i)

@[simp] theorem length_digits (w i : ℕ) : (digits w i).length = w := length_wordBits _

@[simp] theorem value_digits (w i : ℕ) : value (digits w i) = i % (2 ^ w) := by
  rw [digits, value_wordBits, Fin.val_ofNat]

theorem digits_zero (w : ℕ) : digits w 0 = List.replicate w false :=
  eq_of_length_value (by simp) (by simp)

private theorem inc_digits (w i : ℕ) (b : Bool) (hi : i < 2^w) :
    (incScan b (digits w i)).1 = digits w (i + b.toNat) ∧
    ((incScan b (digits w i)).2 = true ↔ 2^w ≤ i + b.toNat) := by
  have h := incScan_value b (digits w i)
  rw [length_digits, value_digits, Nat.mod_eq_of_lt hi] at h
  have hlen := incScan_length b (digits w i)
  rw [length_digits] at hlen
  have hlt := value_lt (incScan b (digits w i)).1
  rw [hlen] at hlt
  constructor
  · apply eq_of_length_value (by simp [hlen])
    rw [value_digits, ← h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  · cases hc : (incScan b (digits w i)).2 <;> simp [hc] at h ⊢ <;> omega

/-- Applies the witness predicate to the low w bits of the given index in little-endian order. -/
def testAt {w : ℕ} (f : (Fin w → Bool) → Bool) (i : ℕ) : Bool :=
  f (RAMSerialization.wordBits w (Fin.ofNat (2 ^ w) i))

private def tally {w : ℕ} (f : (Fin w → Bool) → Bool) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, (testAt f j).toNat

private theorem tally_succ {w : ℕ} (f : (Fin w → Bool) → Bool) (i : ℕ) :
    tally f (i+1) = tally f i + (testAt f i).toNat := Finset.sum_range_succ ..

private theorem tally_le {w : ℕ} (f : (Fin w → Bool) → Bool) (i : ℕ) : tally f i ≤ i := by
  induction i with
  | zero => simp [tally]
  | succ i ih => rw [tally_succ]; cases testAt f i <;> simp <;> omega

private theorem tally_all {w : ℕ} (f : (Fin w → Bool) → Bool) :
    tally f (2^w) = ∑ bits, (f bits).toNat := by
  rw [tally, Finset.sum_range]
  have cast (i : Fin (2^w)) : Fin.ofNat (2^w) i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simp only [testAt, cast]
  exact (RAMSerialization.wordBits w).sum_comp (fun bits => (f bits).toNat)

variable {v : Routine (Port K) Q} {aux : Stacks K} {B A w : ℕ} {f : (Fin w → Bool) → Bool}

/-- A full run returns the numeric count in a `w + 1` bit register. The
control remains fixed across word lengths and verifier inputs. Each individual
stack stays within the stated space bound throughout the run. -/
theorem enumerate_runs (haux : ∀ k, (aux k).length ≤ A)
    (hv : ∀ (bits : Fin w → Bool) (count : List Bool), count.length = w + 1 →
      ∃ t ≤ B, v.Runs t (bank aux (List.ofFn bits) count [] [])
        (bank aux (List.ofFn bits) count [] [f bits])) :
    ∃ t ≤ 2 ^ w * (B + 8 * w + 9),
      SpaceRun (enumerate v).standalone (max A (w+1) + (B + 8*w + 9)) t
        (some (enumerate v).entry) (bank aux (digits w 0) (digits (w+1) 0) [] []) none
        (bank aux (digits w 0) (digits (w+1) (∑ bits, (f bits).toNat)) [] []) := by
  let bound := B + 8*w + 9
  let cap := max A (w+1) + bound
  let state (j : ℕ) := bank aux (digits w j) (digits (w+1) (tally f j)) [] []
  let pc (j : ℕ) := if j = 2^w then none else some (enumerate v).entry
  have hs (j : ℕ) (k : Port K) : (state j k).length ≤ max A (w+1) := by
    cases k with
    | aux k => exact (haux k).trans (le_max_left ..)
    | choice => simp [state, bank]
    | total => simp [state, bank]
    | scratch | flag => simp [state, bank]
  have loop (rem j : ℕ) (hr : j + rem = 2^w) :
      ∃ t ≤ rem * bound, SpaceRun (enumerate v).standalone cap t (pc j) (state j)
        none (state (2^w)) := by
    induction rem generalizing j with
    | zero =>
      simp only [Nat.add_zero] at hr
      subst j
      refine ⟨0, by simp, ?_⟩
      rw [show pc (2^w) = none by simp [pc]]
      exact .nil _ _ (fun k => (hs _ k).trans (Nat.le_add_right ..))
    | succ rem ih =>
      have hj : j < 2^w := by omega
      let bits := RAMSerialization.wordBits w (Fin.ofNat (2^w) j)
      obtain ⟨t, ht, verified⟩ := hv bits (digits (w+1) (tally f j)) (length_digits ..)
      have hfit : tally f j < 2^(w+1) := by
        have := tally_le f j
        rw [pow_succ]
        omega
      have hc := inc_digits w j true hj
      have ha := inc_digits (w+1) (tally f j) (testAt f j) hfit
      simp only [Bool.toNat_true] at hc
      have run := iteration_run verified
      have hb : List.ofFn bits = digits w j := rfl
      have he : f bits = testAt f j := rfl
      rw [hb, he, length_digits, length_digits, hc.1, ha.1, ← tally_succ] at run
      have hov : (incScan true (digits w j)).2 = true ↔ j+1 = 2^w := by
        rw [hc.2]
        omega
      simp only [hov] at run
      have step : StackRuns (enumerate v).standalone (t+4*(w+1)+4*w+5) (pc j) (state j)
          (pc (j+1)) (state (j+1)) := by simpa only [pc, ite_eq_right hj.ne, state] using run
      have hd : t+4*(w+1)+4*w+5 ≤ bound := by dsimp [bound]; omega
      have bounded := spaceRun_of_steps (cap := cap) step (fun k => Nat.add_le_add (hs j k) hd)
      obtain ⟨u, hu, rest⟩ := ih (j+1) (by omega)
      refine ⟨_, ?_, bounded.trans rest⟩
      exact (Nat.add_le_add hd hu).trans_eq ((Nat.add_comm ..).trans (Nat.succ_mul ..).symm)
  have h := loop (2^w) 0 (Nat.zero_add _)
  have hp : 0 < 2^w := pow_pos (by decide) _
  have hz : digits w (2^w) = digits w 0 := eq_of_length_value (by simp) (by simp)
  have t0 : tally f 0 = 0 := by simp [tally]
  simpa only [pc, ite_eq_right hp.ne, state, tally_all, hz, t0,
    bound, cap] using h

end UniversalCountStack

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SpaceRunMonotone
section
/-! # Enlarging a bound on the height of each machine stack -/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalCountStack

/-- Enlarge a uniform height bound on every configuration of the same machine run. -/
theorem SpaceRun.mono_cap {K Q : Type*} [DecidableEq K] {code : RAMTape.StackCode K Q}
    {a b t q s q' s'} (h : SpaceRun code a t q s q' s') (hab : a ≤ b) :
    SpaceRun code b t q s q' s' := by
  induction h with
  | nil q s hs => exact .nil q s fun k ↦ (hs k).trans hab
  | cons hs step _ ih => exact .cons (fun k ↦ (hs k).trans hab) step ih

end UniversalCountStack

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeMapWord
section
/-!
# Emitting the bits of a record word without consuming its register

The buffer for the pre-sort probe records is accumulated in reverse bit
order. A fixed pop/push control copies each word's bits onto this buffer and
restores the source using one scratch stack.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.WordCopy

variable {K : Type} (tmpPort outPort : K)
open Routine

/-- Copy a single popped bit to the accumulating record buffer and save it
temporarily for restoration. -/
private def saveBit (f : Bool → Bool) (b : Bool) :=
  (Routine.push outPort (f b)).followedBy (Routine.push tmpPort b)

private def save (f : Bool → Bool) (src : K) :=
  Routine.popLoop src (fun _ => true) (saveBit tmpPort outPort f false) (saveBit tmpPort outPort f true)

private def restore (src : K) :=
  Routine.popLoop tmpPort (fun _ => true) (Routine.push src false) (Routine.push src true)

/-- Copy the source word to the reverse buffer bit by bit through the given Boolean map, then
restore the source from scratch. -/
def mapWord (f : Bool → Bool) (src : K) : FiniteRoutine K :=
  .ofRoutine ((save tmpPort outPort f src).followedBy (restore tmpPort src))

variable [DecidableEq K] {src : K}

private def frame (src : K) (s : Stacks K) (x tmp buf : List Bool) : Stacks K :=
  fun j => if j = src then x else if j = tmpPort then tmp else if j = outPort then buf else s j

private theorem frame_eq (src : K) (s : Stacks K) :
    frame tmpPort outPort src s (s src) (s tmpPort) (s outPort) = s := by
  funext j
  simp only [frame]
  split_ifs <;> subst_vars <;> rfl

private theorem set_src (s : Stacks K) (x tmp buf x' : List Bool) :
    Function.update (frame tmpPort outPort src s x tmp buf) src x' = frame tmpPort outPort src s x' tmp buf := by
  funext j
  by_cases h : j=src <;> simp [frame, h]

private theorem set_tmp (h : src ≠ tmpPort) (s : Stacks K) (x tmp buf tmp' : List Bool) :
    Function.update (frame tmpPort outPort src s x tmp buf) tmpPort tmp' = frame tmpPort outPort src s x tmp' buf := by
  funext j
  by_cases h₁ : j=tmpPort <;> simp [frame, h₁, Ne.symm h]

private theorem set_buf (h : src ≠ outPort) (hd : tmpPort ≠ outPort) (s : Stacks K) (x tmp buf buf' : List Bool) :
    Function.update (frame tmpPort outPort src s x tmp buf) outPort buf' = frame tmpPort outPort src s x tmp buf' := by
  funext j
  by_cases h₁ : j=outPort <;> simp [frame, h₁, Ne.symm h, Ne.symm hd]

private theorem saveBit_runs (f : Bool → Bool) (h₁ : src ≠ tmpPort) (h₂ : src ≠ outPort) (h₃ : tmpPort ≠ outPort)
    (s : Stacks K) (x tmp buf : List Bool) (b : Bool) :
    (saveBit tmpPort outPort f b).Runs 2 (frame tmpPort outPort src s x tmp buf) (frame tmpPort outPort src s x (b::tmp) (f b::buf)) := by
  have hb := runs_push outPort (f b) (frame tmpPort outPort src s x tmp buf)
  have ht := runs_push tmpPort b (frame tmpPort outPort src s x tmp (f b::buf))
  simp only [set_buf _ _ h₂ h₃, set_tmp _ _ h₁, frame, Ne.symm h₁, Ne.symm h₂, Ne.symm h₃,
    ↓reduceIte] at hb ht
  exact hb.followedBy ht

private theorem save_runs (f : Bool → Bool) (h₁ : src ≠ tmpPort) (h₂ : src ≠ outPort) (h₃ : tmpPort ≠ outPort)
    (s : Stacks K) (x tmp buf : List Bool) :
    (save tmpPort outPort f src).Runs (3*x.length+1) (frame tmpPort outPort src s x tmp buf)
      (frame tmpPort outPort src s [] (x.reverse++tmp) ((x.map f).reverse++buf)) := by
  induction x generalizing tmp buf with
  | nil =>
    apply Runs.popLoop_empty
    simp [frame]
  | cons b xs ih =>
    have head : frame tmpPort outPort src s (b::xs) tmp buf src = b::xs := by simp [frame]
    have hbody := saveBit_runs tmpPort outPort f h₁ h₂ h₃ s xs tmp buf b
    have tail := ih (b::tmp) (f b::buf)
    have H := Runs.popLoop_continue src (fun _ => true) (saveBit tmpPort outPort f false) (saveBit tmpPort outPort f true) head rfl
      (by rw [set_src]; cases b <;> exact hbody) tail
    simpa [save, List.reverse_cons, List.append_assoc, Nat.mul_succ, Nat.add_comm, Nat.add_left_comm] using H

private theorem restore_runs (h₁ : src ≠ tmpPort) (s : Stacks K) (x tmp buf : List Bool) :
    (restore tmpPort src).Runs (2*tmp.length+1) (frame tmpPort outPort src s x tmp buf)
      (frame tmpPort outPort src s (tmp.reverse++x) [] buf) := by
  induction tmp generalizing x with
  | nil =>
    apply Runs.popLoop_empty
    simp [frame, Ne.symm h₁]
  | cons b tmp ih =>
    have head : frame tmpPort outPort src s x (b::tmp) buf tmpPort = b::tmp := by simp [frame, Ne.symm h₁]
    have hbody := runs_push src b (frame tmpPort outPort src s x tmp buf)
    rw [set_src] at hbody
    have H := Runs.popLoop_continue tmpPort (fun _ => true) (Routine.push src false)
      (Routine.push src true) head rfl (by
        rw [set_tmp _ _ h₁]
        cases b <;> simpa [frame] using hbody) (ih (b::x))
    simpa [restore, List.reverse_cons, List.append_assoc, Nat.mul_succ, Nat.add_comm, Nat.add_left_comm] using H

/-- Five primitive instructions per source bit and the two empty-stack tests. -/
theorem mapWord_run (f : Bool → Bool) (h₁ : src ≠ tmpPort) (h₂ : src ≠ outPort) (h₃ : tmpPort ≠ outPort) (s : Stacks K)
    (ht : s tmpPort = []) :
    (mapWord tmpPort outPort f src).Runs (5*(s src).length+2) s
      (Function.update s outPort (((s src).map f).reverse ++ s outPort)) := by
  let x := s src
  let b := s outPort
  have ha := save_runs tmpPort outPort f h₁ h₂ h₃ s x [] b
  have hr := restore_runs tmpPort outPort h₁ s [] x.reverse ((x.map f).reverse ++ b)
  simp only [List.append_nil, List.length_reverse, List.reverse_reverse] at ha hr
  have H := ha.followedBy hr
  have hi := frame_eq tmpPort outPort src s
  rw [ht] at hi
  have ho := set_buf tmpPort outPort (src := src) h₂ h₃ s x [] b ((x.map f).reverse ++ b)
  rw [hi] at ho
  rw [hi, ← ho] at H
  rw [show 3*x.length+1+(2*x.length+1) = 5*x.length+2 by omega] at H
  exact H

/-- Prepare a zero word from the preserved width template, using one empty
scratch stack. Every input bit contributes one output zero. -/
theorem zero_template (h₁ : src ≠ tmpPort) (h₂ : src ≠ outPort) (h₃ : tmpPort ≠ outPort)
    (s : Stacks K) (hs : s tmpPort = []) (ho : s outPort = []) :
    (mapWord tmpPort outPort (fun _ => false) src).Runs (5*(s src).length+2) s
      (Function.update s outPort (List.replicate (s src).length false)) := by
  simpa [ho, List.map_const'] using mapWord_run tmpPort outPort (fun _ => false) h₁ h₂ h₃ s hs

end RAMTape.WordCopy

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeRecordWord
section
/-!
# Record buffer word registers

The pre-sort probe records are accumulated in reverse bit order. Copying a
staged word into the buffer restores the source using one scratch stack.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.RecordBuffer

/-- The five staged word fields, temporary copy stack, reverse buffer, free-slot counter,
zeros, and output of the record emitter. -/
inductive Port
  | field (i : Fin 5)
  | temp | reverseBuffer | remaining | zeros | output
  deriving DecidableEq, Fintype

/-- Copy one staged word into the reverse record buffer, restoring the source word afterward. -/
def appendWord (src : Port) : FiniteRoutine Port :=
  WordCopy.mapWord .temp .reverseBuffer id src

theorem appendWord_run {src : Port} (h₁ : src ≠ .temp) (h₂ : src ≠ .reverseBuffer)
    (s : Stacks Port) (ht : s .temp = []) :
    (appendWord src).Runs (5*(s src).length+2) s
      (Function.update s .reverseBuffer ((s src).reverse ++ s .reverseBuffer)) := by
  simpa [appendWord] using WordCopy.mapWord_run .temp .reverseBuffer id h₁ h₂ (by decide) s ht

end RAMTape.RecordBuffer

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeRecordClose
section
/-!
# Completing the serialized pre-sort block

Each unused record slot contributes five all-zero words. The remaining-slot
counter controls padding independently of the values in the accumulated
records. The last pass reverses the whole buffer once to expose records and
their word bits in the order consumed by the first sorting layer.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.RecordBuffer

open Routine

private def zeros : ℕ → FiniteRoutine Port
  | 0 => .ret
  | k+1 => (appendWord .zeros).followedBy (zeros k)

/-- Append one zero record for each unary mark left after probe emission. -/
def pad : FiniteRoutine Port := .ofRoutine
  (popLoop Port.remaining (fun _ => true) (halt false) (zeros 5).body)

/-- Pop the completed reverse buffer onto the output stack. -/
def reverse : FiniteRoutine Port := .ofRoutine
  (popLoop Port.reverseBuffer (fun _ => true) (push Port.output false) (push Port.output true))

/-- Pad every unused slot with a zero record, then reverse the buffer to obtain the sorting
input in record order. -/
def close : FiniteRoutine Port := pad.followedBy reverse

private def cells (s : Stacks Port) (remaining : ℕ) (buf out : List Bool) : Stacks Port
  | .remaining => List.replicate remaining true
  | .reverseBuffer => buf
  | .output => out
  | j => s j

private theorem set_remaining (s : Stacks Port) (k k' : ℕ) (buf out : List Bool) :
    Function.update (cells s k buf out) .remaining (List.replicate k' true) = cells s k' buf out := by
  funext i; cases i <;> simp [cells]

private theorem set_buffer (s : Stacks Port) (k : ℕ) (buf out b : List Bool) :
    Function.update (cells s k buf out) .reverseBuffer b = cells s k b out := by
  funext i; cases i <;> simp [cells]

private theorem set_output (s : Stacks Port) (k : ℕ) (buf out o : List Bool) :
    Function.update (cells s k buf out) .output o = cells s k buf o := by
  funext i; cases i <;> simp [cells]

private theorem zeros_run (s : Stacks Port) {w : ℕ} (ht : s .temp = []) (hz : s .zeros = List.replicate w false)
    (t k : ℕ) (buf out : List Bool) :
    (zeros t).Runs (t*(5*w+2)+1) (cells s k buf out)
      (cells s k (List.replicate (t*w) false ++ buf) out) := by
  induction t generalizing buf with
  | zero => simpa [zeros, FiniteRoutine.ret, FiniteRoutine.Runs, FiniteRoutine.ofRoutine] using runs_ret (cells s k buf out)
  | succ t ih =>
    have h := appendWord_run (src := .zeros) (by decide) (by decide) (cells s k buf out) ht
    change (appendWord .zeros).Runs (5*(s .zeros).length+2) _ (Function.update _ _ ((s .zeros).reverse ++ buf)) at h
    rw [hz, List.reverse_replicate, List.length_replicate, set_buffer] at h
    have H := h.followedBy (ih (List.replicate w false ++ buf))
    rw [show 5*w+2+(t*(5*w+2)+1) = (t+1)*(5*w+2)+1 by ring] at H
    simpa only [zeros, Nat.succ_mul, List.replicate_add, List.append_assoc] using H

private theorem pad_run (s : Stacks Port) {w : ℕ} (ht : s .temp = []) (hz : s .zeros = List.replicate w false)
    (k : ℕ) (buf out : List Bool) :
    pad.Runs (k*(25*w+12)+1) (cells s k buf out)
      (cells s 0 (List.replicate (k*(5*w)) false ++ buf) out) := by
  induction k generalizing buf with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add, List.replicate_zero, List.nil_append]
    exact Runs.popLoop_empty Port.remaining (fun _ => true) (halt false) (zeros 5).body (s := cells s 0 buf out) rfl
  | succ k ih =>
    have head : cells s (k+1) buf out .remaining = true :: List.replicate k true := List.replicate_succ
    have hb := zeros_run s ht hz 5 k buf out
    have H := Runs.popLoop_true_continue Port.remaining (fun _ => true) (halt false) (zeros 5).body head rfl
      (by rw [set_remaining]; exact hb) (ih (List.replicate (5*w) false ++ buf))
    rw [show 1+(5*(5*w+2)+1)+(k*(25*w+12)+1) = (k+1)*(25*w+12)+1 by ring] at H
    simpa only [pad, FiniteRoutine.ofRoutine, Nat.succ_mul, List.replicate_add, List.append_assoc] using H

private theorem reverse_run (s : Stacks Port) (k : ℕ) (buf out : List Bool) :
    reverse.Runs (2*buf.length+1) (cells s k buf out) (cells s k [] (buf.reverse++out)) := by
  induction buf generalizing out with
  | nil => exact Runs.popLoop_empty Port.reverseBuffer (fun _ => true) (push Port.output false) (push Port.output true) (s := cells s k [] out) rfl
  | cons b xs ih =>
    have head : cells s k (b::xs) out .reverseBuffer = b::xs := rfl
    have hb := runs_push Port.output b (cells s k xs out)
    change (push Port.output b).Runs 1 _ (Function.update _ .output (b::out)) at hb
    rw [set_output] at hb
    have H := Runs.popLoop_continue Port.reverseBuffer (fun _ => true) (push Port.output false) (push Port.output true)
      head rfl (by rw [set_buffer]; cases b <;> exact hb) (ih (b::out))
    rw [show 1+1+(2*xs.length+1) = 2*(xs.length+1)+1 by omega] at H
    simpa only [reverse, FiniteRoutine.ofRoutine, FiniteRoutine.Runs, List.length_cons, List.reverse_cons,
      List.append_assoc, List.singleton_append] using H

/-- Closing adds the exact prescribed suffix of zero bits. It clears the
slot counter and reverse buffer, and preserves the five field registers,
the zero template, and the empty scratch stack. -/
theorem close_run (s : Stacks Port) (w k : ℕ) (buf : List Bool) (ht : s .temp = [])
    (hz : s .zeros = List.replicate w false) (hk : s .remaining = List.replicate k true)
    (hb : s .reverseBuffer = buf.reverse) (ho : s .output = []) :
    close.Runs (k*(25*w+12)+1 + (2*(buf.length+k*(5*w))+1)) s
      (Function.update (Function.update (Function.update s .remaining []) .reverseBuffer [])
        .output (buf ++ List.replicate (k*(5*w)) false)) := by
  have h₁ := pad_run s ht hz k buf.reverse []
  have h₂ := reverse_run s 0 (List.replicate (k*(5*w)) false ++ buf.reverse) []
  have h := h₁.followedBy h₂
  have hi : cells s k buf.reverse [] = s := by funext j; cases j <;> simp [cells, hk, hb, ho]
  have hout (x : List Bool) : cells s 0 [] x =
      Function.update (Function.update (Function.update s .remaining []) .reverseBuffer []) .output x := by
    funext j; cases j <;> simp [cells]
  rw [hi, hout] at h
  simpa only [close, List.length_append, List.length_replicate, List.length_reverse, List.reverse_append,
    List.reverse_replicate, List.reverse_reverse, List.append_nil, Nat.add_comm (k*(5*w))] using h


open RAMSerialization

/-- The same byte sequence emitted by consecutive `appendRecord` calls. -/
def serialized {w : ℕ} (hw : 2 ≤ w) (records : List (Option (WordRecord w))) : List Bool :=
  records.flatMap (fun r => List.ofFn ((recordFormat hw).encode r))

theorem block_serialized {w H : ℕ} (hw : 2 ≤ w) (block : Fin (4*H) → Option (WordRecord w)) :
    List.ofFn ((blockFormat H hw).encode block) = serialized hw (List.ofFn block) := by
  let bits := (blockFormat H hw).encode block
  have cast : 4*H*5*w = (4*H)*(5*w) := Nat.mul_assoc _ _ _
  rw [List.ofFn_congr cast ((blockFormat H hw).encode block), List.ofFn_mul]
  rw [serialized, List.flatMap_def, List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have h := congrFun (blockEncode_slice H hw block i) j
  change bits ⟨i.val*(5*w)+j.val, _⟩ = _
  apply Eq.trans _ h
  apply congrArg bits
  apply Fin.ext
  change i.val*(5*w)+j.val = i.val*5*w+j.val
  ring

private theorem padding_serialized {w : ℕ} (hw : 2 ≤ w) (k : ℕ) :
    serialized hw (List.replicate k none) = List.replicate (k*(5*w)) false := by
  induction k with
  | zero => simp [serialized]
  | succ k ih =>
    rw [List.replicate_succ, serialized, List.flatMap_cons, recordFormat_empty, List.ofFn_const,
      ← serialized, ih, ← List.replicate_add]
    apply congrArg (fun a => List.replicate a false)
    ring

/-- When the existing records followed by the vacant slots describe a
complete block, the output is its canonical sorting-exchange encoding. -/
theorem close_block {w H : ℕ} (hw : 2 ≤ w) (k : ℕ) (s : Stacks Port)
    (records : List (Option (WordRecord w))) (block : Fin (4*H) → Option (WordRecord w))
    (hblock : List.ofFn block = records ++ List.replicate k none)
    (ht : s .temp = []) (hz : s .zeros = List.replicate w false) (hk : s .remaining = List.replicate k true)
    (hb : s .reverseBuffer = (serialized hw records).reverse) (ho : s .output = []) :
    close.Runs (k*(25*w+12)+1 + (2*(4*H*5*w)+1)) s
      (Function.update (Function.update (Function.update s .remaining []) .reverseBuffer [])
        .output (List.ofFn ((blockFormat H hw).encode block))) := by
  have he : List.ofFn ((blockFormat H hw).encode block) =
      serialized hw records ++ List.replicate (k*(5*w)) false := by
    rw [block_serialized, hblock, serialized, List.flatMap_append, ← serialized, ← serialized,
      padding_serialized]
  have hlen := congrArg List.length he
  simp only [List.length_ofFn, List.length_append, List.length_replicate] at hlen
  rw [he, hlen]
  exact close_run s w k (serialized hw records) ht hz hk hb ho

end RAMTape.RecordBuffer

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeRecords
section
/-!
# Fixed control for emitting a whole five-word RAM probe record

The call interpreter stages the tag, address, value, call start and probe
ordinal in five word stacks. Each emission takes one free slot, copies all
five words in order, and restores the caller's registers. The empty and
malformed remaining-slot counters reject without continuing.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.RecordBuffer

open BurstRAM RAMSerialization

private def putFields : List (Fin 5) → FiniteRoutine Port
  | [] => .ret
  | j :: js => (appendWord (.field j)).followedBy (putFields js)

private def words (s : Stacks Port) (js : List (Fin 5)) : List Bool := js.flatMap (fun j => s (.field j))

private theorem putFields_run (js : List (Fin 5)) (s : Stacks Port) (w : ℕ)
    (ht : s .temp = []) (hf : ∀ j ∈ js, (s (.field j)).length = w) :
    (putFields js).Runs (js.length*(5*w+2)+1) s
      (Function.update s .reverseBuffer ((words s js).reverse ++ s .reverseBuffer)) := by
  induction js generalizing s with
  | nil => simpa [putFields, FiniteRoutine.ret, words, FiniteRoutine.Runs, FiniteRoutine.ofRoutine] using Routine.runs_ret s
  | cons j js ih =>
    let mid := Function.update s .reverseBuffer ((s (.field j)).reverse ++ s .reverseBuffer)
    have h₁ : (appendWord (.field j)).Runs (5*w+2) s mid := by
      simpa only [mid, hf j (List.mem_cons_self ..)] using
        appendWord_run (src := .field j) (by simp) (by simp) s ht
    have h₂ := ih mid (by simpa [mid] using ht) (fun i hi => by
      simpa [mid] using hf i (List.mem_cons_of_mem _ hi))
    have he : words mid js = words s js := by simp [words, mid]
    have hh := h₁.followedBy h₂
    rw [he] at hh
    rw [show 5*w+2+(js.length*(5*w+2)+1) = (js.length+1)*(5*w+2)+1 by ring] at hh
    simpa only [putFields, mid, Function.update_self, Function.update_idem, words, List.flatMap_cons,
      List.reverse_append, List.append_assoc, List.length_cons] using hh

/-- The one-record callback. The tag selects initialization, read or write
and all fields already occupy the paper's fixed word width. -/
def appendRecord : FiniteRoutine Port := .ofRoutine
  (Routine.popCase Port.remaining (Routine.halt false) (Routine.halt false)
    (putFields (List.finRange 5)).body)

/-- Bank after record emission, with the new free-slot tally and the reversed record encoding
prepended to the buffer. -/
def emitted (s : Stacks Port) (left encoded : List Bool) : Stacks Port :=
  Function.update (Function.update s .remaining left) .reverseBuffer (encoded.reverse ++ s .reverseBuffer)

/-- Staging canonical record words in the five registers produces precisely
the bits of the paper's physical slot, with no fresh choices. -/
theorem appendRecord_run {w : ℕ} (hw : 2 ≤ w) (record : Option (WordRecord w))
    (s : Stacks Port) (left : List Bool) (hleft : s .remaining = true::left)
    (ht : s .temp = []) (hf : ∀ j, s (.field j) = BurstRAM.wordBits ((recordFormat hw).words record j)) :
    appendRecord.Runs (25*w+12) s
      (emitted s left (List.ofFn ((recordFormat hw).encode record))) := by
  let next := Function.update s Port.remaining left
  have hwords (j : Fin 5) : next (.field j) = BurstRAM.wordBits ((recordFormat hw).words record j) := by
    simpa [next] using hf j
  have h := putFields_run (List.finRange 5) next w (by simpa [next] using ht)
    (fun j _ => by rw [hwords, length_wordBits])
  have he : words next (List.finRange 5) = List.ofFn ((recordFormat hw).encode record) := by
    rw [SuccessorFields.raw_eq_flatten_words, Format.encode, Equiv.symm_apply_apply]
    unfold words
    rw [List.flatMap_def, List.ofFn_eq_map]
    simp only [hwords]
  rw [he] at h
  have hr := Routine.runs_popCase_true Port.remaining (Routine.halt false) (Routine.halt false)
    (putFields (List.finRange 5)).body hleft h
  rw [List.length_finRange, show 5*(5*w+2)+1+1=25*w+12 by ring] at hr
  simpa only [appendRecord, FiniteRoutine.ofRoutine, FiniteRoutine.Runs, emitted, next,
    Function.update_of_ne (by decide : Port.reverseBuffer ≠ Port.remaining)] using hr

end RAMTape.RecordBuffer

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeRecordBuffer
section
/-!
# Relating the emitted tape records to the site's initial sorting array

One invocation of the record callback extends the accumulated prefix by the
canonical bits of the staged record. Closing an admitted prefix adds just the
vacant physical slots. Its decoded wire array is the `localRecords` input to
the distributed validator, including the initialization record at sites with
no calls.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.RecordBuffer

open BurstRAM RAMMemory RAMSerialization

variable {w H : ℕ}

/-- Between emissions all output bits are on the reverse buffer, and every
free slot is represented by one true mark. -/
structure Holds (hw : 2 ≤ w) (H : ℕ) (records : List (WordRecord w)) (s : Stacks Port) : Prop where
  fit : records.length ≤ 4*H
  scratch : s .temp = []
  zeros : s .zeros = List.replicate w false
  remaining : s .remaining = List.replicate (4*H-records.length) true
  buffer : s .reverseBuffer = (serialized hw (records.map some)).reverse
  output : s .output = []

/-- Constructing a single probe or initialization record does not change
the caller's five word registers. It extends the physical array once. -/
theorem Holds.emit {hw : 2 ≤ w} {records : List (WordRecord w)} {s : Stacks Port}
    (h : Holds hw H records s) (hfree : records.length < 4*H) (r : WordRecord w)
    (hf : ∀ j, s (.field j) = BurstRAM.wordBits ((recordFormat hw).words (some r) j)) :
    let left := List.replicate (4*H-(records.length+1)) true
    let t := emitted s left (List.ofFn ((recordFormat hw).encode (some r)))
    appendRecord.Runs (25*w+12) s t ∧ Holds hw H (records++[r]) t := by
  dsimp only
  have hlen : 4*H-records.length = 4*H-(records.length+1)+1 := by omega
  refine ⟨appendRecord_run hw (some r) s _ (by rw [h.remaining, hlen, List.replicate_succ]) h.scratch hf,
    ⟨by simp; omega, by simpa [emitted] using h.scratch, by simpa [emitted] using h.zeros, ?_, ?_,
      by simpa [emitted] using h.output⟩⟩
  · simp [emitted]
  · simp [emitted, h.buffer, serialized, List.reverse_append]

/-- The remaining indices return the unique empty slot. -/
def slots (H : ℕ) (records : List (WordRecord w)) : Fin (4*H) → Option (WordRecord w) :=
  fun i => records[i.val]?

theorem slots_list (H : ℕ) (records : List (WordRecord w)) (hfit : records.length ≤ 4*H) :
    List.ofFn (slots H records) = records.map some ++ List.replicate (4*H-records.length) none := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < 4*H
  · rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using hj), List.getElem_ofFn]
    change some (records[j]?) = _
    by_cases h : j < records.length
    · rw [List.getElem?_append_left (by simpa using h), List.getElem?_map, List.getElem?_eq_getElem h]
      rfl
    · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt h), List.length_map,
        List.getElem?_eq_none (Nat.le_of_not_gt h)]
      simp [show j-records.length < 4*H-records.length by omega]
  · have hl : (records.map some ++ List.replicate (4*H-records.length) (none : Option (WordRecord w))).length
        = 4*H := by simp only [List.length_append, List.length_map, List.length_replicate]; omega
    rw [List.getElem?_eq_none (by simp only [List.length_ofFn]; omega),
      List.getElem?_eq_none (by rw [hl]; omega)]

theorem Holds.close {hw : 2 ≤ w} {records : List (WordRecord w)} {s : Stacks Port}
    (h : Holds hw H records s) :
    RecordBuffer.close.Runs ((4*H-records.length)*(25*w+12)+1+(2*(4*H*5*w)+1)) s
      (Function.update (Function.update (Function.update s .remaining []) .reverseBuffer []) .output
        (List.ofFn ((blockFormat H hw).encode (slots H records)))) :=
  close_block hw _ s _ _ (slots_list H records h.fit) h.scratch h.zeros h.remaining h.buffer h.output

/-- Widening the emitted slots, in order, recovers the complete typed input
to the actual Batcher sorting replay. -/
theorem slots_eq_localRecords {e v start : ℕ} (header : ℕ → Word w) (rs : List (Report w))
    (records : List (WordRecord w))
    (hrecs : records.map WordRecord.record = initRecord header v :: probeRecords start rs)
    (i : Fin (2^(2+e))) :
    ((slots (2^e) records (recordPosition e i)).map WordRecord.record) =
      (localRecords header e v start rs i).record := by
  let a := records.map WordRecord.record
  have hj : (recordPosition e i).val = i.val := rfl
  simp only [slots, hj, ← List.getElem?_map, hrecs, localRecords, siteRecordBlock]
  let occupied := initRecord header v :: probeRecords start rs
  change occupied[i.val]? = ((occupied.map some ++ List.replicate _ none)[i.val]?).getD none
  by_cases h : i.val < occupied.length
  · rw [List.getElem?_append_left (by simpa using h), List.getElem?_map, List.getElem?_eq_getElem h]
    rfl
  · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt h), List.length_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h)]
    simp

end RAMTape.RecordBuffer

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeWordShift
section
/-!
# Fixed-stack programs for variable word shifts

The decrement loop processes at most the width of the data word, including
when the shift amount represents an exponentially larger natural number.
Reversing the data before and after the loop implements a left shift. Both
variants leave a little-endian word and empty all their scratch stacks.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.Shift

open RAMTape BurstRAM

/-- The entry port depends on the operation, so a left shift can first reverse
its input onto the data stack. -/
def input (left : Bool) (amount data : List Bool) : Stacks Reg :=
  if left then store amount [] data [] [] else store amount data [] [] []

/-- Returned stack layout for a variable shift. Left shifts place the final word on the
temporary port, and right shifts place it on the output port. -/
def output (left : Bool) (bits : List Bool) : Stacks Reg :=
  if left then store [] [] bits [] [] else store [] [] [] bits []

local macro "shift_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_)
  <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
    Option.elim_some, Option.elim_none, update_store])

/-- The data prefix is dropped one bit at a time. The padding is limited by
the number of bits actually removed. -/
private theorem loop_run (left : Bool) (a d o : List Bool) :
    ∃ k ≤ (d.length + 1) * (5 * (a.length + 1) + 12) + 4 * d.length + 3,
      StackRuns (code left) k .loop (store a d [] o []) .finish
        (store [] [] [] (d.drop (value a) ++ (List.replicate (min (value a) d.length) false ++ o)) []) := by
  induction d generalizing a o with
  | nil =>
    refine ⟨(a.length + 1) + 1, by simp; omega, ?_⟩
    shift_step
    simpa using discard_run left a [] [] o []
  | cons b d ih =>
    obtain ⟨kb, hkb, run⟩ := borrow_run left b a d [] o
    by_cases hz : value a = 0
    · simp only [hz, ↓reduceIte] at run
      have hr := reverseData_run left [] (b :: d) [] o []
      have ht := restoreData_run left [] [] (b :: d).reverse o []
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at hr ht
      let m := 2 * (b :: d).length + 1
      have hcopy : StackRuns (code left) ((m + m) + 1) (.zero b) (store [] d [] o [])
          .finish (store [] [] [] ((b :: d) ++ o) []) := by
        shift_step
        exact hr.trans ht
      refine ⟨(kb + ((m + m) + 1)) + 1, ?_, ?_⟩
      · simp only [m, List.length_cons]
        rw [Nat.succ_mul (d.length + 1)]
        omega
      · simp only [hz, Nat.zero_min, List.replicate_zero, List.nil_append, List.drop_zero]
        shift_step
        exact run.trans hcopy
    · simp only [hz, ↓reduceIte] at run
      obtain ⟨a', hlen, hval, hrun⟩ := run
      obtain ⟨kt, hkt, htail⟩ := ih a' (false :: o)
      rw [hlen] at hkt
      have hc : StackRuns (code left) (kt + 1) .consume (store a' d [] o []) .finish
          (store [] [] [] (d.drop (value a') ++
            (List.replicate (min (value a') d.length) false ++ false :: o)) []) := by
        shift_step
        exact htail
      refine ⟨(kb + (kt + 1)) + 1, ?_, ?_⟩
      · simp only [List.length_cons]
        rw [Nat.succ_mul (d.length + 1)]
        omega
      · have he : value a = value a' + 1 := by omega
        simp only [he, List.drop_succ_cons, List.length_cons, Nat.succ_min_succ,
          List.replicate_succ', List.append_assoc, List.singleton_append]
        shift_step
        exact hrun.trans hc

private theorem start_run (left : Bool) (a x : List Bool) :
    ∃ k ≤ 2 * x.length + 2, StackRuns (code left) k .start (input left a x) .loop
      (store a (if left then x.reverse else x) [] [] []) := by
  cases left with
  | false =>
    exact ⟨1, by omega, .cons (.goto rfl) (.nil ..)⟩
  | true =>
    refine ⟨(2 * x.length + 1) + 1, by omega, .cons (.goto rfl) ?_⟩
    simpa [input] using prepare_run true a [] x [] []

private theorem finish_run (left : Bool) (y : List Bool) :
    ∃ k ≤ 2 * y.length + 2, StackRuns (code left) k .finish (store [] [] [] y []) .done
      (output left (if left then y.reverse else y)) := by
  cases left with
  | false =>
    exact ⟨1, by omega, .cons (.goto rfl) (.nil ..)⟩
  | true =>
    refine ⟨(2 * y.length + 1) + 1, by omega, .cons (.goto rfl) ?_⟩
    simpa [output] using reverseOut_run true [] [] [] y []

/-- Both variable-shift opcodes have a width-independent control and five
stacks. The instruction bound is quadratic in the width, for every amount. -/
theorem shift_run {w : ℕ} (left : Bool) (x y : Word w) :
    ∃ k ≤ 40 * (w + 1) ^ 2, StackRuns (code left) k .start (input left (wordBits y) (wordBits x))
      .done (output left (wordBits ((if left then PrivateRAM.BinaryOp.shiftLeft else
        PrivateRAM.BinaryOp.shiftRight).eval x y))) := by
  let z := if left then (wordBits x).reverse else wordBits x
  let u := z.drop y.val ++ List.replicate (min y.val z.length) false
  have hz : z.length = w := by cases left <;> simp [z]
  have hu : u.length = w := by
    simp only [u, List.length_append, List.length_drop, List.length_replicate, hz]
    omega
  obtain ⟨ka, ha, hstart⟩ := start_run left (wordBits y) (wordBits x)
  obtain ⟨kb, hb, hcore⟩ := loop_run left (wordBits y) z []
  obtain ⟨kc, hc, hend⟩ := finish_run left u
  rw [length_wordBits] at ha
  rw [hz, length_wordBits] at hb
  rw [hu] at hc
  refine ⟨ka + kb + kc, by nlinarith, ?_⟩
  have core : StackRuns (code left) kb .loop (store (wordBits y) z [] [] []) .finish
      (store [] [] [] u []) := by simpa only [value_wordBits, List.append_nil, u] using hcore
  rw [← result_wordBits]
  simpa only [result, value_wordBits] using (hstart.trans core).trans hend

end TapeWord.Shift

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeWordISA
section
/-!
# Finite stack routines for every binary word instruction

Every routine uses two distinct operand ports and an explicit result port.
Other local stacks start empty. At a successful return every local stack
contains at most one word's worth of bits, so the caller can reclaim all
scratch space in linear time. The port embeddings leave four of sixteen
workspace slots available for operand staging.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord

open RAMTape BurstRAM BurstRAM.PrivateRAM

/-- Place the two operand bit strings on their ports and initialize scratch
ports to empty stacks. -/
def operandStacks {K : Type*} [DecidableEq K] (lhs rhs : K) (x y : List Bool) : Stacks K :=
  fun i => if i = lhs then x else if i = rhs then y else []

/-- The finite control table of a binary word routine and its call contract. -/
structure Kernel (op : BinaryOp) where
  /-- Finite type of local bit stacks used by the selected binary word kernel. -/
  K : Type
  /-- Finite control states of the binary word kernel, fixed independently of the operand
  width. -/
  Q : Type
  [decK : DecidableEq K]
  [finK : Fintype K]
  [decQ : DecidableEq Q]
  [finQ : Fintype Q]
  /-- Inject each kernel stack into one of the twelve reserved arithmetic stack positions. -/
  index : K → Fin 12
  index_injective : Function.Injective index
  /-- Local stack initially holding the first operand's little-endian bits. -/
  lhs : K
  /-- Distinct local stack initially holding the second operand's little-endian bits. -/
  rhs : K
  /-- Stack containing the fixed-width opcode result at an accepting return. -/
  out : K
  lhs_ne_rhs : lhs ≠ rhs
  /-- Initial control state for invoking the kernel on its two operand stacks. -/
  entry : Q
  /-- Bit-stack instructions implementing the selected binary operation at every word width. -/
  code : StackCode K Q
  run : ∀ {w : ℕ} (x y : Word w), ∃ (steps : ℕ) (exit : Q) (final : Stacks K),
    steps ≤ 40 * (w + 1)^2 ∧
    StackRuns code steps entry (operandStacks lhs rhs (wordBits x) (wordBits y)) exit final ∧
    code exit = .halt true ∧ final out = wordBits (op.eval x y) ∧ ∀ i, (final i).length ≤ w

attribute [instance] Kernel.decK Kernel.finK Kernel.decQ Kernel.finQ

/-- A successful subroutine halt serves as the caller's return boundary. -/
def Kernel.accepts {op : BinaryOp} (k : Kernel op) (q : k.Q) : Bool :=
  match k.code q with
  | .halt true => true
  | _ => false

theorem Kernel.accepts_iff {op : BinaryOp} (k : Kernel op) (q : k.Q) :
    k.accepts q = true ↔ k.code q = .halt true := by
  cases h : k.code q with
  | halt b => cases b <;> simp [Kernel.accepts, h]
  | push | pop | goto | choose => simp [Kernel.accepts, h]

private def scanIndex : ScanPort → Fin 12
  | .left => 0
  | .right => 1
  | .tmp => 2
  | .out => 3

private def scanKernel (op : ScanOp) : Kernel op.opcode where
  K := ScanPort
  Q := ScanState
  index := scanIndex
  index_injective := by intro i j h; cases i <;> cases j <;> simp_all [scanIndex]
  lhs := .left
  rhs := .right
  out := .out
  lhs_ne_rhs := by decide
  entry := .left false
  code := scanCode op.step
  run := by
    intro w x y
    refine ⟨5 * w + 2, .done (scan op.step false (wordBits x) (wordBits y)).2,
      scanStacks [] [] [] (wordBits (op.opcode.eval x y)), ?_, ?_, rfl, rfl, ?_⟩
    · ring_nf; omega
    · convert op.word_run x y using 1
      funext i; cases i <;> rfl
    · intro i; cases i <;> simp [scanStacks]

private def mulIndex : Mul.Reg → Fin 12
  | .multiplicand => 0
  | .multiplier => 1
  | .accumulator => 2
  | .shifted => 3
  | .sum => 4

private def mulKernel : Kernel .mul where
  K := Mul.Reg
  Q := Mul.State
  index := mulIndex
  index_injective := by intro i j h; cases i <;> cases j <;> simp_all [mulIndex]
  lhs := .multiplicand
  rhs := .multiplier
  out := .accumulator
  lhs_ne_rhs := by decide
  entry := .init
  code := Mul.code
  run := by
    intro w x y
    refine ⟨8 * w ^ 2 + 9 * w + 4, .done,
      Mul.store [] [] (wordBits (BinaryOp.mul.eval x y)) [] [], ?_, ?_, rfl, rfl, ?_⟩
    · ring_nf; omega
    · convert Mul.multiply_word_run x y using 1
      funext i; cases i <;> rfl
    · intro i; cases i <;> simp [Mul.store]

private def divisionIndex : DivisionStack.Port → Fin 12
  | .input => 0
  | .feed => 1
  | .divisor => 2
  | .remainder => 3
  | .quotient => 4
  | .saved => 5
  | .original => 6
  | .difference => 7

private def divisionKernel (quot : Bool) : Kernel (if quot then .div else .mod) where
  K := DivisionStack.Port
  Q := DivisionStack.State
  index := divisionIndex
  index_injective := by intro i j h; cases i <;> cases j <;> simp_all [divisionIndex]
  lhs := .input
  rhs := .divisor
  out := if quot then .quotient else .remainder
  lhs_ne_rhs := by decide
  entry := .reverseInput
  code := DivisionStack.code
  run := by
    intro w x y
    let final : DivisionStack.Data := ⟨[], [], wordBits y, wordBits (BinaryOp.mod.eval x y),
      wordBits (BinaryOp.div.eval x y), [], [], []⟩
    refine ⟨DivisionStack.ticks (wordBits x) (wordBits y), .done, final.stacks,
      ?_, ?_, rfl, ?_, ?_⟩
    · have h := DivisionStack.ticks_le (x := wordBits x) (d := wordBits y) (by simp)
      rw [length_wordBits] at h
      omega
    · convert DivisionStack.divideWordRun x y using 1
      funext i; cases i <;> rfl
    · cases quot <;> rfl
    · intro i; cases i <;> simp [final, DivisionStack.Data.stacks]

private def shiftIndex : Shift.Reg → Fin 12
  | .amount => 0
  | .data => 1
  | .temp => 2
  | .output => 3
  | .scratch => 4

private def shiftKernel (left : Bool) : Kernel (if left then .shiftLeft else .shiftRight) where
  K := Shift.Reg
  Q := Shift.State
  index := shiftIndex
  index_injective := by intro i j h; cases i <;> cases j <;> simp_all [shiftIndex]
  lhs := if left then .temp else .data
  rhs := .amount
  out := if left then .temp else .output
  lhs_ne_rhs := by cases left <;> decide
  entry := .start
  code := Shift.code left
  run := by
    intro w x y
    obtain ⟨steps, bound, run⟩ := Shift.shift_run left x y
    refine ⟨steps, .done, Shift.output left (wordBits ((if left then BinaryOp.shiftLeft else
      BinaryOp.shiftRight).eval x y)), bound, ?_, rfl, ?_, ?_⟩
    · convert run using 1
      funext i
      cases left <;> cases i <;> rfl
    · cases left <;> rfl
    · intro i
      cases left <;> cases i <;> simp [Shift.output, Shift.store]

/-- Select the fixed finite bit-stack implementation of a word RAM opcode. -/
def wordKernel : (op : BinaryOp) → Kernel op
  | .add => scanKernel .add
  | .sub => scanKernel .sub
  | .bitAnd => scanKernel .bitAnd
  | .bitOr => scanKernel .bitOr
  | .bitXor => scanKernel .bitXor
  | .mul => mulKernel
  | .div => divisionKernel true
  | .mod => divisionKernel false
  | .shiftLeft => shiftKernel true
  | .shiftRight => shiftKernel false

theorem wordKernel_entry (op : BinaryOp) :
    (wordKernel op).accepts (wordKernel op).entry = false := by cases op <;> rfl

theorem wordKernel_entry_continues (op : BinaryOp) :
    ((wordKernel op).code (wordKernel op).entry).returns = false := by cases op <;> rfl

end TapeWord

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeWordISAStage
section
/-!
# Register-level execution of the binary word instructions

The dispatcher stages both operands in separate stacks before executing the
arithmetic kernel. This supports every alias among the two input registers and
the destination. The result is written back, and the finite bank of temporary
stacks is cleared before the instruction returns.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open TapeWord BurstRAM PrivateRAM

variable {r k w : ℕ} {op : BinaryOp}

/-- Map a local arithmetic stack to its reserved work port in the simulated instruction
machine. -/
def kernelPort (routine : Kernel op) (i : routine.K) : Port r k :=
  .work ((routine.index i).castLE (by decide))

private theorem kernelPort_inj (routine : Kernel op) :
    Function.Injective (kernelPort (r := r) (k := k) routine) := by
  intro i j h
  apply routine.index_injective
  exact Fin.ext (congrArg (Fin.val : Fin 16 → ℕ) (Port.work.inj h))

private theorem kernel_safe (routine : Kernel op) (i : routine.K) :
    copySafe (kernelPort (r := r) (k := k) routine i) := by
  have h := (routine.index i).isLt
  constructor <;> intro he <;> apply Port.work.inj at he <;>
    apply congrArg Fin.val at he <;> change (routine.index i).val = _ at he <;> omega

private theorem reg_safe (i : Fin r) : copySafe (Port.reg i : Port r k) := by simp [copySafe]

/-- Execute the binary opcode's fixed stack program on the designated arithmetic work ports. -/
def arithmeticKernel (op : BinaryOp) : FiniteRoutine (Port r k) :=
  let routine := wordKernel op
  .ofStackCode routine.code (kernelPort routine) routine.entry routine.accepts

/-- All sixteen scratch ports cleared before control returns from the simulated instruction. -/
def workPorts (r k : ℕ) : List (Port r k) := List.ofFn (Port.work : Fin 16 → Port r k)

/-- A finite routine whose entry and control depend only on the opcode and
three register indices. Word width affects only the stack contents. -/
def binary (op : BinaryOp) (dst lhs rhs : Fin r) : FiniteRoutine (Port r k) :=
  let routine := wordKernel op
  let stageL := loadOperand (.reg lhs) (kernelPort routine routine.lhs)
  let stageR := loadOperand (.reg rhs) (kernelPort routine routine.rhs)
  let result := loadOperand (kernelPort routine routine.out) (.reg dst)
  ((((stageL.followedBy stageR).followedBy (arithmeticKernel op)).followedBy result).followedBy
    (clearList (workPorts r k)))

private theorem install_operands (routine : Kernel op) (s : Stacks (Port r k)) (x y : List Bool)
    (h : ∀ i, s (.work i) = []) :
    installStacks (kernelPort routine) s (operandStacks routine.lhs routine.rhs x y) =
      Function.update (Function.update s (kernelPort routine routine.lhs) x)
        (kernelPort routine routine.rhs) y := by
  let p : routine.K → Port r k := kernelPort routine
  have hi : Function.Injective p := kernelPort_inj routine
  change installStacks p s _ = Function.update (Function.update s (p routine.lhs) x) (p routine.rhs) y
  funext j
  by_cases hm : ∃ i, p i = j
  · obtain ⟨i, rfl⟩ := hm
    rw [installStacks_at hi]
    have hpi : s (p i) = [] := h _
    by_cases he : i = routine.lhs
    · subst i
      simp [operandStacks, Function.update_of_ne (hi.ne routine.lhs_ne_rhs)]
    · by_cases hf : i = routine.rhs
      · subst i
        simp [operandStacks, he]
      · simp [operandStacks, he, hf, Function.update_of_ne (hi.ne he), Function.update_of_ne (hi.ne hf), hpi]
  · have hl : j ≠ p routine.lhs := fun he => hm ⟨_, he.symm⟩
    have hr : j ≠ p routine.rhs := fun he => hm ⟨_, he.symm⟩
    rw [installStacks_outside _ _ (not_exists.mp hm), Function.update_of_ne hr, Function.update_of_ne hl]

private theorem clear_result (routine : Kernel op) (final : Stacks routine.K)
    (s : Stacks (Port r k)) (hwork : ∀ i, s (.work i) = []) (dst : Fin r) (value : List Bool) :
    cleared (workPorts r k) (Function.update (installStacks (kernelPort routine) s final) (.reg dst) value) =
      Function.update s (.reg dst) value := by
  funext j
  by_cases hm : j ∈ workPorts r k
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
    simp [cleared, hm, hwork]
  · simp only [cleared, hm, ↓reduceIte]
    by_cases he : j = .reg dst
    · subst j
      simp
    · rw [Function.update_of_ne he, Function.update_of_ne he]
      exact installStacks_outside _ _ fun i eq => hm (List.mem_ofFn.mpr ⟨_, eq⟩)

/-- Every binary opcode restores the architectural bank with exactly its
destination register updated. The bound covers staging, arithmetic, writeback
and cleanup of all sixteen work stacks, even for division by zero. -/
theorem binary_runs (op : BinaryOp) (dst lhs rhs : Fin r) (pub : Fin k → Word w)
    (persistent : Word w) (reg : Fin r → Word w) (log : WriteLog w) :
    ∃ t ≤ 100 * (w + 1)^2, (binary op dst lhs rhs).Runs t (bank pub persistent reg log)
      (bank pub persistent (Function.update reg dst (op.eval (reg lhs) (reg rhs))) log) := by
  let routine := wordKernel op
  let p : routine.K → Port r k := kernelPort routine
  have hi : Function.Injective p := kernelPort_inj routine
  have safe : ∀ i, copySafe (p i) := kernel_safe routine
  let s := bank pub persistent reg log
  let a := reg lhs
  let b := reg rhs
  let s₁ := Function.update s (p routine.lhs) (wordBits a)
  let s₂ := Function.update s₁ (p routine.rhs) (wordBits b)
  have h1 : (loadOperand (.reg lhs) (p routine.lhs)).Runs (7*w+3) s s₁ := by
    simpa [s, s₁, p, kernelPort, bank, a] using loadOperand_runs (src := .reg lhs) (dst := p routine.lhs)
      (by simp [p, kernelPort]) (reg_safe _) (safe _) s rfl rfl
  have h₁ : p routine.rhs ≠ p routine.lhs := hi.ne routine.lhs_ne_rhs.symm
  have s14 : s₁ (.work 14) = [] := Function.update_of_ne (safe _).1.symm ..
  have s15 : s₁ (.work 15) = [] := Function.update_of_ne (safe _).2.symm ..
  have h2 : (loadOperand (.reg rhs) (p routine.rhs)).Runs (7*w+3) s₁ s₂ := by
    have hs : s₁ (.reg rhs) = wordBits b := Function.update_of_ne (by simp [p, kernelPort]) ..
    have hd : s₁ (p routine.rhs) = [] := Function.update_of_ne h₁ ..
    simpa only [hs, hd, List.length_nil, Nat.zero_add, length_wordBits] using
      loadOperand_runs (src := .reg rhs) (dst := p routine.rhs) (by simp [p, kernelPort])
        (reg_safe _) (safe _) s₁ s14 s15
  obtain ⟨n, q, final, hn, run, hexit, hout, hbound⟩ := routine.run a b
  let s₃ := installStacks p s final
  have h3 : (arithmeticKernel op).Runs n s₂ s₃ := by
    have hr := FiniteRoutine.runs_ofStackCode hi (normal := routine.accepts) (wordKernel_entry op)
      ((routine.accepts_iff _).mpr hexit) (fun u hu => by rw [(routine.accepts_iff _).mp hu]; rfl) s run
    rw [install_operands routine s _ _ (fun _ => rfl)] at hr
    exact hr
  have hread : s₃ (p routine.out) = wordBits (op.eval a b) :=
    (installStacks_at hi s final _).trans hout
  have hdst : s₃ (.reg dst) = wordBits (reg dst) :=
    installStacks_outside _ _ (by simp [p, kernelPort])
  have h14 : s₃ (.work 14) = [] := installStacks_outside _ _ (fun i => (safe i).1)
  have h15 : s₃ (.work 15) = [] := installStacks_outside _ _ (fun i => (safe i).2)
  let s₄ := Function.update s₃ (.reg dst) (wordBits (op.eval a b))
  have h4 : (loadOperand (p routine.out) (.reg dst)).Runs (8*w+3) s₃ s₄ := by
    have hr := loadOperand_runs (src := p routine.out) (dst := .reg dst) (by simp [p, kernelPort])
      (safe _) (reg_safe _) s₃ h14 h15
    rw [hread, hdst, length_wordBits, length_wordBits] at hr
    convert hr using 1
    omega
  have hspace (j : Port r k) (hj : j ∈ workPorts r k) : (s₄ j).length ≤ w := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
    change ((Function.update s₃ (.reg dst) _) (.work i)).length ≤ w
    rw [Function.update_of_ne (by simp)]
    by_cases hm : ∃ u, p u = .work i
    · obtain ⟨u, he⟩ := hm
      rw [← he, show s₃ (p u) = final u from installStacks_at hi ..]
      exact hbound u
    · rw [show s₃ (.work i) = s (.work i) from installStacks_outside _ _ (not_exists.mp hm)]
      exact Nat.zero_le _
  obtain ⟨m, hm, h5⟩ := clearList_runs (workPorts r k) s₄ w hspace
  have htarget : cleared (workPorts r k) s₄ =
      bank pub persistent (Function.update reg dst (op.eval a b)) log :=
    (clear_result routine final s (fun _ => rfl) dst _).trans (bank_updateReg ..)
  rw [htarget] at h5
  have result := (((h1.followedBy h2).followedBy h3).followedBy h4).followedBy h5
  refine ⟨_, ?_, result⟩
  simp only [workPorts, List.length_ofFn] at hm
  ring_nf at hn ⊢
  omega

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end
