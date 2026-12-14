-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.LinearAlgebra.SpectralBooks.SignedMachine
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

-- SOURCE OAI.LinearAlgebra.SpectralBooks.MachinePadding
section
/-!
# Fixed-length guesses for the signed witness

The deterministic verifier reads a guess only when a step requests a fresh bit. At a valid
halt it accepts the signed output only if all unread guesses are zero. Thus each computation
path has a unique padded guess string, even when different paths reach the same configuration.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedMachine

variable {C : Type*}

/-- Execute the branch addressed by the guess string. Report zero on timeout, failure,
exhaustion of the guesses at a branch, or a nonzero unused suffix. -/
def paddedOutput (next : C → Outcome C) : ℕ → C → {g : ℕ} → (Fin g → Bool) → Output
  | 0, _, _, _ => .zero
  | fuel + 1, cfg, g, bits =>
    match next cfg with
    | .fail => .zero
    | .halt out => if bits = (fun _ ↦ false) then out else .zero
    | .step c => paddedOutput next fuel c bits
    | .branch a b =>
      match g, bits with
      | 0, _ => .zero
      | _ + 1, bs => paddedOutput next fuel (if bs 0 then b else a) (Fin.tail bs)

/-- Integer value of the deterministic verifier's signed output. -/
def paddedRun (next : C → Outcome C) (fuel : ℕ) (cfg : C) {g : ℕ} (bits : Fin g → Bool) : ℤ :=
  (paddedOutput next fuel cfg bits).value

private theorem sum_cons {g : ℕ} (f : (Fin (g + 1) → Bool) → ℤ) :
    ∑ bits, f bits =
      (∑ tail, f (Fin.cons false tail)) + ∑ tail, f (Fin.cons true tail) := by
  let e := Fin.consEquiv fun _ : Fin (g + 1) ↦ Bool
  rw [← e.sum_comp f, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

/-- Summing over all fixed-length guesses recovers the signed path sum. Any guess length
at least the clock bound gives the same sum. -/
theorem sum_paddedRun (next : C → Outcome C) (fuel : ℕ) (cfg : C) {g : ℕ}
    (h : fuel ≤ g) : ∑ bits : Fin g → Bool, paddedRun next fuel cfg bits = run next fuel cfg := by
  induction fuel generalizing g cfg with
  | zero => simp [run, paddedRun, paddedOutput, Output.value]
  | succ fuel ih =>
    cases g with
    | zero => omega
    | succ g =>
      cases e : next cfg with
      | fail => simp [run, paddedRun, paddedOutput, e, Output.value]
      | halt out =>
        have hz : Output.zero.value = 0 := rfl
        simp [run, paddedRun, paddedOutput, e, apply_ite Output.value, hz]
      | step c =>
        simpa [run, paddedRun, paddedOutput, e] using ih c (g := g + 1) (by omega)
      | branch a b =>
        rw [sum_cons]
        simpa [run, paddedRun, paddedOutput, e] using
          congrArg₂ (· + ·) (ih a (g := g) (by omega)) (ih b (g := g) (by omega))

/-- The signed count is the difference between two ordinary counts of padded guesses. -/
theorem run_eq_card_pos_sub_card_neg (next : C → Outcome C) (fuel : ℕ) (cfg : C)
    {g : ℕ} (h : fuel ≤ g) :
    run next fuel cfg =
      ((Finset.univ.filter fun bits : Fin g → Bool ↦ paddedOutput next fuel cfg bits = .pos).card : ℤ) -
      (Finset.univ.filter fun bits : Fin g → Bool ↦ paddedOutput next fuel cfg bits = .neg).card := by
  have score (o : Output) : o.value = (if o = .pos then 1 else 0) - (if o = .neg then 1 else 0) := by
    cases o <;> decide
  rw [← sum_paddedRun next fuel cfg h]
  simp_rw [paddedRun, score, Finset.sum_sub_distrib]
  simp

end SignedMachine

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.MachineLookup
section
/-!
# Counting work-symbol tests in the machine interpreter

The rule search compares a rule's state and input symbol before inspecting any work
tape. The count records one test for each comparison of a work head with a symbol.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedMachine

/-- Compare the requested symbols with the work heads, stopping at the first mismatch. -/
def matchWork : List Symbol → List Tape → Bool × ℕ
  | [], [] => (true, 0)
  | [], _ :: _ | _ :: _, [] => (false, 0)
  | s :: ss, t :: ts =>
    if s == t.head then
      let rest := matchWork ss ts
      (rest.1, rest.2 + 1)
    else (false, 1)

theorem matchWork_spec (ss : List Symbol) (ts : List Tape) :
    (matchWork ss ts).1 = (ss == ts.map Tape.head) ∧ (matchWork ss ts).2 ≤ ts.length := by
  induction ss generalizing ts with
  | nil => cases ts <;> exact ⟨rfl, Nat.zero_le _⟩
  | cons s ss ih =>
    cases ts with
    | nil => trivial
    | cons t ts =>
      have ⟨h₁, h₂⟩ := ih ts
      change (matchWork (s :: ss) (t :: ts)).1 = ((s == t.head) && (ss == ts.map Tape.head)) ∧ _
      cases e : s == t.head <;> simp [matchWork, e, h₁, h₂]

/-- Find the first applicable rule, counting the work-symbol tests actually performed. -/
def scanRules (cfg : Config) : List Rule → Option Rule × ℕ
  | [] => (none, 0)
  | r :: rs =>
    if r.state == cfg.state && r.inputSymbol == cfg.inputTape.head then
      let tested := matchWork r.workSymbols cfg.work
      if tested.1 then (some r, tested.2)
      else
        let rest := scanRules cfg rs
        (rest.1, tested.2 + rest.2)
    else scanRules cfg rs

/-- The profiled search selects the rule used by `Program.next`. Even malformed rules
with too many requested symbols perform at most one comparison per actual tape. -/
theorem scanRules_spec (cfg : Config) (rs : List Rule) :
    (scanRules cfg rs).1 = rs.find? (fun r ↦ r.state == cfg.state &&
      r.inputSymbol == cfg.inputTape.head && r.workSymbols == cfg.work.map Tape.head) ∧
    (scanRules cfg rs).2 ≤ rs.length * cfg.work.length := by
  induction rs with
  | nil => simp [scanRules]
  | cons r rs ih =>
    obtain ⟨hf, hc⟩ := ih
    have ⟨hm, ht⟩ := matchWork_spec r.workSymbols cfg.work
    cases e : (r.state == cfg.state && r.inputSymbol == cfg.inputTape.head)
    · simp [scanRules, e, hf, Nat.succ_mul]
      omega
    · cases w : (matchWork r.workSymbols cfg.work).1 <;>
        simp [scanRules, e, ← hm, w, hf, Nat.succ_mul] <;> omega

end SignedMachine

end SpectralBooks
end LinearAlgebra
end OAI
end
