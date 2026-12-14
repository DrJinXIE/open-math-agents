-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedTapeWindow
import OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedProgramLookupSpec

-- SOURCE OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedFrameStep
section
/-! # Correctness of a bounded tape-window computation

The lookup reads just the central symbol of each active tape. Its selected
action, the next guess bit and a three-column stencil determine the next row.
The projected configuration agrees with the actual signed machine at every
tick of the original clock.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedProgram

open SignedMachine

def Frame.lookup {n r : ℕ} (t : Table n) (f : Frame n r) (state : ℕ) : Option Rule :=
  t.program.table.find? fun row =>
    row.state == state && row.inputSymbol == f.cells none (Cell.center r) &&
    row.workSymbols == activeList t.tapes (fun j => f.cells (some j) (Cell.center r))

theorem active_heads {n r : ℕ} (t : Table n) (c : Config) (hc : c.work.length = t.tapes.val) :
    activeList t.tapes (fun j => (Frame.ofConfig (n := n) (r := r) c).cells (some j) (Cell.center r)) =
      c.work.map Tape.head := by
  apply List.ext_getElem
  · simp [activeList, hc]
  · intro j hj hk
    have h : j < c.work.length := by simpa using hk
    simp [activeList, Frame.ofConfig, List.getD, List.getElem?_eq_getElem h]

/-- Interpreting the selected action on the new row, including failure and
the forced zero bit for a deterministic tick. -/
def Frame.applyAction {n r : ℕ} (f : Frame n (r+1)) (bit : Bool) : Option Action → Frame n r
  | none => Frame.halted n r .zero
  | some (.halt o) => Frame.halted n r (if bit then .zero else o)
  | some (.step tr) => if bit then Frame.halted n r .zero else f.advance tr
  | some (.branch a b) => f.advance (if bit then b else a)

def Frame.tick {n r : ℕ} (t : Table n) (bit : Bool) (f : Frame n (r+1)) : Frame n r :=
  match f.control with
  | .inl o => Frame.halted _ _ (if bit then .zero else o)
  | .inr q => f.applyAction bit ((f.lookup t q).map Rule.action)

private theorem table_actionArity {n : ℕ} (t : Table n) (a : Action)
    (ha : ∃ row ∈ t.program.table, row.action = a) : ProgramCode.ActionArity t.tapes.val a := by
  obtain ⟨row, hr, rfl⟩ := ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  dsimp only [Row.rule]
  unfold Row.action
  split
  · trivial
  · split <;> simp [ProgramCode.ActionArity, Move.transition, activeList]

/-- The number of work tapes stays equal to the arity stored in the table. -/
def validState {n : ℕ} (t : Table n) : Output ⊕ Config → Prop :=
  Sum.elim (fun _ => True) (fun c => c.work.length = t.tapes.val)

private theorem advance_exists {n : ℕ} (t : Table n) {tr : Transition} {c : Config}
    (hc : c.work.length = t.tapes.val) (ht : tr.workMoves.length = t.tapes.val) :
    ∃ c', c.advance tr = some c' ∧ c'.work.length = t.tapes.val := by
  simp [Config.advance, hc, ht]

/-- A tick on finite windows agrees with one step of the original machine,
and the successor retains the tape arity invariant. -/
theorem Frame.tick_correct {n r : ℕ} (t : Table n) (bit : Bool) (u : Output ⊕ Config)
    (hu : validState t u) :
    (Frame.ofState (n := n) (r := r+1) u).tick t bit =
        Frame.ofState (tableauStep t.program.next bit u) ∧
      validState t (tableauStep t.program.next bit u) := by
  rcases u with o | c
  · exact ⟨rfl, trivial⟩
  change c.work.length = t.tapes.val at hu
  let pred (row : Rule) := row.state == c.state && row.inputSymbol == c.inputTape.head &&
    row.workSymbols == c.work.map Tape.head
  have he : (Frame.ofConfig (n := n) (r := r+1) c).lookup t c.state = t.program.table.find? pred := by
    simp [Frame.lookup, Frame.ofConfig, pred, ← active_heads (r := r+1) t c hu]
  change (Frame.ofConfig c).applyAction bit (((Frame.ofConfig c).lookup t c.state).map Rule.action) = _ ∧ _
  rw [he]
  simp only [tableauStep, Program.next]
  have hp : (fun row : Rule => row.state == c.state && row.inputSymbol == c.inputTape.head &&
      row.workSymbols == c.work.map Tape.head) = pred := rfl
  rw [hp]
  cases h : t.program.table.find? pred with
  | none => exact ⟨rfl, trivial⟩
  | some row =>
    have ha := table_actionArity t row.action ⟨row, List.mem_of_find?_eq_some h, rfl⟩
    cases hr : row.action with
    | halt o =>
      simp [hr, Frame.applyAction, Frame.ofState, validState]
    | step tr =>
      obtain ⟨c', hc', hn⟩ := advance_exists t hu (hr ▸ ha)
      cases bit <;> simp [hr, hc', Frame.applyAction, Frame.ofState, validState, hn,
        Frame.advance_eq hc']
    | branch a b =>
      rw [hr] at ha
      obtain ⟨ca, hca, hna⟩ := advance_exists t hu ha.1
      obtain ⟨cb, hcb, hnb⟩ := advance_exists t hu ha.2
      cases bit <;> simp [hr, hca, hcb, Frame.applyAction, Frame.ofState, validState,
        hna, hnb, Frame.advance_eq hca, Frame.advance_eq hcb]

end SignedProgram

end SpectralBooks
end LinearAlgebra
end OAI
end


-- SOURCE OAI.LinearAlgebra.SpectralBooks.SignedProgram.SignedFrameRun
section
/-! # Signed path counts from bounded computation rows

For each fixed bit string, projecting an actual machine run onto tape windows
commutes with every tick. Summing the final signed outputs after exactly the
universal clock length gives the prescribed integer coefficient.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SignedProgram

open SignedMachine

/-- Only states named by the program or a halting output are reachable. -/
def Frame.bounded {n r : ℕ} (f : Frame n r) : Prop := f.control.elim (fun _ => True) (· ≤ n)

theorem Frame.bounded_initial {n r : ℕ} (x : Fin n → Bool) : (Frame.initial (r := r) x).bounded :=
  Nat.zero_le _

theorem Frame.bounded_tick {n r : ℕ} (t : Table n) (bit : Bool) (f : Frame n (r+1)) :
    (f.tick t bit).bounded := by
  unfold Frame.tick
  split
  · trivial
  next q _ =>
    cases h : f.lookup t q with
    | none => trivial
    | some row =>
      have hr : row ∈ t.program.table := List.mem_of_find?_eq_some h
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
      dsimp only [Row.rule, Option.map_some]
      unfold Row.action
      split
      · trivial
      · split
        · cases bit <;> simp [Frame.applyAction, Frame.bounded, Frame.advance, Frame.halted,
            Move.transition]
          exact Nat.le_of_lt_succ (Fin.isLt _)
        · cases bit <;> simp [Frame.applyAction, Frame.bounded, Frame.advance, Move.transition] <;>
            exact Nat.le_of_lt_succ (Fin.isLt _)

/-- All `r` guesses are assigned in chronological order on the decreasing windows. -/
def Frame.run {n : ℕ} (t : Table n) :
    (r : ℕ) → (Fin r → Bool) → Frame n r → Frame n 0
  | 0, _, f => f
  | r+1, b, f => Frame.run t r (Fin.tail b) (f.tick t (b 0))

def Frame.output {n r : ℕ} (f : Frame n r) : Output := f.control.elim id fun _ => .zero

/-- Reading the final row gives precisely the output of the complete machine run. -/
theorem Frame.run_correct {n : ℕ} (t : Table n) (r : ℕ) (b : Fin r → Bool)
    (u : Output ⊕ Config) (hu : validState t u) :
    (Frame.run t r b (Frame.ofState u)).output = tableauOutput t.program.next r b u := by
  induction r generalizing u with
  | zero => cases u <;> rfl
  | succ r ih =>
    obtain ⟨hs,hv⟩ := Frame.tick_correct (r := r) t (b 0) u hu
    rw [Frame.run, hs, tableauOutput, ih _ _ hv]

/-- The sum over a parsed table's executions is the signed coefficient of the
actual witness polynomial at this input. -/
theorem sum_run_eq_signedWitness {n : ℕ} (t : Table n) (x : Fin n → Bool)
    (h : ProgramCode.decode (List.ofFn x) = some t.program) :
    (∑ b : Fin (n^100) → Bool,
      (Frame.run t (n^100) b (Frame.initial x)).output.value) = signedWitness x := by
  let u : Output ⊕ Config := .inr (t.program.initial (List.ofFn x))
  have hu : validState t u := by simp [u, validState, Program.initial, Table.program]
  have hit (b : Fin (n^100) → Bool) : (Frame.run t (n^100) b (Frame.initial x)).output =
      tableauOutput t.program.next (n^100) b u := by
    rw [Frame.initial_eq t.program x]
    exact Frame.run_correct t _ b u hu
  simp only [hit, sum_tableauOutput, u, Sum.elim_inr, signedWitness, h]
  rfl

end SignedProgram

end SpectralBooks
end LinearAlgebra
end OAI
end
