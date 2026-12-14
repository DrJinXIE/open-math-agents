-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.BinPacking.CookLevin.ConfigIndex
import OAI.Computability.VPVNP.BooleanTranscript
import OAI.Fused.B0073
import OAI.Fused.B0007x2

-- SOURCE OAI.Computability.VPVNP.VerifierMachineCook
section
/-!
# Boolean circuits for the gate-transcript verifier

The Cook–Levin compiler uses numbered wires and the AND/OR/NOT basis.
Translate its output to the AND/NOT basis of the VNP transcript construction,
with a bound of four gates per original gate and arbitrary input pinning.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CookCircuit

open BinPackingGames.Foundations.Complexity

variable {σ : Type*}

/-- The translated program and the current translation of each source wire. -/
private structure Builder (σ : Type*) where
  size : ℕ
  program : BooleanTranscript.Program σ size
  wire : ℕ → Ref Bool σ size

private def Builder.read (b : Builder σ) (x : σ → Bool) (i : ℕ) : Bool :=
  (b.wire i).read id x (b.program.run x)

private theorem read_ref (b : Builder σ) (x : σ → Bool) (i : ℕ) :
    (b.wire i).read id x (b.program.run x) = b.read x i := rfl

private def weaken {n : ℕ} : Ref Bool σ n → Ref Bool σ (n + 1)
  | .const v => .const v
  | .var i => .var i
  | .gate i => .gate i.castSucc

private theorem read_weaken {n : ℕ} (r : Ref Bool σ n) (x : σ → Bool)
    (v : Fin n → Bool) (w : Bool) :
    (weaken r).read id x (Fin.snoc v w) = r.read id x v := by
  cases r <;> simp [weaken, Ref.read]

/-- Write one translated gate at the specified source-wire address. -/
private def emit (b : Builder σ) (i : ℕ) (g : BooleanTranscript.Gate σ b.size) :
    Builder σ where
  size := b.size + 1
  program := b.program.snoc g
  wire := Function.update (fun j => weaken (b.wire j)) i (.gate (Fin.last b.size))

private theorem emit_read_self (b : Builder σ) (i : ℕ) (g : BooleanTranscript.Gate σ b.size)
    (x : σ → Bool) : (emit b i g).read x i = g.eval x (b.program.run x) := by
  simp [emit, Builder.read, Ref.read, BooleanTranscript.Program.run]

private theorem emit_read_other (b : Builder σ) (i j : ℕ) (h : j ≠ i)
    (g : BooleanTranscript.Gate σ b.size) (x : σ → Bool) :
    (emit b i g).read x j = b.read x j := by
  simp [emit, Builder.read, Function.update_of_ne h, BooleanTranscript.Program.run, read_weaken]

/-- Temporary wires of the De Morgan expansion lie above every live source wire. -/
private def next (b : Builder σ) (i : ℕ) : CookLevin.Gate → Builder σ
  | .const v => { b with wire := Function.update b.wire i (.const v) }
  | .not a => emit b i (.not (b.wire a))
  | .and a c => emit b i (.and (b.wire a) (b.wire c))
  | .or a c =>
    let p := emit b (i + 1) (.not (b.wire a))
    let q := emit p (i + 2) (.not (p.wire c))
    let r := emit q (i + 3) (.and (q.wire (i + 1)) (q.wire (i + 2)))
    emit r i (.not (r.wire (i + 3)))

private theorem next_read_other (b : Builder σ) (g : CookLevin.Gate) (x : σ → Bool)
    {i j : ℕ} (hj : j < i) : (next b i g).read x j = b.read x j := by
  have h0 : j ≠ i := Nat.ne_of_lt hj
  have h1 : j ≠ i + 1 := by omega
  have h2 : j ≠ i + 2 := by omega
  have h3 : j ≠ i + 3 := by omega
  cases g with
  | const v => simp [next, Builder.read, Function.update_of_ne h0]
  | not a | and a c | or a c =>
    simp only [next, emit_read_other _ _ _ h0, emit_read_other _ _ _ h1,
      emit_read_other _ _ _ h2, emit_read_other _ _ _ h3]

private theorem next_read_self (b : Builder σ) (g : CookLevin.Gate) (x : σ → Bool)
    (i : ℕ) (hg : g.Bounded i) : (next b i g).read x i = g.eval (b.read x) := by
  cases g with
  | const v => simp [next, Builder.read, Ref.read, CookLevin.Gate.eval]
  | not a | and a c =>
    rw [next, emit_read_self]
    rfl
  | or a c =>
    have hc : c < i := hg.2
    have h1 : c ≠ i + 1 := by omega
    have h2 : i + 1 ≠ i + 2 := by omega
    simp only [next, emit_read_self, BooleanTranscript.Gate.eval, CookLevin.Gate.eval,
      read_ref, emit_read_other _ _ _ h2, emit_read_other _ _ _ h1]
    cases b.read x a <;> cases b.read x c <;> rfl

private theorem next_size_le (b : Builder σ) (i : ℕ) (g : CookLevin.Gate) :
    (next b i g).size ≤ b.size + 4 := by
  cases g <;> simp only [next, emit] <;> omega

private def compile (start : ℕ) (b : Builder σ) : List CookLevin.Gate → Builder σ
  | [] => b
  | g :: gs => compile (start + 1) (next b start g) gs

private theorem compile_size_le (gs : List CookLevin.Gate) (start : ℕ) (b : Builder σ) :
    (compile start b gs).size ≤ b.size + 4 * gs.length := by
  induction gs generalizing start b with
  | nil => simp [compile]
  | cons g gs ih =>
    have h := ih (start + 1) (next b start g)
    have h' := next_size_le b start g
    simp only [compile, List.length_cons]
    omega

private theorem compile_correct (gs : List CookLevin.Gate) (start : ℕ) (b : Builder σ)
    (h : CookLevin.Ordered start gs) (x : σ → Bool) (A : ℕ → Bool)
    (ha : ∀ j < start, b.read x j = A j) :
    ∀ j < start + gs.length, (compile start b gs).read x j = CookLevin.run start gs A j := by
  induction gs generalizing start b A with
  | nil => simpa [compile, CookLevin.run] using ha
  | cons g gs ih =>
    obtain ⟨hg, hgs⟩ := (CookLevin.ordered_cons _ _ _).mp h
    apply fun j hj => ih (start + 1) (next b start g) hgs
      (Function.update A start (g.eval A)) ?_ j (by simp only [List.length_cons] at hj; omega)
    intro j hj
    by_cases he : j = start
    · subst j
      rw [Function.update_self, next_read_self _ _ _ _ hg]
      exact CookLevin.Gate.eval_congr _ hg _ _ ha
    · rw [Function.update_of_ne he, next_read_other _ _ _ (by omega)]
      exact ha _ (by omega)

/-- Each primary source input can be either an input variable or a Boolean constant. -/
private def initial {n : ℕ} (pins : Fin n → σ ⊕ Bool) : Builder σ where
  size := 0
  program := .nil
  wire j := if hj : j < n then (pins ⟨j, hj⟩).elim .var .const else .const false

/-- Size of the compiled AND/NOT verifier circuit. -/
def transcriptSize (C : CookLevin.Circuit) : ℕ :=
  (compile C.inputs (initial (fun i : Fin C.inputs => Sum.inl i)) C.gates).size

private theorem compile_size_eq {τ : Type*} (gs : List CookLevin.Gate) (start : ℕ)
    (b : Builder σ) (c : Builder τ) (h : b.size = c.size) :
    (compile start b gs).size = (compile start c gs).size := by
  induction gs generalizing start b c with
  | nil => exact h
  | cons g gs ih =>
    apply ih
    cases g <;> simp only [next, emit, h]

/-- Compile an ordered Boolean circuit while substituting inputs or constants. -/
def toTranscriptWith (C : CookLevin.Circuit) (pins : Fin C.inputs → σ ⊕ Bool) :
    BooleanTranscript.Circuit σ (transcriptSize C) :=
  let b := compile C.inputs (initial pins) C.gates
  let he : b.size = transcriptSize C := compile_size_eq C.gates _ _ _ rfl
  he ▸ (⟨b.program, b.wire C.output⟩ : BooleanTranscript.Circuit σ b.size)

private theorem eval_cast {n m : ℕ} (h : n = m) (c : BooleanTranscript.Circuit σ n)
    (x : σ → Bool) : ((h ▸ c : BooleanTranscript.Circuit σ m).eval x) = c.eval x := by
  cases h
  rfl

/-- Input pinning and gate translation agree with ordinary Boolean evaluation on every input. -/
theorem toTranscriptWith_eval (C : CookLevin.Circuit) (pins : Fin C.inputs → σ ⊕ Bool)
    (x : σ → Bool) :
    (toTranscriptWith C pins).eval x = C.eval (fun i => (pins i).elim x id) := by
  have hc := compile_correct C.gates C.inputs (initial pins) C.ordered x
    (CookLevin.inputEnv (fun i => (pins i).elim x id)) (by
      intro j hj
      cases hh : pins ⟨j, hj⟩ <;> simp [initial, Builder.read, CookLevin.inputEnv, hj, hh, Ref.read])
    C.output C.output.isLt
  exact (eval_cast _ _ x).trans hc

/-- Translate with all primary inputs free. -/
def toTranscript (C : CookLevin.Circuit) : BooleanTranscript.Circuit (Fin C.inputs) (transcriptSize C) :=
  toTranscriptWith C Sum.inl

theorem toTranscript_eval (C : CookLevin.Circuit) (x : Fin C.inputs → Bool) :
    (toTranscript C).eval x = C.eval x := toTranscriptWith_eval C Sum.inl x

theorem toTranscript_size_le (C : CookLevin.Circuit) : transcriptSize C ≤ 4 * C.gates.length := by
  simpa [transcriptSize, initial] using
    compile_size_le C.gates C.inputs (initial (fun i : Fin C.inputs => Sum.inl i))

end CookCircuit

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.VerifierMachineSelector
section
/-!
# Selecting one transition from the decoded program

The current state and the two symbols under the heads determine a row. The next witness
bit selects its branch. The disjunction tests every possible instruction in that slot
against a Boolean predicate on its fields. It returns false for a halted state, a missing
branch, or an instruction failing the predicate.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine

open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierMachineDecode

/-- Represent an instruction in the fixed range allocated for an input of length `n`. -/
def instructionKey {e n : ℕ} (h : e ≤ n) (a : Instruction e) : InstructionKey n :=
  (a.target.castLE (by omega), a.firstSymbol, a.firstMove, a.secondSymbol, a.secondMove)

theorem keyMatches_iff {e n : ℕ} (h : e ≤ n) (a : Instruction e) (k : InstructionKey n) :
    KeyMatches k a ↔ instructionKey h a = k := by
  rcases k with ⟨q, x, u, y, v⟩
  simp [KeyMatches, instructionKey, Prod.mk.injEq, Fin.ext_iff]

private abbrev SelectIndex (n : ℕ) := Fin n × Symbol × Symbol × InstructionKey n

private def SelectIndex.state {n : ℕ} (z : SelectIndex n) : Fin (n + 2) :=
  ⟨z.1.val + 2, by have := z.1.isLt; omega⟩

private def SelectIndex.row {n : ℕ} (z : SelectIndex n) : Fin (9 * n) :=
  ⟨z.1.val * 9 + z.2.1.val * 3 + z.2.2.1.val, by
    have := z.1.isLt
    have := z.2.1.isLt
    have := z.2.2.1.isLt
    omega⟩

variable {ι : Type*} {n r : ℕ}
variable (slots : Fin (9 * n) → Bool → InstructionKey n → Expr ι)
variable (reg : WindowRegister n r → Expr ι) (choice : Expr ι) (f : InstructionKey n → Bool)

private def selectTerm (z : SelectIndex n) : Expr ι :=
  .and (reg (.inl z.state))
    (.and (reg (.inr (false, windowCenter r, z.2.1)))
      (.and (reg (.inr (true, windowCenter r, z.2.2.1)))
        (.and (.const (f z.2.2.2))
          (Expr.mux choice (slots z.row true z.2.2.2) (slots z.row false z.2.2.2)))))

/-- Test whether the instruction selected by the current state, scanned symbols, and branch bit
satisfies the supplied predicate. -/
noncomputable def selectedExpr : Expr ι :=
  Expr.disjoin (Finset.univ.toList.map (selectTerm slots reg choice f))

private def currentRow {e : ℕ} (c : WindowConfig e r) : ℕ :=
  (c.state.val - 2) * 9 + (c.firstTape (windowCenter r)).val * 3 +
    (c.secondTape (windowCenter r)).val

private theorem rowInstruction_eq_chosen {e : ℕ} (row : Branches e) (bit : Bool) :
    rowInstruction row bit = chosenInstruction row bit := by
  cases row <;> cases bit <;> rfl

private theorem windowInstruction_some (p : Program) (c : WindowConfig p.extra r)
    (bit : Bool) (a : Instruction p.extra) :
    windowInstruction p c bit = some a ↔ 2 ≤ c.state.val ∧
      ∃ row, p.rows[currentRow c]? = some row ∧ rowInstruction row bit = some a := by
  by_cases h : 2 ≤ c.state.val
  · simp only [windowInstruction, h, ite_true, true_and, ← rowInstruction_eq_chosen]
    change rowInstruction (p.rows[currentRow c]?.getD .stop) bit = some a ↔ _
    cases hr : p.rows[currentRow c]? with
    | none => simp [rowInstruction]
    | some b => simp
  · simp [windowInstruction, h]

private theorem eval_selectTerm (z : SelectIndex n) (input : ι → Bool) (p : Program)
    (c : WindowConfig p.extra r) (bit : Bool)
    (hslot : ∀ i b k, (slots i b k).eval input = true ↔ wireHolds p (.slot i b k))
    (hreg : ∀ i, (reg i).eval input = registerEncoding c i) (hchoice : choice.eval input = bit) :
    (selectTerm slots reg choice f z).eval input = true ↔
      c.state.val = z.1.val + 2 ∧ c.firstTape (windowCenter r) = z.2.1 ∧
      c.secondTape (windowCenter r) = z.2.2.1 ∧ f z.2.2.2 = true ∧
      wireHolds p (.slot z.row bit z.2.2.2) := by
  cases bit <;>
    simp [selectTerm, Expr.eval, Expr.eval_mux, hreg, hchoice, hslot, registerEncoding,
      SelectIndex.state]

theorem eval_selectedExpr (input : ι → Bool) (p : Program) (h : p.extra ≤ n)
    (c : WindowConfig p.extra r) (bit : Bool)
    (hslot : ∀ i b k, (slots i b k).eval input = true ↔ wireHolds p (.slot i b k))
    (hreg : ∀ i, (reg i).eval input = registerEncoding c i) (hchoice : choice.eval input = bit) :
    (selectedExpr slots reg choice f).eval input =
      (windowInstruction p c bit).any (fun a => f (instructionKey h a)) := by
  apply Bool.eq_iff_iff.mpr
  rw [selectedExpr, Expr.eval_disjoin_true, Option.any_eq_true]
  constructor
  · rintro ⟨t, ht, ht'⟩
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp ht
    obtain ⟨hq, hx, hy, hf, row, a, hrow, ha, hk⟩ :=
      (eval_selectTerm slots reg choice f z input p c bit hslot hreg hchoice).mp ht'
    have hr : currentRow c = z.row.val := by simp [currentRow, SelectIndex.row, hq, hx, hy]
    exact ⟨a, (windowInstruction_some p c bit a).mpr
      ⟨by omega, row, hr ▸ hrow, ha⟩, (keyMatches_iff h a _).mp hk ▸ hf⟩
  · rintro ⟨a, ha, hf⟩
    obtain ⟨hrun, row, hrow, hbranch⟩ := (windowInstruction_some p c bit a).mp ha
    let q : Fin n := ⟨c.state.val - 2, by have := c.state.isLt; omega⟩
    let z : SelectIndex n :=
      (q, c.firstTape (windowCenter r), c.secondTape (windowCenter r), instructionKey h a)
    refine ⟨selectTerm slots reg choice f z, List.mem_map.mpr ⟨z, by simp, rfl⟩,
      (eval_selectTerm slots reg choice f z input p c bit hslot hreg hchoice).mpr ?_⟩
    exact ⟨by change c.state.val = c.state.val - 2 + 2; omega, rfl, rfl, hf,
      row, a, hrow, hbranch, (keyMatches_iff h a _).mpr rfl⟩

/-- Each possible source and instruction contributes one constant-depth selector term. -/
theorem size_selectedExpr
    (slots : Fin (9 * n) → Bool → InstructionKey n → Expr ι)
    (reg : WindowRegister n r → Expr ι) (choice : Expr ι) (f : InstructionKey n → Bool)
    (C : ℕ) (hslot : ∀ i b k, (slots i b k).size ≤ C) (hreg : ∀ i, (reg i).size ≤ C)
    (hchoice : choice.size ≤ C) : (selectedExpr slots reg choice f).size ≤
      20000 * (n + 2) ^ 2 * (C + 1) := by
  unfold selectedExpr
  have hb : ∀ e ∈ Finset.univ.toList.map (selectTerm slots reg choice f), e.size ≤ 7 * C + 9 := by
    intro e he
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp he
    simp only [selectTerm, Expr.mux, Expr.size]
    have hq := hreg (.inl z.state)
    have h₁ := hreg (.inr (false, windowCenter r, z.2.1))
    have h₂ := hreg (.inr (true, windowCenter r, z.2.2.1))
    have ht := hslot z.row true z.2.2.2
    have hf := hslot z.row false z.2.2.2
    omega
  have hs := Expr.size_disjoin_le _ _ hb
  simp only [List.length_map, Finset.length_toList, Finset.card_univ, SelectIndex,
    InstructionKey, Symbol, Fintype.card_prod, Fintype.card_fin] at hs
  exact hs.trans (by ring_nf; omega)

end UniversalMachine

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.VerifierMachineCell
section
/-!
# One tape cell in the Boolean coefficient verifier

For a fixed candidate move, the destination reads a blank at the boundary, the written
symbol at the old head, and the old symbol at every other source. A disjunction over the
three moves selects this candidate, and a multiplexer preserves the tape on halted branches.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine

open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

variable {ι : Type*} {r : ℕ}

/-- The symbol bit at a destination for a fixed candidate move. -/
private def movedCell (old : WindowCell r → Symbol → Expr ι) (write : Symbol → Expr ι)
    (d : Fin 3) (i : WindowCell r) (s : Symbol) : Expr ι :=
  match shiftSource d i with
  | none => .const (decide ((0 : Symbol) = s))
  | some j => if j = windowCenter r then write s else old j s

/-- The new one-hot bit for symbol `s` at tape cell `i`. -/
def cellNext (old : WindowCell r → Symbol → Expr ι) (present : Expr ι)
    (write move : Fin 3 → Expr ι) (i : WindowCell r) (s : Symbol) : Expr ι :=
  Expr.mux present
    (Expr.disjoin (List.ofFn fun d => Expr.and (move d) (movedCell old write d i s)))
    (old i s)

theorem cellNext_eval_none (old : WindowCell r → Symbol → Expr ι) (present : Expr ι)
    (write move : Fin 3 → Expr ι) (i : WindowCell r) (s : Symbol) (x : ι → Bool)
    (hp : present.eval x = false) :
    (cellNext old present write move i s).eval x = (old i s).eval x := by
  simp [cellNext, hp]

private theorem movedCell_eval (old : WindowCell r → Symbol → Expr ι)
    (write : Symbol → Expr ι) (d : Fin 3) (i : WindowCell r) (s : Symbol)
    (x : ι → Bool) (tape : WindowTape r) (w : Symbol)
    (ho : ∀ j a, (old j a).eval x = decide (tape j = a))
    (hw : ∀ a, (write a).eval x = decide (w = a)) :
    (movedCell old write d i s).eval x = decide (windowUpdate tape w d i = s) := by
  cases h : shiftSource d i with
  | none => simp [movedCell, windowUpdate, h, Expr.eval]
  | some j =>
    by_cases hc : j = windowCenter r <;> simp [movedCell, windowUpdate, h, hc, ho, hw]

theorem cellNext_eval_some (old : WindowCell r → Symbol → Expr ι) (present : Expr ι)
    (write move : Fin 3 → Expr ι) (i : WindowCell r) (s : Symbol) (x : ι → Bool)
    (tape : WindowTape r) (w d : Fin 3)
    (hp : present.eval x = true)
    (ho : ∀ j a, (old j a).eval x = decide (tape j = a))
    (hw : ∀ a, (write a).eval x = decide (w = a))
    (hm : ∀ k, (move k).eval x = decide (d = k)) :
    (cellNext old present write move i s).eval x = decide (windowUpdate tape w d i = s) := by
  simp only [cellNext, Expr.eval_mux, hp, ite_true]
  apply Bool.eq_iff_iff.mpr
  simp only [Expr.eval_disjoin_true, List.mem_ofFn, exists_exists_eq_and, Expr.eval,
    Bool.and_eq_true, hm, decide_eq_true_eq, movedCell_eval old write _ i s x tape w ho hw]
  simp

theorem cellNext_size_le (old : WindowCell r → Symbol → Expr ι) (present : Expr ι)
    (write move : Fin 3 → Expr ι) (i : WindowCell r) (s : Symbol) (C : ℕ)
    (ho : ∀ j a, (old j a).size ≤ C) (hp : present.size ≤ C)
    (hw : ∀ a, (write a).size ≤ C) (hm : ∀ k, (move k).size ≤ C) :
    (cellNext old present write move i s).size ≤ 12 * (C + 1) := by
  have hpos := present.size_pos
  have hcell (d : Fin 3) : (movedCell old write d i s).size ≤ C := by
    unfold movedCell
    split
    · simp only [Expr.size]
      omega
    · split <;> first | exact hw s | exact ho _ s
  have hall := Expr.size_disjoin_le
    (List.ofFn fun d => Expr.and (move d) (movedCell old write d i s)) (2 * C + 1) (by
      intro e he
      obtain ⟨d, rfl⟩ := List.mem_ofFn.mp he
      simp only [Expr.size]
      have := hcell d
      have := hm d
      omega)
  simp only [List.length_ofFn] at hall
  simp only [cellNext, Expr.mux, Expr.size]
  have := ho i s
  omega

end UniversalMachine

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.VerifierMachineRegisters
section
/-!
# Boolean register transitions for the coefficient machine

Each register tests one state or one symbol in a cell of one of the two tapes.
The decoder supplies one bit per transition record. A Boolean choice selects the
branch of the current row, including its write and motion fields. A missing
branch rejects, except for canonical zero padding after an accepting halt.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine

open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierMachineDecode

variable {ι : Type*} {n r : ℕ}

private def fallbackState (accept choice : Expr ι) (q : Fin (n + 2)) : Expr ι :=
  Expr.mux (.and accept (.not choice)) (.const (decide (1 = q.val))) (.const (decide (0 = q.val)))

private theorem fallbackState_eval (input : ι → Bool) {e : ℕ} (c : WindowConfig e r) (bit : Bool)
    (accept choice : Expr ι) (ha : accept.eval input = decide (c.state.val = 1))
    (hb : choice.eval input = bit) (q : Fin (n + 2)) :
    (fallbackState accept choice q).eval input =
      decide ((if c.state.val = 1 ∧ bit = false then (1 : Fin (e + 2)) else 0).val = q.val) := by
  by_cases h : c.state.val = 1 <;> cases bit <;>
    simp [fallbackState, Expr.eval_mux, Expr.eval, ha, hb, h]

private def keyWrite (tape : Bool) (k : InstructionKey n) : Symbol :=
  if tape then k.2.2.2.1 else k.2.1

private def keyMove (tape : Bool) (k : InstructionKey n) : Fin 3 :=
  if tape then k.2.2.2.2 else k.2.2.1

/-- Formula for one output register, using shared input wires for the decoded table
and the previous configuration. -/
noncomputable def registerStepExpr
    (slots : Fin (9 * n) → Bool → InstructionKey n → Expr ι)
    (reg : WindowRegister n r → Expr ι) (choice : Expr ι) :
    WindowRegister n r → Expr ι
  | .inl q =>
    let sel := selectedExpr slots reg choice
    Expr.mux (sel fun _ => true) (sel fun k => decide (k.1 = q))
      (fallbackState (reg (.inl ⟨1, by omega⟩)) choice q)
  | .inr (t, i, s) =>
    let sel := selectedExpr slots reg choice
    cellNext (fun j a => reg (.inr (t, j, a))) (sel fun _ => true)
      (fun a => sel fun k => decide (keyWrite t k = a))
      (fun d => sel fun k => decide (keyMove t k = d)) i s

/-- Evaluating the next Boolean register gives the corresponding bit of the machine step. -/
theorem registerStepExpr_eval (slots : Fin (9 * n) → Bool → InstructionKey n → Expr ι)
    (reg : WindowRegister n r → Expr ι) (choice : Expr ι) (input : ι → Bool)
    (p : Program) (h : p.extra ≤ n) (c : WindowConfig p.extra r) (bit : Bool)
    (hs : ∀ i b k, (slots i b k).eval input = true ↔ wireHolds p (.slot i b k))
    (hr : ∀ i, (reg i).eval input = registerEncoding c i)
    (hb : choice.eval input = bit) (j : WindowRegister n r) :
    (registerStepExpr slots reg choice j).eval input = registerEncoding (windowStep p c bit) j := by
  have sel (f : InstructionKey n → Bool) :=
    eval_selectedExpr slots reg choice f input p h c bit hs hr hb
  rcases j with q | ⟨t, i, s⟩
  · cases ha : windowInstruction p c bit with
    | none =>
      simp only [registerStepExpr, Expr.eval_mux, sel, ha, Option.any_none, Bool.false_eq_true,
        ite_false, windowStep, registerEncoding]
      exact fallbackState_eval input c bit _ _ (hr _) hb q
    | some a =>
      simp only [registerStepExpr, Expr.eval_mux, sel, ha, Option.any_some, ite_true, windowStep,
        windowAdvance, registerEncoding]
      simp [Fin.ext_iff, instructionKey]
  · cases ha : windowInstruction p c bit with
    | none =>
      rw [registerStepExpr, cellNext_eval_none _ _ _ _ _ _ _ (by simp [sel, ha]), hr]
      cases t <;> simp [windowStep, ha, registerEncoding]
    | some a =>
      cases t <;>
        simp only [registerStepExpr, windowStep, ha, windowAdvance, registerEncoding] <;>
        apply cellNext_eval_some <;> first
          | exact fun j b => hr _
          | intro k; rw [sel, ha]; rfl
          | simp only [sel, ha, Option.any_some]

/-- One step has quadratic formula size per register in the bound on the number of
states. Its cost is independent of the tape radius, since each destination uses at most
three neighboring cells. -/
theorem registerStepExpr_size_le (slots : Fin (9 * n) → Bool → InstructionKey n → Expr ι)
    (reg : WindowRegister n r → Expr ι) (choice : Expr ι) (C : ℕ)
    (hs : ∀ i b k, (slots i b k).size ≤ C) (hr : ∀ j, (reg j).size ≤ C)
    (hb : choice.size ≤ C) (j : WindowRegister n r) :
    (registerStepExpr slots reg choice j).size ≤ 500000 * (n + 2) ^ 2 * (C + 1) := by
  let B := 20000 * (n + 2) ^ 2 * (C + 1)
  have sel (f : InstructionKey n → Bool) : (selectedExpr slots reg choice f).size ≤ B :=
    size_selectedExpr slots reg choice f C hs hr hb
  have hbase : C + 1 ≤ (n + 2) ^ 2 * (C + 1) := by
    have hn : 0 < (n + 2) ^ 2 := by positivity
    simpa using Nat.mul_le_mul_right (C + 1) hn
  have hlarge : C ≤ B := by
    dsimp [B]
    rw [Nat.mul_assoc]
    omega
  rcases j with q | ⟨t, i, s⟩
  · have h₁ := sel fun _ => true
    have h₂ := sel fun k => decide (k.1 = q)
    have h₃ := hr (.inl ⟨1, by omega⟩)
    simp only [registerStepExpr, Expr.mux, fallbackState, Expr.size]
    dsimp [B] at h₁ h₂
    rw [Nat.mul_assoc] at h₁ h₂ ⊢
    omega
  · have hc := cellNext_size_le (fun j a => reg (.inr (t, j, a))) _ _ _ i s B
        (fun j a => (hr _).trans hlarge) (sel fun _ => true)
        (fun a => sel fun k => decide (keyWrite t k = a))
        (fun d => sel fun k => decide (keyMove t k = d))
    apply hc.trans
    dsimp [B]
    rw [Nat.mul_assoc, Nat.mul_assoc 500000]
    omega

end UniversalMachine

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.VerifierMachineInitial
section
/-!
# Loading the coefficient machine's Boolean registers

An initial state bit reads the decoder's empty-program flag or its complement.
At a first-tape input position the symbol-two register reads the input bit, and
the symbol-one register reads its complement.
All other cells initially contain the blank symbol.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine

open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

variable {ι : Type*} {n r : ℕ}

/-- Initialize each one-hot register using at most a single input and a negation. -/
def initialRegisterExpr (input : Fin n → ι) (empty : ι) : WindowRegister n r → Expr ι
  | .inl q =>
    if 1 = q.val then .input empty else if 2 = q.val then .not (.input empty) else .const false
  | .inr (true, _, s) => .const (decide ((0 : Symbol) = s))
  | .inr (false, i, s) =>
    if h : r ≤ i.val ∧ i.val - r < n then
      let j : Fin n := ⟨i.val - r, h.2⟩
      if (2 : Symbol) = s then .input (input j) else if (1 : Symbol) = s then .not (.input (input j)) else .const false
    else .const (decide ((0 : Symbol) = s))

theorem initialRegisterExpr_eval (input : Fin n → ι) (empty : ι) (v : ι → Bool) (x : Fin n → Bool)
    (p : Program) (hx : ∀ i, v (input i) = x i) (he : v empty = decide (p.extra = 0))
    (j : WindowRegister n r) :
    (initialRegisterExpr input empty j).eval v = registerEncoding (windowInitial p r x) j := by
  cases j with
  | inl q =>
    have hs : (windowInitial p r x).state.val = if p.extra = 0 then 1 else 2 := by
      unfold windowInitial
      split <;> rfl
    simp only [registerEncoding, hs]
    by_cases h : p.extra = 0 <;> by_cases h₁ : 1 = q.val <;> by_cases h₂ : 2 = q.val <;>
      simp [initialRegisterExpr, h, h₁, h₂, Expr.eval, he]
    omega
  | inr reg =>
    rcases reg with ⟨b,i,s⟩
    cases b with
    | true => rfl
    | false =>
      by_cases h : r ≤ i.val ∧ i.val - r < n
      · cases hb : x ⟨i.val - r, h.2⟩ <;> by_cases h₁ : (1 : Symbol) = s <;> by_cases h₂ : (2 : Symbol) = s <;>
          simp [initialRegisterExpr, registerEncoding, windowInitial, h, h₁, h₂, Expr.eval, hx,
            hb]
        exact (by decide : (1 : Symbol) ≠ 2) (h₁.trans h₂.symm)
      · simp [initialRegisterExpr, registerEncoding, windowInitial, h, Expr.eval]

theorem initialRegisterExpr_size_le (input : Fin n → ι) (empty : ι) (j : WindowRegister n r) :
    (initialRegisterExpr input empty j).size ≤ 2 := by
  rcases j with q | ⟨b,i,s⟩
  · simp only [initialRegisterExpr]
    split_ifs <;> simp [Expr.size]
  · cases b <;> simp only [initialRegisterExpr]
    · split_ifs <;> simp [Expr.size]
    · simp [Expr.size]

end UniversalMachine

end VPVNP
end Computability
end OAI
end
