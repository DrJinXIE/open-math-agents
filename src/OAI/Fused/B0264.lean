-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.BinPacking.CookLevin.OutputOrder
import OAI.Fused.B0175x0b
import OAI.Fused.B0175x0a
import OAI.Computability.VPVNP.HardnessCNF
import Mathlib.Data.Nat.Bitwise
import OAI.Fused.B0070x4
import OAI.Computability.VPVNP.AdviceCircuitCompiler
import OAI.Fused.B0159x0
import OAI.Fused.B0181

-- SOURCE OAI.Computability.VPVNP.VerifierMachineNetwork
section
/-!
# Compiling finite arrays of local Boolean formulas

The coefficient verifier in §1.1 parses a table and then simulates one chosen transition
per clock tick. This interface indexes the existing Cook–Levin circuit compiler by named
finite types, so that table fields, tape cells, and input bits can be used directly as wire
indices. A layer preserves sharing between all previous gates.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierNetwork

open BinPackingGames.Foundations.Complexity.CookLevin

/-- Boolean expressions over the live wires of a verifier circuit. -/
abbrev Expr := StatementCircuit.Expr

/-- An array of live wire references in a circuit whose free inputs are indexed by `σ`. -/
structure Frame (σ τ : Type*) [Fintype σ] [Fintype τ] where
  /-- The gate fragment and its live wire references, with the input and output index types
  enumerated by finite ordinals. -/
  core : CircuitBatch.Frame (Fintype.card σ) (Fintype.card τ)

namespace Frame

variable {σ τ ρ : Type*} [Fintype σ] [Fintype τ] [Fintype ρ]

/-- Read the value of a chosen live wire under an assignment to the free inputs. -/
noncomputable def eval (f : Frame σ τ) (x : σ → Bool) (i : τ) : Bool :=
  f.core.eval (x ∘ (Fintype.equivFin σ).symm) (Fintype.equivFin τ i)

/-- Number of gates already emitted into the frame's circuit fragment. -/
def size (f : Frame σ τ) : ℕ := f.core.fragment.gates.length

/-- The gate-free frame that selects its live wires directly from the inputs. -/
noncomputable def initial (wire : τ → σ) : Frame σ τ :=
  ⟨CircuitBatch.Frame.initial (Fintype.equivFin σ ∘ wire ∘ (Fintype.equivFin τ).symm)⟩

@[simp] theorem initial_eval (wire : τ → σ) (x : σ → Bool) (i : τ) :
    (initial wire).eval x i = x (wire i) := by simp [initial, eval]

@[simp] theorem initial_size (wire : τ → σ) : (initial wire).size = 0 := rfl

/-- Append a batch of Boolean expressions over the current live wires and expose their outputs
as the next frame. -/
noncomputable def step (f : Frame σ τ) (es : ρ → Expr τ) : Frame σ ρ :=
  ⟨f.core.step (fun i => (es ((Fintype.equivFin ρ).symm i)).rename (Fintype.equivFin τ))⟩

@[simp] theorem step_eval (f : Frame σ τ) (es : ρ → Expr τ) (x : σ → Bool) (i : ρ) :
    (f.step es).eval x i = (es i).eval (f.eval x) := by
  simp [step, eval, CircuitBatch.Frame.step_eval]
  rfl

theorem step_size_le (f : Frame σ τ) (es : ρ → Expr τ) (D : ℕ)
    (h : ∀ i, (es i).size ≤ D) :
    (f.step es).size ≤ f.size + Fintype.card ρ * D := by
  apply f.core.step_gate_count_le
  intro i
  simpa using h ((Fintype.equivFin ρ).symm i)

/-- Perform a sequence of indexed expression batches, retaining all previously emitted gates. -/
noncomputable def steps (f : Frame σ τ) (es : ℕ → τ → Expr τ) : ℕ → Frame σ τ
  | 0 => f
  | t + 1 => (steps f es t).step (es t)

@[simp] theorem steps_zero (f : Frame σ τ) (es : ℕ → τ → Expr τ) : f.steps es 0 = f := rfl

theorem steps_succ (f : Frame σ τ) (es : ℕ → τ → Expr τ) (t : ℕ) :
    f.steps es (t + 1) = (f.steps es t).step (es t) := rfl

theorem steps_size_le (f : Frame σ τ) (es : ℕ → τ → Expr τ) (T D : ℕ)
    (h : ∀ t < T, ∀ i, (es t i).size ≤ D) :
    (f.steps es T).size ≤ f.size + T * (Fintype.card τ * D) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [steps_succ, Nat.succ_mul]
    have hp := ih fun t ht => h t (by omega)
    have hs := step_size_le (f.steps es T) (es T) D (h T (by omega))
    omega

/-- Select live outputs without emitting any gates. -/
noncomputable def select (f : Frame σ τ) (wire : ρ → τ) : Frame σ ρ :=
  ⟨⟨f.core.fragment, f.core.wires ∘ Fintype.equivFin τ ∘ wire ∘ (Fintype.equivFin ρ).symm⟩⟩

@[simp] theorem select_size (f : Frame σ τ) (wire : ρ → τ) : (f.select wire).size = f.size := rfl

@[simp] theorem select_eval (f : Frame σ τ) (wire : ρ → τ) (x : σ → Bool) (i : ρ) :
    (f.select wire).eval x i = f.eval x (wire i) := by
  simp [select, eval, CircuitBatch.Frame.eval]

/-- Retain free inputs alongside a block's outputs for later layers. -/
noncomputable def withInput (f : Frame σ τ) : Frame σ (σ ⊕ τ) :=
  ⟨⟨f.core.fragment, fun j => ((Fintype.equivFin (σ ⊕ τ)).symm j).elim
    (fun i => Fin.castLE (Nat.le_add_right _ _) (Fintype.equivFin σ i))
    (fun i => f.core.wires (Fintype.equivFin τ i))⟩⟩

@[simp] theorem withInput_size (f : Frame σ τ) : f.withInput.size = f.size := rfl

@[simp] theorem withInput_eval_inl (f : Frame σ τ) (x : σ → Bool) (i : σ) :
    f.withInput.eval x (.inl i) = x i := by
  simp [withInput, eval, CircuitBatch.Frame.eval, CircuitBatch.Fragment.evalWires_input]

@[simp] theorem withInput_eval_inr (f : Frame σ τ) (x : σ → Bool) (i : τ) :
    f.withInput.eval x (.inr i) = f.eval x i := by
  simp [withInput, eval, CircuitBatch.Frame.eval]

/-- Designate a live wire as the output of the AND/NOT transcript circuit. -/
noncomputable def circuitSize (f : Frame σ τ) (out : τ) : ℕ :=
  CookCircuit.transcriptSize (f.core.toCircuit (Fintype.equivFin τ out))

/-- Compile one selected output of the gate fragment as a single-output Boolean transcript
circuit. -/
noncomputable def circuit (f : Frame σ τ) (out : τ) :
    BooleanTranscript.Circuit σ (f.circuitSize out) :=
  CookCircuit.toTranscriptWith (f.core.toCircuit (Fintype.equivFin τ out))
    (Sum.inl ∘ (Fintype.equivFin σ).symm)

@[simp] theorem circuit_eval (f : Frame σ τ) (out : τ) (x : σ → Bool) :
    (f.circuit out).eval x = f.eval x out :=
  CookCircuit.toTranscriptWith_eval _ _ _

theorem circuitSize_le (f : Frame σ τ) (out : τ) : f.circuitSize out ≤ 4 * f.size :=
  CookCircuit.toTranscript_size_le _

end Frame
end VerifierNetwork

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.VerifierMachineDecodeNetwork
section
/-!
# Boolean circuit for decoding a literal transition table

The circuit simultaneously tests candidate lengths and state counts. For each output
query it stores a bit at each possible endpoint of the prefix parsed so far. One
layer consumes a complete transition row. Once a candidate has consumed all its
rows, later layers copy its bits. The final disjunction checks the endpoint against
the outer length header.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierMachineDecode

open UniversalMachine
open VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

private abbrev Offset (n : ℕ) := Fin (n + 1)

private abbrev DecodeState (n : ℕ) :=
  Fin n ⊕ (DecoderWire n × Offset n × Offset n × Offset n)

private def beginExpr (n : ℕ) : DecodeState n → Expr (Fin n)
  | .inl i => .input i
  | .inr (_, len, extra, pos) =>
    if pos.val = (header len extra).length then matchAt n 0 (header len extra) else .const false

private noncomputable def nextExpr (n t : ℕ) : DecodeState n → Expr (DecodeState n)
  | .inl i => .input (.inl i)
  | .inr (q, len, extra, pos) =>
    if t < 9 * extra.val then
      (rowStep n extra pos (keepRow q t)).rename
        (Sum.elim Sum.inl (fun i => .inr (q, len, extra, i)))
    else .input (.inr (q, len, extra, pos))

private noncomputable def parse (n t : ℕ) : Frame (Fin n) (DecodeState n) :=
  ((Frame.initial id).step (beginExpr n)).steps (nextExpr n) t

private theorem parse_eval {n : ℕ} (x : Fin n → Bool) (t : ℕ) :
    (∀ i, (parse n t).eval x (.inl i) = x i) ∧
    (∀ (q : DecoderWire n) (len extra pos : Offset n),
      (parse n t).eval x (.inr (q, len, extra, pos)) = true ↔
        Reach (List.ofFn x) q len extra t pos) := by
  induction t with
  | zero =>
    have hx : (Frame.initial id : Frame (Fin n) (Fin n)).eval x = x := by
      funext i
      simp
    constructor
    · intro i
      simp [parse, beginExpr, Expr.eval, hx]
    · intro q len extra pos
      rw [Reach_zero]
      by_cases hp : pos.val = (header len extra).length <;>
        simp [parse, beginExpr, hp, hx, Expr.eval, eval_matchAt]
  | succ t ih =>
    have hstep : parse n (t + 1) = (parse n t).step (nextExpr n t) := rfl
    constructor
    · intro i
      simpa [hstep, nextExpr, Expr.eval] using ih.1 i
    · intro q len extra pos
      rw [hstep, Frame.step_eval]
      by_cases ht : t < 9 * extra.val
      · have he : (fun i : Fin n ⊕ Offset n =>
              (parse n t).eval x (Sum.elim Sum.inl (fun j => .inr (q, len, extra, j)) i)) =
            Sum.elim x (fun j => (parse n t).eval x (.inr (q, len, extra, j))) := by
          funext i
          cases i with
          | inl i => exact ih.1 i
          | inr i => rfl
        simp only [nextExpr, ite_eq_left ht, Expr.eval_rename, he, rowStep_eval, ih.2]
        rw [Reach_succ_of_lt q len extra t pos ht]
        constructor <;> rintro ⟨b, i, hb, hi, hp, hm⟩ <;>
          exact ⟨b, ⟨i.val, by simpa using i.isLt⟩, hb, hi, hp, hm⟩
      · simpa only [nextExpr, ite_eq_right ht, Expr.eval,
          Reach_succ_of_le q len extra t pos (Nat.le_of_not_gt ht)] using ih.2 q len extra pos

private def endpointExpr {n : ℕ} (q : DecoderWire n) :
    Offset n × Offset n × Offset n → Expr (DecodeState n)
  | (len, extra, pos) =>
    if queryAllowed q extra ∧ pos.val = 2 * len.val + 1 then .input (.inr (q, len, extra, pos))
    else .const false

private noncomputable def finishExpr {n : ℕ} (q : DecoderWire n) : Expr (DecodeState n) :=
  Expr.disjoin (Finset.univ.toList.map (endpointExpr q))

private theorem finishExpr_eval {n : ℕ} (q : DecoderWire n) (s : DecodeState n → Bool) :
    (finishExpr q).eval s = true ↔
    ∃ len extra : Offset n, queryAllowed q extra ∧
      ∃ pos : Offset n, pos.val = 2 * len.val + 1 ∧ s (.inr (q, len, extra, pos)) = true := by
  simp only [finishExpr, Expr.eval_disjoin_true, List.mem_map, Finset.mem_toList,
    Finset.mem_univ, true_and, exists_exists_eq_and]
  constructor
  · rintro ⟨⟨len, extra, pos⟩, h⟩
    simp only [endpointExpr] at h
    split at h
    · rename_i hp
      exact ⟨len, extra, hp.1, pos, hp.2, h⟩
    · contradiction
  · rintro ⟨len, extra, hq, pos, hp, h⟩
    exact ⟨⟨len, extra, pos⟩, by simpa [endpointExpr, hq, hp, Expr.eval] using h⟩

/-- Decode every output bit of the literal table from the same input fragment. -/
noncomputable def decoder (n : ℕ) : Frame (Fin n) (DecoderWire n) :=
  (parse n (9 * n)).step finishExpr

/-- Every accepted bit describes the unique program parsed from the input. -/
theorem decoder_eval_iff {n : ℕ} (x : Fin n → Bool) (q : DecoderWire n) :
    (decoder n).eval x q = true ↔ ∃ p, decode (List.ofFn x) = some p ∧ wireHolds p q := by
  simp only [decoder, Frame.step_eval, finishExpr_eval, (parse_eval x (9 * n)).2]
  exact finished_iff x q

private theorem beginExpr_size_le (n : ℕ) (i : DecodeState n) :
    (beginExpr n i).size ≤ 8 * (n + 1) := by
  rcases i with i | ⟨q, len, extra, pos⟩
  · simp only [beginExpr, Expr.size]
    omega
  · simp only [beginExpr]
    split
    · have h := size_matchAt n 0 (header len extra)
      rw [header_length] at h
      have := len.isLt
      have := extra.isLt
      omega
    · simp only [Expr.size]
      omega

private theorem nextExpr_size_le (n t : ℕ) (i : DecodeState n) :
    (nextExpr n t i).size ≤ 200000 * (n + 1) ^ 3 := by
  rcases i with i | ⟨q, len, extra, pos⟩
  · simp only [nextExpr, Expr.size]
    exact Nat.succ_le_of_lt (by positivity)
  · simp only [nextExpr]
    split
    · rw [Expr.size_rename]
      exact rowStep_size_le n extra pos (keepRow q t) (Nat.le_of_lt_succ extra.isLt)
    · simp only [Expr.size]
      exact Nat.succ_le_of_lt (by positivity)

private theorem finishExpr_size_le {n : ℕ} (q : DecoderWire n) :
    (finishExpr q).size ≤ 2 * (n + 1) ^ 3 + 1 := by
  apply (Expr.size_disjoin_le _ 1 ?_).trans
  · simp [Offset, pow_succ, Nat.mul_assoc, Nat.mul_comm]
  · intro e he
    obtain ⟨⟨len, extra, pos⟩, _, rfl⟩ := List.mem_map.mp he
    simp only [endpointExpr]
    split <;> simp [Expr.size]

private theorem query_count_le (n : ℕ) :
    Fintype.card (DecoderWire n) ≤ 2000 * (n + 1) ^ 2 := by
  rw [decoderWire_card]
  nlinarith [Nat.zero_le (n ^ 2)]

private theorem parse_width_le (n : ℕ) :
    Fintype.card (DecodeState n) ≤ 2001 * (n + 1) ^ 5 := by
  simp only [DecodeState, Offset, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hn : n ≤ (n + 1) ^ 5 := by
    calc n ≤ n + 1 := by omega
         _ ≤ (n + 1) ^ 5 := Nat.le_self_pow (by decide) _
  calc
    _ ≤ (n + 1) ^ 5 + 2000 * (n + 1) ^ 2 * ((n + 1) * ((n + 1) * (n + 1))) := by
      gcongr
      exact query_count_le n
    _ = _ := by ring

/-- The number of gates is polynomial even though the table is part of the input. -/
theorem decoder_size_le (n : ℕ) : (decoder n).size ≤ 6000000000 * (n + 1) ^ 9 := by
  let first := (Frame.initial id).step (beginExpr n)
  have hfirst := Frame.step_size_le (Frame.initial id) (beginExpr n) _ (beginExpr_size_le n)
  have hparse := Frame.steps_size_le first (nextExpr n) (9 * n) _
    (fun t _ => nextExpr_size_le n t)
  have hfinish := Frame.step_size_le (parse n (9 * n)) finishExpr _ finishExpr_size_le
  change (decoder n).size ≤ (first.steps (nextExpr n) (9 * n)).size + _ at hfinish
  rw [Frame.initial_size, Nat.zero_add] at hfirst
  change first.size ≤ _ at hfirst
  have hw := parse_width_le n
  have hq := query_count_le n
  calc
    _ ≤ Fintype.card (DecodeState n) * (8 * (n + 1)) +
        9 * n * (Fintype.card (DecodeState n) * (200000 * (n + 1) ^ 3)) +
        Fintype.card (DecoderWire n) * (2 * (n + 1) ^ 3 + 1) := by omega
    _ ≤ 2001 * (n + 1) ^ 5 * (8 * (n + 1)) +
        9 * (n + 1) * (2001 * (n + 1) ^ 5 * (200000 * (n + 1) ^ 3)) +
        2000 * (n + 1) ^ 2 * (2 * (n + 1) ^ 3 + 1) := by
      gcongr
      omega
    _ ≤ _ := by ring_nf; omega

end VerifierMachineDecode

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.VerifierMachineIteration
section
/-!
# Iterating the universal verifier on its bounded tape window

One circuit layer consumes the next choice bit and computes the next configuration.
The decoded table and the input and choice bits remain accessible by wire references
at every layer. After exactly `T` layers the circuit tests validity and the accepting state.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierMachineIteration

open UniversalMachine VerifierMachineDecode
open VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

/-- Inputs and choices, decoded table flags, and configuration registers for a radius-`r` window. -/
abbrev Slice (n T r : ℕ) := (Fin n ⊕ Fin T) ⊕ (DecoderWire n ⊕ WindowRegister n r)

theorem card_slice (n T r : ℕ) : Fintype.card (Slice n T r) =
    n + T + (2 + 9 * n * 2 * (n + 2) * 81 + (n + 2 + 2 * ((2 * r + 1) * 3))) := by
  simp [Slice, decoderWire_card, WindowRegister, WindowCell, UniversalMachine.Symbol]

variable {n T r : ℕ} {σ : Type*} [Fintype σ]

private def choiceAt (t : ℕ) : Expr (Slice n T r) :=
  if h : t < T then .input (.inl (.inr ⟨t, h⟩)) else .const false

private def slotWire (i : Fin (9 * n)) (b : Bool) (k : InstructionKey n) : Expr (Slice n T r) :=
  .input (.inr (.inl (.slot i b k)))

private def regWire (j : WindowRegister n r) : Expr (Slice n T r) := .input (.inr (.inr j))

private noncomputable def layer (t : ℕ) : Slice n T r → Expr (Slice n T r)
  | .inl i => .input (.inl i)
  | .inr (.inl d) => .input (.inr (.inl d))
  | .inr (.inr j) => registerStepExpr slotWire regWire (choiceAt t) j

/-- Append exactly one Boolean circuit layer per choice bit, in order. -/
noncomputable def simulate (f : Frame σ (Slice n T r)) : Frame σ (Slice n T r) := f.steps layer T

private theorem steps_eval_input (f : Frame σ (Slice n T r)) (input : σ → Bool)
    (i : Fin n ⊕ Fin T) (t : ℕ) : (f.steps layer t).eval input (.inl i) = f.eval input (.inl i) := by
  induction t with
  | zero => rfl
  | succ t ih => simpa [Frame.steps_succ, layer, Expr.eval] using ih

private theorem steps_eval_decoder (f : Frame σ (Slice n T r)) (input : σ → Bool)
    (d : DecoderWire n) (t : ℕ) :
    (f.steps layer t).eval input (.inr (.inl d)) = f.eval input (.inr (.inl d)) := by
  induction t with
  | zero => rfl
  | succ t ih => simpa [Frame.steps_succ, layer, Expr.eval] using ih

/-- All bounded configuration bits after `T` layers encode the run on the supplied choices. -/
theorem simulate_eval_register (f : Frame σ (Slice n T r)) (input : σ → Bool)
    (p : UniversalMachine.Program) (hp : p.extra ≤ n) (c : WindowConfig p.extra r) (w : Fin T → Bool)
    (hslots : ∀ i b k, f.eval input (.inr (.inl (.slot i b k))) = true ↔
      wireHolds p (.slot i b k))
    (hreg : ∀ j, f.eval input (.inr (.inr j)) = registerEncoding c j)
    (hw : ∀ i, f.eval input (.inl (.inr i)) = w i) (j : WindowRegister n r) :
    (simulate f).eval input (.inr (.inr j)) = registerEncoding (windowRun p c (List.ofFn w)) j := by
  have run (t : ℕ) (ht : t ≤ T) (a : WindowRegister n r) :
      (f.steps layer t).eval input (.inr (.inr a)) =
        registerEncoding (windowRun p c ((List.ofFn w).take t)) a := by
    induction t generalizing a with
    | zero => simpa [windowRun] using hreg a
    | succ t ih =>
      have hlt : t < T := ht
      have hlen : t < (List.ofFn w).length := by simpa using hlt
      rw [Frame.steps_succ, Frame.step_eval, List.take_succ_eq_append_getElem hlen]
      simp only [layer, windowRun, List.foldl_append, List.foldl_cons, List.foldl_nil, List.getElem_ofFn]
      refine registerStepExpr_eval _ _ _ _ p hp _ _ ?_ ?_ ?_ a
      · intro i b k
        simpa only [slotWire, Expr.eval, steps_eval_decoder] using hslots i b k
      · intro i
        exact ih (by omega) i
      · simpa [choiceAt, hlt, Expr.eval, steps_eval_input] using hw ⟨t, hlt⟩
  have hfull : (List.ofFn w).take T = List.ofFn w := List.take_of_length_le (by simp)
  simpa only [simulate, hfull] using run T le_rfl j

private def acceptanceBit : Fin (n + 2) := ⟨1, by omega⟩

private def outputExpr (_ : Unit) : Expr (Slice n T r) :=
  .and (.input (.inr (.inl .valid))) (.input (.inr (.inr (.inl acceptanceBit))))

/-- Circuit output after executing the entire witness and checking that its table was valid. -/
noncomputable def accept (f : Frame σ (Slice n T r)) : Frame σ Unit := (simulate f).step outputExpr

theorem accept_eval_invalid (f : Frame σ (Slice n T r)) (input : σ → Bool)
    (hv : f.eval input (.inr (.inl .valid)) = false) : (accept f).eval input () = false := by
  simp [accept, outputExpr, Expr.eval, simulate, steps_eval_decoder, hv]

theorem accept_eval_valid (f : Frame σ (Slice n T r)) (input : σ → Bool)
    (p : UniversalMachine.Program) (hp : p.extra ≤ n) (c : WindowConfig p.extra r) (w : Fin T → Bool)
    (hv : f.eval input (.inr (.inl .valid)) = true)
    (hslots : ∀ i b k, f.eval input (.inr (.inl (.slot i b k))) = true ↔
      wireHolds p (.slot i b k))
    (hreg : ∀ j, f.eval input (.inr (.inr j)) = registerEncoding c j)
    (hw : ∀ i, f.eval input (.inl (.inr i)) = w i) :
    (accept f).eval input () = decide ((windowRun p c (List.ofFn w)).state.val = 1) := by
  have hv' : (simulate f).eval input (.inr (.inl .valid)) = true :=
    (steps_eval_decoder f input .valid T).trans hv
  simp only [accept, Frame.step_eval, outputExpr, Expr.eval, hv', Bool.true_and]
  exact simulate_eval_register f input p hp c w hslots hreg hw (.inl acceptanceBit)

private theorem layer_size_le (t : ℕ) (a : Slice n T r) :
    (layer t a).size ≤ 1000000 * (n + 2) ^ 2 := by
  rcases a with i | d | j
  · change 1 ≤ 1000000 * (n + 2) ^ 2
    exact Nat.succ_le_of_lt (by positivity)
  · change 1 ≤ 1000000 * (n + 2) ^ 2
    exact Nat.succ_le_of_lt (by positivity)
  · have hc : (choiceAt (n := n) (T := T) (r := r) t).size ≤ 1 := by
      unfold choiceAt
      split <;> rfl
    have h := registerStepExpr_size_le slotWire regWire (choiceAt (T := T) t) 1
      (fun _ _ _ => le_rfl) (fun _ => le_rfl) hc j
    calc
      (layer t (.inr (.inr j))).size ≤ _ := h
      _ = _ := by ring

/-- The simulation has a fixed width, and the output test uses three more circuit nodes. -/
theorem accept_size_le (f : Frame σ (Slice n T r)) :
    (accept f).size ≤ f.size + T * (Fintype.card (Slice n T r) * (1000000 * (n + 2) ^ 2)) + 3 := by
  have hs := Frame.steps_size_le f layer T (1000000 * (n + 2) ^ 2)
    (fun t _ a => layer_size_le t a)
  have ho := Frame.step_size_le (simulate f) outputExpr 3 (fun _ => le_rfl)
  simp only [Fintype.card_unit, Nat.one_mul] at ho
  exact ho.trans (Nat.add_le_add_right hs 3)

end VerifierMachineIteration

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.VerifierMachineSplice
section
/-!
# Substitution of compiled Boolean networks

Feeding all outputs of one circuit block into another takes the disjoint union of their
gate lists. Wires of the second block either select an output of the first block or
reference a gate in the appended list. This allows a verifier to use a compiled subroutine
more than once while sharing intermediate wires within each invocation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierNetwork

open BinPackingGames.Foundations.Complexity.CookLevin

private def renameGate (wire : ℕ → ℕ) : Gate → Gate
  | .const b => .const b
  | .not i => .not (wire i)
  | .and i j => .and (wire i) (wire j)
  | .or i j => .or (wire i) (wire j)

private theorem renameGate_eval (wire : ℕ → ℕ) (g : Gate) (A : ℕ → Bool) :
    (renameGate wire g).eval A = g.eval (A ∘ wire) := by
  cases g <;> rfl

private theorem renameGate_bounded (wire : ℕ → ℕ) (g : Gate) {a b : ℕ}
    (h : g.Bounded a) (hw : ∀ j < a, wire j < b) : (renameGate wire g).Bounded b := by
  cases g with
  | const => trivial
  | not i => exact hw i h
  | and i j => exact ⟨hw i h.1, hw j h.2⟩
  | or i j => exact ⟨hw i h.1, hw j h.2⟩

private def relocate {p n : ℕ} (g : CircuitBatch.Frame p n) (j : ℕ) : ℕ :=
  if h : j < n then g.wires ⟨j, h⟩ else p + g.fragment.gates.length + (j - n)

private theorem relocate_lt {p n : ℕ} (g : CircuitBatch.Frame p n) {i j : ℕ}
    (hj : j < n + i) : relocate g j < p + g.fragment.gates.length + i := by
  unfold relocate
  split
  · next h => exact lt_of_lt_of_le (g.wires ⟨j, h⟩).isLt (Nat.le_add_right _ _)
  · omega

private theorem relocate_ordered {p n : ℕ} (g : CircuitBatch.Frame p n)
    (f : CircuitBatch.Fragment n) :
    Ordered (p + g.fragment.gates.length) (f.gates.map (renameGate (relocate g))) := by
  intro i hi
  have hi' : i < f.gates.length := by simpa using hi
  rw [List.getElem_map]
  exact renameGate_bounded _ _ (f.ordered i hi') (fun _ hj => relocate_lt g hj)

private def spliceCore {p n m : ℕ} (f : CircuitBatch.Frame n m)
    (g : CircuitBatch.Frame p n) : CircuitBatch.Frame p m where
  fragment := g.fragment.append (f.fragment.gates.map (renameGate (relocate g)))
    (relocate_ordered g f.fragment)
  wires := fun i => ⟨relocate g (f.wires i), by
    simpa [CircuitBatch.Fragment.append, Nat.add_assoc] using relocate_lt g (f.wires i).isLt⟩

private theorem spliceCore_eval {p n m : ℕ} (f : CircuitBatch.Frame n m)
    (g : CircuitBatch.Frame p n) (x : Fin p → Bool) (i : Fin m) :
    (spliceCore f g).eval x i = f.eval (g.eval x) i := by
  let A := (spliceCore f g).fragment.evalWires x
  let gs := f.fragment.gates.map (renameGate (relocate g))
  have hc : Consistent (p + g.fragment.gates.length) gs A :=
    ((consistent_append p g.fragment.gates gs A).mp
      ((spliceCore f g).fragment.evalWires_consistent x)).2
  have hf : Consistent n f.fragment.gates (A ∘ relocate g) := by
    intro k hk
    have h := hc k (by simpa [gs] using hk)
    simp only [gs, List.getElem_map, renameGate_eval] at h
    simpa [Function.comp_apply, relocate] using h
  have hx : ∀ j < n, inputEnv (g.eval x) j = (A ∘ relocate g) j := by
    intro j hj
    simp only [inputEnv, dite_eq_left hj, Function.comp_apply, relocate]
    exact (g.fragment.evalWires_append_old gs (relocate_ordered g f.fragment) x
      (g.wires ⟨j, hj⟩) (g.wires ⟨j, hj⟩).isLt).symm
  exact (run_unique n f.fragment.gates _ _ f.fragment.ordered hf hx _ (f.wires i).isLt).symm

namespace Frame

variable {σ τ ρ : Type*} [Fintype σ] [Fintype τ] [Fintype ρ]

/-- Substitute a compiled network for the free inputs of another. -/
def subst (f : Frame σ τ) (g : Frame ρ σ) : Frame ρ τ :=
  ⟨spliceCore f.core g.core⟩

@[simp] theorem subst_size (f : Frame σ τ) (g : Frame ρ σ) :
    (f.subst g).size = g.size + f.size := by
  simp [subst, size, spliceCore, CircuitBatch.Fragment.append]

@[simp] theorem subst_eval (f : Frame σ τ) (g : Frame ρ σ) (x : ρ → Bool) (i : τ) :
    (f.subst g).eval x i = f.eval (g.eval x) i := by
  simp [subst, eval, spliceCore_eval, Function.comp_def]

end Frame
end VerifierNetwork

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.OracleCNFExpr
section
/-! # Boolean expressions for the coefficient oracle's CNF

Each clause becomes a disjunction of its signed input flags. Negating the
disjunction of failed clauses enforces their conjunction, including the empty
formula and formulas containing empty clauses.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace OracleCNFExpr

open HardnessCNF
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

variable {W : Type*} {k : ℕ}

private def lit (wire : Fin k → W) (l : Literal k) : Expr W :=
  if l.2 then .input (wire l.1) else .not (.input (wire l.1))

private def clause (wire : Fin k → W) (c : List (Literal k)) : Expr W :=
  Expr.disjoin (c.map (lit wire))

/-- Expression testing the CNF on the indicated wires of a larger Boolean frame. -/
def formula (wire : Fin k → W) (φ : CNF k) : VerifierNetwork.Expr W :=
  .not (Expr.disjoin (φ.map (fun c => .not (clause wire c))))

private theorem eval_lit (wire : Fin k → W) (x : W → Bool) (l : Literal k) :
    (lit wire l).eval x = true ↔ x (wire l.1) = l.2 := by
  rcases l with ⟨i, b⟩
  cases b <;> simp [lit, Expr.eval]

private theorem eval_clause (wire : Fin k → W) (x : W → Bool) (c : List (Literal k)) :
    (clause wire c).eval x = true ↔ ∃ l ∈ c, x (wire l.1) = l.2 := by
  rw [clause, Expr.eval_disjoin_true]
  constructor
  · rintro ⟨e, he, hv⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp he
    exact ⟨l, hl, (eval_lit wire x l).mp hv⟩
  · rintro ⟨l, hl, hv⟩
    exact ⟨lit wire l, List.mem_map.mpr ⟨l, hl, rfl⟩, (eval_lit wire x l).mpr hv⟩

private theorem eval_not_true (x : W → Bool) (e : Expr W) :
    (Expr.not e).eval x = true ↔ ¬ e.eval x = true := by
  cases h : e.eval x <;> simp [Expr.eval, h]

theorem formula_eval_iff (wire : Fin k → W) (φ : CNF k) (x : W → Bool) :
    (formula wire φ).eval x = true ↔ Satisfies φ (x ∘ wire) := by
  simp [formula, eval_not_true, Expr.eval_disjoin_true, eval_clause, Satisfies]

private theorem clause_size_le (wire : Fin k → W) (c : List (Literal k)) :
    (clause wire c).size ≤ 3 * c.length + 1 := by
  have h := Expr.size_disjoin_le (c.map (lit wire)) 2 (by
    rintro e he
    obtain ⟨⟨i,b⟩, _, rfl⟩ := List.mem_map.mp he
    cases b <;> simp [lit, Expr.size])
  simpa [clause, Nat.mul_comm] using h

/-- The expression has linear size in the number of literals and clauses. -/
theorem formula_size_le (wire : Fin k → W) (φ : CNF k) :
    (formula wire φ).size ≤ 3 * literalCount φ + 3 * φ.length + 2 := by
  induction φ with
  | nil => simp [formula, Expr.disjoin, Expr.size, literalCount]
  | cons c φ ih =>
    have h := clause_size_le wire c
    simp only [formula, List.map_cons, Expr.disjoin, Expr.size, literalCount, List.sum_cons,
      List.length_cons] at ih ⊢
    omega

end OracleCNFExpr

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.OracleBinaryTarget
section
/-!
# Comparing a queried exponent against a count register

One static Boolean expression per possible count compares the query's binary
digits with the fixed count. Values exceeding the number of available flags
therefore produce a zero target row and are rejected by the row-count circuit.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace OracleBinaryTarget

open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

variable {V : Type*} {w : ℕ}

private def mismatch (wire : Fin w → V) (j : ℕ) (i : Fin w) : Expr V :=
  if j.testBit i.val then .not (.input (wire i)) else .input (wire i)

/-- Boolean equality test between the wired binary word and the natural-number target,
returning false when the target exceeds the word's range. -/
def expr (wire : Fin w → V) (j : ℕ) : Expr V :=
  if j < 2 ^ w then .not (Expr.disjoin ((List.finRange w).map (mismatch wire j)))
  else .const false

private theorem mismatch_eval (wire : Fin w → V) (j : ℕ) (i : Fin w) (x : V → Bool) :
    (mismatch wire j i).eval x = true ↔ x (wire i) ≠ j.testBit i.val := by
  cases h : j.testBit i.val <;> cases h' : x (wire i) <;> simp [mismatch, Expr.eval, h, h']

theorem expr_eval (wire : Fin w → V) (j z : ℕ) (hz : z < 2 ^ w) (x : V → Bool)
    (hx : ∀ i, x (wire i) = z.testBit i.val) : (expr wire j).eval x = decide (z = j) := by
  apply Bool.eq_iff_iff.mpr
  by_cases hj : j < 2 ^ w
  · simp only [expr, hj, ite_true, Expr.eval, Bool.not_eq_true', decide_eq_true_eq]
    rw [Bool.eq_false_iff]
    simp only [ne_eq, Expr.eval_disjoin_true, List.mem_map, List.mem_finRange, true_and,
      exists_exists_eq_and, mismatch_eval, not_exists, not_not, hx]
    constructor
    · intro h
      apply Nat.eq_of_testBit_eq
      intro t
      by_cases ht : t < w
      · exact h ⟨t, ht⟩
      · have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt ht)
        rw [Nat.testBit_eq_false_of_lt (hz.trans_le hp), Nat.testBit_eq_false_of_lt (hj.trans_le hp)]
    · rintro rfl
      exact fun _ ↦ rfl
  · have hne : z ≠ j := by omega
    simp [expr, hj, hne, Expr.eval]

theorem expr_size_le (wire : Fin w → V) (j : ℕ) : (expr wire j).size ≤ w * 3 + 2 := by
  unfold expr
  split
  · have h := Expr.size_disjoin_le ((List.finRange w).map (mismatch wire j)) 2 (by
      intro e he
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
      unfold mismatch
      split <;> simp [Expr.size])
    simp only [List.length_map, List.length_finRange] at h
    change _ + 1 ≤ _
    omega
  · change 1 ≤ _
    omega

end OracleBinaryTarget

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.VerifierMachine
section
/-!
# Boolean circuits for the coefficient verifier

The input consists of the word and one choice bit per clock tick. The first circuit
decodes the transition table from the word. The next layer initializes the tape windows,
and the simulation applies one transition per choice bit. This gives a polynomial-size
Boolean verifier for the coefficients in equation (1.1).
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace VerifierMachine

open UniversalMachine VerifierMachineDecode VerifierMachineIteration VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit (Expr.eval Expr.size)

private abbrev Inputs (n T : ℕ) := Fin n ⊕ Fin T
private abbrev Decoded (n T : ℕ) := Inputs n T ⊕ DecoderWire n

private noncomputable def parseInputs (n T : ℕ) : Frame (Inputs n T) (Decoded n T) :=
  ((decoder n).subst (Frame.initial Sum.inl)).withInput

private def initExpr (n T : ℕ) : Slice n T T → Expr (Decoded n T)
  | .inl i => .input (.inl i)
  | .inr (.inl d) => .input (.inr d)
  | .inr (.inr j) => initialRegisterExpr (fun i => .inl (.inl i)) (.inr .empty) j

private noncomputable def initialFrame (n T : ℕ) : Frame (Inputs n T) (Slice n T T) :=
  (parseInputs n T).step (initExpr n T)

private theorem wordInputs_eval {n T : ℕ} (x : Fin n → Bool) (w : Fin T → Bool) :
    (Frame.initial Sum.inl : Frame (Inputs n T) (Fin n)).eval (Sum.elim x w) = x := by
  funext i
  simp

private theorem initialize_decoder {n T : ℕ} (x : Fin n → Bool) (w : Fin T → Bool)
    (d : DecoderWire n) :
    (initialFrame n T).eval (Sum.elim x w) (.inr (.inl d)) = (decoder n).eval x d := by
  simp [initialFrame, initExpr, Expr.eval, parseInputs, wordInputs_eval]

private theorem initialize_size_le (n T : ℕ) :
    (initialFrame n T).size ≤ (decoder n).size + Fintype.card (Slice n T T) * 2 := by
  have h := Frame.step_size_le (parseInputs n T) (initExpr n T) 2 (by
    rintro (i | d | j)
    · exact Nat.le_succ _
    · exact Nat.le_succ _
    · dsimp only [initExpr]
      exact initialRegisterExpr_size_le _ _ j)
  simpa [initialFrame, parseInputs] using h

/-- The final Boolean circuit checks that the literal program is valid and that its
canonical path choices end in acceptance after the universal clock. -/
noncomputable def verifierFrame (n : ℕ) : Frame (Inputs n (n ^ clockExponent)) Unit :=
  accept (initialFrame n (n ^ clockExponent))

theorem verifierFrame_eval {n : ℕ} (x : Fin n → Bool)
    (w : Fin (n ^ clockExponent) → Bool) :
    (verifierFrame n).eval (Sum.elim x w) () = verifiesInput x w := by
  let T := n ^ clockExponent
  unfold verifierFrame
  simp only [verifiesInput]
  cases hd : decode (List.ofFn x) with
  | none =>
    apply accept_eval_invalid
    rw [initialize_decoder, Bool.eq_false_iff]
    simp [decoder_eval_iff, hd]
  | some p =>
    have hv (q : DecoderWire n) : (decoder n).eval x q = true ↔ wireHolds p q := by
      simp [decoder_eval_iff, hd]
    have hp : p.extra ≤ n := by simpa using decoded_extra_le_length hd
    rw [accept_eval_valid (initialFrame n T) (Sum.elim x w) p hp (windowInitial p T x) w]
    · exact windowRun_acceptsChoices p T T le_rfl x w
    · rw [initialize_decoder, hv]
      trivial
    · intro i b k
      rw [initialize_decoder, hv]
    · intro j
      rw [initialFrame, Frame.step_eval]
      dsimp only [initExpr]
      apply initialRegisterExpr_eval _ _ _ x p
      · intro i
        simp [parseInputs]
      · simp only [parseInputs, Frame.withInput_eval_inr, Frame.subst_eval, wordInputs_eval]
        exact Bool.eq_iff_iff.mpr (by simpa [wireHolds] using hv .empty)
    · intro i
      simp [initialFrame, initExpr, Expr.eval, parseInputs]

/-- Size of the compiled verifier, counting binary AND and unary NOT gates. -/
noncomputable def verifierSize (n : ℕ) := (verifierFrame n).circuitSize ()

/-- The single-output Boolean circuit on the input bits and its canonical path-choice bits. -/
noncomputable def verifierCircuit (n : ℕ) :
    BooleanTranscript.Circuit (Fin n ⊕ Fin (n ^ clockExponent)) (verifierSize n) :=
  (verifierFrame n).circuit ()

theorem verifierCircuit_eval {n : ℕ} (x : Fin n → Bool)
    (w : Fin (n ^ clockExponent) → Bool) :
    (verifierCircuit n).eval (Sum.elim x w) = verifiesInput x w :=
  (Frame.circuit_eval ..).trans (verifierFrame_eval x w)

theorem verifierFrame_polynomiallyBounded : PolynomiallyBounded (fun n => (verifierFrame n).size) := by
  let t (n : ℕ) := n ^ clockExponent
  have ht : PolynomiallyBounded t := PolynomiallyBounded.id.pow _
  have h₂ : PolynomiallyBounded (fun n => n + 2) := PolynomiallyBounded.id.add (.const 2)
  have hcard : PolynomiallyBounded (fun n => Fintype.card (Slice n (t n) (t n))) := by
    simp only [card_slice]
    have table := (PolynomiallyBounded.const 2).add
      (((((PolynomiallyBounded.const 9).mul .id).mul (.const 2)).mul h₂).mul (.const 81))
    have cells := ((PolynomiallyBounded.const 2).mul ht).add (.const 1)
    have tapes := (PolynomiallyBounded.const 2).mul (cells.mul (.const 3))
    exact (PolynomiallyBounded.id.add ht).add (table.add (h₂.add tapes))
  have hdecode := (PolynomiallyBounded.const 6000000000).mul (PolynomiallyBounded.succ.pow 9)
  have hinit : PolynomiallyBounded (fun n => (initialFrame n (t n)).size) :=
    (hdecode.add (hcard.mul (.const 2))).of_le (fun n => (initialize_size_le n (t n)).trans
      (Nat.add_le_add_right (decoder_size_le n) _))
  have hstep := (PolynomiallyBounded.const 1000000).mul (h₂.pow 2)
  exact
    ((hinit.add (ht.mul (hcard.mul hstep))).add (.const 3)).of_le
      (fun n => accept_size_le (initialFrame n (t n)))

theorem verifierSize_polynomiallyBounded : PolynomiallyBounded verifierSize :=
  ((PolynomiallyBounded.const 4).mul verifierFrame_polynomiallyBounded).of_le
    (fun n => (verifierFrame n).circuitSize_le ())

end VerifierMachine

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.UniversalCountAdvice
section
/-!
# The circuit advice for the integer coefficient of the paired family

The same advice program verifies every input and candidate path of a given
length. It simulates the decoded machine on the full input, including its own
prefix, using the canonical zero-padded choices. The deterministic enumeration
thus computes the integer coefficient before reduction into any field.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalCountStack

open RAMTape TapeWord VerifierMachine

/-- The gate instructions for checking a canonical path of the universal machine on an input of
length n, shared by every input and candidate path of that length. -/
noncomputable def verifierProgram (n : ℕ) := AdviceCircuit.compile (verifierCircuit n)

theorem verifierProgram_run {n : ℕ} (x : Fin n → Bool) (bits : Fin (n^clockExponent) → Bool) :
    ∃ tail, AdviceCircuit.run (verifierProgram n) (AdviceCircuit.inputs x bits) =
      some (verifiesInput x bits :: tail) := by
  simpa only [verifierProgram, verifierCircuit_eval] using
    AdviceCircuit.compile_run (verifierCircuit n) x bits

theorem verifierProgram_advice_polynomial :
    PolynomiallyBounded (fun n => (AdviceCircuit.encode (verifierProgram n)).length) := by
  have hs := verifierSize_polynomiallyBounded
  have hsum := (((hs.add .id).add (PolynomiallyBounded.id.pow clockExponent)).add (.const 2))
  exact ((hs.add (.const 2)).mul (((PolynomiallyBounded.const 2).mul hsum).add (.const 3))).of_le
    (fun n => AdviceCircuit.compile_size (verifierCircuit n))

/-- The raw integer count fits even when every path branches and accepts. -/
theorem acceptingCount_le {n : ℕ} (x : Fin n → Bool) : acceptingCount x ≤ 2^(n^clockExponent) := by
  rw [acceptingCount_eq_card_witnesses]
  simpa using Finset.card_le_card (Finset.filter_subset _ (Finset.univ : Finset (Fin (n^clockExponent) → Bool)))

/-- Reading the final stack as a natural number retains the entire path count. -/
theorem count_digits_value {n : ℕ} (x : Fin n → Bool) :
    value (digits (n^clockExponent + 1) (acceptingCount x)) = acceptingCount x := by
  rw [value_digits, Nat.mod_eq_of_lt]
  have := acceptingCount_le x
  rw [pow_succ]
  have : 0 < 2^(n^clockExponent) := pow_pos (by decide) _
  omega

end UniversalCountStack

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.UniversalCountQuery
section
/-!
# Executable coefficient queries for the universal path-count family

The coefficient query uses one fixed finite bit-stack control for all lengths.
Its only circuit-specific input is the unary-addressed gate stream. The final
binary count includes all and only accepting canonical choices. Both its width
and the maximum height of every intermediate stack are polynomial in the
length for the concrete coefficient verifier.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalCountStack

open RAMTape VerifierMachine
open AdviceCountAdapter (AuxPort verify)

/-- A fixed stack routine that enumerates all witnesses of the advised Boolean circuit and
returns their accepting count in binary. -/
abbrev countCircuit := enumerate verify.body

variable {u w g : ℕ}

/-- Instruction budget per candidate witness, including the ripple counters. -/
def perChoice (c : BooleanTranscript.Circuit (Fin u ⊕ Fin w) g) : ℕ :=
  32 * ((AdviceCircuit.encode (AdviceCircuit.compile c)).length + (AdviceCircuit.compile c).length +
    u + w + 1) + 8*w + 9

/-- Space per stack, measured at every instruction of the full count. -/
def stackLimit (c : BooleanTranscript.Circuit (Fin u ⊕ Fin w) g) : ℕ :=
  max (max u (AdviceCircuit.encode (AdviceCircuit.compile c)).length) (w+1) + perChoice c

/-- Install the advice and query, leaving the verifier's work ports empty. -/
def scalarInputs (c : BooleanTranscript.Circuit (Fin u ⊕ Fin w) g) (x : Fin u → Bool) : Stacks AuxPort :=
  AdviceCountAdapter.inputs (List.ofFn x) (AdviceCircuit.encode (AdviceCircuit.compile c))

/-- One uniform machine counts satisfying witnesses of any topologically ordered
Boolean circuit supplied on its advice port. Its control and number of stacks
are independent of all circuit parameters. -/
theorem countCircuit_runs (c : BooleanTranscript.Circuit (Fin u ⊕ Fin w) g) (x : Fin u → Bool) :
    ∃ t ≤ 2^w * perChoice c, SpaceRun countCircuit.standalone (stackLimit c) t
      (some countCircuit.entry) (bank (scalarInputs c x) (digits w 0) (digits (w+1) 0) [] []) none
      (bank (scalarInputs c x) (digits w 0) (digits (w+1) (∑ bits, (c.eval (Sum.elim x bits)).toNat)) [] []) := by
  let p := AdviceCircuit.compile c
  let a := AdviceCircuit.encode p
  let B := 32 * (a.length + p.length + u + w + 1)
  apply enumerate_runs (B := B) (A := max u a.length)
  · intro k
    cases k with
    | query => change (List.ofFn x).length ≤ max u a.length; simp
    | advice => exact le_max_right ..
    | vmStream | vmValues | vmScratch | vmResult | copyTmp => exact Nat.zero_le _
  · intro bits count _
    obtain ⟨tail, h⟩ := AdviceCircuit.compile_run c x bits
    obtain ⟨t, ht, hr⟩ := AdviceCountAdapter.verify_runs p (List.ofFn x) (List.ofFn bits) count h
    exact ⟨t, by simpa only [B, a, List.length_ofFn] using ht, hr⟩

private theorem sum_verifier_eval {n : ℕ} (x : Fin n → Bool) :
    (∑ bits, ((verifierCircuit n).eval (Sum.elim x bits)).toNat) = acceptingCount x := by
  have h := acceptingCount_eq_sum_witnesses (R := ℕ) x
  simp only [Nat.cast_id] at h
  rw [h]
  refine Finset.sum_congr rfl fun bits _ => ?_
  rw [verifierCircuit_eval]
  cases verifiesInput x bits <;> rfl

/-- The §8.1 constant-term oracle for the polynomial family (1.1), including
malformed input prefixes and early accepting halts. No interpreter assumptions
are required. The exact integer output is read by `count_digits_value`. -/
theorem coefficient_query_runs {n : ℕ} (x : Fin n → Bool) :
    ∃ t ≤ 2^(n^clockExponent) * perChoice (verifierCircuit n),
      SpaceRun countCircuit.standalone (stackLimit (verifierCircuit n)) t (some countCircuit.entry)
        (bank (scalarInputs (verifierCircuit n) x) (digits (n^clockExponent) 0)
          (digits (n^clockExponent+1) 0) [] []) none
        (bank (scalarInputs (verifierCircuit n) x) (digits (n^clockExponent) 0)
          (digits (n^clockExponent+1) (acceptingCount x)) [] []) := by
  simpa only [sum_verifier_eval] using countCircuit_runs (verifierCircuit n) x

private theorem perChoice_polynomial :
    PolynomiallyBounded (fun n => perChoice (verifierCircuit n)) := by
  have hsize := verifierProgram_advice_polynomial
  have ht := PolynomiallyBounded.id.pow clockExponent
  have hp := verifierSize_polynomiallyBounded.add (.const 2)
  simp only [perChoice, AdviceCircuit.compile_length]
  exact (((PolynomiallyBounded.const 32).mul
    ((((hsize.add hp).add .id).add ht).add (.const 1))).add ((PolynomiallyBounded.const 8).mul ht)).add (.const 9)

/-- The entire physical bit-stack bank uses polynomial space, since the
program has a fixed finite number of ports. -/
theorem coefficient_query_space :
    PolynomiallyBounded (fun n => stackLimit (verifierCircuit n)) := by
  have ht := PolynomiallyBounded.id.pow clockExponent
  have hsize := verifierProgram_advice_polynomial
  refine ((((PolynomiallyBounded.id.add hsize).add (ht.add (.const 1))).add perChoice_polynomial)).of_le ?_
  intro n
  dsimp only [stackLimit, verifierProgram]
  omega

/-- A single polynomial exponent bounds the entire running time over all query words. -/
theorem coefficient_query_time : ∃ e : ℕ → ℕ, PolynomiallyBounded e ∧ ∀ n,
    2^(n^clockExponent) * perChoice (verifierCircuit n) ≤ 2^(e n) := by
  refine ⟨_, (PolynomiallyBounded.id.pow clockExponent).add perChoice_polynomial, fun n => ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul_left _ (Nat.lt_pow_self (by decide : 1 < 2)).le

end UniversalCountStack

end VPVNP
end Computability
end OAI
end
