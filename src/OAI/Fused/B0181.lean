-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0158b
import OAI.Computability.VPVNP.AdviceCircuitCompiler
import OAI.Fused.B0137
import OAI.Computability.VPVNP.RAMTapeSuccessorRecord
import OAI.Fused.B0159x0
import OAI.Fused.B0157
import OAI.Fused.B0074x0
import OAI.Fused.B0161
import Mathlib.Data.Fintype.Sigma
import OAI.Fused.B0010

-- SOURCE OAI.Computability.VPVNP.AdviceCountAdapter
section
/-! # Using the circuit-advice interpreter as a counting verifier

Each invocation copies the persistent advice, query, and current witness into
the interpreter's work stacks. After evaluation it transfers just the designated
output to the enumeration flag and empties the valuation stack. This restores
the state required for the next witness without copying the count itself.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AdviceCountAdapter

open UniversalCountStack AdviceCircuit

/-- Ports for the persistent query and advice, the circuit interpreter’s work stacks, and the
scratch stack used to copy its inputs. -/
inductive AuxPort where
  | query | advice | vmStream | vmValues | vmScratch | vmResult | copyTmp
  deriving DecidableEq

instance : Fintype AuxPort := derive_fintype% _

/-- The witness counter’s ports extended by the query, advice, and working stacks for the
Boolean circuit verifier. -/
abbrev Port := UniversalCountStack.Port AuxPort

private def workspace (query advice stream values : List Bool) : Stacks AuxPort
  | .query => query
  | .advice => advice
  | .vmStream => stream
  | .vmValues => values
  | _ => []

/-- Persistent strings with every private work stack empty. -/
def inputs (query advice : List Bool) : Stacks AuxPort := workspace query advice [] []

private def vmPort : AdviceBitLookup.Port → Port
  | .stream => .aux .vmStream
  | .values => .aux .vmValues
  | .scratch => .aux .vmScratch
  | .result => .aux .vmResult

private theorem vmPort_injective : Function.Injective vmPort := by
  intro x y h
  cases x <;> cases y <;> simp_all [vmPort]

private def copy (src dst : Port) : FiniteRoutine Port :=
  SuccessorFields.prependCopy src dst (.aux .copyTmp)

private def pushValue (bit : Bool) : FiniteRoutine Port :=
  FiniteRoutine.ofRoutine (Routine.push (.aux .vmValues) bit)

private def prepare : FiniteRoutine Port :=
  ((((copy (.aux .advice) (.aux .vmStream)).followedBy (copy .choice (.aux .vmValues))).followedBy
    (copy (.aux .query) (.aux .vmValues))).followedBy (pushValue true)).followedBy (pushValue false)

/-- The verifier called by `UniversalCountStack.enumerate`. -/
def verify : FiniteRoutine Port :=
  (prepare.followedBy (AdviceInterpreter.routine.onPorts vmPort)).followedBy
    (AdviceReturnBit.takeTopAndClear (.aux .vmValues) .flag)

private abbrev bankState (q a c t x v flag : List Bool) : Stacks Port :=
  bank (workspace q a x v) c t [] flag

private theorem update_stream (q a c t x v f xs : List Bool) :
    Function.update (bankState q a c t x v f) (.aux .vmStream) xs = bankState q a c t xs v f := by
  funext p
  cases p with
  | aux j => cases j <;> simp [bankState, bank, workspace, Function.update]
  | _ => simp [bankState, bank, Function.update]

private theorem update_values (q a c t x v f xs : List Bool) :
    Function.update (bankState q a c t x v f) (.aux .vmValues) xs = bankState q a c t x xs f := by
  funext p
  cases p with
  | aux j => cases j <;> simp [bankState, bank, workspace, Function.update]
  | _ => simp [bankState, bank, Function.update]

private theorem update_flag (q a c t x v f xs : List Bool) :
    Function.update (bankState q a c t x v f) .flag xs = bankState q a c t x v xs := by
  funext p
  cases p <;> simp [bankState, bank, Function.update]

private theorem prepare_runs (q a c t : List Bool) :
    prepare.Runs (5 * (a.length + c.length + q.length) + 8) (bankState q a c t [] [] [])
      (bankState q a c t a (false :: true :: (q ++ c)) []) := by
  have ha := SuccessorFields.prependCopy_runs (K := Port) (.aux .advice) (.aux .vmStream)
    (.aux .copyTmp) (by decide) (by decide) (by decide) (bankState q a c t [] [] []) rfl
  have hc := SuccessorFields.prependCopy_runs (K := Port) .choice (.aux .vmValues)
    (.aux .copyTmp) (by decide) (by decide) (by decide) (bankState q a c t a [] []) rfl
  have hq := SuccessorFields.prependCopy_runs (K := Port) (.aux .query) (.aux .vmValues)
    (.aux .copyTmp) (by decide) (by decide) (by decide) (bankState q a c t a c []) rfl
  have push (v : List Bool) (b : Bool) : (pushValue b).Runs 1 (bankState q a c t a v [])
      (bankState q a c t a (b :: v) []) := by
    have step := Routine.runs_push (.aux .vmValues : Port) b (bankState q a c t a v [])
    rw [update_values] at step
    exact step
  rw [update_stream] at ha
  rw [update_values] at hc hq
  change (copy (.aux .advice) (.aux .vmStream)).Runs (5 * a.length + 2) _
    (bankState q a c t (a ++ []) [] []) at ha
  change (copy .choice (.aux .vmValues)).Runs (5 * c.length + 2) _
    (bankState q a c t a (c ++ []) []) at hc
  change (copy (.aux .query) (.aux .vmValues)).Runs (5 * q.length + 2) _
    (bankState q a c t a (q ++ c) []) at hq
  rw [List.append_nil] at ha hc
  have result := (((ha.followedBy hc).followedBy hq).followedBy (push _ true)).followedBy (push _ false)
  rw [show 5 * (a.length + c.length + q.length) + 8 =
    (5*a.length + 2) + (5*c.length + 2) + (5*q.length + 2) + 1 + 1 by omega]
  exact result

/-- A successful advice program returns its first valuation bit to the flag,
restoring the complete persistent input and both counter registers. -/
theorem verify_runs (p : List Instruction) (query choice total : List Bool)
    {ok : Bool} {tail : List Bool}
    (hu : run p (false :: true :: (query ++ choice)) = some (ok :: tail)) :
    ∃ ticks ≤ 32 * ((encode p).length + p.length + query.length + choice.length + 1),
      verify.Runs ticks (bank (inputs query (encode p)) choice total [] [])
        (bank (inputs query (encode p)) choice total [] [ok]) := by
  let a := encode p
  let v := false :: true :: (query ++ choice)
  obtain ⟨u, htime, hv⟩ := AdviceInterpreter.routine_runs p v (ok :: tail) hu
  have hvm : (AdviceInterpreter.routine.onPorts vmPort).Runs u
      (bankState query a choice total a v []) (bankState query a choice total [] (ok :: tail) []) := by
    apply FiniteRoutine.runs_onPorts_framed _ vmPort_injective hv
    · intro j; cases j <;> rfl
    · intro j; cases j <;> rfl
    · intro j hj
      cases j with
      | aux i => cases i <;> first | rfl | exact (hj .stream rfl).elim | exact (hj .values rfl).elim
      | _ => rfl
  have hout := AdviceReturnBit.takeTopAndClear_runs (K := Port) (src := .aux .vmValues)
    (dst := .flag) (by decide) (bankState query a choice total [] (ok :: tail) []) ok tail rfl
  rw [update_values, update_flag] at hout
  have hh := ((prepare_runs query a choice total).followedBy hvm).followedBy hout
  refine ⟨_, ?_, hh⟩
  have hlen := AdviceCircuit.length_run hu
  simp only [List.length_cons, List.length_append] at hlen
  dsimp only [a]
  omega

end RAMTape.AdviceCountAdapter

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSiteTerminal
section
/-!
# Terminal predecessor check on the actual sorted site tapes

The address selects the missing-edge cases. The record scan adds its verdict
to the list of flags produced by the sort. A final linear pass halts with the
conjunction of all of these flags, including after a failed comparison.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SiteTerminal

open BurstRAM Boundary RAMBoundary

variable {K : Type} [DecidableEq K]

private def branch (ports : Boundary.Port → K) (flags : K) (outgoing incoming : Bool) : FiniteRoutine K :=
  FiniteRoutine.ofRoutine ({
    entry := .start
    code
      | .done b => .push flags b none
      | q => (Boundary.code incoming outgoing q).rename ports some
  } : Routine K Boundary.Phase)

private noncomputable def after (ports : Boundary.Port → K) (s : Stacks K) (hp hs : Bool)
    {w : ℕ} (previous sent : RawSlot w) (xs : List (RawSlot w)) : Stacks K :=
  let last := (rows previous xs (hp || (recordBytes previous).all (!·))).1
  installStacks ports s (store [] (recordBytes (if hs then sent else last)) [] (List.replicate w true) [] [] [])

/-- Prepare the final sorted block, the predecessor and sent boundary records, a unary
word-width counter and one marker per slot for the boundary scan. -/
def inputs {w : ℕ} (previous sent : RawSlot w) (xs : List (RawSlot w)) : Stacks Boundary.Port :=
  store (blockBytes xs) (recordBytes previous) (recordBytes sent) (List.replicate w true) [] []
    (List.replicate xs.length true)

private theorem branch_runs (ports : Boundary.Port → K) (hi : Function.Injective ports) (flags : K)
    (hf : ∀ j, ports j ≠ flags) (hp hs : Bool) (s : Stacks K) {w : ℕ} (prev sent : RawSlot w)
    (xs : List (RawSlot w)) (hb : ∀ j, s (ports j) = inputs prev sent xs j) :
    (branch ports flags hs hp).Runs (Boundary.work hp hs xs.length w+1) s
      (Function.update (after ports s hp hs prev sent xs) flags
        (decision hp hs prev sent xs :: s flags)) := by
  let r := (branch ports flags hs hp).body
  have h := (Boundary.runs hp hs prev sent xs).lift ports hi some s (target := r.standalone)
    (by intro q hq; cases q <;> first | rfl | contradiction)
  have hin := installStacks_eq hi s (inputs prev sent xs) hb
  change StackRuns r.standalone _ (some .start) (installStacks ports s (inputs prev sent xs))
    (some (.done (decision hp hs prev sent xs))) (after ports s hp hs prev sent xs) at h
  rw [hin] at h
  have endFlag : after ports s hp hs prev sent xs flags = s flags := installStacks_outside _ _ hf
  have push := StackStep.push (s := after ports s hp hs prev sent xs) (code := r.standalone)
    (q := some (.done (decision hp hs prev sent xs)))
    (show r.standalone (some (.done _)) = .push flags (decision hp hs prev sent xs) none from rfl)
  rw [endFlag] at push
  exact h.trans (.cons push (.nil ..))

private def verdicts (flags : K) : FiniteRoutine K :=
  FiniteRoutine.ofRoutine ({
    entry := none
    code
      | none => .pop flags fun bit => some (if bit.isNone then some true else
          if bit = some true then none else some false)
      | some b => .halt b
  } : Routine K (Option Bool))

private theorem verdicts_count (flags : K) (c : ℕ → Stacks K → ℕ) (extra : ℕ)
    (xs : List Bool) (s : Stacks K) (hf : s flags = xs) :
    (verdicts flags).body.count c (extra+xs.length+2) s = (xs.all id).toNat := by
  induction xs generalizing s extra with
  | nil =>
    change (verdicts flags).body.countFrom c ((extra+1)+1) (some none) s = 1
    change (verdicts flags).body.countFrom c (extra+1) (some (if (s flags).head?.isNone then some true else
      if (s flags).head? = some true then none else some false)) _ = _
    rw [hf]; rfl
  | cons b xs ih =>
    rw [List.length_cons, show extra+(xs.length+1)+2 = (extra+xs.length+2)+1 by omega]
    change (verdicts flags).body.countFrom c ((extra+xs.length+2)+1) (some none) s = _
    change (verdicts flags).body.countFrom c (extra+xs.length+2) (some (if (s flags).head?.isNone then
      some true else if (s flags).head? = some true then none else some false))
      (Function.update s flags (s flags).tail) = _
    rw [hf]
    cases b with
    | false => rfl
    | true => exact ih extra (Function.update s flags xs) (Function.update_self ..)

private theorem verdicts_total (flags : K) (c : ℕ → Stacks K → Prop) (extra : ℕ)
    (xs : List Bool) (s : Stacks K) (hf : s flags = xs) :
    (verdicts flags).body.AllStops c (extra+xs.length+2) s := by
  induction xs generalizing s extra with
  | nil =>
    change (verdicts flags).body.AllStopsFrom c ((extra+1)+1) (some none) s
    change (verdicts flags).body.AllStopsFrom c (extra+1) (some (if (s flags).head?.isNone then some true else
      if (s flags).head? = some true then none else some false)) _
    rw [hf]; trivial
  | cons b xs ih =>
    rw [List.length_cons, show extra+(xs.length+1)+2 = (extra+xs.length+2)+1 by omega]
    change (verdicts flags).body.AllStopsFrom c ((extra+xs.length+2)+1) (some none) s
    change (verdicts flags).body.AllStopsFrom c (extra+xs.length+2) (some (if (s flags).head?.isNone then
      some true else if (s flags).head? = some true then none else some false))
      (Function.update s flags (s flags).tail)
    rw [hf]
    cases b with
    | false => trivial
    | true => exact ih extra (Function.update s flags xs) (Function.update_self ..)

/-- Use the site address to choose the endpoint checks, scan the sorted records, then halt with
the conjunction of the scan verdict and the accumulated sort flags. -/
def routine (ports : Boundary.Port → K) (addr tmp flags : K) : FiniteRoutine K :=
  (SuccessorEnds.dispatch addr tmp (branch ports flags)).followedBy (verdicts flags)

/-- Tick allowance for selecting the endpoint case, checking the sorted records and consuming
every accumulated verdict flag. -/
def steps (d w B : ℕ) (v : Word d) (flags : List Bool) : ℕ :=
  flags.length+3+(4*d+3+(Boundary.work (decide (0<v.val)) (decide (v.val+1<2^d)) B w+1))

theorem steps_le (d w B : ℕ) (v : Word d) (flags : List Bool) :
    steps d w B v flags ≤ flags.length + 4*d + 96*(B+1)*(w+1) + 7 := by
  have h := Boundary.work_le (decide (0<v.val)) (decide (v.val+1<2^d)) B w
  unfold steps
  omega

variable (ports : Boundary.Port → K) (hi : Function.Injective ports) (addr tmp flags : K)
  (hat : addr ≠ tmp) (hf : ∀ j, ports j ≠ flags) {w d : ℕ} (prev sent : RawSlot w)
  (xs : List (RawSlot w)) (v : Word d) (s : Stacks K)
  (ha : s addr = BurstRAM.wordBits v) (ht : s tmp = []) (hb : ∀ j, s (ports j) = inputs prev sent xs j)

include hi hat hf ha ht hb

theorem count (c : ℕ → Stacks K → ℕ) (extra : ℕ) :
    (routine ports addr tmp flags).body.count c (extra + steps d w xs.length v (s flags)) s =
      (decision (decide (0<v.val)) (decide (v.val+1<2^d)) prev sent xs && (s flags).all id).toNat := by
  let hp := decide (0<v.val)
  let hs := decide (v.val+1<2^d)
  let b := decision hp hs prev sent xs
  let out := Function.update (after ports s hp hs prev sent xs) flags (b :: s flags)
  have h := SuccessorEnds.dispatch_runs addr tmp hat (branch ports flags) s v ha ht
    (branch_runs ports hi flags hf hp hs s prev sent xs hb)
  rw [show extra+steps d w xs.length v (s flags) =
    (extra+(b::s flags).length+2)+(4*d+3+(Boundary.work hp hs xs.length w+1)) by simp [steps,hp,hs]; omega]
  change ((SuccessorEnds.dispatch addr tmp (branch ports flags)).body.followedBy (verdicts flags).body).count c _ s = _
  rw [Routine.count_followedBy, h.count_eq]
  exact verdicts_count flags c extra (b::s flags) out (Function.update_self ..)

theorem total (c : ℕ → Stacks K → Prop) (extra : ℕ) :
    (routine ports addr tmp flags).body.AllStops c (extra + steps d w xs.length v (s flags)) s := by
  let hp := decide (0<v.val)
  let hs := decide (v.val+1<2^d)
  let b := decision hp hs prev sent xs
  let out := Function.update (after ports s hp hs prev sent xs) flags (b :: s flags)
  have h := SuccessorEnds.dispatch_runs addr tmp hat (branch ports flags) s v ha ht
    (branch_runs ports hi flags hf hp hs s prev sent xs hb)
  rw [show extra+steps d w xs.length v (s flags) =
    (extra+(b::s flags).length+2)+(4*d+3+(Boundary.work hp hs xs.length w+1)) by simp [steps,hp,hs]; omega]
  change ((SuccessorEnds.dispatch addr tmp (branch ports flags)).body.followedBy (verdicts flags).body).AllStops c _ s
  rw [Routine.allStops_followedBy, h.allStops_iff]
  exact verdicts_total flags c extra (b::s flags) out (Function.update_self ..)

end RAMTape.SiteTerminal

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeISAPrepare
section
/-!
# Compiling the deterministic work of every RAM instruction

Each fixed instruction selects one finite stack routine. Register operands are
copied before overwriting a destination. Conditional branches leave one test
bit. Operations handled by the outer call controller return immediately.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM TapeWord

variable {v w p r k : ℕ}

/-- Compile the deterministic portion of an instruction, staging operands and leaving a
comparison bit for a conditional jump. -/
def prepare : Instr v p r k → FiniteRoutine (Port r k)
  | .constant dst val _ => loadLiteral val.val dst
  | .publicWord dst j _ => loadOperand (.pub j) (.reg dst)
  | .stateWord dst _ => loadOperand .persistent (.reg dst)
  | .copy dst src _ => if src = dst then FiniteRoutine.ret else loadOperand (.reg src) (.reg dst)
  | .binary op dst x y _ => binary op dst x y
  | .loadPrivate dst addr _ => loadPrivate dst addr
  | .storePrivate addr src _ => storePrivate addr src
  | .jumpEq x y _ _ => compareRegs .eq x y
  | .jumpLt x y _ _ => compareRegs .lt x y
  | _ => FiniteRoutine.ret

/-- Bank after the instruction’s local effects, with its jump-test bit placed on work stack
zero when applicable. -/
def preparedBank (i : Instr v p r k) (pub : Fin k → Word w) (c : LogConfig w p r) : Stacks (Port r k) :=
  let s := configBank pub (post i pub c)
  match jumpTest i c with
  | none => s
  | some b => Function.update s (.work 0) [b]

private theorem loadReg_at (pub : Fin k → Word w) (c : LogConfig w p r) (src : Port r k) (dst : Fin r)
    (v : Word w) (hd : src ≠ .reg dst) (hs : copySafe src) (he : configBank pub c src = wordBits v) :
    (loadOperand src (.reg dst)).Runs (8*w + 3) (configBank pub c)
      (bank pub c.persistent (Function.update c.reg dst v) c.writes) := by
  have h := loadOperand_runs hd hs (by simp [copySafe]) (configBank pub c) rfl rfl
  rw [he] at h
  change (loadOperand src (.reg dst)).Runs ((wordBits (c.reg dst)).length + 7*(wordBits v).length+3)
    (configBank pub c) (Function.update (bank pub c.persistent c.reg c.writes) (.reg dst) (wordBits v)) at h
  rw [bank_updateReg, length_wordBits, length_wordBits] at h
  convert h using 1
  omega

/-- The dispatch bound is independent of register values, addresses, and
private branch choices. Each private load may inspect every prior write. -/
def prepareBound (width writes : ℕ) := 100 * (width + 1)^2 * (writes + 1)

private theorem basic_bound (w n : ℕ) : 100 * (w + 1)^2 ≤ prepareBound w n :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

private theorem linear_bound (w n : ℕ) : 26*w+11 ≤ prepareBound w n :=
  (by nlinarith [Nat.zero_le (w^2)] : 26*w+11 ≤ 100*(w+1)^2).trans (basic_bound ..)

private theorem private_bound (a : Word w) (log : WriteLog w) :
    17*w+8+AddressLog.loadCost a log ≤ prepareBound w log.length := by
  apply (loadPrivate_cost_le a log).trans
  unfold prepareBound
  ring_nf
  omega

theorem prepare_runs (i : Instr v p r k) (pub : Fin k → Word w) (c : LogConfig w p r) :
    ∃ t ≤ prepareBound w c.writes.length, (prepare i).Runs t (configBank pub c) (preparedBank i pub c) := by
  have hlin := linear_bound w c.writes.length
  cases i with
  | constant dst val pc => exact ⟨_, by omega, loadLiteral_run ..⟩
  | publicWord dst j pc => exact ⟨_, by omega, loadReg_at pub c (.pub j) dst (pub j)
      (by simp) (by simp [copySafe]) rfl⟩
  | stateWord dst pc => exact ⟨_, by omega, loadReg_at pub c .persistent dst c.persistent
      (by simp) (by simp [copySafe]) rfl⟩
  | copy dst src pc =>
    by_cases h : src = dst
    · subst src
      refine ⟨1, by omega, ?_⟩
      simpa [prepare, preparedBank, jumpTest, post, configBank, FiniteRoutine.ret, FiniteRoutine.ofRoutine] using
        Routine.runs_ret (configBank pub c)
    · refine ⟨8*w+3, by omega, ?_⟩
      simpa only [prepare, h, ↓reduceIte, preparedBank, jumpTest, post, configBank] using
        loadReg_at pub c (.reg src) dst (c.reg src) (by simpa using h) (by simp [copySafe]) rfl
  | binary op dst x y pc =>
    obtain ⟨t, ht, hr⟩ := binary_runs op dst x y pub c.persistent c.reg c.writes
    exact ⟨t, ht.trans (basic_bound ..), hr⟩
  | loadPrivate dst addr pc => exact ⟨_, private_bound .., loadPrivate_run ..⟩
  | storePrivate addr src pc => exact ⟨_, hlin, storePrivate_run ..⟩
  | jumpEq x y yes no => exact ⟨_, by omega, compareRegs_run .eq x y pub c.persistent c.reg c.writes⟩
  | jumpLt x y yes no => exact ⟨_, by omega, compareRegs_run .lt x y pub c.persistent c.reg c.writes⟩
  | choose | readExternal | writeExternal | returnState | accept | reject =>
    exact ⟨1, by omega, Routine.runs_ret _⟩

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeISADispatch
section
/-!
# One finite stack control for a fixed RAM instruction table

The control for a template contains entry and exit states for every program
counter and the finite states of its operand routines. Its states and code
are fixed before choosing a word width, public data, or a private execution.
The typed boundary states allow the caller to implement external accesses,
binary choices, the per-instruction clock and return propagation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM

variable {v w p r k : ℕ}

/-- Dispatcher states for program-counter entry, execution of its preparation routine,
instruction exit, and typed callback. -/
abbrev State (T : Template p r k) :=
  Fin p ⊕ ((i : Fin p) × (prepare (T.code i)).State) ⊕ Fin p ⊕ Callback p r

/-- Enter the fixed table at the given program counter. -/
def entry (T : Template p r k) (pc : Fin p) : State T := .inl pc

/-- Embed a typed instruction exit in the dispatcher state space. -/
def callback (T : Template p r k) (cb : Callback p r) : State T := .inr (.inr (.inr cb))

private def localState (T : Template p r k) (i : Fin p) (q : (prepare (T.code i)).State) : State T :=
  .inr (.inl ⟨i, q⟩)

private def finishState (T : Template p r k) (i : Fin p) : State T := .inr (.inr (.inl i))

/-- Identify precisely the outer-controller callback boundaries. -/
def resume? (T : Template p r k) : State T → Option (Callback p r)
  | .inr (.inr (.inr cb)) => some cb
  | _ => none

@[simp] theorem resume_callback (T : Template p r k) (cb : Callback p r) :
    resume? T (callback T cb) = some cb := rfl

@[simp] theorem resume_entry (T : Template p r k) (i : Fin p) : resume? T (entry T i) = none := rfl

private def finishOp (T : Template p r k) (i : Instr v p r k) : StackOp (Port r k) (State T) :=
  match i with
  | .jumpEq .. | .jumpLt .. => .pop (.work 0) fun flag => callback T (exitFor i (flag.getD false))
  | _ => .goto (callback T (exitFor i false))

/-- The complete deterministic dispatch table, with callbacks initially
represented by halts. Linking replaces their behavior in the caller. -/
def code (T : Template p r k) : StackCode (Port r k) (State T)
  | .inl i => .goto (localState T i (prepare (T.code i)).body.entry)
  | .inr (.inl ⟨i, q⟩) => ((prepare (T.code i)).body.code q).rename id
      (fun next => next.elim (finishState T i) (localState T i))
  | .inr (.inr (.inl i)) => finishOp T (T.code i)
  | .inr (.inr (.inr _)) => .halt true

theorem resume_none_of_continuing (T : Template p r k) (q : State T) (h : (code T q).returns = false) :
    resume? T q = none := by
  rcases q with i | q | i | cb <;> first | rfl | contradiction

private theorem prepare_link (T : Template p r k) (i : Fin p) {t : ℕ} {s out : Stacks (Port r k)}
    (h : (prepare (T.code i)).Runs t s out) :
    StackRuns (code T) t (localState T i (prepare (T.code i)).body.entry) s (finishState T i) out := by
  let routine := prepare (T.code i)
  let labels (q : Option routine.State) : State T := q.elim (finishState T i) (localState T i)
  have hc (q : Option routine.State) (hn : (routine.body.standalone q).returns = false) :
      code T (labels q) = (routine.body.standalone q).rename id labels := by
    cases q with
    | none => contradiction
    | some q => rfl
  have hi (t : Stacks (Port r k)) : installStacks id s t = t := by
    funext j
    exact installStacks_at Function.injective_id s t j
  simpa only [labels, Option.elim_none, Option.elim_some, hi] using
    h.lift id Function.injective_id labels s hc

private theorem finish_step (T : Template p r k) (pc : Fin p) (pub : Fin k → Word w) (c : LogConfig w p r) :
    let i := T.code pc
    StackStep (code T) (finishState T pc) (preparedBank i pub c)
      (callback T (exitFor i ((jumpTest i c).getD false))) (configBank pub (post i pub c)) := by
  dsimp only
  cases h : T.code pc <;> try exact .goto (by simp [code, finishState, h, finishOp, jumpTest])
  all_goals
    let s := configBank pub c
    let b := (jumpTest (T.code pc) c).getD false
    have hs : s (.work 0) = [] := rfl
    have he : code T (finishState T pc) = .pop (.work 0)
        (fun flag => callback T (exitFor (T.code pc) (flag.getD false))) := by
      simp only [code, finishState, h, finishOp]
    have hh := StackStep.pop (s := Function.update s (.work 0) [b]) he
    have hu : Function.update s (.work 0) [] = s := by rw [← hs, Function.update_eq_self]
    simp only [Function.update_self, List.head?_cons, Option.getD_some, List.tail_cons,
      Function.update_idem, hu] at hh
    simpa only [s, b, h, preparedBank, post, jumpTest, Option.getD_some] using hh

/-- The outgoing bank and the typed callback are explicitly determined by the
instruction, independently of how the caller uses either one. -/
theorem dispatch_step (T : Template p r k) (pub : Fin k → Word w) (c : LogConfig w p r) :
    let i := T.code c.pc
    ∃ steps ≤ prepareBound w c.writes.length + 2,
      StackRuns (code T) steps (entry T c.pc) (configBank pub c)
        (callback T (exitFor i ((jumpTest i c).getD false))) (configBank pub (post i pub c)) := by
  dsimp only
  let i := T.code c.pc
  obtain ⟨t, ht, hprep⟩ := prepare_runs i pub c
  have hb : StackStep (code T) (entry T c.pc) (configBank pub c)
      (localState T c.pc (prepare i).body.entry) (configBank pub c) := .goto rfl
  have he := finish_step T c.pc pub c
  exact ⟨(t+1)+1, by omega, .cons hb ((prepare_link T c.pc hprep).trans (.cons he (.nil ..)))⟩

/-- Every reached instruction follows its fixed template table to a typed exit
and implements exactly one native small step. The pathwise cost includes the
initial transfer and the final callback selection. -/
theorem dispatch_run (T : Template p r k) (pub : Fin k → Word w) (c : LogConfig w p r) :
    ∃ steps cb postCfg, steps ≤ prepareBound w c.writes.length + 2 ∧
      StackRuns (code T) steps (entry T c.pc) (configBank pub c) (callback T cb) (configBank pub postCfg) ∧
      cb.action postCfg = (T.instantiate w pub).logProgram.step c := by
  obtain ⟨t, ht, hrun⟩ := dispatch_step T pub c
  exact ⟨t, _, _, ht, hrun, callback_action (T.code c.pc) pub c⟩

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapePublicExprArithmetic
section
/-! # Physical word operations for the length-only public expressions

All arithmetic uses the fixed RAM word kernels. Natural subtraction tests
the unsigned order first, since the expression language truncates at zero.
Powers of two shift a literal unit and constant division uses the physical
word divider.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.PublicExprMachine

open BurstRAM PrivateRAM LiveProgram

/-- Represent a natural number as a word by reduction modulo two to the word width. -/
abbrev packed (w n : ℕ) : Word w := Fin.ofNat (2^w) n

/-- The four geometry inputs in register order, namely input length, site address width, bucket
capacity, and RAM word width. -/
def geometryNat (g : Geometry) : Fin 4 → ℕ := ![g.n, g.d, g.H, g.w]

/-- Encode the selected geometry parameter at the RAM word width. -/
def geometryWords (g : Geometry) (i : Fin 4) : Word g.w := packed g.w (geometryNat g i)

theorem packed_val {w n : ℕ} (h : n < 2^w) : (packed w n).val = n := Nat.mod_eq_of_lt h

variable {r k w : ℕ}

/-- Copy one geometry word into an arithmetic register. -/
def load (dst : Fin r) (i : Fin k) : FiniteRoutine (ISA.Port r k) :=
  ISA.loadOperand (.pub i) (.reg dst)

theorem load_runs (dst : Fin r) (i : Fin k) (pub : Fin k → Word w) (persist : Word w)
    (rs : Fin r → Word w) (log : WriteLog w) :
    (load dst i).Runs (8*w+3) (ISA.bank pub persist rs log)
      (ISA.bank pub persist (Function.update rs dst (pub i)) log) := by
  let s := ISA.bank pub persist rs log
  have hr := ISA.loadOperand_runs (src := ISA.Port.pub i) (dst := .reg dst) (by simp)
    (by simp [ISA.copySafe]) (by simp [ISA.copySafe]) s rfl rfl
  change (load dst i).Runs ((wordBits (rs dst)).length + 7*(wordBits (pub i)).length+3)
    s (Function.update s (.reg dst) (wordBits (pub i))) at hr
  simpa only [length_wordBits, s, ISA.bank_updateReg, show w+7*w+3=8*w+3 by omega] using hr

/-- Compare unsigned operands and return zero on underflow, otherwise compute their word
difference. -/
def subtract (dst a b : Fin r) : FiniteRoutine (ISA.Port r k) :=
  (ISA.compareRegs .lt a b).followedBy (.ofRoutine (Routine.popCase (.work 0) (Routine.halt false)
    (ISA.binary .sub dst a b).body (ISA.loadLiteral 0 dst).body))

theorem subtract_runs (dst a b : Fin r) (pub : Fin k → Word w) (persist : Word w)
    (rs : Fin r → Word w) (log : WriteLog w) :
    ∃ t ≤ 150*(w+1)^2, (subtract dst a b).Runs t (ISA.bank pub persist rs log)
      (ISA.bank pub persist (Function.update rs dst (packed w ((rs a).val-(rs b).val))) log) := by
  let s := ISA.bank pub persist rs log
  have cmp := ISA.compareRegs_run .lt a b pub persist rs log
  let branch := Routine.popCase (ISA.Port.work 0) (Routine.halt false)
    (ISA.binary (k := k) .sub dst a b).body (ISA.loadLiteral 0 dst).body
  have back (bit : Bool) : Function.update (Function.update s (.work 0) [bit]) (.work 0) [] = s := by
    rw [Function.update_idem]
    exact Function.update_eq_self ..
  by_cases h : (rs a).val < (rs b).val
  · have hb : TapeWord.Comparison.Op.lt.eval (rs a) (rs b) = true := decide_eq_true h
    rw [hb] at cmp
    have val : (rs a).val - (rs b).val = 0 := Nat.sub_eq_zero_of_le h.le
    rw [val]
    have put := ISA.loadLiteral_run 0 dst pub persist rs log
    have select : branch.Runs ((8*w+3)+1) (Function.update s (.work 0) [true]) _ :=
      Routine.runs_popCase_true _ _ _ _ (Function.update_self ..) (by rw [back]; exact put)
    refine ⟨_, ?_, FiniteRoutine.Runs.followedBy cmp (b := .ofRoutine branch) select⟩
    nlinarith [Nat.zero_le (w*w)]
  · have hb : TapeWord.Comparison.Op.lt.eval (rs a) (rs b) = false := decide_eq_false h
    rw [hb] at cmp
    obtain ⟨u, hu, hr⟩ := ISA.binary_runs .sub dst a b pub persist rs log
    have he : BinaryOp.sub.eval (rs a) (rs b) = packed w ((rs a).val-(rs b).val) := by
      apply Fin.ext
      change ((2^w - (rs b).val + (rs a).val) % 2^w) = _
      have hlt := (rs b).isLt
      have hadd : 2^w - (rs b).val + (rs a).val = ((rs a).val-(rs b).val)+2^w := by omega
      rw [hadd, Nat.add_mod_right]
      rfl
    rw [he] at hr
    have select : branch.Runs (u+1) (Function.update s (.work 0) [false]) _ :=
      Routine.runs_popCase_false _ _ _ _ (Function.update_self ..) (by rw [back]; exact hr)
    refine ⟨_, ?_, FiniteRoutine.Runs.followedBy cmp (b := .ofRoutine branch) select⟩
    nlinarith [Nat.zero_le (w*w)]

/-- Binary operations of the public expression language, namely addition, truncated
subtraction, and multiplication. -/
inductive Arithmetic where | add | sub | mul
  deriving DecidableEq

/-- Interpret the binary operation on natural numbers, with subtraction truncated at zero. -/
def Arithmetic.eval : Arithmetic → ℕ → ℕ → ℕ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

/-- Compile the binary operation to a word routine, using an unsigned comparison for truncated
subtraction. -/
def Arithmetic.code (op : Arithmetic) (dst a b : Fin r) : FiniteRoutine (ISA.Port r k) :=
  match op with
  | .add => ISA.binary .add dst a b
  | .sub => subtract dst a b
  | .mul => ISA.binary .mul dst a b

theorem Arithmetic.runs (op : Arithmetic) (dst a b : Fin r) (pub : Fin k → Word w)
    (persist : Word w) (rs : Fin r → Word w) (log : WriteLog w) :
    ∃ t ≤ 150*(w+1)^2, (op.code dst a b).Runs t (ISA.bank pub persist rs log)
      (ISA.bank pub persist (Function.update rs dst (packed w (op.eval (rs a).val (rs b).val))) log) := by
  cases op with
  | add =>
    obtain ⟨t, ht, hr⟩ := ISA.binary_runs .add dst a b pub persist rs log
    exact ⟨t, ht.trans (Nat.mul_le_mul_right _ (by decide)), hr⟩
  | sub => exact subtract_runs ..
  | mul =>
    obtain ⟨t, ht, hr⟩ := ISA.binary_runs .mul dst a b pub persist rs log
    exact ⟨t, ht.trans (Nat.mul_le_mul_right _ (by decide)), hr⟩

/-- Unary public-expression operations that need an auxiliary literal, namely division by a
fixed natural and raising two to a power. -/
inductive ConstantOp where
  | divConst (denominator : ℕ)
  | pow2

/-- The auxiliary literal loaded for a constant operation, either its divisor or the unit to
shift left. -/
def ConstantOp.literal : ConstantOp → ℕ
  | .divConst b => b
  | .pow2 => 1

/-- Interpret the fixed-divisor or power-of-two operation on a natural input. -/
def ConstantOp.eval : ConstantOp → ℕ → ℕ
  | .divConst b => (· / b)
  | .pow2 => (2^·)

/-- Load the auxiliary literal, then divide the destination word or shift a unit left by its
value. -/
def ConstantOp.code (op : ConstantOp) (dst tmp : Fin r) : FiniteRoutine (ISA.Port r k) :=
  (ISA.loadLiteral op.literal tmp).followedBy (match op with
    | .divConst _ => ISA.binary .div dst dst tmp
    | .pow2 => ISA.binary .shiftLeft dst tmp dst)

theorem ConstantOp.runs (op : ConstantOp) (dst tmp : Fin r) (hne : dst ≠ tmp)
    (pub : Fin k → Word w) (persist : Word w) (rs : Fin r → Word w) (log : WriteLog w)
    (hlit : op.literal < 2^w) (hout : op.eval (rs dst).val < 2^w) :
    ∃ t ≤ 150*(w+1)^2, (op.code dst tmp).Runs t (ISA.bank pub persist rs log)
      (ISA.bank pub persist (Function.update (Function.update rs tmp (packed w op.literal))
        dst (packed w (op.eval (rs dst).val))) log) := by
  let mid := Function.update rs tmp (packed w op.literal)
  have load := ISA.loadLiteral_run op.literal tmp pub persist rs log
  have htmp : (mid tmp).val = op.literal := by simp only [mid, Function.update_self, packed_val hlit]
  have hdst : mid dst = rs dst := Function.update_of_ne hne ..
  cases op with
  | divConst b =>
    obtain ⟨u, hu, hr⟩ := ISA.binary_runs .div dst dst tmp pub persist mid log
    have he : BinaryOp.div.eval (mid dst) (mid tmp) = packed w ((rs dst).val / b) := by
      simp only [BinaryOp.eval, hdst, htmp, ConstantOp.literal, packed]
    rw [he] at hr
    exact ⟨_, by nlinarith [Nat.zero_le (w*w)], FiniteRoutine.Runs.followedBy load hr⟩
  | pow2 =>
    have hexp : (rs dst).val < w := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hout
    obtain ⟨u, hu, hr⟩ := ISA.binary_runs .shiftLeft dst tmp dst pub persist mid log
    have he : BinaryOp.shiftLeft.eval (mid tmp) (mid dst) = packed w (2^(rs dst).val) := by
      simp only [BinaryOp.eval, hdst, hexp, ↓reduceIte, htmp, ConstantOp.literal, Nat.shiftLeft_eq,
        Nat.one_mul, packed]
    rw [he] at hr
    exact ⟨_, by nlinarith [Nat.zero_le (w*w)], FiniteRoutine.Runs.followedBy load hr⟩

end RAMTape.PublicExprMachine

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.AffinePinIndex
section
/-! # Computing packed pin-table offsets from the live binary row index

The little-endian index is consumed once. Its unary value is multiplied by
the stride of the table on scratch stacks. The multiplication preserves the
unary index and stride for the next table.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace AffinePin.Index

open RAMTape EvaluatorRadixDivision

/-- The binary input, reversed bit stream, unary output, and scratch stacks for decoding a
coordinate index. -/
inductive Port where | bits | high | index | tmp
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Initialize the index decoder with the supplied bit streams, a unary index tally, and empty
scratch. -/
def bank (bits high : List Bool) (index : ℕ) : Stacks Port
  | .bits => bits | .high => high | .index => List.replicate index true | .tmp => []

private def unaryPorts : SortRowAddress.Unary.Port → Port
  | .bits => .high | .out => .index | .tmp => .tmp

/-- Reverse the little-endian index bits and decode them into a tally with one true marker per
unit of the index. -/
def decode : FiniteRoutine Port :=
  (reverseOnto .bits .high).followedBy (SortRowAddress.Unary.routine.onPorts unaryPorts)

theorem decode_runs (xs : List Bool) : ∃ k ≤ 7*TapeWord.value xs + 6*xs.length+2,
    decode.Runs k (bank xs [] 0) (bank [] [] (TapeWord.value xs)) := by
  have rev := reverseOnto_runs (src := Port.bits) (dst := .high) (by decide)
    (bank xs [] 0) (bank [] xs.reverse 0) rfl (by simp [bank])
    (by intro j h h'; cases j <;> first | rfl | exact (h rfl).elim | exact (h' rfl).elim)
  obtain ⟨k,hk,hr⟩ := SortRowAddress.Unary.runs xs
  have dec : (SortRowAddress.Unary.routine.onPorts unaryPorts).Runs k (bank [] xs.reverse 0)
      (bank [] [] (TapeWord.value xs)) := by
    apply FiniteRoutine.runs_onPorts_framed _ (by decide) hr
    · intro j; cases j <;> rfl
    · intro j; cases j <;> rfl
    · intro j hj; cases j <;> first | rfl | exact (hj .bits rfl).elim | exact (hj .out rfl).elim
  refine ⟨_, ?_, rev.followedBy dec⟩
  change 2*xs.length+1+k ≤ _
  omega

/-- Tally stacks for an index, stride, and accumulated offset together with the two work stacks
for multiplication. -/
inductive OffsetPort where | index | stride | offset | outer | tmp
  deriving DecidableEq

instance : Fintype OffsetPort := derive_fintype% _

/-- Set the index, stride, and offset tallies to the supplied natural numbers and initialize
the two work tallies to zero. -/
def tallies (index stride offset : ℕ) : Tally.State OffsetPort
  | .index => index | .stride => stride | .offset => offset | _ => 0

/-- Add the product of the unary index and stride to the offset tally while preserving the
index and stride. -/
def scale : FiniteRoutine OffsetPort :=
  .ofRoutine (Tally.mulAdd .index .stride .offset .outer .tmp)

theorem scale_runs (i w : ℕ) : scale.Runs (i*(5*w+6)+2)
    (Tally.encode (tallies i w 0)) (Tally.encode (tallies i w (i*w))) := by
  have h := Tally.mulAdd_runs (K := OffsetPort) .index .stride .offset .outer .tmp
    (by decide) (tallies i w 0) rfl rfl
  have upd : Function.update (tallies i w 0) OffsetPort.offset
      ((tallies i w 0) .offset + (tallies i w 0) .index * (tallies i w 0) .stride) =
      tallies i w (i*w) := by
    funext j; cases j <;> simp [tallies]
  rwa [upd] at h

end AffinePin.Index

end VPVNP
end Computability
end OAI
end
