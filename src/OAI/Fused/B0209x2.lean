-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0198x4
import OAI.Computability.BorderVNP.TeamLocalClockFinish
import OAI.Computability.BorderVNP.TeamBurstProbeStep
import OAI.Fused.B0195
import OAI.Fused.B0177
import OAI.Fused.B0158b
import OAI.Fused.B0161
import OAI.Computability.BorderVNP.TeamBurstProbeEntry
import OAI.Fused.B0159x0
import OAI.Fused.B0137

-- SOURCE OAI.Computability.BorderVNP.TeamLocalClockStartup
section
/-!
# Entering the clocked processor from its physical successor link

The receiver decodes into the ISA and clock registers, reconstructs its finite
instruction label and initializes its remaining global budget. A prior accepted
halt checks its elapsed time before propagating. Processor zero enters at its
public instruction label
with the canonical time-zero architecture.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClock.Startup

open VPVNP RAMTape BurstRAM TeamTapeHandoff RAMTape.PublicExprMachine
open TeamLocalClockPC (Outcome)

variable {p r k w : ℕ}

/-- Fixed entry labels for processor zero, the incident decoder, PC lookup and clock guard. -/
inductive State (p r : ℕ) where
  | first (pc : Fin p) | decode (q : (Codec.decode r).State)
  | lookup (q : TeamLocalClockPC.State p) | clock (pc : Fin p) (q : StartupState)
  | haltClock (q : SuccessorCap.State) | done (result : Outcome p)
  deriving Fintype

private def afterDecode : Option (Codec.decode r).State → State p r
  | some q => .decode q
  | none => .lookup .status

private def afterLookup : TeamLocalClockPC.State p → State p r
  | .done (.live pc) => .clock pc (.scan (.left true))
  | .done .accepted => .haltClock (.left true)
  | .done .reject => .done .reject
  | q => .lookup q

private def afterClock (pc : Fin p) : StartupState → State p r
  | .done ok => .done (if ok then .live pc else .reject)
  | q => .clock pc q

private abbrev pcPorts : TeamLocalClockPC.Port → Port r k :=
  codecPorts ∘ TeamLocalClockPC.framePorts

private abbrev meterPorts : ISA.Port 6 0 → Port r k := Port.clock ∘ TeamLocalClock.Port.meter

private def haltPorts : TapeWord.ScanPort → Port r k
  | .left => meterPorts (.reg 2)
  | .right => meterPorts (.reg 1)
  | .tmp => meterPorts (.work 0)
  | .out => meterPorts (.work 1)

private theorem haltPorts_injective : Function.Injective (@haltPorts r k) := by
  intro x y h
  cases x <;> cases y <;> simp_all [haltPorts, meterPorts]

private def afterHaltClock : SuccessorCap.State → State p r
  | .done ok => .done (if ok then .accepted else .reject)
  | q => .haltClock q

/-- The fixed control for starting a processor. Runtime width, clock budgets and the incoming
PC do not enter its instruction table. The outgoing terminal is available to a caller. -/
def code (p r k : ℕ) : StackCode (Port r k) (State p r)
  | .first pc => .goto (.done (.live pc))
  | .decode q => ((Codec.decode r).body.code q).rename codecPorts afterDecode
  | .lookup q => (TeamLocalClockPC.code p q).rename pcPorts afterLookup
  | .clock pc q => (startupCode q).rename meterPorts (afterClock pc)
  | .haltClock q => (SuccessorCap.code q).rename haltPorts afterHaltClock
  | .done .reject => .halt false
  | .done _ => .halt true

/-- Start of the noninitial processor's incident-message decoder. -/
def entry (p r : ℕ) : State p r := .decode (Codec.decode r).body.entry

private theorem decode_run (pub : Fin k → Word w) (f : Frame w r) (H limit max : Word w)
    (suffix : List Bool) :
    StackRuns (code p r k) ((r + 2) * (6 * w + 2) + 3) (entry p r)
      (input pub H limit max (f.bits ++ suffix)) (.lookup .status)
      (decoded pub f H limit max suffix) := by
  let start := input (r := r) pub H limit max (f.bits ++ suffix)
  have h := (Codec.decode_runs f suffix).lift (target := code p r k) codecPorts
    codecPorts_injective afterDecode start (fun q hh => by cases q <;> first | rfl | contradiction)
  have eq := installStacks_eq codecPorts_injective start (Codec.incoming r w (f.bits ++ suffix))
    (fun u => installStacks_at codecPorts_injective _ _ u)
  rw [eq, decoded_install] at h
  exact h

private theorem pcRows (q : TeamLocalClockPC.State p)
    (hq : (TeamLocalClockPC.code p q).returns = false) :
    code p r k (afterLookup q) = (TeamLocalClockPC.code p q).rename pcPorts afterLookup := by
  cases q with
  | done o => cases o <;> contradiction
  | _ => rfl

private theorem lookup_run (pub : Fin k → Word w) (pcWord elapsed : Word w)
    (regs : Fin r → Word w) (H limit max : Word w) (suffix : List Bool) :
    let f := Frame.live pcWord regs elapsed
    let s := decoded pub f H limit max suffix
    StackRuns (code p r k) (4 * w + 4) (.lookup .status) s
      (afterLookup (.done (TeamLocalClockPC.lookup p pcWord.val))) s := by
  intro f s
  let ports : TeamLocalClockPC.Port → Port r k := pcPorts
  have inj : Function.Injective ports :=
    codecPorts_injective.comp TeamLocalClockPC.framePorts_injective
  have ht (i) : s (ports i) = Codec.bank f suffix (TeamLocalClockPC.framePorts i) :=
    decoded_codec pub f H limit max suffix _
  have hs := TeamLocalClockPC.live_run p (s ∘ ports) [] (ht .tag) (ht .tmp)
  have lifted := hs.lift ports inj afterLookup s pcRows
  rw [installStacks_eq inj s (s ∘ ports) (fun _ => rfl)] at lifted
  have hp : (s ∘ ports) .pc = wordBits pcWord := (ht .pc).trans rfl
  rw [hp, length_wordBits, TapeWord.value_wordBits] at lifted
  exact lifted

private theorem clock_run (pub : Fin k → Word w) (f : Frame w r) (pc : Fin p)
    (H limit max : Word w) (suffix : List Bool) :
    ∃ t ≤ 8 * w + 2 + 150 * (w + 1) ^ 2,
      StackRuns (code p r k) t (.clock pc (.scan (.left true))) (decoded pub f H limit max suffix)
        (.done (if f.elapsed ≤ limit then .live pc else .reject))
        (decoded pub f H (if f.elapsed ≤ limit then packed w (limit.val - f.elapsed.val)
          else limit) max suffix) := by
  obtain ⟨t, ht, hr⟩ := startup_run H limit f.elapsed 0 (0 : Word w) []
  let s := decoded pub f H limit max suffix
  have inj : Function.Injective (@meterPorts r k) :=
    fun _ _ he => TeamLocalClock.Port.meter.inj (Port.clock.inj he)
  have lifted := hr.lift (target := code p r k) meterPorts inj (afterClock pc) s
    (fun q h => by cases q <;> first | rfl | contradiction)
  have he := installStacks_eq inj s
    (ISA.bank Fin.elim0 0 (startupRegisters H limit f.elapsed 0) []) (fun _ => rfl)
  rw [he] at lifted
  refine ⟨t, ht, ?_⟩
  by_cases h : f.elapsed ≤ limit <;>
    simpa only [s, h, decide_true, decide_false, afterClock, startupRegisters, Bool.false_eq_true,
      ite_false, ite_true, meter_install] using lifted

/-- The actual checked predecessor's words initialize both register banks. A valid program label
is recovered exactly, and clock overruns reject before the first opcode. -/
theorem live_run (pub : Fin k → Word w) (pc : Fin p) (fits : p ≤ 2 ^ w)
    (regs : Fin r → Word w) (H limit elapsed max : Word w) (suffix : List Bool) :
    let f := Frame.live (packed w pc.val) regs elapsed
    ∃ t ≤ (r + 2) * (6 * w + 2) + 3 + (4 * w + 4) + (8 * w + 2 + 150 * (w + 1) ^ 2),
      StackRuns (code p r k) t (entry p r) (input pub H limit max (f.bits ++ suffix))
        (.done (if elapsed ≤ limit then .live pc else .reject))
        (decoded pub f H (if elapsed ≤ limit then packed w (limit.val - elapsed.val)
          else limit) max suffix) := by
  intro f
  have first := decode_run (p := p) pub f H limit max suffix
  have second := lookup_run (p := p) pub (packed w pc.val) elapsed regs H limit max suffix
  dsimp only at second
  rw [TeamLocalClockPC.lookup_packed pc fits] at second
  obtain ⟨t, ht, last⟩ := clock_run pub f pc H limit max suffix
  exact ⟨_, by omega, (first.trans second).trans last⟩

/-- A live wire PC outside the finite instruction table rejects without changing the incoming
fields, even if the word encoding itself is otherwise well formed. -/
theorem invalidPC_run (pub : Fin k → Word w) (pcWord elapsed : Word w) (regs : Fin r → Word w)
    (H limit max : Word w) (suffix : List Bool) (invalid : p ≤ pcWord.val) :
    let f := Frame.live pcWord regs elapsed
    StackRuns (code p r k) ((r + 2) * (6 * w + 2) + 3 + (4 * w + 4)) (entry p r)
      (input pub H limit max (f.bits ++ suffix)) (.done .reject)
      (decoded pub f H limit max suffix) := by
  intro f
  have second := lookup_run (p := p) pub pcWord elapsed regs H limit max suffix
  dsimp only at second
  rw [(TeamLocalClockPC.lookup_reject_iff ..).mpr invalid] at second
  exact (decode_run pub f H limit max suffix).trans second

/-- A canonical accepted frame propagates exactly when its elapsed tick fits the
public cap. This comparison restores all operands and leaves the suffix intact. -/
theorem halted_run (p : ℕ) (pub : Fin k → Word w) (H limit elapsed max : Word w)
    (suffix : List Bool) :
    let f : Frame w r := .accepted elapsed
    StackRuns (code p r k) ((r + 2) * (6 * w + 2) + 3 + 2 + (8 * w + 2)) (entry p r)
      (input pub H limit max (f.bits ++ suffix))
      (.done (if elapsed ≤ limit then .accepted else .reject))
      (decoded pub f H limit max suffix) := by
  intro f
  let s := decoded pub f H limit max suffix
  have h := TeamLocalClockPC.halted_run p (s ∘ pcPorts) []
    (decoded_codec pub f H limit max suffix .tag)
  have inj : Function.Injective (@pcPorts r k) :=
    codecPorts_injective.comp TeamLocalClockPC.framePorts_injective
  have last := h.lift pcPorts inj afterLookup s pcRows
  rw [installStacks_eq inj s (s ∘ pcPorts) (fun _ => rfl)] at last
  have guard := SuccessorCap.run_lift haltPorts haltPorts_injective
    (target := code p r k) afterHaltClock
    (by intro q hq; cases q <;> first | rfl | contradiction) s
    (show (wordBits elapsed).length = (wordBits limit).length by simp) rfl rfl
  change StackRuns _ (8 * (wordBits elapsed).length + 2) _ _
    (afterHaltClock (.done (decide (TapeWord.value (wordBits elapsed) ≤
      TapeWord.value (wordBits limit))))) _ at guard
  simp only [length_wordBits, TapeWord.value_wordBits, afterHaltClock, decide_eq_true_eq] at guard
  exact ((decode_run pub f H limit max suffix).trans last).trans guard

/-- Processor zero starts at the public label with the canonical initial register frame, zero
elapsed ticks and full global budget. It has no predecessor wire to read. -/
theorem first_run (pub : Fin k → Word w) (pc : Fin p) (regs : Fin r → Word w)
    (H limit max : Word w) (suffix : List Bool) :
    let f := initial (packed w pc.val) regs
    let s := decoded pub f H limit max suffix
    StackRuns (code p r k) 1 (.first pc) s (.done (.live pc)) s :=
  .cons (.goto rfl) (.nil ..)

end TeamLocalClock.Startup

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamLocalClockStartupExact
section
/-!
# Exact physical startup on a verified shared message

The accepting sender fixes the raw bits even if an arbitrary witness supplies
its execution time and final bank. The receiving program then has a unique
terminal outcome, bank and instruction count. This covers bad PC values, clock
overruns, accepting halts and live continuations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClock.Startup

open VPVNP RAMTape BurstRAM TeamTapeHandoff RAMTape.PublicExprMachine
open TeamLocalClockPC (Outcome)

variable {p r k w : ℕ}

/-- Terminal dispatch outcome for the local predecessor's actual frame. -/
def result (p : ℕ) (f : Frame w r) (limit : Word w) : Outcome p :=
  if f.elapsed ≤ limit then
    match f with
    | .live pc _ _ => TeamLocalClockPC.lookup p pc.val
    | .accepted _ => .accepted
  else .reject

/-- Only a valid, continuing instruction table entry consumes the startup subtraction. -/
def remaining (p : ℕ) (f : Frame w r) (limit : Word w) : Word w :=
  match f with
  | .live pc _ t => if pc.val < p ∧ t ≤ limit then packed w (limit.val - t.val) else limit
  | .accepted _ => limit

/-- One width-quadratic clock for all startup branches of a fixed register count. -/
def budget (r w : ℕ) : ℕ := (8 * r + 200) * (w + 1) ^ 2

private theorem budget_bound (r w : ℕ) :
    (r + 2) * (6 * w + 2) + 3 + (4 * w + 4) + (8 * w + 2 + 150 * (w + 1) ^ 2) ≤
      budget r w := by
  unfold budget
  nlinarith [Nat.zero_le (r * w), Nat.zero_le (r * w ^ 2), Nat.zero_le (w ^ 2)]

/-- Every canonical candidate has a concrete terminal run at the asserted bank.
The shared bound covers all live and propagated-halt cases. -/
theorem run (p : ℕ) (fits : p ≤ 2 ^ w) (pub : Fin k → Word w) (f : Frame w r)
    (H limit max : Word w) (suffix : List Bool) :
    ∃ t ≤ budget r w, StackRuns (code p r k) t (entry p r)
      (input pub H limit max (f.bits ++ suffix))
      (.done (result p f limit)) (decoded pub f H (remaining p f limit) max suffix) := by
  have cap := budget_bound r w
  cases f with
  | accepted t =>
    exact ⟨_, by omega, halted_run p pub H limit t max suffix⟩
  | live z regs t =>
    by_cases valid : z.val < p
    · let pc : Fin p := ⟨z.val, valid⟩
      have hz : packed w pc.val = z := Fin.ext (packed_val z.isLt)
      have lookup := TeamLocalClockPC.lookup_packed pc fits
      rw [hz] at lookup
      obtain ⟨time, htime, hr⟩ := live_run pub pc fits regs H limit t max suffix
      rw [hz] at hr
      refine ⟨time, htime.trans cap, ?_⟩
      simpa only [result, remaining, Frame.elapsed, valid, true_and, lookup] using hr
    · have bad := Nat.not_lt.mp valid
      have hr := invalidPC_run pub z t regs H limit max suffix bad
      refine ⟨(r + 2) * (6 * w + 2) + 3 + (4 * w + 4), by omega, ?_⟩
      simpa only [result, remaining, valid, false_and, ite_false, Frame.elapsed,
        (TeamLocalClockPC.lookup_reject_iff ..).mpr bad, ite_self] using hr

private theorem step_continues {K Q : Type*} [DecidableEq K] {c : StackCode K Q}
    {q q' : Q} {s s' : Stacks K} (h : StackStep c q s q' s') : (c q).returns = false := by
  cases h <;> simp_all

private theorem step_unique {K Q : Type*} [DecidableEq K] {c : StackCode K Q}
    {q a b : Q} {s x y : Stacks K} (left : StackStep c q s a x) (right : StackStep c q s b y) :
    a = b ∧ x = y := by
  cases left <;> cases right <;> simp_all

private theorem terminal_unique {K Q : Type*} [DecidableEq K] {c : StackCode K Q}
    {q a b : Q} {s x y : Stacks K} {m n : ℕ}
    (first : StackRuns c m q s a x) (hf : (c a).returns = true)
    (second : StackRuns c n q s b y) (hs : (c b).returns = true) : m = n ∧ a = b ∧ x = y := by
  induction first generalizing n b y with
  | nil =>
    cases second with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons h _ => exact Bool.noConfusion (hf.symm.trans (step_continues h))
  | cons l _ ih =>
    cases second with
    | nil => exact Bool.noConfusion (hs.symm.trans (step_continues l))
    | cons r rest =>
      obtain ⟨rfl, rfl⟩ := step_unique l r
      obtain ⟨rfl, rfl, rfl⟩ := ih hf rest hs
      exact ⟨rfl, rfl, rfl⟩

/-- The physical candidate admits one typed interpretation and one timed startup result.
The full output bank includes all word fields and the untouched incident suffix. -/
def ExactReception (p : ℕ) (pub : Fin k → Word w) (f : Frame w r)
    (H limit max : Word w) (raw suffix : List Bool) : Prop :=
    (∀ g : Frame w r, g.bits = raw ↔ g = f) ∧
      ∃ t ≤ budget r w, StackRuns (code p r k) t (entry p r) (input pub H limit max (raw ++ suffix))
          (.done (result p f limit)) (decoded pub f H (remaining p f limit) max suffix) ∧
        ∀ (t' : ℕ) (o : Outcome p) (s' : Stacks (Port r k)),
          StackRuns (code p r k) t' (entry p r) (input pub H limit max (raw ++ suffix))
            (.done o) s' →
          t' = t ∧ o = result p f limit ∧
            s' = decoded pub f H (remaining p f limit) max suffix

private theorem exact_of_bits (p : ℕ) (fits : p ≤ 2 ^ w) (pub : Fin k → Word w)
    (f : Frame w r) (H limit max : Word w) (raw suffix : List Bool) (bits : f.bits = raw) :
    ExactReception p pub f H limit max raw suffix := by
  subst raw
  refine ⟨fun g => Frame.bits_injective.eq_iff, ?_⟩
  obtain ⟨t, ht, hr⟩ := run p fits pub f H limit max suffix
  refine ⟨t, ht, hr, ?_⟩
  intro t' o s' other
  have done (v : Outcome p) : (code p r k (.done v)).returns = true := by cases v <;> rfl
  obtain ⟨ht', hv, hs⟩ := terminal_unique other (done _) hr (done _)
  exact ⟨ht', State.done.inj hv, hs⟩

/-- For any accepting sender witness and any receiver witness starting on the same raw
link, all terminal fields, dispatch outcome and elapsed physical runtime agree. -/
theorem verified_receiver_exact (p : ℕ) (fits : p ≤ 2 ^ w) (pub : Fin k → Word w)
    (f : Frame w r) (H limit max : Word w) (raw suffix : List Bool) {tSend : ℕ}
    {sSend : Stacks (Link.Port r)} (sender : StackRuns (Link.sender r) tSend (Link.entry r)
      (Link.senderBank f raw) (.inr (.done true)) sSend) :
    ExactReception p pub f H limit max raw suffix :=
  exact_of_bits p fits pub f H limit max raw suffix
    ((Link.sender_accept_iff f raw).mp ⟨tSend, sSend, sender⟩)

/-- An accepting execution of the actual clocked finisher fixes the next processor's startup.
The outgoing register bank supplies its PC and elapsed tick. An over-limit halt consequently
has the unique rejecting receiver result even when its outgoing bits are canonical. -/
theorem verified_finish_receiver_exact (mode : Finish.Mode p) (fits : p ≤ 2 ^ w)
    (senderPub pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r)
    (left global elapsed max H limit : Word w) (stamp raw suffix : List Bool) {tSend : ℕ}
    {sSend : Stacks (Finish.Port r k)}
    (sender : StackRuns Finish.rows tSend (.enter mode false)
      (Finish.bank (banks senderPub s (chargeRegisters left global elapsed 0) max stamp) [] raw)
      (.done true) sSend) :
    ExactReception p pub (Finish.frame mode s.reg elapsed) H limit max raw suffix :=
  exact_of_bits p fits pub _ H limit max raw suffix
    ((Finish.successor_accept_iff mode senderPub s left global elapsed max stamp raw).mp
      ⟨tSend, sSend, sender⟩)

/-- Processor zero has the same uniform clock bound and only its canonical time-zero exit. -/
theorem first_exact (pub : Fin k → Word w) (pc : Fin p) (regs : Fin r → Word w)
    (H limit max : Word w) (suffix : List Bool) :
    let f := initial (packed w pc.val) regs
    let s := decoded pub f H limit max suffix
    1 ≤ budget r w ∧ StackRuns (code p r k) 1 (.first pc) s (.done (.live pc)) s ∧
      ∀ t o s', StackRuns (code p r k) t (.first pc) s (.done o) s' →
        t = 1 ∧ o = .live pc ∧ s' = s := by
  intro f s
  have h := first_run pub pc regs H limit max suffix
  refine ⟨by have := budget_bound r w; omega, h, ?_⟩
  intro t o s' other
  have hd : (code p r k (.done o)).returns = true := by cases o <;> rfl
  obtain ⟨ht, ho, hs⟩ := terminal_unique other hd h rfl
  exact ⟨ht, State.done.inj ho, hs⟩

end TeamLocalClock.Startup

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamBurstProbeControl
section
/-! # Fixed control for the consecutive shared-memory reads of a private call

Each consumed length mark leads through one genuine width-bit guess and one timed pair
emission. The final empty pop restores the private input to forward byte order. The rows
are parameterized by physical port and control-label embeddings so the private call and
its signed continuation can be linked without introducing another nondeterministic step.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstProbe

open VPVNP RAMTape BurstRAM
open TeamBurstProbeStep (Port Ready next pair word)

/-- Emit the accumulated words in chronological order on the private input stack. -/
def finish : FiniteRoutine Port := EvaluatorRadixDivision.reverseOnto .privateReverse .privateInput

/-- Fixed states of the variable-length probe loop. -/
inductive LoopState
  | test
  | guess (q : TeamGuessWord.State)
  | emit (q : TeamBurstProbeStep.program.State)
  | finish (q : finish.State)
  deriving Fintype

noncomputable instance : DecidableEq LoopState := Classical.decEq _

/-- The guessing routine writes directly to the read's previous-word register. -/
def guessPorts : TeamGuessWord.Port → Port
  | .width => .width
  | .saved => .saved
  | .out => word .before

theorem guessPorts_injective : Function.Injective guessPorts := by decide

/-- The terminal guess state is the entry to the physical deterministic emission. -/
def guessLabel {R : Type*} (label : LoopState → R) : TeamGuessWord.State → R
  | .done => label (.emit TeamBurstProbeStep.program.body.entry)
  | q => label (.guess q)

/-- Embed the entire loop directly into the outer validator. The empty counter goes to
the private-input reversal; the two choices in each old-word bit remain distinct. -/
def rows {K R : Type} (ports : Port → K) (label : LoopState → R) (resume : R) :
    LoopState → StackOp K R
  | .test => .pop (ports .marks) fun b => b.elim (label (.finish finish.body.entry))
      (fun _ => guessLabel label .scan)
  | .guess q => (TeamGuessWord.code q).rename (ports ∘ guessPorts) (guessLabel label)
  | .emit q => (TeamBurstProbeStep.program.body.code q).rename ports (Option.elim · (label .test) (label ∘ LoopState.emit))
  | .finish q => (finish.body.code q).rename ports (Option.elim · resume (label ∘ LoopState.finish))

variable {K R : Type}

/-- Correct links from the guesser's nonterminal states. -/
theorem guessRows (target : StackCode K R) (ports : Port → K) (label : LoopState → R)
    (resume : R) (hr : ∀ q, target (label q) = rows ports label resume q)
    (q : TeamGuessWord.State) (hq : q ≠ .done) :
    target (guessLabel label q) = (TeamGuessWord.code q).rename (ports ∘ guessPorts) (guessLabel label) := by
  cases q <;> first | exact (hq rfl).elim | exact hr _

variable [DecidableEq K]

private theorem linkedRun (r : FiniteRoutine Port) (target : StackCode K R)
    (ports : Port → K) (hp : Function.Injective ports) (label : r.State → R) (resume : R)
    (hr : ∀ q, target (label q) = (r.body.code q).rename ports (Option.elim · resume label))
    (base : Stacks K) {t : ℕ} {s u : Stacks Port} (run : r.Runs t s u) :
    StackRuns target t (label r.body.entry) (installStacks ports base s) resume (installStacks ports base u) := by
  apply run.lift ports hp (fun q => q.elim resume label) base
  rintro (_ | q) hn
  · contradiction
  · exact hr q

/-- Embedded deterministic emission returns to the next counter test. -/
theorem emitRun (target : StackCode K R) (ports : Port → K) (hp : Function.Injective ports)
    (label : LoopState → R) (resume : R) (hr : ∀ q, target (label q) = rows ports label resume q)
    (base : Stacks K) {t : ℕ} {s u : Stacks Port} (run : TeamBurstProbeStep.program.Runs t s u) :
    StackRuns target t (label (.emit TeamBurstProbeStep.program.body.entry)) (installStacks ports base s)
      (label .test) (installStacks ports base u) :=
  linkedRun TeamBurstProbeStep.program target ports hp (label ∘ LoopState.emit) (label .test)
    (fun q => hr (.emit q)) base run

/-- Stack updates when a complete private argument is installed. -/
def finalized (s : Stacks Port) (rev : List Bool) : Stacks Port :=
  Function.update (Function.update s .privateReverse []) .privateInput rev.reverse

/-- Embedded chronological byte reversal delivers the private input and clears the temporary
reverse stack, including on a zero-length burst. -/
theorem finishRun (target : StackCode K R) (ports : Port → K) (hp : Function.Injective ports)
    (label : LoopState → R) (resume : R) (hr : ∀ q, target (label q) = rows ports label resume q)
    (base : Stacks K) (s : Stacks Port) (rev : List Bool)
    (hrev : s .privateReverse = rev) (hempty : s .privateInput = []) :
    StackRuns target (2*rev.length+1) (label (.finish finish.body.entry)) (installStacks ports base s)
      resume (installStacks ports base (finalized s rev)) := by
  apply linkedRun finish target ports hp (label ∘ LoopState.finish) resume (fun q => hr (.finish q)) base
  have h := EvaluatorRadixDivision.reverseOnto_runs (src := Port.privateReverse) (dst := .privateInput)
    (by decide) s (finalized s rev) (by simp [finalized]) (by simp [finalized, hrev, hempty])
    (fun k h₁ h₂ => by simp [finalized, h₁, h₂])
  simpa only [finish, hrev] using h

/-- Probe pairs emitted on a fixed chronological list of old-word choices. -/
def records {w : ℕ} (a tick : Word w) : List (Word w) → List (RAMSerialization.WordRecord (w+1))
  | [] => []
  | old :: xs => pair a tick old ++ records (next a) (next tick) xs

/-- Private byte stream in low-bit-first word order. -/
def bytes {w : ℕ} (vs : List (Word w)) : List Bool := vs.flatMap BurstRAM.wordBits

/-- Iterated modulo-word address or time counter. -/
def advance {w : ℕ} (k : ℕ) (a : Word w) : Word w :=
  Nat.rec a (fun _ b => next b) k

theorem advance_succ {w : ℕ} (k : ℕ) (a : Word w) : advance (k+1) a = advance k (next a) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg next ih

/-- A loop-ready bank, with an empty private input until the final reversal. -/
structure LoopReady {w : ℕ} (hw : 2 ≤ w+1) (H : ℕ) (a tick : Word w)
    (rs : List (RAMSerialization.WordRecord (w+1))) (rev : List Bool) (q : ℕ) (s : Stacks Port) : Prop where
  step : Ready hw H a tick rs rev s
  marks : s .marks = List.replicate q true
  width : s .width = List.replicate w true
  saved : s .saved = []
  input : s .privateInput = []

variable {w H q : ℕ} {hw : 2 ≤ w+1} {a tick : Word w}
    {rs : List (RAMSerialization.WordRecord (w+1))} {rev : List Bool} {s : Stacks Port}

/-- The deterministic removal of a length mark leaves the entire probe bank intact. -/
def afterPop (s : Stacks Port) (q : ℕ) : Stacks Port := Function.update s .marks (List.replicate q true)

omit [DecidableEq K] in
theorem LoopReady.pop (r : LoopReady hw H a tick rs rev (q+1) s) :
    LoopReady hw H a tick rs rev q (afterPop s q) :=
  ⟨⟨r.step.address,r.step.time,r.step.before,r.step.after,r.step.bytes,r.step.scratch,r.step.lifted,
      r.step.buffer,r.step.fields⟩, Function.update_self .., r.width, r.saved, r.input⟩

/-- The counter test consumes exactly one physical symbol and enters the word guess. -/
theorem consumeMark (target : StackCode K R) (ports : Port → K) (hp : Function.Injective ports)
    (label : LoopState → R) (resume : R) (hr : ∀ q, target (label q) = rows ports label resume q)
    (base : Stacks K) (r : LoopReady hw H a tick rs rev (q+1) s) :
    StackRuns target 1 (label .test) (installStacks ports base s)
      (guessLabel label .scan) (installStacks ports base (afterPop s q)) := by
  have h := StackStep.pop (s := installStacks ports base s) (k := ports .marks) (hr .test)
  simp only [installStacks_at hp, r.marks, List.replicate_succ, List.head?_cons,
    List.tail_cons, Option.elim_some, installStacks_update hp] at h
  exact .cons h (.nil ..)

/-- The empty counter enters the final reversal without modifying any stack. -/
theorem emptyMark (target : StackCode K R) (ports : Port → K) (hp : Function.Injective ports)
    (label : LoopState → R) (resume : R) (hr : ∀ q, target (label q) = rows ports label resume q)
    (base : Stacks K) (r : LoopReady hw H a tick rs rev 0 s) :
    StackRuns target 1 (label .test) (installStacks ports base s)
      (label (.finish finish.body.entry)) (installStacks ports base s) := by
  have h := StackStep.pop (s := installStacks ports base s) (k := ports .marks) (hr .test)
  simp only [installStacks_at hp, r.marks, List.replicate_zero, List.head?_nil,
    List.tail_nil, Option.elim_none, installStacks_update hp] at h
  have he : s .marks = [] := r.marks
  rw [← he, Function.update_eq_self] at h
  exact .cons h (.nil ..)

omit [DecidableEq K] in
/-- The embedded word guess begins in the supplied width template and empty old-word stack. -/
theorem guessInput (ports : Port → K) (hp : Function.Injective ports) (base : Stacks K)
    (r : LoopReady hw H a tick rs rev q s) :
    installStacks (ports ∘ guessPorts) (installStacks ports base s)
      (TeamGuessWord.bank (List.replicate w true) [] []) = installStacks ports base s := by
  apply installStacks_eq (hp.comp guessPorts_injective)
  intro j
  cases j <;> simp [installStacks_at hp, guessPorts, TeamGuessWord.bank,
    r.width, r.saved, r.step.before]

/-- Each word guess changes only the old-word operand of the ambient bank. -/
theorem guessOutput (ports : Port → K) (hp : Function.Injective ports) (base : Stacks K)
    (r : LoopReady hw H a tick rs rev q s) (bits : List Bool) :
    installStacks (ports ∘ guessPorts) (installStacks ports base s)
      (TeamGuessWord.bank (List.replicate w true) [] bits) =
    installStacks ports base (Function.update s (word .before) bits) := by
  have e : Function.update (TeamGuessWord.bank (List.replicate w true) [] []) .out bits =
      TeamGuessWord.bank (List.replicate w true) [] bits := by funext j; cases j <;> rfl
  rw [← e, ← installStacks_update (hp.comp guessPorts_injective), guessInput ports hp base r,
    ← installStacks_update hp]
  rfl

/-- Deterministically emit the just-guessed word and prepare the next iteration. -/
theorem afterGuess (target : StackCode K R) (ports : Port → K) (hp : Function.Injective ports)
    (label : LoopState → R) (resume : R) (hr : ∀ q, target (label q) = rows ports label resume q)
    (base : Stacks K) (r : LoopReady hw H a tick rs rev q s) (old : Word w) (free : rs.length+2 ≤ 4*H) :
    ∃ n u, n ≤ 200*w+230 ∧
      StackRuns target n (guessLabel label .done) (installStacks ports base (Function.update s (word .before) (wordBits old)))
        (label .test) (installStacks ports base u) ∧
      LoopReady hw H (next a) (next tick) (rs++pair a tick old) ((wordBits old).reverse++rev) q u := by
  obtain ⟨n,u,hn,run,step,hm,hwidth,hs,hi⟩ := TeamBurstProbeStep.runs r.step old free
  exact ⟨n,u,hn,emitRun target ports hp label resume hr base run,
    step, hm.trans r.marks, hwidth.trans r.width, hs.trans r.saved, hi.trans r.input⟩

/-- The final reversal clears its scratch space and preserves the complete probe prefix. -/
theorem finalized_ready (r : LoopReady hw H a tick rs rev 0 s) :
    Ready hw H a tick rs [] (finalized s rev) :=
  ⟨r.step.address,r.step.time,r.step.before,r.step.after,rfl,r.step.scratch,r.step.lifted,
    r.step.buffer,r.step.fields⟩

end TeamBurstProbe

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamBurstProbeReplay
section
/-! # Path replay through the consecutive team-memory probe loop

For every list of old words the enclosing physical interpreter consumes exactly the bit
choices encoding that list, appends the consecutive timed read pairs, and releases the
ordered private input. All choice bits belonging to later calls are preserved.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstProbe

open VPVNP RAMTape BurstRAM TeamPrivateFragment
open TeamBurstProbeStep (Port Ready next pair word)

/-- The order of choices along the physical word-guesser path. -/
def choices {w : ℕ} (vs : List (Word w)) : List Bool :=
  vs.flatMap (fun v => (wordBits v).reverse)

/-- Uniform upper bound on one burst, including the final reversal of all collected bits. -/
def loopTime (w q previousBits : ℕ) : ℕ :=
  q*(206*w+233)+2*(previousBits+q*w)+2

private theorem loopTime_succ (w q k : ℕ) :
    loopTime w (q+1) k = 1+(6*w+2)+(200*w+230)+loopTime w q (w+k) := by
  unfold loopTime
  ring

/-- Replay each guess along the actual word-choice rows, emit its two physical records,
and deliver the chronological word bytes to the enclosing signed private call. -/
theorem replay_runs {K R : Type} [DecidableEq K] (target : StackCode K R)
    (ports : Port → K) (hp : Function.Injective ports) (label : LoopState → R)
    (resume : R) (hr : ∀ j, target (label j) = rows ports label resume j)
    (base : Stacks K) {w H : ℕ} {hw : 2 ≤ w+1} (vs : List (Word w))
    (a tick : Word w) (rs : List (RAMSerialization.WordRecord (w+1))) (rev suffix : List Bool)
    (s : Stacks Port) (ready : LoopReady hw H a tick rs rev vs.length s)
    (free : rs.length+2*vs.length ≤ 4*H) :
    ∃ t u, t ≤ loopTime w vs.length rev.length ∧
      StackRuns (replay target) t (label .test, choices vs++suffix) (installStacks ports base s)
        (resume,suffix) (installStacks ports base u) ∧
      Ready hw H (advance vs.length a) (advance vs.length tick) (rs++records a tick vs) [] u ∧
      u .privateInput = rev.reverse++bytes vs ∧ u .marks = [] ∧
      u .width = List.replicate w true ∧ u .saved = [] := by
  induction vs generalizing a tick rs rev s with
  | nil =>
    have first := emptyMark target ports hp label resume hr base ready
    have last := finishRun target ports hp label resume hr base s rev ready.step.bytes ready.input
    have run := replay_segment (first.trans last) suffix
    refine ⟨_,finalized s rev, ?_, run, ?_, ?_, ready.marks, ready.width, ready.saved⟩
    · simp [loopTime]; omega
    · simpa only [records,List.append_nil,List.length_nil,advance,Nat.rec_zero] using finalized_ready ready
    · simp [finalized,bytes]
  | cons v vs ih =>
    have pop := consumeMark target ports hp label resume hr base ready
    have marked := ready.pop
    let u := afterPop s vs.length
    have guess := TeamGuessWord.replay_runs target (ports ∘ guessPorts)
      (hp.comp guessPorts_injective) (guessLabel label) (installStacks ports base u)
      (guessRows target ports label resume hr) (List.replicate w true) (wordBits v)
      (choices vs++suffix) (by simp [length_wordBits])
    rw [guessInput ports hp base marked, guessOutput ports hp base marked] at guess
    simp only [List.length_replicate] at guess
    have freeStep : rs.length+2 ≤ 4*H := by simp only [List.length_cons,Nat.mul_add] at free; omega
    obtain ⟨n,s',hn,emit,nextReady⟩ := afterGuess target ports hp label resume hr base marked v freeStep
    have freeNext : (rs++pair a tick v).length+2*vs.length ≤ 4*H := by
      rw [List.length_append, show (pair a tick v).length = 2 from rfl]
      simp only [List.length_cons,Nat.mul_add] at free
      omega
    obtain ⟨n',out,hn',later,recordsReady,input,marks,width,saved⟩ :=
      ih (next a) (next tick) (rs++pair a tick v) ((wordBits v).reverse++rev) s' nextReady freeNext
    have run := (((replay_segment pop ((wordBits v).reverse++(choices vs++suffix))).trans guess).trans
      (replay_segment emit (choices vs++suffix))).trans later
    refine ⟨1+(6*w+2)+n+n',out,?_,?_,?_,?_,marks,width,saved⟩
    · rw [List.length_cons,loopTime_succ]
      simp only [List.length_append,List.length_reverse,length_wordBits] at hn'
      omega
    · simpa only [choices,List.flatMap_cons,List.append_assoc] using run
    · simpa only [List.length_cons,advance_succ,records,List.append_assoc] using recordsReady
    · simpa only [List.reverse_append,List.reverse_reverse,List.append_assoc,bytes,List.flatMap_cons] using input

end TeamBurstProbe

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamBurstProbeGeometry
section
/-! # The consecutive memory and private-input fields of a team burst

The endpoint of the half-open interval may be exactly the word modulus. Every emitted
record still has its natural address and global tick. The wrap of the final cursor takes
place after the last probe. The bits delivered to the private machine are its actual input.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstProbe

open VPVNP BurstRAM RAMSerialization
open TeamBurstProbeStep (next)
variable {w : ℕ}

/-- The low-bit-first physical private argument has the encoding read by the native call. -/
theorem bytes_eq_inputBits (vs : List (Word w)) : bytes vs = TeamPrivateCall.inputBits vs := by
  simp only [bytes, TeamPrivateCall.inputBits, LiveHeader.testBit_wordBits]
  rfl

/-- Physical address and tick counters advance modulo the full word range. -/
theorem advance_val (k : ℕ) (a : Word w) : (advance k a).val = (a.val+k) % 2^w := by
  induction k with
  | zero => exact (Nat.mod_eq_of_lt a.isLt).symm
  | succ k ih =>
    change ((advance k a).val+1) % 2^w = (a.val+(k+1)) % 2^w
    rw [ih,Nat.mod_add_mod, Nat.add_assoc]

/-- Before the endpoint every physical counter agrees with its natural offset. -/
theorem advance_val_of_lt (a : Word w) (k : ℕ) (h : a.val+k < 2^w) :
    (advance k a).val = a.val+k := (advance_val k a).trans (Nat.mod_eq_of_lt h)

/-- The logical four-field reads emitted by a burst with the indicated old-word choices. -/
def claimed (address tick : ℕ) : List (Word w) → List (TeamRecords.Record (Word w))
  | [] => []
  | v :: vs => ⟨address,tick,v,v⟩ :: claimed (address+1) (tick+1) vs

/-- The old words are exactly the free fields of the paper's consecutive read accesses. -/
theorem claimed_matches (a t : ℕ) (vs : List (Word w)) :
    TeamRecords.Matches (TeamRecords.readBurst a t vs.length) (claimed a t vs) := by
  induction vs generalizing a t with
  | nil => exact .nil
  | cons _ vs ih => exact .cons rfl (ih _ _)

/-- Decoding every physical slot yields precisely the canonical widened pair expansion
of the paper's read records, even when the last read is at the greatest word address. -/
theorem records_decode (a t : Word w) (vs : List (Word w))
    (ha : a.val+vs.length ≤ 2^w) (ht : t.val+vs.length ≤ 2^w) :
    (records a t vs).map WordRecord.record =
      ((claimed a.val t.val vs).map TeamProbeEmit.widenRecord).flatMap TeamRecords.pair := by
  induction vs generalizing a t with
  | nil => rfl
  | cons v vs ih =>
    have first : (TeamBurstProbeStep.pair a t v).map WordRecord.record =
        TeamRecords.pair (TeamProbeEmit.widenRecord ⟨a.val,t.val,v,v⟩) := rfl
    simp only [records, List.map_append, claimed, List.map_cons, List.flatMap_cons, first]
    congr 1
    by_cases e : vs = []
    · subst vs; rfl
    have pos := List.length_pos_iff.mpr e
    simp only [List.length_cons] at ha ht
    have a' : (next a).val = a.val+1 := Nat.mod_eq_of_lt (by omega)
    have t' : (next t).val = t.val+1 := Nat.mod_eq_of_lt (by omega)
    have rest := ih (next a) (next t) (by rw [a']; omega) (by rw [t']; omega)
    simpa only [a',t'] using rest

/-- Replacing the guesses with actual memory yields the canonical shared-memory transcript. -/
theorem claimed_true (m : ℕ → Word w) (a t q : ℕ) :
    claimed a t (List.ofFn fun i : Fin q => m (a+i.val)) =
      TeamRecords.transcript m (TeamRecords.readBurst a t q) := by
  rw [← List.append_nil (TeamRecords.readBurst (Word := Word w) a t q),
    TeamRecords.transcript_readBurst]
  simp only [TeamRecords.transcript,List.append_nil]
  induction q generalizing a t with
  | zero => rfl
  | succ q ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [claimed,Fin.val_zero,Nat.add_zero,Fin.val_succ,List.cons.injEq,true_and]
    simpa only [Nat.add_assoc,Nat.add_comm 1] using ih (a+1) (t+1)

end TeamBurstProbe

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamBurstCallbackSetup
section
/-! # Staging a private-call burst from architectural registers

The setup reads the chosen address and length registers without changing either one.
They may be the same register. It initializes the guesser's width template from the
timestamp, reuses the existing sorter buffer in place and passes the public cap directly
to the range guard. The previous burst cursor and other bounded scratch may be dirty.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstCallbackSetup

open VPVNP BurstRAM RAMTape

variable {r w H : ℕ}

/-- Architectural sources, common emitter, entry guard and length decoder scratch. -/
inductive Port (r : ℕ)
  | reg (i : Fin r)
  | stamp | maxBurst
  | step (p : TeamBurstProbeStep.Port)
  | guard (p : TeamBurstGuard.Port)
  | high
  deriving DecidableEq, Fintype

private abbrev word (k : TeamProbeEmit.Operand) : Port r := .step (TeamBurstProbeStep.word k)

private abbrev tmp : Port r := .step (.probe .temp)

/-- The guard shares the probe address, the public cap, the countdown and private input. -/
def entryPorts : TeamBurstEntry.Port → Port r
  | .guard .address => word .address
  | .guard .cap => .maxBurst
  | .guard p => .guard p
  | .marks => .step .marks
  | .high => .high
  | .privateInput => .step .privateInput

/-- The entry submachine has distinct physical ports after mounting it in the callback. -/
theorem entryPorts_injective : Function.Injective (entryPorts (r := r)) := by
  intro i j h
  cases i <;> cases j <;> first
    | (rename_i p q; cases p <;> cases q <;> simp_all [entryPorts])
    | (rename_i p; cases p <;> simp_all [entryPorts])
    | simp_all [entryPorts]

/-- Exactly the reused stack locations erased before staging the burst. -/
def overwritten : List (Port r) :=
  [word .address, word .tick, word .before, word .after, tmp, .step .width, .step .saved,
   .step .marks, .step .privateReverse, .step .privateInput, .high, .guard .length,
   .guard .addressCopy, .guard .lengthCopy, .guard .capCopy, .guard .temp, .guard .flag]

/-- Physical precondition at a private-call opcode. Old word scratch may hold any word. -/
structure Ready (hw : 2 ≤ w+1) (H : ℕ) (addr len : Fin r) (a q tick cap : Word w)
    (rs : List (RAMSerialization.WordRecord (w+1))) (s : Stacks (Port r)) : Prop where
  /-- Current address register selected by the opcode. -/
  address : s (.reg addr) = wordBits a
  /-- Current length register selected by the opcode. -/
  length : s (.reg len) = wordBits q
  /-- First probe time supplied by the charging routine. -/
  time : s .stamp = wordBits tick
  /-- Public cap retained throughout the callback. -/
  capWord : s .maxBurst = wordBits cap
  /-- All discarded words and work stacks fit within the logical word width. -/
  short : ∀ i ∈ overwritten, (s i).length ≤ w
  /-- Widened emitter work registers from previous probes. -/
  lifted : ∀ i, (s (.step (.probe (.lifted i)))).length ≤ w+1
  /-- Already emitted physical slots in the sorter. -/
  buffer : RecordBuffer.Holds hw H rs (s ∘ Port.step ∘ TeamBurstProbeStep.Port.probe ∘ TeamProbeEmit.Port.buffer)
  /-- Reused physical record fields fit the sorter width. -/
  fields : ∀ j, (s (.step (.probe (.buffer (.field j))))).length ≤ w+1

/-- Precise post-setup bank, including the new guesses' width template. -/
def prepared (addr len : Fin r) (s : Stacks (Port r)) : Stacks (Port r)
  | .step (.probe (.operand .address)) => s (.reg addr)
  | .step (.probe (.operand .tick)) => s .stamp
  | .step (.probe (.operand _)) | .step (.probe .temp) => []
  | .step .width => List.replicate (s .stamp).length true
  | .step .saved | .step .marks | .step .privateReverse | .step .privateInput | .high => []
  | .guard .length => s (.reg len)
  | .guard .addressCopy | .guard .lengthCopy | .guard .capCopy | .guard .temp | .guard .flag => []
  | p => s p

/-- Fixed finite table for staging two source registers and the first timestamp. -/
def program (addr len : Fin r) : FiniteRoutine (Port r) :=
  ((((SliceArithmetic.CallClear.cleanup overwritten).followedBy
    (SuccessorFields.prependCopy (.reg addr) (word .address) tmp)).followedBy
    (SuccessorFields.prependCopy (.reg len) (.guard .length) tmp)).followedBy
    (SuccessorFields.prependCopy .stamp (word .tick) tmp)).followedBy
    (WordCopy.mapWord tmp (.step .width) (fun _ => true) .stamp)

variable {hw : 2 ≤ w+1} {a q tick cap : Word w}
variable {rs : List (RAMSerialization.WordRecord (w+1))} {s : Stacks (Port r)}

/-- The physical setup cost is independent of the requested length and the public cap. -/
theorem runs (addr len : Fin r) (h : Ready hw H addr len a q tick cap rs s) :
    ∃ n ≤ 60*(w+1), (program addr len).Runs n s (prepared addr len s) := by
  let clean := SliceArithmetic.CallClear.erased overwritten s
  obtain ⟨t,ht,clear⟩ := SliceArithmetic.CallClear.cleanup_runs overwritten s w h.short
  let copy (i j : Port r) (u : Stacks (Port r)) := Function.update u j (u i)
  let x := copy (.reg addr) (word .address) clean
  let y := copy (.reg len) (.guard .length) x
  let z := copy .stamp (word .tick) y
  have c1 := SuccessorFields.prependCopy_runs (.reg addr) (word .address) tmp (by simp)
    (by simp) (by simp) clean (by rfl)
  have c2 := SuccessorFields.prependCopy_runs (.reg len) (.guard .length) tmp (by simp)
    (by simp) (by simp) x (by rfl)
  have c3 := SuccessorFields.prependCopy_runs (.stamp : Port r) (word .tick) tmp (by simp)
    (by simp) (by simp) y (by rfl)
  have c4 := WordCopy.mapWord_run tmp (.step .width) (fun _ => true)
    (src := (Port.stamp : Port r)) (by simp) (by simp) (by simp) z (by rfl)
  have c1' : (SuccessorFields.prependCopy (.reg addr) (word .address) tmp).Runs (5*w+2) clean x := by
    simpa only [show clean (word .address) = [] from rfl, List.append_nil,
      show (clean (.reg addr)).length = w from (congrArg List.length h.address).trans (length_wordBits a)] using c1
  have c2' : (SuccessorFields.prependCopy (.reg len) (.guard .length) tmp).Runs (5*w+2) x y := by
    simpa only [show x (.guard .length) = [] from rfl, List.append_nil,
      show (x (.reg len)).length = w from (congrArg List.length h.length).trans (length_wordBits q)] using c2
  have c3' : (SuccessorFields.prependCopy .stamp (word .tick) tmp).Runs (5*w+2) y z := by
    simpa only [show y (word .tick) = [] from rfl, List.append_nil,
      show (y .stamp).length = w from (congrArg List.length h.time).trans (length_wordBits tick)] using c3
  have eq : Function.update z (.step .width) (List.replicate (z .stamp).length true) =
      prepared addr len s := by
    funext i
    cases i with
    | reg | stamp | maxBurst | high => rfl
    | guard k => cases k <;> rfl
    | step k =>
      cases k with
      | probe p =>
        cases p with
        | operand i => cases i <;> rfl
        | lifted | buffer | temp => rfl
      | _ => rfl
  rw [List.map_const', List.reverse_replicate, show z (.step .width) = [] from rfl,
    List.append_nil, eq, show (z .stamp).length = w from (congrArg List.length h.time).trans (length_wordBits tick)] at c4
  change t ≤ 17*(w+1)+1 at ht
  exact ⟨_, by omega, (((clear.followedBy c1').followedBy c2').followedBy c3').followedBy c4⟩

/-- The finite entry guard sees the same address as the burst probe and a clean countdown. -/
theorem entry_ready {addr len : Fin r} (h : Ready hw H addr len a q tick cap rs s) :
    TeamBurstEntry.Ready a q cap (prepared addr len s ∘ entryPorts) :=
  ⟨⟨h.address,h.length,h.capWord,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

/-- Before the entry table installs the countdown, the loop is ready with zero markers. -/
theorem loop_ready {addr len : Fin r} (h : Ready hw H addr len a q tick cap rs s) :
    TeamBurstProbe.LoopReady hw H a tick rs [] 0 (prepared addr len s ∘ Port.step) :=
  ⟨⟨h.address,h.time,rfl,rfl,rfl,rfl,h.lifted,h.buffer,h.fields⟩,rfl,
    by change List.replicate (s .stamp).length true = _; rw [h.time, length_wordBits],rfl,rfl⟩

end TeamBurstCallbackSetup

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamBurstCallback
section
/-! # Installing the guarded variable-length burst callback

A single finite control starts with the four live RAM operands, prepares the sorter and
guess scratch, checks the address-space and cap inequalities, and enters the physical
consecutive-probe loop. A failed check reaches a literal rejecting halt before any
choice is made. All links preserve the caller's unaddressed stacks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstCallback

open VPVNP BurstRAM RAMTape RAMSerialization
open TeamBurstCallbackSetup (Port Ready)

/-- Labels of the physical setup, range check and probe loop. The selected source registers
are fixed by the RAM instruction's two literal register indices. -/
inductive State {r : ℕ} (addr len : Fin r)
  | setup (z : (TeamBurstCallbackSetup.program addr len).State)
  | entry (z : TeamBurstEntry.program.State)
  | loop (z : TeamBurstProbe.LoopState)
  deriving Fintype

/-- Initial setup control of a fixed burst instruction. -/
def start {r : ℕ} (addr len : Fin r) : State addr len :=
  .setup (TeamBurstCallbackSetup.program addr len).body.entry

/-- Install all callback rows. A normal setup return enters the guard, a normal guard
return enters the loop, and the loop finishes at the supplied private-machine entry. -/
def rows {r : ℕ} {K R : Type} (addr len : Fin r) (ports : Port r → K)
    (label : State addr len → R) (resume : R) : State addr len → StackOp K R
  | .setup z => ((TeamBurstCallbackSetup.program addr len).body.code z).rename ports
      (Option.elim · (label (.entry TeamBurstEntry.program.body.entry)) (label ∘ State.setup))
  | .entry z => (TeamBurstEntry.program.body.code z).rename (ports ∘ TeamBurstCallbackSetup.entryPorts)
      (Option.elim · (label (.loop .test)) (label ∘ State.entry))
  | .loop z => TeamBurstProbe.rows (ports ∘ Port.step) (label ∘ State.loop) resume z

/-- Caller bank at the first loop test, with the fresh private input and the unary countdown. -/
def initialized {r : ℕ} (addr len : Fin r) (s : Stacks (Port r)) (q : ℕ) : Stacks (Port r) :=
  Function.update (TeamBurstCallbackSetup.prepared addr len s) (.step .marks) (List.replicate q true)

/-- Uniform cost bound for a successful deterministic prefix. -/
def entryCost (w q : ℕ) : ℕ := 60*(w+1) + (7*q+29*w+13)

/-- The last instruction counted in this bound reaches the rejecting halt label. -/
def rejectCost (w : ℕ) : ℕ := 60*(w+1) + (18*w+9)

/-- Reinsert a complete probe bank, retaining the caller's registers and guard scratch. -/
def withStep {r : ℕ} (s : Stacks (Port r)) (u : Stacks TeamBurstProbeStep.Port) : Stacks (Port r)
  | .step j => u j
  | j => s j

/-- Framing a probe run in its callback and then in an enclosing machine agrees with
framing it directly in the enclosing machine. -/
theorem mount_step {r : ℕ} {K : Type} (ports : Port r → K) (hp : Function.Injective ports)
    (base : Stacks K) (s : Stacks (Port r)) (u : Stacks TeamBurstProbeStep.Port) :
    installStacks (ports ∘ Port.step) (installStacks ports base s) u =
      installStacks ports base (withStep s u) := by
  apply installStacks_frame (hp.comp (fun _ _ h => Port.step.inj h))
  · intro j
    exact installStacks_at hp base (withStep s u) (.step j)
  · intro k hk
    by_cases h : ∃ j, ports j = k
    · obtain ⟨j,rfl⟩ := h
      rw [installStacks_at hp, installStacks_at hp]
      cases j with
      | step j => exact (hk j rfl).elim
      | _ => rfl
    · rw [installStacks_outside _ _ (not_exists.mp h), installStacks_outside _ _ (not_exists.mp h)]

variable {r w H : ℕ} {hw : 2 ≤ w+1} {addr len : Fin r} {a q tick cap : Word w}
variable {rs : List (WordRecord (w+1))} {s : Stacks (Port r)}

/-- The setup and guard leave exactly the ready bank required by the installed loop. -/
theorem ready_loop (ready : Ready hw H addr len a q tick cap rs s) :
    TeamBurstProbe.LoopReady hw H a tick rs [] q.val ((initialized addr len s q.val) ∘ Port.step) := by
  have first := TeamBurstCallbackSetup.loop_ready ready
  refine ⟨⟨first.step.address, first.step.time, first.step.before, first.step.after, first.step.bytes,
    first.step.scratch, ?_, ?_, ?_⟩, ?_, first.width, first.saved, first.input⟩
  · exact first.step.lifted
  · exact first.step.buffer
  · exact first.step.fields
  · simp [initialized, Function.comp_apply]

variable {K R : Type} [DecidableEq K]

omit [DecidableEq K] in
/-- A guard bank is the restriction of the full callback bank to the guard's physical ports. -/
private theorem mount_eq (ports : Port r → K) (hp : Function.Injective ports) (base : Stacks K)
    (u : Stacks (Port r)) :
    installStacks (ports ∘ TeamBurstCallbackSetup.entryPorts) (installStacks ports base u)
      (u ∘ TeamBurstCallbackSetup.entryPorts) = installStacks ports base u :=
  installStacks_eq (hp.comp TeamBurstCallbackSetup.entryPorts_injective) _ _ fun _ =>
    installStacks_at hp ..

/-- The valid callback deterministically reaches the first probe test on the real bank.
The two source registers may alias. -/
theorem start_valid (target : StackCode K R) (ports : Port r → K) (hp : Function.Injective ports)
    (label : State addr len → R) (resume : R)
    (hr : ∀ z, target (label z) = rows addr len ports label resume z) (base : Stacks K)
    (ready : Ready hw H addr len a q tick cap rs s) (legal : q.val ≤ cap.val ∧ a.val+q.val ≤ 2^w) :
    ∃ n ≤ entryCost w q.val, StackRuns target n (label (start addr len)) (installStacks ports base s)
      (label (.loop .test)) (installStacks ports base (initialized addr len s q.val)) := by
  let u := TeamBurstCallbackSetup.prepared addr len s
  let m := TeamBurstCallbackSetup.entryPorts (r := r)
  obtain ⟨k,hk,rk⟩ := TeamBurstCallbackSetup.runs addr len ready
  have r₁ := TeamLink.routine rk target ports hp (label ∘ State.setup)
    (label (.entry TeamBurstEntry.program.body.entry)) base fun z => hr (.setup z)
  obtain ⟨j,hj,rj⟩ := TeamBurstEntry.runs (TeamBurstCallbackSetup.entry_ready ready) legal
  have inj := hp.comp (TeamBurstCallbackSetup.entryPorts_injective (r := r))
  have r₂ := TeamLink.routine rj target (ports ∘ m) inj (label ∘ State.entry) (label (.loop .test))
    (installStacks ports base u) fun z => hr (.entry z)
  have same := mount_eq ports hp base u
  change installStacks (ports ∘ m) (installStacks ports base u) (u ∘ m) = installStacks ports base u at same
  change StackRuns target j _ (installStacks (ports ∘ m) (installStacks ports base u) (u ∘ m)) _
    (installStacks (ports ∘ m) (installStacks ports base u) (TeamBurstEntry.prepared (u ∘ m) q.val)) at r₂
  rw [TeamBurstEntry.prepared, ← installStacks_update inj, same] at r₂
  change StackRuns target j _ (installStacks ports base u) _
    (Function.update (installStacks ports base u) (ports (.step .marks)) (List.replicate q.val true)) at r₂
  rw [installStacks_update hp] at r₂
  exact ⟨_, Nat.add_le_add hk hj, r₁.trans r₂⟩

/-- A failed guard reaches an actual rejecting row in the enclosing machine without
consuming a choice or entering the word-guess loop. -/
theorem start_invalid_label (target : StackCode K R) (ports : Port r → K) (hp : Function.Injective ports)
    (label : State addr len → R) (resume : R)
    (hr : ∀ z, target (label z) = rows addr len ports label resume z) (base : Stacks K)
    (ready : Ready hw H addr len a q tick cap rs s) (bad : ¬ (q.val ≤ cap.val ∧ a.val+q.val ≤ 2^w)) :
    ∃ n ≤ rejectCost w, ∃ bank, StackRuns target n (label (start addr len)) (installStacks ports base s)
      (label (.entry TeamBurstEntry.rejection)) bank ∧ target (label (.entry TeamBurstEntry.rejection)) = .halt false := by
  let u := TeamBurstCallbackSetup.prepared addr len s
  let m := TeamBurstCallbackSetup.entryPorts (r := r)
  let toState (z : Option TeamBurstEntry.program.State) : R :=
    z.elim (label (.loop .test)) (label ∘ State.entry)
  obtain ⟨k,hk,rk⟩ := TeamBurstCallbackSetup.runs addr len ready
  have r₁ := TeamLink.routine rk target ports hp (label ∘ State.setup)
    (label (.entry TeamBurstEntry.program.body.entry)) base fun z => hr (.setup z)
  have rj := TeamBurstEntry.invalid_runs (TeamBurstCallbackSetup.entry_ready ready) bad
  have r₂ := rj.lift (target := target) (ports ∘ m) (hp.comp TeamBurstCallbackSetup.entryPorts_injective)
    toState (installStacks ports base u) (by
      rintro (_ | z) h
      · contradiction
      · exact hr (.entry z))
  change StackRuns target (18*w+9) (label (.entry TeamBurstEntry.program.body.entry))
    (installStacks (ports ∘ m) (installStacks ports base u) (u ∘ m))
    (label (.entry TeamBurstEntry.rejection))
    (installStacks (ports ∘ m) (installStacks ports base u) (u ∘ m)) at r₂
  have same := mount_eq ports hp base u
  rw [same] at r₂
  refine ⟨_, Nat.add_le_add_right hk _, _, r₁.trans r₂, ?_⟩
  simpa only [rows, TeamBurstEntry.rejection_code, StackOp.rename] using hr (.entry TeamBurstEntry.rejection)

/-- On invalid operands the callback deterministically reaches a rejecting halt. -/
theorem start_invalid (target : StackCode K R) (ports : Port r → K) (hp : Function.Injective ports)
    (label : State addr len → R) (resume : R)
    (hr : ∀ z, target (label z) = rows addr len ports label resume z) (base : Stacks K)
    (ready : Ready hw H addr len a q tick cap rs s) (bad : ¬ (q.val ≤ cap.val ∧ a.val+q.val ≤ 2^w)) :
    ∃ n ≤ rejectCost w, ∃ state bank, StackRuns target n (label (start addr len)) (installStacks ports base s)
      state bank ∧ target state = .halt false := by
  obtain ⟨t,ht,b,run,halt⟩ := start_invalid_label target ports hp label resume hr base ready bad
  exact ⟨t,ht,_,b,run,halt⟩

end TeamBurstCallback

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamBurstCallbackReplay
section
/-! # Chronological path replay through the complete burst callback

The caller selects a fixed pair of live register indices. Along the unique spelling of
a given vector of previous words, the callback takes the range check, emits the prescribed
two sorting records per word, and arrives at the private continuation. The arbitrary
following choice stream is preserved, including when the burst has length zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstCallback

open VPVNP BurstRAM RAMTape RAMSerialization TeamPrivateFragment
open TeamBurstCallbackSetup (Port Ready)

variable {r w H : ℕ} {hw : 2 ≤ w+1} {addr len : Fin r} {a q tick cap : Word w}
variable {rs : List (WordRecord (w+1))} {s : Stacks (Port r)}
variable {K R : Type} [DecidableEq K]

/-- A valid burst replays its chronological vector of guesses, preserves every architectural
register, appends its timed sorter records and fills the private input in low-bit-first order. -/
theorem replay_callback (target : StackCode K R) (ports : Port r → K) (hp : Function.Injective ports)
    (label : State addr len → R) (resume : R)
    (hr : ∀ z, target (label z) = rows addr len ports label resume z) (base : Stacks K)
    (ready : Ready hw H addr len a q tick cap rs s)
    (legal : q.val ≤ cap.val ∧ a.val+q.val ≤ 2^w) (free : rs.length+2*q.val ≤ 4*H)
    (vs : List (Word w)) (length : vs.length = q.val) (suffix : List Bool) :
    ∃ t out, t ≤ entryCost w q.val + TeamBurstProbe.loopTime w q.val 0 ∧
      StackRuns (replay target) t (label (start addr len), TeamBurstProbe.choices vs++suffix)
        (installStacks ports base s) (resume,suffix) (installStacks ports base out) ∧
      TeamBurstProbeStep.Ready hw H (TeamBurstProbe.advance q.val a) (TeamBurstProbe.advance q.val tick)
        (rs++TeamBurstProbe.records a tick vs) [] (out ∘ Port.step) ∧
      out (.step .privateInput) = TeamBurstProbe.bytes vs ∧ out (.step .marks) = [] ∧
      out (.step .width) = List.replicate w true ∧ out (.step .saved) = [] ∧
      (∀ i, out (.reg i) = s (.reg i)) ∧ out .stamp = s .stamp ∧ out .maxBurst = s .maxBurst ∧
      (∀ j, out (.guard j) = initialized addr len s q.val (.guard j)) ∧ out .high = [] := by
  let staged := initialized addr len s q.val
  let bank := installStacks ports base staged
  have inj : Function.Injective (ports ∘ Port.step) := hp.comp fun _ _ h => Port.step.inj h
  have mount : installStacks (ports ∘ Port.step) bank (staged ∘ Port.step) = bank :=
    installStacks_eq inj _ _ fun _ => installStacks_at hp ..
  obtain ⟨n,hn,prep⟩ := start_valid target ports hp label resume hr base ready legal
  have go := replay_segment prep (TeamBurstProbe.choices vs++suffix)
  have hloop : TeamBurstProbe.LoopReady hw H a tick rs [] vs.length (staged ∘ Port.step) := by
    rw [length]; exact ready_loop ready
  obtain ⟨k,u,hk,loop,stepReady,input,marks,width,saved⟩ := TeamBurstProbe.replay_runs
    target (ports ∘ Port.step) inj (label ∘ State.loop) resume (fun z => hr (.loop z)) bank
    vs a tick rs [] suffix (staged ∘ Port.step) hloop (by simpa [length] using free)
  rw [mount, mount_step ports hp base staged] at loop
  simp only [length, List.length_nil, List.reverse_nil, List.nil_append] at hk stepReady input
  exact ⟨_, withStep staged u, Nat.add_le_add hn hk, go.trans loop, stepReady, input, marks,
    width, saved, fun _ => rfl, rfl, rfl, fun _ => rfl, rfl⟩

end TeamBurstCallback

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamPublicWords
section
/-! # Loading the fixed public operands from the team literal

Immediately after the length and initialization fields, the literal holds one logical
width-`w` word per public operand in increasing register order. A fixed finite parser
consumes exactly these bits, retaining the remainder for the subsequent routing and handoff
checks. These same bits already occur in the time-zero memory records.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPublicWords

open VPVNP VPVNP.RAMTape VPVNP.BurstRAM

/-- Input, logical width tally, scratch, and public register stacks. -/
inductive Port (k : ℕ) | input | width | tmp | pub (i : Fin k)
  deriving DecidableEq, Fintype

variable {k w : ℕ}

private def onePort (i : Fin k) : SuccessorFields.WordPort → Port k
  | .input => .input | .width => .width | .tmp => .tmp | .out => .pub i

private theorem inj (i : Fin k) : Function.Injective (onePort i) := by
  intro a b eq; cases a <;> cases b <;> first | rfl | cases eq

private def one (i : Fin k) : FiniteRoutine (Port k) :=
  FiniteRoutine.ofStackCode SuccessorFields.wordCode (onePort i) .collect (fun q => decide (q = .done))

private theorem one_runs (i : Fin k) (s : Stacks (Port k)) (xs rest : List Bool)
    (hi : s .input = xs ++ rest) (hw : s .width = List.replicate xs.length true) (ht : s .tmp = []) :
    (one i).Runs (6*xs.length+2) s (Function.update (Function.update s .input rest) (.pub i) (xs ++ s (.pub i))) := by
  let small := s ∘ onePort i
  unfold one
  apply FiniteRoutine.runs_ofStackCode_framed (src := SuccessorFields.wordCode) (s := s) (inj i) (normal := fun q : SuccessorFields.Phase => decide (q = .done))
    (entry := .collect) (exit := .done) rfl rfl (fun q h => by have := of_decide_eq_true h; subst q; rfl)
    (SuccessorFields.word_runs small xs rest hi hw ht) (fun _ => rfl)
  · intro j; cases j <;> simp [small, onePort]
  · intro j hj
    have h1 := Ne.symm (hj .out)
    have h2 := Ne.symm (hj .input)
    change j ≠ Port.pub i at h1
    change j ≠ Port.input at h2
    simp [h1, h2]

private def read : List (Fin k) → FiniteRoutine (Port k)
  | [] => .ret
  | i :: is => (one i).followedBy (read is)

private def loaded (s : Stacks (Port k)) (is : List (Fin k)) (pub : Fin k → Word w) (tail : List Bool) : Stacks (Port k)
  | .input => tail
  | .pub i => if i ∈ is then wordBits (pub i) ++ s (.pub i) else s (.pub i)
  | p => s p

private theorem read_runs (s : Stacks (Port k)) (is : List (Fin k)) (hd : is.Nodup) (pub : Fin k → Word w)
    (tail : List Bool) (hin : s .input = is.flatMap (wordBits ∘ pub) ++ tail)
    (hw : s .width = List.replicate w true) (ht : s .tmp = []) :
    (read is).Runs (is.length*(6*w+2)+1) s (loaded s is pub tail) := by
  induction is generalizing s with
  | nil =>
    have hl : loaded s [] pub tail = s := by funext p; cases p <;> simp_all [loaded]
    rw [hl, List.length_nil, Nat.zero_mul, Nat.zero_add]; exact Routine.runs_ret s
  | cons i is ih =>
    let rest := is.flatMap (wordBits ∘ pub) ++ tail
    let mid := Function.update (Function.update s .input rest) (.pub i) (wordBits (pub i) ++ s (.pub i))
    have step : (one i).Runs (6*w+2) s mid := by
      simpa only [length_wordBits] using one_runs i s (wordBits (pub i)) rest
        (by simpa only [List.flatMap_cons, List.append_assoc, Function.comp_apply, rest] using hin)
        (by simpa using hw) ht
    have next := ih mid hd.of_cons (by simp [mid, rest]) (by simpa [mid] using hw) (by simpa [mid] using ht)
    have hl : loaded mid is pub tail = loaded s (i :: is) pub tail := by
      funext p
      cases p with
      | pub j => by_cases e : j = i <;> simp [loaded, mid, e, hd.notMem]
      | input | width | tmp => simp [loaded, mid]
    rw [hl] at next
    simpa only [read, List.length_cons, Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      using step.followedBy next

/-- Fixed table for the `k` public register operands of a RAM template. -/
def program (k : ℕ) : FiniteRoutine (Port k) := read (List.finRange k)

/-- Actual public-word bytes embedded in the processor literal. -/
def bytes (pub : Fin k → Word w) : List Bool := (List.finRange k).flatMap (wordBits ∘ pub)

theorem bytes_length (pub : Fin k → Word w) : (bytes pub).length = k*w := by
  simp [bytes, List.length_flatMap, List.map_const', Function.comp_def]

/-- The decoder fills all initially empty public registers with the literal word values. -/
theorem runs (s : Stacks (Port k)) (pub : Fin k → Word w) (tail : List Bool)
    (hin : s .input = bytes pub ++ tail) (hw : s .width = List.replicate w true) (ht : s .tmp = [])
    (empty : ∀ i, s (.pub i) = []) :
    let out : Stacks (Port k) := fun | .input => tail | .pub i => wordBits (pub i) | p => s p
    (program k).Runs (k*(6*w+2)+1) s out := by
  have h := read_runs s (List.finRange k) (List.nodup_finRange k) pub tail hin hw ht
  have eq : loaded s (List.finRange k) pub tail = _ := show _ =
    (fun | .input => tail | .pub i => wordBits (pub i) | p => s p) from by
      funext p; cases p <;> simp [loaded, empty]
  simpa only [program, List.length_finRange, eq] using h

end TeamPublicWords

end BorderVNP
end Computability
end OAI
end
