-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0104
import OAI.Fused.B0074x0
import OAI.Fused.B0006

-- SOURCE OAI.Computability.VPVNP.RAMTapeISAPorts
section
/-!
# Stack bank and returning routines for fixed RAM instruction tables

The program counter is in finite control. Registers, the persistent word and
public words have distinct stack labels. The three stored private-log streams
share the address-log convention. Work ports 14 and 15 serve as scratch for
operand copies, independently of the arithmetic and address-log routines.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

/-- A finite control packaged with its entry, so separately typed opcode
routines can form a single fixed program by sequencing. -/
structure FiniteRoutine (K : Type) where
  /-- Finite control-state type of the returning stack routine. -/
  State : Type
  [finiteState : Fintype State]
  /-- Stack routine on the specified ports and finite control states. -/
  body : Routine K State

attribute [instance] FiniteRoutine.finiteState

namespace FiniteRoutine

variable {K L Q : Type}

/-- Package a returning stack routine with its finite control-state type. -/
def ofRoutine [Fintype Q] (r : Routine K Q) : FiniteRoutine K := ⟨Q, r⟩

/-- Sequence two finite routines so the return from the first enters the second. -/
def followedBy (a b : FiniteRoutine K) : FiniteRoutine K := ofRoutine (a.body.followedBy b.body)

/-- The finite routine that immediately returns. -/
def ret : FiniteRoutine K := ofRoutine Routine.ret

/-- Execution of the routine from the input bank to the output bank in the given number of
steps. -/
abbrev Runs [DecidableEq K] (a : FiniteRoutine K) (n : ℕ) (s t : Stacks K) := a.body.Runs n s t

theorem Runs.followedBy [DecidableEq K] {a b : FiniteRoutine K} {m n : ℕ} {s t u : Stacks K}
    (ha : a.Runs m s t) (hb : b.Runs n t u) : (a.followedBy b).Runs (m + n) s u :=
  Routine.Runs.followedBy ha hb

/-- Redirect the normal halts of a finite subprogram into the caller. Rejection
remains a rejecting halt. No extra step is charged for a normal return. -/
def ofStackCode [Fintype Q] (src : StackCode K Q) (ports : K → L) (entry : Q)
    (normal : Q → Bool) : FiniteRoutine L := ofRoutine {
  entry := entry
  code := fun q => if normal q then .goto none else
    (src q).rename ports (fun j => if normal j then none else some j) }

theorem runs_ofStackCode [Fintype Q] [DecidableEq K] [DecidableEq L]
    {src : StackCode K Q} {ports : K → L} (hp : Function.Injective ports) {entry exit : Q}
    {normal : Q → Bool} (he : normal entry = false) (hx : normal exit = true)
    (hs : ∀ q, normal q = true → (src q).returns = true) (base : Stacks L)
    {t : ℕ} {s u : Stacks K} (h : StackRuns src t entry s exit u) :
    (ofStackCode src ports entry normal).Runs t (installStacks ports base s) (installStacks ports base u) := by
  let labels (q : Q) : Option Q := if normal q then none else some q
  let target := (ofStackCode src ports entry normal).body.standalone
  have hc (q : Q) (hn : (src q).returns = false) : target (labels q) = (src q).rename ports labels := by
    have hq : normal q = false := by
      cases h : normal q with
      | false => rfl
      | true => exact Bool.noConfusion ((hs q h).symm.trans hn)
    simp [target, labels, ofStackCode, ofRoutine, Routine.standalone, Routine.close, hq]
  have lifted := h.lift ports hp labels base hc
  simp only [labels, he, hx, Bool.false_eq_true, ite_false, ite_true] at lifted
  exact lifted

end FiniteRoutine

namespace ISA

open BurstRAM PrivateRAM

/-- Architectural, public, persistent, scratch, and private write-log stack labels for a fixed
instruction table. -/
inductive Port (r k : ℕ) where
  | reg (i : Fin r) | pub (i : Fin k) | persistent | work (i : Fin 16) | logPort (i : AddressLog.Port)
  deriving DecidableEq, Fintype

variable {r k w p : ℕ}

/-- Encode a private write log by its keys, values, and occupancy marks, with the other log
ports empty. -/
def logStacks (log : WriteLog w) : Stacks AddressLog.Port
  | .keys => AddressLog.keys log
  | .values => AddressLog.values log
  | .occupied => List.replicate log.length true
  | _ => []

/-- Between instructions, every work stack and address-log scratch stack is
empty. The architectural bank is independent of the program-counter label. -/
def bank (pub : Fin k → Word w) (persistent : Word w) (reg : Fin r → Word w) (log : WriteLog w) :
    Stacks (Port r k)
  | .reg i => wordBits (reg i)
  | .pub i => wordBits (pub i)
  | .persistent => wordBits persistent
  | .work _ => []
  | .logPort i => logStacks log i

/-- Encode the public words, persistent state, registers, and writes of a RAM configuration as
a stack bank. -/
def configBank (pub : Fin k → Word w) (c : LogConfig w p r) := bank pub c.persistent c.reg c.writes

theorem bank_updateReg (pub : Fin k → Word w) (persistent : Word w) (reg : Fin r → Word w)
    (log : WriteLog w) (i : Fin r) (v : Word w) :
    Function.update (bank pub persistent reg log) (.reg i) (wordBits v) =
      bank pub persistent (Function.update reg i v) log := by
  funext j
  cases j with
  | reg j => by_cases he : j = i <;> simp [bank, he]
  | pub | persistent | work | logPort => simp [bank]

end ISA
end RAMTape

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeISAOperand
section
/-!
# Architectural operand staging and scratch cleanup

Copies may read architectural, public, or temporary stacks. Two reserved
work stacks hold the reversed source and output during a copy. A same-register
copy is a separate no-op in the instruction dispatcher. Other instructions
stage their inputs before writing a destination that aliases an input.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open TapeWord BurstRAM

variable {r k w : ℕ}

/-- The port avoids work stacks 14 and 15, both reserved by operand copying. -/
def copySafe (i : Port r k) := i ≠ .work 14 ∧ i ≠ .work 15

/-- Route a copying scan to the source, destination, and the two reserved work stacks. -/
def copyPorts (src dst : Port r k) : ScanPort → Port r k
  | .left => src
  | .right => .work 14
  | .tmp => .work 15
  | .out => dst

theorem copyPorts_injective {src dst : Port r k} (hd : src ≠ dst) (hs : copySafe src)
    (ht : copySafe dst) : Function.Injective (copyPorts src dst) := by
  obtain ⟨hs₁, hs₂⟩ := hs
  obtain ⟨ht₁, ht₂⟩ := ht
  have hw : (Port.work 14 : Port r k) ≠ .work 15 := fun he => (by decide : (14 : Fin 16) ≠ 15) (Port.work.inj he)
  intro i j he
  cases i <;> cases j <;> simp_all [copyPorts]

private theorem install_copy {src dst : Port r k} (hd : src ≠ dst) (hs : copySafe src) (ht : copySafe dst)
    (s : Stacks (Port r k)) (h14 : s (.work 14) = []) (h15 : s (.work 15) = []) (out : List Bool) :
    installStacks (copyPorts src dst) s (scanStacks (s src) [] [] out) = Function.update s dst out := by
  have hp := copyPorts_injective hd hs ht
  funext j
  by_cases h : ∃ i, copyPorts src dst i = j
  · obtain ⟨i, rfl⟩ := h
    rw [installStacks_at hp]
    cases i <;> simp [copyPorts, scanStacks, Function.update, hd, Ne.symm ht.1, Ne.symm ht.2, h14, h15]
  · have hj : j ≠ dst := fun he => h ⟨.out, he.symm⟩
    rw [installStacks_outside _ _ (not_exists.mp h), Function.update_of_ne hj]

private def operandReturn {A : Type} : Operand.State A → Bool
  | .done _ => true
  | _ => false

private theorem operandReturn_halts {A : Type} (step : A → Bool → Bool × A) :
    ∀ q, operandReturn q = true → ((Operand.code step) q).returns = true := by
  intro q h
  cases q <;> simp_all [operandReturn, Operand.code]

/-- Copy a word from the source port to the destination with the finite operand scan. -/
def loadOperand (src dst : Port r k) : FiniteRoutine (Port r k) :=
  FiniteRoutine.ofStackCode (Operand.code Operand.copyBit) (copyPorts src dst) (.clear ()) operandReturn

theorem loadOperand_runs {src dst : Port r k} (hd : src ≠ dst) (hs : copySafe src) (ht : copySafe dst)
    (s : Stacks (Port r k)) (h14 : s (.work 14) = []) (h15 : s (.work 15) = []) :
    (loadOperand src dst).Runs ((s dst).length + 7 * (s src).length + 3) s (Function.update s dst (s src)) := by
  have h := FiniteRoutine.runs_ofStackCode (copyPorts_injective hd hs ht) (normal := operandReturn)
    rfl rfl (operandReturn_halts _) s (Operand.copy_run (s src) (s dst))
  rwa [install_copy hd hs ht s h14 h15, Function.update_eq_self, install_copy hd hs ht s h14 h15] at h

/-- Clear a stack by popping until the first empty test. -/
def clearPort (i : Port r k) : FiniteRoutine (Port r k) := FiniteRoutine.ofRoutine {
  entry := ()
  code := fun _ => .pop i fun b => b.map fun _ => () }

theorem clearPort_runs (i : Port r k) (s : Stacks (Port r k)) :
    (clearPort i).Runs ((s i).length + 1) s (Function.update s i []) := by
  suffices h : ∀ xs (t : Stacks (Port r k)), t i = xs →
      (clearPort i).Runs (xs.length + 1) t (Function.update t i []) by exact h _ s rfl
  intro xs
  induction xs with
  | nil =>
    intro t he
    have hs := StackStep.pop (s := t) (code := (clearPort i).body.standalone)
      (q := some (clearPort i).body.entry)
      (show (clearPort i).body.standalone (some (clearPort i).body.entry) =
          .pop i (fun b => b.map fun _ => ()) from rfl)
    rw [he] at hs
    exact .cons hs (.nil ..)
  | cons b xs ih =>
    intro t he
    have hs := StackStep.pop (s := t) (code := (clearPort i).body.standalone)
      (q := some (clearPort i).body.entry)
      (show (clearPort i).body.standalone (some (clearPort i).body.entry) =
          .pop i (fun b => b.map fun _ => ()) from rfl)
    rw [he] at hs
    have hr := ih (Function.update t i xs) (Function.update_self ..)
    rw [Function.update_idem] at hr
    exact .cons hs hr

/-- Load a fixed natural literal into the destination register using the persistent word to
determine the bit width. -/
def loadLiteral (n : ℕ) (dst : Fin r) : FiniteRoutine (Port r k) :=
  FiniteRoutine.ofStackCode (Operand.code (Operand.literalBit n)) (copyPorts .persistent (.reg dst))
    (.clear (Fin.last n)) operandReturn

theorem loadLiteral_run (n : ℕ) (dst : Fin r) (pub : Fin k → Word w) (persist : Word w)
    (reg : Fin r → Word w) (log : PrivateRAM.WriteLog w) :
    (loadLiteral n dst).Runs (8*w+3) (bank pub persist reg log)
      (bank pub persist (Function.update reg dst (Fin.ofNat (2^w) n)) log) := by
  let s := bank pub persist reg log
  obtain ⟨exit, h⟩ := Operand.literal_run n persist (s (.reg dst))
  have hd : (Port.persistent : Port r k) ≠ .reg dst := by simp
  have hs : copySafe (Port.persistent : Port r k) := by simp [copySafe]
  have ht : copySafe (Port.reg dst : Port r k) := by simp [copySafe]
  have hr := FiniteRoutine.runs_ofStackCode (copyPorts_injective hd hs ht) (normal := operandReturn)
    rfl (exit := .done exit) rfl (operandReturn_halts _) s h
  change (loadLiteral n dst).Runs ((s (.reg dst)).length + 7*w+3)
    (installStacks (copyPorts .persistent (.reg dst)) s (scanStacks (s .persistent) [] [] (s (.reg dst))))
    (installStacks (copyPorts .persistent (.reg dst)) s (scanStacks (s .persistent) [] [] (wordBits (Fin.ofNat _ n)))) at hr
  rw [install_copy hd hs ht s rfl rfl, Function.update_eq_self, install_copy hd hs ht s rfl rfl] at hr
  dsimp only [s] at hr
  rw [bank_updateReg] at hr
  convert hr using 1
  change 8*w+3 = (wordBits (reg dst)).length + 7*w+3
  rw [length_wordBits]
  omega

/-- A fresh call may initially have empty registers. The width template in
the persistent port determines the literal independently of the old register. -/
theorem loadLiteral_at (n : ℕ) (dst : Fin r) (s : Stacks (Port r k)) (persist : Word w)
    (hp : s .persistent = wordBits persist) (h14 : s (.work 14) = []) (h15 : s (.work 15) = []) :
    (loadLiteral n dst).Runs ((s (.reg dst)).length + 7*w+3) s
      (Function.update s (.reg dst) (wordBits (Fin.ofNat (2^w) n))) := by
  obtain ⟨exit, h⟩ := Operand.literal_run n persist (s (.reg dst))
  have hd : (Port.persistent : Port r k) ≠ .reg dst := by simp
  have hs : copySafe (Port.persistent : Port r k) := by simp [copySafe]
  have ht : copySafe (Port.reg dst : Port r k) := by simp [copySafe]
  have hr := FiniteRoutine.runs_ofStackCode (copyPorts_injective hd hs ht) (normal := operandReturn)
    rfl (exit := .done exit) rfl (operandReturn_halts _) s h
  rw [← hp] at hr
  rw [install_copy hd hs ht s h14 h15, Function.update_eq_self, install_copy hd hs ht s h14 h15] at hr
  exact hr

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeRoutinePorts
section
/-! # Preserving the caller's other stacks when running a finite routine -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

variable {K L Q : Type}

/-- Run an existing routine at the caller's physical port names. The control
states, including the normal return, are copied verbatim. -/
def FiniteRoutine.onPorts (r : FiniteRoutine K) (ports : K → L) : FiniteRoutine L :=
  .ofRoutine ⟨r.body.entry, fun q => (r.body.code q).rename ports id⟩

theorem FiniteRoutine.runs_onPorts [DecidableEq K] [DecidableEq L] (r : FiniteRoutine K)
    {ports : K → L} (hp : Function.Injective ports) (base : Stacks L) {t : ℕ} {s out : Stacks K}
    (h : r.Runs t s out) :
    (r.onPorts ports).Runs t (installStacks ports base s) (installStacks ports base out) := by
  have hh (q : Option r.State) (_ : (r.body.standalone q).returns = false) :
      (r.onPorts ports).body.standalone (id q) = (r.body.standalone q).rename ports id := by
    cases q <;> rfl
  exact h.lift ports hp id base hh

theorem installStacks_frame {ports : K → L} (hp : Function.Injective ports)
    {base target : Stacks L} {small : Stacks K} (hin : ∀ k, target (ports k) = small k)
    (hout : ∀ l, (∀ k, ports k ≠ l) → target l = base l) : installStacks ports base small = target := by
  funext l
  by_cases h : ∃ k, ports k = l
  · obtain ⟨k, rfl⟩ := h
    exact (installStacks_at hp base small k).trans (hin k).symm
  · exact (installStacks_outside base small (not_exists.mp h)).trans (hout l (not_exists.mp h)).symm

theorem FiniteRoutine.runs_onPorts_framed [DecidableEq K] [DecidableEq L] (r : FiniteRoutine K)
    {ports : K → L} (hp : Function.Injective ports) {s u : Stacks L} {small out : Stacks K}
    {t : ℕ} (h : r.Runs t small out) (hin : ∀ k, s (ports k) = small k)
    (hu : ∀ k, u (ports k) = out k) (hout : ∀ l, (∀ k, ports k ≠ l) → u l = s l) :
    (r.onPorts ports).Runs t s u := by
  have hrun := r.runs_onPorts hp s h
  rwa [installStacks_frame hp hin (fun _ _ => rfl), installStacks_frame hp hu hout] at hrun

theorem FiniteRoutine.runs_ofStackCode_framed [Fintype Q] [DecidableEq K] [DecidableEq L]
    {src : StackCode K Q} {ports : K → L} (hp : Function.Injective ports) {entry exit : Q}
    {normal : Q → Bool} (he : normal entry = false) (hx : normal exit = true)
    (hs : ∀ q, normal q = true → (src q).returns = true) {s u : Stacks L} {small out : Stacks K}
    {t : ℕ} (h : StackRuns src t entry small exit out) (hin : ∀ k, s (ports k) = small k)
    (hu : ∀ k, u (ports k) = out k) (hout : ∀ l, (∀ k, ports k ≠ l) → u l = s l) :
    (ofStackCode src ports entry normal).Runs t s u := by
  have hrun := runs_ofStackCode hp he hx hs s h
  rwa [installStacks_frame hp hin (fun _ _ => rfl), installStacks_frame hp hu hout] at hrun

end RAMTape

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapePrivateISABank
section
/-!
# Staging registers on the private-log ports

The private load and store routines share two staging words. All remaining
architectural ports retain their values while the log kernel is running.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM

variable {w r k : ℕ}

/-- A bank in which the query and output log ports are occupied. -/
def stagedBank (pub : Fin k → Word w) (persistent : Word w) (reg : Fin r → Word w)
    (log : WriteLog w) (query out : List Bool) : Stacks (Port r k)
  | .logPort .query => query
  | .logPort .out => out
  | port => bank pub persistent reg log port

@[simp] theorem stagedBank_empty (pub : Fin k → Word w) (s : Word w) (reg : Fin r → Word w)
    (log : WriteLog w) : stagedBank pub s reg log [] [] = bank pub s reg log := by
  funext j
  cases j with
  | logPort j => cases j <;> rfl
  | _ => rfl

theorem stagedBank_update_query (pub : Fin k → Word w) (s : Word w) (reg : Fin r → Word w)
    (log : WriteLog w) (query out x : List Bool) :
    Function.update (stagedBank pub s reg log query out) (.logPort .query) x =
      stagedBank pub s reg log x out := by
  funext j
  cases j with
  | logPort j => cases j <;> rfl
  | _ => rfl

theorem stagedBank_update_out (pub : Fin k → Word w) (s : Word w) (reg : Fin r → Word w)
    (log : WriteLog w) (query out x : List Bool) :
    Function.update (stagedBank pub s reg log query out) (.logPort .out) x =
      stagedBank pub s reg log query x := by
  funext j
  cases j with
  | logPort j => cases j <;> rfl
  | _ => rfl

theorem stagedBank_update_reg (pub : Fin k → Word w) (s : Word w) (reg : Fin r → Word w)
    (log : WriteLog w) (query out : List Bool) (i : Fin r) (v : Word w) :
    Function.update (stagedBank pub s reg log query out) (.reg i) (wordBits v) =
      stagedBank pub s (Function.update reg i v) log query out := by
  funext j
  cases j with
  | reg j => by_cases h : j = i <;> simp [stagedBank, bank, h]
  | logPort j => cases j <;> rfl
  | _ => rfl

theorem logPort_injective : Function.Injective (@Port.logPort r k) := fun _ _ => Port.logPort.inj

/-- Installing the ten streams of a native log routine replaces precisely
the staged query, output, and log. The ambient registers are preserved. -/
theorem install_logBank (pub : Fin k → Word w) (s : Word w) (reg : Fin r → Word w)
    (baseLog : WriteLog w) (a : Word w) (out : List Bool) (log : WriteLog w) :
    installStacks Port.logPort (bank pub s reg baseLog) (AddressLog.bank a out log).stacks =
      stagedBank pub s reg log (wordBits a) out := by
  funext j
  cases j with
  | logPort j =>
    rw [installStacks_at logPort_injective]
    cases j <;> rfl
  | reg | pub | persistent | work =>
    rw [installStacks_outside _ _ (by simp)]
    rfl

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SliceArithmeticCallClear
section
/-! # Reclaiming the finite workspace of a slice-field multiplication call -/

namespace OAI
namespace Computability
namespace VPVNP

namespace SliceArithmetic.CallClear

open RAMTape

variable {K : Type} [DecidableEq K]

/-- Discard the bits on one port and return on the first empty pop. -/
def clear (k : K) : FiniteRoutine K := FiniteRoutine.ofRoutine {
  entry := ()
  code := fun _ => .pop k fun b => b.map fun _ => () }

theorem clear_runs (k : K) (s : Stacks K) :
    (clear k).Runs ((s k).length + 1) s (Function.update s k []) := by
  generalize h : s k = bits
  induction bits generalizing s with
  | nil =>
    have step := StackStep.pop (s := s) (code := (clear k).body.standalone)
      (q := some ()) (show (clear k).body.standalone (some ()) = .pop k (fun b => b.map fun _ => ()) from rfl)
    rw [h] at step
    exact .cons step (.nil ..)
  | cons b bs ih =>
    have step := StackStep.pop (s := s) (code := (clear k).body.standalone)
      (q := some ()) (show (clear k).body.standalone (some ()) = .pop k (fun x => x.map fun _ => ()) from rfl)
    rw [h] at step
    have run := ih (Function.update s k bs) (Function.update_self ..)
    rw [Function.update_idem] at run
    exact .cons step run

/-- A fixed table of ports to erase before a normal return. -/
def cleanup : List K → FiniteRoutine K
  | [] => .ret
  | i :: is => (clear i).followedBy (cleanup is)

/-- Stack bank obtained by emptying the specified ports and retaining all other contents. -/
def erased (ks : List K) (s : Stacks K) : Stacks K :=
  fun k => if k ∈ ks then [] else s k

theorem cleanup_runs (ks : List K) (s : Stacks K) (bound : ℕ)
    (h : ∀ i ∈ ks, (s i).length ≤ bound) :
    ∃ t ≤ ks.length * (bound + 1) + 1, (cleanup ks).Runs t s (erased ks s) := by
  induction ks generalizing s with
  | nil =>
    have he : erased [] s = s := by funext k; simp [erased]
    exact ⟨1, by simp, he.symm ▸ Routine.runs_ret s⟩
  | cons k ks ih =>
    obtain ⟨n, hn, tail⟩ := ih (Function.update s k []) (by
      intro j hj
      by_cases he : j = k
      · simp [he]
      · simpa [Function.update_of_ne he] using h j (List.mem_cons_of_mem k hj))
    have he : erased ks (Function.update s k []) = erased (k :: ks) s := by
      funext j
      by_cases h₁ : j = k <;> by_cases h₂ : j ∈ ks <;> simp [erased, h₁, h₂]
    rw [he] at tail
    have hk := h k (List.mem_cons_self ..)
    refine ⟨_, ?_, (clear_runs k s).followedBy tail⟩
    rw [List.length_cons, Nat.succ_mul]
    omega

end SliceArithmetic.CallClear

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.AdviceReturnBit
section
/-!
# Returning the result bit of a circuit evaluation

The interpreter leaves the last gate value on top of the stack of intermediate
values. The caller needs that one bit on its result stack and the valuation
stack empty for the next evaluation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AdviceReturnBit

private inductive Control where
  | read | drain (bit : Bool) | write (bit : Bool) | reject
  deriving Fintype

variable {K : Type}

private def body (src dst : K) : Routine K Control where
  entry := .read
  code
    | .read => .pop src fun b => some (b.elim .reject .drain)
    | .drain bit => .pop src fun b => some (b.elim (.write bit) fun _ => .drain bit)
    | .write bit => .push dst bit none
    | .reject => .halt false

/-- Save the head bit, drain the source stack and prepend that bit to the
destination. An empty source rejects. -/
def takeTopAndClear (src dst : K) : FiniteRoutine K := .ofRoutine (body src dst)

variable [DecidableEq K] {src dst : K}

private theorem drain_runs (hne : src ≠ dst) (s : Stacks K) (bit : Bool) (tail : List Bool) :
    StackRuns (body src dst).standalone (tail.length + 2) (some (.drain bit))
      (Function.update s src tail) none (Function.update (Function.update s src []) dst (bit :: s dst)) := by
  induction tail with
  | nil =>
    apply StackRuns.cons (.pop rfl)
    simp only [Function.update_self, List.head?_nil, List.tail_nil, Option.elim_none, Function.update_idem]
    simpa only [List.length_nil, Function.update_of_ne hne.symm] using
      (StackRuns.cons (StackStep.push (code := (body src dst).standalone) (s := Function.update s src [])
        (q := some (.write bit)) rfl) (.nil ..))
  | cons b tail ih =>
    apply StackRuns.cons (.pop rfl)
    simpa only [List.length_cons, Function.update_self, List.head?_cons, List.tail_cons, Option.elim_some,
      Function.update_idem] using ih

/-- Each discarded bit costs one pop. The other three steps read the answer,
test the empty source and push the answer on the destination. -/
theorem takeTopAndClear_runs (hne : src ≠ dst) (s : Stacks K) (bit : Bool) (tail : List Bool)
    (hsrc : s src = bit :: tail) :
    (takeTopAndClear src dst).Runs (tail.length + 3) s
      (Function.update (Function.update s src []) dst (bit :: s dst)) := by
  change StackRuns (body src dst).standalone _ (some .read) s none _
  apply StackRuns.cons (.pop rfl)
  simpa only [hsrc, List.head?_cons, List.tail_cons, Option.elim_some] using drain_runs hne s bit tail

end RAMTape.AdviceReturnBit

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSuccessorFields
section
/-!
# Splitting the successor wire on the physical incident tape

One unary width stack supplies a count for each of the eight words. After each
word, the reader restores this count and reverses the saved bits into their
destination stack, preserving the least-significant-bit-first representation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SuccessorFields

/-- Stacks for extracting one fixed-width word from the incident bit stream. -/
inductive WordPort where
  | input | width | tmp | out
  deriving DecidableEq

instance : Fintype WordPort := derive_fintype% _

/-- Control states for collecting a word, restoring its unary width, and rejecting an exhausted
incident stream. -/
inductive Phase where
  | collect | readBit | save (bit : Bool) | restore | put (bit : Bool) | mark | done | reject
  deriving DecidableEq, Fintype

/-- Read one field of the width given in unary, then restore its markers for the next field. -/
def wordCode : StackCode WordPort Phase
  | .collect => .pop .width fun mark => mark.elim .restore fun _ => .readBit
  | .readBit => .pop .input fun b => b.elim .reject .save
  | .save b => .push .tmp b .collect
  | .restore => .pop .tmp fun b => b.elim .done .put
  | .put b => .push .out b .mark
  | .mark => .push .width true .restore
  | .done => .halt true
  | .reject => .halt false

private def wordStacks (input width tmp out : List Bool) : Stacks WordPort
  | .input => input
  | .width => width
  | .tmp => tmp
  | .out => out

private theorem update_wordStacks (input width tmp out new : List Bool) (k : WordPort) :
    Function.update (wordStacks input width tmp out) k new = match k with
      | .input => wordStacks new width tmp out
      | .width => wordStacks input new tmp out
      | .tmp => wordStacks input width new out
      | .out => wordStacks input width tmp new := by
  funext j
  cases k <;> cases j <;> rfl

local macro "field_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_)
  <;> simp only [wordStacks, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
    Option.elim_some, Option.elim_none, update_wordStacks])

private theorem collect_runs (data suffix tmp out : List Bool) :
    StackRuns wordCode (3 * data.length + 1) .collect
      (wordStacks (data ++ suffix) (List.replicate data.length true) tmp out)
      .restore (wordStacks suffix [] (data.reverse ++ tmp) out) := by
  induction data generalizing tmp with
  | nil =>
    simp only [List.length_nil, List.nil_append, List.reverse_nil, List.replicate_zero,
      Nat.mul_zero, Nat.zero_add]
    field_step
    exact .nil ..
  | cons b data ih =>
    simp only [List.length_cons, List.cons_append, List.replicate_succ, List.reverse_cons,
      List.append_assoc, Nat.mul_succ]
    field_step
    field_step
    field_step
    exact ih (b :: tmp)

private theorem restore_runs (input width tmp out : List Bool) :
    StackRuns wordCode (3 * tmp.length + 1) .restore (wordStacks input width tmp out)
      .done (wordStacks input (List.replicate tmp.length true ++ width) [] (tmp.reverse ++ out)) := by
  induction tmp generalizing width out with
  | nil =>
    simp only [List.length_nil, List.nil_append, List.reverse_nil, List.replicate_zero,
      Nat.mul_zero, Nat.zero_add]
    field_step
    exact .nil ..
  | cons b tmp ih =>
    simp only [List.length_cons, List.replicate_succ', List.reverse_cons, List.append_assoc,
      List.singleton_append, Nat.mul_succ]
    field_step
    field_step
    field_step
    exact ih (true :: width) (b :: out)

/-- Extract the given word in its original order, restoring its unary width. -/
theorem word_runs (s : Stacks WordPort) (data suffix : List Bool)
    (hin : s .input = data ++ suffix) (hw : s .width = List.replicate data.length true)
    (ht : s .tmp = []) :
    StackRuns wordCode (6 * data.length + 2) .collect s .done
      (Function.update (Function.update s .input suffix) .out (data ++ s .out)) := by
  have hc := collect_runs data suffix [] (s .out)
  simp only [List.append_nil] at hc
  have hr := restore_runs suffix [] data.reverse (s .out)
  simp only [List.append_nil, List.length_reverse, List.reverse_reverse] at hr
  have hs : wordStacks (data ++ suffix) (List.replicate data.length true) [] (s .out) = s := by
    funext k
    cases k <;> simp [wordStacks, hin, hw, ht]
  have hf : wordStacks suffix (List.replicate data.length true) [] (data ++ s .out) =
      Function.update (Function.update s .input suffix) .out (data ++ s .out) := by
    funext k
    cases k <;> simp [wordStacks, hw, ht]
  rw [hs] at hc
  rw [hf] at hr
  convert hc.trans hr using 1
  omega

/-- Shared input, width, and scratch stacks and the eight individual successor word stacks. -/
inductive Port where
  | input | width | tmp | word (index : Fin 8)
  deriving DecidableEq, Fintype

private def wordPorts (i : Fin 8) : WordPort → Port
  | .input => .input
  | .width => .width
  | .tmp => .tmp
  | .out => .word i

private theorem wordPorts_injective (i : Fin 8) : Function.Injective (wordPorts i) := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

private def wordReturn (q : Phase) := decide (q = .done)

private def one (i : Fin 8) : FiniteRoutine Port :=
  FiniteRoutine.ofStackCode wordCode (wordPorts i) .collect wordReturn

private theorem one_runs (i : Fin 8) (s : Stacks Port) (data suffix : List Bool)
    (hin : s .input = data ++ suffix) (hw : s .width = List.replicate data.length true)
    (ht : s .tmp = []) : (one i).Runs (6 * data.length + 2) s
      (Function.update (Function.update s .input suffix) (.word i) (data ++ s (.word i))) := by
  let small := s ∘ wordPorts i
  apply FiniteRoutine.runs_ofStackCode_framed (wordPorts_injective i) (normal := wordReturn)
    (entry := .collect) (exit := .done) rfl rfl
    (fun q h => by have hq : q = .done := of_decide_eq_true h; subst q; rfl)
    (word_runs small data suffix hin hw ht) (fun _ => rfl)
  · intro k
    cases k <;> simp [wordPorts, small]
  · intro l hl
    have ho : l ≠ .word i := Ne.symm (hl .out)
    have hi : l ≠ .input := Ne.symm (hl .input)
    simp [ho, hi]

/-- The indices of the eight words are fixed in the finite control. -/
private def indices := List.ofFn (id : Fin 8 → Fin 8)

private def readList : List (Fin 8) → FiniteRoutine Port
  | [] => FiniteRoutine.ret
  | i :: is => (one i).followedBy (readList is)

private def afterList (s : Stacks Port) (data : Fin 8 → List Bool)
    (is : List (Fin 8)) (suffix : List Bool) : Stacks Port
  | .input => suffix
  | .word i => if i ∈ is then data i ++ s (.word i) else s (.word i)
  | .tmp => s .tmp
  | .width => s .width

private theorem readList_runs
    (w : ℕ) (data : Fin 8 → List Bool) (hdata : ∀ i, (data i).length = w)
    (is : List (Fin 8)) (hd : is.Nodup) (s : Stacks Port) (suffix : List Bool)
    (hin : s .input = is.flatMap data ++ suffix) (hw : s .width = List.replicate w true)
    (ht : s .tmp = []) :
    (readList is).Runs (is.length * (6*w+2) + 1) s (afterList s data is suffix) := by
  induction is generalizing s with
  | nil =>
    have he : afterList s data [] suffix = s := by
      funext k
      cases k <;> simp_all [afterList]
    rw [he]
    rw [List.length_nil, Nat.zero_mul, Nat.zero_add]
    exact Routine.runs_ret s
  | cons i is ih =>
    let rest := is.flatMap data ++ suffix
    let mid := Function.update (Function.update s .input rest) (.word i) (data i ++ s (.word i))
    have h₁ : (one i).Runs (6*w+2) s mid := by
      rw [← hdata i]
      exact one_runs i s (data i) rest (by simpa [rest, List.append_assoc] using hin)
        (by simpa [hdata] using hw) ht
    have h₂ := ih (List.nodup_cons.mp hd).2 mid (by simp [mid, rest])
      (by simpa [mid] using hw) (by simpa [mid] using ht)
    have he : afterList mid data is suffix = afterList s data (i :: is) suffix := by
      have hi := (List.nodup_cons.mp hd).1
      funext k
      cases k with
      | word j =>
        by_cases hj : j = i
        · subst j
          simp [afterList, mid, hi]
        · simp [afterList, mid, hj]
      | input | width | tmp => simp [afterList, mid]
    rw [he] at h₂
    change ((one i).followedBy (readList is)).Runs ((is.length+1)*(6*w+2)+1) s _
    rw [Nat.succ_mul, show is.length * (6*w+2) + (6*w+2) + 1 =
      (6*w+2) + (is.length * (6*w+2) + 1) by omega]
    exact h₁.followedBy h₂

/-- After reading, the next field starts at the top of the input stack. The
public width and the scratch stack have their original contents. -/
def result (s : Stacks Port) (data : Fin 8 → List Bool) (suffix : List Bool) : Stacks Port
  | .input => suffix
  | .word i => data i ++ s (.word i)
  | .width => s .width
  | .tmp => s .tmp

private theorem readEight_runs
    (w : ℕ) (data : Fin 8 → List Bool) (hdata : ∀ i, (data i).length = w)
    (s : Stacks Port) (suffix : List Bool) (hin : s .input = (List.ofFn data).flatten ++ suffix)
    (hw : s .width = List.replicate w true) (ht : s .tmp = []) :
    (readList indices).Runs (8*(6*w+2)+1) s (result s data suffix) := by
  have hi : indices.flatMap data = (List.ofFn data).flatten := by
    rw [List.flatMap_def, indices, List.map_ofFn]
    rfl
  have he : afterList s data indices suffix = result s data suffix := by
    funext k
    cases k with
    | word i =>
      have hm : i ∈ indices := List.mem_ofFn.mpr ⟨i, rfl⟩
      simp [afterList, result, hm]
    | input | tmp | width => rfl
  have h := readList_runs w data hdata indices (by decide) s suffix (hi ▸ hin) hw ht
  rwa [he, show indices.length = 8 from List.length_ofFn] at h

/-- The eight-word program is independent of the bit width and of all wire values. -/
def read {K : Type} (ports : Port → K) : FiniteRoutine K := (readList indices).onPorts ports

/-- Read an arbitrary successor field, including noncanonical encodings. The
same instruction count applies to every input with the public field lengths. -/
theorem read_runs {K : Type} [DecidableEq K] (ports : Port → K) (hp : Function.Injective ports)
    (s : Stacks K) (w : ℕ) (data : Fin 8 → List Bool) (suffix : List Bool)
    (hdata : ∀ i, (data i).length = w)
    (hin : s (ports .input) = (List.ofFn data).flatten ++ suffix)
    (hw : s (ports .width) = List.replicate w true) (ht : s (ports .tmp) = []) :
    (read ports).Runs (8*(6*w+2)+1) s (installStacks ports s (result (s ∘ ports) data suffix)) := by
  have run := (readList indices).runs_onPorts hp s
    (readEight_runs w data hdata (s ∘ ports) suffix hin hw ht)
  rwa [installStacks_eq hp s (s ∘ ports) (fun _ => rfl)] at run

/-- The physical input tape is the row-major concatenation of fixed-width fields. -/
theorem raw_eq_flatten {α : Type*} {k w : ℕ} (b : Fin (k * w) → α) :
    List.ofFn b = (List.ofFn fun i : Fin k =>
      List.ofFn fun j : Fin w => b (finProdFinEquiv (i, j))).flatten := by
  simpa only [finProdFinEquiv, Equiv.coe_fn_mk, Nat.mul_comm w, Nat.add_comm] using List.ofFn_mul b

/-- Decoding the word array preserves every bit, including for malformed successor messages. -/
theorem raw_eq_flatten_words {k w : ℕ} (b : Fin (k * w) → Bool) :
    List.ofFn b = (List.ofFn fun i : Fin k =>
      BurstRAM.wordBits ((RAMSerialization.arrayBits k w).symm b i)).flatten := by
  rw [raw_eq_flatten]
  congr 1
  apply congrArg List.ofFn
  funext i
  unfold BurstRAM.wordBits
  apply congrArg List.ofFn
  funext j
  simpa only [Equiv.apply_symm_apply] using
    RAMSerialization.arrayBits_at ((RAMSerialization.arrayBits k w).symm b) i j

/-- Specialization to a successor wire in the serial transcript. -/
theorem read_raw_runs {K : Type} [DecidableEq K] (ports : Port → K) (hp : Function.Injective ports)
    (s : Stacks K) {w : ℕ} (bits : Fin (8*w) → Bool) (suffix : List Bool)
    (hin : s (ports .input) = List.ofFn bits ++ suffix)
    (hw : s (ports .width) = List.replicate w true) (ht : s (ports .tmp) = []) :
    (read ports).Runs (8*(6*w+2)+1) s (installStacks ports s (result (s ∘ ports)
      (fun i => BurstRAM.wordBits ((RAMSerialization.arrayBits 8 w).symm bits i)) suffix)) := by
  apply read_runs ports hp s w _ suffix (fun _ => BurstRAM.length_wordBits _)
  · rwa [← raw_eq_flatten_words]
  · exact hw
  · exact ht

open RAMLayout

/-- The incident stack exposes its send field, then its receive field, then
the unchanged sorting wires. This includes both zero-clamped boundary fields. -/
theorem incident_prefix {α : Type*} {d H w : ℕ} (inc : Fin (width d H w) → α) :
    List.ofFn inc =
      List.ofFn (fun j => inc (offset d H w (.inl (0, j)))) ++
      List.ofFn (fun j => inc (offset d H w (.inl (1, j)))) ++
      (List.ofFn inc).drop (16*w) := by
  let head := fun i : Fin (2*(8*w)) => inc (Fin.castAdd (layerCount d * (2*blockBits H w)) i)
  let tail := fun i : Fin (layerCount d * (2*blockBits H w)) => inc (Fin.natAdd (2*(8*w)) i)
  have hs : List.ofFn inc = List.ofFn head ++ List.ofFn tail := List.ofFn_add
  have hd : (List.ofFn inc).drop (16*w) = List.ofFn tail := by
    rw [hs, show 16*w = (List.ofFn head).length by simp [head]; omega, List.drop_left]
  rw [hd, hs, raw_eq_flatten head]
  simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl

end RAMTape.SuccessorFields

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortRowAddressScan
section
/-! # Indexed bit reads and stride-bit flips in the row address machine -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRowAddress.IndexScan

open TapeWord

/-- Read a little-endian bit with zero extension. -/
def read : ℕ → List Bool → Bool
  | _, [] => false
  | 0, b :: _ => b
  | j+1, _ :: bs => read j bs

/-- Toggle a bit within a fixed width. An out-of-range index preserves the word. -/
def flip : ℕ → List Bool → List Bool
  | _, [] => []
  | 0, b :: bs => (!b) :: bs
  | j+1, b :: bs => b :: flip j bs

@[simp] theorem length_flip (j : ℕ) (xs : List Bool) : (flip j xs).length = xs.length := by
  induction xs generalizing j with
  | nil => simp [flip]
  | cons b xs ih => cases j <;> simp [flip, ih]

theorem read_value (j : ℕ) (xs : List Bool) : read j xs = (value xs).testBit j := by
  induction xs generalizing j with
  | nil => simp [value, read]
  | cons b xs ih =>
    have h : b.toNat < 2^1 := by cases b <;> decide
    rw [value, Nat.add_comm, ← pow_one (2 : ℕ), Nat.testBit_two_pow_mul_add _ h]
    cases j with
    | zero => cases b <;> rfl
    | succ j => simpa [read] using ih j

private theorem read_flip (j k : ℕ) (xs : List Bool) :
    read k (flip j xs) = (read k xs ^^ decide (j = k ∧ j < xs.length)) := by
  induction xs generalizing j k with
  | nil => simp [read, flip]
  | cons b xs ih =>
    cases j <;> cases k <;> simp [read, flip, ih]

theorem flip_value (j : ℕ) (xs : List Bool) :
    value (flip j xs) = if j < xs.length then RAMSort.partner j (value xs) else value xs := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [← read_value, read_flip, read_value]
  by_cases h : j < xs.length <;> simp [h, RAMSort.partner, Nat.testBit_two_pow]

/-- The bit stream, unary position counter, reverse buffer and one-bit result of an indexed
address scan. -/
inductive Port where | bits | count | rev | flag
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Control for consuming the unary index, recording or flipping the addressed bit, draining
the remaining stream and reporting the result. -/
inductive State where
  | scan | count (b : Bool) | write (b : Bool) (found : Option Bool)
  | rest (b : Bool) | clear (b : Bool) | report (b : Bool) | done
  deriving DecidableEq, Fintype

/-- The same scan is used in two modes. A read returns the observed bit.
A partner scan emits the modified word in high-to-low order and returns
whether the stride bit belongs to the row. -/
def code (peer : Bool) : StackCode Port State
  | .scan => .pop .bits fun x => x.elim (.clear false) .count
  | .count b => .pop .count fun x => x.elim (.write (!b) (some b)) (fun _ => .write b none)
  | .write b found =>
    let next := found.elim .scan .rest
    if peer then .push .rev b next else .goto next
  | .rest b => .pop .bits fun x => x.elim (.clear (peer || b)) (fun z => .write z (some b))
  | .clear b => .pop .count fun x => x.elim (.report b) (fun _ => .clear b)
  | .report b => .push .flag b .done
  | .done => .halt true

/-- Install the source bits, remaining count, reversed bits and result flag on their
indexed-scan ports. -/
def bank (xs count rev flag : List Bool) : Stacks Port
  | .bits => xs
  | .count => count
  | .rev => rev
  | .flag => flag

private theorem set_bank (xs n rev flag v : List Bool) (p : Port) :
    Function.update (bank xs n rev flag) p v = match p with
      | .bits => bank v n rev flag
      | .count => bank xs v rev flag
      | .rev => bank xs n v flag
      | .flag => bank xs n rev v := by
  cases p <;> funext k <;> cases k <;> rfl

local macro "scan_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_
         | refine StackRuns.cons (.goto rfl) ?_)
  <;> simp only [bank, List.replicate_succ, List.replicate_zero, List.head?_cons, List.head?_nil,
    List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_bank])

private theorem clear_run (peer b : Bool) (j : ℕ) (rev flag : List Bool) :
    StackRuns (code peer) (j+2) (.clear b) (bank [] (List.replicate j true) rev flag)
      .done (bank [] [] rev (b :: flag)) := by
  induction j with
  | zero => scan_step; scan_step; exact .nil ..
  | succ j ih => scan_step; exact ih

private theorem rest_run (peer b : Bool) (xs rev flag : List Bool) :
    StackRuns (code peer) (2*xs.length+3) (.rest b) (bank xs [] rev flag)
      .done (bank [] [] (if peer then xs.reverse ++ rev else rev) ((peer || b) :: flag)) := by
  induction xs generalizing rev with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, List.reverse_nil, List.nil_append, ite_self]
    scan_step
    exact clear_run peer _ 0 _ _
  | cons c xs ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc, List.singleton_append]
    scan_step
    cases peer <;> simp only [Bool.false_eq_true, ↓reduceIte] at ih ⊢ <;> scan_step <;> exact ih _

theorem scan_run (peer : Bool) (j : ℕ) (xs rev flag : List Bool) :
    ∃ t ≤ 3*xs.length+j+3, StackRuns (code peer) t .scan (bank xs (List.replicate j true) rev flag)
      .done (bank [] [] (if peer then (flip j xs).reverse ++ rev else rev)
        ((if peer then decide (j < xs.length) else read j xs) :: flag)) := by
  induction xs generalizing j rev with
  | nil =>
    refine ⟨(j+2)+1, by simp, ?_⟩
    simp only [flip, read, List.length_nil, List.reverse_nil, List.nil_append, ite_self, Nat.not_lt_zero,
      decide_false]
    scan_step
    exact clear_run peer false j rev flag
  | cons c xs ih =>
    cases j with
    | zero =>
      refine ⟨2*xs.length+3+3, by simp; omega, ?_⟩
      simp only [read, flip, List.length_cons, Nat.zero_lt_succ, decide_true, List.reverse_cons,
        List.append_assoc, List.singleton_append]
      scan_step
      scan_step
      cases peer <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> scan_step
      · simpa using rest_run false c xs rev flag
      · simpa using rest_run true c xs ((!c)::rev) flag
    | succ j =>
      let out := if peer then c :: rev else rev
      obtain ⟨t, ht, h⟩ := ih j out
      refine ⟨t+3, by simp; omega, ?_⟩
      simp only [read, flip, List.length_cons, Nat.succ_lt_succ_iff, List.reverse_cons,
        List.append_assoc, List.singleton_append]
      scan_step
      scan_step
      cases peer <;> simp only [out, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> scan_step <;> exact h

/-- Read the requested bit with zero extension, or in peer mode toggle it when present and
produce the reversed partner bits and local-stride flag. -/
def routine (peer : Bool) : FiniteRoutine Port :=
  FiniteRoutine.ofStackCode (code peer) id .scan (· == .done)

theorem runs (peer : Bool) (j : ℕ) (xs : List Bool) :
    ∃ t ≤ 3*xs.length+j+3, (routine peer).Runs t (bank xs (List.replicate j true) [] [])
      (bank [] [] (if peer then (flip j xs).reverse else [])
        [if peer then decide (j < xs.length) else (value xs).testBit j]) := by
  obtain ⟨t, ht, run⟩ := scan_run peer j xs [] []
  simp only [List.append_nil, read_value] at run
  refine ⟨t, ht, ?_⟩
  exact FiniteRoutine.runs_ofStackCode_framed Function.injective_id rfl rfl
    (fun q h => by simp only [beq_iff_eq] at h; subst q; rfl) run (fun _ => rfl) (fun _ => rfl)
    (fun k h => (h k rfl).elim)

end RAMTape.SortRowAddress.IndexScan

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortSchedule
section
/-!
# Finite control for the bitonic phase and stride loops

Start with one unary mark for each bit of the global wire address. Each
outer pop advances the phase. A preserved copy of the new phase drives
the inner loop, which presents the exponents in descending order. The
layer routine sees the actual unary phase and stride while it works on
the site's bit stacks.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortSchedule

open RAMSort Routine

/-- Unary loop counters and scratch stack for the phase and descending-stride loops of bitonic
sorting. -/
inductive Control | remaining | phase | stride | tmp
  deriving DecidableEq

instance : Fintype Control := derive_fintype% _

/-- Sorting schedule registers formed from the loop-control stacks and the caller's layer
registers. -/
abbrev Port (K : Type) := Control ⊕ K

/-- Initialize the remaining, phase, and stride stacks with unary marks, clear the temporary
stack, and retain the caller's data. -/
def bank {K : Type} (s : Stacks K) (left a j : ℕ) : Stacks (Port K)
  | .inl .remaining => List.replicate left true
  | .inl .phase => List.replicate a true
  | .inl .stride => List.replicate j true
  | .inl .tmp => []
  | .inr k => s k

variable {K : Type} [DecidableEq K]

private def copyPhase : FiniteRoutine (Port K) :=
  (FiniteRoutine.ofRoutine (Tally.copyAdd Control.phase .stride .tmp)).onPorts Sum.inl

private theorem copyPhase_run (s : Stacks K) (left a : ℕ) :
    copyPhase.Runs (5*a+2) (bank s left a 0) (bank s left a a) := by
  let registers : Tally.State Control
    | .remaining => left
    | .phase => a
    | _ => 0
  have h := Tally.copyAdd_runs Control.phase .stride .tmp (by decide) (by decide) (by decide) registers rfl
  apply FiniteRoutine.runs_onPorts_framed _ Sum.inl_injective h
  · intro i; cases i <;> rfl
  · intro i; cases i <;> simp [bank, Tally.encode, registers, Function.update]
  · rintro (i|k) h
    · exact (h i rfl).elim
    · rfl

private theorem change_left (s : Stacks K) (left next a j : ℕ) :
    Function.update (bank s left a j) (.inl .remaining) (List.replicate next true) = bank s next a j := by
  funext k; rcases k with c | k; cases c <;> simp [bank]; simp [bank]

private theorem change_stride (s : Stacks K) (left a j next : ℕ) :
    Function.update (bank s left a j) (.inl .stride) (List.replicate next true) = bank s left a next := by
  funext k; rcases k with c | k; cases c <;> simp [bank]; simp [bank]

private theorem incPhase_run (s : Stacks K) (left a : ℕ) :
    (push (Sum.inl Control.phase) true).Runs 1 (bank s left a 0) (bank s left (a+1) 0) := by
  convert runs_push (Sum.inl Control.phase) true (bank s left a 0) using 1
  funext i; rcases i with c | k; cases c <;> simp [bank, List.replicate_succ]; simp [bank]

variable (layer : FiniteRoutine (Port K))

private def eachStride : FiniteRoutine (Port K) :=
  .ofRoutine (popLoop (.inl .stride) (fun _ => true) (halt false) layer.body)

private def phaseBody : FiniteRoutine (Port K) :=
  ((FiniteRoutine.ofRoutine (push (Sum.inl Control.phase) true)).followedBy copyPhase).followedBy (eachStride layer)

/-- The stage counter lives on four bit stacks. Only the finite layer
control is incorporated into the surrounding transition table. -/
def program : FiniteRoutine (Port K) :=
  .ofRoutine (popLoop (.inl .remaining) (fun _ => true) (halt false) (phaseBody layer).body)

variable {X : Type*} {b : ℕ} (view : X → Stacks K) (next : X → Stage b → X) (limit : ℕ)

/-- The callback updates its data and preserves the phase and stride ports. -/
def LayerRuns : Prop :=
  ∀ (s : Stage b) (left : ℕ) (x : X), ∃ t ≤ limit,
    layer.Runs t (bank (view x) left s.phase s.stride) (bank (view (next x s)) left s.phase s.stride)

private theorem strides_run (h : LayerRuns layer view next limit) (a left : ℕ) (ha : a ≤ b)
    (k : ℕ) (hk : k ≤ a) (x : X) :
    ∃ t ≤ k*(limit+1)+1, (eachStride layer).Runs t (bank (view x) left a k)
      (bank (view ((strides b a ha k hk).foldl next x)) left a 0) := by
  induction k generalizing x with
  | zero =>
    simp only [strides, List.foldl_nil, eachStride, FiniteRoutine.Runs, FiniteRoutine.ofRoutine]
    exact ⟨1, by simp, Runs.popLoop_empty (Sum.inl Control.stride) (fun _ => true) (halt false) layer.body
      (s := bank (view x) left a 0) rfl⟩
  | succ k ih =>
    let s : Stage b := ⟨a, k, hk, ha⟩
    obtain ⟨u, hu, hc⟩ := h s left x
    obtain ⟨t, ht, htail⟩ := ih (by omega) (next x s)
    simp only [eachStride, FiniteRoutine.Runs, FiniteRoutine.ofRoutine] at htail
    have hh : (bank (view x) left a (k+1)) (.inl .stride) = true :: List.replicate k true := List.replicate_succ
    have run := Runs.popLoop_true_continue (Sum.inl Control.stride) (fun _ => true) (halt false) layer.body hh rfl
      (by rw [change_stride]; exact hc) htail
    refine ⟨_, ?_, run⟩
    rw [Nat.succ_mul]
    omega

private theorem phase_run (h : LayerRuns layer view next limit) (a left : ℕ) (ha : a+1 ≤ b) (x : X) :
    ∃ t ≤ 1 + (5*(a+1)+2) + ((a+1)*(limit+1)+1),
      (phaseBody layer).Runs t (bank (view x) left a 0)
        (bank (view ((strides b (a+1) ha (a+1) le_rfl).foldl next x)) left (a+1) 0) := by
  obtain ⟨t, ht, hh⟩ := strides_run layer view next limit h (a+1) left ha (a+1) le_rfl x
  have inc : (FiniteRoutine.ofRoutine (push (.inl Control.phase) true)).Runs 1
      (bank (view x) left a 0) (bank (view x) left (a+1) 0) := incPhase_run ..
  exact ⟨_, by omega, (inc.followedBy (copyPhase_run (view x) left (a+1))).followedBy hh⟩

private theorem remaining_run (h : LayerRuns layer view next limit) (x : X) (left a : ℕ) (htotal : a+left=b) :
    ∃ t ≤ left*((limit+6)*b+5)+1,
      (program layer).Runs t (bank (view ((phases b a (by omega)).foldl next x)) left a 0)
        (bank (view ((phases b b le_rfl).foldl next x)) 0 b 0) := by
  induction left generalizing a with
  | zero =>
    simp only [Nat.add_zero] at htotal
    subst b
    exact ⟨1, by simp, Runs.popLoop_empty (Sum.inl Control.remaining) (fun _ => true) (halt false)
      (phaseBody layer).body (s := bank (view ((phases a a le_rfl).foldl next x)) 0 a 0) rfl⟩
  | succ left ih =>
    let y := (phases b a (by omega)).foldl next x
    obtain ⟨u, hu, hc⟩ := phase_run layer view next limit h a left (by omega) y
    obtain ⟨t, ht, tail⟩ := ih (a+1) (by omega)
    simp only [program, FiniteRoutine.Runs, FiniteRoutine.ofRoutine] at tail
    have hs : (phases b (a+1) (by omega)).foldl next x = (strides b (a+1) (by omega) (a+1) le_rfl).foldl next y := by rw [phases, List.foldl_append]
    rw [hs] at tail
    have hh : bank (view y) (left+1) a 0 (.inl .remaining) = true :: List.replicate left true := List.replicate_succ
    have run := Runs.popLoop_true_continue (Sum.inl Control.remaining) (fun _ => true) (halt false)
      (phaseBody layer).body hh rfl (by rw [change_left]; exact hc) tail
    refine ⟨_, ?_, run⟩
    have hbound : 1+(1+(5*(a+1)+2)+((a+1)*(limit+1)+1)) ≤ (limit+6)*b+5 := calc
      _ = (limit+6)*(a+1)+5 := by ring
      _ ≤ _ := by gcongr; omega
    rw [Nat.succ_mul]
    omega

/-- From the initial unary global width, run every prescribed layer once
in chronological order. No address-width-dependent transition table is used. -/
theorem runs (h : LayerRuns layer view next limit) (x : X) :
    ∃ t ≤ b*((limit+6)*b+5)+1,
      (program layer).Runs t (bank (view x) b 0 0)
        (bank (view ((phases b b le_rfl).foldl next x)) 0 b 0) :=
  remaining_run layer view next limit h x b 0 (by omega)


/-- A bounded execution of each callback on the successive actual buffers.
This version permits callbacks whose run depends on having the appropriate
send and receive blocks at the front of the stream. -/
inductive Visits {b : ℕ} (layer : FiniteRoutine (Port K)) (limit : ℕ) :
    List (Stage b) → Stacks K → Stacks K → Prop
  | nil (x) : Visits layer limit [] x x
  | cons {s ss x y z t} (ht : t ≤ limit)
      (run : layer.Runs t (bank x (b-s.phase) s.phase s.stride) (bank y (b-s.phase) s.phase s.stride))
      (rest : Visits layer limit ss y z) : Visits layer limit (s::ss) x z

private theorem Visits.split {b : ℕ} {layer : FiniteRoutine (Port K)} {limit : ℕ}
    (ls rs : List (Stage b)) {x z : Stacks K} (h : Visits layer limit (ls++rs) x z) :
    ∃ y, Visits layer limit ls x y ∧ Visits layer limit rs y z := by
  induction ls generalizing x with
  | nil => exact ⟨x, .nil _, h⟩
  | cons s ss ih =>
    cases h with
    | cons ht run rest =>
      obtain ⟨y, first, tail⟩ := ih rest
      exact ⟨y, .cons ht run first, tail⟩

private theorem traceStrides {b limit : ℕ} (a : ℕ) (ha : a ≤ b) (k : ℕ) (hk : k ≤ a)
    {x z : Stacks K} (h : Visits layer limit (strides b a ha k hk) x z) :
    ∃ t ≤ k*(limit+1)+1, (eachStride layer).Runs t (bank x (b-a) a k) (bank z (b-a) a 0) := by
  induction k generalizing x with
  | zero =>
    cases h
    exact ⟨1, by simp, Runs.popLoop_empty (Sum.inl Control.stride) (fun _ => true) (halt false) layer.body
      (s := bank z (b-a) a 0) rfl⟩
  | succ k ih =>
    cases h with
    | @cons _ _ _ y _ u hu hc rest =>
      obtain ⟨t, ht, tail⟩ := ih (by omega) rest
      simp only [eachStride, FiniteRoutine.Runs, FiniteRoutine.ofRoutine] at tail
      have hh : bank x (b-a) a (k+1) (.inl .stride) = true :: List.replicate k true := List.replicate_succ
      have run := Runs.popLoop_true_continue (Sum.inl Control.stride) (fun _ => true) (halt false) layer.body hh rfl
        (by rw [change_stride]; exact hc) tail
      refine ⟨_, ?_, run⟩
      rw [Nat.succ_mul]
      omega

/-- The unvisited phase suffix after finishing phase `a`. -/
private def future (b a : ℕ) : (k : ℕ) → a+k ≤ b → List (Stage b)
  | 0, _ => []
  | k+1, h =>
    strides b (a+1) (by omega) (a+1) le_rfl ++ future b (a+1) k (by omega)

private theorem phases_future (b a k : ℕ) (h : a+k ≤ b) :
    phases b a (by omega) ++ future b a k h = phases b (a+k) h := by
  induction k generalizing a with
  | zero => simp [future]
  | succ k ih =>
    rw [future, ← List.append_assoc, ← phases]
    simpa only [Nat.add_assoc, Nat.add_comm 1 k] using ih (a+1) (by omega)

private theorem traceFuture {b limit : ℕ} (a k : ℕ) (hk : a+k=b) {x z : Stacks K}
    (h : Visits layer limit (future b a k hk.le) x z) :
    ∃ t ≤ k*((limit+6)*b+5)+1, (program layer).Runs t (bank x k a 0) (bank z 0 b 0) := by
  induction k generalizing a x with
  | zero =>
    cases h
    simp only [Nat.add_zero] at hk
    subst b
    exact ⟨1, by simp, Runs.popLoop_empty (Sum.inl Control.remaining) (fun _ => true) (halt false)
      (phaseBody layer).body (s := bank z 0 a 0) rfl⟩
  | succ k ih =>
    rw [future] at h
    obtain ⟨y, first, rest⟩ := h.split _ _
    obtain ⟨t, ht, hstr⟩ := traceStrides layer (a+1) (by omega) (a+1) le_rfl first
    rw [show b-(a+1)=k by omega] at hstr
    have inc : (FiniteRoutine.ofRoutine (push (.inl Control.phase) true)).Runs 1
        (bank x k a 0) (bank x k (a+1) 0) := incPhase_run ..
    have body := (inc.followedBy (copyPhase_run x k (a+1))).followedBy hstr
    obtain ⟨v, hv, tail⟩ := ih (a+1) (by omega) rest
    simp only [program, FiniteRoutine.Runs, FiniteRoutine.ofRoutine] at tail
    have hh : bank x (k+1) a 0 (.inl .remaining) = true :: List.replicate k true := List.replicate_succ
    have run := Runs.popLoop_true_continue (Sum.inl Control.remaining) (fun _ => true) (halt false)
      (phaseBody layer).body hh rfl (by rw [change_left]; exact body) tail
    refine ⟨_, ?_, run⟩
    have hbound : 1+(1+(5*(a+1)+2)+((a+1)*(limit+1)+1)) ≤ (limit+6)*b+5 := calc
      _ = (limit+6)*(a+1)+5 := by ring
      _ ≤ _ := by gcongr; omega
    rw [Nat.succ_mul k]
    omega

/-- Each callback need only run on the state it actually receives. -/
theorem runs_of_visits {b limit : ℕ} {x z : Stacks K} (h : Visits layer limit (phases b b le_rfl) x z) :
    ∃ t ≤ b*((limit+6)*b+5)+1, (program layer).Runs t (bank x b 0 0) (bank z 0 b 0) := by
  have eq : future b 0 b (by omega) = phases b b le_rfl := by
    simpa only [phases, List.nil_append, Nat.zero_add] using phases_future b 0 b (by omega)
  apply traceFuture layer 0 b (by omega)
  rwa [eq]


/-- Compose stage computations that consume a chronological suffix of the
incident stream. Local stages take an empty prefix. The final stage returns
whatever tail the caller placed after the sorting fields. -/
theorem Visits.of_stream {b limit : ℕ} (layer : FiniteRoutine (Port K)) {A : Type*}
    (data : A → List Bool → Stacks K) (update : A → Stage b → A) (field : Stage b → List Bool)
    (one : ∀ (x : A) (s : Stage b) (tail : List Bool), ∃ t ≤ limit,
      layer.Runs t (bank (data x (field s ++ tail)) (b-s.phase) s.phase s.stride)
        (bank (data (update x s) tail) (b-s.phase) s.phase s.stride))
    (ss : List (Stage b)) (x : A) (tail : List Bool) :
    Visits layer limit ss (data x (ss.flatMap field ++ tail)) (data (ss.foldl update x) tail) := by
  induction ss generalizing x with
  | nil => exact .nil _
  | cons s ss ih =>
    obtain ⟨t, ht, h⟩ := one x s (ss.flatMap field ++ tail)
    rw [List.flatMap_cons, List.append_assoc]
    exact .cons ht h (ih (update x s))

end RAMTape.SortSchedule

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortScheduleFields
section
/-!
# Streaming the physical exchange blocks in stage order

Local strides leave the incident stream untouched. At every cross-site
stride its next two whole blocks are the outgoing and incoming fields for
that layer. Thus one forward pass over the stream implements the address
formula of Lemma 10.1 without storing a numerical global wire address.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortSchedule

open RAMSort RAMLayout

/-- Physical layer number, present only for cross-site comparisons. -/
def exchangeNumber {b : ℕ} (h : ℕ) (s : Stage b) : Option ℕ :=
  if h ≤ s.stride then some (layerCount (s.phase-h-1) + (s.phase-s.stride-1)) else none

theorem exchangeNumber_eq {h d : ℕ} (s : Stage (h+d)) (hc : h ≤ s.stride) :
    exchangeNumber h s = some (((crossStageEquiv h d).symm ⟨s,hc⟩).ordinal.val) := by
  simp [exchangeNumber, hc, crossStageEquiv, Layer.ordinal]

private theorem strides_numbers {b : ℕ} (h a : ℕ) (ha : a ≤ b) (k : ℕ) (hk : k ≤ a) :
    (strides b a ha k hk).filterMap (exchangeNumber h) =
      List.range' (layerCount (a-h-1)+(a-k)) (k-h) := by
  induction k with
  | zero => simp [strides]
  | succ k ih =>
    rw [strides, List.filterMap_cons]
    by_cases hc : h ≤ k
    · have hcount : k+1-h = (k-h)+1 := by omega
      have hpos : layerCount (a-h-1)+(a-(k+1))+1 = layerCount (a-h-1)+(a-k) := by omega
      simp only [exchangeNumber, hc, ite_true, ih (by omega), hcount, List.range', hpos]
      congr 2
    · simp only [exchangeNumber, hc, ite_false, ih (by omega)]
      rw [show k-h=0 by omega, show k+1-h=0 by omega]
      rfl

private theorem phases_numbers {b : ℕ} (h a : ℕ) (ha : a ≤ b) :
    (phases b a ha).filterMap (exchangeNumber h) = List.range' 0 (layerCount (a-h)) := by
  induction a with
  | zero => simp [phases, layerCount]
  | succ a ih =>
    rw [phases, List.filterMap_append, ih, strides_numbers]
    simp only [Nat.sub_self, Nat.add_zero]
    by_cases hle : h ≤ a
    · have he : a+1-h=(a-h)+1 := by omega
      rw [he, Nat.add_sub_cancel]
      have ht (v : ℕ) : layerCount (v+1) = layerCount v + (v+1) := by
        rw [layerCount, layerCount, Nat.choose_succ_succ (v+1) 1, Nat.choose_one_right, Nat.add_comm]
      rw [ht]
      simpa only [Nat.zero_add] using
        (List.range'_append_1 (s := 0) (m := layerCount (a-h)) (n := a-h+1))
    · rw [show a+1-h=0 by omega, show a-h=0 by omega]
      rfl

/-- Reading two consecutive blocks per cross stride visits physical layer
ordinals from zero up to the full incident width, in exactly that order. -/
theorem exchangeNumbers (h d : ℕ) :
    (phases (h+d) (h+d) le_rfl).filterMap (exchangeNumber h) = List.range (layerCount d) := by
  simpa only [Nat.add_sub_cancel_left, List.range_eq_range'] using phases_numbers h (h+d) le_rfl

/-- Concatenating the blocks in execution order gives the same input stream
as iterating over their physical field indices. -/
theorem exchangeStream (h d : ℕ) (field : ℕ → List Bool) :
    ((phases (h+d) (h+d) le_rfl).filterMap (exchangeNumber h)).flatMap field =
      (List.range (layerCount d)).flatMap field := by rw [exchangeNumbers]


variable {d H w : ℕ}

/-- The two contiguous directions reserved for a physical layer ordinal. -/
def fieldPair (incident : Fin (width d H w) → Bool) (i : ℕ) : List Bool :=
  if hi : i < layerCount d then
    let layer := (layerEquiv d).symm ⟨i, hi⟩
    (List.ofFn fun j : Fin (blockBits H w) => incident (offset d H w (.inr (layer, 0, j)))) ++
      (List.ofFn fun j : Fin (blockBits H w) => incident (offset d H w (.inr (layer, 1, j))))
  else []

private theorem two_fields {n : ℕ} (f : Fin (2*n) → Bool) :
    List.ofFn f = (List.ofFn fun j : Fin n => f (finProdFinEquiv (0, j))) ++
      (List.ofFn fun j : Fin n => f (finProdFinEquiv (1, j))) := by
  rw [SuccessorFields.raw_eq_flatten]
  simp [List.ofFn_succ]

private theorem ordinal_map {α : Type*} (f : ℕ → α) (n : ℕ) :
    (List.ofFn fun i : Fin n => f i.val) = (List.range n).map f := by
  apply List.ext_getElem (by simp)
  intros
  simp

/-- The tape bytes consumed by the successor pass and by the chronological
stage loop are exactly the supplied incident bit vector, including for
arbitrary malformed record encodings. -/
theorem incident_stream (h : ℕ) (incident : Fin (width d H w) → Bool) :
    List.ofFn incident =
      (List.ofFn fun j : Fin (8*w) => incident (offset d H w (.inl (0,j)))) ++
      (List.ofFn fun j : Fin (8*w) => incident (offset d H w (.inl (1,j)))) ++
      ((phases (h+d) (h+d) le_rfl).filterMap (exchangeNumber h)).flatMap (fieldPair incident) := by
  rw [exchangeNumbers, List.flatMap_def, ← ordinal_map]
  apply (List.ofFn_add (n := 2*(8*w)) (m := layerCount d * (2*blockBits H w)) (f := incident)).trans
  congr 1
  · exact two_fields _
  · rw [SuccessorFields.raw_eq_flatten]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    rw [fieldPair, dite_eq_left i.isLt]
    have he : layerEquiv d ((layerEquiv d).symm i) = i := Equiv.apply_symm_apply _ _
    have pair (dir : Fin 2) (j : Fin (blockBits H w)) :
        offset d H w (.inr ((layerEquiv d).symm i, dir, j)) =
          Fin.natAdd (2*(8*w)) (finProdFinEquiv (i,finProdFinEquiv (dir,j))) := by
      change Fin.natAdd _ (finProdFinEquiv (layerEquiv d ((layerEquiv d).symm i), _)) = _
      rw [he]
    simpa only [pair] using
      (two_fields (fun j : Fin (2*blockBits H w) =>
        incident (Fin.natAdd (2*(8*w)) (finProdFinEquiv (i,j)))))

end RAMTape.SortSchedule

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeRoutineTotalPorts
section
/-!
# All-branch stopping bounds for framed stack routines

Installing an injective port map preserves each stack transition and both branches of every
choice. The same residual fuel is passed to the continuation, with the local outputs written
back into the caller's untouched frame.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.FiniteRoutine

variable {K L : Type} [DecidableEq K] [DecidableEq L]

/-- Transport the continuation predicate through the installed ports, at any control label. -/
theorem allStopsFrom_onPorts (r : FiniteRoutine K) (ports : K → L) (hp : Function.Injective ports)
    (base : Stacks L) (c : ℕ → Stacks L → Prop) (n : ℕ) (q : Option r.State) (s : Stacks K) :
    (r.onPorts ports).body.AllStopsFrom c n q (installStacks ports base s) ↔
      r.body.AllStopsFrom (fun fuel out => c fuel (installStacks ports base out)) n q s := by
  induction n generalizing q s with
  | zero => cases q <;> rfl
  | succ n ih =>
    cases q with
    | none => rfl
    | some q =>
      simp only [Routine.AllStopsFrom]
      have hcode : (r.onPorts ports).body.code q = (r.body.code q).rename ports id := rfl
      rw [hcode]
      cases r.body.code q <;> simp [installStacks_at hp, installStacks_update hp, ih]

/-- The local machine starts with exactly the caller's stacks at its named ports. -/
theorem allStops_onPorts (r : FiniteRoutine K) (ports : K → L) (hp : Function.Injective ports)
    (base : Stacks L) (c : ℕ → Stacks L → Prop) (n : ℕ) :
    (r.onPorts ports).body.AllStops c n base ↔
      r.body.AllStops (fun fuel out => c fuel (installStacks ports base out)) n (base ∘ ports) := by
  have h := allStopsFrom_onPorts r ports hp base c n (some r.body.entry) (base ∘ ports)
  rwa [installStacks_eq hp base (base ∘ ports) (fun _ => rfl)] at h

end RAMTape.FiniteRoutine

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.AdviceBitLookup
section
/-! # Reading a bit at a unary address in circuit advice

The instruction stream starts with one `true` per skipped value and a terminating
`false`. The routine saves the skipped prefix, copies the addressed bit to the
result stack, and restores the valuation stack in its original order.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AdviceBitLookup

/-- The four stacks used to consume a unary address, inspect the valuation, save its skipped
prefix, and return the selected bit. -/
inductive Port where
  | stream | values | scratch | result
  deriving DecidableEq

instance : Fintype Port :=
  ⟨{.stream, .values, .scratch, .result}, fun p => by cases p <;> simp⟩

/-- Finite control for skipping valuation bits, reading the addressed bit, and restoring the
skipped prefix in its original order. -/
inductive State where
  | index | skip | save (b : Bool) | read | replace (b : Bool) | write (b : Bool)
  | restore | put (b : Bool) | done | reject
  deriving DecidableEq, Fintype

/-- Fixed finite control. A missing delimiter or an out-of-bounds address rejects. -/
def code : StackCode Port State
  | .index => .pop .stream fun b => b.elim .reject fun v => if v then .skip else .read
  | .skip => .pop .values fun b => b.elim .reject .save
  | .save b => .push .scratch b .index
  | .read => .pop .values fun b => b.elim .reject .replace
  | .replace b => .push .values b (.write b)
  | .write b => .push .result b .restore
  | .restore => .pop .scratch fun b => b.elim .done .put
  | .put b => .push .values b .restore
  | .done => .halt true
  | .reject => .halt false

/-- Assign the supplied instruction stream, valuation, saved prefix, and output to their
respective lookup stacks. -/
def store (stream values scratch result : List Bool) : Stacks Port
  | .stream => stream
  | .values => values
  | .scratch => scratch
  | .result => result

private theorem update_store (a v s r xs : List Bool) (p : Port) :
    Function.update (store a v s r) p xs = match p with
      | .stream => store xs v s r
      | .values => store a xs s r
      | .scratch => store a v xs r
      | .result => store a v s xs := by
  funext q
  cases p <;> cases q <;> simp [store, Function.update]

local macro "lookup_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_)
  <;> simp only [update_store, store, List.head?_cons, List.tail_cons,
    List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, ite_true, ite_false,
    Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true])

private theorem scan (pre : List Bool) (bit : Bool) (rest stream saved result : List Bool) :
    StackRuns code (3 * pre.length + 4) .index
      (store (List.replicate pre.length true ++ false :: stream) (pre ++ bit :: rest) saved result)
      .restore (store stream (bit :: rest) (pre.reverse ++ saved) (bit :: result)) := by
  induction pre generalizing saved with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, List.replicate_zero, List.nil_append,
      List.reverse_nil]
    lookup_step; lookup_step; lookup_step; lookup_step
    exact .nil ..
  | cons a pre ih =>
    simp only [List.length_cons, Nat.mul_succ, List.replicate_succ, List.cons_append,
      List.reverse_cons, List.append_assoc]
    lookup_step; lookup_step; lookup_step
    exact ih (a :: saved)

private theorem restore (stream values saved result : List Bool) :
    StackRuns code (2 * saved.length + 1) .restore (store stream values saved result)
      .done (store stream (saved.reverse ++ values) [] result) := by
  induction saved generalizing values with
  | nil =>
    lookup_step
    exact .nil ..
  | cons a saved ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    lookup_step; lookup_step
    exact ih (a :: values)

/-- A lookup takes exactly five instructions per skipped bit and five fixed
instructions. Both the remaining advice and the old result tail are preserved. -/
theorem lookup_runs (values streamTail resultTail : List Bool) (k : ℕ) (hk : k < values.length) :
    StackRuns code (5 * k + 5) .index
      (store (List.replicate k true ++ false :: streamTail) values [] resultTail)
      .done (store streamTail values [] (values[k] :: resultTail)) := by
  have length_pre : (values.take k).length = k := by simp [hk.le]
  have split : values.take k ++ values[k] :: values.drop (k + 1) = values := by
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
  have fwd := scan (values.take k) values[k] (values.drop (k + 1)) streamTail [] resultTail
  have rev := restore streamTail (values[k] :: values.drop (k + 1)) (values.take k).reverse
    (values[k] :: resultTail)
  simp only [length_pre, split, List.append_nil] at fwd
  simp only [List.length_reverse, List.reverse_reverse, length_pre, split] at rev
  simpa only [show 3 * k + 4 + (2 * k + 1) = 5 * k + 5 by omega] using fwd.trans rev

/-- A normal lookup returns to its caller. The malformed-input halt still rejects. -/
def routine : FiniteRoutine Port := FiniteRoutine.ofStackCode code id .index (fun q => decide (q = .done))

theorem routine_runs (values streamTail resultTail : List Bool) (k : ℕ) (hk : k < values.length) :
    routine.Runs (5 * k + 5)
      (store (List.replicate k true ++ false :: streamTail) values [] resultTail)
      (store streamTail values [] (values[k] :: resultTail)) := by
  apply FiniteRoutine.runs_ofStackCode_framed Function.injective_id rfl rfl
    (fun q h => by simp only [decide_eq_true_eq] at h; subst q; rfl) (lookup_runs ..)
  · exact fun _ => rfl
  · exact fun _ => rfl
  · intro q h
    exact (h q rfl).elim

end RAMTape.AdviceBitLookup

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.EvaluatorRoutineFrame
section
/-! # Framing nondeterministic evaluator callbacks

Renaming a returning routine into a larger bank of stacks leaves every other
stack available to the scheduler. Each binary choice retains its two slots,
and the continuation receives the residual fuel on that particular path.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.FiniteRoutine

variable {K L : Type} [DecidableEq K] [DecidableEq L]

/-- Exact continuation semantics on a disjoint set of named ports. -/
theorem countFrom_onPorts (r : FiniteRoutine K) (ports : K → L) (hp : Function.Injective ports)
    (base : Stacks L) (c : ℕ → Stacks L → ℕ) (n : ℕ) (q : Option r.State) (s : Stacks K) :
    (r.onPorts ports).body.countFrom c n q (installStacks ports base s) =
      r.body.countFrom (fun fuel out => c fuel (installStacks ports base out)) n q s := by
  induction n generalizing q s with
  | zero => cases q <;> rfl
  | succ n ih =>
    cases q with
    | none => rfl
    | some q =>
      simp only [Routine.countFrom]
      have hcode : (r.onPorts ports).body.code q = (r.body.code q).rename ports id := rfl
      rw [hcode]
      cases r.body.code q <;> simp [installStacks_at hp, installStacks_update hp, ih]

/-- The entry point of a framed routine can be invoked from an arbitrary caller state. -/
theorem count_onPorts (r : FiniteRoutine K) (ports : K → L) (hp : Function.Injective ports)
    (base : Stacks L) (c : ℕ → Stacks L → ℕ) (n : ℕ) :
    (r.onPorts ports).body.count c n base =
      r.body.count (fun fuel out => c fuel (installStacks ports base out)) n (base ∘ ports) := by
  have h := countFrom_onPorts r ports hp base c n (some r.body.entry) (base ∘ ports)
  rwa [installStacks_eq hp base (base ∘ ports) (fun _ => rfl)] at h

end RAMTape.FiniteRoutine

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeWordISAClear
section
/-!
# Clearing a finite set of work stacks

An opcode may retain intermediate words at its return boundary. The caller
clears those stacks before the next instruction, using one pop per bit and
one empty-stack test per selected stack.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

variable {r k : ℕ}

/-- Clear each listed port by popping its bits until the stack is empty, then return. -/
def clearList : List (Port r k) → FiniteRoutine (Port r k)
  | [] => .ret
  | k :: ks => (clearPort k).followedBy (clearList ks)

/-- Clearing a stack twice has the same result as clearing it once. -/
def cleared (ks : List (Port r k)) (s : Stacks (Port r k)) : Stacks (Port r k) := fun i => if i ∈ ks then [] else s i

theorem clearList_runs (ks : List (Port r k)) (s : Stacks (Port r k)) (bound : ℕ)
    (h : ∀ i ∈ ks, (s i).length ≤ bound) :
    ∃ n ≤ ks.length * (bound + 1) + 1, (clearList ks).Runs n s (cleared ks s) := by
  induction ks generalizing s with
  | nil =>
    have he : cleared [] s = s := by funext i; simp [cleared]
    exact ⟨1, by simp, he.symm ▸ Routine.runs_ret s⟩
  | cons k ks ih =>
    obtain ⟨t, ht, run⟩ := ih (Function.update s k []) (by
      intro i hi
      by_cases he : i = k
      · simp [he]
      · simpa [Function.update_of_ne he] using h i (List.mem_cons_of_mem _ hi))
    have he : cleared ks (Function.update s k []) = cleared (k :: ks) s := by
      funext i
      by_cases hk : i = k <;> by_cases hi : i ∈ ks <;> simp [cleared, hk, hi]
    rw [he] at run
    refine ⟨(s k).length + 1 + t, ?_, (clearPort_runs k s).followedBy run⟩
    have hh := h k (by simp)
    simp only [List.length_cons, Nat.succ_mul]
    omega

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeWordShiftMove
section
/-!
# Stack transfers in the variable-shift machine

Each transfer pops the source and pushes its bits onto the destination.
The final empty-stack test accounts for one step beyond the two steps per
bit. Discarding the remaining shift amount needs only the pops.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.Shift

open RAMTape

local macro "move_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_)
  <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
    Option.elim_some, Option.elim_none, update_store])

local macro "transfer_stack " src:Lean.Parser.Tactic.elimTarget " into " dst:ident : tactic => `(tactic|
  induction $src generalizing $dst with
  | nil => move_step; exact .nil ..
  | cons b xs ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    move_step
    move_step
    exact ih (b :: $dst))

theorem prepare_run (left : Bool) (a d t o s : List Bool) :
    StackRuns (code left) (2 * t.length + 1) .prepare (store a d t o s)
      .loop (store a (t.reverse ++ d) [] o s) := by
  transfer_stack t into d

theorem reverseData_run (left : Bool) (a d t o s : List Bool) :
    StackRuns (code left) (2 * d.length + 1) .reverseData (store a d t o s)
      .restoreData (store a [] (d.reverse ++ t) o s) := by
  transfer_stack d into t

theorem restoreData_run (left : Bool) (a d t o s : List Bool) :
    StackRuns (code left) (2 * t.length + 1) .restoreData (store a d t o s)
      .finish (store a d [] (t.reverse ++ o) s) := by
  transfer_stack t into o

theorem reverseOut_run (left : Bool) (a d t o s : List Bool) :
    StackRuns (code left) (2 * o.length + 1) .reverseOut (store a d t o s)
      .done (store a d (o.reverse ++ t) [] s) := by
  transfer_stack o into t

theorem discard_run (left : Bool) (a d t o s : List Bool) :
    StackRuns (code left) (a.length + 1) .discard (store a d t o s)
      .finish (store [] d t o s) := by
  induction a with
  | nil => move_step; exact .nil ..
  | cons b a ih =>
    simp only [List.length_cons]
    move_step
    exact ih

end TapeWord.Shift

end VPVNP
end Computability
end OAI
end
