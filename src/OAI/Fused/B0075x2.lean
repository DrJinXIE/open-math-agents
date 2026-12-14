-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.VPVNP.PrimedInputRAMFlow

-- SOURCE OAI.Computability.VPVNP.PrimedInputRAMFlowRun
section
/-!
# Execution of a linked structured burst program

The interpreter for a finite control graph consumes one unit of fuel at
each label. Word operations use the native burst opcodes, and branches use
the supplied bit stream. The normal exit is a continuation, so the result
applies both to standalone calls and to blocks inside a larger program.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM.Flow

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w r k : ℕ}

/-- Continuation at a label with its updated registers and memory and the
remaining branch bits. -/
abbrev Next (pc : Type) (w r : ℕ) :=
  pc → Regs w r → Memory w → List Bool → Option (Report w)

/-- Interpret a single labeled jump on the current registers, memory and choice stream, passing
the result to the selected continuation. -/
def Jump.run {pc : Type} (pub : Fin k → Word w) (state : Word w) (next : Next pc w r)
    (i : Jump pc r k) (rs : Regs w r) (m : Memory w) (bits : List Bool) : Option (Report w) :=
  match i with
  | .line op dst => (op.effect pub state rs m).bind fun (ev,rs',m') ↦
      (next dst rs' m' bits).map (Report.prepend ev)
  | .ifEq l q y n => (next (if rs l = rs q then y else n) rs m bits).map (Report.prepend .tick)
  | .ifLt l q y n => (next (if rs l < rs q then y else n) rs m bits).map (Report.prepend .tick)
  | .branch y n =>
    match bits with
    | [] => none
    | b :: bs => (next (if b then y else n) rs m bs).map (Report.prepend (.choice b))

theorem Jump.run_map {A B : Type} (f : A → B) (pub : Fin k → Word w) (state : Word w)
    (next : Next B w r) (i : Jump A r k) (rs : Regs w r) (m : Memory w) (bits : List Bool) :
    (i.map f).run pub state next rs m bits = i.run pub state (next ∘ f) rs m bits := by
  cases i with
  | line op dst => rfl
  | ifEq l q y n => by_cases h : rs l = rs q <;> simp [Jump.map, Jump.run, h]
  | ifLt l q y n => by_cases h : rs l < rs q <;> simp [Jump.map, Jump.run, h]
  | branch y n => cases bits with
    | nil => rfl
    | cons b bs => cases b <;> rfl

/-- Execute a subgraph with a continuation at its normal exit. -/
def run (a : PrimedInputRAM.Flow r k) (pub : Fin k → Word w) (state : Word w)
    (exit : ℕ → Regs w r → Memory w → List Bool → Option (Report w)) :
    ℕ → a.Label → Regs w r → Memory w → List Bool → Option (Report w)
  | 0, _, _, _, _ => none
  | fuel+1, i, rs, m, bits =>
    (a.code i).run pub state (fun t ↦ match t with
      | none => exit fuel
      | some j => run a pub state exit fuel j) rs m bits

private theorem execute_bad {p : ℕ} (M : Machine w p r k) (bad : Fin p) (hb : M.code bad = .reject)
    (fuel : ℕ) (state : Word w) (rs : Regs w r) (priv : Word w → Word w) (m : Memory w)
    (bits : List Bool) :
    execute M.program fuel ⟨bad,state,rs,priv⟩ m bits = none := by
  cases fuel <;> simp [execute, Machine.program, hb, Instr.run]

private theorem execute_jump {p : ℕ} (M : Machine w p r k) (j : Jump (Fin p) r k)
    (cur bad : Fin p) (hc : M.code cur = (j.emit bad).resize w) (hb : M.code bad = .reject)
    (fuel : ℕ) (state : Word w) (rs : Regs w r) (priv : Word w → Word w) (m : Memory w)
    (bits : List Bool) :
    execute M.program (fuel+1) ⟨cur,state,rs,priv⟩ m bits =
      j.run M.publicData state (fun q regs mem bs ↦ execute M.program fuel ⟨q,state,regs,priv⟩ mem bs)
        rs m bits := by
  cases j with
  | line op dst =>
    cases op <;> simp only [execute, Machine.program, hc, Jump.emit, Instr.resize, Jump.run,
      Op.emit, Op.effect, Instr.run, Config.put, Option.bind_some]
    all_goals split <;> simp_all
    all_goals exact execute_bad M bad hb fuel state rs priv m bits
  | ifEq l q y n | ifLt l q y n =>
    simp [execute, Machine.program, hc, Jump.emit, Instr.resize, Instr.run, Jump.run]
  | branch y n =>
    cases bits <;> simp [execute, Machine.program, hc, Jump.emit, Instr.resize, Instr.run, Jump.run]

/-- The compiled table and the named control graph have the same execution
on every fuel and branch stream, including rejected and unfinished calls. -/
theorem Linked.execute {p : ℕ} {M : Machine w p r k} {a : PrimedInputRAM.Flow r k}
    {label : a.Label → Fin p} {stop bad : Fin p} (hl : Linked M a label stop bad)
    (hb : M.code bad = .reject) (state : Word w) (priv : Word w → Word w)
    (fuel : ℕ) (i : a.Label) (rs : Regs w r) (m : Memory w) (bits : List Bool) :
    execute M.program fuel ⟨label i,state,rs,priv⟩ m bits =
      run a M.publicData state
        (fun left regs mem bs ↦ execute M.program left ⟨stop,state,regs,priv⟩ mem bs)
        fuel i rs m bits := by
  induction fuel generalizing i rs m bits with
  | zero => rfl
  | succ fuel ih =>
    rw [execute_jump M _ (label i) bad (hl.atLabel i) hb, Jump.run_map, run]
    congr 1
    funext t regs mem bs
    cases t with
    | none => rfl
    | some q => exact ih q regs mem bs

/-- Execute from the entry of the compiled template, with freshly zeroed
registers and private memory. -/
theorem template_executes (a : PrimedInputRAM.Flow r k) (result : Option (Fin r))
    (pub : Fin k → Word w) (state : Word w) (mem : Memory w) (bits : List Bool) (fuel : ℕ) :
    let M := (a.template result).instantiate w pub
    execute M.program fuel (M.program.start state) mem bits =
      run a pub state (fun left rs mem' bs => execute M.program left ⟨a.exitPC,state,rs,fun _ => 0⟩ mem' bs)
        fuel a.entry (fun _ => 0) mem bits := by
  let M := (a.template result).instantiate w pub
  have hb : M.code a.rejectPC = .reject := by
    change ((a.template result).code a.rejectPC).resize w = _
    rw [template_reject]
    rfl
  exact (template_linked a result pub).execute hb state (fun _ => 0) fuel a.entry (fun _ => 0) mem bits

end PrimedInputRAM.Flow

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PrimedInputRAMFlowLinks
section
/-!
# Linked conditionals and loop tests of the private RAM

Both arms of a conditional inherit its normal and rejecting exits. The guard executes
one native opcode, retaining all registers and memory. A deterministic guard emits
one tick, while a nondeterministic branch emits precisely the bit it consumes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM.Flow

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w r k p : ℕ} {M : Machine w p r k} {a b : PrimedInputRAM.Flow r k}
  {l q : Fin r} {stop bad : Fin p}

private theorem linkedArm {whole arm : PrimedInputRAM.Flow r k} {label : whole.Label → Fin p}
    (hl : Linked M whole label stop bad) (embed : arm.Label → whole.Label)
    (he : ∀ i, whole.code (embed i) = (arm.code i).map (Option.map embed)) :
    Linked M arm (label ∘ embed) stop bad := by
  constructor
  intro i
  change M.code (label (embed i)) = _
  rw [hl.atLabel, he, Jump.map_map]
  congr 3
  funext t
  cases t <;> rfl

theorem Linked.ifEqYes {label : (Flow.ifEq l q a b).Label → Fin p}
    (hl : Linked M (.ifEq l q a b) label stop bad) :
    Linked M a (label ∘ Sum.inr ∘ Sum.inl) stop bad :=
  linkedArm hl _ (fun _ ↦ rfl)

theorem Linked.ifEqNo {label : (Flow.ifEq l q a b).Label → Fin p}
    (hl : Linked M (.ifEq l q a b) label stop bad) :
    Linked M b (label ∘ Sum.inr ∘ Sum.inr) stop bad :=
  linkedArm hl _ (fun _ ↦ rfl)

theorem Linked.ifLtYes {label : (Flow.ifLt l q a b).Label → Fin p}
    (hl : Linked M (.ifLt l q a b) label stop bad) :
    Linked M a (label ∘ Sum.inr ∘ Sum.inl) stop bad :=
  linkedArm hl _ (fun _ ↦ rfl)

theorem Linked.ifLtNo {label : (Flow.ifLt l q a b).Label → Fin p}
    (hl : Linked M (.ifLt l q a b) label stop bad) :
    Linked M b (label ∘ Sum.inr ∘ Sum.inr) stop bad :=
  linkedArm hl _ (fun _ ↦ rfl)

theorem Linked.branchYes {label : (Flow.branch a b).Label → Fin p}
    (hl : Linked M (.branch a b) label stop bad) :
    Linked M a (label ∘ Sum.inr ∘ Sum.inl) stop bad :=
  linkedArm hl _ (fun _ ↦ rfl)

theorem Linked.branchNo {label : (Flow.branch a b).Label → Fin p}
    (hl : Linked M (.branch a b) label stop bad) :
    Linked M b (label ∘ Sum.inr ∘ Sum.inr) stop bad :=
  linkedArm hl _ (fun _ ↦ rfl)

theorem Linked.execute_ifEq {label : (Flow.ifEq l q a b).Label → Fin p}
    (hl : Linked M (.ifEq l q a b) label stop bad) (state : Word w) (priv : Word w → Word w)
    (fuel : ℕ) (rs : Regs w r) (m : Memory w) (bits : List Bool) :
    BurstRAM.execute M.program (fuel+1) ⟨label (.inl ()),state,rs,priv⟩ m bits =
      (BurstRAM.execute M.program fuel ⟨if rs l = rs q then label (.inr (.inl a.entry))
        else label (.inr (.inr b.entry)),state,rs,priv⟩ m bits).map (Report.prepend .tick) := by
  rw [BurstRAM.execute]
  simp only [Machine.program]
  rw [hl.atLabel (.inl ())]
  rfl

theorem Linked.execute_ifLt {label : (Flow.ifLt l q a b).Label → Fin p}
    (hl : Linked M (.ifLt l q a b) label stop bad) (state : Word w) (priv : Word w → Word w)
    (fuel : ℕ) (rs : Regs w r) (m : Memory w) (bits : List Bool) :
    BurstRAM.execute M.program (fuel+1) ⟨label (.inl ()),state,rs,priv⟩ m bits =
      (BurstRAM.execute M.program fuel ⟨if rs l < rs q then label (.inr (.inl a.entry))
        else label (.inr (.inr b.entry)),state,rs,priv⟩ m bits).map (Report.prepend .tick) := by
  rw [BurstRAM.execute]
  simp only [Machine.program]
  rw [hl.atLabel (.inl ())]
  rfl

theorem Linked.execute_branch {label : (Flow.branch a b).Label → Fin p}
    (hl : Linked M (.branch a b) label stop bad) (state : Word w) (priv : Word w → Word w)
    (fuel : ℕ) (rs : Regs w r) (m : Memory w) (bit : Bool) (bits : List Bool) :
    BurstRAM.execute M.program (fuel+1) ⟨label (.inl ()),state,rs,priv⟩ m (bit::bits) =
      (BurstRAM.execute M.program fuel ⟨if bit then label (.inr (.inl a.entry))
        else label (.inr (.inr b.entry)),state,rs,priv⟩ m bits).map (Report.prepend (.choice bit)) := by
  rw [BurstRAM.execute]
  simp only [Machine.program]
  rw [hl.atLabel (.inl ())]
  rfl

theorem Linked.execute_branch_nil {label : (Flow.branch a b).Label → Fin p}
    (hl : Linked M (.branch a b) label stop bad) (state : Word w) (priv : Word w → Word w)
    (fuel : ℕ) (rs : Regs w r) (m : Memory w) :
    BurstRAM.execute M.program (fuel+1) ⟨label (.inl ()),state,rs,priv⟩ m [] = none := by
  rw [BurstRAM.execute]
  simp only [Machine.program]
  rw [hl.atLabel (.inl ())]
  rfl

theorem Linked.execute_whileLt {label : (Flow.whileLt l q a).Label → Fin p}
    (hl : Linked M (.whileLt l q a) label stop bad) (state : Word w) (priv : Word w → Word w)
    (fuel : ℕ) (rs : Regs w r) (m : Memory w) (bits : List Bool) :
    BurstRAM.execute M.program (fuel+1) ⟨label (.inl ()),state,rs,priv⟩ m bits =
      (BurstRAM.execute M.program fuel ⟨if rs l < rs q then label (.inr a.entry) else stop,
        state,rs,priv⟩ m bits).map (Report.prepend .tick) := by
  rw [BurstRAM.execute]
  simp only [Machine.program]
  rw [hl.atLabel (.inl ())]
  rfl

end PrimedInputRAM.Flow

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PrimedInputRAMFlowEval
section
/-!
# Finite executions of structured burst-RAM code

A derivation records the successful elementary instructions of a block and its final
registers and memory. Every test contributes a tick, every binary choice retains its
bit, and every visit to a loop test is counted, including the final false test.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM.Flow

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w r k p : ℕ}

/-- Fuel-free successful execution of structured code. A derivation is finite even when
the program contains a loop. The event-list length is its exact number of instructions. -/
inductive Exec (pub : Fin k → Word w) (state : Word w) :
    PrimedInputRAM.Flow r k → Regs w r → Memory w → List (Event w) → Regs w r → Memory w → Prop
  | line {op rs m e rs' m'} (h : op.effect pub state rs m = some (e, rs', m')) :
      Exec pub state (.line op) rs m [e] rs' m'
  | seq {a b rs m es r₁ m₁ fs r₂ m₂}
      (first : Exec pub state a rs m es r₁ m₁) (last : Exec pub state b r₁ m₁ fs r₂ m₂) :
      Exec pub state (.seq a b) rs m (es ++ fs) r₂ m₂
  | ifEqYes {l q a b rs m es rs' m'} (test : rs l = rs q)
      (body : Exec pub state a rs m es rs' m') : Exec pub state (.ifEq l q a b) rs m (.tick :: es) rs' m'
  | ifEqNo {l q a b rs m es rs' m'} (test : rs l ≠ rs q)
      (body : Exec pub state b rs m es rs' m') : Exec pub state (.ifEq l q a b) rs m (.tick :: es) rs' m'
  | ifLtYes {l q a b rs m es rs' m'} (test : rs l < rs q)
      (body : Exec pub state a rs m es rs' m') : Exec pub state (.ifLt l q a b) rs m (.tick :: es) rs' m'
  | ifLtNo {l q a b rs m es rs' m'} (test : ¬ rs l < rs q)
      (body : Exec pub state b rs m es rs' m') : Exec pub state (.ifLt l q a b) rs m (.tick :: es) rs' m'
  | branchYes {a b rs m es rs' m'} (body : Exec pub state a rs m es rs' m') :
      Exec pub state (.branch a b) rs m (.choice true :: es) rs' m'
  | branchNo {a b rs m es rs' m'} (body : Exec pub state b rs m es rs' m') :
      Exec pub state (.branch a b) rs m (.choice false :: es) rs' m'
  | whileDone {l q a rs m} (test : ¬ rs l < rs q) :
      Exec pub state (.whileLt l q a) rs m [.tick] rs m
  | whileStep {l q a rs m es r₁ m₁ fs r₂ m₂} (test : rs l < rs q)
      (body : Exec pub state a rs m es r₁ m₁)
      (rest : Exec pub state (.whileLt l q a) r₁ m₁ fs r₂ m₂) :
      Exec pub state (.whileLt l q a) rs m (.tick :: (es ++ fs)) r₂ m₂

theorem choiceBits_append (es fs : List (Event w)) :
    choiceBits (es ++ fs) = choiceBits es ++ choiceBits fs := by
  induction es with
  | nil => rfl
  | cons e es ih => cases e <;> simp [choiceBits, ih]

/-- A successful straight-line opcode never consumes a binary branch bit. -/
theorem line_choices {op : Op r k} {pub : Fin k → Word w} {state : Word w}
    {rs : Regs w r} {m : Memory w} {e rs' m'} (h : op.effect pub state rs m = some (e, rs', m')) :
    choiceBits [e] = [] := by
  cases op <;> simp only [Op.effect, Option.some.injEq, Prod.mk.injEq] at h
  all_goals first | rw [← h.1]; rfl | split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals rw [← h.1]; rfl

/-- Attach the actual executed instruction events to the report of the continuation. -/
def prependEvents (es : List (Event w)) (t : Report w) : Report w := ⟨es ++ t.events, t.result⟩

private theorem line_execute {M : Machine w p r k} {op : Op r k} {label : (Flow.line op).Label → Fin p}
    {stop bad : Fin p} (hl : Linked M (.line op) label stop bad) (hb : M.code bad = .reject)
    {state : Word w} (priv : Word w → Word w) {rs m e rs' m'}
    (he : op.effect M.publicData state rs m = some (e,rs',m')) (fuel : ℕ) (bits : List Bool) :
    execute M.program ([e].length + fuel) ⟨label (Flow.line op).entry,state,rs,priv⟩ m (choiceBits [e] ++ bits) =
      (execute M.program fuel ⟨stop,state,rs',priv⟩ m' bits).map (prependEvents [e]) := by
  rw [line_choices he, List.nil_append, hl.execute hb state priv _ (Flow.line op).entry rs m bits]
  simp [run, code, Jump.run, he, Nat.one_add]
  rfl

private theorem prepend_comp (e : Event w) (es : List (Event w)) :
    Report.prepend e ∘ prependEvents es = prependEvents (e :: es) := rfl

private theorem prependEvents_comp (es fs : List (Event w)) :
    prependEvents es ∘ prependEvents fs = prependEvents (es ++ fs) := by
  funext t
  simp [prependEvents, List.append_assoc]

/-- A finite structured execution runs on the actual machine using exactly one fuel
unit per event. Its branch bits are the choices in the derivation. It transfers control
to the linked exit with the remaining fuel and bits and the updated registers and memory. -/
theorem Exec.execute {M : Machine w p r k} {a : PrimedInputRAM.Flow r k} {state : Word w}
    {rs m es rs' m'} (h : Exec M.publicData state a rs m es rs' m')
    {label : a.Label → Fin p} {stop bad : Fin p} (hl : Linked M a label stop bad)
    (hb : M.code bad = .reject) (priv : Word w → Word w) (fuel : ℕ) (bits : List Bool) :
    BurstRAM.execute M.program (es.length + fuel) ⟨label a.entry,state,rs,priv⟩ m
      (choiceBits es ++ bits) =
      (BurstRAM.execute M.program fuel ⟨stop,state,rs',priv⟩ m' bits).map (prependEvents es) := by
  induction h generalizing stop fuel bits with
  | line he => exact line_execute hl hb priv he fuel bits
  | @seq _ _ _ _ _ _ _ fs _ _ _ _ iha ihb =>
    have ha := iha hl.seqLeft (fs.length + fuel) (choiceBits fs ++ bits)
    have hlast := ihb hl.seqRight fuel bits
    simp only [entry, List.length_append, Nat.add_assoc, choiceBits_append, List.append_assoc]
    erw [ha, hlast, Option.map_map, prependEvents_comp]
  | ifEqYes ht _ ih | ifEqNo ht _ ih | ifLtYes ht _ ih | ifLtNo ht _ ih =>
    first | have hr := ih hl.ifEqYes fuel bits | have hr := ih hl.ifEqNo fuel bits
          | have hr := ih hl.ifLtYes fuel bits | have hr := ih hl.ifLtNo fuel bits
    dsimp only [Function.comp_def] at hr
    simp only [entry, List.length_cons, Nat.succ_add, choiceBits]
    first | rw [hl.execute_ifEq state priv _ _ _ _] | rw [hl.execute_ifLt state priv _ _ _ _]
    simp only [ht, ↓reduceIte]
    erw [hr, Option.map_map]
    rfl
  | branchYes _ ih | branchNo _ ih =>
    first | have hr := ih hl.branchYes fuel bits | have hr := ih hl.branchNo fuel bits
    dsimp only [Function.comp_def] at hr
    simp only [entry, List.length_cons, Nat.succ_add, choiceBits, List.cons_append]
    rw [hl.execute_branch state priv _ _ _ _ _]
    erw [hr, Option.map_map]
    rfl
  | whileDone ht =>
    simp only [entry, List.length_cons, List.length_nil, Nat.succ_add, Nat.zero_add, choiceBits,
      List.nil_append]
    rw [hl.execute_whileLt state priv _ _ _ _, ite_eq_right ht]
    rfl
  | @whileStep _ _ _ _ _ _ _ _ fs _ _ ht _ _ ihb ihr =>
    have hbdy := ihb hl.loopBody (fs.length + fuel) (choiceBits fs ++ bits)
    have hr := ihr hl fuel bits
    simp only [entry] at hr
    simp only [entry, List.length_cons, Nat.succ_add, List.length_append, Nat.add_assoc,
      choiceBits, choiceBits_append, List.append_assoc]
    erw [hl.execute_whileLt state priv _ _ _ _, ite_eq_left ht, hbdy, hr, Option.map_map,
      prepend_comp, Option.map_map, prependEvents_comp, List.cons_append]

end PrimedInputRAM.Flow

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PrimedInputRAMOnce
section
/-!
# Running acyclic opcode fragments of the input assembler

These fragments have no internal loop. A supplied Boolean controls any
explicit choice, and the returned event sequence records its occurrence.
The implementation below provides executable witnesses for structured
execution and a static instruction bound on every successful path.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM.Flow

open BurstRAM PrimedStackRAM

variable {w r k : ℕ}

/-- The event trace, final registers and final memory produced by executing an acyclic code
fragment. -/
abbrev Effect (w r : ℕ) := List (Event w) × Regs w r × Memory w

private def leading (e : Event w) (z : Effect w r) : Effect w r := (e :: z.1, z.2)

/-- Execute the branch selected by the register comparison. A loop requires
its own finite derivation and is excluded from this acyclic evaluator. -/
def once (pub : Fin k → Word w) (state : Word w) (bit : Bool) :
    PrimedInputRAM.Flow r k → Regs w r → Memory w → Option (Effect w r)
  | .line op, rs, m => (op.effect pub state rs m).map fun (e,rs',m') ↦ ([e],rs',m')
  | .seq a b, rs, m => do
    let (ea,ra,ma) ← once pub state bit a rs m
    let (eb,rb,mb) ← once pub state bit b ra ma
    return (ea++eb,rb,mb)
  | .ifEq l q yes no, rs, m =>
    if rs l = rs q then (once pub state bit yes rs m).map (leading .tick)
    else (once pub state bit no rs m).map (leading .tick)
  | .ifLt l q yes no, rs, m =>
    if rs l < rs q then (once pub state bit yes rs m).map (leading .tick)
    else (once pub state bit no rs m).map (leading .tick)
  | .branch yes no, rs, m =>
    if bit then (once pub state bit yes rs m).map (leading (.choice bit))
    else (once pub state bit no rs m).map (leading (.choice bit))
  | .whileLt .., _, _ => none

/-- The computed trace is a real finite execution and is bounded by the
static instruction count. -/
theorem once_sound (pub : Fin k → Word w) (state : Word w) (bit : Bool) (a : PrimedInputRAM.Flow r k)
    (rs : Regs w r) (m : Memory w) {es rs' m'}
    (he : once pub state bit a rs m = some (es,rs',m')) :
    Exec pub state a rs m es rs' m' ∧ es.length ≤ a.length := by
  induction a generalizing rs m es rs' m' with
  | line op =>
    obtain ⟨⟨e,ra,ma⟩,h,hc⟩ := Option.map_eq_some_iff.mp he
    cases hc
    exact ⟨.line h, Nat.le_refl 1⟩
  | seq a b iha ihb =>
    simp only [once, bind, Option.bind_eq_some_iff] at he
    obtain ⟨⟨ea,ra,ma⟩,ha,⟨eb,rb,mb⟩,hb,hc⟩ := he
    cases hc
    obtain ⟨hA, cA⟩ := iha _ _ ha
    obtain ⟨hB, cB⟩ := ihb _ _ hb
    exact ⟨.seq hA hB, by simpa [length] using Nat.add_le_add cA cB⟩
  | ifEq l q yes no ihy ihn =>
    by_cases ht : rs l = rs q
    · simp only [once, ht, ite_true, Option.map_eq_some_iff] at he
      obtain ⟨⟨e,ra,ma⟩,h,hc⟩ := he
      cases hc
      obtain ⟨hE,c⟩ := ihy _ _ h
      exact ⟨.ifEqYes ht hE, by simp only [List.length_cons,length]; omega⟩
    · simp only [once, ht, ite_false, Option.map_eq_some_iff] at he
      obtain ⟨⟨e,ra,ma⟩,h,hc⟩ := he
      cases hc
      obtain ⟨hE,c⟩ := ihn _ _ h
      exact ⟨.ifEqNo ht hE, by simp only [List.length_cons,length]; omega⟩
  | ifLt l q yes no ihy ihn =>
    by_cases ht : rs l < rs q
    · simp only [once, ht, ite_true, Option.map_eq_some_iff] at he
      obtain ⟨⟨e,ra,ma⟩,h,hc⟩ := he
      cases hc
      obtain ⟨hE,c⟩ := ihy _ _ h
      exact ⟨.ifLtYes ht hE, by simp only [List.length_cons,length]; omega⟩
    · simp only [once, ht, ite_false, Option.map_eq_some_iff] at he
      obtain ⟨⟨e,ra,ma⟩,h,hc⟩ := he
      cases hc
      obtain ⟨hE,c⟩ := ihn _ _ h
      exact ⟨.ifLtNo ht hE, by simp only [List.length_cons,length]; omega⟩
  | branch yes no ihy ihn =>
    cases bit
    · simp only [once, Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at he
      obtain ⟨⟨e,ra,ma⟩,h,hc⟩ := he
      cases hc
      obtain ⟨hE,c⟩ := ihn _ _ h
      exact ⟨.branchNo hE, by simp only [List.length_cons,length]; omega⟩
    · simp only [once, ite_true, Option.map_eq_some_iff] at he
      obtain ⟨⟨e,ra,ma⟩,h,hc⟩ := he
      cases hc
      obtain ⟨hE,c⟩ := ihy _ _ h
      exact ⟨.branchYes hE, by simp only [List.length_cons,length]; omega⟩
  | whileLt => simp [once] at he

end PrimedInputRAM.Flow

end VPVNP
end Computability
end OAI
end
