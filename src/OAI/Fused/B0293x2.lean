-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0293x1
import OAI.Fused.B0222
import OAI.Fused.B0278x1
import OAI.Fused.B0267
import OAI.Fused.B0283x1
import OAI.Fused.B0284x2
import OAI.Fused.B0235x1
import OAI.Computability.BorderVNP.DiagonalTallyCellOperands
import OAI.Fused.B0022

-- SOURCE OAI.Computability.BorderVNP.RoutingISACellControlProgram
section
/-! # Verified native pre-sidecar owned-cell header production -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellControlRows

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM TypedTaskBuilder
open private both emit_exact from OAI.Fused.B0293x1

private theorem updated (l : Layout) (i j k : ℕ) (z t : NatState) (old : l.Ready i j z)
    (keep : ∀ r : Reg, r.val < 20 → r ≠ 18 → r ≠ 19 → t.reg r=z.reg r)
    (ci : t.reg 18=i+1) (cj : t.reg 19=k) : l.Ready (i+1) k t := by
  intro r hr
  by_cases h : r=18
  · subst r; exact ci
  by_cases h' : r=19
  · subst r; exact cj
  rw [keep _ hr h h',old r hr]
  rcases r with ⟨r,rr⟩; change r < 20 at hr
  interval_cases r <;> first | rfl | contradiction

private theorem commit_effect (l : Layout) (mem : ℕ → ℕ) (pub : Arg → ℕ) (i w : ℕ)
    (z : NatState) (fit : l.Room w) (hi : i < l.cells) (h : l.Gathered mem i (l.before mem i) z)
    (hm : z.mem=l.image mem i) :
    commit.fixedSafe w pub z ∧ l.Ready (i+1) (l.before mem (i+1)) (commit.fixedEval pub z) ∧
      (commit.fixedEval pub z).mem=l.image mem (i+1) := by
  let j := l.before mem i
  have ji : j < l.cells := (l.before_le mem i).trans_lt hi
  have he := emit_exact l mem pub w i j z h ji fit
  let b : Code := .ifEq 21 5 emit .nop
  let v := b.fixedEval pub z
  have team : z.reg 5=l.team := h.ready 5 (by decide)
  have one : z.reg 1=1 := h.ready 1 (by decide)
  have idx : z.reg 18=i := h.ready 18 (by decide)
  have cur : z.reg 19=j := h.ready 19 (by decide)
  have ev : v=if l.owner mem i=l.team then both l mem i j z else z := by
    change (if z.reg 21=z.reg 5 then emit.fixedEval pub z else Code.nop.fixedEval pub z) = _
    rw [h.owner,team,he.2]
    rfl
  have sb : b.fixedSafe w pub z := by
    change (if z.reg 21=z.reg 5 then emit.fixedSafe w pub z else Code.nop.fixedSafe w pub z)
    split
    · exact he.1
    · trivial
  have same (r : Reg) (h19 : r ≠ 19) (h20 : r ≠ 20) : v.reg r=z.reg r := by
    rw [ev]; split <;> simp [both,h19,h20]
  have vx := (same 18 (by decide) (by decide)).trans idx
  have v1 := (same 1 (by decide) (by decide)).trans one
  have vj : v.reg 19=l.before mem (i+1) := by rw [ev,TypedTaskBuilder.Layout.before]; split <;> simp [both,cur,j]
  have vm : v.mem=l.image mem (i+1) := by rw [ev,Layout.image]; split <;> simp [both,hm,j]
  have s : commit.fixedSafe w pub z := by
    change b.fixedSafe w pub z ∧ v.reg 18 + v.reg 1 < 2^w
    refine ⟨sb,?_⟩; rw [vx,v1]; have := fit.result.1; omega
  have end' : commit.fixedEval pub z = ⟨Function.update v.reg 18 (i+1),v.mem⟩ := by
    change (Code.binary .add 18 18 1).fixedEval pub v=_
    simp only [Code.fixedEval,Code.evalNat,addressOp,vx,v1]
  rw [end']
  refine ⟨s,updated l i j _ z _ h.ready ?_ ?_ ?_,vm⟩
  · intro r hr h18 h19
    have h20 : r ≠ 20 := fun eq => by subst r; exact (by decide : ¬(20 : Reg).val < 20) hr
    exact (Function.update_of_ne h18 ..).trans (same r h19 h20)
  · change Function.update v.reg (18 : Reg) (i+1) 18=i+1
    simp
  · change Function.update v.reg (18 : Reg) (i+1) 19=l.before mem (i+1)
    rw [Function.update_of_ne (by decide : (19 : Reg) ≠ 18)]
    exact vj

private theorem body_run {w : ℕ} (l : Layout) (orig : ℕ → ℕ) (fit : l.Room w)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (i : ℕ) (hi : i < l.cells) (s : Bank w) (m : Memory w)
    (hr : l.Ready i (l.before orig i) (.ofWords s m)) (hm : readings m=l.image orig i) :
    BoundedRun pub mac body s m body.slots (fun z => l.Ready (i+1) (l.before orig (i+1)) z ∧ z.mem=l.image orig (i+1)) := by
  have read (a : ℕ) (ha : l.inputs i a) : readings m a=orig a := by
    rw [hm]
    exact image_outside l orig hi.le (fit.inputApart i hi a ha)
  apply (gather_run pub mac s m l orig fit i _ hi hr read).seq
  rintro u mu ⟨h,memory⟩
  have hh := commit_effect l orig (readings pub) i w (.ofWords u mu) fit hi h (memory.trans hm)
  exact (commit.runFixed pub mac u mu hh.1).mono le_rfl (fun out eq => eq ▸ hh.2)

private theorem finish_run {w : ℕ} (l : Layout) (orig : ℕ → ℕ) (fit : l.Room w)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (hp : (pub 0).val=l.frame) (s : Bank w) (m : Memory w)
    (r : l.Ready l.cells (l.before orig l.cells) (.ofWords s m)) (mem : readings m=l.image orig l.cells) :
    BoundedRun pub mac finish s m finish.slots (fun z => z.mem=l.published orig) := by
  have f : readings pub 0=l.frame := hp
  have n : readings s 19=l.before orig l.cells := r 19 (by decide)
  have hs : finish.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide:=true}) [finish,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,f]
    have := fit.frame.1; omega
  apply (finish.runFixed pub mac s m hs).mono le_rfl
  rintro z rfl
  simp (config := {decide:=true}) [finish,Code.block,Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,f,n,mem,Layout.published]

/-- Real unsigned word-RAM execution producing both compact owned-cell tables and
their shared true count, before any private sidecar is parsed. -/
theorem program_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (hp : (pub 0).val=l.frame) (fields : l.Fields (readings m)) (fit : l.Room w) :
    BoundedRun pub mac program s m (setup.slots+l.cells*(body.slots+1)+1+finish.slots)
      (fun z => z.mem=l.published (readings m)) := by
  let orig := readings m
  let P := fun i (z : NatState) => l.Ready i (l.before orig i) z ∧ z.mem=l.image orig i
  have first := (setup_run pub mac s m l hp fields fit).mono le_rfl (Q := P 0) (fun _ h => h)
  have loop (u : Bank w) (mu : Memory w) (start : P 0 (.ofWords u mu)) :
      BoundedRun pub mac (.whileLt 18 6 body) u mu (l.cells*(body.slots+1)+1) (P l.cells) := by
    apply run_counted_loop pub mac 18 6 body l.cells body.slots P _ _ 0 (Nat.zero_le _) u mu start
    · intro i z h; exact ⟨h.1 18 (by decide),h.1 6 (by decide)⟩
    · intro i hi z mz h; exact body_run l orig fit pub mac i hi z mz h.1 h.2
  have tail (u : Bank w) (mu : Memory w) (start : P 0 (.ofWords u mu)) :
      BoundedRun pub mac (.seq (.whileLt 18 6 body) finish) u mu (l.cells*(body.slots+1)+1+finish.slots)
        (fun z => z.mem=l.published orig) :=
    (loop u mu start).seq (fun v mv h => finish_run l orig fit pub mac hp v mv h.1 h.2)
  exact (first.seq tail).mono (by omega) (fun _ h => h)

/-- The native pre-sidecar producer has one positive execution and consumes no private
choice bits. Both compact output tables are determined by the live shared memory. -/
theorem native_program {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (hp : (pub 0).val=l.frame) (fields : l.Fields (readings m)) (fit : l.Room w) :
    ∃ es t mt, Runs pub mac program s m es t mt ∧ readings mt=l.published (readings m) ∧
      traceCost es ≤ setup.slots+l.cells*(body.slots+1)+1+finish.slots ∧
      (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus) ∧
      (∀ bits fs, TeamRAM.execute (program.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
        fs=es ∧ bits=es.map TeamRAM.Event.choices) := by
  obtain ⟨es,t,mt,run,cost,output⟩ := program_run pub mac s m l hp fields fit
  refine ⟨es,t,mt,run,output,cost,run.unsigned_events (by decide),?_⟩
  intro bits fs
  rw [Code.execute_iff_runs (by decide : program.withoutAccept=true)]
  constructor
  · rintro ⟨⟨u,mu,r⟩,hbits⟩
    obtain ⟨rfl,_,_⟩ := r.unique_of_deterministic (by decide) run
    exact ⟨rfl,hbits.symm⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨t,mt,run⟩,rfl⟩

end RoutingISA.CellControlRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATypedTaskProgram
section
/-! # End-to-end native execution of the typed cell-task producer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The fixed word-RAM table publishes the true compact local task count and every
global owner. Its work is bounded by a fixed number of ordinary ticks per public cell. -/
theorem program_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (hp : (pub 0).val=l.frame)
    (fields : l.Fields (readings m)) (room : l.Room (readings m) w) :
    BoundedRun pub mac program s m (setup.slots+l.cells*(body.slots+1)+2)
      (fun z => z.mem=l.published (readings m)) := by
  let original := readings m
  let P := fun i (z : NatState) => l.Ready i (l.before original i) z ∧ z.mem=l.image original i
  have runSetup := (setup_run pub mac s m l hp fields room).mono le_rfl (Q := P 0) (fun _ h => h)
  have loop (u : Bank w) (mu : Memory w) (start : P 0 (.ofWords u mu)) :
      BoundedRun pub mac (.whileLt 18 5 body) u mu (l.cells*(body.slots+1)+1) (P l.cells) := by
    apply run_counted_loop pub mac 18 5 body l.cells body.slots P _ _ 0 (Nat.zero_le _) u mu start
    · intro i z h
      exact ⟨h.1 18 (by decide),h.1 5 (by decide)⟩
    · intro i hi z mz h
      exact body_step l original room pub mac i hi z mz h.1 h.2
  have tail (u : Bank w) (mu : Memory w) (start : P 0 (.ofWords u mu)) :
      BoundedRun pub mac (.seq (.whileLt 18 5 body) (.store 17 19)) u mu (l.cells*(body.slots+1)+1+1)
        (fun z => z.mem=l.published original) := by
    apply (loop u mu start).seq
    rintro v mv ⟨ready,eqmem⟩
    have addr : (.ofWords v mv : NatState).reg 17=l.frame+90 := ready 17 (by decide)
    have len : (.ofWords v mv : NatState).reg 19=l.before original l.cells := ready 19 (by decide)
    apply ((Code.store 17 19).runFixed pub mac v mv trivial).mono le_rfl
    rintro out rfl
    simp only [Code.fixedEval,addr,len,eqmem,Layout.published]
  exact (runSetup.seq tail).mono (by omega) (fun _ h => h)

/-- The machine produces a unique positive, deterministic trace with no private choices
while building the task table. -/
theorem native_program {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (hp : (pub 0).val=l.frame)
    (fields : l.Fields (readings m)) (room : l.Room (readings m) w) :
    ∃ es t mt, Runs pub mac program s m es t mt ∧ readings mt=l.published (readings m) ∧
      traceCost es ≤ setup.slots+l.cells*(body.slots+1)+2 ∧
      (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus) ∧
      (∀ bits fs, TeamRAM.execute (program.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
        fs=es ∧ bits=es.map TeamRAM.Event.choices) := by
  obtain ⟨es,t,mt,run,cost,output⟩ := program_run pub mac s m l hp fields room
  refine ⟨es,t,mt,run,output,cost,run.unsigned_events (by decide),?_⟩
  intro bits fs
  rw [Code.execute_iff_runs (by decide : program.withoutAccept=true)]
  constructor
  · rintro ⟨⟨u,mu,r⟩,hbits⟩
    obtain ⟨rfl,_,_⟩ := r.unique_of_deterministic (by decide) run
    exact ⟨rfl,hbits.symm⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨t,mt,run⟩,rfl⟩

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACompactPrepared
section
/-! # Chronological histories of the combined sparse-command preparation and dispatch

The preparation prefix is a genuine execution of the fixed word-level batch scan. It is
deterministic and has positive sign at every instruction. Each subsequent private call
uses its assigned burst in the memory produced by the scan.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactBatch

open VPVNP.BurstRAM CellDispatch CompactMachine CellMacro.Generator

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Native preparation of the physical bursts followed by signed execution of the cell rows. -/
def prepareDispatch : Code := .seq scan callOwnedCells

private def appendPrefix (pre : List (TeamRAM.Event w)) :
    List (TeamRAM.Event w) ↪ List (TeamRAM.Event w) :=
  ⟨(pre ++ ·), fun _ _ h => List.append_cancel_left h⟩

/-- All complete chronological histories, including the actual deterministic preparation. -/
noncomputable def preparedHistories (pre : List (TeamRAM.Event w)) (f : Frame)
    (pub : Arg → Word w) (mt : Memory w) (choices : List (Word w) → Finset Outcome) :
    Finset (List (TeamRAM.Event w)) :=
  (f.histories pub mt choices).map (appendPrefix pre)

/-- Membership in the finite set is exact acceptance by the combined assembled program,
with its full choice tape and the true memory after preparation. -/
theorem mem_prepared_iff_of {c : Code} (det : c.deterministic = true) (normal : c.withoutAccept = true) {s t : Bank w} {m mt : Memory w} {pre : List (TeamRAM.Event w)}
    (prep : Runs pub macros c s m pre t mt)
    {choices : List (Word w) → Finset Outcome} (spec : ∀ v o, o ∈ choices v ↔ macros 0 v o.1 = some o.2)
    (frameFit : (pub 0).val+15 < 2^w)
    (room : (Frame.ofMemory pub mt).base+3*(Frame.ofMemory pub mt).count ≤ 2^w)
    {es : List (TeamRAM.Event w)} {bits : List (List Bool)} :
    TeamRAM.execute ((c.seq callOwnedCells).program.fetch pub macros) ⟨0,s⟩ m bits = some es ↔
      es ∈ preparedHistories pre (Frame.ofMemory pub mt) pub mt choices ∧ es.map TeamRAM.Event.choices = bits := by
  rw [Code.execute_iff_runs (by simp only [Code.withoutAccept,normal,show callOwnedCells.withoutAccept = true by decide,Bool.and_self] : (c.seq callOwnedCells).withoutAccept = true)]
  apply and_congr_left
  intro _
  unfold preparedHistories
  rw [Finset.mem_map]
  constructor
  · rintro ⟨z,mz,r⟩
    obtain ⟨u,mu,xs,ys,rfl,first,rest⟩ := Runs.seq_iff.mp r
    obtain ⟨rfl,rfl,rfl⟩ := prep.unique_of_deterministic det first
    exact ⟨ys,(Frame.mem_histories spec frameFit room ys).2 rest.execute,rfl⟩
  · rintro ⟨ys,mem,rfl⟩
    have e := (Frame.mem_histories (s := t) spec frameFit room ys).1 mem
    obtain ⟨⟨u,mu,rest⟩,_⟩ := (Code.execute_iff_runs (by decide : callOwnedCells.withoutAccept = true)).1 e
    exact ⟨u,mu,prep.seq rest⟩

/-- Membership in the finite set is exact acceptance by the combined assembled program,
with its full choice tape and the true memory after preparation. -/
theorem mem_prepared_iff {s t : Bank w} {m mt : Memory w} {pre : List (TeamRAM.Event w)}
    (prep : Runs pub macros scan s m pre t mt)
    {choices : List (Word w) → Finset Outcome} (spec : ∀ v o, o ∈ choices v ↔ macros 0 v o.1 = some o.2)
    (frameFit : (pub 0).val+15 < 2^w)
    (room : (Frame.ofMemory pub mt).base+3*(Frame.ofMemory pub mt).count ≤ 2^w)
    {es : List (TeamRAM.Event w)} {bits : List (List Bool)} :
    TeamRAM.execute (prepareDispatch.program.fetch pub macros) ⟨0,s⟩ m bits = some es ↔
      es ∈ preparedHistories pre (Frame.ofMemory pub mt) pub mt choices ∧ es.map TeamRAM.Event.choices = bits :=
  mem_prepared_iff_of (by decide) (by decide) prep spec frameFit room

/-- Including the physical preparation in every history preserves the sum of its signed weights. -/
theorem sum_prepared_of {c : Code} (unsigned : c.unsigned = true) {s t : Bank w} {m mt : Memory w} {pre : List (TeamRAM.Event w)}
    (prep : Runs pub macros c s m pre t mt) (f : Frame) (choices : List (Word w) → Finset Outcome) :
    ∑ es ∈ preparedHistories pre f pub mt choices, (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
      ∑ es ∈ f.histories pub mt choices, (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod := by
  have pos : (pre.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod = 1 := by
    apply List.prod_eq_one
    intro n hn
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hn
    simp [(prep.unsigned_events unsigned e he).2, TeamRAM.Sign.value]
  rw [preparedHistories, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro es _
  change ((pre ++ es).map _).prod = _
  rw [List.map_append, List.prod_append, pos, one_mul]

/-- Including the physical preparation in every history preserves the sum of its signed weights. -/
theorem sum_prepared {s t : Bank w} {m mt : Memory w} {pre : List (TeamRAM.Event w)}
    (prep : Runs pub macros scan s m pre t mt) (f : Frame) (choices : List (Word w) → Finset Outcome) :
    ∑ es ∈ preparedHistories pre f pub mt choices, (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
      ∑ es ∈ f.histories pub mt choices, (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod :=
  sum_prepared_of (by decide) prep f choices

/-- Per-owned-row relation between the physical batch task and the sparse-command generator
input. The suffix carries the serialized sparse statement, whose body is already placed. -/
structure SparseRows (f : Frame) (m : Memory w) (tasks : ℕ → Task) (count d h n : ℕ)
    (cells : ℕ → CellInput) : Prop where
  /-- A live row points to the output of a task that contains its true boundary bits and
  its serialized sparse-command suffix. -/
  task : ∀ i < f.count, (m (f.address i)).val = f.team → ∃ j < count,
    (m (f.address i+1)).val = (tasks j).dest ∧
    (m (f.address i+2)).val = (CompactFrame.pack w (tasks j).payload).length ∧
    (tasks j).external = (cells i).external ∧
    (tasks j).suffix = serialized d ((cells i).directory.program (cells i).privateWires)
  /-- Every owned row fits the native square-root burst allowance. -/
  cap : ∀ i < f.count, (m (f.address i)).val = f.team → (m (f.address i+2)).val ≤ TeamScales.width n (1/2)
  /-- Every serialized body fits the fixed finite generator. -/
  depth : ∀ i < f.count, (m (f.address i)).val = f.team →
    ((cells i).directory.program (cells i).privateWires).FitsDepth d h
  /-- All native private executions fit the paper's clock. -/
  clock : ∀ i < f.count, (m (f.address i)).val = f.team → 2*(cells i).allowance w d ≤ n^25

/-- The combined native program computes the product of the sparse signed cell values.
The word arguments are produced by the real preparation run and remain live at each call. -/
theorem native_sparse_sum {table count d h n : ℕ} (s : Bank w) (m : Memory w) (tasks : ℕ → Task)
    (five : 5 < 2^w) (width : (s 2).val = w) (base : (s 32).val = table) (len : (s 33).val = count)
    (space : table+5*count ≤ 2^w) (alloc : Allocation w table count tasks)
    (init : ∀ j < count, (tasks j).Stored m table j ∧ (tasks j).Input m ∧ (tasks j).Fits w)
    (frame : ∀ j < count, (tasks j).Apart w (pub 0).val 16)
    (rows : ∀ j < count, (tasks j).Apart w (Frame.ofMemory pub m).base (3*(Frame.ofMemory pub m).count))
    (frameFit : (pub 0).val+15 < 2^w) (room : (Frame.ofMemory pub m).base+3*(Frame.ofMemory pub m).count ≤ 2^w)
    (cells : ℕ → CellInput) (layout : SparseRows (Frame.ofMemory pub m) m tasks count d h n cells)
    (routines : TeamOpcode.Macros w 8) :
    let mt := written m tasks count
    let f := Frame.ofMemory pub m
    let mac := install (generate d h) n routines
    let cs := choices (generate d h) n
    ∃ pre t, Runs pub mac scan s m pre t mt ∧
      traceCost pre ≤ setup.slots+(∑ j ∈ Finset.range count, ((tasks j).cost+1))+1 ∧
      (∀ bits es, TeamRAM.execute (prepareDispatch.program.fetch pub mac) ⟨0,s⟩ m bits = some es ↔
        es ∈ preparedHistories pre f pub mt cs ∧ es.map TeamRAM.Event.choices = bits) ∧
      ∑ es ∈ preparedHistories pre f pub mt cs, (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
        ((f.ownedRows m 0 f.count).map (fun i => (cells i).weight)).prod := by
  intro mt f mac cs
  obtain ⟨pre,t,prep,cost,_⟩ := scan_run (pub := pub) (macros := mac) s m tasks five width base len space
    (alloc.ready m init)
  obtain ⟨ff,fields⟩ := preserve_directory m pub frame rows
  have owner (i : ℕ) (hi : i < f.count) : mt (f.address i) = m (f.address i) :=
    fields i hi 0 (by decide)
  have hw : 0 < w := by cases w with | zero => contradiction | succ w => exact Nat.succ_pos _
  have words (i : ℕ) (hi : i < f.count) (own : (mt (f.address i)).val = f.team) :
      TeamRAM.previous mt (f.burst mt i) = CompactFrame.pack w (serialized d (cells i).stmt) := by
    obtain ⟨j,hj,ptr,size,ext,suff⟩ := layout.task i hi ((owner i hi) ▸ own)
    have h := alloc.row_result m pub frame rows hi hj ptr size
    rw [ff, Task.payload, ext, suff] at h
    simpa only [CellInput.stmt, serialized_withExternal] using h
  have span (i : ℕ) (hi : i < f.count) (own : (mt (f.address i)).val = f.team) :
      (mt (f.address i+1)).val+(mt (f.address i+2)).val ≤ 2^w := by
    obtain ⟨j,hj,ptr,size,_,_⟩ := layout.task i hi ((owner i hi) ▸ own)
    rw [show mt (f.address i+1) = m (f.address i+1) from fields i hi 1 (by decide),
      show mt (f.address i+2) = m (f.address i+2) from fields i hi 2 (by decide),ptr,size]
    exact (init j hj).2.2.dest
  refine ⟨pre,t,prep,cost,?_,?_⟩
  · intro bits es
    have finalRoom : (Frame.ofMemory pub mt).base+3*(Frame.ofMemory pub mt).count ≤ 2^w := ff ▸ room
    simpa only [ff] using (mem_prepared_iff prep (mem_choices (generate d h) n routines) frameFit finalRoom
      (es := es) (bits := bits))
  · have bound (i : ℕ) (hi : i < f.count) (own : (mt (f.address i)).val = f.team) :
        (mt (f.address i+2)).val ≤ TeamScales.width n (1/2) := by
      rw [show mt (f.address i+2) = m (f.address i+2) from fields i hi 2 (by decide)]
      exact layout.cap i hi ((owner i hi) ▸ own)
    rw [sum_prepared prep, sparse_directory_sum pub cells hw span bound words
      (fun i hi own => layout.depth i hi ((owner i hi) ▸ own))
      (fun i hi own => layout.clock i hi ((owner i hi) ▸ own))]
    have same : f.ownedRows mt 0 f.count = f.ownedRows m 0 f.count := by
      apply List.filter_congr
      intro i hi
      have lt : i < f.count := by simpa using hi
      rw [owner i lt]
    rw [same]

end RoutingISA.CompactBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellDirectoryObservationLedger
section
/-! # The observation ledger of the merged cell directory

The actual private box sweeps concatenate the ordered observations of every site
in the cell. Relocating a site's box ordinals preserves these observations. Once the
merged checker passes, each externally supplied gadget count is therefore exactly
the sum of the individual site ID frequencies.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open DiagonalTallyMaterialize

variable {ι : Type*}

/-- The occurrences of the merged private directory, in their actual sweep order.
Each site's rows are interpreted against the same final box table. -/
theorem Directory.mergeSites_occurrences (sites : List ι) (tables : ι → List (List Factor))
    (rows : ι → List Record) (reports : List (List ℕ)) :
    (Directory.mergeSites sites tables rows reports).occurrences =
      sites.flatMap (fun i => (⟨sites.flatMap tables,rows i,[]⟩ : Directory).occurrences) := by
  unfold mergeSites occurrences
  simp only [List.flatMap_assoc]

/-- Rebased records retain their site-local observation sequence on the actual
physical bank, including the choice of a zero-valued gadget ID. -/
theorem Directory.observations_rebased (D : Directory) (merged : List (List Factor)) (offset : ℕ)
    (bank : ℕ → Bool) (fit : ∀ r ∈ D.records, r.BoxRefFits D.boxes.length)
    (get : ∀ i < D.boxes.length, merged.getD (offset+i) [] = D.boxes.getD i []) :
    (D.rebaseBoxes merged offset).observations bank = D.observations bank := by
  unfold observations
  rw [← Directory.blocks_visits,← D.blocks_visits,D.blocks_rebaseBoxes_of_getD merged offset fit get]

private theorem observe_flatMap (sites : List ι) (localDir : ι → Directory) (bank : ℕ → Bool)
    (obs : ι → List (Bool × Option ℕ))
    (read : ∀ i ∈ sites, (localDir i).observations bank = some (obs i)) :
    (sites.flatMap (fun i => (localDir i).occurrences)).mapM
        (fun o => o.factor.observe bank o.offset o.copy) = some (sites.flatMap obs) := by
  induction sites with
  | nil => rfl
  | cons i xs ih =>
    have head := read i (by simp)
    have tail := ih (fun j hj => read j (by simp [hj]))
    change (localDir i).occurrences.mapM _ = some (obs i) at head
    simp [List.flatMap_cons,List.mapM_append,head,tail]

/-- The merged checker reads the original site observations once each, in the
stable site ordering used to place its box references. -/
theorem Directory.mergeSites_observations (sites : List ι) (source : ι → Directory) (offset : ι → ℕ)
    (reports : List (List ℕ)) (bank : ℕ → Bool) (obs : ι → List (Bool × Option ℕ))
    (fit : ∀ i ∈ sites, ∀ r ∈ (source i).records, r.BoxRefFits (source i).boxes.length)
    (get : ∀ i ∈ sites, ∀ k < (source i).boxes.length,
      (sites.flatMap fun j => (source j).boxes).getD (offset i+k) [] = (source i).boxes.getD k [])
    (read : ∀ i ∈ sites, (source i).observations bank = some (obs i)) :
    let tables := fun i => (source i).boxes
    let rows := fun i => (source i).records.map (Record.rebaseBox (offset i))
    (mergeSites sites tables rows reports).observations bank = some (sites.flatMap obs) := by
  intro tables rows
  unfold observations
  rw [mergeSites_occurrences]
  apply observe_flatMap
  intro i hi
  exact ((source i).observations_rebased _ (offset i) bank (fit i hi) (get i hi)).trans (read i hi)

/-- Count one fixed gadget ID in the concatenated observations of a complete cell. -/
theorem count_site_ids (sites : List ι) (obs : ι → List (Bool × Option ℕ)) (g : ℕ) :
    ((sites.flatMap obs).filterMap Prod.snd).count g =
      (sites.map fun i => ((obs i).filterMap Prod.snd).count g).sum := by
  induction sites with
  | nil => rfl
  | cons i xs ih => simp [List.flatMap_cons,List.filterMap_append,ih]

/-- Every physical count operand for a passing merged private call contains the
total ID frequency of its original sites. The statement reads actual reported bits. -/
theorem merged_countOperand_pair (D : Directory) (bank : ℕ → Bool) (sites : List ι)
    (obs : ι → List (Bool × Option ℕ)) (read : D.observations bank = some (sites.flatMap obs))
    (pass : D.weight bank ≠ 0) (h zeroAddr refAddr : ℕ) (g : Fin D.reportedCounts.length) :
    (countOperand h zeroAddr refAddr D bank g).pair =
      (h+g.val,(sites.map fun i => ((obs i).filterMap Prod.snd).count g.val).sum) := by
  obtain ⟨seen,es,eq⟩ := countOperands_of_passing h zeroAddr refAddr D bank pass
  obtain rfl := Option.some.inj (es.symm.trans read)
  rw [eq,count_site_ids]

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellGuardedObservations
section
/-! # Ordered signed observation lists after the public wiring checks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open scoped Classical

/-- Complete observed list for a private assignment whose public rows pass.
Subtotal words are checked separately against this list. -/
noncomputable def Directory.guardedObservations (D : Directory) (bank : ℕ → Bool) :
    Option (List (Bool × Option ℕ)) :=
  if ∀ r ∈ D.records, r.Valid D.boxes bank then D.observations bank else none

theorem Directory.guarded_some {D : Directory} {bank : ℕ → Bool} {os : List (Bool × Option ℕ)} :
    D.guardedObservations bank = some os ↔ (∀ r ∈ D.records, r.Valid D.boxes bank) ∧ D.observations bank=some os := by
  classical
  unfold guardedObservations
  split_ifs <;> simp_all

private def combine {α : Type*} (x y : Option (List α)) : Option (List α) := do
  return (← x)++(← y)

/-- Two row groups on a common box table concatenate their checked observations
exactly when both groups succeed. -/
private theorem append_groups (tables : List (List Factor)) (xs ys : List Record) (bank : ℕ → Bool) :
    (⟨tables,xs++ys,[]⟩ : Directory).guardedObservations bank =
      combine ((⟨tables,xs,[]⟩ : Directory).guardedObservations bank)
        ((⟨tables,ys,[]⟩ : Directory).guardedObservations bank) := by
  classical
  have splitRead : (⟨tables,xs++ys,[]⟩ : Directory).observations bank =
      combine ((⟨tables,xs,[]⟩ : Directory).observations bank)
        ((⟨tables,ys,[]⟩ : Directory).observations bank) := by
    simp only [Directory.observations,Directory.occurrences,List.flatMap_append,List.mapM_append,combine]
  have right (v : Option (List (Bool × Option ℕ))) : combine v none = none := by cases v <;> rfl
  have left (v : Option (List (Bool × Option ℕ))) : combine none v = none := rfl
  simp only [Directory.guardedObservations,List.forall_mem_append,splitRead]
  split_ifs <;> first | rfl | exact (right _).symm | exact (left _).symm | tauto

/-- Replacing each row group's bank by one with the same complete checked
observations preserves the exact merged list, in row order. -/
theorem Directory.flatMap_guarded_congr {ι : Type*} (sites : List ι) (tables : List (List Factor))
    (rows : ι → List Record) (a b : ℕ → Bool) (h : ∀ v ∈ sites,
      (⟨tables,rows v,[]⟩ : Directory).guardedObservations a =
        (⟨tables,rows v,[]⟩ : Directory).guardedObservations b) :
    (⟨tables,sites.flatMap rows,[]⟩ : Directory).guardedObservations a =
      (⟨tables,sites.flatMap rows,[]⟩ : Directory).guardedObservations b := by
  induction sites with
  | nil => simp [Directory.guardedObservations,Directory.observations,Directory.occurrences]
  | cons v vs ih =>
    rw [List.flatMap_cons,append_groups,append_groups,h v List.mem_cons_self,ih (fun j hj => h j (.tail _ hj))]

theorem Directory.SignFree.weight_guarded {D : Directory} (h : D.SignFree) (bank : ℕ → Bool) :
    D.weight bank = if ∃ os, D.guardedObservations bank = some os ∧ countsValid bank D.reportedCounts os then 1 else 0 := by
  rw [h.weight_eq]
  congr 1
  apply propext
  simp only [Directory.guarded_some]
  constructor <;> rintro ⟨os,hs⟩
  · exact ⟨os,⟨hs.2.1,hs.1⟩,hs.2.2⟩
  · exact ⟨os,hs.1.2,hs.1.1,hs.2⟩

end CellSparse

end BorderVNP
end Computability
end OAI
end
