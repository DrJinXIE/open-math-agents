-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0222
import Mathlib.Tactic.IntervalCases
import OAI.Fused.B0028
import OAI.Fused.B0061x1
import OAI.Fused.B0223
import Mathlib.Data.List.TakeDrop
import OAI.Computability.BorderVNP.RoutingISAOrdinaryCost

-- SOURCE OAI.Computability.BorderVNP.RoutingISANativeTags
section
/-! # Recognizing native opcode tables of parametrized assembly fragments -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- Syntactic test for a program containing only native tags, allowing both alternatives of
a binary guess and excluding the separate sign and private-call tags. -/
def Code.nativeOnly : Code → Bool
  | .call .. | .sign .. => false
  | .seq a b | .choose a b | .ifLt _ _ a b | .ifEq _ _ a b => a.nativeOnly && b.nativeOnly
  | .whileLt _ _ a => a.nativeOnly
  | _ => true

/-- Every unsigned choice-free program consists of native tags. -/
theorem Code.nativeOnly_of_unsigned (c : Code) (h : c.unsigned = true) : c.nativeOnly = true := by
  induction c <;> simp_all [Code.unsigned,Code.nativeOnly,Bool.and_eq_true]

private theorem emit_tag (c : Code) (ok : c.nativeOnly = true) {p : ℕ} (lab : ℕ → Fin p) (pc a b : ℕ) :
    (c.emit lab pc a b).2 = .native := by
  induction c generalizing a b with
  | seq l r ih ih' | ifEq _ _ l r ih ih' | ifLt _ _ l r ih ih' | choose l r ih ih' =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ok
    simp only [Code.emit]
    repeat' split
    all_goals first | rfl | exact ih hl .. | exact ih' hr ..
  | whileLt _ _ body ih =>
    simp only [Code.emit]
    split
    · rfl
    · exact ih ok ..
  | _ => first | rfl | contradiction

/-- Every emitted PC, including the fall-through halt, has the ordinary native tag. -/
theorem Code.program_tag_native (c : Code) (ok : c.nativeOnly = true) (pc : Fin (c.slots+1)) :
    c.program.tag pc = .native := by
  change (c.row pc).2 = _
  rw [Code.row]
  split
  · exact emit_tag c ok ..
  · rfl

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.LabelIndexRow
section
/-! # Physical word calculations for each row of the sparse chooser directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA VPVNP.BurstRAM

/-- All addresses and cumulative values actually used by a row fit the physical word. -/
def Phase.room (p : Phase) (l : Layout) (w i : ℕ) (a : Acc) : Prop :=
  let B := 2^w
  match p with
  | .clear => l.heads+i < B ∧ l.data+i < B
  | .cable =>
    let b := l.cables+i*3
    b+2 < B ∧ l.heads+a.mem b < B ∧ l.heads+a.mem (b+1) < B ∧
      l.nodes+(i*2+1)*4+3 < B ∧ i*2+2 < B ∧ a.cableTotal+a.mem (b+2) < B
  | .delivery =>
    let b := l.deliveries+i*7
    let dest := l.data+a.mem (b+4)
    b+6 < B ∧ dest < B ∧ a.mem dest+a.mem (b+6) < B ∧ a.dataTotal+a.mem (b+6) < B
  | .cableBins => l.cableMean+i < B
  | .dataBins => l.dataMean+i < B ∧ a.dataTotal*l.labels < B

set_option maxHeartbeats 4000000 in
/-- The native row preserves the cursor and configuration, and implements the
linked insertion, width aggregation or bin write exactly. -/
theorem Phase.row_eval (p : Phase) (l : Layout) (a : Acc) (z : NatState) (pub : Arg → ℕ)
    (i : ℕ) (h : Ready l a z) (hc : z.reg 20 = i) :
    let t := p.row.fixedEval pub z
    Ready l (p.step l i a) t ∧ t.reg 20 = i := by
  obtain ⟨params,ct,dt,mem⟩ := h
  constructor
  · constructor
    · intro j hj
      exact (Code.fixedEval_protected _ _ _ (lo := 18) (by cases p <;> decide) _ hj).trans (params j hj)
    · cases p <;>
        simp (config := { decide := true }) [Phase.step, Phase.row, insertNode, push, Code.block,
          Code.fixedEval,Code.evalNat,addressOp,params,Layout.param,ct,dt,mem,hc,Nat.add_assoc]; split <;> simp_all
  · cases p <;> simp (config := { decide := true }) [Phase.row, insertNode, Code.block,Code.fixedEval,Code.evalNat,hc]; split <;> simp_all

set_option maxHeartbeats 4000000 in
/-- The natural address and volume bounds imply every primitive operation of the row
is valid on the actual finite word bank. -/
theorem Phase.row_safe (p : Phase) (l : Layout) (w i : ℕ) (a : Acc) (z : NatState)
    (pub : Arg → ℕ) (h : Ready l a z) (hc : z.reg 20 = i) (bounds : p.room l w i a) :
    p.row.fixedSafe w pub z := by
  obtain ⟨params,ct,dt,mem⟩ := h
  cases p <;>
    simp (config := { decide := true }) [Phase.row,insertNode,Code.block, Code.fixedSafe,
      Code.fixedEval, Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,
      params,Layout.param,ct,dt,mem,hc,Nat.add_assoc] <;>
    simp [Phase.room,Nat.add_assoc] at bounds <;> omega

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.LabelIndexRuns
section
/-! # Exact memory image and time of the compressed label-index initialization -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA VPVNP.BurstRAM

private theorem frame_eval (d : Reg) (f : Word 8) (pub : Arg → ℕ) (z : NatState) :
    (readFrame d 62 63 f).fixedEval pub z = ⟨Function.update (Function.update
      (Function.update z.reg 63 f.val) 62 (pub 0+f.val)) d (z.mem (pub 0+f.val)),z.mem⟩ := by
  simp (config := { decide := true }) [readFrame, Code.block,Code.fixedEval,Code.evalNat,addressOp,
    Function.update_comm (show (62 : Reg) ≠ 63 by decide)]

private theorem frame_safe (d : Reg) (f : Word 8) (pub : Arg → ℕ) (z : NatState) (w : ℕ)
    (h : pub 0+f.val < 2^w) : (readFrame d 62 63 f).fixedSafe w pub z := by
  simp (config := { decide := true }) [readFrame, Code.block,Code.fixedSafe,Code.fixedEval,
    Code.safeReadOnly,Code.evalNat,addressOpFits]
  omega

set_option maxHeartbeats 4000000 in
/-- Configuration is obtained from the public words without altering memory. -/
theorem setup_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hf : (pub 0).val+56 < 2^w)
    (hz : let l := layout (pub 0).val (readings m); l.labels*l.labels < 2^w) :
    BoundedRun pub macros setup s m setup.slots
      (Ready (layout (pub 0).val (readings m)) ⟨readings m,0,0⟩) := by
  let z := NatState.ofWords s m
  have safe (d : Reg) (f : Word 8) (z' : NatState) (h : f.val ≤ 56) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z' := frame_safe d f _ z' w (by
    change (pub 0).val+f.val < 2^w; omega)
  apply (setup.runFixed pub macros s m ?_).mono le_rfl
  · rintro _ rfl
    constructor
    · rintro ⟨j,hj⟩ hj'
      change j < 18 at hj'
      interval_cases j <;>
        simp (config := { decide := true }) [setup,Code.block,Code.fixedEval,frame_eval,Code.evalNat,
          addressOp,layout,Layout.param,NatState.ofWords,readings]
    · simp (config := { decide := true }) [setup,Code.block,Code.fixedEval,frame_eval,Code.evalNat,
          NatState.ofWords]
  · change setup.fixedSafe w (readings pub) z
    change readings m ((pub 0).val+56)*readings m ((pub 0).val+56) < 2^w at hz
    simp (config := { decide := true }) [setup,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,frame_eval,safe,z,NatState.ofWords,readings]
    exact ⟨fun he => by subst w; simp at hf, by omega, by omega, by omega, by omega, hz⟩

/-- Bound register of the physical pass holds precisely its number of rows. -/
theorem Phase.bound_eq (p : Phase) {l : Layout} {a : Acc} {z : NatState}
    (h : Ready l a z) : z.reg p.boundReg = p.count l := by
  cases p <;> exact h.1 _ (by decide)

/-- One tick for each guard and advance, the row slots, and two ticks at the ends. -/
def Phase.ticks (p : Phase) (l : Layout) := p.count l*(p.row.slots+2)+2

/-- Under natural address and volume bounds, the physical counted pass has exactly
the specified memory and volumes at its last iteration. -/
theorem Phase.scan_runs {w : ℕ} (p : Phase) (l : Layout) (a : Acc) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (h : Ready l a (.ofWords s m)) (fit : ∀ i < p.count l, p.room l w i (p.prefix l a i)) :
    BoundedRun pub macros p.scan s m (p.ticks l) (Ready l (p.prefix l a (p.count l))) := by
  let P (i : ℕ) (z : NatState) := Ready l (p.prefix l a i) z ∧ z.reg 20 = i
  let body := Code.seq p.row (.binary .add 20 20 1)
  have hr (i : ℕ) (z : NatState) (hp : P i z) :
      z.reg 20 = i ∧ z.reg p.boundReg = p.count l := ⟨hp.2,p.bound_eq hp.1⟩
  have bound : p.count l < 2^w := (p.bound_eq h) ▸ (s p.boundReg).isLt
  have step (i : ℕ) (hi : i < p.count l) (u : Bank w) (mu : Memory w)
      (hu : P i (.ofWords u mu)) : BoundedRun pub macros body u mu (p.row.slots+1) (P (i+1)) := by
    have row := p.row_eval l _ _ (readings pub) i hu.1 hu.2
    let t := p.row.fixedEval (readings pub) (.ofWords u mu)
    change Ready l _ t ∧ t.reg 20 = i at row
    have one : t.reg 1 = 1 := row.1.1 1 (by decide)
    have safe : body.fixedSafe w (readings pub) (.ofWords u mu) :=
      ⟨p.row_safe l w i _ _ _ hu.1 hu.2 (fit i hi), show t.reg 20+t.reg 1 < 2^w by rw [row.2,one]; omega⟩
    apply (body.runFixed pub macros u mu safe).mono le_rfl
    rintro y rfl
    refine ⟨⟨?_,?_,?_,row.1.2.2.2⟩,?_⟩
    · intro j hj
      exact (Function.update_of_ne (show j ≠ (20:Reg) by intro eq; subst j; exact (by decide : ¬ (20 : Reg).val < 18) hj) ..).trans (row.1.1 j hj)
    · exact row.1.2.1
    · exact row.1.2.2.1
    · change (Function.update t.reg 20 (t.reg 20+t.reg 1)) 20 = _
      simp [row.2,one]
  have init := (Code.constant 20 0).runFixed pub macros s m (by
    change (0 : Word 8).val < 2^w; simp)
  have run := init.seq (b := .whileLt 20 p.boundReg body)
    (t := (p.count l-0)*((p.row.slots+1)+1)+1) (Q := P (p.count l)) (fun u mu hu =>
      run_counted_loop pub macros 20 p.boundReg body _ _ P hr step 0 (Nat.zero_le _) u mu (by
        rw [hu]
        refine ⟨⟨?_,?_,?_,h.2.2.2⟩,?_⟩
        · intro j hj
          exact (Function.update_of_ne (show j ≠ (20:Reg) by intro eq; subst j; exact (by decide : ¬ (20 : Reg).val < 18) hj) ..).trans (h.1 j hj)
        · exact h.2.1
        · exact h.2.2.1
        · rfl))
  exact run.mono (by unfold Phase.ticks; change 1+_ ≤ _; simp only [Nat.sub_zero, Nat.add_assoc, show 1 + 1 = (2 : ℕ) by decide]; omega) fun _ hp => hp.1

/-- Concrete address and cumulative width conditions in all five passes. -/
def room (l : Layout) (w : ℕ) (m : ℕ → ℕ) : Prop :=
  let a : Acc := ⟨m,0,0⟩
  let b := Phase.clear.prefix l a l.cells
  let c := Phase.cable.prefix l b l.cableCount
  let d := Phase.delivery.prefix l c l.deliveryCount
  let e := Phase.cableBins.prefix l d (l.labels*l.labels)
  (∀ i < l.cells, Phase.clear.room l w i (Phase.prefix .clear l a i)) ∧
    (∀ i < l.cableCount, Phase.cable.room l w i (Phase.prefix .cable l b i)) ∧
    (∀ i < l.deliveryCount, Phase.delivery.room l w i (Phase.prefix .delivery l c i)) ∧
    (∀ i < l.labels*l.labels, Phase.cableBins.room l w i (Phase.prefix .cableBins l d i)) ∧
    (∀ i < l.labels, Phase.dataBins.room l w i (Phase.prefix .dataBins l e i))

/-- The complete native initialization takes linear time in the descriptors, cells
and mean bins, regardless of the bit width represented by any one descriptor. -/
theorem program_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :
    let l := layout (pub 0).val (readings m)
    (pub 0).val+56 < 2^w → l.labels*l.labels < 2^w → room l w (readings m) →
    BoundedRun pub macros program s m
      (setup.slots + (Phase.clear.ticks l + (Phase.cable.ticks l + (Phase.delivery.ticks l +
        (Phase.cableBins.ticks l + Phase.dataBins.ticks l)))))
      (Ready l (image l (readings m))) := by
  intro l hf hz fit
  obtain ⟨h0,h1,h2,h3,h4⟩ := fit
  exact (setup_runs pub macros s m hf hz).seq fun u mu hu =>
    (Phase.clear.scan_runs l _ pub macros u mu hu h0).seq fun v mv hv =>
    (Phase.cable.scan_runs l _ pub macros v mv hv h1).seq fun t mt ht =>
    (Phase.delivery.scan_runs l _ pub macros t mt ht h2).seq fun z mz hh =>
    (Phase.cableBins.scan_runs l _ pub macros z mz hh h3).seq fun k mk hk =>
    Phase.dataBins.scan_runs l _ pub macros k mk hk h4

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.LabelIndexChains
section
/-! # Exact incident lists in the compressed chooser directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA.LabelTrial

/-- Contents of a linked list with all its nodes in the allocated prefix. -/
def Linked (m : ℕ → ℕ) (base bound ptr : ℕ) : List Incident → Prop
  | [] => ptr = 0
  | e :: es =>
    0 < ptr ∧ ptr ≤ bound ∧ m (nodeAddr base ptr+1) = e.dir ∧
      m (nodeAddr base ptr+2) = e.other ∧ m (nodeAddr base ptr+3) = e.width ∧
      Linked m base bound (m (nodeAddr base ptr)) es

/-- A prefix-bounded list is a valid input to the chooser's physical traversal. -/
theorem Linked.chain {m base bound ptr es} (h : Linked m base bound ptr es) :
    Chain m base ptr es := by
  induction es generalizing ptr with
  | nil => exact h ▸ Chain.nil
  | cons e es ih => exact .cons h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 (ih h.2.2.2.2.2)

/-- Agreement on all previously allocated node words preserves a list when the
allocated prefix grows. -/
theorem Linked.copy {m m' base bound bound' ptr es} (h : Linked m base bound ptr es)
    (grow : bound ≤ bound') (same : ∀ x, base ≤ x → x < base+4*bound → m' x = m x) :
    Linked m' base bound' ptr es := by
  induction es generalizing ptr with
  | nil => exact h
  | cons e es ih =>
    obtain ⟨live,room,dir,other,width,tail⟩ := h
    have he : ∀ j ≤ 3, m' (nodeAddr base ptr+j) = m (nodeAddr base ptr+j) := by
      intro j hj; apply same <;> unfold nodeAddr <;> omega
    exact ⟨live,room.trans grow,(he 1 (by decide)).trans dir,(he 2 (by decide)).trans other,
      (he 3 (by decide)).trans width,by rw [show m' (nodeAddr base ptr) = _ from he 0 (by decide)]; exact ih tail⟩

/-- A node insertion touches only its four words and its cell's head. -/
theorem push_outside (m : ℕ → ℕ) (h b n c dir o w x : ℕ)
    (off : x ≠ h+c) (skip : x < b+n*4 ∨ b+n*4+3 < x) :
    push m h b n c dir o w x = m x := by
  simp only [push,Function.update_of_ne off,Function.update_of_ne (show x ≠ b+n*4+3 by omega),
    Function.update_of_ne (show x ≠ b+n*4+2 by omega),Function.update_of_ne (show x ≠ b+n*4+1 by omega),
    Function.update_of_ne (show x ≠ b+n*4 by omega)]

/-- Prepending one row extends exactly the appropriate cell list and leaves all
other lists intact. This accounts for the orientation and the one-based links. -/
theorem push_lists {m : ℕ → ℕ} {heads base n cells c : ℕ} (e : Incident)
    {lists : ℕ → List Incident} (old : ∀ k < cells, Linked m base n (m (heads+k)) (lists k))
    (sep : heads+cells ≤ base) (hc : c < cells) (k : ℕ) (hk : k < cells) :
    let m' := push m heads base n c e.dir e.other e.width
    Linked m' base (n+1) (m' (heads+k)) (if k = c then e :: lists k else lists k) := by
  intro m'
  have same : ∀ x, base ≤ x → x < base+4*n → m' x = m x := by
    intro x hx hy; apply push_outside <;> omega
  have prev := (old k hk).copy (Nat.le_succ n) same
  by_cases eq : k = c
  · subst k
    have hb : nodeAddr base (n+1) = base+n*4 := by simp [nodeAddr,Nat.mul_comm]
    have head : m' (heads+c) = n+1 := by simp [m',push]
    rw [ite_eq_left rfl,head]
    change 0 < n+1 ∧ n+1 ≤ n+1 ∧ _
    simp only [hb]
    refine ⟨Nat.zero_lt_succ _,le_rfl,?_,?_,?_,?_⟩
    all_goals simp [m',push,Function.update,
      show base+n*4 ≠ heads+c by omega,show base+n*4+1 ≠ heads+c by omega,
      show base+n*4+2 ≠ heads+c by omega,show base+n*4+3 ≠ heads+c by omega] at *
    exact prev
  · have off : m' (heads+k) = m (heads+k) := by apply push_outside <;> omega
    simpa only [ite_eq_right eq,off] using prev

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.LabelIndexImage
section
/-! # Contents of the incidence and data directories reconstructed from public rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA.LabelTrial

/-- The chooser's input table describes one oriented cable per public row. -/
structure Cable where
  /-- Source cell in the public order. -/
  src : ℕ
  /-- Destination cell in the public order. -/
  dst : ℕ
  /-- Bit width of the compressed cable. -/
  width : ℕ

/-- The three words of a processed cable. -/
def cableAt (l : Layout) (m : ℕ → ℕ) (i : ℕ) : Cable :=
  let b := l.cables+i*3
  ⟨m b,m (b+1),m (b+2)⟩

/-- Destination cell and interval width in the original seven-word delivery. -/
def deliveryAt (l : Layout) (m : ℕ → ℕ) (i : ℕ) : ℕ × ℕ :=
  let b := l.deliveries+i*7
  (m (b+4),m (b+6))

/-- A live row contributes one node per endpoint; absorbed cables are skipped. -/
def Cable.prepend (e : Cable) (c : ℕ) (xs : List Incident) : List Incident :=
  if e.src = e.dst then xs else
    let ys := if c = e.src then ⟨0,e.dst,e.width⟩ :: xs else xs
    if c = e.dst then ⟨1,e.src,e.width⟩ :: ys else ys

/-- Reverse cable order at each cell, as obtained by linked prepend. -/
def incidents (rows : ℕ → Cable) (c : ℕ) : ℕ → List Incident
  | 0 => []
  | i+1 => (rows i).prepend c (incidents rows c i)

/-- Summed width of a descriptor prefix, before any division into bits. -/
def sumWidth (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => sumWidth f i + f i

/-- Live cable volume, excluding same-cell rows already absorbed. -/
def liveWidth (r : Cable) := if r.src = r.dst then 0 else r.width

/-- Allocation of disjoint output intervals after both public input tables. -/
structure Allocated (l : Layout) : Prop where
  /-- Cable input finishes before chooser scratch. -/
  cables : l.cables+l.cableCount*3 ≤ l.heads
  /-- Data input finishes before chooser scratch. -/
  deliveries : l.deliveries+l.deliveryCount*7 ≤ l.heads
  /-- End of the per-cell heads. -/
  heads : l.heads+l.cells ≤ l.nodes
  /-- End of the paired four-word incidence nodes. -/
  nodes : l.nodes+l.cableCount*8 ≤ l.data
  /-- End of the per-cell demand words. -/
  data : l.data+l.cells ≤ l.cableMean
  /-- End of the directed-pair mean table. -/
  cableMean : l.cableMean+l.labels*l.labels ≤ l.dataMean

/-- Valid cell ordinals in the actual descriptors. -/
structure Endpoints (l : Layout) (m : ℕ → ℕ) : Prop where
  /-- Both endpoints of every cable row belong to the layout. -/
  cables : ∀ i < l.cableCount, (cableAt l m i).src < l.cells ∧ (cableAt l m i).dst < l.cells
  /-- Each delivery addresses one of the cells. -/
  deliveries : ∀ i < l.deliveryCount, (deliveryAt l m i).1 < l.cells

/-- The two source tables agree with the unmodified input. -/
def Inputs (l : Layout) (before mem : ℕ → ℕ) : Prop :=
  ∀ k < l.heads, mem k = before k

/-- The three decoded cable columns survive all scratch writes. -/
theorem Inputs.cable {l : Layout} {m t : ℕ → ℕ} (h : Inputs l m t) (al : Allocated l)
    {i : ℕ} (hi : i < l.cableCount) : cableAt l t i = cableAt l m i := by
  dsimp only [cableAt]
  have b := al.cables
  rw [h _ (by omega),h _ (by omega),h _ (by omega)]

/-- The two delivery columns used for aggregation survive all scratch writes. -/
theorem Inputs.delivery {l : Layout} {m t : ℕ → ℕ} (h : Inputs l m t) (al : Allocated l)
    {i : ℕ} (hi : i < l.deliveryCount) : deliveryAt l t i = deliveryAt l m i := by
  dsimp only [deliveryAt]
  have b := al.deliveries
  rw [h _ (by omega),h _ (by omega)]

/-- State of the directory after clearing a prefix of cells, processing cable and
delivery prefixes, and filling prefixes of the two mean arrays. -/
structure View (l : Layout) (m : ℕ → ℕ) (a : Acc) (cells cables deliveries pairs bins : ℕ) : Prop where
  /-- Unmodified source region. -/
  input : Inputs l m a.mem
  /-- The list at each initialized head has the specified incident rows. -/
  lists : ∀ c < cells, Linked a.mem l.nodes (2*cables) (a.mem (l.heads+c))
    (incidents (cableAt l m) c cables)
  /-- Total deliveries to each initialized cell. -/
  data : ∀ c < cells, a.mem (l.data+c) = sumWidth
    (fun i => if (deliveryAt l m i).1 = c then (deliveryAt l m i).2 else 0) deliveries
  /-- Original total of live cable widths. -/
  cableTotal : a.cableTotal = sumWidth (liveWidth ∘ cableAt l m) cables
  /-- Original total of delivery widths. -/
  dataTotal : a.dataTotal = sumWidth (Prod.snd ∘ deliveryAt l m) deliveries
  /-- Initialized cable bins scaled by the common denominator. -/
  pairs : ∀ k < pairs, a.mem (l.cableMean+k) = a.cableTotal
  /-- Initialized data bins scaled by the common denominator. -/
  bins : ∀ k < bins, a.mem (l.dataMean+k) = a.dataTotal*l.labels

/-- Empty directories satisfy all prefix claims before initialization. -/
theorem View.empty (l : Layout) (m : ℕ → ℕ) : View l m ⟨m,0,0⟩ 0 0 0 0 0 :=
  ⟨fun _ _ => rfl,by simp,by simp,rfl,rfl,by simp,by simp⟩

/-- Zeroing both words of the next cell initializes its head and its data demand. -/
theorem View.clear {l m a i} (v : View l m a i 0 0 0 0) (al : Allocated l) (hi : i < l.cells) :
    View l m (Phase.clear.step l i a) (i+1) 0 0 0 0 := by
  have sep := al.heads
  have nn := al.nodes
  constructor
  · intro k hk
    simpa only [Phase.step,Function.update_of_ne (show k ≠ l.data+i by omega),
      Function.update_of_ne (show k ≠ l.heads+i by omega)] using v.input k hk
  · intro k hk
    change Function.update (Function.update a.mem (l.heads+i) 0) (l.data+i) 0 (l.heads+k) = 0
    rw [Function.update_of_ne (by omega)]
    by_cases eq : k = i
    · simp [eq]
    · rw [Function.update_of_ne (by omega)]
      exact v.lists k (by omega)
  · intro k hk
    change Function.update (Function.update a.mem (l.heads+i) 0) (l.data+i) 0 (l.data+k) = 0
    by_cases eq : k = i
    · simp [eq]
    · rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
      exact v.data k (by omega)
  · exact v.cableTotal
  · exact v.dataTotal
  · simp
  · simp

private theorem view_push_input {l : Layout} {m t : ℕ → ℕ} (h : Inputs l m t)
    (al : Allocated l) (c n : ℕ) (e : Incident) :
    Inputs l m (push t l.heads l.nodes n c e.dir e.other e.width) := by
  intro k hk
  have sep := al.heads
  exact (push_outside _ _ _ _ _ _ _ _ _ (by omega) (Or.inl (by omega))).trans (h k hk)

/-- One live cable is added to exactly its two cells in the correct orientations.
An absorbed cable leaves the lists and volumes intact. -/
theorem View.cable {l m a i} (v : View l m a l.cells i 0 0 0)
    (al : Allocated l) (ep : Endpoints l m) (hi : i < l.cableCount) :
    View l m (Phase.cable.step l i a) l.cells (i+1) 0 0 0 := by
  let e := cableAt l m i
  have same := v.input.cable al hi
  have s : a.mem (l.cables+i*3) = e.src := congrArg Cable.src same
  have d : a.mem (l.cables+i*3+1) = e.dst := congrArg Cable.dst same
  have w : a.mem (l.cables+i*3+2) = e.width := congrArg Cable.width same
  have endpoints := ep.cables i hi
  change e.src < l.cells ∧ e.dst < l.cells at endpoints
  by_cases eq : e.src = e.dst
  · simp only [Phase.step,s,d,ite_eq_left eq]
    refine ⟨v.input,?_,v.data,?_,v.dataTotal,by simp,by simp⟩
    · intro c hc
      simp only [incidents,Cable.prepend,show cableAt l m i = e from rfl,ite_eq_left eq]
      exact (v.lists c hc).copy (by omega) (fun _ _ _ => rfl)
    · simpa only [sumWidth,Function.comp_apply,show cableAt l m i = e from rfl,liveWidth,ite_eq_left eq,Nat.add_zero] using v.cableTotal
  · let m1 := push a.mem l.heads l.nodes (i*2) e.src 0 e.dst e.width
    let m2 := push m1 l.heads l.nodes (i*2+1) e.dst 1 e.src e.width
    simp only [Phase.step,s,d,w,ite_eq_right eq]
    refine ⟨view_push_input (view_push_input v.input al e.src (i*2) ⟨0,e.dst,e.width⟩)
      al e.dst (i*2+1) ⟨1,e.src,e.width⟩,?_,?_,?_,v.dataTotal,by simp,by simp⟩
    · let ls c := incidents (cableAt l m) c i
      have old : ∀ k < l.cells, Linked a.mem l.nodes (i*2) (a.mem (l.heads+k)) (ls k) := by
        simpa only [Nat.mul_comm i 2] using v.lists
      let e1 : Incident := ⟨0,e.dst,e.width⟩
      let e2 : Incident := ⟨1,e.src,e.width⟩
      have added := push_lists e1 old al.heads endpoints.1
      intro c hc
      have twice := push_lists e2 added al.heads endpoints.2 c hc
      simpa only [incidents,Cable.prepend,show cableAt l m i = e from rfl,ite_eq_right eq,
        show 2*(i+1) = i*2+1+1 by omega] using twice
    · intro c hc
      have hh := al.heads
      have nn := al.nodes
      have outside1 : m1 (l.data+c) = a.mem (l.data+c) := by apply push_outside <;> omega
      have outside2 : m2 (l.data+c) = m1 (l.data+c) := by apply push_outside <;> omega
      exact outside2.trans (outside1.trans (v.data c hc))
    · simp only [sumWidth,Function.comp_apply,show cableAt l m i = e from rfl,liveWidth,
        ite_eq_right eq,v.cableTotal]

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.LabelIndexVolumes
section
/-! # The per-cell demands and the initial scaled means of the native chooser -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA.LabelTrial

/-- Writing beyond all heads and allocated nodes preserves their lists. -/
private theorem lists_above {l m a i d j k} (v : View l m a l.cells i d j k)
    (al : Allocated l) (hi : i ≤ l.cableCount) {addr : ℕ} (ha : l.data ≤ addr) (value c : ℕ)
    (hc : c < l.cells) :
    let mem := Function.update a.mem addr value
    Linked mem l.nodes (2*i) (mem (l.heads+c)) (incidents (cableAt l m) c i) := by
  have nn := al.nodes
  have hh := al.heads
  dsimp only
  rw [Function.update_of_ne (by omega)]
  apply (v.lists c hc).copy le_rfl
  intro x _ hx
  apply Function.update_of_ne
  omega

/-- Each delivery's width is added exactly once to its cell and the total. -/
theorem View.delivery {l m a i} (v : View l m a l.cells l.cableCount i 0 0)
    (al : Allocated l) (ep : Endpoints l m) (hi : i < l.deliveryCount) :
    View l m (Phase.delivery.step l i a) l.cells l.cableCount (i+1) 0 0 := by
  let d := deliveryAt l m i
  have he := v.input.delivery al hi
  have dest : a.mem (l.deliveries+i*7+4) = d.1 := congrArg Prod.fst he
  have width : a.mem (l.deliveries+i*7+6) = d.2 := congrArg Prod.snd he
  have hc : d.1 < l.cells := ep.deliveries i hi
  have hh := al.heads
  have hn := al.nodes
  simp only [Phase.step,dest,width]
  constructor
  · intro x hx
    exact (Function.update_of_ne (show x ≠ l.data+d.1 by omega) ..).trans (v.input x hx)
  · exact fun c hc' => lists_above v al le_rfl (Nat.le_add_right ..) _ c hc'
  · intro c hc'
    simp only [sumWidth,show deliveryAt l m i = d from rfl]
    by_cases eq : d.1 = c
    · simp [eq,v.data c hc']
    · rw [ite_eq_right eq,Nat.add_zero,Function.update_of_ne (by omega)]
      exact v.data c hc'
  · exact v.cableTotal
  · simp only [sumWidth,Function.comp_apply,v.dataTotal]
    rfl
  · simp
  · simp

/-- Filling the next cable mean bin writes the original total as its numerator.
All cell demands and previously filled bins survive. -/
theorem View.cableBin {l m a i} (v : View l m a l.cells l.cableCount l.deliveryCount i 0)
    (al : Allocated l) : View l m (Phase.cableBins.step l i a)
      l.cells l.cableCount l.deliveryCount (i+1) 0 := by
  have hh := al.heads
  have hn := al.nodes
  have hd := al.data
  constructor
  · intro x hx
    exact (Function.update_of_ne (show x ≠ l.cableMean+i by omega) ..).trans (v.input x hx)
  · exact fun c hc => lists_above v al le_rfl (by omega) _ c hc
  · intro c hc
    exact (Function.update_of_ne (show l.data+c ≠ l.cableMean+i by omega) ..).trans (v.data c hc)
  · exact v.cableTotal
  · exact v.dataTotal
  · intro k hk
    by_cases eq : k = i
    · simp [eq,Phase.step]
    · exact (Function.update_of_ne (show l.cableMean+k ≠ l.cableMean+i by omega) ..).trans (v.pairs k (by omega))
  · simp

/-- Every data mean initially has numerator `Z * total` when scaled by `Z²`. -/
theorem View.dataBin {l m a i} (v : View l m a l.cells l.cableCount l.deliveryCount (l.labels*l.labels) i)
    (al : Allocated l) : View l m (Phase.dataBins.step l i a)
      l.cells l.cableCount l.deliveryCount (l.labels*l.labels) (i+1) := by
  have hh := al.heads
  have hn := al.nodes
  have hd := al.data
  have hb := al.cableMean
  constructor
  · intro x hx
    exact (Function.update_of_ne (show x ≠ l.dataMean+i by omega) ..).trans (v.input x hx)
  · exact fun c hc => lists_above v al le_rfl (by omega) _ c hc
  · intro c hc
    exact (Function.update_of_ne (show l.data+c ≠ l.dataMean+i by omega) ..).trans (v.data c hc)
  · exact v.cableTotal
  · exact v.dataTotal
  · intro k hk
    exact (Function.update_of_ne (show l.cableMean+k ≠ l.dataMean+i by omega) ..).trans (v.pairs k hk)
  · intro k hk
    by_cases eq : k = i
    · simp [eq,Phase.step]
    · exact (Function.update_of_ne (show l.dataMean+k ≠ l.dataMean+i by omega) ..).trans (v.bins k (by omega))

/-- Propagate an indexed invariant through an arbitrary prefix of a directory pass. -/
theorem Phase.prefix_view (p : Phase) (l : Layout) (a : Acc) (V : ℕ → Acc → Prop)
    (init : V 0 a) (step : ∀ i < p.count l, ∀ b, V i b → V (i+1) (p.step l i b))
    {j : ℕ} (hj : j ≤ p.count l) : V j (p.prefix l a j) := by
  induction j with
  | zero => exact init
  | succ j ih => exact step j hj _ (ih (Nat.le_of_succ_le hj))

/-- All list, width and scaled mean words in the final natural image match the
original cable and data rows, including tables with no cells or rows. -/
theorem image_view (l : Layout) (m : ℕ → ℕ) (al : Allocated l) (ep : Endpoints l m) :
    View l m (image l m) l.cells l.cableCount l.deliveryCount (l.labels*l.labels) l.labels := by
  let a : Acc := ⟨m,0,0⟩
  have v0 := Phase.clear.prefix_view l a (fun i b => View l m b i 0 0 0 0) (View.empty l m)
    (fun _ hi _ v => v.clear al hi) le_rfl
  have v1 := Phase.cable.prefix_view l _ (fun i b => View l m b l.cells i 0 0 0) v0
    (fun _ hi _ v => v.cable al ep hi) le_rfl
  have v2 := Phase.delivery.prefix_view l _ (fun i b => View l m b l.cells l.cableCount i 0 0) v1
    (fun _ hi _ v => v.delivery al ep hi) le_rfl
  have v3 := Phase.cableBins.prefix_view l _ (fun i b => View l m b l.cells l.cableCount l.deliveryCount i 0)
    v2 (fun _ _ _ v => v.cableBin al) le_rfl
  exact Phase.dataBins.prefix_view l _ (fun i b => View l m b l.cells l.cableCount l.deliveryCount (l.labels*l.labels) i)
    v3 (fun _ _ _ v => v.dataBin al) le_rfl

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.LabelIndexAllocation
section
/-! # Physical label-index initialization from disjoint arrays and total width bounds -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA VPVNP.BurstRAM

/-- Widening a prefix and its nonnegative weights can only increase its volume. -/
theorem sumWidth_le {f g : ℕ → ℕ} {i j : ℕ} (hij : i ≤ j) (h : ∀ k < j, f k ≤ g k) :
    sumWidth f i ≤ sumWidth g j := by
  induction j generalizing i with
  | zero =>
    have eq : i = 0 := by omega
    simp [eq,sumWidth]
  | succ j ih =>
    by_cases eq : i = j+1
    · subst i
      exact Nat.add_le_add (ih le_rfl (fun k hk => h k (by omega))) (h j (by omega))
    · exact (ih (by omega) (fun k hk => h k (by omega))).trans (Nat.le_add_right ..)

/-- Physical word bounds on the allocated directory and the two aggregate input volumes. -/
structure Fits (l : Layout) (w : ℕ) (m : ℕ → ℕ) : Prop where
  /-- Address of the end of the final allocated array. -/
  addresses : l.dataMean+l.labels ≤ 2^w
  /-- Sum of cable widths including any absorbed row. -/
  cableWidth : sumWidth (Cable.width ∘ cableAt l m) l.cableCount < 2^w
  /-- Sum of all delivery widths. -/
  dataWidth : sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount < 2^w
  /-- Largest scaled initial demand. -/
  dataScaled : sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount*l.labels < 2^w

/-- The declared array allocations and input volumes bound every intermediate
address, subtotal and scaled mean, without any execution-dependent assumption. -/
theorem room_of_fits (l : Layout) (m : ℕ → ℕ) (w : ℕ) (al : Allocated l)
    (ep : Endpoints l m) (fit : Fits l w m) : room l w m := by
  let a : Acc := ⟨m,0,0⟩
  have v0 (i : ℕ) (hi : i ≤ l.cells) := Phase.clear.prefix_view l a (fun j b => View l m b j 0 0 0 0)
    (View.empty l m) (fun _ hj _ v => v.clear al hj) hi
  have v1 (i : ℕ) (hi : i ≤ l.cableCount) := Phase.cable.prefix_view l _
    (fun j b => View l m b l.cells j 0 0 0) (v0 _ le_rfl) (fun _ hj _ v => v.cable al ep hj) hi
  have v2 (i : ℕ) (hi : i ≤ l.deliveryCount) := Phase.delivery.prefix_view l _
    (fun j b => View l m b l.cells l.cableCount j 0 0) (v1 _ le_rfl)
    (fun _ hj _ v => v.delivery al ep hj) hi
  have v3 := Phase.cableBins.prefix_view l _ (fun i b => View l m b l.cells l.cableCount l.deliveryCount i 0)
    (v2 _ le_rfl) (fun _ _ _ v => v.cableBin al) le_rfl
  have v4 (i : ℕ) (hi : i ≤ l.labels) := Phase.dataBins.prefix_view l _
    (fun j b => View l m b l.cells l.cableCount l.deliveryCount (l.labels*l.labels) j)
    v3 (fun _ _ _ v => v.dataBin al) hi
  obtain ⟨ac,ad,ah,an,aData,ab⟩ := al
  have endBound := fit.addresses
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi
    exact ⟨by omega,by omega⟩
  · intro i hi
    let e := cableAt l m i
    have v := v1 i hi.le
    have same := v.input.cable ⟨ac,ad,ah,an,aData,ab⟩ hi
    have hs := congrArg Cable.src same
    have hd := congrArg Cable.dst same
    have hw := congrArg Cable.width same
    have ends := ep.cables i hi
    change e.src < l.cells ∧ e.dst < l.cells at ends
    let b := Phase.cable.prefix l (Phase.clear.prefix l a l.cells) i
    change b.mem (l.cables+i*3) = e.src at hs
    change b.mem (l.cables+i*3+1) = e.dst at hd
    change b.mem (l.cables+i*3+2) = e.width at hw
    have low := sumWidth_le (f := liveWidth ∘ cableAt l m) (g := Cable.width ∘ cableAt l m)
      (i := i) le_rfl (fun _ _ => by simp only [Function.comp_apply,liveWidth]; split <;> omega)
    have high := (sumWidth_le (f := Cable.width ∘ cableAt l m) hi (fun _ _ => le_rfl)).trans_lt fit.cableWidth
    change sumWidth (Cable.width ∘ cableAt l m) i+e.width < 2^w at high
    refine ⟨by omega,?_,?_,by omega,by omega,?_⟩
    · rw [hs]; omega
    · rw [hd]; omega
    · rw [v.cableTotal,hw]; omega
  · intro i hi
    let d := deliveryAt l m i
    have v := v2 i hi.le
    have same := v.input.delivery ⟨ac,ad,ah,an,aData,ab⟩ hi
    have hd := congrArg Prod.fst same
    have hw := congrArg Prod.snd same
    let b := Phase.delivery.prefix l (Phase.cable.prefix l (Phase.clear.prefix l a l.cells) l.cableCount) i
    change b.mem (l.deliveries+i*7+4) = d.1 at hd
    change b.mem (l.deliveries+i*7+6) = d.2 at hw
    have hc : d.1 < l.cells := ep.deliveries i hi
    have low := sumWidth_le (f := fun j => if (deliveryAt l m j).1 = d.1 then (deliveryAt l m j).2 else 0)
      (g := Prod.snd ∘ deliveryAt l m) (i := i) le_rfl (fun _ _ => by simp only [Function.comp_apply]; split <;> omega)
    have high := (sumWidth_le (f := Prod.snd ∘ deliveryAt l m) hi (fun _ _ => le_rfl)).trans_lt fit.dataWidth
    change sumWidth (Prod.snd ∘ deliveryAt l m) i+d.2 < 2^w at high
    refine ⟨by omega,?_,?_,?_⟩
    · rw [hd]; omega
    · rw [hd,hw,v.data _ hc]; omega
    · rw [hw,v.dataTotal]; exact high
  · intro i hi
    change l.cableMean+i < 2^w
    omega
  · intro i hi
    have v := v4 i hi.le
    exact ⟨by omega,v.dataTotal ▸ fit.dataScaled⟩

/-- From the actual frame and input rows, the physical program produces both
oriented linked lists, aggregate cell demands, and scaled initial moments with
a linear native tick bound. -/
theorem initializeDirectory {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :
    let l := layout (pub 0).val (readings m)
    (pub 0).val+56 < 2^w → l.labels*l.labels < 2^w → Allocated l → Endpoints l (readings m) →
    Fits l w (readings m) →
    BoundedRun pub macros program s m
      (setup.slots + (Phase.clear.ticks l + (Phase.cable.ticks l + (Phase.delivery.ticks l +
        (Phase.cableBins.ticks l + Phase.dataBins.ticks l)))))
      (fun z => let a : Acc := ⟨z.mem,z.reg 18,z.reg 19⟩
        View l (readings m) a l.cells l.cableCount l.deliveryCount (l.labels*l.labels) l.labels) := by
  intro l hf hz al ep fit
  apply (program_runs pub macros s m hf hz (room_of_fits l _ w al ep fit)).mono le_rfl
  intro z h
  have eq : Acc.mk z.mem (z.reg 18) (z.reg 19) = image l (readings m) := by
    rw [h.2.2.2,h.2.1,h.2.2.1]
  rw [eq]
  exact image_view l _ al ep

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelTraffic
section
/-! # Traffic rows and initial cache decoded from public memory

A row whose endpoints coincide was absorbed into its cell. It has zero live width in the
balancing calculation. This convention also represents empty slots in the public array.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open MeanChoice RoutingISA.LabelTrial Finset
open scoped BigOperators

/-- Interpret a physical cable triple on the actual finite set of cells. -/
def Cable.traffic {n : ℕ} (e : Cable) (hs : e.src < n) (hd : e.dst < n) : Traffic (Fin n) :=
  .cable ⟨e.src,hs⟩ ⟨e.dst,hd⟩ (liveWidth e)

/-- The complete oriented traffic table, read from three-word cable and seven-word delivery rows. -/
def fromTables (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) :
    Fin l.cableCount ⊕ Fin l.deliveryCount → Traffic (Fin l.cells)
  | .inl i => (cableAt l m i).traffic (ep.cables i i.isLt).1 (ep.cables i i.isLt).2
  | .inr i => .delivery ⟨(deliveryAt l m i).1,ep.deliveries i i.isLt⟩ (deliveryAt l m i).2

/-- Prefix totals sum exactly the consecutive public ordinals. -/
theorem sumWidth_eq_fin (f : ℕ → ℕ) (n : ℕ) : sumWidth f n = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp [sumWidth]
  | succ n ih => rw [sumWidth,ih,Fin.sum_univ_castSucc]; rfl

/-- Initialization writes the cache for the empty set of assigned cells at every cable bin. -/
theorem empty_cable_cache (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) {z : ℕ}
    (x : Fin l.cells → Fin (z+1)) (u v : Fin (z+1)) :
    cache (fromTables l m ep) ∅ x (.inl (u,v)) = sumWidth (liveWidth ∘ cableAt l m) l.cableCount := by
  simp [cache,Fintype.sum_sum_type,fromTables,Cable.traffic,rowNat,factor,sumWidth_eq_fin]

/-- Initialization uses the common denominator `Z²` also for each single-ended delivery bin. -/
theorem empty_data_cache (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) {z : ℕ}
    (x : Fin l.cells → Fin (z+1)) (u : Fin (z+1)) :
    cache (fromTables l m ep) ∅ x (.inr u) = sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount*(z+1) := by
  simp [cache,Fintype.sum_sum_type,fromTables,Cable.traffic,rowNat,factor,sumWidth_eq_fin,Finset.sum_mul]

/-- The full volume used in the word bound counts exactly the live cable widths and incoming data. -/
theorem totalWidth_tables (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) :
    totalWidth (fromTables l m ep) = sumWidth (liveWidth ∘ cableAt l m) l.cableCount +
      sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount := by
  simp only [totalWidth,Fintype.sum_sum_type,fromTables,Cable.traffic,Traffic.width,sumWidth_eq_fin,Function.comp_apply]

/-- The contribution of one live triple at its source or destination. -/
def Cable.atCell (e : Cable) (c : ℕ) (f : Incident → ℕ) : ℕ :=
  if e.src = e.dst then 0 else
    (if c = e.src then f ⟨0,e.dst,e.width⟩ else 0) +
    (if c = e.dst then f ⟨1,e.src,e.width⟩ else 0)

private theorem Cable.prepend_sum (e : Cable) (c : ℕ) (xs : List Incident) (f : Incident → ℕ) :
    ((e.prepend c xs).map f).sum = (xs.map f).sum+e.atCell c f := by
  unfold prepend atCell
  split_ifs <;> simp_all [Nat.add_comm,Nat.add_assoc]

/-- Summing the actual linked rows is identical to summing the relevant incident contribution
from the original public triples, including missing and same-cell rows. -/
theorem incidents_sum (rows : ℕ → Cable) (c n : ℕ) (f : Incident → ℕ) :
    ((incidents rows c n).map f).sum = ∑ i : Fin n, (rows i).atCell c f := by
  induction n with
  | zero => simp [incidents]
  | succ n ih => rw [incidents,Cable.prepend_sum,ih,Fin.sum_univ_castSucc]; rfl

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeMeanPhysicalTables
section
/-! # The sparse public cable and delivery tables return the physical packing labels

The chooser reads the source and destination cell words and the width from each cable
triple. Each delivery contributes its destination and width from the seven-word row.
Slot placement may leave holes or rows for cables absorbed into one cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open MeanChoice LabelIndex Crossing Finset

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable (N : Network D P bits) (cell : N.Site → Cell)
variable {A : Type*} [Fintype A] (recv : A → Cell) (dataWidth : A → ℕ)

/-- Descriptor rows before public numbering and padding. Every live wire and
delivered datum represents its actual number of unit bits. -/
abbrev networkRows :=
  trafficRows (crossSrc N cell) (crossDst N cell) recv (crossWidth N cell) dataWidth

/-- A native label scan starts with the cache decoded from the original traffic tables. -/
def tableCodes (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) (z : ℕ) : Fin l.cells → Fin (z+1) :=
  scanNat (fromTables l m ep) (List.finRange l.cells) ∅ (fun _ => 0) (cache (fromTables l m ep) ∅ (fun _ => 0))

omit [Fintype Cell] [DecidableEq Cell] [Fintype A] in
/-- The row and column conditions on the actual input that suffice for transporting the
physical load calculation. Zero-width rows may name any valid dummy endpoints. -/
theorem placement_of_columns (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m)
    (cells : Cell ≃ Fin l.cells) (edgeOrd : N.CrossingEdge cell ↪ Fin l.cableCount) (dataOrd : A ↪ Fin l.deliveryCount)
    (hc : ∀ e, let t := cableAt l m (edgeOrd e)
      (t.src = (cells (crossSrc N cell e)).val ∧ t.dst = (cells (crossDst N cell e)).val ∧ t.width = crossWidth N cell e) ∨
      (liveWidth t = 0 ∧ crossWidth N cell e = 0))
    (ha : ∀ a, let t := deliveryAt l m (dataOrd a)
      (t.1 = (cells (recv a)).val ∧ t.2 = dataWidth a) ∨ (t.2 = 0 ∧ dataWidth a = 0))
    (ec : ∀ i ∉ Set.range edgeOrd, liveWidth (cableAt l m i) = 0)
    (dc : ∀ i ∉ Set.range dataOrd, (deliveryAt l m i).2 = 0) :
    RowPlacement (networkRows N cell recv dataWidth) (fromTables l m ep) cells (edgeOrd.sumMap dataOrd) := by
  constructor
  · rintro (e|a)
    · let t := cableAt l m (edgeOrd e)
      rcases hc e with ⟨hs,hd,hw⟩ | hz
      · left
        have hdiff : t.src ≠ t.dst := by
          intro h
          exact e.property (cells.injective (Fin.ext (hs.symm.trans (h.trans hd))))
        change Traffic.cable ⟨t.src,_⟩ ⟨t.dst,_⟩ (liveWidth t) =
          Traffic.cable (cells (crossSrc N cell e)) (cells (crossDst N cell e)) (crossWidth N cell e)
        rw [liveWidth,ite_eq_right hdiff,hw]
        exact congrArg₂ (fun a b => Traffic.cable a b (crossWidth N cell e)) (Fin.ext hs) (Fin.ext hd)
      · exact Or.inr hz
    · rcases ha a with ⟨hr,hw⟩ | hz
      · left
        change Traffic.delivery ⟨(deliveryAt l m (dataOrd a)).1,_⟩ (deliveryAt l m (dataOrd a)).2 =
          Traffic.delivery (cells (recv a)) (dataWidth a)
        exact congrArg₂ Traffic.delivery (Fin.ext hr) hw
      · exact Or.inr hz
  · rintro (i|j) h
    · exact ec i (fun ⟨e,he⟩ => h ⟨.inl e,congrArg Sum.inl he⟩)
    · exact dc j (fun ⟨a,ha⟩ => h ⟨.inr a,congrArg Sum.inr ha⟩)

/-- Visiting the actual cells in increasing public ordinal order yields their original
physical packing codes, including sparse arrays and absorbed edges. -/
theorem tableCodes_eq_meanPackedCodes (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m)
    (cells : Cell ≃ Fin l.cells) {edgeOrd : N.CrossingEdge cell ↪ Fin l.cableCount} {dataOrd : A ↪ Fin l.deliveryCount}
    (p : RowPlacement (networkRows N cell recv dataWidth) (fromTables l m ep) cells (edgeOrd.sumMap dataOrd)) (z : ℕ) :
    tableCodes l m ep z = meanPackedCodes N cell recv dataWidth ((List.finRange l.cells).map cells.symm) z ∘ cells.symm := by
  let cs := (List.finRange l.cells).map cells.symm
  have order : cs.map cells = List.finRange l.cells := by simp [cs,List.map_map,Function.comp_def]
  have h := p.scan cs ∅ (fun _ => (0 : Fin (z+1)))
  rw [order,map_empty] at h
  have hf := scanNat_eq_follow (crossSrc N cell) (crossDst N cell) recv (crossWidth N cell) dataWidth
    (fun e => e.property) cs ∅ (fun _ => (0 : Fin (z+1)))
  change tableCodes l m ep z = (scanNat (networkRows N cell recv dataWidth) cs ∅ (fun _ => 0)
    (cache (networkRows N cell recv dataWidth) ∅ (fun _ => 0))) ∘ cells.symm at h
  rw [hf] at h
  exact h

/-- Decoding an output symbol from the physical arrays produces the same product label
used for the directed packet bins. -/
theorem decoded_tableCodes (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m)
    (cells : Cell ≃ Fin l.cells) {edgeOrd : N.CrossingEdge cell ↪ Fin l.cableCount} {dataOrd : A ↪ Fin l.deliveryCount}
    (p : RowPlacement (networkRows N cell recv dataWidth) (fromTables l m ep) cells (edgeOrd.sumMap dataOrd))
    (n d : ℕ) (hd : 0 < d) (c : Cell) :
    decodeProduct n d hd (tableCodes l m ep (d^(n+1)-1) (cells c)) =
      meanPackedLabel N cell recv dataWidth ((List.finRange l.cells).map cells.symm) n d hd c := by
  rw [tableCodes_eq_meanPackedCodes N cell recv dataWidth l m ep cells p]
  simp [meanPackedLabel]

/-- The two simultaneous load bounds for the labels decoded directly from the original public
arrays, with zero slots and ascending public cell order. -/
theorem tableCodes_balanced (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m)
    (cells : Cell ≃ Fin l.cells) {edgeOrd : N.CrossingEdge cell ↪ Fin l.cableCount} {dataOrd : A ↪ Fin l.deliveryCount}
    (p : RowPlacement (networkRows N cell recv dataWidth) (fromTables l m ep) cells (edgeOrd.sumMap dataOrd))
    (n d : ℕ) (hd : 0 < d) {W : ℝ} {M : ℕ} (h : PackedLabelBudget N cell recv dataWidth W M (d^(n+1))) :
    let label := fun c => decodeProduct n d hd (tableCodes l m ep (d^(n+1)-1) (cells c))
    (∀ u v, Balancing.load (Balancing.cable (fun b : LiveBit N cell => crossSrc N cell b.1)
      (fun b : LiveBit N cell => crossDst N cell b.1) u v) label ≤ 4*W/(d^(n+1) : ℕ)^2) ∧
    ∀ u, Balancing.load (Balancing.datum (fun b : Balancing.Bits dataWidth => recv b.1) u) label ≤ 4*W/(d^(n+1) : ℕ) := by
  intro label
  let cs := (List.finRange l.cells).map cells.symm
  have eq : label = meanPackedLabel N cell recv dataWidth cs n d hd :=
    funext (decoded_tableCodes N cell recv dataWidth l m ep cells p n d hd)
  have hd' : cs.Nodup := List.Nodup.map cells.symm.injective (List.nodup_finRange l.cells)
  have hc' : cs.toFinset = univ := by
    ext c
    simp [cs,List.mem_map]
    exact cells.symm.surjective c
  rw [eq]
  exact meanPackedLoads N cell recv dataWidth cs hd' hc' n d hd h

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelStageScan
section
/-! # The ascending RAM stages return the sparse scan's physical packing codes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open Cube Cube.MeanChoice

variable {n : ℕ} {I : Type*} [Fintype I]

/-- The forward ordinal loop and the list-based recursive sparse scan have the same
result at their normal end, including the case of an empty set of cells. -/
theorem stage_eq_scanNat (rows : I → Traffic (Fin n)) (z : ℕ) :
    stage rows z n = scanNat rows (List.finRange n) ∅ (fun _ => 0) (cache rows ∅ (fun _ => 0)) := by
  let rest (k : ℕ) := scanNat rows ((List.finRange n).drop k) (cellsBefore n k)
    (stage rows z k) (cache rows (cellsBefore n k) (stage rows z k))
  have step (k : ℕ) (h : k < n) : rest k = rest (k+1) := by
    let c : Fin n := ⟨k,h⟩
    have split : (List.finRange n).drop k = c :: (List.finRange n).drop (k+1) := by
      have len : k < (List.finRange n).length := by simpa using h
      have front : (List.finRange n)[k] = c := List.getElem_finRange len
      exact (List.cons_getElem_drop_succ (h := len)).symm.trans
        (congrArg (fun a => a :: (List.finRange n).drop (k+1)) front)
    have fresh : c ∉ cellsBefore n k := by simp [c,cellsBefore]
    dsimp only [rest]
    rw [split,scanNat,ite_eq_right fresh,stage,dite_eq_left h,cellsBefore_succ h]
    simp only [scoreNat,commit_cache]
    rfl
  have all (k : ℕ) (h : k ≤ n) : rest 0 = rest k := by
    induction k with
    | zero => rfl
    | succ k ih => exact (ih (by omega)).trans (step k (by omega))
  have h := all n le_rfl
  have done : (List.finRange n).drop n = [] := List.drop_eq_nil_iff.mpr (by simp)
  simpa [rest,done,cellsBefore,scanNat,stage] using h.symm

/-- Applied to the actual decoded traffic arrays, the last native ordinal stage is the
input used by the physical balanced-label calculation. -/
theorem stage_tables (l : Cube.LabelIndex.Layout) (m : ℕ → ℕ) (ep : Cube.LabelIndex.Endpoints l m) (z : ℕ) :
    stage (Cube.LabelIndex.fromTables l m ep) z l.cells = Cube.Physical.tableCodes l m ep z :=
  stage_eq_scanNat _ _

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelISAScan
section
/-! # Scanning only the cables incident at the cell being assigned

Registers 26 and 27 sum the conditional numerators before and after one label trial.
The pointer guard stops on the actual zero link in memory. No counter ranges over all
the cables in the grid.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Current cell, candidate, ordered bin and two directory bases. -/
structure Query where
  /-- Alphabet size. -/
  Z : ℕ
  /-- Cell being assigned. -/
  cell : ℕ
  /-- Candidate label. -/
  cand : ℕ
  /-- Source bin. -/
  src : ℕ
  /-- Destination bin. -/
  dst : ℕ
  /-- Labels array address. -/
  labels : ℕ
  /-- Incidence-node array address. -/
  nodes : ℕ

/-- The physical parameters that are common to every cable in a bin. -/
def Query.loaded (q : Query) (z : NatState) := z.reg 0 = q.Z ∧ z.reg 1 = q.cell ∧
  z.reg 2 = q.cand ∧ z.reg 3 = q.src ∧ z.reg 4 = q.dst ∧ z.reg 20 = 1 ∧
  z.reg 21 = q.labels ∧ z.reg 23 = 0 ∧ z.reg 29 = q.nodes ∧ z.reg 30 = 4

/-- The two incident contributions read from the label of the opposite endpoint. -/
def Query.weights (q : Query) (m : ℕ → ℕ) (e : Incident) : ℕ × ℕ :=
  let otherBin := if e.dir = 0 then q.dst else q.src
  let ownBin := if e.dir = 0 then q.src else q.dst
  let old := edgeBefore q.Z q.cell e.other (m (q.labels+e.other)) otherBin e.width
  (old, edgeAfter q.Z q.cand ownBin old)

/-- Bounds for each visited row address and its indirectly read label. -/
def Query.room (q : Query) (w : ℕ) (m : ℕ → ℕ) : ℕ → List Incident → Prop
  | _, [] => True
  | ptr, e :: es => nodeAddr q.nodes ptr + 3 < 2^w ∧ q.labels+e.other < 2^w ∧
      e.width * q.Z^2 < 2^w ∧ q.room w m (m (nodeAddr q.nodes ptr)) es

/-- The two sums of all rows in this incident list. -/
def Query.sums (q : Query) (m : ℕ → ℕ) (es : List Incident) : ℕ × ℕ :=
  ((es.map (fun e => (q.weights m e).1)).sum, (es.map (fun e => (q.weights m e).2)).sum)

/-- Add both contributions returned by the single-row kernel. -/
def addWeights : Code := .seq (.binary .add 26 26 9) (.binary .add 27 27 10)

/-- Read, evaluate, and add one actual incidence node. -/
def scanStep : Code := .seq readNode (.seq edgeContrib addWeights)

/-- Follow physical successor links to the first null pointer. -/
def scan : Code := .whileLt 23 24 scanStep

private theorem stable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m tr t mt} (r : Runs pub macros c s m tr t mt) (q : Query)
    (h : q.loaded (.ofWords s m))
    (keep : ∀ k ∈ ([0,1,2,3,4,20,21,23,29,30] : List Reg), c.keeps k = true) :
    q.loaded (.ofWords t mt) := by
  rcases h with ⟨h₀,h₁,h₂,h₃,h₄,h₂₀,h₂₁,h₂₃,h₂₉,h₃₀⟩
  unfold Query.loaded NatState.ofWords readings at *
  simp only [r.keepsReg (keep 0 (by decide)),r.keepsReg (keep 1 (by decide)),
    r.keepsReg (keep 2 (by decide)),r.keepsReg (keep 3 (by decide)),
    r.keepsReg (keep 4 (by decide)),r.keepsReg (keep 20 (by decide)),r.keepsReg (keep 21 (by decide)),
    r.keepsReg (keep 23 (by decide)),r.keepsReg (keep 29 (by decide)),r.keepsReg (keep 30 (by decide))]
  exact ⟨h₀,h₁,h₂,h₃,h₄,h₂₀,h₂₁,h₂₃,h₂₉,h₃₀⟩

private theorem cost_append {w : ℕ} (a b : List (TeamRAM.Event w)) :
    traceCost (a++b) = traceCost a + traceCost b := VPVNP.RAMBuckets.cost_append ..

private theorem same_memory {w : ℕ} {a b : Memory w} (h : readings a = readings b) : a = b := by
  funext k; exact Fin.ext (congrFun h k)

private theorem row_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (q : Query) (hz : 0 < q.Z) (s : Bank w) (m : Memory w) (h : q.loaded (.ofWords s m))
    (e : Incident) (ptr : ℕ) (hp : (s 24).val = ptr) (live : 0 < ptr)
    (dir : readings m (nodeAddr q.nodes ptr+1) = e.dir)
    (other : readings m (nodeAddr q.nodes ptr+2) = e.other)
    (width : readings m (nodeAddr q.nodes ptr+3) = e.width)
    (room : nodeAddr q.nodes ptr + 3 < 2^w) (lab : q.labels+e.other < 2^w)
    (mass : e.width*q.Z^2 < 2^w)
    (lo : (s 26).val + (q.weights (readings m) e).1 < 2^w)
    (hi : (s 27).val + (q.weights (readings m) e).2 < 2^w) :
    ∃ tr t, Runs pub macros scanStep s m tr t m ∧ traceCost tr ≤ 23 ∧
      q.loaded (.ofWords t m) ∧ (t 24).val = readings m (nodeAddr q.nodes ptr) ∧
      (t 26).val = (s 26).val + (q.weights (readings m) e).1 ∧
      (t 27).val = (s 27).val + (q.weights (readings m) e).2 := by
  let z := NatState.ofWords s m
  have hzload : q.loaded z := h
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₂₀,h₂₁,_,h₂₉,h₃₀⟩ := hzload
  change z.mem _ = _ at dir other width
  have hptr : z.reg 24 = ptr := hp
  have safe := readNode_safe w (readings pub) z h₂₀ h₃₀ (hptr ▸ live)
    (by simpa only [h₂₉,hptr] using room) (by simpa only [h₂₁,h₂₉,hptr,other] using lab)
  obtain ⟨gs,b,mb,read,rcost,he⟩ := readNode.runFixed pub macros s m safe
  obtain ⟨next,hd,ho,hw,hl,hm,_⟩ := readNode_eval (readings pub) z h₂₀ h₃₀
  rw [← he] at next hd ho hw hl hm
  have me : mb = m := same_memory hm
  subst mb
  rw [h₂₉,hptr] at next hd ho hw hl
  rw [h₂₁,other] at hl
  rw [dir] at hd
  rw [other] at ho
  rw [width] at hw
  have hb := stable read q h (by decide)
  obtain ⟨b₀,b₁,b₂,b₃,b₄,_⟩ := hb
  obtain ⟨u,edge,old,new,_⟩ := edgeContrib_run (pub := pub) (macros := macros) (m := m) b
    (by change 0 < (NatState.ofWords b m).reg 0; simpa only [b₀] using hz)
    (by change (NatState.ofWords b m).reg 8 * (NatState.ofWords b m).reg 0 ^ 2 < _; simpa only [hw,b₀] using mass)
  change (b 0).val = _ at b₀
  change (b 1).val = _ at b₁
  change (b 2).val = _ at b₂
  change (b 3).val = _ at b₃
  change (b 4).val = _ at b₄
  change (b 5).val = _ at hd
  change (b 6).val = _ at ho
  change (b 7).val = _ at hl
  change (b 8).val = _ at hw
  change (b 24).val = _ at next
  simp only [b₀,b₁,b₂,b₃,b₄,hd,ho,hl,hw] at old new
  have a : (u 9).val = (q.weights (readings m) e).1 := old
  have d : (u 10).val = (q.weights (readings m) e).2 := new
  have e26 : u 26 = s 26 := (edge.keepsReg (by decide)).trans (read.keepsReg (by decide))
  have e27 : u 27 = s 27 := (edge.keepsReg (by decide)).trans (read.keepsReg (by decide))
  have usafe : addWeights.fixedSafe w (readings pub) (.ofWords u m) := by
    simpa [addWeights, Code.fixedSafe, Code.fixedEval, Code.safeReadOnly, Code.evalNat,
      addressOpFits, NatState.ofWords, readings, Function.update, a,d,e26,e27] using And.intro lo hi
  obtain ⟨fs,t,mt,add,acost,ae⟩ := addWeights.runFixed pub macros u m usafe
  have mt' : mt = m := same_memory (congrArg NatState.mem ae)
  subst mt
  have values : (t 26).val = (s 26).val + (q.weights (readings m) e).1 ∧
      (t 27).val = (s 27).val + (q.weights (readings m) e).2 := by
    have eqr := congrArg NatState.reg ae
    simpa [addWeights, Code.fixedEval, Code.evalNat, addressOp, NatState.ofWords, readings,
      Function.update, a,d,e26,e27] using And.intro (congrFun eqr 26) (congrFun eqr 27)
  have rr : Runs pub macros scanStep s m _ t m := read.seq (edge.seq add)
  have ce := edge.deterministic_cost edgeContrib_deterministic
  simp only [List.length_replicate] at ce
  refine ⟨_,t,rr,?_,stable rr q h (by decide),?_,values⟩
  ·
    rw [cost_append,cost_append]
    change traceCost gs ≤ 12 at rcost
    change traceCost fs ≤ 2 at acost
    omega
  · rw [add.keepsReg (k := 24) (by decide),edge.keepsReg (k := 24) (by decide)]
    exact next

/-- The actual loop returns the sum of the old and new scaled contributions in
registers 26 and 27. Each visited node costs at most 24 ticks including its guard. -/
theorem scan_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (q : Query) (hz : 0 < q.Z) (s : Bank w) (m : Memory w) (h : q.loaded (.ofWords s m))
    {ptr : ℕ} {es : List Incident} (hp : (s 24).val = ptr)
    (chain : Chain (readings m) q.nodes ptr es) (room : q.room w (readings m) ptr es)
    (lo : (s 26).val + (q.sums (readings m) es).1 < 2^w)
    (hi : (s 27).val + (q.sums (readings m) es).2 < 2^w) :
    ∃ tr t, Runs pub macros scan s m tr t m ∧ traceCost tr ≤ 24*es.length+1 ∧
      (t 26).val = (s 26).val + (q.sums (readings m) es).1 ∧
      (t 27).val = (s 27).val + (q.sums (readings m) es).2 := by
  induction chain generalizing s with
  | nil =>
    have hz' := h.2.2.2.2.2.2.2.1
    exact ⟨_,s,.whileDone (show ¬ (s 23).val < (s 24).val by omega),by change 1 ≤ 24*0+1; decide,
      by simp [Query.sums], by simp [Query.sums]⟩
  | @cons ptr e es live hd ho hw _ ih =>
    rcases room with ⟨hr,hl,hm,rest⟩
    have sums : q.sums (readings m) (e::es) =
      ((q.weights (readings m) e).1+(q.sums (readings m) es).1,
       (q.weights (readings m) e).2+(q.sums (readings m) es).2) := by simp [Query.sums]
    rw [sums] at lo hi ⊢
    obtain ⟨gs,b,run,cost,loaded,next,old,new⟩ := row_run pub macros q hz s m h e ptr hp
      live hd ho hw hr hl hm (by omega) (by omega)
    obtain ⟨fs,t,tail,tc,t₁,t₂⟩ := ih b loaded next rest (by omega) (by omega)
    have zero : (s 23).val = 0 := h.2.2.2.2.2.2.2.1
    refine ⟨_,t,.whileStep (show (s 23).val < (s 24).val by omega) run tail,?_,by omega,by omega⟩
    change 1+traceCost (gs++fs) ≤ _
    rw [cost_append,List.length_cons,Nat.mul_succ]
    omega

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelISABins
section
/-! # Fixed ISA calculation of a cable or delivery bin in §8.1

Ordered cable bins occupy the first `Z²` positions in row-major order. The next
`Z` positions hold the delivery bins. Every numerator, including delivery, has
the common denominator `Z²`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM

/-- Dimensions and the six arrays used during the trial and commit passes. -/
structure Frame where
  /-- Alphabet size. -/
  Z : ℕ
  /-- Number of cells in public order. -/
  cells : ℕ
  /-- Output label array. -/
  labels : ℕ
  /-- One-based heads of the incident lists. -/
  heads : ℕ
  /-- Four-word incidence nodes. -/
  nodes : ℕ
  /-- Total delivery width per cell. -/
  demands : ℕ
  /-- Scaled ordered cable-bin means. -/
  cables : ℕ
  /-- Scaled delivery-bin means. -/
  data : ℕ

/-- Load the sparse layout already constructed in the public frame. -/
def Frame.decode (b : ℕ) (m : ℕ → ℕ) : Frame :=
  ⟨m (b+56),m (b+11),m (b+48),m (b+49),m (b+50),m (b+51),m (b+52),m (b+53)⟩

/-- The common 13 parameters preserved by all trials. -/
def params : List Reg := [0,19,20,21,23,28,29,30,34,35,36,38,39]

/-- Value of a fixed parameter register. -/
def Frame.param (p : Frame) : ℕ → ℕ
  | 0 => p.Z | 19 => p.cells | 20 => 1 | 21 => p.labels | 23 => 0
  | 28 => p.heads | 29 => p.nodes | 30 => 4 | 34 => p.demands | 35 => p.cables
  | 36 => p.data | 38 => p.Z^2 | 39 => p.Z^2+p.Z | _ => 0

/-- The common layout is in the physical register bank. -/
def Frame.loaded (p : Frame) (z : NatState) := ∀ k ∈ params, z.reg k = p.param k.val

/-- Register 37 ranges over all bins for the particular cell and label in 1 and 2. -/
def Frame.ready (p : Frame) (c v i : ℕ) (z : NatState) := p.loaded z ∧
  z.reg 1 = c ∧ z.reg 2 = v ∧ z.reg 37 = i

/-- Physical cache address for one bin ordinal. -/
def Frame.cacheAddr (p : Frame) (i : ℕ) := if i < p.Z^2 then p.cables+i else p.data+(i-p.Z^2)

/-- Cable query associated to a row-major bin. -/
def Frame.query (p : Frame) (c v i : ℕ) : Query :=
  ⟨p.Z,c,v,i/p.Z,i%p.Z,p.labels,p.nodes⟩

/-- Total contribution of the incident rows before and after assigning this label. -/
def Frame.incident (p : Frame) (c v i : ℕ) (m : ℕ → ℕ) (es : List Incident) : ℕ × ℕ :=
  if i < p.Z^2 then (p.query c v i).sums m es else
    let old := m (p.demands+c)*p.Z
    (old, if v = i-p.Z^2 then old*p.Z else 0)

/-- The linked list has this physical image, the probes are in address space,
and the scaled incident masses fit the selected word width. -/
def Frame.room (p : Frame) (w c v i : ℕ) (m : ℕ → ℕ) (es : List Incident) : Prop :=
  0 < p.Z ∧ p.cacheAddr i < 2^w ∧
  (if i < p.Z^2 then
     let q := p.query c v i
     let ptr := m (p.heads+c)
     p.heads+c < 2^w ∧ Chain m p.nodes ptr es ∧ q.room w m ptr es ∧
       (q.sums m es).1 < 2^w ∧ (q.sums m es).2 < 2^w
   else p.demands+c < 2^w ∧ m (p.demands+c)*p.Z^2 < 2^w)

/-- Compute both indices, fetch the head, and clear the incident sum registers. -/
def cableStart : Code := .block [.binary .div 3 37 0, .binary .mod 4 37 0,
  .binary .add 31 35 37, .binary .add 25 28 1, .load 24 25, .copy 26 23, .copy 27 23]

/-- A data bin needs one aggregated data word and no traversal. -/
def dataBin : Code := .block [.binary .sub 3 37 38, .binary .add 31 36 3,
  .binary .add 25 34 1, .load 26 25, .binary .mul 26 26 0,
  .ifEq 2 3 (.binary .mul 27 26 0) (.copy 27 23)]

/-- Obtain a true cache address and the two sums of its incident contributions. -/
def binContrib : Code := .ifLt 37 38 (.seq cableStart scan) dataBin

/-- The per-bin scan is deterministic and read-only. -/
theorem binContrib_deterministic : binContrib.deterministic = true := by decide

/-- Parameters and the surrounding loop cursors survive each bin. -/
theorem binContrib_keeps : ∀ k ∈ params ++ [1,2,16,17,18,37], binContrib.keeps k = true := by decide

private theorem cable_start (p : Frame) (w c v i : ℕ) (z : NatState) (pub : Arg → ℕ)
    (h : p.ready c v i z) (hz : 0 < p.Z) (hc : i < p.Z^2)
    (addr : p.cacheAddr i < 2^w) (head : p.heads+c < 2^w) :
    let t := cableStart.fixedEval pub z
    cableStart.fixedSafe w pub z ∧ (p.query c v i).loaded t ∧ t.reg 31 = p.cacheAddr i ∧
      t.reg 24 = z.mem (p.heads+c) ∧ t.reg 26 = 0 ∧ t.reg 27 = 0 ∧ t.mem = z.mem := by
  obtain ⟨l,h₁,h₂,h₃₇⟩ := h
  have h₀ := l 0 (by decide)
  have h₂₀ := l 20 (by decide)
  have h₂₁ := l 21 (by decide)
  have h₂₃ := l 23 (by decide)
  have h₂₈ := l 28 (by decide)
  have h₂₉ := l 29 (by decide)
  have h₃₀ := l 30 (by decide)
  have h₃₅ := l 35 (by decide)
  simp [Frame.param] at h₀ h₂₀ h₂₁ h₂₃ h₂₈ h₂₉ h₃₀ h₃₅
  simp [Frame.cacheAddr,hc] at addr
  simp [cableStart, Code.block, Code.fixedSafe, Code.fixedEval, Code.evalNat, Code.safeReadOnly,
    addressOp, addressOpFits, Function.update, Frame.query, Frame.cacheAddr, Query.loaded,
    h₀,h₁,h₂,h₂₀,h₂₁,h₂₃,h₂₈,h₂₉,h₃₀,h₃₅,h₃₇,hz,hc,head,addr]

private theorem data_bin (p : Frame) (w c v i : ℕ) (z : NatState) (pub : Arg → ℕ)
    (h : p.ready c v i z) (hz : 0 < p.Z) (hc : ¬ i < p.Z^2) (es : List Incident)
    (addr : p.cacheAddr i < 2^w) (dat : p.demands+c < 2^w)
    (fit : z.mem (p.demands+c)*p.Z^2 < 2^w) :
    let t := dataBin.fixedEval pub z
    dataBin.fixedSafe w pub z ∧ t.reg 31 = p.cacheAddr i ∧ t.reg 26 = (p.incident c v i z.mem es).1 ∧
      t.reg 27 = (p.incident c v i z.mem es).2 ∧ t.mem = z.mem := by
  obtain ⟨l,h₁,h₂,h₃₇⟩ := h
  have h₀ := l 0 (by decide)
  have h₂₃ := l 23 (by decide)
  have h₃₄ := l 34 (by decide)
  have h₃₆ := l 36 (by decide)
  have h₃₈ := l 38 (by decide)
  simp [Frame.param] at h₀ h₂₃ h₃₄ h₃₆ h₃₈
  simp [Frame.cacheAddr,hc] at addr
  rw [pow_two, ← Nat.mul_assoc] at fit
  have partFit := (Nat.le_mul_of_pos_right _ hz).trans_lt fit
  by_cases hv : v = i - p.Z^2 <;>
    simp [dataBin, Code.block, Code.fixedSafe, Code.fixedEval, Code.evalNat, Code.safeReadOnly,
      addressOp, addressOpFits, Function.update, Frame.incident,Frame.cacheAddr,
      h₀,h₁,h₂,h₂₃,h₃₄,h₃₆,h₃₇,h₃₈,hc,hv,le_of_not_gt hc,addr,dat,partFit,fit]

/-- One complete physical bin calculation returns both scaled sums and the correct
cache address. Its only nonconstant work is a walk along this cell's incidence list. -/
theorem binContrib_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (p : Frame) (c v i : ℕ) (s : Bank w) (m : Memory w) (es : List Incident)
    (ready : p.ready c v i (.ofWords s m)) (room : p.room w c v i (readings m) es) :
    ∃ tr t, Runs pub macros binContrib s m tr t m ∧ traceCost tr ≤ 24*es.length+12 ∧
      (t 31).val = p.cacheAddr i ∧ (t 26).val = (p.incident c v i (readings m) es).1 ∧
      (t 27).val = (p.incident c v i (readings m) es).2 := by
  obtain ⟨hz,addr,space⟩ := room
  have h₃₇ : (s 37).val = i := ready.2.2.2
  have h₃₈ : (s 38).val = p.Z^2 := ready.1 38 (by decide)
  by_cases hc : i < p.Z^2
  · have guard : s 37 < s 38 := show (s 37).val < (s 38).val by omega
    simp only [hc,ite_true] at space
    obtain ⟨head,chain,fit,lo,hi⟩ := space
    obtain ⟨safe,qload,h31,ptr,h26,h27,hm⟩ := cable_start p w c v i _ (readings pub) ready hz hc addr head
    obtain ⟨gs,b,mb,start,cs,he⟩ := cableStart.runFixed pub macros s m safe
    rw [← he] at qload h31 ptr h26 h27 hm
    have hmem : mb = m := funext fun k => Fin.ext (congrFun hm k)
    subst mb
    change (b 26).val = 0 at h26
    change (b 27).val = 0 at h27
    obtain ⟨fs,t,run,cost,a,d⟩ := scan_run pub macros (p.query c v i) hz b m qload ptr chain fit
      (by simpa [h26] using lo) (by simpa [h27] using hi)
    refine ⟨_,t,.ifLt (by simpa [guard] using start.seq run),?_,?_,?_,?_⟩
    · change 1 + traceCost (gs++fs) ≤ _
      rw [show traceCost (gs++fs) = traceCost gs + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
      change traceCost gs ≤ 7 at cs
      omega
    · rw [run.keepsReg (k := 31) (by decide)]; exact h31
    · simpa [Frame.incident,hc,h26] using a
    · simpa [Frame.incident,hc,h27] using d
  · have guard : ¬ s 37 < s 38 := show ¬ (s 37).val < (s 38).val by omega
    simp only [hc,ite_false] at space
    obtain ⟨safe,h31,h26,h27,hm⟩ := data_bin p w c v i _ (readings pub) ready hz hc es addr space.1 space.2
    obtain ⟨gs,t,mt,run,cost,he⟩ := dataBin.runFixed pub macros s m safe
    rw [← he] at h31 h26 h27 hm
    have hmem : mt = m := funext fun k => Fin.ext (congrFun hm k)
    subst mt
    refine ⟨_,t,.ifLt (by simpa [guard] using run),?_,h31,h26,h27⟩
    change 1 + traceCost gs ≤ _
    change traceCost gs ≤ 8 at cost
    omega

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelTrafficRead
section
/-! # Reading the incident bin subtotals from the actual label directory

The native edge test consults an opposite cell's stored label precisely when it precedes the
current cell. Incoming data uses its aggregated cell word. The following identities account
for every affected row, in either cable orientation, with the common `Z²` denominator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open Cube Cube.MeanChoice Cube.LabelIndex Finset
open scoped BigOperators

variable {n z : ℕ}

private def side (after : Bool) (ab : ℕ × ℕ) := if after then ab.2 else ab.1

private def oneQuery (c : Fin n) (v u t : Fin (z+1)) (lab nodes : ℕ) : Query :=
  ⟨z+1,c.val,v.val,u.val,t.val,lab,nodes⟩

private theorem one_weight (s : Finset (Fin n)) (x : Fin n → Fin (z+1)) (c o : Fin n)
    (v u t : Fin (z+1)) (lab nodes dir w : ℕ) (m : ℕ → ℕ) (hc : c ∉ s) (ho : o ≠ c)
    (prior : o ∈ s ↔ o < c) (read : o < c → m (lab+o.val) = (x o).val) (after : Bool) :
    side after ((oneQuery c v u t lab nodes).weights m ⟨dir,o.val,w⟩) =
      rowNat (if after then insert c s else s) (if after then Function.update x c v else x)
        (.inl (u,t)) (orientedCable dir c o w) := by
  have h := edgeContrib_rows s x c o v u t dir w hc ho prior
  have old : edgeBefore (z+1) c.val o.val (m (lab+o.val)) (if dir = 0 then t.val else u.val) w =
      edgeBefore (z+1) c.val o.val (x o).val (if dir = 0 then t.val else u.val) w := by
    by_cases hp : o < c
    · rw [read hp]
    · simp only [edgeBefore,(show ¬o.val < c.val from hp),ite_false]
  cases after
  · simpa only [side,Bool.false_eq_true,ite_false,Query.weights,oneQuery,old] using h.1
  · simpa only [side,ite_true,Query.weights,oneQuery,old] using h.2

private theorem one_atCell (e : Cable) (hs : e.src < n) (hd : e.dst < n) (c : Fin n)
    (s : Finset (Fin n)) (x : Fin n → Fin (z+1)) (v u t : Fin (z+1)) (lab nodes : ℕ) (m : ℕ → ℕ)
    (prior : ∀ o, o ∈ s ↔ o < c) (read : ∀ o : Fin n, o < c → m (lab+o.val) = (x o).val)
    (after : Bool) :
    e.atCell c.val (fun i => side after ((oneQuery c v u t lab nodes).weights m i)) =
      if touches c (e.traffic hs hd) then
        rowNat (if after then insert c s else s) (if after then Function.update x c v else x)
          (.inl (u,t)) (e.traffic hs hd) else 0 := by
  let a : Fin n := ⟨e.src,hs⟩
  let b : Fin n := ⟨e.dst,hd⟩
  have hc : c ∉ s := (prior c).not.mpr (lt_irrefl c)
  by_cases hsame : e.src = e.dst
  · simp [Cable.atCell,Cable.traffic,liveWidth,hsame,rowNat]
  by_cases ha : a = c
  · subst c
    have hb : b ≠ a := fun h => hsame (congrArg Fin.val h).symm
    have h := one_weight s x a b v u t lab nodes 0 e.width m hc hb (prior b) (read b) after
    simpa [Cable.atCell,Cable.traffic,liveWidth,orientedCable,touches,a,b,hsame] using h
  by_cases hb : b = c
  · subst c
    have h := one_weight s x b a v u t lab nodes 1 e.width m hc ha (prior a) (read a) after
    simpa [Cable.atCell,Cable.traffic,liveWidth,orientedCable,touches,a,b,hsame,Ne.symm hsame] using h
  · have ha' : c.val ≠ e.src := fun h => ha (Fin.ext h.symm)
    have hb' : c.val ≠ e.dst := fun h => hb (Fin.ext h.symm)
    simp [Cable.atCell,hsame,ha',hb',Cable.traffic,touches,Fin.ext_iff,Ne.symm ha',Ne.symm hb']

private theorem cable_side (l : Layout) (before : ℕ → ℕ) (ep : Endpoints l before) (m : ℕ → ℕ)
    (c : Fin l.cells) (s : Finset (Fin l.cells)) (x : Fin l.cells → Fin (z+1)) (v u t : Fin (z+1))
    (lab nodes : ℕ) (prior : ∀ o, o ∈ s ↔ o < c)
    (read : ∀ o : Fin l.cells, o < c → m (lab+o.val) = (x o).val) (after : Bool) :
    ((incidents (cableAt l before) c.val l.cableCount).map
      (fun i => side after ((oneQuery c v u t lab nodes).weights m i))).sum =
      incidentSum (fromTables l before ep) c (if after then insert c s else s)
        (if after then Function.update x c v else x) (.inl (u,t)) := by
  rw [incidents_sum,incidentSum,sum_filter,Fintype.sum_sum_type]
  conv_rhs => rhs; equals 0 =>
    apply sum_eq_zero
    intro j _
    split_ifs <;> rfl
  rw [add_zero]
  apply sum_congr rfl
  intro i _
  exact one_atCell (cableAt l before i) (ep.cables i i.isLt).1
    (ep.cables i i.isLt).2 c s x v u t lab nodes m prior read after

/-- Old and new cable subtotals from the actual indexed incident list. -/
theorem cable_subtotals (l : Layout) (before : ℕ → ℕ) (ep : Endpoints l before) (m : ℕ → ℕ)
    (c : Fin l.cells) (s : Finset (Fin l.cells)) (x : Fin l.cells → Fin (z+1)) (v u t : Fin (z+1))
    (lab nodes : ℕ) (prior : ∀ o, o ∈ s ↔ o < c)
    (read : ∀ o : Fin l.cells, o < c → m (lab+o.val) = (x o).val) :
    (Query.mk (z+1) c.val v.val u.val t.val lab nodes).sums m (incidents (cableAt l before) c.val l.cableCount) =
      (incidentSum (fromTables l before ep) c s x (.inl (u,t)),
       incidentSum (fromTables l before ep) c (insert c s) (Function.update x c v) (.inl (u,t))) := by
  apply Prod.ext
  · exact cable_side l before ep m c s x v u t lab nodes prior read false
  · exact cable_side l before ep m c s x v u t lab nodes prior read true

/-- The summed delivery rows in one bin use exactly the per-cell data word written during indexing. -/
theorem data_subtotal (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) (c : Fin l.cells)
    (s : Finset (Fin l.cells)) (x : Fin l.cells → Fin (z+1)) (u : Fin (z+1)) :
    incidentSum (fromTables l m ep) c s x (.inr u) =
      sumWidth (fun i => if (deliveryAt l m i).1 = c.val then (deliveryAt l m i).2 else 0) l.deliveryCount *
        (z+1)*factor s x c u := by
  rw [incidentSum,Finset.sum_filter,Fintype.sum_sum_type]
  conv_lhs => lhs; equals 0 =>
    apply sum_eq_zero
    intro i _
    split_ifs <;> rfl
  rw [zero_add,sumWidth_eq_fin,Finset.sum_mul,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  let a : Fin l.cells := ⟨(deliveryAt l m i).1,ep.deliveries i i.isLt⟩
  change (if a = c then (deliveryAt l m i).2*(z+1)*factor s x a u else 0) = _
  by_cases h : a = c
  · have e := congrArg Fin.val h
    change (deliveryAt l m i).1 = c.val at e
    rw [h,ite_eq_left rfl,ite_eq_left e]
  · have e : (deliveryAt l m i).1 ≠ c.val := fun eq => h (Fin.ext eq)
    rw [ite_eq_right h,ite_eq_right e]; simp

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.LabelIndexTrialRoom
section
/-! # Space and width bounds for all linked scans of the sparse directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA.LabelTrial

/-- Scoring and committing consume exactly the arrays constructed by initialization. -/
def Layout.trialFrame (l : Layout) (labels : ℕ) : Frame :=
  ⟨l.labels,l.cells,labels,l.heads,l.nodes,l.data,l.cableMean,l.dataMean⟩

/-- The frame decoders for the constructor and consumer agree definitionally. -/
theorem trialFrame_decode (b : ℕ) (m : ℕ → ℕ) :
    (layout b m).trialFrame (m (b+48)) = Frame.decode b m := rfl

/-- Every opposite endpoint in the scan is a cell and the sum of the widths at
a cell is bounded by the sum of the original cable widths. -/
theorem incidents_bounded (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) (c : ℕ)
    {j : ℕ} (hj : j ≤ l.cableCount) :
    let es := incidents (cableAt l m) c j
    (∀ e ∈ es, e.other < l.cells) ∧ (es.map Incident.width).sum ≤ sumWidth (Cable.width ∘ cableAt l m) j := by
  induction j with
  | zero => simp [incidents,sumWidth]
  | succ j ih =>
    have old := ih (Nat.le_of_succ_le hj)
    have ⟨hs,hd⟩ := ep.cables j hj
    dsimp only at old ⊢
    by_cases eq : (cableAt l m j).src = (cableAt l m j).dst
    · simp only [incidents,Cable.prepend,ite_eq_left eq,sumWidth,Function.comp_apply]
      exact ⟨old.1,old.2.trans (Nat.le_add_right ..)⟩
    · by_cases src : c = (cableAt l m j).src <;> by_cases dst : c = (cableAt l m j).dst
      · exact (eq (src.symm.trans dst)).elim
      · simp only [incidents,Cable.prepend,ite_eq_right eq,ite_eq_left src,ite_eq_right dst,
          List.forall_mem_cons,List.map_cons,List.sum_cons,sumWidth,Function.comp_apply]
        exact ⟨⟨hd,old.1⟩,by omega⟩
      · simp only [incidents,Cable.prepend,ite_eq_right eq,ite_eq_right src,ite_eq_left dst,
          List.forall_mem_cons,List.map_cons,List.sum_cons,sumWidth,Function.comp_apply]
        exact ⟨⟨hs,old.1⟩,by omega⟩
      · simp only [incidents,Cable.prepend,ite_eq_right eq,ite_eq_right src,ite_eq_right dst,sumWidth]
        exact ⟨old.1,old.2.trans (Nat.le_add_right ..)⟩

private theorem weight_bounds (q : Query) (m : ℕ → ℕ) (e : Incident) (hz : 0 < q.Z) :
    (q.weights m e).1 ≤ e.width*q.Z^2 ∧ (q.weights m e).2 ≤ e.width*q.Z^2 := by
  let f := if e.dir = 0 then q.dst else q.src
  let old := edgeBefore q.Z q.cell e.other (m (q.labels+e.other)) f e.width
  have lo : old ≤ e.width*q.Z := by
    dsimp [old,edgeBefore]
    split
    · split <;> first | exact Nat.zero_le _ | exact le_rfl
    · exact Nat.le_mul_of_pos_right _ hz
  have bigger := Nat.le_mul_of_pos_right (e.width*q.Z) hz
  rw [pow_two, ← Nat.mul_assoc]
  refine ⟨lo.trans bigger,?_⟩
  change edgeAfter q.Z q.cand _ old ≤ _
  unfold edgeAfter
  split_ifs <;> first | exact Nat.mul_le_mul_right _ lo | exact Nat.zero_le _

/-- Every prefix and full incidence sum fits once the width sum scaled by `Z²` fits. -/
theorem sums_le (q : Query) (m : ℕ → ℕ) (es : List Incident) (hz : 0 < q.Z) :
    (q.sums m es).1 ≤ (es.map Incident.width).sum*q.Z^2 ∧
    (q.sums m es).2 ≤ (es.map Incident.width).sum*q.Z^2 := by
  induction es with
  | nil => simp [Query.sums]
  | cons e es ih =>
    simp only [Query.sums,List.map_cons,List.sum_cons,Nat.add_mul] at ih ⊢
    have both := weight_bounds q m e hz
    exact ⟨Nat.add_le_add both.1 ih.1,Nat.add_le_add both.2 ih.2⟩

/-- All native probes and row products along a linked list fit the allocated word. -/
theorem Linked.queryRoom {m : ℕ → ℕ} (q : Query) {bound ptr : ℕ} {es : List Incident}
    (h : Linked m q.nodes bound ptr es) (w cells : ℕ) (nodes : q.nodes+4*bound ≤ 2^w)
    (labels : q.labels+cells ≤ 2^w) (other : ∀ e ∈ es, e.other < cells)
    (width : (es.map Incident.width).sum*q.Z^2 < 2^w) : q.room w m ptr es := by
  induction es generalizing ptr with
  | nil => trivial
  | cons e es ih =>
    have own := other e (by simp)
    have cap := h.2.1
    have live := h.1
    simp only [List.map_cons,List.sum_cons,Nat.add_mul] at width
    refine ⟨?_,by omega,by omega,ih h.2.2.2.2.2 (fun b hb => other b (by simp [hb])) (by omega)⟩
    unfold nodeAddr; omega

/-- Across arbitrary trials and commits the label and mean words can change.
Agreement on the heads, linked nodes and per-cell delivery widths is sufficient
for all remaining address and overflow guards. -/
theorem frame_room {l : Layout} {m : ℕ → ℕ} {a : Acc}
    (view : View l m a l.cells l.cableCount l.deliveryCount (l.labels*l.labels) l.labels)
    (al : Allocated l) (ep : Endpoints l m) (t : ℕ → ℕ) (labelBase w c v i : ℕ)
    (hz : 0 < l.labels) (hc : c < l.cells) (hi : i < l.labels^2+l.labels)
    (heads : t (l.heads+c) = a.mem (l.heads+c))
    (nodes : ∀ x, l.nodes ≤ x → x < l.nodes+8*l.cableCount → t x = a.mem x)
    (data : t (l.data+c) = a.mem (l.data+c)) (addr : l.dataMean+l.labels ≤ 2^w)
    (labs : labelBase+l.cells ≤ 2^w)
    (cw : sumWidth (Cable.width ∘ cableAt l m) l.cableCount*l.labels^2 < 2^w)
    (dw : sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount*l.labels^2 < 2^w) :
    (l.trialFrame labelBase).room w c v i t (incidents (cableAt l m) c l.cableCount) := by
  let es := incidents (cableAt l m) c l.cableCount
  have hh := al.heads
  have hn := al.nodes
  have hd := al.data
  have hb := al.cableMean
  have link : Linked t l.nodes (2*l.cableCount) (t (l.heads+c)) es := by
    rw [heads]; exact (view.lists c hc).copy le_rfl (fun x hx hy => nodes x hx (by omega))
  obtain ⟨other,widths⟩ := incidents_bounded l m ep c le_rfl
  have mass := (Nat.mul_le_mul_right (l.labels^2) widths).trans_lt cw
  have de := view.data c hc
  have demand := sumWidth_le (f := fun j => if (deliveryAt l m j).1 = c then (deliveryAt l m j).2 else 0)
    (g := Prod.snd ∘ deliveryAt l m) (i := l.deliveryCount) le_rfl
    (fun _ _ => by simp only [Function.comp_apply]; split <;> omega)
  let p := l.trialFrame labelBase
  let q := p.query c v i
  change p.room w c v i t es
  have square : l.labels*l.labels = l.labels^2 := (pow_two _).symm
  refine ⟨hz,?_,?_⟩
  · change (if i < l.labels^2 then l.cableMean+i else l.dataMean+(i-l.labels^2)) < 2^w
    split <;> omega
  · change if i < l.labels^2 then l.heads+c < 2^w ∧ Chain t l.nodes (t (l.heads+c)) es ∧
      q.room w t (t (l.heads+c)) es ∧ (q.sums t es).1 < 2^w ∧ (q.sums t es).2 < 2^w
      else l.data+c < 2^w ∧ t (l.data+c)*l.labels^2 < 2^w
    split
    · have sum := sums_le q t es hz
      exact ⟨by omega,link.chain,link.queryRoom q w l.cells (show l.nodes+4*(2*l.cableCount) ≤ 2^w by omega)
        labs other mass,sum.1.trans_lt mass,sum.2.trans_lt mass⟩
    · rw [data,de]
      exact ⟨by omega,(Nat.mul_le_mul_right _ demand).trans_lt dw⟩

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamNativeLayout
section
/-! # Memory intervals of the sparse group assignment pass -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamNative

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Public counts and the three array base addresses. There are `r+1` teams. -/
structure Layout where
  /-- Team count minus one. -/
  r : ℕ
  /-- Number of symbol groups in the selected coordinate. -/
  groups : ℕ
  /-- Input joint weight of each group. -/
  weights : ℕ
  /-- Writable total for each team. -/
  totals : ℕ
  /-- Writable selected team for each group. -/
  owners : ℕ

/-- Register values kept throughout the two counted loops. -/
structure Layout.Ready (l : Layout) (z : NatState) : Prop where
  zeroReg : z.reg 0 = 0
  oneReg : z.reg 1 = 1
  teamCount : z.reg 3 = l.r+1
  groupCount : z.reg 4 = l.groups
  weightBase : z.reg 5 = l.weights
  totalBase : z.reg 6 = l.totals
  ownerBase : z.reg 7 = l.owners

/-- Equalities on the fixed low registers preserve the public layout. -/
theorem Layout.Ready.congr {l : Layout} {a b : NatState} (h : l.Ready a)
    (he : ∀ j : Reg, j.val < 8 → b.reg j = a.reg j) : l.Ready b :=
  ⟨(he 0 (by decide)).trans h.zeroReg,(he 1 (by decide)).trans h.oneReg,
    (he 3 (by decide)).trans h.teamCount,(he 4 (by decide)).trans h.groupCount,
    (he 5 (by decide)).trans h.weightBase,(he 6 (by decide)).trans h.totalBase,
    (he 7 (by decide)).trans h.ownerBase⟩

/-- Actual word bounds and separation of the input and output intervals. -/
structure Layout.Allocated (l : Layout) (w : ℕ) : Prop where
  weightsFit : ∀ i < l.groups, l.weights+i < 2^w
  totalsFit : ∀ j : Fin (l.r+1), l.totals+j.val < 2^w
  ownersFit : ∀ i < l.groups, l.owners+i < 2^w
  weightsTotals : ∀ i < l.groups, ∀ j : Fin (l.r+1), l.weights+i ≠ l.totals+j.val
  weightsOwners : ∀ i < l.groups, ∀ k < l.groups, l.weights+i ≠ l.owners+k
  ownersTotals : ∀ i < l.groups, ∀ j : Fin (l.r+1), l.owners+i ≠ l.totals+j.val

/-- Memory outside the two writable intervals retains every original word. -/
def Layout.Preserves (l : Layout) (orig mem : ℕ → ℕ) : Prop :=
  ∀ a, (∀ j : Fin (l.r+1), a ≠ l.totals+j.val) → (∀ i < l.groups, a ≠ l.owners+i) →
    mem a = orig a

/-- Prefix semantics of the native group pass. -/
structure Tables (l : Layout) (ws orig : ℕ → ℕ) (k : ℕ) (mem : ℕ → ℕ) : Prop where
  totals : ∀ j : Fin (l.r+1), mem (l.totals+j.val) = loads l.r ws k j
  owners : ∀ i < k, mem (l.owners+i) = (owner l.r ws i).val
  other : l.Preserves orig mem

/-- Two writes of the native commit step, to the owner cell and then the total. -/
def commitWords (l : Layout) (ws : ℕ → ℕ) (k : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  let j := owner l.r ws k
  Function.update (Function.update mem (l.owners+k) j.val)
    (l.totals+j.val) (loads l.r ws k j + ws k)

/-- The native two-store commit realizes the next prefix of the greedy assignment. -/
theorem Tables.commit {l : Layout} {ws orig mem : ℕ → ℕ} {w k : ℕ}
    (t : Tables l ws orig k mem) (al : l.Allocated w) (hk : k < l.groups) :
    Tables l ws orig (k+1) (commitWords l ws k mem) := by
  let j := owner l.r ws k
  constructor
  · intro i
    by_cases h : i = j
    · subst i
      simp [commitWords, loads, owner, j]
    · have ht : l.totals+i.val ≠ l.totals+j.val := by
        intro he
        exact h (Fin.ext (Nat.add_left_cancel he))
      have hw := (al.ownersTotals k hk i).symm
      change Function.update (Function.update mem (l.owners+k) j.val)
        (l.totals+j.val) (loads l.r ws k j + ws k) (l.totals+i.val) =
        Function.update (loads l.r ws k) j (loads l.r ws k j + ws k) i
      rw [Function.update_of_ne ht, Function.update_of_ne hw, Function.update_of_ne h]
      exact t.totals i
  · intro i hi
    have ht := al.ownersTotals i (by omega) j
    rw [commitWords,Function.update_of_ne ht]
    by_cases he : i = k
    · subst i
      simp
    · rw [Function.update_of_ne (show l.owners+i ≠ l.owners+k by omega)]
      exact t.owners i (by omega)
  · intro a ht ho
    rw [commitWords,Function.update_of_ne (ht j),Function.update_of_ne (ho k hk)]
    exact t.other a ht ho

end Cube.TeamNative

end BorderVNP
end Computability
end OAI
end
