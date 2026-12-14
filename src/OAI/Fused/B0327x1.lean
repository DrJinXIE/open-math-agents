-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0327x0
import OAI.Fused.B0265
import OAI.Fused.B0255x3
import OAI.Fused.B0300x0
import OAI.Fused.B0248x0
import OAI.Fused.B0307x1
import OAI.Fused.B0307x2
import OAI.Fused.B0254

-- SOURCE OAI.Computability.BorderVNP.PackedReportWriterRun
section
/-! # Exact execution of the supplemental report-row writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.Writer

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM CellSparse
open private push_eval push_safe from OAI.Fused.B0327x0

/-- The input count and relative lane words actually read from the decoded sidecar. -/
def Frame.input (f : Frame) (n : ℕ) (rel : ℕ → ℕ) (m : ℕ → ℕ) : Prop :=
  m f.side = n ∧ ∀ i < n, m (f.side+3*(i+1)) = rel i

private structure Scan (f : Frame) (m₀ : ℕ → ℕ) (rel : ℕ → ℕ) (n i : ℕ) (z : NatState) : Prop where
  fixed : f.static z
  useLane : z.reg 24 = f.useStart+i*f.copies
  output : z.reg 28 = f.dst+9*i
  recordCount : z.reg 29 = f.previousRows+i
  index : z.reg 40 = i
  bound : z.reg 41 = n
  one : z.reg 42 = 1
  zero : z.reg 43 = 0
  three : z.reg 44 = 3
  image : z.mem = write m₀ f.dst ((f.rows rel i).flatMap Packet.record)

private theorem initial (pub : Arg → ℕ) (f : Frame) (w n : ℕ) (rel : ℕ → ℕ)
    (fit : f.Fits w n rel) (z : NatState) (loaded : f.loaded z) (supplied : f.input n rel z.mem) :
    setup.fixedSafe w pub z ∧ Scan f z.mem rel n 0 (setup.fixedEval pub z) := by
  obtain ⟨⟨h19,h20,h21,h25,h26,h27⟩,h24,h28,h29⟩ := loaded
  have hd := fit.dst_end
  have hn := supplied.1
  have hw : w ≠ 0 := by rintro rfl; simp at hd
  constructor
  · simp [setup,Code.block,Code.fixedSafe,Code.safeReadOnly,hw]; omega
  · constructor <;>
      simp [Frame.static,setup,Code.block,Code.fixedEval,Code.evalNat,Function.update,
        h19,h20,h21,h25,h26,h27,h24,h28,h29,hn,Frame.rows,write]

private theorem iteration (pub : Arg → ℕ) (f : Frame) (w n : ℕ) (m₀ rel : ℕ → ℕ)
    (fit : f.Fits w n rel) (supplied : f.input n rel m₀) (i : ℕ) (hi : i < n)
    (z : NatState) (h : Scan f m₀ rel n i z) :
    body.fixedSafe w pub z ∧ Scan f m₀ rel n (i+1) (body.fixedEval pub z) := by
  obtain ⟨h19,h20,h21,h25,h26,h27⟩ := h.fixed
  have hsep : f.side+3*(i+1) < f.dst ∨
      f.dst+((f.rows rel i).flatMap Packet.record).length ≤ f.side+3*(i+1) := by
    rw [f.rows_words_length]
    rcases fit.disjoint with hdis | hdis <;> omega
  have hread : z.mem (f.side+3*(i+1)) = rel i := by
    rw [h.image,write_outside _ _ _ _ hsep]
    exact supplied.2 i hi
  have haddr := fit.side_end
  have hrow := fit.row_base i hi
  have hout := fit.dst_end
  have hcnt := fit.count_end
  have huse := fit.use_end
  have hmul : (i+1)*f.copies ≤ n*f.copies := Nat.mul_le_mul_right _ hi
  rw [Nat.succ_mul] at hmul
  let a := readLane.fixedEval pub z
  have ar : a.reg = Function.update (Function.update z.reg 45 (f.side+3*(i+1))) 46 (f.base+rel i) := by
    simp [a,readLane,Code.block,Code.fixedEval,Code.evalNat,addressOp,Function.update_idem,
      h.index,h.one,h.three,h20,h25,Nat.mul_comm (i+1) 3,hread]
  have am : a.mem = z.mem := rfl
  have au : a.reg 42 = 1 := by simp [ar,h.one]
  have ao : a.reg 28 = f.dst+9*i := by simp [ar,h.output]
  have aw : equalRegs.map a.reg = Packet.record (f.equalRow i (rel i)) := by
    simp [equalRegs,ar,h21,h26,h.one,h.useLane,Frame.equalRow,Packet.record,Packet.port,stagedPort,usePort]
  let b := (push equalRegs).fixedEval pub a
  have be : b = ⟨Function.update a.reg 28 (f.dst+9*i+9),
      write z.mem (f.dst+9*i) (Packet.record (f.equalRow i (rel i)))⟩ := by
    rw [show b = _ from push_eval pub a equalRegs au (by decide),aw,am,ao]
    rfl
  constructor
  · change readLane.fixedSafe w pub z ∧ (push equalRegs).fixedSafe w pub a ∧ advance.fixedSafe w pub b
    refine ⟨?_,push_safe pub w a equalRegs au (by rw [ao]; change _+9 < _; omega),?_⟩
    · simp [readLane,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,
        addressOp,Function.update,h.index,h.one,h.three,h20,h25,Nat.mul_comm (i+1) 3,hread]
      omega
    · simp [advance,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,
        addressOp,Function.update,be,ar,h.useLane,h21,h.recordCount,h.one,h.index]
      omega
  · change Scan f m₀ rel n (i+1) (advance.fixedEval pub b)
    constructor <;>
      simp [advance,Code.block,Code.fixedEval,Code.evalNat,addressOp,be,ar,Function.update,
        Frame.static,h19,h20,h21,h25,h26,h27,h.useLane,h.recordCount,h.index,h.bound,h.one,h.zero,
        h.three,Frame.rows,List.flatMap_append,write_append,f.rows_words_length,h.image,
        Nat.succ_mul,Nat.add_assoc]
    omega

/-- Observable registers and memory after writing the whole packet. -/
structure Frame.Result (f : Frame) (n : ℕ) (rel m₀ : ℕ → ℕ) (z : NatState) : Prop where
  /-- The use cursor advances by the number of sources times the bundle multiplicity. -/
  useLane : z.reg 24 = f.useStart+n*f.copies
  /-- Nine words per equality and six for the final zero record. -/
  output : z.reg 28 = f.dst+9*n+6
  /-- One binding for each listed position and one for the unused suffix. -/
  count : z.reg 29 = f.previousRows+n+1
  /-- The entire resulting word memory, including all addresses outside the packet. -/
  image : z.mem = write m₀ f.dst (((f.rows rel n)++[f.zeroRow n]).flatMap Packet.record)

private theorem finalStep (pub : Arg → ℕ) (f : Frame) (w n : ℕ) (m₀ rel : ℕ → ℕ)
    (fit : f.Fits w n rel) (z : NatState) (h : Scan f m₀ rel n n z) :
    finish.fixedSafe w pub z ∧ f.Result n rel m₀ (finish.fixedEval pub z) := by
  obtain ⟨h19,_,h21,h25,h26,h27⟩ := h.fixed
  let a := tailLane.fixedEval pub z
  have ar : a.reg = Function.update (Function.update z.reg 47 (f.cap-n)) 46 (f.base+(f.orig+n)) := by
    simp [a,tailLane,Code.block,Code.fixedEval,Code.evalNat,addressOp,Function.update_idem,
      h19,h25,h27,h.bound]
  have am : a.mem = z.mem := rfl
  have au : a.reg 42 = 1 := by simp [ar,h.one]
  have ao : a.reg 28 = f.dst+9*n := by simp [ar,h.output]
  have aw : zeroRegs.map a.reg = Packet.record (f.zeroRow n) := by
    simp [zeroRegs,ar,h21,h26,h.zero,h.one,Frame.zeroRow,Packet.record,Packet.port,stagedPort]
  let b := (push zeroRegs).fixedEval pub a
  have be : b = ⟨Function.update a.reg 28 (f.dst+9*n+6),write z.mem (f.dst+9*n) (Packet.record (f.zeroRow n))⟩ := by
    rw [show b = _ from push_eval pub a zeroRegs au (by decide),aw,am,ao]
    rfl
  constructor
  · change tailLane.fixedSafe w pub z ∧ (push zeroRegs).fixedSafe w pub a ∧
      (Code.binary .add 29 29 42).fixedSafe w pub b
    refine ⟨?_,push_safe pub w a zeroRegs au (by rw [ao]; exact fit.dst_end),?_⟩
    · have hpad := fit.padding_base
      simp [tailLane,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,
        addressOp,Function.update,h19,h25,h27,h.bound,fit.count_le]; omega
    · simpa [Code.fixedSafe,Code.safeReadOnly,addressOpFits,be,ar,h.recordCount,h.one] using fit.count_end
  · change f.Result n rel m₀ ((Code.binary .add 29 29 42).fixedEval pub b)
    constructor <;> simp [Code.fixedEval,Code.evalNat,addressOp,Function.update,be,ar,h.useLane,
      h.recordCount,h.one,h.image,write_append,f.rows_words_length]

/-- Real word-machine run of the fixed writer, including the exact memory image
and cursor changes. The cost includes all probes, loop guards and the empty-source case. -/
theorem program_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (f : Frame) (n : ℕ) (rel : ℕ → ℕ)
    (loaded : f.loaded (.ofWords s m)) (fit : f.Fits w n rel) (supplied : f.input n rel (readings m)) :
    BoundedRun pub mac program s m (28*n+23) (f.Result n rel (readings m)) := by
  obtain ⟨hs,init⟩ := initial (readings pub) f w n rel fit (.ofWords s m) loaded supplied
  have run := (setup.runFixed pub mac s m hs).seq (fun u mu hu => by
    have h₀ : Scan f (readings m) rel n 0 (.ofWords u mu) := hu ▸ init
    have loop := run_counted_loop pub mac 40 41 body n body.slots (Scan f (readings m) rel n)
      (fun _ _ h => ⟨h.index,h.bound⟩) (fun i hi s' m' h => by
        obtain ⟨ha,hb⟩ := iteration (readings pub) f w n (readings m) rel fit supplied i hi (.ofWords s' m') h
        exact (body.runFixed pub mac s' m' ha).mono le_rfl (fun _ he => he ▸ hb))
      0 (Nat.zero_le _) u mu h₀
    exact loop.seq (fun v mv hv => by
      obtain ⟨ha,hb⟩ := finalStep (readings pub) f w n (readings m) rel fit (.ofWords v mv) hv
      exact (finish.runFixed pub mac v mv ha).mono le_rfl (fun _ he => he ▸ hb)))
  exact run.mono (by change 5+((n-0)*(27+1)+1+17) ≤ _; omega) (fun _ h => h)

/-- The native table has no private choices, signed corrections or burst charges. -/
theorem program_ordinary {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es t mt} (h : Runs pub mac program s m es t mt) :
    ∀ e ∈ es, e.choices = [] ∧ e.sign = .plus ∧ e.action.extra = 0 :=
  DiagonalTallyRAM.ordinary_run (by decide) h

end Packing.BottomReports.Writer

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBundleCopy
section
/-! # Native copying of scalar bundle-directory sections -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BundleDirectory

open VPVNP.BurstRAM RoutingISA RoutingISA.CellPacket
open BottomReports.Writer (write write_outside)

/-- Copy one scalar and advance both physical addresses. -/
def copyStep : Code := .block [.load 53 50,.store 52 53,.binary .add 50 50 63,.binary .add 52 52 63]

/-- Copy the half-open sorted section, omitting its markers. -/
def copySection : Code := .whileLt 50 51 copyStep

/-- Only the two cursors and the scalar temporary are changed by the copy loop. -/
theorem copy_keeps {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es t mt} (h : Runs pub mac copySection s m es t mt)
    (r : Reg) (h50 : r ≠ 50) (h52 : r ≠ 52) (h53 : r ≠ 53) : t r = s r := by
  exact h.keepsReg (by simp [copySection,copyStep,Code.block,Code.keeps,h50,h52,h53])

/-- Exact chronological word copy, including the guard on an empty range and
both possible orders of the two disjoint allocations. -/
theorem copy_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (a d : ℕ) (xs : List ℕ)
    (src : (s 50).val = a) (stop : (s 51).val = a+xs.length) (dst : (s 52).val = d)
    (one : (s 63).val = 1) (stored : WordsAt (readings m) a xs)
    (apart : a+xs.length ≤ d ∨ d+xs.length ≤ a) (fit : d+xs.length < 2^w) :
    BoundedRun pub mac copySection s m (5*xs.length+1) (fun z =>
      z.reg 50 = a+xs.length ∧ z.reg 52 = d+xs.length ∧ z.mem = write (readings m) d xs) := by
  induction xs generalizing a d s m with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at stop ⊢
    exact ⟨_,s,m,.whileDone (show ¬(s 50).val<(s 51).val by omega),le_rfl,src,dst,rfl⟩
  | cons x xs ih =>
    simp only [List.length_cons] at stop apart fit
    have hstop := (s 51).isLt
    have val : readings m a = x := by simpa using stored ⟨0,by simp⟩
    have safe : copyStep.fixedSafe w (readings pub) (.ofWords s m) := by
      simp [copyStep,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
        addressOpFits,NatState.ofWords,readings,Function.update,src,dst,one]; omega
    obtain ⟨es,t,mt,step,hc,hr⟩ := copyStep.runFixed pub mac s m safe
    have reg (i : Reg) := congrFun (congrArg NatState.reg hr) i
    have hm := congrArg NatState.mem hr
    have next : readings mt = Function.update (readings m) d x := by
      simpa [copyStep,Code.block,Code.fixedEval,Code.evalNat,Function.update,NatState.ofWords,
        src,dst,readings,show (m a).val=x from val] using hm
    have ha : (t 50).val = a+1 := by
      simpa [copyStep,Code.block,Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,
        Function.update,readings,src,one] using reg 50
    have hd : (t 52).val = d+1 := by
      simpa [copyStep,Code.block,Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,
        Function.update,readings,dst,one] using reg 52
    have hn : (t 51).val = a+1+xs.length := by
      simpa [copyStep,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,Function.update,
        readings,stop,Nat.add_assoc,Nat.add_comm 1] using reg 51
    have hu : (t 63).val = 1 := by
      simpa [copyStep,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,Function.update,readings,one]
        using reg 63
    have ht : WordsAt (readings mt) (a+1) xs := by
      intro i
      have := i.isLt
      rw [next,Function.update_of_ne (by rcases apart with h | h <;> omega : a+1+i.val ≠ d)]
      simpa [Nat.add_assoc,Nat.add_comm 1] using stored i.succ
    obtain ⟨fs,u,mu,tail,hf,us,ud,um⟩ := ih t mt (a+1) (d+1) ha hn hd hu ht
      (by rcases apart with h | h <;> omega) (by omega)
    refine ⟨_,u,mu,.whileStep (show (s 50).val < (s 51).val by omega) step tail,?_,?_,?_,?_⟩
    · change 1+traceCost (es++fs) ≤ 5*(xs.length+1)+1
      rw [show traceCost (es++fs) = traceCost es+traceCost fs from VPVNP.RAMBuckets.cost_append ..]
      change traceCost es ≤ 4 at hc
      omega
    · simpa [Nat.add_assoc,Nat.add_comm 1] using us
    · simpa [Nat.add_assoc,Nat.add_comm 1] using ud
    · rw [write,←next]; exact um

end Packing.BundleDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentRowsState
section
/-! # Register and memory specification for the three sparse input passes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Diagonal.ExternalSew.Fragments VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Each pass visits its source once, retaining the public order. -/
inductive Pass where
  | cable (side : Bool)
  | data

/-- Instruction sequence for processing one entry of the selected pass. -/
def Pass.step : Pass → Code
  | .cable side => cableStep side
  | .data => dataStep

/-- Register containing the upper bound of the selected traversal. -/
def Pass.boundReg : Pass → Reg
  | .cable _ => 7
  | .data => 9

/-- Number of source entries examined by this pass. -/
def Pass.count (l : Layout) : Pass → ℕ
  | .cable _ => l.host.count
  | .data => l.count

/-- Read a cable row on the selected side or a live data row at the given index. -/
def Pass.row (l : Layout) (m : ℕ → ℕ) : Pass → ℕ → Option Quad
  | .cable side => Diagonal.ExternalSew.Fragments.cable l.host m side
  | .data => l.liveRow m

/-- Stable configuration of the three loops. -/
def Layout.regValue (l : Layout) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 7
  | 6 => l.host.cables | 7 => l.host.count | 8 => l.deliveries | 9 => l.count
  | 10 => l.host.relative | 11 => l.host.cells | 12 => l.control | 13 => l.quads
  | 16 => l.supplied | _ => 0

/-- The registers used by the three passes hold their layout-specified initial values. -/
def Layout.Ready (l : Layout) (z : NatState) : Prop :=
  ∀ j : Reg, j.val ≤ 13 ∨ j.val = 16 → z.reg j = l.regValue j.val

/-- Each input word used in later iterations retains its original value. -/
def Layout.Frozen (l : Layout) (before m : ℕ → ℕ) : Prop := ∀ a, l.Input a → m a = before a

/-- Exact register and full memory result of emitting an optional quadruple. -/
def StepResult (l : Layout) (m : ℕ → ℕ) (i used : ℕ) (o : Option Quad) (z : NatState) : Prop :=
  l.Ready z ∧ z.reg 15 = i+1 ∧ z.reg 14 = used+o.toList.length ∧
    z.mem = Packing.BottomReports.Writer.write m (l.quads+4*used) (o.toList.flatMap Quad.words)

set_option maxHeartbeats 2000000 in
/-- The fixed entry initializes its registers directly from the same memory
whose cable and data words the passes subsequently use. -/
theorem setup_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (l : Layout)
    (layout : l = Layout.fromFrame (readings pub 0) (readings m)) (fit : l.Fits w (readings m)) :
    BoundedRun pub mac setup r m setup.slots (fun z => l.Ready z ∧ z.reg 14 = 0 ∧ z.mem = readings m) := by
  subst l
  let l := Layout.fromFrame (readings pub 0) (readings m)
  have head : readings pub 0 + 92 < 2^w := fit.head
  have ctl : readings m (readings pub 0+92)+29 < 2^w := fit.control
  have rel : readings m (readings pub 0+87)+2*readings m (readings pub 0+7) < 2^w :=
    (Nat.le_add_right l.supplied l.cells).trans_lt fit.relativeEnd
  have fs (d : Reg) (f : Word 8) (z : NatState) (h : f.val ≤ 92) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z := readFrame_fixedSafe d f _ z w (by omega)
  have hw : w ≠ 0 := by rintro rfl; norm_num at head
  have safe : setup.fixedSafe w (readings pub) (.ofWords r m) := by
    simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,readFrame_fixedEval,NatState.ofWords,addressOpFits,addressOp,fs,hw]
    omega
  apply (setup.runFixed pub mac r m safe).mono le_rfl
  rintro z rfl
  refine ⟨?_,?_,?_⟩
  · intro j hj
    rcases j with ⟨j,hj'⟩
    change j ≤ 13 ∨ j = 16 at hj
    rcases hj with h|rfl
    · interval_cases j <;> simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,
        readFrame_fixedEval,Layout.regValue,Layout.fromFrame,Cube.HostScatter.Layout.fromFrame,
        NatState.ofWords,addressOp]
    · simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,readFrame_fixedEval,
        Layout.regValue,Layout.fromFrame,Layout.supplied,Cube.HostScatter.Layout.fromFrame,NatState.ofWords,addressOp]
  · simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,readFrame_fixedEval,NatState.ofWords]
  · simp [setup,Code.block,Code.fixedEval,readFrame_fixedEval,NatState.ofWords]

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentRowsCable
section
/-! # Actual native transition for a sparse cable end -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Diagonal.ExternalSew.Fragments Cube.HostScatter VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

private theorem keeps_ready (p : Pass) (j : Reg) (hj : j.val ≤ 13 ∨ j.val = 16) : p.step.keeps j = true := by
  revert j
  cases p with
  | cable side => cases side <;> decide
  | data => decide

/-- Preserve the fixed source registers and install the three verified scalar
and memory outputs of a straight-line step. -/
theorem run_step_of_eval {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (l : Layout) (p : Pass) (i used : ℕ) (o : Option Quad)
    (ready : l.Ready (.ofWords r m))
    (safe : p.step.fixedSafe w (readings pub) (.ofWords r m))
    (ok : let z := p.step.fixedEval (readings pub) (.ofWords r m)
          z.reg 15 = i+1 ∧ z.reg 14 = used+o.toList.length ∧
          z.mem = Packing.BottomReports.Writer.write (readings m) (l.quads+4*used) (o.toList.flatMap Quad.words)) :
    BoundedRun pub mac p.step r m p.step.slots (StepResult l (readings m) i used o) := by
  obtain ⟨es,t,mt,run,ticks,eq⟩ := p.step.runFixed pub mac r m safe
  exact ⟨es,t,mt,run,ticks,fun j h => (congrArg Fin.val (run.keepsReg (keeps_ready p j h))).trans (ready j h),eq ▸ ok⟩

set_option maxHeartbeats 3000000 in
/-- Scan the actual three-word cable, skip padding and same-cell ends, and
append the addressed crossing interval for the selected endpoint. -/
theorem cable_step_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (l : Layout) (before : ℕ → ℕ) (side : Bool) (i used : ℕ)
    (fit : l.Fits w before) (ready : l.Ready (.ofWords r m)) (freeze : l.Frozen before (readings m))
    (idx : readings r 15 = i) (cnt : readings r 14 = used) (hi : i < l.host.count)
    (room : used < 2*l.host.count+l.count) :
    BoundedRun pub mac (cableStep side) r m (cableStep side).slots
      (StepResult l (readings m) i used (cable l.host before side i)) := by
  have hreg (j : Reg) (hj : j.val ≤ 13 ∨ j.val = 16) : readings r j = l.regValue j.val := ready j hj
  have tri (j : ℕ) (hj : j < 3) : readings m (l.host.cables+3*i+j) = before (l.host.cables+3*i+j) :=
    freeze _ (Or.inl ⟨by omega,by omega⟩)
  have t0 := tri 0 (by decide)
  have t1 := tri 1 (by decide)
  have t2 := tri 2 (by decide)
  simp only [Nat.add_zero] at t0
  have ends := fit.cableEnd
  have capacity := fit.quadEnd
  by_cases same : before (l.host.cables+3*i) = before (l.host.cables+3*i+1)
  · apply run_step_of_eval pub mac r m l (.cable side) i used _ ready
    · simp (config := {decide := true}) [Pass.step,cableStep,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,NatState.ofWords,addressOpFits,addressOp,hreg,Layout.regValue,idx,t0,t1,same]
      omega
    · simp (config := {decide := true}) [Pass.step,cableStep,Code.block,Code.fixedEval,Code.evalNat,
        NatState.ofWords,addressOp,hreg,Layout.regValue,idx,cnt,t0,t1,same,cable,Cube.HostScatter.Layout.cell,
        Packing.BottomReports.Writer.write]
  by_cases zero : before (l.host.cables+3*i+2) = 0
  · apply run_step_of_eval pub mac r m l (.cable side) i used _ ready
    · simp (config := {decide := true}) [Pass.step,cableStep,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,NatState.ofWords,addressOpFits,addressOp,hreg,Layout.regValue,idx,t0,t1,t2,same,zero]
      omega
    · simp (config := {decide := true}) [Pass.step,cableStep,Code.block,Code.fixedEval,Code.evalNat,
        NatState.ofWords,addressOp,hreg,Layout.regValue,idx,cnt,t0,t1,t2,same,zero,cable,
        Cube.HostScatter.Layout.cell,Cube.HostScatter.Layout.width,Packing.BottomReports.Writer.write]
  have cFit := fit.cableCell i hi side zero (by simpa [Cube.HostScatter.Layout.cell] using same)
  have sFit := fit.cableSource i hi side zero (by simpa [Cube.HostScatter.Layout.cell] using same)
  have relFit := fit.relativeEnd
  have bankFit := fit.cellEnd
  have offs := freeze (l.host.relative+2*i+side.toNat) (Or.inr (Or.inr (Or.inl ⟨by omega,by
    dsimp [Layout.supplied]; cases side <;> simp <;> omega⟩)))
  let cell := l.host.cell before i side
  have absBase := freeze (l.host.cells+2*cell+1) (Or.inr (Or.inr (Or.inr ⟨by omega,by change cell < l.cells at cFit; omega⟩)))
  dsimp only [cell] at absBase
  dsimp only [Layout.supplied] at relFit
  cases side <;> simp [Cube.HostScatter.Layout.cell,Cube.HostScatter.Layout.dest] at cFit sFit offs absBase <;>
    apply run_step_of_eval pub mac r m l (.cable _) i used _ ready
  all_goals first
    | simp (config := {decide := true}) [Pass.step,cableStep,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
        Code.evalNat,NatState.ofWords,addressOpFits,addressOp,hreg,Layout.regValue,idx,cnt,t0,t1,t2,same,zero,
        offs,absBase,appendQuad]
      omega
    | simp (config := {decide := true}) [Pass.step,cableStep,Code.block,Code.fixedEval,Code.evalNat,
        NatState.ofWords,addressOp,hreg,Layout.regValue,idx,cnt,t0,t1,t2,same,zero,offs,absBase,appendQuad,cable,
        Cube.HostScatter.Layout.cell,Cube.HostScatter.Layout.width,Cube.HostScatter.Layout.dest,
        Quad.words,Packing.BottomReports.Writer.write]

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentRowsPass
section
/-! # Iterating one stable pass of the native sparse fragment row writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Diagonal.ExternalSew.Fragments VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open Packing.BottomReports.Writer (write write_append write_outside)

/-- Source rows accepted by the first `i` iterations of a single pass. -/
def Pass.rows (l : Layout) (before : ℕ → ℕ) (p : Pass) (i : ℕ) : List Quad :=
  (List.range i).filterMap (p.row l before)

@[simp] theorem Pass.rows_zero (l : Layout) (before : ℕ → ℕ) (p : Pass) : p.rows l before 0 = [] := rfl

theorem Pass.rows_succ (l : Layout) (before : ℕ → ℕ) (p : Pass) (i : ℕ) :
    p.rows l before (i+1) = p.rows l before i ++ (p.row l before i).toList := by
  simp [rows,List.range_succ]
  cases h : p.row l before i <;> simp [h]

theorem Pass.rows_length (l : Layout) (before : ℕ → ℕ) (p : Pass) (i : ℕ) :
    (p.rows l before i).length ≤ i := by simpa [rows] using
      (List.length_filterMap_le (f := p.row l before) (l := List.range i))

/-- Each accepted row occupies exactly four consecutive scalar words. -/
theorem quadWords_length (qs : List Quad) : (qs.flatMap Quad.words).length=4*qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [Quad.words,ih,Nat.mul_succ]

/-- Exact cumulative register and memory state after any prefix of the three scans. -/
def Layout.Emitted (l : Layout) (before : ℕ → ℕ) (qs : List Quad) (z : NatState) : Prop :=
  l.Ready z ∧ z.reg 14=qs.length ∧ z.mem=write before l.quads (qs.flatMap Quad.words)

private theorem frozen_of_emitted {l : Layout} {before : ℕ → ℕ} {qs : List Quad} {z : NatState}
    {w : ℕ} (fit : l.Fits w before) (cap : qs.length ≤ 2*l.host.count+l.count)
    (h : l.Emitted before qs z) : l.Frozen before z.mem := by
  intro a ha
  rw [h.2.2]
  apply write_outside
  rw [quadWords_length]
  rcases fit.outside a ha with h | h <;> omega

/-- Run the actual finite loop from an already emitted prefix. At each iteration the
complete memory image protects the original input rows and supplies the next free slot. -/
theorem pass_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (l : Layout) (before : ℕ → ℕ) (p : Pass) (prior : List Quad)
    (fit : l.Fits w before) (start : l.Emitted before prior (.ofWords r m))
    (room : prior.length+p.count l ≤ 2*l.host.count+l.count)
    (one : ∀ (t : Bank w) (mt : Memory w) (i used : ℕ), l.Ready (.ofWords t mt) →
      l.Frozen before (readings mt) → readings t 15=i → readings t 14=used → i<p.count l →
      used<2*l.host.count+l.count → BoundedRun pub mac p.step t mt p.step.slots
        (StepResult l (readings mt) i used (p.row l before i))) :
    BoundedRun pub mac (FragmentBucket.forEach 15 p.boundReg p.step) r m (2+p.count l*(p.step.slots+1))
      (l.Emitted before (prior++p.rows l before (p.count l))) := by
  let Q := fun i => prior++p.rows l before i
  let I := fun i (z : NatState) => l.Emitted before (Q i) z ∧ z.reg 15=i
  apply (FragmentBucket.forEach_run pub mac 15 p.boundReg p.step (p.count l) p.step.slots I r m ?_ ?_ ?_).mono
    le_rfl (fun _ h => h.1)
  · obtain ⟨ready,used,mem⟩ := start
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · intro j hj
      have ne : j≠15 := by intro eq; subst j; norm_num at hj
      simpa [Code.fixedEval,Code.evalNat,Function.update,ne] using ready j hj
    · simpa [Q,Code.fixedEval,Code.evalNat,Function.update] using used
    · simpa [Q,Code.fixedEval] using mem
    · simp [Code.fixedEval,Code.evalNat]
  · rintro i z ⟨⟨ready,_,_⟩,idx⟩
    exact ⟨idx,by cases p with
      | cable _ => exact ready 7 (by decide)
      | data => exact ready 9 (by decide)⟩
  · rintro i t mt ⟨old,idx⟩
    have hl := p.rows_length l before i.val
    have hi := i.isLt
    have count : (Q i.val).length<2*l.host.count+l.count := by simp only [Q,List.length_append]; omega
    have frozen := frozen_of_emitted fit count.le old
    have step := one t mt i.val _ old.1 frozen idx old.2.1 hi count
    apply step.mono le_rfl
    rintro z ⟨ready,next,used,mem⟩
    have qs : Q (i.val+1) = Q i.val ++ (p.row l before i.val).toList := by
      simp [Q,Pass.rows_succ,List.append_assoc]
    refine ⟨⟨ready,by rwa [qs,List.length_append],?_⟩,next⟩
    have old_mem : readings mt = write before l.quads ((Q i.val).flatMap Quad.words) := old.2.2
    rw [mem,old_mem,qs]
    conv_rhs => rw [List.flatMap_append,write_append,quadWords_length]

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentRowsStep
section
/-! # Native transition for each actual populated delivery or cable -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Diagonal.ExternalSew.Fragments VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

set_option maxHeartbeats 3000000 in
/-- Emit one positive interval precisely when its row points into the supplied
bank. Private-description deliveries are skipped at their actual offset. -/
theorem data_step_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (l : Layout) (before : ℕ → ℕ) (i used : ℕ)
    (fit : l.Fits w before) (ready : l.Ready (.ofWords r m)) (freeze : l.Frozen before (readings m))
    (idx : readings r 15 = i) (cnt : readings r 14 = used) (hi : i < l.count)
    (room : used < 2*l.host.count+l.count) :
    BoundedRun pub mac dataStep r m dataStep.slots
      (StepResult l (readings m) i used (l.liveRow before i)) := by
  have hreg (j : Reg) (hj : j.val ≤ 13 ∨ j.val = 16) : readings r j = l.regValue j.val := ready j hj
  have atRow (j : ℕ) (hj : j < 7) : readings m (l.deliveries+7*i+j) = before (l.deliveries+7*i+j) :=
    freeze _ (Or.inr (Or.inl ⟨by omega,by omega⟩))
  have t4 := atRow 4 (by decide)
  have t5 := atRow 5 (by decide)
  have t6 := atRow 6 (by decide)
  have cFit : before (l.deliveries+7*i+4) < l.cells := fit.dataCell i hi
  have supplied := freeze (l.supplied+before (l.deliveries+7*i+4)) (Or.inr (Or.inr (Or.inl ⟨by
    dsimp [Layout.supplied]; omega,by omega⟩)))
  have absBase := freeze (l.host.cells+2*before (l.deliveries+7*i+4)+1) (Or.inr (Or.inr (Or.inr ⟨by omega,by omega⟩)))
  have ends := fit.dataEnd
  have capacity := fit.quadEnd
  have supEnd := fit.relativeEnd
  have bankEnd := fit.cellEnd
  by_cases small : before (l.deliveries+7*i+5) < before (l.supplied+before (l.deliveries+7*i+4))
  · by_cases zero : before (l.deliveries+7*i+6) = 0
    · apply run_step_of_eval pub mac r m l .data i used _ ready
      · simp (config := {decide := true}) [Pass.step,dataStep,Code.block,Code.fixedSafe,Code.fixedEval,
          Code.safeReadOnly,Code.evalNat,NatState.ofWords,addressOpFits,addressOp,hreg,Layout.regValue,idx,t4,t5,t6,supplied,small,zero]
        omega
      · simp (config := {decide := true}) [Pass.step,dataStep,Code.block,Code.fixedEval,Code.evalNat,
          NatState.ofWords,addressOp,hreg,Layout.regValue,idx,cnt,t4,t5,t6,supplied,small,zero,
          Layout.liveRow,live,Layout.row,Packing.BottomReports.Writer.write]
    have pos : 0 < before (l.deliveries+7*i+6) := Nat.pos_of_ne_zero zero
    let q : Quad := ⟨before (l.deliveries+7*i+4),before (l.deliveries+7*i+5),
      before (l.host.cells+2*before (l.deliveries+7*i+4)+1)+before (l.deliveries+7*i+5),
      before (l.deliveries+7*i+6)⟩
    have src := fit.dataSource i hi q (by simp [q,Layout.liveRow,live,Layout.row,small,pos])
    dsimp only [q] at src
    apply run_step_of_eval pub mac r m l .data i used _ ready
    · simp (config := {decide := true}) [Pass.step,dataStep,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,NatState.ofWords,addressOpFits,addressOp,hreg,Layout.regValue,idx,cnt,
        t4,t5,t6,supplied,small,zero,absBase,appendQuad]
      omega
    · simp (config := {decide := true}) [Pass.step,dataStep,Code.block,Code.fixedEval,Code.evalNat,
        NatState.ofWords,addressOp,hreg,Layout.regValue,idx,cnt,t4,t5,t6,supplied,small,zero,pos,absBase,
        appendQuad,Layout.liveRow,live,Layout.row,Quad.words,Packing.BottomReports.Writer.write]
  · apply run_step_of_eval pub mac r m l .data i used _ ready
    · simp (config := {decide := true}) [Pass.step,dataStep,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,NatState.ofWords,addressOpFits,addressOp,hreg,Layout.regValue,idx,t4,t5,supplied,small]
      omega
    · simp (config := {decide := true}) [Pass.step,dataStep,Code.block,Code.fixedEval,Code.evalNat,
        NatState.ofWords,addressOp,hreg,Layout.regValue,idx,cnt,t4,t5,supplied,small,Layout.liveRow,
        live,Layout.row,Packing.BottomReports.Writer.write]

/-- One verified iteration of any of the three fixed native passes. -/
theorem step_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (l : Layout) (before : ℕ → ℕ) (p : Pass) (i used : ℕ)
    (fit : l.Fits w before) (ready : l.Ready (.ofWords r m)) (freeze : l.Frozen before (readings m))
    (idx : readings r 15 = i) (cnt : readings r 14 = used) (hi : i < p.count l)
    (room : used < 2*l.host.count+l.count) :
    BoundedRun pub mac p.step r m p.step.slots (StepResult l (readings m) i used (p.row l before i)) := by
  cases p with
  | cable side => exact cable_step_run pub mac r m l before side i used fit ready freeze idx cnt hi room
  | data => exact data_step_run pub mac r m l before i used fit ready freeze idx cnt hi room

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentRowsProgram
section
/-! # The complete native sparse external fragment directory producer

The three scans run in source-endpoint, destination-endpoint, and data-delivery
order. Word 29 of the indirect control table publishes the resulting row count.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Diagonal.ExternalSew.Fragments VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open Packing.BottomReports.Writer (write write_read)

/-- Chronological quadruple stores followed by the published occupied row count. -/
def Layout.image (l : Layout) (m : ℕ → ℕ) : ℕ → ℕ :=
  Function.update (write m l.quads ((l.stream m).flatMap Quad.words)) (l.control+29) (l.stream m).length

@[simp] theorem Layout.image_count (l : Layout) (m : ℕ → ℕ) :
    l.image m (l.control+29)=(l.stream m).length := Function.update_self ..

/-- Every scalar of every live quadruple survives the publication of the count. -/
theorem Layout.image_quads (l : Layout) (m : ℕ → ℕ) {w : ℕ} (fit : l.Fits w m) :
    CellPacket.WordsAt (l.image m) l.quads ((l.stream m).flatMap Quad.words) := by
  intro i
  have len : (l.stream m).length ≤ 2*l.host.count+l.count := by
    simpa [Layout.stream] using stream_length l.host m (fun c => m (l.supplied+c)) ((List.range l.count).map (l.row m))
  have bound := i.isLt.trans_le (quadWords_length (l.stream m)).le
  have ne : l.quads+i.val ≠ l.control+29 := by rcases fit.controlOutside with h|h <;> omega
  rw [Layout.image,Function.update_of_ne ne]
  exact write_read _ _ _ i

private theorem finish_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before)
    (ready : l.Emitted before (l.stream before) (.ofWords s m)) :
    BoundedRun pub mac finish s m finish.slots (fun z => z.mem=l.image before) := by
  let z := NatState.ofWords s m
  have ctl : z.reg 12=l.control := ready.1 _ (by decide)
  have used : z.reg 14=(l.stream before).length := ready.2.1
  have mem : z.mem=write before l.quads ((l.stream before).flatMap Quad.words) := ready.2.2
  have hc := fit.control
  have safe : finish.fixedSafe w (readings pub) z := by
    simp [finish,Code.block,Code.fixedSafe,Code.fixedEval,Code.evalNat,Code.safeReadOnly,addressOpFits,ctl]
    omega
  apply (finish.runFixed pub mac s m safe).mono le_rfl
  rintro _ rfl
  change (finish.fixedEval (readings pub) z).mem=_
  simp [finish,Code.block,Code.fixedEval,Code.evalNat,addressOp,Function.update,ctl,used,mem,Layout.image]

/-- All three native passes produce the specified stable stream, using at most
256 ticks per potential input row including fixed setup and publication. -/
theorem program_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout)
    (layout : l=Layout.fromFrame (readings pub 0) (readings m)) (fit : l.Fits w (readings m)) :
    BoundedRun pub mac program s m (256*(2*l.host.count+l.count+1)) (fun z => z.mem=l.image (readings m)) := by
  let before := readings m
  let a := Pass.cable false
  let b := Pass.cable true
  let d := Pass.data
  let qs := a.rows l before l.host.count
  let rs := b.rows l before l.host.count
  have aSize : qs.length≤l.host.count := a.rows_length l before l.host.count
  have bSize : rs.length≤l.host.count := b.rows_length l before l.host.count
  have complete : (qs++rs)++d.rows l before l.count=l.stream before := by
    simp [qs,rs,a,b,d,Pass.rows,Pass.row,Layout.stream,stream,List.filterMap_map]
    rfl
  have pass (p : Pass) (prior : List Quad) (r : Bank w) (mr : Memory w)
      (input : l.Emitted before prior (.ofWords r mr)) (room : prior.length+p.count l≤2*l.host.count+l.count) :=
    pass_run pub mac r mr l before p prior fit input room
      (fun t mt i used h₁ h₂ h₃ h₄ h₅ h₆ => step_run pub mac t mt l before p i used fit h₁ h₂ h₃ h₄ h₅ h₆)
  have start := setup_run pub mac s m l layout fit
  have first (r : Bank w) (mr : Memory w) (input : l.Emitted before [] (.ofWords r mr)) :
      BoundedRun pub mac (FragmentBucket.forEach 15 7 (cableStep false)) r mr (2+l.host.count*((cableStep false).slots+1))
        (l.Emitted before qs) := by
    simpa [a,qs,Pass.count,Pass.boundReg,Pass.step] using pass a [] r mr input (by change 0+l.host.count≤_; omega)
  have whole := start.seq fun r mr hr =>
    (first r mr hr).seq fun t mt ht =>
      (pass b qs t mt ht (by change qs.length+l.host.count≤_; omega)).seq fun u mu hu =>
        (pass d (qs++rs) u mu hu (by change (qs++rs).length+l.count≤_; simp only [List.length_append]; omega)).seq
          fun v mv hv => finish_run pub mac v mv l before fit (complete ▸ hv)
  apply whole.mono _ (fun _ h => h)
  change setup.slots + ((2+l.host.count*((cableStep false).slots+1)) +
    ((2+l.host.count*((cableStep true).slots+1)) + ((2+l.count*(dataStep.slots+1))+finish.slots))) ≤ _
  have hs : setup.slots≤200 := by decide
  have ha : (cableStep false).slots+1≤256 := by decide
  have hb : (cableStep true).slots+1≤256 := by decide
  have hd : dataStep.slots+1≤256 := by decide
  have hf : finish.slots≤20 := by decide
  have h₁ := Nat.mul_le_mul_left l.host.count ha
  have h₂ := Nat.mul_le_mul_left l.host.count hb
  have h₃ := Nat.mul_le_mul_left l.count hd
  omega

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentRowsBucketInput
section
/-! # The native fragment producer supplies the counting sort's tagged input

The bucket pass reads the cell tag and three payload scalars directly from
the published quadruple array. Each accepted tag names a genuine cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Diagonal.ExternalSew.Fragments

private theorem cable_cell_lt {l : Layout} {w : ℕ} {m : ℕ → ℕ} (fit : l.Fits w m)
    {i : ℕ} (hi : i<l.host.count) (side : Bool) {q : Quad} (eq : cable l.host m side i=some q) :
    q.cell<l.cells := by
  unfold cable at eq
  split at eq
  · contradiction
  · rename_i h
    obtain ⟨cross,wide⟩ := not_or.mp h
    cases eq
    exact fit.cableCell i hi side wide cross

/-- Every accepted source row carries an in-range destination cell. -/
theorem Layout.stream_cell {l : Layout} {w : ℕ} {m : ℕ → ℕ} (fit : l.Fits w m)
    {q : Quad} (mem : q ∈ l.stream m) : q.cell<l.cells := by
  simp only [Layout.stream,Diagonal.ExternalSew.Fragments.stream,List.mem_append,List.mem_filterMap] at mem
  rcases mem with (⟨i,hi,eq⟩|⟨i,hi,eq⟩)|⟨r,hr,eq⟩
  · exact cable_cell_lt fit (List.mem_range.mp hi) false eq
  · exact cable_cell_lt fit (List.mem_range.mp hi) true eq
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    unfold live at eq
    split at eq
    · cases eq
      exact fit.dataCell i (List.mem_range.mp hi)
    · contradiction

/-- Address a whole quadruple by its row ordinal in the flat scalar array. -/
theorem quad_at (m : ℕ → ℕ) (base : ℕ) (qs : List Quad)
    (rows : CellPacket.WordsAt m base (qs.flatMap Quad.words)) (i : Fin qs.length) :
    CellPacket.WordsAt m (base+4*i.val) qs[i.val].words := by
  induction qs generalizing base with
  | nil => exact i.elim0
  | cons q qs ih =>
    change CellPacket.WordsAt m base (q.words++qs.flatMap Quad.words) at rows
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa using rows.left
    · have tail := ih (base+q.words.length) rows.right k
      simpa [Quad.words,Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using tail

/-- Exact payload consumed by the native bucketer in its three field positions. -/
def fieldValue (q : Quad) (j : Fin 3) : ℕ := q.words[1+j.val]'(by simp [Quad.words]; omega)

/-- The source row of the stream at an ordinal of the published bucket array. -/
def Layout.bucketRow (l : Layout) (m : ℕ → ℕ) (b : FragmentBucket.Layout)
    (count : b.rows=(l.stream m).length) (i : Fin b.rows) : Quad := (l.stream m)[(i.cast count).val]

/-- In-range tagged cell of the actual stream row used in the bucket scan. -/
def Layout.bucketTag {l : Layout} {m : ℕ → ℕ} {w : ℕ} (fit : l.Fits w m)
    (b : FragmentBucket.Layout) (count : b.rows=(l.stream m).length) (cells : b.cells=l.cells)
    (i : Fin b.rows) : Fin b.cells :=
  ⟨(l.bucketRow m b count i).cell,cells ▸ Layout.stream_cell fit (List.getElem_mem _)⟩

/-- After the fragment producer, the actual quadruple bank satisfies the typed bucket
program's complete input contract, including when no row survived the scans. -/
theorem Layout.bucket_input {l : Layout} {m : ℕ → ℕ} {w : ℕ} (fit : l.Fits w m)
    (b : FragmentBucket.Layout) (base : b.quads=l.quads) (count : b.rows=(l.stream m).length)
    (cells : b.cells=l.cells) :
    b.Input (l.bucketTag fit b count cells) (fun i => fieldValue (l.bucketRow m b count i)) (l.image m) := by
  have row (i : Fin b.rows) : CellPacket.WordsAt (l.image m) (b.quads+4*i.val) (l.bucketRow m b count i).words :=
    base ▸ quad_at _ _ _ (l.image_quads m fit) (i.cast count)
  constructor
  · intro i
    simpa [Layout.bucketTag,Quad.words] using row i ⟨0,by simp [Quad.words]⟩
  · intro i j
    simpa only [fieldValue,Nat.add_assoc] using row i ⟨1+j.val,by simp [Quad.words]; omega⟩

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedReportWriterDecoded
section
/-! # Report rows emitted from the physically decoded site sidecar -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.Writer

open RoutingISA VPVNP.BurstRAM VPVNP.TapeWord TallySidecar DiagonalTallyBits

private theorem relative_field (ps : List Position) (i : ℕ) :
    (ps.flatMap Position.fields)[3*i+2]? = (ps[i]?).map Position.stagedReportRel := by
  induction ps generalizing i with
  | nil => simp
  | cons p ps ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simpa [Position.fields,Nat.mul_succ,Nat.add_assoc] using ih i

private theorem decoded_field {w : ℕ} (m : Memory w) (d H : ℕ) (ps : List Position)
    (hw : H ≤ w) (valid : TallySidecar.Fits H ps) (j : ℕ) (hj : j < (fields ps).length) :
    (outputMemory m d (words H ps) (d+j)).val = (fields ps)[j] := by
  have hi : j < (words H ps).length := by simpa [words] using hj
  have hs : (words H ps)[j].length ≤ w := by simpa [words] using hw
  rw [outputMemory_word_val _ _ _ j hi hs]
  have he := congrArg (fun (xs : List ℕ) => xs[j]?) (words_values H ps valid)
  simpa only [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
    Option.map_some,Option.some.injEq] using he

/-- The memory image returned by the native sidecar decoder supplies the header and
the third word of every position, including when the list is empty. -/
theorem Frame.input_decoded {w : ℕ} (f : Frame) (m : Memory w) (H : ℕ) (ps : List Position)
    (hw : H ≤ w) (valid : TallySidecar.Fits H ps) (rel : ℕ → ℕ)
    (rows : ∀ i (hi : i < ps.length), rel i = ps[i].stagedReportRel) :
    f.input ps.length rel (readings (outputMemory m f.side (words H ps))) := by
  constructor
  · have he := decoded_field m f.side H ps hw valid 0 (by simp [fields])
    simpa [readings,fields] using he
  · intro i hi
    have hj : 3*(i+1) < (fields ps).length := by rw [fields_length]; omega
    rw [readings,decoded_field m f.side H ps hw valid _ hj,rows i hi]
    have he := relative_field ps i
    have hfield : (fields ps)[3*(i+1)]? = some ps[i].stagedReportRel := by
      rw [show 3*(i+1) = (3*i+2)+1 by omega]
      simpa [fields,List.getElem?_eq_getElem hi] using he
    simpa [List.getElem?_eq_getElem hj] using hfield

/-- Decode the actual count and position triples, then append the corresponding
sparse equality and zero records. Only the two explicitly allocated output regions
change. Each step is a native probe, arithmetic instruction or loop guard. -/
theorem decode_write_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (f : Frame) (p H : ℕ) (ps : List Position) (rel : ℕ → ℕ)
    (loaded : f.loaded (.ofWords s m)) (fit : f.Fits w ps.length rel)
    (hp : (s 16).val = p) (hh : (s 17).val = H) (hw : H ≤ w)
    (rawRoom : p+(1+3*ps.length)*H < 2^w) (sideRoom : f.side+(1+3*ps.length) < 2^w)
    (separate : p+(1+3*ps.length)*H ≤ f.side ∨ f.side+(1+3*ps.length) ≤ p)
    (valid : TallySidecar.Fits H ps) (raw : WordsAt m p (words H ps))
    (rows : ∀ i (hi : i < ps.length), rel i = ps[i].stagedReportRel) :
    BoundedRun pub mac (.seq decode program) s m
      (TallySidecar.headerSetup.slots + ticks 1 H + rowsSetup.slots + ticks (3*ps.length) H + (28*ps.length+23))
      (f.Result ps.length rel (readings (outputMemory m f.side (words H ps)))) := by
  have room := fit.dst_end
  obtain ⟨a,t,ra,ca,keep,_⟩ := decode_runs pub mac s m p f.side H ps hp hh loaded.1.2.1 hw
    (by omega) rawRoom sideRoom separate valid raw
  have ht : f.loaded (.ofWords t (outputMemory m f.side (words H ps))) := by
    simpa only [Frame.loaded,Frame.static,NatState.ofWords,readings,keep 19 (by decide),keep 20 (by decide),
      keep 21 (by decide),keep 25 (by decide),keep 26 (by decide),keep 27 (by decide),keep 24 (by decide),
      keep 28 (by decide),keep 29 (by decide)] using loaded
  obtain ⟨b,u,mu,rb,cb,h⟩ := program_runs pub mac t (outputMemory m f.side (words H ps)) f ps.length
    rel ht fit (f.input_decoded m H ps hw valid rel rows)
  exact ⟨_,u,mu,ra.seq rb,(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add ca cb),h⟩

end Packing.BottomReports.Writer

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportDriver
section
/-! # Traversing the actual compact owned cells and their retained bottom bundles -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyOperandArray

/-- Read one word of the public control structure reached through frame slot 92. -/
def readControl (dst : Reg) (n : Fin 256) : Code := .block [.constant 60 n,
  .binary .add 60 2 60,.load dst 60]

/-- Physical layout and initial output cursors, before visiting the first owned cell. -/
def prepareSetup : Code := .block [readFrame 2 60 61 92,readControl 0 17,
  readFrame 1 60 61 90,.constant 60 6,.binary .mul 1 1 60,.binary .add 1 0 1,
  readControl 3 19,readFrame 9 60 61 95,readControl 10 27,readControl 11 22,readFrame 12 60 61 81,
  readControl 17 23,readControl 23 24,.binary .add 23 17 23,
  readControl 20 25,readFrame 30 60 61 44,readControl 31 26,.constant 32 0]

/-- Load a scalar from the current row and advance its public cursor by one word. -/
def consume (cursor dst : Reg) : Code := .block [.load dst cursor,.binary .add cursor cursor 63]

/-- Read the independently prepared six-word owned-cell header. The canonical count
region precedes all weighted use flags, and the private and external cursors differ
by the private assignment prefix. -/
def enterCell : Code := .block [.constant 63 1,.constant 60 6,consume 0 7,
  consume 0 22,consume 0 4,consume 0 15,consume 0 5,consume 0 6,
  .binary .add 24 15 4,.binary .mul 61 10 11,.binary .add 24 24 61,
  .binary .add 22 22 4,.copy 4 22,.binary .mul 5 5 60,.binary .add 5 3 5,
  .binary .mul 6 6 60,.binary .add 6 3 6,readControl 28 12,readControl 61 13,
  .binary .mul 61 7 61,.binary .add 28 28 61,.copy 8 28,.constant 29 0,.constant 21 0]

/-- The six public fields contain an actual delivered source address, clone count,
bottom lane base/stride/capacity, and beginning of the staged lanes. -/
def enterBundle : Code := .block [.constant 63 1,consume 5 16,consume 5 21,consume 5 25,
  consume 5 26,consume 5 27,consume 5 19,.binary .add 16 16 23]

/-- Preserve the packed metadata of every processed bundle until the tally materializer
has performed all its indirect reads. -/
def advancePacked : Code := .block [.load 60 20,.constant 61 3,.binary .mul 60 60 61,
  .constant 61 1,.binary .add 60 60 61,.binary .add 20 20 60]

/-- Decode the delivered positions, write the private checker bindings and the actual
use operands, then reserve the packed fields for their later indirect reads. -/
def bundleKernel : Code := .block [.seq TallySidecar.decode Packing.BottomReports.Writer.program,
  writer .unary,advancePacked]

/-- Read one retained bottom bundle and compile its supplemental records. -/
def bundleReports : Code := .seq enterBundle bundleKernel

/-- Install the true supplement row/word counts and compact tail width for this cell.
Restore the bit cursor to the start of the count-and-use region for the one guess pass. -/
def publishCell : Code := .block [.constant 63 1,readControl 60 14,.constant 61 2,
  .binary .mul 61 61 7,.binary .add 60 60 61,.store 60 29,.binary .add 60 60 63,
  .binary .sub 61 28 8,.store 60 61,.binary .sub 18 22 4,readControl 60 7,
  .binary .add 60 60 7,.store 60 18,.copy 22 4]

/-- Emit the count descriptors and all original-bundle bindings, before sampling the report tail. -/
def cellPrefix : Code := .block [enterCell,writer .count,.whileLt 5 6 bundleReports]

/-- Zero-bundle cells still contain all their genuine gadget count fields. -/
def cellReports : Code := .seq cellPrefix (.seq publishCell guessReports)

/-- The entire native preparation runs before typed task construction and all private calls. -/
def prepareCellReports : Code := .block [prepareSetup,.whileLt 0 1 cellReports,writeFrame 32 60 61 35]

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end
