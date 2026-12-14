-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0326
import OAI.Fused.B0325
import OAI.Fused.B0283x0
import OAI.Fused.B0324
import OAI.Computability.BorderVNP.TransmissionJointReads
import OAI.Fused.B0304a
import OAI.Fused.B0305x1
import OAI.Fused.B0294x7
import OAI.Fused.B0314a
import OAI.Fused.B0320x1
import OAI.Fused.B0251x0
import OAI.Computability.BorderVNP.DiagonalExternalFreePassing
import OAI.Fused.B0287x2
import OAI.Fused.B0281x1
import OAI.Fused.B0313

-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeScan
section
/-! # Finite-field scalar calls on the owned cube vertices

The native scan reads the vertex count from frame word 46 and the start of the
stored scalar column from frame word 71. Each iteration supplies a single
consecutive memory word to private routine one.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeScan

open VPVNP.BurstRAM RoutingISA RoutingISA.CellDispatch
open private noBursts from OAI.Fused.B0326

/-- Load the owned vertex count and scalar pointer, and initialize the row counter. -/
def setup : Code := .block [readFrame 42 62 63 46,readFrame 41 62 63 71,.constant 43 0,.constant 47 1]

/-- Each successful private return advances both the pointer and the row counter. -/
def body : Code := .block [.call 1 41 47,.binary .add 41 41 47,.binary .add 43 43 47]

/-- Fixed code of the scalar scan over the local vertex column. -/
def code : Code := .seq setup (.whileLt 43 42 body)

/-- The private event at address `a` records the actual previous memory word. -/
def event {w : ℕ} (m : Memory w) (a : ℕ) : TeamRAM.Event w :=
  FiniteScalarCall.event a [m a]

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The cursor at the terminating guard may wrap when the column fills the
word address space. Every address supplied to the routine is in range. -/
private def Ready (base count i : ℕ) (s : Bank w) : Prop :=
  (s 41).val = (base+i) % 2^w ∧ (s 42).val=count ∧ (s 43).val=i ∧ (s 47).val=1

private theorem setup_run {base count : ℕ} (s : Bank w) (m : Memory w)
    (frame : (pub 0).val+71 < 2^w) (num : (m ((pub 0).val+46)).val=count)
    (ptr : (m ((pub 0).val+71)).val=base) :
    ∃ es t, Runs pub mac setup s m es t m ∧ traceCost es ≤ setup.slots ∧ Ready base count 0 t := by
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [setup,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,readings]
    have pos : w ≠ 0 := by rintro rfl; simp at frame
    omega
  obtain ⟨es,t,r,c,hr⟩ := setup.runReadOnly pub mac m s safe
  refine ⟨es,t,r,c,?_⟩
  change readings t 41 = _ ∧ readings t 42 = _ ∧ readings t 43 = _ ∧ readings t 47 = _
  have fit : base < 2^w := ptr ▸ (m ((pub 0).val+71)).isLt
  rw [hr]
  simp (config := {decide := true}) [setup,readFrame,Code.block,Code.evalNat,addressOp,readings,num,ptr,Nat.mod_eq_of_lt fit]

private theorem body_run {base count i : ℕ} (s : Bank w) (m : Memory w) (ready : Ready base count i s)
    (lt : i<count) (space : base+count ≤ 2^w)
    (scalar : ∀ bs, mac 1 [m (base+i)] bs = if bs.isEmpty then some .plus else none) :
    let es := [event m (base+i),tick w,tick w]
    ∃ t, Runs pub mac body s m es t m ∧ Ready base count (i+1) t ∧
      ∀ fs z mz, Runs pub mac body s m fs z mz → fs=es ∧ z=t ∧ mz=m := by
  intro es
  obtain ⟨ptr,num,idx,one⟩ := ready
  rw [Nat.mod_eq_of_lt (by omega)] at ptr
  have read : TeamRAM.previous m (.burst (base+i) 1) = [m (base+i)] := rfl
  have call : Runs pub mac (.call 1 41 47) s m [event m (base+i)] s m := by
    rw [private_iff]
    dsimp only
    rw [ptr,one,read]
    exact ⟨by omega,rfl,rfl,([], .plus),by simpa only [List.isEmpty_nil,ite_true] using scalar [],rfl⟩
  let u := Function.update s (41 : Reg) (PrivateRAM.BinaryOp.add.eval (s 41) (s 47))
  let t := Function.update u (43 : Reg) (PrivateRAM.BinaryOp.add.eval (u 43) (u 47))
  have a : Runs pub mac (.binary .add 41 41 47) s m [tick w] u m := .localStep _ rfl rfl
  have b : Runs pub mac (.binary .add 43 43 47) u m [tick w] t m := .localStep _ rfl rfl
  refine ⟨t,call.seq (a.seq b),?_,?_⟩
  · have limit := num ▸ (s 42).isLt
    simp (config := {decide := true}) [Ready,u,t,PrivateRAM.BinaryOp.eval,Fin.val_add,
      ptr,num,idx,one,Nat.mod_eq_of_lt (by omega : i+1 < 2^w),Nat.add_assoc]
  · intro fs z mz r
    obtain ⟨v,mv,gs,hs,rfl,first,rest⟩ := Runs.seq_iff.mp r
    obtain ⟨_,rfl,rfl,o,path,rfl⟩ := private_iff.mp first
    rw [ptr,one,read,scalar] at path
    obtain ⟨choices,sign⟩ : o.1=[] ∧ o.2=.plus := by cases h : o.1 <;> simp_all
    obtain ⟨rfl,rfl,rfl⟩ := (a.seq b).unique_of_deterministic (by decide) rest
    rw [ptr,one,read,choices,sign]
    exact ⟨rfl,rfl,rfl⟩

private theorem loop {base count : ℕ} (m : Memory w) (space : base+count ≤ 2^w)
    (scalar : ∀ i<count, ∀ bs, mac 1 [m (base+i)] bs = if bs.isEmpty then some .plus else none)
    (i : ℕ) (hi : i≤count) (s : Bank w) (ready : Ready base count i s) :
    ∃ es t, Runs pub mac (.whileLt 43 42 body) s m es t m ∧ traceCost es = 5*(count-i)+1 ∧
      FiniteScalarBatch.bursts es = (List.range' i (count-i)).map (fun j => event m (base+j)) ∧
      (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus) ∧
      ∀ fs z mz, Runs pub mac (.whileLt 43 42 body) s m fs z mz → fs=es ∧ z=t ∧ mz=m := by
  have num := ready.2.1
  have idx := ready.2.2.1
  by_cases done : i=count
  · rw [done]
    have guard : ¬ s 43 < s 42 := show ¬ (s 43).val < (s 42).val by omega
    refine ⟨_,s,.whileDone guard,?_,?_,?_,fun _ _ _ r => while_last r guard⟩
    · simp only [Nat.sub_self,Nat.mul_zero,Nat.zero_add]; rfl
    · simp [FiniteScalarBatch.bursts,FiniteScalarBatch.isBurst,tick]
    · simp [tick]
  · have lt : i<count := by omega
    have guard : s 43 < s 42 := show (s 43).val < (s 42).val by omega
    obtain ⟨u,first,next,unique⟩ := body_run (pub:=pub) s m ready lt space (scalar i lt)
    obtain ⟨ys,t,rest,cost,bursts,clean,only⟩ := loop m space scalar (i+1) lt u next
    refine ⟨_,t,.whileStep guard first rest,?_,?_,?_,?_⟩
    · change 1+(2+(1+(1+traceCost ys))) = _
      omega
    · have h : count-i = (count-(i+1))+1 := by omega
      change event m (base+i) :: FiniteScalarBatch.bursts ys = _
      rw [bursts,h,List.range'_succ,List.map_cons]
    · intro e he
      simp only [List.cons_append,List.nil_append,List.mem_cons] at he
      rcases he with rfl | rfl | rfl | rfl | h
      all_goals first | exact ⟨rfl,rfl⟩ | exact clean _ h
    · intro fs z mz r
      obtain ⟨gs,b,mb,zs,rfl,step,tailRun⟩ := while_next r guard
      obtain ⟨rfl,rfl,rfl⟩ := unique _ _ _ step
      obtain ⟨rfl,rfl,rfl⟩ := only _ _ _ tailRun
      exact ⟨rfl,rfl,rfl⟩
termination_by count-i

/-- All returning runs have the same trace, terminal bank, and original memory.
Their ordered bursts call routine one on exactly the stored local scalar words.
The charge is at most ten setup ticks, five ticks per word, and one final guard. -/
theorem run {base count : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (frame : (pub 0).val+71 < 2^w)
    (num : (m ((pub 0).val+46)).val=count) (ptr : (m ((pub 0).val+71)).val=base)
    (space : base+count ≤ 2^w)
    (scalar : ∀ i<count, ∀ bs, mac 1 [m (base+i)] bs = if bs.isEmpty then some .plus else none) :
    ∃ es t, Runs pub mac code s m es t m ∧ traceCost es ≤ setup.slots+5*count+1 ∧
      FiniteScalarBatch.bursts es = (List.range count).map (fun i => event m (base+i)) ∧
      (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus) ∧
      ∀ fs z mz, Runs pub mac code s m fs z mz → fs=es ∧ z=t ∧ mz=m := by
  obtain ⟨gs,u,first,setupCost,ready⟩ := setup_run (mac:=mac) s m frame num ptr
  obtain ⟨ys,t,rest,cost,bursts,clean,only⟩ := loop (pub:=pub) m space scalar 0 (Nat.zero_le _) u ready
  refine ⟨_,t,first.seq rest,?_,?_,?_,?_⟩
  · rw [show traceCost (gs++ys) = traceCost gs+traceCost ys from VPVNP.RAMBuckets.cost_append ..]
    omega
  · have empty := noBursts first (by decide)
    change FiniteScalarBatch.bursts (gs++ys) = _
    rw [show FiniteScalarBatch.bursts (gs++ys) = FiniteScalarBatch.bursts gs++FiniteScalarBatch.bursts ys from List.filter_append ..,
      empty,List.nil_append,bursts]
    simp [List.range_eq_range']
  · exact fun e h => (List.mem_append.mp h).elim (first.unsigned_events (by decide) e) (clean e)
  · intro fs z mz r
    obtain ⟨v,mv,ts,ss,rfl,init,last⟩ := Runs.seq_iff.mp r
    obtain ⟨rfl,rfl,rfl⟩ := first.unique_of_deterministic (by decide) init
    obtain ⟨rfl,rfl,rfl⟩ := only _ _ _ last
    exact ⟨rfl,rfl,rfl⟩

/-- Every native instruction of the scan respects a cap of one extra word. -/
theorem burst_bound {m : Memory w} {base count : ℕ} {es : List (TeamRAM.Event w)}
    (calls : FiniteScalarBatch.bursts es = (List.range count).map (fun i => event m (base+i))) :
    ∀ e ∈ es, e.action.extra ≤ 1 := by
  intro e he
  cases ha : e.action with
  | ordinary => exact Nat.zero_le 1
  | burst a n =>
    have h : e ∈ FiniteScalarBatch.bursts es :=
      List.mem_filter.mpr ⟨he,by simp [FiniteScalarBatch.isBurst,ha]⟩
    rw [calls] at h
    obtain ⟨i,_,hi⟩ := List.mem_map.mp h
    rw [← hi] at ha
    cases ha
    exact le_rfl

end FiniteEvaluator.CubeScan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteProfileArena
section
/-! # Contiguous wide startup allocation for the finite-field history reader

The finite bootstrap copies the entire serialized preamble and its 81 extension words.
One processor can hold multiple copied bits. The pin banks follow the copied exterior
header and the guarded history interpreter starts above both banks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.ProfileArena

open VPVNP BurstRAM TeamContraction ProcessorSlots Routing RoutingISA RoutingISA.Pins
open GeometryAdvice PackedHistoryCircuit

variable {R r t d link inner n W : ℕ} {Edge : Type}
variable (G : Wiring R r t d link inner n Edge) (L : WireLayout (R+1) r link)

/-- Physical layout of the input, scalar frame, wide dense copy, common header and pin banks. -/
def arena (pre : List (Word W)) : StartupArena :=
  ⟨R+1,r,G.program.length+t,link,L.header,(pre.length+81)*W⟩

/-- Bootstrap stripe descriptor pointing into the dense copy immediately after the frame. -/
def advice (A : StartupArena) (start : ℕ) : AdviceLayout := ⟨start,A.copied,A.dense⟩

variable (pre : List (Word W)) (ext : Fin 81 → Word W) (ref : Fin d → Bool)
local notation "A" => arena G L pre
local notation "lit" => G.program.length+t

/-- The exact scalar tuple read by the finite field program. The finite reference base
is the start of the preamble. -/
def operands (start : ℕ) (u : Fin (R+1)) : PacketOperands :=
  operandsAtSite G u (A).ibase (A).hbase (A).dense (A).frame L.header (A).broadcastBase
    (advice A start) (⟨pre,ext,ref⟩ : ReferencePacket W d)

/-- Static checks for the physical boot, copied profile, and pin sweep. -/
structure Placed (B : PacketOperands) (reserve stop : ℕ) : Prop where
  scalar : B.Fits W
  broadcast : B.broadcast.Fits W B.frameBase
  count : B.advice.count = (pre.length+81)*W
  bootRoom : B.advice.offset + FiniteBoot.width B.advice.count r ≤ B.layout.literal
  extension : ExtendedFrame.Fits W B.frameBase B.advice.dst pre.length
  frameEnd : B.frameBase+112 ≤ B.broadcastBase
  profileEnd : B.broadcastBase+1+reserve ≤ (A).next
  stopFits : stop < 2^W
  inputClear : PinClear B.layout 0 (B.layout.processors*B.layout.stride)
  frameClear : PinClear B.layout B.frameBase 112
  headerClear : PinClear B.layout B.broadcastBase B.header
  pinWidth : B.layout.width ≤ B.layout.count
  loopFit : LoopFits W B.layout

set_option maxRecDepth 3000 in
/-- All addresses and scalar operands follow from a single upper address ceiling.
The bound on the bootstrap copy is its rounded width in the real literal. -/
theorem placed (start reserve stop : ℕ) (u : Fin (R+1)) (header : 1+reserve ≤ L.header)
    (boot : start+FiniteBoot.width (A).copied r ≤ lit) (pins : d ≤ r*lit)
    (below : (A).next ≤ stop) (ceiling : stop < 2^W) :
    Placed G L pre (operands G L pre ext ref start u) reserve stop := by
  let B := operands G L pre ext ref start u
  have three := L.three
  let edge : Routing.Block (R+1) := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),Nat.zero_lt_one⟩
  have blockFit : L.header ≤ link*r := by have := L.fits edge; rw [Nat.mul_comm]; omega
  have positive : 0<L.header := by omega
  have procs : 0<r := Nat.pos_of_mul_pos_left (positive.trans_le blockFit)
  have peers : 0<link := Nat.pos_of_mul_pos_right (positive.trans_le blockFit)
  have litPos : 0<lit := by have : 0 < FiniteBoot.width (A).copied r := Nat.zero_lt_succ _; omega
  have large : (A).frame+112+(A).copied+L.header+2*(A).count < 2^W := by
    have last := below.trans_lt ceiling
    change (A).frame+112+(A).copied+L.header+(A).count+(A).count < 2^W at last
    omega
  have wordPos : 0<W := by
    by_contra! hz
    have zero : W=0 := by omega
    have wall : 112 < 2^W := by omega
    rw [zero,pow_zero] at wall
    omega
  have copied : (A).copied = (pre.length+81)*W := rfl
  have entries : pre.length ≤ (A).copied := copied ▸ (Nat.le_add_right pre.length 81).trans (Nat.le_mul_of_pos_right _ wordPos)
  have stride : B.layout.stride = (A).stride := by change lit+R*link+lit = 2*lit+((R+1)-1)*link; simp; omega
  have frame : B.layout.processors*B.layout.stride = (A).frame := by rw [stride]; rfl
  have strideLe : (A).stride ≤ (A).frame := Nat.le_mul_of_pos_left _ procs
  have litLe : lit ≤ (A).stride := by change lit ≤ 2*lit+((R+1)-1)*link; omega
  have teamLe : R+1 ≤ (A).stride := by
    have := Nat.le_mul_of_pos_right R peers
    change R+1 ≤ 2*lit+((R+1)-1)*link; simp; omega
  have linkLe : link ≤ (A).stride := by
    have := Nat.le_mul_of_pos_left link (by omega : 0<R)
    change link ≤ 2*lit+((R+1)-1)*link; simp; omega
  have processors : r ≤ (A).count := Nat.le_mul_of_pos_right _ litPos
  have pin : d ≤ (A).count := pins
  have ib : (A).ibase = (A).frame+112+(A).copied+L.header := rfl
  have hb : (A).hbase = (A).ibase+(A).count := rfl
  have next : (A).next = (A).hbase+(A).count := rfl
  have broad : (A).broadcastBase = (A).frame+112+(A).copied := rfl
  change Placed G L pre B reserve stop
  refine ⟨?_,?_,rfl,boot,?_,?_,?_,ceiling,?_,?_,?_,pin,?_⟩
  · intro x hx
    change x ∈ [(A).frame,u.val,R+1,r,lit,link,L.header,(A).ibase,(A).hbase,d,(A).dense,(A).broadcastBase,
      start,(A).copied,(A).dense,pre.length,W] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    have own := u.isLt
    have hw : W<2^W := Nat.lt_two_pow_self
    have dense : (A).dense=(A).frame+112 := rfl
    rcases hx with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> subst x <;> omega
  · exact ⟨three,u.isLt,procs,peers,positive,blockFit,le_rfl,
      by change (A).frame+31 ≤ (A).broadcastBase; omega,
      by change (A).broadcastBase+L.header < 2^W; omega⟩
  · refine ⟨by change (A).frame+112 < 2^W; omega,le_rfl,?_⟩
    change (A).frame+112+pre.length*W+81*W < 2^W
    have : pre.length*W+81*W=(A).copied := by rw [copied,Nat.add_mul]
    omega
  · change (A).frame+112 ≤ (A).broadcastBase; omega
  · change (A).broadcastBase+1+reserve ≤ (A).next; omega
  · unfold PinClear
    rw [frame]
    exact ⟨Or.inl (by change 0+(A).frame ≤ (A).ibase; omega),Or.inl (by change 0+(A).frame ≤ (A).hbase; omega)⟩
  · exact ⟨Or.inl (by change (A).frame+112 ≤ (A).ibase; omega),Or.inl (by change (A).frame+112 ≤ (A).hbase; omega)⟩
  · exact ⟨Or.inl (by change (A).broadcastBase+L.header ≤ (A).ibase; omega),
      Or.inl (by change (A).broadcastBase+L.header ≤ (A).hbase; omega)⟩
  · refine ⟨litPos,fun i hi => (livePinAddress_lt B.layout hi).trans_le ?_,?_,?_⟩
    · rw [frame]; omega
    · intro i hi; change i<(A).count at hi; change (A).ibase+i < 2^W; omega
    · intro i hi _; change i<(A).count at hi; change (A).hbase+i < 2^W; omega

/-- The two actual serialized stripes and the data half-tail occupy disjoint ranges in
the field literal. The geometry width uses the true packet bit count. -/
theorem stripes (D : Packing.Directory.Layout) (start free reserve k o b : ℕ) (u : Fin (R+1))
    (hr : 1≤r) (size : start+free=D.literal) (litEq : D.literal=lit)
    (boot : start+FiniteBoot.width (A).copied r ≤ lit/4)
    (geometry : lit/4+GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve k o b*W) r ≤ lit-lit/2) :
    let ell := GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve k o b*W) r
    let f := (operands G L pre ext ref start u).broadcast
    JointRoom D start free (FiniteBoot.bootStripe (advice A start) f (pre.length+81))
      (Allocation.stripe (A).next reserve k o b (lit/4) ell) ∧
      0<ell ∧ lit/4+ell≤lit ∧ GeometryOutput.packetCount reserve k o b*W ≤ r*ell := by
  intro ell f
  refine ⟨⟨size,le_rfl,boot,?_⟩,Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..),?_,
    GeometryAdviceRate.stripe_capacity _ hr⟩
  · rw [litEq]; exact geometry
  · exact geometry.trans (Nat.sub_le ..)

end FiniteDiagonal.ProfileArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryGeometryInput
section
/-! # Geometry operands obtained from the booted site and the copied physical header

The public queries begin immediately after the mode bit. The circuit program comes from the
second literal stripe, and the remaining operand words come from the extension of the chosen
reader packet. This connects the actual startup memory to the multi-output circuit evaluator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader
open GeometryAdvice GeometryFrameEncoding DiagonalResidueRAM

/-- Physical word addresses of the varying public profile pins. -/
def profileSources (f : BroadcastFrame) {reserve : ℕ} (i : Fin reserve) := f.dst+1+i.val

private theorem installed_resident {w : ℕ} (m : Memory w) (base : ℕ) (fs : Fin 81 → Word w)
    (fields : ∀ i, m (base+31+i.val) = fs i) : ExtendedFrame.installed m base fs = m := by
  funext addr
  by_cases h : base+31 ≤ addr ∧ addr < base+112
  · let i : Fin 81 := ⟨addr-(base+31),by omega⟩
    have eq : base+31+i.val = addr := by dsimp [i]; omega
    rw [← eq,ExtendedFrame.installed_at,fields]
  · exact ExtendedFrame.installed_outside m base fs addr (by omega)

/-- The ordinary boot layout and the public stripe reader use the same physical processor
count, literal width, and distance between successive processors. -/
theorem packet_dimensions {L : Pins.Layout} {f : BroadcastFrame} {A : AdviceLayout} {k w : ℕ}
    {pub : Arg → ℕ} {mem : ℕ → ℕ} (h : PacketFrame L f A k w pub mem) :
    L.processors = f.processors ∧ L.literal = f.literal ∧ L.stride = f.stride := by
  obtain ⟨_,teams,procs,literal,link,_,_⟩ := h.broadcast
  refine ⟨h.pins.processors.symm.trans procs,h.pins.literal.symm.trans literal,?_⟩
  rw [Pins.Layout.stride,Pins.Layout.offset,← h.pins.literal,literal,← h.pins.teams,teams,← h.pins.link,link,
    BroadcastFrame.stride]; omega

/-- The copied evaluation prefix and jointly programmed literal supply all the native
geometry inputs on their actual addresses. The geometry can use arbitrary initialized
or uninitialized values in all of its scratch regions. -/
theorem profile_geometry_input {w reserve o b d teams tallyDim : ℕ} {L : Pins.Layout}
    (P : Pins.ProcessorFields L) (f : BroadcastFrame) (A : AdviceLayout) (rp : ReferencePacket w d)
    (pub : Arg → Word w) (m : Memory w) (word : Fin reserve → Bool)
    (declarations : List Bool) (tally extra : ℕ) (claims : Fin teams → Fin tallyDim → ℕ)
    (post : ProfileOperands P f A rp pub (padded (evaluation (List.ofFn word++declarations) tally claims) extra) m)
    (D : Packing.Directory.Layout) (head free team : ℕ) (boot : Stripe) (bootBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (t : Table (Fin reserve ⊕ Fin 0) o b)
    (fresh off ell : ℕ) (old : Fin 81 → Word w) (fit : f.Fits w (pub 0).val) :
    let st := Allocation.stripe fresh reserve t.size o b off ell
    let dest := Allocation.output fresh reserve t.size o b w
    let packed := Allocation.packed fresh reserve t.size o b w
    let src := profileSources (reserve := reserve) f
    let bits := serialized (packet (w := w) fresh packed t src)
    let fs := Allocation.fields old fresh reserve t.size o b off ell
    JointImage D head free boot st bootBits bits strings team P → rp.extension = fs →
    (pub 0).val+112 ≤ f.dst → f.dst+1+reserve ≤ fresh → b ≤ w → 0 < ell →
    off+ell ≤ f.literal → GeometryOutput.packetCount reserve t.size o b*w ≤ f.processors*ell →
    Allocation.stop fresh reserve t.size o b w < 2^w →
    st.Fits f w (pub 0).val ∧ GeometryOutput.Placement pub dest fresh packed st.dense src t ∧
      PhysicalInput pub m f st L P dest fresh packed src t word := by
  intro st dest packed src bits fs image ext past before width positive literal cap room
  have dims := packet_dimensions post.frame
  have clear (i : Fin reserve) : (pub 0).val+112 ≤ src i := by change _ ≤ f.dst+1+i.val; omega
  have srcBefore (i : Fin reserve) : src i < fresh := by have := i.isLt; change f.dst+1+i.val < _; omega
  have frame : (pub 0).val+112 ≤ fresh := by omega
  have stripe := Allocation.stripe_fits pub fresh off ell f t frame positive literal cap room
  have place := Allocation.placement pub fresh t src frame srcBefore width room
  have keep := image.stripe_install_eq false st bits (by simp) positive (by
    dsimp only [bits]; rw [serialized_length,packet_length,dims.1]; exact cap)
  have fields (i : Fin 81) : m ((pub 0).val+31+i.val) = fs i := (post.extension i).trans (congrFun ext i)
  have fixed := installed_resident m (pub 0).val fs fields
  have litword : f.literal < 2^w := post.frame.broadcast.2.2.2.1 ▸ (m ((pub 0).val+3)).isLt
  have read (i : Fin reserve) : m (src i) = wordBit w (word i) :=
    profile_word_at_padded word declarations claims post.header i
  have h := Allocation.physicalInput pub m old fresh off ell f L P src t word dims post.frame.broadcast fit
    srcBefore (fun i => Or.inr (clear i)) read (by omega) (by omega) room
  have input : (st.install P bits).ContainsInput m := keep.symm ▸ post.input
  exact ⟨stripe,place,fixed ▸ h input⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryGeometryExecute
section
/-! # Executing the guarded history and its public row emitter on the real geometry table

The program's active inputs are the profile words delivered by the common header. A returning
trace produces the emitter's actual rows. Every unassigned profile suffix bit and the recursive
validity flag are checked by the gate interpreter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots JointHeader GeometryAdvice GeometryFrameEncoding
open VerifierNetwork DiagonalResidueRAM

/-- A successful geometry trace, with its address readback, full clock, untouched lower
memory, and unique sequence of physical choices. -/
structure GeometryReturn {w o : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (bank : Bank w) (m : Memory w) (fresh dest clock : ℕ) (output : Fin o → ℕ)
    (trace : List (TeamRAM.Event w)) (after : Bank w) (result : Memory w) : Prop where
  /-- Full fixed native table execution. -/
  run : Runs pub mac reconstruct bank m trace after result
  /-- True ordinary ticks, including stripe delivery and output-word packing. -/
  time : traceCost trace ≤ clock
  /-- Each output address holds the integer value of the selected frame bits. -/
  words : ∀ i, readings result (dest+i.val) = output i
  /-- All earlier allocated words survive. -/
  preserved : ∀ a < fresh, result a = m a
  /-- Ordinary one-tick events with no local choices and total sign positive. -/
  effects : traceCost trace = trace.length ∧ signedWeight trace = 1 ∧ trace.flatMap TeamRAM.Event.choices = []
  /-- The interpreter's chronological trace and its per-event choice lists are unique. -/
  unique : ∀ bits fs, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,bank⟩ m bits = some fs ↔
    fs = trace ∧ bits = trace.map TeamRAM.Event.choices

variable {σ S V : Type*} [Fintype σ] [Fintype S] [Fintype V]
variable {active reserve o b w : ℕ}

/-- The shared geometry input table, selected once before any profile word is received. -/
noncomputable def geometryTable (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active)
    (fit : active ≤ reserve) (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool) :=
  GeometryFrameEncoding.compile (exportRows history order fit emit) (profilePins x)

/-- Word array produced by the original row emitter on the true terminal state and all the
physical public pins. -/
noncomputable def emittedWords (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active)
    (fit : active ≤ reserve) (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool)
    (word : Fin reserve → Bool) (i : Fin o) : ℕ :=
  ParseBatchSort.value (fun j => emit.eval (Sum.elim (Sum.elim x word)
    (fun v => history.eval (Sum.elim x (readProfile order fit word)) (.inl v))) (i,j))

set_option maxRecDepth 4000 in
/-- Actual public execution iff the active history is valid and all reserved tail words are
zero. The caller's inputs are exactly the boot result and the jointly assigned literal from
its chosen reader site. No populated circuit valuation or decoded table is supplied. -/
theorem checked_geometry_runs {d teams tallyDim : ℕ} {L : Pins.Layout}
    (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active) (fit : active ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool)
    (P : Pins.ProcessorFields L) (f : BroadcastFrame) (A : AdviceLayout) (rp : ReferencePacket w d)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (m : Memory w)
    (word : Fin reserve → Bool) (declarations : List Bool) (tally extra : ℕ) (claims : Fin teams → Fin tallyDim → ℕ)
    (post : ProfileOperands P f A rp pub (padded (evaluation (List.ofFn word++declarations) tally claims) extra) m)
    (D : Packing.Directory.Layout) (head free team : ℕ) (boot : Stripe) (bootBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (fresh off ell : ℕ) (old : Fin 81 → Word w)
    (froom : f.Fits w (pub 0).val) :
    let t := geometryTable history order fit emit x
    let st := Allocation.stripe fresh reserve t.size o b off ell
    let packed := Allocation.packed fresh reserve t.size o b w
    let bits := serialized (packet (w := w) fresh packed t (profileSources f))
    let fs := Allocation.fields old fresh reserve t.size o b off ell
    let ok := validProfile order fit (fun g => history.eval (Sum.elim x g) (.inr ()) = true) word
    JointImage D head free boot st bootBits bits strings team P → rp.extension = fs →
    (pub 0).val+112 ≤ f.dst → f.dst+1+reserve ≤ fresh → b ≤ w → 0 < ell →
    off+ell ≤ f.literal → GeometryOutput.packetCount reserve t.size o b*w ≤ f.processors*ell →
    Allocation.stop fresh reserve t.size o b w < 2^w →
      ((∃ es guesses, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,bank⟩ m guesses = some es) ↔ ok) ∧
      (ok → ∃ es after result, GeometryReturn pub mac bank m fresh (Allocation.dest fresh reserve t.size o b)
        (GeometryAdviceRate.ticks t.size reserve o b w) (emittedWords history order fit emit x word) es after result) := by
  intro t st packed bits fs ok im ext hp hs bw hw lit cap room
  let l := Allocation.output fresh reserve t.size o b w
  let src := profileSources (reserve := reserve) f
  let g := exportRows history order fit emit
  let pins := profilePins (reserve := reserve) x
  let val := Sum.elim x word
  obtain ⟨space,place,input⟩ := profile_geometry_input P f A rp pub m word declarations tally extra claims post
    D head free team boot bootBits strings t fresh off ell old froom im ext hp hs bw hw lit cap room
  have result := frame_execute pub mac bank m f st L P l fresh packed src g pins word froom space place input
  rw [show (fun i => (pins i).elim (Sum.elim word Fin.elim0) id) = val from profilePins_eval x word] at result
  have guard := exportRows_valid history order fit emit x word
  refine ⟨result.1.trans guard,fun valid => ?_⟩
  have hv : g.eval val (.inr ()) = true := guard.mpr valid
  obtain ⟨es,after,out,run,time,words,uniq⟩ := result.2 hv
  have passing : GeometryOutput.validBit t (Sum.elim word Fin.elim0) = true :=
    (GeometryOutput.compiled_valid g pins _).trans ((profilePins_eval x word).symm ▸ hv)
  obtain ⟨ds,z,other,run',_,choices,image⟩ := reconstruct_runs pub mac bank m f st L P l fresh packed src t word
    froom space place input passing
  obtain rfl := ((uniq _ ds).mp run'.execute).1
  obtain ⟨_,rfl,rfl⟩ := run.eq_of_shared_events run' (tail := []) (tail' := []) rfl
  have plain := plain_return reconstruct (by decide) run
  refine ⟨_,_,_,run,time,?_,?_,⟨plain.1,plain.2,choices⟩,uniq⟩
  · intro i
    have eq : (fun j => g.eval val (.inl (i,j))) = _ := funext (fun j => exportRows_bit history order fit emit x word (i,j))
    change (out (l.dest+i.val)).val = _
    rw [words i,eq]
    exact word_val w _ ((ParseBatchSort.value_lt _).trans_le (Nat.pow_le_pow_right (by decide) bw))
  · intro addr h
    have below : addr < l.temp ∧ addr < l.dest ∧ addr < packed ∧ addr < st.dense := by
      dsimp [l,packed,st,Allocation.output,Allocation.packed,Allocation.dense,Allocation.dest,Allocation.temp,Allocation.stripe]; omega
    exact (image.outside addr (Or.inl h) (Or.inl below.2.2.1) (Or.inl below.1) (Or.inl below.2.1)).trans
      (st.image_outside m (Or.inl below.2.2.2))

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryGeometryRate
section
/-! # The copied profile, its physical row outputs and all five scratch regions

The charged gate list includes the true history circuit, the sparse emitter and the test
of the unused broadcast bits. The same uniform polylogarithmic bound that pays for the
native reader pays for the complete address reservation above the chosen startup arena.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM VerifierNetwork TeamContraction TeamScales GeometryAdvice GeometryAdviceRate Filter

/-- When native words and output fields are nonempty, four copies of the literal packet bit
length pay for every scratch word from the first gate valuation to the final end sentinel. -/
theorem geometry_stop_packet (fresh u k o b w : ℕ) (hb : 1 ≤ b) (hw : 1 ≤ w) :
    Allocation.stop fresh u k o b w ≤ fresh + 4*(packetWords k u o b*w) := by
  have outputs : o ≤ o*b := Nat.le_mul_of_pos_right _ hb
  have copies : packetWords k u o b ≤ packetWords k u o b*w := Nat.le_mul_of_pos_right _ hw
  unfold Allocation.stop Allocation.packed Allocation.dense Allocation.dest Allocation.temp GeometryOutput.packetCount
  unfold packetWords at copies ⊢; omega

/-- A geometry charge below the rounded physical clock uses at most one further batch of
`r*n` memory addresses, uniformly in the public circuit and number of processors. -/
theorem eventually_geometry_addresses {γ : ℝ} (gap : γ < 1) : ∀ᶠ n : ℕ in atTop,
    ∀ (r fresh k u o b W : ℕ), 1 ≤ b → 1 ≤ W →
    ticks k u o b W+packetWords k u o b*W ≤ r*width n γ →
    Allocation.stop fresh u k o b W ≤ fresh+r*n := by
  filter_upwards [eventually_rpow_gap gap 4] with n bound
  intro r fresh k u o b W hb hw charged
  have floor : (width n γ : ℝ) ≤ (n : ℝ)^γ := Nat.floor_le (by positivity)
  have scale : 4*width n γ ≤ n := by
    apply (Nat.cast_le (α := ℝ)).mp
    simp only [Nat.cast_mul,Nat.cast_ofNat,Real.rpow_one] at bound ⊢
    exact (mul_le_mul_of_nonneg_left floor (by norm_num : (0:ℝ) ≤ 4)).trans bound
  calc
    _ ≤ fresh+4*(packetWords k u o b*W) := geometry_stop_packet fresh u k o b W hb hw
    _ ≤ fresh+4*(r*width n γ) := by omega
    _ = fresh+r*(4*width n γ) := by ring
    _ ≤ _ := by gcongr


/-- Reserve the demand directory before the first geometry valuation. Its half of the
`r*n` allowance and the rounded geometry packet fit in the same native address interval. -/
theorem eventually_reserved_geometry {γ : ℝ} (gap : γ < 1) : ∀ᶠ n : ℕ in atTop,
    ∀ (r base reserve k u o b W : ℕ), 2*reserve ≤ r*n → 1 ≤ b → 1 ≤ W →
    packetWords k u o b*W ≤ r*width n γ → Allocation.stop (base+reserve) u k o b W ≤ base+r*n := by
  filter_upwards [eventually_rpow_gap gap 8] with n bound
  intro r base reserve k u o b W reserved hb hw charge
  have floor : (width n γ : ℝ) ≤ (n : ℝ)^γ := Nat.floor_le (by positivity)
  have scale : 8*width n γ ≤ n := by
    apply (Nat.cast_le (α := ℝ)).mp
    simp only [Nat.cast_mul,Nat.cast_ofNat,Real.rpow_one] at bound ⊢
    exact (mul_le_mul_of_nonneg_left floor (by norm_num : (0:ℝ) ≤ 8)).trans bound
  have half : 8*(packetWords k u o b*W) ≤ r*n := calc
    _ ≤ 8*(r*width n γ) := Nat.mul_le_mul_left _ charge
    _ = r*(8*width n γ) := by ring
    _ ≤ _ := Nat.mul_le_mul_left r scale
  have stop := geometry_stop_packet (base+reserve) u k o b W hb hw
  omega

/-- The actual compiled profile table fits its public stripe and the free memory above
startup, while all interpreted gate, bit and output passes are charged at the 0.95 exponent.
The charge counts the concrete Boolean gates and all physical input and output bits. -/
theorem eventually_profile_geometry (D E : ℕ) {α : ℝ} (hα : (95/100:ℝ) < 1-α/3) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      ∀ (p : UniversalMachine.Program) (args regs : ℕ), ∀ᶠ n : ℕ in atTop,
      ∀ {X Y V : Type*} [Fintype X] [Fintype Y] [Fintype V], ∀ {active reserve o b : ℕ} (r W fresh : ℕ)
      (history : Frame (X ⊕ Y) (V ⊕ Unit)) (order : Y ≃ Fin active) (fit : active ≤ reserve)
      (emit : Frame ((X ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : X → Bool),
      1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → 1 ≤ b → 1 ≤ W →
      ((history.size+emit.size+3*(reserve-active)+3+reserve+o*b : ℕ):ℝ) ≤
        A*r*(n:ℝ)^(93/100:ℝ)*(logWidth r n:ℝ)^D → (W:ℝ) ≤ B*(logWidth r n:ℝ)^E →
      let t := geometryTable history order fit emit x
      let bits := packetWords t.size reserve o b*W
      ticks t.size reserve o b W+bits ≤ r*width n (95/100:ℝ) ∧
      Allocation.stop fresh reserve t.size o b W ≤ fresh+r*n ∧
      entryLiteral p (W+1) n (ProcessorSlots.prefixCapacity r args regs W n+1) < literal α n/4 ∧
      bits ≤ r*stripeWidth bits r ∧ stripeWidth bits r ≤ literal α n/8 ∧
      literal α n/4+stripeWidth bits r ≤ literal α n-literal α n/2 := by
  obtain ⟨ω,hω,budget⟩ := eventually_fits D E hα
  refine ⟨ω,hω,fun A B hA hB p args regs => ?_⟩
  filter_upwards [budget A B hA hB p args regs,eventually_geometry_addresses (by norm_num : (95/100:ℝ)<1)] with n pay room
  intro X Y V _ _ _ active reserve o b r W fresh history order fit emit x hr small hb hw size word t bits
  have charge := pay r (history.size+emit.size+3*(reserve-active)+3) t.size reserve o b W hr small hb
    (exportRows_size history order fit emit x) size word
  exact ⟨charge.1,room r fresh t.size reserve o b W hb hw charge.1,charge.2⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryPinGeometry
section
/-! # Every substituted pin choice reaches the geometry table with its real copied profile

The native evaluation branch performs its finite pin guess before interpreting the history.
All its returns are indexed by the actual guessed bits. The geometry trace following any such
return is unique if its public history is valid and is absent otherwise.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots JointHeader GeometryAdvice GeometryFrameEncoding VerifierNetwork

/-- The setup words and pointer bounds for the history circuit's actual physical installation.
These depend on the public circuit and fixed allocation, independently of the trial profile. -/
structure ProfileAllocation {reserve o b w d : ℕ} {L : Pins.Layout} (P : Pins.ProcessorFields L)
    (f : BroadcastFrame) (rp : ReferencePacket w d) (pub : Arg → Word w)
    (D : Packing.Directory.Layout) (head free team : ℕ) (boot : Stripe) (bootBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (t : Table (Fin reserve ⊕ Fin 0) o b)
    (fresh off ell : ℕ) (old : Fin 81 → Word w) : Prop where
  /-- The input processors hold the actual serialized geometry packet and private site strings. -/
  image : JointImage D head free boot (Allocation.stripe fresh reserve t.size o b off ell) bootBits
    (serialized (packet (w := w) fresh (Allocation.packed fresh reserve t.size o b w) t (profileSources f))) strings team P
  /-- The chosen reference packet carries the physical geometry operands. -/
  extension : rp.extension = Allocation.fields old fresh reserve t.size o b off ell
  /-- Logical broadcast and processor input ranges fit the machine word. -/
  broadcast : f.Fits w (pub 0).val
  /-- The copied header follows all ordinary and extended frame fields. -/
  headerAfter : (pub 0).val+112 ≤ f.dst
  /-- The copied profile finishes before the five geometry working regions. -/
  profileEnd : f.dst+1+reserve ≤ fresh
  /-- An emitted word fits. -/
  width : b ≤ w
  /-- The deinterleaver uses positive width. -/
  positive : 0 < ell
  /-- The physical stripe fits each literal. -/
  literal : off+ell ≤ f.literal
  /-- The serialized geometry packet fits all stripes. -/
  capacity : GeometryOutput.packetCount reserve t.size o b*w ≤ f.processors*ell
  /-- The last allocated geometry word and its sentinel fit. -/
  stop : Allocation.stop fresh reserve t.size o b w < 2^w

variable {σ S V : Type*} [Fintype σ] [Fintype S] [Fintype V] {active reserve o b w : ℕ}

/-- All the native index-guess returns, with the exact geometry acceptance criterion,
complete trace and public words after each one. -/
theorem pin_geometry_runs {d teams tallyDim : ℕ} {L : Pins.Layout}
    (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active) (fit : active ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool)
    (P : Pins.ProcessorFields L) (f : BroadcastFrame) (A : AdviceLayout) (rp : ReferencePacket w d)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (m : Memory w)
    (word : Fin reserve → Bool) (declarations : List Bool) (tally extra : ℕ) (claims : Fin teams → Fin tallyDim → ℕ)
    (post : ProfileOperands P f A rp pub (padded (evaluation (List.ofFn word++declarations) tally claims) extra) m)
    (D : Packing.Directory.Layout) (head free team : ℕ) (boot : Stripe) (bootBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (fresh off ell : ℕ) (old : Fin 81 → Word w) :
    let t := geometryTable history order fit emit x
    let ok := validProfile order fit (fun g => history.eval (Sum.elim x g) (.inr ()) = true) word
    ProfileAllocation P f rp pub D head free team boot bootBits strings t fresh off ell old →
    PinClear L 0 P.header.length → PinClear L (pub 0).val 112 →
    PinClear L f.dst (padded (evaluation (List.ofFn word++declarations) tally claims) extra).length →
    L.width ≤ L.count → Pins.LoopFits w L →
    ∃ pins : (Fin L.guessWidth → Bool) ≃ Pins.Return pub mac bank m,
    (∀ g, (pins g).val.2.2 = Pins.preparedMemory L (Pins.extendGuess g) m L.count) ∧ ∀ g,
      let h := pins g
      h.val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost h.val.1 ≤ pinSetup.slots + 17*L.count+1 ∧
      ((∃ es choices, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,h.val.2.1⟩ h.val.2.2 choices = some es) ↔ ok) ∧
      (ok → ∃ es after result, GeometryReturn pub mac h.val.2.1 h.val.2.2 fresh (Allocation.dest fresh reserve t.size o b)
        (GeometryAdviceRate.ticks t.size reserve o b w) (emittedWords history order fit emit x word) es after result) := by
  intro t ok alloc ci cf ch width loops
  obtain ⟨dims,lit,stride⟩ := packet_dimensions post.frame
  have ff := alloc.broadcast
  have fs := ff.frame
  have fe := ff.out
  have fn := ff.input
  have nt := ff.three
  have hp := ff.procs
  have hstr : L.stride < 2^w := by rw [stride]; have := Nat.le_mul_of_pos_left f.stride hp; omega
  have ht : 0 < L.teams := by
    have he := post.frame.pins.teams.symm.trans post.frame.broadcast.2.1; omega
  have hc : L.count < 2^w := by
    change L.processors*L.literal < 2^w
    have lb : f.literal ≤ f.stride := by unfold BroadcastFrame.stride; omega
    rw [dims,lit]; exact (Nat.mul_le_mul_left _ lb).trans_lt (by omega)
  obtain ⟨pins,eff⟩ := Pins.preparePins_exact L pub mac m bank post.frame.pins (by change (pub 0).val+24 < _; omega)
    ht hstr hc width loops
  refine ⟨pins,fun g => (eff g).2.2.2.2,fun g => ?_⟩
  have h := eff g
  have copied := post.prepared (Pins.extendGuess g) ci cf ch
  rw [← h.2.2.2.2] at copied
  have run := checked_geometry_runs history order fit emit x P f A rp pub mac (pins g).val.2.1 (pins g).val.2.2
    word declarations tally extra claims copied D head free team boot bootBits strings fresh off ell old alloc.broadcast
    alloc.image alloc.extension alloc.headerAfter alloc.profileEnd alloc.width alloc.positive alloc.literal alloc.capacity alloc.stop
  exact ⟨h.1,h.2.1,run⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFreePreparation
section
/-! # Recovering the one substituted index across all native team routes

The first team supplies the substitution choices. Every other team's
returned setup clamps its whole second field. The protected input range
survives geometry, directory compilation, data and pair writers, and
the native scheduler before being sent to its final grouped locations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing TeamContraction RoutingISA RoutingISA.Transmission RoutingISA.Pins
open VPVNP.BurstRAM
open scoped Classical

variable {R r t pins link inner n w : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (ib hb sb : Fin (R+1) → ℕ)
local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)

/-- Every actual returning family of pin initializers has one common
substitution, read from the lead team's true private choices. -/
theorem returned_substitution (pub : Fin (R+1) → Arg → Word w)
    (mac : Fin (R+1) → TeamOpcode.Macros w 8) (m : Fin (R+1) → Memory w)
    (s : Fin (R+1) → Bank w)
    (frame : ∀ u, Pins.Frame (PL u) (readings (pub u)) (readings (m u)))
    (frameFit : ∀ u, (pub u 0).val+24 < 2^w)
    (strideFit : ∀ u, (PL u).stride < 2^w) (countFit : ∀ u, (PL u).count < 2^w)
    (indexFit : pins ≤ r*(G.program.length+t)) (fits : ∀ u, LoopFits w (PL u))
    (separated : ∀ u, Separated (PL u)) (z : ∀ u, Pins.Return (pub u) (mac u) (s u) (m u)) :
    ∃ bits : Fin pins → Bool, (z 0).val.1.flatMap TeamRAM.Event.choices = List.ofFn bits ∧
      ∀ u, SubstitutionAt (PL u) (extendGuess bits) (z u).val.2.2 := by
  choose chosen choices image using fun u => substitution_of_return (PL u) (pub u) (mac u) (m u)
    (s u) (frame u) (frameFit u) (Nat.succ_pos _) (strideFit u) (countFit u) indexFit
    (fits u) (separated u) (z u) (z u).val.2.2 (fun _ _ => rfl)
  refine ⟨chosen 0,choices 0,?_⟩
  intro u
  by_cases hu : u = 0
  · subst u
    exact image 0
  · intro x hx
    have ha : ¬ (PL u).active x := fun ha => hu (Fin.ext ha.1)
    simpa only [ite_eq_right ha] using image u x hx

/-- Compiling the seven-word delivery directory protects the frozen index
strictly above the frame count and below the first emitted raw row. -/
theorem substitution_directory {P : Pins.Layout} {guess : ℕ → Bool} {m : Memory w}
    (h : SubstitutionAt P guess m) (frame base : ℕ) (rows : List Packing.Directory.Row)
    (low : frame+9 < P.ibase) (high : P.ibase+P.count ≤ base) :
    SubstitutionAt P guess (Packing.Directory.ISA.publish m frame base rows) := by
  intro x hx
  have start : P.ibase+x < base := by omega
  rw [Packing.Directory.ISA.publish,Function.update_of_ne (by omega : P.ibase+x ≠ frame+9)]
  rw [Packing.Directory.ISA.putWords_outside _ _ _ _ (Or.inl start)]
  exact h x hx

/-- The physical geometry interpreter also leaves the entire frozen pin
array in place when its allocated scratch starts above the pin frame. -/
theorem substitution_geometry {P : Pins.Layout} {guess : ℕ → Bool} {m after : Memory w}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s final : Bank w}
    {fresh dest clock o : ℕ} {out : Fin o → ℕ} {trace : List (TeamRAM.Event w)}
    (h : SubstitutionAt P guess m)
    (run : PackedHistoryCircuit.GeometryReturn pub mac s m fresh dest clock out trace final after)
    (upper : P.ibase+P.count ≤ fresh) : SubstitutionAt P guess after := by
  intro x hx
  rw [run.preserved _ (by omega)]
  exact h x hx

/-- Rewriting the private original-site placement changes only the slot
columns and per-cell counters. Frozen pins below both arrays survive. -/
theorem substitution_privatePlacement {P : Pins.Layout} {guess : ℕ → Bool} {m after : Memory w}
    (h : SubstitutionAt P guess m) (l : PrivatePlacement.Layout) {j : ℕ}
    (image : l.Image (readings m) j (readings after))
    (raw : P.ibase+P.count ≤ l.raw) (scratch : P.ibase+P.count ≤ l.scratch) :
    SubstitutionAt P guess after := by
  intro x hx
  apply Fin.ext
  have keep := image.outside (P.ibase+x) (fun k _ => by omega) (Or.inl (by omega))
  exact keep.trans (congrArg Fin.val (h x hx))

variable {G ib hb sb}
    {inputPin : Fin pins → Bool} {ext : Exterior R r link → Bool} {wire : Routing.WireLayout (R+1) r link}
    {V g entries desc : ℕ} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w}
local notation "dir" => freeDirectory R r (G.program.length+t) link V g entries desc
local notation "Delivery" => ReturnedDelivery G inputPin ext wire dir pp lp owner origin stride H PL

/-- Actual shared-table emission and the scheduler image in the received
histories transport the frozen index to the memories used by the senders.
No byte equality at the receiving cell enters the numbered row formula. -/
theorem delivered_after_writers {I : Type*} (codec : PinCodec I pins) (delivery : Delivery)
    (hg : 0 < g) (room : r*(2*(G.program.length+t)+R*link) ≤ V*g)
    {bits : Fin pins → Bool} {i : I} (decoded : codec.decode bits = some i)
    (m : Fin (R+1) → Memory w) (sub : ∀ u, SubstitutionAt (PL u) (extendGuess bits) (m u))
    (emit : Fin (R+1) → DataWriter.Layout) (group : Fin (R+1) → Cube.SharedRows.Layout)
    (pub : Fin (R+1) → Arg → Word w)
    (shared : ∀ u, (group u).Emitted (readings (DataWriter.publish (emit u) (pub u) (m u))) (delivery.before u))
    (frame : ∀ u, (group u).frame = (pub u 0).val) (records : ∀ u, (group u).records = (emit u).output)
    (ordered : delivery.table.Ordered) (output : ∀ u, delivery.table.records = (emit u).output)
    (low : ∀ u, (pub u 0).val+13 < ib u) (high : ∀ u, ib u+(PL u).count ≤ (emit u).output)
    (z : FreePort R r (G.program.length+t)) :
    let a := freeLane hg room z
    receivedBank lp owner origin stride H a.1 a.2 = freeBits G (codec.encode i) z := by
  apply received_free_bank codec delivery hg room decoded _ z
  intro u
  exact (sub u).through_writers (emit u) (pub u) (shared u) (frame u) (records u)
    (delivery.image u) ordered (output u) (low u) (high u)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFreeCanonical
section
/-! # The actual received free arguments on a fully assigned sewn path

A signed evaluation can use the same named input bank on every history
of a given raw substitution. The bijection leaves all assigned bits
in place and preserves the original cell factors and selected powers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing CellEntries TeamContraction RoutingISA RoutingISA.Transmission RoutingISA.Pins
open VPVNP.BurstRAM BorderVNP.Cube
open scoped Classical

variable {R r t pins link inner n w V g : ℕ} {Edge : Type} {G : Wiring R r t pins link inner n Edge}
    (hg : 0 < g) (room : r*(2*(G.program.length+t)+R*link) ≤ V*g)

/-- History-independent Boolean input, with zero on unused grouped lanes. -/
noncomputable def canonicalBank (bits : Fin pins → Bool) : Ports (fun _ : FreeBlock R V => g) :=
  fillFree hg room (freeBits G bits) fun _ => false

/-- The bank used in the numbered row reads the true literal and the raw
substitution at every live input lane. -/
theorem canonical_read (bits : Fin pins → Bool) (z : FreePort R r (G.program.length+t)) :
    let a := freeLane hg room z
    canonicalBank (G := G) hg room bits a.1 a.2 = freeBits G bits z :=
  fillFree_read hg room (freeBits G bits) (fun _ => false) z

variable {inputPin : Fin pins → Bool} {ext : Exterior R r link → Bool} {wire : Routing.WireLayout (R+1) r link}
    {entries desc : ℕ} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {ib hb sb : Fin (R+1) → ℕ}
    (delivery : ReturnedDelivery G inputPin ext wire (freeDirectory R r (G.program.length+t) link V g entries desc)
      pp lp owner origin stride H (fun u => G.pinLayout u (ib u) (hb u) (sb u)))
    (bits : Fin pins → Bool)
    (subst : ∀ u, SubstitutionAt (G.pinLayout u (ib u) (hb u) (sb u)) (extendGuess bits) (H u).initial)

local notation "actual" => receivedBank (V := V) (g := g) lp owner origin stride H
local notation "fixedBank" => canonicalBank (G := G) hg room bits

include delivery subst in
/-- Every participating receiver buffer agrees with the fixed named input
bank on the coordinates used by the compressed box tables. -/
theorem received_used (z : FreePort R r (G.program.length+t)) :
    let a := freeLane hg room z
    actual a.1 a.2 = fixedBank a.1 a.2 :=
  (received_raw_bank delivery hg room bits subst z).trans (canonical_read hg room bits z).symm

variable {D B cn cd b ht K s : ℕ} {P Team Param Gadget : Type} [Fintype Team] [Fintype Param]
    {N : Network D P (fun _ => 1)} {physical : PublicPort R r (G.program.length+t) link ≃ P}
    (hosts : BlockHosts N physical g) (t0 : Tracked Team Param Gadget B N)
    (packet : PacketPlacement (D := D) (P := FreeBlock R V) (bits := fun _ => g) Team cn cd b ht K
      (hosts.bundle.freeGroups hosts.groupOwner))
    (pos : TableEntry cn b ht K s → Gadget)

/-- Each passing assignment on the actual local memories contributes one
assignment on the same dense history and canonical substituted inputs. -/
noncomputable def receivedPassingEquiv :
    packet.Passing (hosts.grouped hg room t0) actual pos ≃ packet.Passing (hosts.grouped hg room t0) fixedBank pos :=
  groupedPassingEquiv (N := hosts.bundle.layout) _ (freeLane hg room) hosts.groupOwner
    (hosts.groupAligned hg room) (hosts.bundle.tracked t0) actual fixedBank
    (received_used hg room delivery bits subst) packet pos

/-- The canonical assignment records the very same unary bits and all
the same local scalar multiplicities as the actual receiver assignment. -/
theorem receivedPassing_tally (a : packet.Passing (hosts.grouped hg room t0) actual pos) :
    packet.tally (hosts.grouped hg room t0) fixedBank pos
        (receivedPassingEquiv hg room delivery bits subst hosts t0 packet pos a) =
      packet.tally (hosts.grouped hg room t0) actual pos a :=
  grouped_passing_tally (N := hosts.bundle.layout) _ (freeLane hg room) hosts.groupOwner
    (hosts.groupAligned hg room) (hosts.bundle.tracked t0) actual fixedBank
    (received_used hg room delivery bits subst) packet pos a

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryGeometryPaths
section
/-! # Chronological returns of the real pin and profile prefix

On an invalid broadcast the whole prefix has no return. For a valid broadcast every pin choice
has exactly one continuation through the geometry evaluator, with the stated words and time.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA GeometryAdvice DiagonalResidueRAM
open RoutingISA.Evaluator

variable {w k o : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bank : Bank w} {mem : Memory w}

/-- The complete prefix on the evaluation branch after the common header is selected. -/
def pinGeometry : Code := .seq preparePins reconstruct

private theorem GeometryReturn.eq_return {fresh dest clock : ℕ} {out : Fin o → ℕ} {es after result}
    (h : GeometryReturn pub mac bank mem fresh dest clock out es after result)
    (y : Returns reconstruct pub mac bank mem) : y.val = (es,after,result) := by
  have he : y.val.1 = es := ((h.unique _ _).mp y.property.execute).1
  obtain ⟨_,hr,hm⟩ := y.property.eq_of_shared_events h.run (tail := []) (tail' := []) (by simpa using he)
  exact Prod.ext he (Prod.ext hr hm)

/-- Complete chronological equivalence through the pin-preparation and geometry stages, with
bit choices preserved and the unchanged-lower-memory property measured relative to the pin
memory for the same real private choice. -/
theorem pinGeometry_paths (pins : (Fin k → Bool) ≃ Pins.Return pub mac bank mem)
    (ok : Prop) (fresh dest pinTime clock : ℕ) (out : Fin o → ℕ)
    (steps : ∀ g, let h := pins g
      h.val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost h.val.1 ≤ pinTime ∧
      ((∃ es choices, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,h.val.2.1⟩ h.val.2.2 choices = some es) ↔ ok) ∧
      (ok → ∃ es after result, GeometryReturn pub mac h.val.2.1 h.val.2.2 fresh dest clock out es after result)) :
    (Nonempty (Returns pinGeometry pub mac bank mem) ↔ ok) ∧
      (ok → ∃ E : (Fin k → Bool) ≃ Returns pinGeometry pub mac bank mem, ∀ g,
        (E g).val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost (E g).val.1 ≤ pinTime+clock ∧
        signedWeight (E g).val.1 = 1 ∧ (∀ i, readings (E g).val.2.2 (dest+i.val) = out i) ∧
        ∀ a < fresh, (E g).val.2.2 a = (pins g).val.2.2 a) := by
  classical
  let split := seqReturnEquiv preparePins reconstruct pub mac bank mem
  have accepted (y : Returns pinGeometry pub mac bank mem) : ok := by
    let z := split.symm y
    let g := pins.symm z.1
    have eq : pins g = z.1 := pins.apply_symm_apply _
    have test := (steps g).2.2.1
    rw [eq] at test
    exact test.mp ⟨z.2.val.1,_,z.2.property.execute⟩
  have build (pass : ok) : ∃ E : (Fin k → Bool) ≃ Returns pinGeometry pub mac bank mem, ∀ g,
        (E g).val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost (E g).val.1 ≤ pinTime+clock ∧
        signedWeight (E g).val.1 = 1 ∧ (∀ i, readings (E g).val.2.2 (dest+i.val) = out i) ∧
        ∀ a < fresh, (E g).val.2.2 a = (pins g).val.2.2 a := by
    choose es b m h using fun g => (steps g).2.2.2 pass
    let extend (g : Fin k → Bool) : Returns pinGeometry pub mac bank mem :=
      split ⟨pins g,⟨(es g,b g,m g),(h g).run⟩⟩
    have inj : Function.Injective extend := by
      intro g j eq
      apply pins.injective
      exact congrArg Sigma.fst (split.injective eq)
    have sur : Function.Surjective extend := by
      intro y
      obtain ⟨⟨p,y'⟩,rfl⟩ := split.surjective y
      obtain ⟨g,rfl⟩ := pins.surjective p
      exact ⟨g,congrArg (fun u => split ⟨pins g,u⟩) (Subtype.ext ((h g).eq_return y').symm)⟩
    refine ⟨Equiv.ofBijective extend ⟨inj,sur⟩,fun g => ?_⟩
    have effect := (h g).effects
    have pp := Pins.preparePins_positive (pins g).property
    have plus : signedWeight (pins g).val.1 = 1 := by
      apply List.prod_eq_one
      simp only [List.mem_map]
      rintro _ ⟨a,ha,rfl⟩; simp [pp a ha,TeamRAM.Sign.value]
    change ((pins g).val.1++es g).flatMap TeamRAM.Event.choices = _ ∧ traceCost ((pins g).val.1++es g) ≤ _ ∧
      signedWeight ((pins g).val.1++es g) = 1 ∧ _
    rw [List.flatMap_append,(steps g).1,effect.2.2,List.append_nil,show traceCost ((pins g).val.1++es g) = _ from VPVNP.RAMBuckets.cost_append ..]
    refine ⟨rfl,Nat.add_le_add (steps g).2.1 (h g).time,?_,(h g).words,(h g).preserved⟩
    simpa only [signedWeight,List.map_append,List.prod_append,one_mul] using congrArg₂ (·*·) plus effect.2.1
  exact ⟨⟨fun ⟨y⟩ => accepted y,fun pass => ⟨(build pass).choose (fun _ => false)⟩⟩,build⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryReservedExecute
section
/-! # Executing a concretely supplied table at its reserved geometry addresses

The profile directory stores the supplied AND/NOT program. The public decoder
reads its actual guard and all its output references. This formulation accepts
a table padded to a fixed gate ceiling without recomputing any addresses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots JointHeader GeometryAdvice GeometryFrameEncoding
open VerifierNetwork DiagonalResidueRAM

variable {reserve o b w : ℕ}

/-- The values of all the gate references actually gathered after executing a
native multi-output table on its public profile. -/
def nativeTableWords (t : Table (Fin reserve ⊕ Fin 0) o b) (word : Fin reserve → Bool) (i : Fin o) : ℕ :=
  let x := Sum.elim word Fin.elim0
  ParseBatchSort.value fun j => (t.bit i j).read id x (t.program.run x)

set_option maxRecDepth 4000 in
/-- Read the true jointly installed table, return exactly its rows, and preserve
all lower input banks. Rejected profiles have no returning path. -/
theorem checked_profile_table_runs {d teams tallyDim : ℕ} {L : Pins.Layout}
    (t : Table (Fin reserve ⊕ Fin 0) o b) (P : Pins.ProcessorFields L)
    (f : BroadcastFrame) (A : AdviceLayout) (rp : ReferencePacket w d)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (m : Memory w)
    (word : Fin reserve → Bool) (declarations : List Bool) (tally extra : ℕ) (claims : Fin teams → Fin tallyDim → ℕ)
    (post : ProfileOperands P f A rp pub (padded (evaluation (List.ofFn word++declarations) tally claims) extra) m)
    (D : Packing.Directory.Layout) (head free team : ℕ) (boot : Stripe) (bootBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (fresh off ell : ℕ) (old : Fin 81 → Word w)
    (alloc : ProfileAllocation P f rp pub D head free team boot bootBits strings t fresh off ell old) :
    let ok := GeometryOutput.validBit t (Sum.elim word Fin.elim0)=true
    ((∃ es guesses, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,bank⟩ m guesses = some es) ↔ ok) ∧
      (ok → ∃ es after result, GeometryReturn pub mac bank m fresh (Allocation.dest fresh reserve t.size o b)
        (GeometryAdviceRate.ticks t.size reserve o b w) (nativeTableWords t word) es after result) := by
  let st := Allocation.stripe fresh reserve t.size o b off ell
  let l := Allocation.output fresh reserve t.size o b w
  let packed := Allocation.packed fresh reserve t.size o b w
  let src := profileSources (reserve := reserve) f
  obtain ⟨space,place,input⟩ := profile_geometry_input P f A rp pub m word declarations tally extra claims post
    D head free team boot bootBits strings t fresh off ell old alloc.broadcast alloc.image alloc.extension
    alloc.headerAfter alloc.profileEnd alloc.width alloc.positive alloc.literal alloc.capacity alloc.stop
  have valid := reconstruct_runs pub mac bank m f st L P l fresh packed src t word alloc.broadcast space place input
  have bad := @reconstruct_invalid _ _ _ _ pub mac bank m f st L P l fresh packed src t word alloc.broadcast space place input
  intro ok
  constructor
  · constructor
    · rintro ⟨es,bs,h⟩
      by_contra invalid
      have no : GeometryOutput.validBit t (Sum.elim word Fin.elim0)=false := Bool.eq_false_iff.mpr invalid
      obtain ⟨⟨z,mz,r⟩,_⟩ := (Code.execute_iff_runs (by decide : reconstruct.withoutAccept=true)).mp h
      exact bad no r
    · intro good
      obtain ⟨es,z,mz,run,_,_,_⟩ := valid good
      exact ⟨es,_,run.execute⟩
  · intro good
    obtain ⟨es,z,mz,run,time,choices,image⟩ := valid good
    have plain := plain_return reconstruct (by decide) run
    refine ⟨es,z,mz,run,?_,?_,?_,⟨plain.1,plain.2,choices⟩,?_⟩
    · simpa only [cost,GeometryOutput.stagedTicks,GeometryOutput.packetCount,
        GeometryAdviceRate.ticks,GeometryAdviceRate.packetWords,Nat.add_assoc] using time
    · intro i
      exact (congrArg Fin.val (image.words i)).trans (word_val w _ ((ParseBatchSort.value_lt _).trans_le
        (Nat.pow_le_pow_right (by decide) alloc.width)))
    · intro a below
      have low : a<l.temp ∧ a<l.dest ∧ a<packed ∧ a<st.dense := by
        dsimp [l,packed,st,Allocation.output,Allocation.packed,Allocation.dense,Allocation.dest,Allocation.temp,Allocation.stripe]
        omega
      exact (image.outside a (Or.inl below) (Or.inl low.2.2.1) (Or.inl low.1) (Or.inl low.2.1)).trans
        (st.image_outside m (Or.inl low.2.2.2))
    · intro bs fs
      rw [Code.execute_iff_runs (by decide : reconstruct.withoutAccept=true)]
      constructor
      · rintro ⟨⟨_,_,other⟩,order⟩
        obtain ⟨rfl,_,_⟩ := unique_returns (c:=reconstruct) (by decide) run other
          (tail:=fs.flatMap TeamRAM.Event.choices) (tail':=[]) (by rw [choices]; simp)
        exact ⟨rfl,order.symm⟩
      · rintro ⟨rfl,rfl⟩
        exact ⟨⟨z,mz,run⟩,rfl⟩

variable {σ S V : Type*} [Fintype σ] [Fintype S] [Fintype V] {active : ℕ}
    (hist : Frame (σ ⊕ S) (V ⊕ Unit)) (ord : S ≃ Fin active) (fit : active≤reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool)

/-- Fixed-address table used by the physical profile evaluator. -/
noncomputable def reservedGeometryTable (ceiling : ℕ) := (geometryTable hist ord fit emit x).reserve ceiling

/-- The original lowered table has the recursive guard and the emitter's
actual numerical outputs on the given broadcast. -/
theorem geometry_semantics (word : Fin reserve → Bool) :
    let t := geometryTable hist ord fit emit x
    (GeometryOutput.validBit t (Sum.elim word Fin.elim0)=true ↔ validProfile ord fit
      (fun g => hist.eval (Sum.elim x g) (.inr ())=true) word) ∧
      nativeTableWords t word=emittedWords hist ord fit emit x word := by
  intro t
  constructor
  · change GeometryOutput.validBit (GeometryFrameEncoding.compile _ _) _=true ↔ _
    rw [GeometryOutput.compiled_valid,profilePins_eval]
    exact exportRows_valid hist ord fit emit x word
  · funext i
    unfold nativeTableWords
    apply congrArg ParseBatchSort.value
    funext j
    exact (bit_eval (exportRows hist ord fit emit) (profilePins x) i j (Sum.elim word Fin.elim0)).trans
      ((profilePins_eval x word).symm ▸ exportRows_bit hist ord fit emit x word (i,j))

/-- The reserved table retains the actual geometry guard and the true original
emitter words for every possible physical broadcast. -/
theorem reserved_semantics (ceiling : ℕ) (word : Fin reserve → Bool) :
    let t := reservedGeometryTable hist ord fit emit x ceiling
    (GeometryOutput.validBit t (Sum.elim word Fin.elim0)=true ↔ validProfile ord fit
      (fun g => hist.eval (Sum.elim x g) (.inr ())=true) word) ∧
      nativeTableWords t word=emittedWords hist ord fit emit x word := by
  intro t
  obtain ⟨guard,rows⟩ := geometry_semantics hist ord fit emit x word
  constructor
  · rw [show GeometryOutput.validBit t (Sum.elim word Fin.elim0)=_ from (geometryTable hist ord fit emit x).reserve_valid ..]
    exact guard
  · apply Eq.trans _ rows
    funext i
    unfold nativeTableWords
    apply congrArg ParseBatchSort.value
    exact funext fun j => (geometryTable hist ord fit emit x).reserve_bit ceiling _ i j

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryGeometryBranch
section
/-! # Native profile acceptance and output for each actual outer pack history

The bounded-state verifier checks the original dependent history index on its reachable
subsystem. The copied word is a bijective code for that index. For this word the native pin
and geometry prefix has exactly one path per substituted-index guess, and its outputs are
computed from a representation of the original terminal pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots JointHeader GeometryAdvice
open VerifierNetwork DiagonalResidueRAM Packing Shortening.Adaptive

/-- Accepted chronological paths and their precise physical geometry outputs. -/
structure ProfilePaths {w o : ℕ} (body : Code) (k : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (bank : Bank w) (mem : Memory w) (ok : Prop) (time dest : ℕ) (words : Fin o → ℕ)
    (resident : (Fin k → Bool) → Memory w → Prop := fun _ _ => True) : Prop where
  /-- All malformed words reject, and all valid words have a returning execution. -/
  passes : Nonempty (Returns body pub mac bank mem) ↔ ok
  /-- For a valid word all histories are indexed by their actual fresh private pin bits. -/
  outputs : ok → ∃ E : (Fin k → Bool) ≃ Returns body pub mac bank mem, ∀ g,
    (E g).val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost (E g).val.1 ≤ time ∧
    signedWeight (E g).val.1 = 1 ∧ ∀ i, readings (E g).val.2.2 (dest+i.val) = words i

  /-- The actual terminal memory has the specified resident data for the very same private choice. -/
  memory (z : Returns body pub mac bank mem) (g : Fin k → Bool) :
    z.val.1.flatMap TeamRAM.Event.choices = List.ofFn g → resident g z.val.2.2

variable {σ S V : Type*} [Fintype σ] [Fintype S] [Fintype V] {active reserve o b w : ℕ}

/-- Apply the concrete pin preparation, true joint-input reads and fixed native geometry
table to the actual copied profile word. -/
theorem profile_paths {d teams tallyDim : ℕ} {L : Pins.Layout}
    (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active) (fit : active ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool)
    (P : Pins.ProcessorFields L) (f : BroadcastFrame) (A : AdviceLayout) (rp : ReferencePacket w d)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (m : Memory w)
    (word : Fin reserve → Bool) (declarations : List Bool) (tally extra : ℕ) (claims : Fin teams → Fin tallyDim → ℕ)
    (post : ProfileOperands P f A rp pub (padded (evaluation (List.ofFn word++declarations) tally claims) extra) m)
    (D : Packing.Directory.Layout) (head free team : ℕ) (boot : Stripe) (bootBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (fresh off ell : ℕ) (old : Fin 81 → Word w) :
    let t := geometryTable history order fit emit x
    let ok := validProfile order fit (fun g => history.eval (Sum.elim x g) (.inr ()) = true) word
    ProfileAllocation P f rp pub D head free team boot bootBits strings t fresh off ell old →
    PinClear L 0 P.header.length → PinClear L (pub 0).val 112 →
    PinClear L f.dst (padded (evaluation (List.ofFn word++declarations) tally claims) extra).length →
    L.width ≤ L.count → Pins.LoopFits w L →
    ProfilePaths pinGeometry L.guessWidth pub mac bank m ok
      ((pinSetup.slots+17*L.count+1)+GeometryAdviceRate.ticks t.size reserve o b w)
      (Allocation.dest fresh reserve t.size o b) (emittedWords history order fit emit x word)
      (fun g after => ∀ i < fresh, after i = Pins.preparedMemory L (Pins.extendGuess g) m L.count i) := by
  intro t ok alloc ci cf ch width loops
  obtain ⟨pins,pinMem,run⟩ := pin_geometry_runs history order fit emit x P f A rp pub mac bank m word declarations tally extra
    claims post D head free team boot bootBits strings fresh off ell old alloc ci cf ch width loops
  obtain ⟨accept,paths⟩ := pinGeometry_paths pins ok fresh (Allocation.dest fresh reserve t.size o b)
    (pinSetup.slots+17*L.count+1) (GeometryAdviceRate.ticks t.size reserve o b w)
    (emittedWords history order fit emit x word) run
  refine ⟨accept,fun valid => ?_,fun z g zg => ?_⟩
  · obtain ⟨E,hE⟩ := paths valid
    exact ⟨E,fun g => ⟨(hE g).1,(hE g).2.1,(hE g).2.2.1,(hE g).2.2.2.1⟩⟩
  · obtain ⟨E,hE⟩ := paths (accept.mp ⟨z⟩)
    obtain ⟨b,rfl⟩ := E.surjective z
    obtain rfl : b = g := List.ofFn_injective ((hE b).1.symm.trans zg)
    exact fun i hi => ((hE b).2.2.2.2 i hi).trans (congrFun (pinMem b) i)

variable {K T : ℕ} {A : ℕ → Type*} {W G : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]

/-- Genuine physical pack histories are exactly the public words on which the native table
returns. Its written rows are evaluated on a state representing that history's true pack
and integral routes. The correspondence separates choices even when two final packs agree. -/
theorem bounded_history_paths (epoch : ∀ j, (Fin K → A j) → ProfileSum (A (j+1)))
    (good : ∀ j, A j → Prop) (closed : Capacity.Closed (outerSystem T epoch) good)
    (leaf : {a // good 0 a}) (C : Codec (Capacity.restrict (outerSystem T epoch) good closed) G)
    (rep : Represents A W) (steps : Steps K T W G) (correct : LocalCorrect C (fun j z a => rep j z a.val) steps)
    (bottom : Frame σ (W 0)) (x : σ → Bool) (base : rep 0 (bottom.eval x) leaf.val)
    (width : ℕ → ℕ) (order : ∀ j, G j ≃ Fin (width j)) (fit : broadcastWidth K width T ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ W T) (Fin o × Fin b))
    (body : Code) (k : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (mem : Memory w)
    (time dest : ℕ) (word : Fin reserve → Bool) {resident : (Fin k → Bool) → Memory w → Prop} :
    let f := compile steps T le_rfl (repeatLeaf K bottom T)
    let ord := broadcastOrder K width order T
    let ok := validProfile ord fit (fun g => f.eval (Sum.elim x g) (.inr ()) = true) word
    let checked := acceptedOuterBounded epoch good closed leaf C rep steps correct bottom x base
    let E := acceptedBroadcastOfEquiv ord fit _ checked
    ProfilePaths body k pub mac bank mem ok time dest (emittedWords f ord fit emit x word) resident →
    (Nonempty (Returns body pub mac bank mem) ↔ ∃! q, (E q).val = word) ∧
    ∀ q, (E q).val = word → ∃ z : W T → Bool, rep T z ((packHistory leaf.val epoch T).term q) ∧
      ∃ R : (Fin k → Bool) ≃ Returns body pub mac bank mem, ∀ g,
        (R g).val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost (R g).val.1 ≤ time ∧
        signedWeight (R g).val.1 = 1 ∧ ∀ i : Fin o, readings (R g).val.2.2 (dest+i.val) =
          ParseBatchSort.value (fun j => emit.eval (Sum.elim (Sum.elim x word) z) (i,j)) := by
  intro f ord ok checked E paths
  have iffWord : ok ↔ ∃! q, (E q).val = word := by
    constructor
    · intro h
      let q := E.symm ⟨word,h⟩
      have eq := congrArg Subtype.val (E.apply_symm_apply ⟨word,h⟩)
      exact ⟨q,eq,fun r hr => E.injective (Subtype.ext (hr.trans eq.symm))⟩
    · rintro ⟨q,h,_⟩
      dsimp only [ok]; rw [← h]; exact (E q).property
  refine ⟨paths.passes.trans iffWord,fun q eq => ?_⟩
  let y := readProfile ord fit word
  let z := output steps T le_rfl (repeatLeaf K bottom T) x y
  have rd : y = (checked q).val := by
    change readProfile ord fit word = _
    rw [← eq]
    exact readProfile_of_broadcast ord fit _ checked q
  have state : rep T z ((packHistory leaf.val epoch T).term q) := by
    dsimp only [z]; rw [rd]; exact acceptedOuterBounded_state epoch good closed leaf C rep steps correct bottom x base q
  have pass : ok := by dsimp only [ok]; rw [← eq]; exact (E q).property
  exact ⟨z,state,paths.outputs pass⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryProfileWithin
section
/-! # Ordinary events and field weight of the native history prefix

The pin chooser consumes one private bit at a branch. Its two arms and the public
history interpreter use ordinary memory accesses. This controls individual events
as well as the accumulated time and applies to every return of the prefix.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction TeamRAM

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem ordinary_choices {S : Type*} (i : Instr w S) {p bs vs z sign}
    (action : i.action = some (.ordinary p)) (step : i.advance bs vs = some (z,sign)) :
    bs.length ≤ 1 := by
  rcases bs with _ | ⟨b,_ | ⟨b',bs⟩⟩
  · exact Nat.zero_le _
  · exact le_rfl
  · cases i <;> first | contradiction | simp_all [Instr.action]

private theorem positive_events {c : Code} {s m es z mz} (r : Runs pub mac c s m es z mz)
    (positive : c.positive = true) :
    ∀ e ∈ es, (∃ probe, e.action = .ordinary probe) ∧ e.choices.length ≤ 1 := by
  induction r with
  | @atom c s m a t sign bits hc ha hs =>
    have det : c.deterministic = true := by
      cases c <;> first | rfl | contradiction
    let atom := Runs.atom hc ha hs
    intro e he
    obtain rfl := List.mem_singleton.mp he
    obtain ⟨probe,hp⟩ := FiniteDiagonal.ordinary_of_deterministic atom det _ (List.mem_singleton_self _)
    change a = .ordinary probe at hp
    exact ⟨⟨probe,hp⟩,ordinary_choices _ (ha.trans (congrArg some hp)) hs⟩
  | seq _ _ ih ih' =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp positive
    exact fun e he => (List.mem_append.mp he).elim (ih ha e) (ih' hb e)
  | ifEq _ ih | ifLt _ ih | choose _ _ ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp positive
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨⟨none,rfl⟩,by first | exact Nat.zero_le _ | exact le_rfl⟩
    · exact ih (by split <;> assumption) e he
  | whileDone =>
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨⟨none,rfl⟩,Nat.zero_le _⟩
  | whileStep _ _ _ ih ih' =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨⟨none,rfl⟩,Nat.zero_le _⟩
    · exact (List.mem_append.mp he).elim (ih positive e) (ih' positive e)

set_option maxRecDepth 4000 in
/-- Every returning pin and profile trace has ordinary one-tick positive events
and at most one private choice at each event. -/
theorem pinGeometry_trace {s m es z mz} (r : Runs pub mac pinGeometry s m es z mz) :
    traceCost es = es.length ∧ ∀ e ∈ es, (∃ probe, e.action = .ordinary probe) ∧
      e.action.extra = 0 ∧ e.choices.length ≤ 1 ∧ e.sign = .plus := by
  have good : pinGeometry.positive = true := by decide
  refine ⟨(DiagonalResidueRAM.plain_return pinGeometry (by decide) r).1,?_⟩
  intro e he
  obtain ⟨⟨pr,hp⟩,bit⟩ := positive_events r good e he
  exact ⟨⟨pr,hp⟩,by simp [hp,TeamTranscript.Action.extra],bit,r.positive good e he⟩

/-- The measured trace charge suffices for the native path's tick, burst and private
clock guards. -/
theorem pinGeometry_within {s m es z mz t} (r : Runs pub mac pinGeometry s m es z mz)
    (cost : traceCost es ≤ t) : Within t 0 1 es :=
  ⟨cost,fun e he => ((pinGeometry_trace r).2 e he).2.1.le,
    fun e he => ((pinGeometry_trace r).2 e he).2.2.1⟩

/-- At the actual processor entry the profile prefix has field weight one, for every
field and every library of private return functions. -/
theorem pinGeometry_pathProduct {Q Γ : Type} {F : Type*} [Field F] {m g : ℕ}
    (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ F m 8) (fuel : ℕ)
    {s mem es z mz} (r : Runs pub (TeamSiteEvents.macros lib fuel) pinGeometry s mem es z mz) :
    FieldProcessor.pathProduct pinGeometry.program pub lib ret fuel ⟨0,s⟩ es = 1 :=
  FiniteDiagonal.pathProduct_ordinary_positive _ _ _ _ _ _ _ (execute_spec r.execute).1
    (fun e he => ((pinGeometry_trace r).2 e he).1)
    (fun e he => ((pinGeometry_trace r).2 e he).2.2.2)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryBootPaths
section
/-! # Attaching the common-header and branch instructions to the geometry returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots JointHeader DiagonalResidueRAM

/-- The actual contiguous startup arena protects the input, the 112 frame words and the
entire common header from the subsequent substituted and live-copy writes. -/
theorem arena_pin_clear {w d : ℕ} (arena : StartupArena) (u : Fin arena.teams) (off : ℕ)
    (packet : ReferencePacket w d) :
    let L := (arena.operands u off packet).layout
    PinClear L 0 (L.processors*L.stride) ∧ PinClear L arena.frame 112 ∧
      PinClear L arena.broadcastBase arena.header := by
  intro L
  have str : L.stride = arena.stride := by
    change arena.literal+(arena.teams-1)*arena.link+arena.literal = 2*arena.literal+(arena.teams-1)*arena.link
    omega
  have iv : L.ibase = arena.frame+112+arena.copied+arena.header := rfl
  have hv : L.hbase = arena.frame+112+arena.copied+arena.header+arena.count := rfl
  have total : L.processors*L.stride = arena.frame := by rw [str]; rfl
  have bcast : arena.broadcastBase = arena.frame+112+arena.copied := rfl
  simp only [PinClear,total,bcast,iv,hv]; omega

/-- The physical startup, copy, positive branch-word probe and conditional jump extend the
actual returning evaluation paths bijectively. They leave the returned words intact and add
their own measured number of ticks plus the two dispatch instructions. -/
theorem ProfilePaths.with_startup {w o k time dest : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {bank : Bank w} {mem : Memory w} {body : Code} {ok : Prop} {words : Fin o → ℕ} {resident : (Fin k → Bool) → Memory w → Prop}
    (f : BroadcastFrame) {trace ready saved} (boot : Runs pub mac bootHeader bank mem trace ready saved)
    (stable : f.Stable (readings ready)) (mode : (saved f.dst).val ≠ 0)
    (inside : ProfilePaths body k pub mac (Function.update ready 10 (saved f.dst)) saved ok time dest words resident) :
    ProfilePaths (withStartup body) k pub mac bank mem ok (traceCost trace+2+time) dest words resident := by
  obtain ⟨u,mu,pre,header,events,start,read⟩ := Runs.seq_iff.mp boot
  let dispatch := dispatchPrefix f saved pre header
  have effects := dispatchPrefix_effects f start read
  have code : selected f body saved = body := ite_eq_right mode
  have eqv : ∃ e : Returns (selected f body saved) pub mac (Function.update ready 10 (saved f.dst)) saved ≃
      Returns (withStartup body) pub mac bank mem, ∀ z, (e z).val = (dispatch++z.val.1,z.val.2) :=
    ⟨startupReturnEquiv f body start read stable, startupReturnEquiv_val f body start read stable⟩
  rw [code] at eqv
  obtain ⟨ext,added⟩ := eqv
  have timeD : traceCost dispatch ≤ traceCost trace+2 := by
    rw [events,Transmission.cost_append,start.deterministic_cost (by decide),read.deterministic_cost (by decide)]
    exact effects.1.cost
  have bitsD : dispatch.flatMap TeamRAM.Event.choices = [] :=
    List.flatMap_eq_nil_iff.mpr fun e he => List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (effects.1.choices e he))
  refine ⟨ext.nonempty_congr.symm.trans inside.passes,?_,?_⟩
  · intro accepted
    obtain ⟨E,eff⟩ := inside.outputs accepted
    refine ⟨E.trans ext,fun g => ?_⟩
    simp only [Equiv.trans_apply,added,List.flatMap_append,bitsD,List.nil_append,Transmission.cost_append]
    have sign : signedWeight (dispatch++(E g).val.1) = 1 := by
      have plus : signedWeight dispatch = 1 := effects.2
      simpa only [signedWeight,List.map_append,List.prod_append,one_mul] using congrArg₂ (·*·) plus (eff g).2.2.1
    exact ⟨(eff g).1,Nat.add_le_add timeD (eff g).2.1,sign,(eff g).2.2.2⟩
  · intro path g choices
    obtain ⟨z,rfl⟩ := ext.surjective path
    rw [added,List.flatMap_append,bitsD,List.nil_append] at choices
    rw [added]; exact inside.memory z g choices

/-- Enlarge a verified runtime bound while retaining the same complete history equivalence. -/
theorem ProfilePaths.mono {w o k time later dest : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {bank : Bank w} {mem : Memory w} {body : Code} {ok : Prop} {words : Fin o → ℕ} {resident : (Fin k → Bool) → Memory w → Prop}
    (p : ProfilePaths body k pub mac bank mem ok time dest words resident) (h : time ≤ later) :
    ProfilePaths body k pub mac bank mem ok later dest words resident := by
  refine ⟨p.passes,fun good => ?_,p.memory⟩
  obtain ⟨E,hr⟩ := p.outputs good
  exact ⟨E,fun g => ⟨(hr g).1,((hr g).2.1).trans h,(hr g).2.2⟩⟩

/-- Project the physical resident-memory assertion to a form used by the subsequent stages. -/
theorem ProfilePaths.map_memory {w o k time dest : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {bank : Bank w} {mem : Memory w} {body : Code} {ok : Prop} {words : Fin o → ℕ}
    {source target : (Fin k → Bool) → Memory w → Prop}
    (p : ProfilePaths body k pub mac bank mem ok time dest words source) (h : ∀ g m, source g m → target g m) :
    ProfilePaths body k pub mac bank mem ok time dest words target :=
  ⟨p.passes,p.outputs,fun z g bits => h g _ (p.memory z g bits)⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryReservedPaths
section
/-! # Actual pin-to-geometry entry at a fixed circuit reservation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots JointHeader GeometryAdvice GeometryFrameEncoding
open VerifierNetwork RoutingISA.Evaluator

variable {reserve o b w : ℕ}

/-- Every actual substituted pin return runs the explicitly supplied geometry
table on the copied public broadcast. -/
theorem pin_geometry_table_runs {d teams tallyDim : ℕ} {L : Pins.Layout}
    (t : Table (Fin reserve ⊕ Fin 0) o b)
    (P : Pins.ProcessorFields L) (f : BroadcastFrame) (A : AdviceLayout) (rp : ReferencePacket w d)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (m : Memory w)
    (word : Fin reserve → Bool) (declarations : List Bool) (tally extra : ℕ) (claims : Fin teams → Fin tallyDim → ℕ)
    (post : ProfileOperands P f A rp pub (padded (evaluation (List.ofFn word++declarations) tally claims) extra) m)
    (D : Packing.Directory.Layout) (head free team : ℕ) (boot : Stripe) (bootBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (fresh off ell : ℕ) (old : Fin 81 → Word w) :
    let ok := GeometryOutput.validBit t (Sum.elim word Fin.elim0) = true
    ProfileAllocation P f rp pub D head free team boot bootBits strings t fresh off ell old →
    PinClear L 0 P.header.length → PinClear L (pub 0).val 112 →
    PinClear L f.dst (padded (evaluation (List.ofFn word++declarations) tally claims) extra).length →
    L.width ≤ L.count → Pins.LoopFits w L →
    ∃ pins : (Fin L.guessWidth → Bool) ≃ Pins.Return pub mac bank m,
    (∀ g, (pins g).val.2.2 = Pins.preparedMemory L (Pins.extendGuess g) m L.count) ∧ ∀ g,
      let h := pins g
      h.val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost h.val.1 ≤ pinSetup.slots + 17*L.count+1 ∧
      ((∃ es choices, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,h.val.2.1⟩ h.val.2.2 choices = some es) ↔ ok) ∧
      (ok → ∃ es after result, GeometryReturn pub mac h.val.2.1 h.val.2.2 fresh (Allocation.dest fresh reserve t.size o b)
        (GeometryAdviceRate.ticks t.size reserve o b w) (nativeTableWords t word) es after result) := by
  intro ok alloc ci cf ch width loops
  obtain ⟨dims,lit,stride⟩ := packet_dimensions post.frame
  have ff := alloc.broadcast
  have fs := ff.frame
  have fe := ff.out
  have fn := ff.input
  have nt := ff.three
  have hp := ff.procs
  have hstr : L.stride < 2^w := by rw [stride]; have := Nat.le_mul_of_pos_left f.stride hp; omega
  have ht : 0 < L.teams := by
    have he := post.frame.pins.teams.symm.trans post.frame.broadcast.2.1; omega
  have hc : L.count < 2^w := by
    change L.processors*L.literal < 2^w
    have lb : f.literal ≤ f.stride := by unfold BroadcastFrame.stride; omega
    rw [dims,lit]; exact (Nat.mul_le_mul_left _ lb).trans_lt (by omega)
  obtain ⟨pins,eff⟩ := Pins.preparePins_exact L pub mac m bank post.frame.pins (by change (pub 0).val+24 < _; omega)
    ht hstr hc width loops
  refine ⟨pins,fun g => (eff g).2.2.2.2,fun g => ?_⟩
  have h := eff g
  have copied := post.prepared (Pins.extendGuess g) ci cf ch
  rw [← h.2.2.2.2] at copied
  have run := checked_profile_table_runs t P f A rp pub mac (pins g).val.2.1 (pins g).val.2.2
    word declarations tally extra claims copied D head free team boot bootBits strings fresh off ell old alloc
  exact ⟨h.1,h.2.1,run⟩

/-- Read the explicitly supplied table through the complete native pin and
geometry path, with its actual private choices and lower-memory image. -/
theorem profile_paths_table {d teams tallyDim : ℕ} {L : Pins.Layout}
    (t : Table (Fin reserve ⊕ Fin 0) o b)
    (P : Pins.ProcessorFields L) (f : BroadcastFrame) (A : AdviceLayout) (rp : ReferencePacket w d)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (m : Memory w)
    (word : Fin reserve → Bool) (declarations : List Bool) (tally extra : ℕ) (claims : Fin teams → Fin tallyDim → ℕ)
    (post : ProfileOperands P f A rp pub (padded (evaluation (List.ofFn word++declarations) tally claims) extra) m)
    (D : Packing.Directory.Layout) (head free team : ℕ) (boot : Stripe) (bootBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (fresh off ell : ℕ) (old : Fin 81 → Word w) :
    let ok := GeometryOutput.validBit t (Sum.elim word Fin.elim0)=true
    ProfileAllocation P f rp pub D head free team boot bootBits strings t fresh off ell old →
    PinClear L 0 P.header.length → PinClear L (pub 0).val 112 →
    PinClear L f.dst (padded (evaluation (List.ofFn word++declarations) tally claims) extra).length →
    L.width ≤ L.count → Pins.LoopFits w L →
    ProfilePaths pinGeometry L.guessWidth pub mac bank m ok
      ((pinSetup.slots+17*L.count+1)+GeometryAdviceRate.ticks t.size reserve o b w)
      (Allocation.dest fresh reserve t.size o b) (nativeTableWords t word)
      (fun g after => ∀ i < fresh, after i = Pins.preparedMemory L (Pins.extendGuess g) m L.count i) := by
  intro ok alloc ci cf ch width loops
  obtain ⟨pins,pinMem,run₀⟩ := pin_geometry_table_runs t P f A rp pub mac bank m word declarations tally extra
    claims post D head free team boot bootBits strings fresh off ell old alloc ci cf ch width loops
  obtain ⟨accept,paths⟩ := pinGeometry_paths pins ok fresh (Allocation.dest fresh reserve t.size o b)
    (pinSetup.slots+17*L.count+1) (GeometryAdviceRate.ticks t.size reserve o b w)
    (nativeTableWords t word) run₀
  refine ⟨accept,fun valid => ?_,fun z g zg => ?_⟩
  · obtain ⟨E,hE⟩ := paths valid
    exact ⟨E,fun g => ⟨(hE g).1,(hE g).2.1,(hE g).2.2.1,(hE g).2.2.2.1⟩⟩
  · obtain ⟨E,hE⟩ := paths (accept.mp ⟨z⟩)
    obtain ⟨b,rfl⟩ := E.surjective z
    obtain rfl : b = g := List.ofFn_injective ((hE b).1.symm.trans zg)
    exact fun i hi => ((hE b).2.2.2.2 i hi).trans (congrFun (pinMem b) i)

variable {σ S V : Type*} [Fintype σ] [Fintype S] [Fintype V] {active reserve o b w : ℕ}

/-- The fixed gate ceiling determines the physical word bases even when the
packet circuit contains those absolute addresses. Acceptance, original rows,
sign, choices and untouched memory follow through the real pin and geometry
entry point on exactly the original branch. -/
theorem profile_paths_reserved {d teams tallyDim : ℕ} {L : Pins.Layout}
    (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active) (fit : active ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool)
    (ceiling : ℕ) (gateRoom : (geometryTable history order fit emit x).size ≤ ceiling)
    (P : Pins.ProcessorFields L) (f : BroadcastFrame) (A : AdviceLayout) (rp : ReferencePacket w d)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (m : Memory w)
    (word : Fin reserve → Bool) (declarations : List Bool) (tally extra : ℕ) (claims : Fin teams → Fin tallyDim → ℕ)
    (post : ProfileOperands P f A rp pub (padded (evaluation (List.ofFn word++declarations) tally claims) extra) m)
    (D : Packing.Directory.Layout) (head free team : ℕ) (boot : Stripe) (bootBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (fresh off ell : ℕ) (old : Fin 81 → Word w) :
    let t := reservedGeometryTable history order fit emit x ceiling
    let ok := validProfile order fit (fun g => history.eval (Sum.elim x g) (.inr ()) = true) word
    ProfileAllocation P f rp pub D head free team boot bootBits strings t fresh off ell old →
    PinClear L 0 P.header.length → PinClear L (pub 0).val 112 →
    PinClear L f.dst (padded (evaluation (List.ofFn word++declarations) tally claims) extra).length →
    L.width ≤ L.count → Pins.LoopFits w L →
    ProfilePaths pinGeometry L.guessWidth pub mac bank m ok
      ((pinSetup.slots+17*L.count+1)+GeometryAdviceRate.ticks ceiling reserve o b w)
      (Allocation.dest fresh reserve ceiling o b) (emittedWords history order fit emit x word)
      (fun g after => ∀ i < fresh, after i = Pins.preparedMemory L (Pins.extendGuess g) m L.count i) := by
  intro t ok alloc ci cf ch width loops
  have size : t.size=ceiling := (geometryTable history order fit emit x).reserve_size ceiling gateRoom
  obtain ⟨guard,words⟩ := reserved_semantics history order fit emit x ceiling word
  change (GeometryOutput.validBit t (Sum.elim word Fin.elim0)=true ↔ ok) at guard
  change nativeTableWords t word=emittedWords history order fit emit x word at words
  simpa only [size,guard,words] using profile_paths_table t P f A rp pub mac bank m word declarations tally extra claims
    post D head free team boot bootBits strings fresh off ell old alloc ci cf ch width loops

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryEvaluation
section
/-! # The adaptive history prefix inside the assembled signed evaluator

Split the real evaluation table after its guarded geometry reader, before the private
placement and directory passes. Every successful chronological path runs a history prefix
followed by a continuation on exactly the memory and register bank left by that prefix.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM TeamContraction RoutingISA RoutingISA.Evaluator GeometryAdvice
open private seq_assoc from OAI.Fused.B0208

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- All actual remaining signed instructions after the adaptive pack geometry is available. -/
def afterGeometry (placement groups arguments occurrences : Code) : Code :=
  .block [placement,Packing.Directory.ISA.program,groups,route,arguments,callOwnedCells,occurrences,
    DiagonalTallyRAM.complete,leadEntry]

private theorem evaluation_split (placement groups arguments occurrences : Code) {s m es t mt} :
    Runs pub mac (evaluate (.seq reconstruct placement) groups arguments occurrences) s m es t mt ↔
      Runs pub mac (.seq pinGeometry (afterGeometry placement groups arguments occurrences)) s m es t mt := by
  let tail := Code.block [Packing.Directory.ISA.program,groups,route,arguments,callOwnedCells,occurrences,
    DiagonalTallyRAM.complete,leadEntry]
  change Runs _ _ (.seq preparePins (.seq (.seq reconstruct placement) tail)) _ _ _ _ _ ↔
    Runs _ _ (.seq (.seq preparePins reconstruct) (.seq placement tail)) _ _ _ _ _
  have rewire {z mz gs} : Runs pub mac (.seq (.seq reconstruct placement) tail) z mz gs t mt ↔
      Runs pub mac (.seq reconstruct (.seq placement tail)) z mz gs t mt := seq_assoc.symm
  rw [← seq_assoc]
  simp only [Runs.seq_iff (a := preparePins),rewire]

/-- After the canonical nonzero evaluation tag, a physical startup run is characterized by
its actual dispatch events followed by a run of the selected body with the copied header. -/
theorem evaluation_startup_iff (f : BroadcastFrame) (body : Code) {s m pre z mz head ready saved es t mt}
    (start : Runs pub mac unitStartup s m pre z mz) (copy : Runs pub mac readBroadcast z mz head ready saved)
    (stable : f.Stable (readings ready)) (mode : (saved f.dst).val ≠ 0) :
    Runs pub mac (withStartup body) s m es t mt ↔
      ∃ gs, es = dispatchPrefix f saved pre head++gs ∧
        Runs pub mac body (Function.update ready 10 (saved f.dst)) saved gs t mt := by
  have select : selected f body saved = body := ite_eq_right mode
  have extend : ∃ E : Returns (selected f body saved) pub mac (Function.update ready 10 (saved f.dst)) saved ≃
      Returns (withStartup body) pub mac s m, ∀ v, (E v).val = (dispatchPrefix f saved pre head++v.val.1,v.val.2) :=
    ⟨startupReturnEquiv f body start copy stable,startupReturnEquiv_val f body start copy stable⟩
  rw [select] at extend
  obtain ⟨E,eq⟩ := extend
  constructor
  · intro h
    obtain ⟨v,hv⟩ := E.surjective ⟨(es,t,mt),h⟩
    have joined := (eq v).symm.trans (congrArg Subtype.val hv)
    obtain ⟨events,state⟩ := Prod.mk.inj joined
    refine ⟨v.val.1,events.symm,?_⟩
    obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp state; exact v.property
  · rintro ⟨gs,rfl,go⟩
    let v : Returns body pub mac (Function.update ready 10 (saved f.dst)) saved := ⟨(gs,t,mt),go⟩
    have run := (E v).property
    rw [eq v] at run; exact run

/-- Every true evaluator run in evaluation mode splits after the history reader. The
chronological trace is an exact concatenation; the remaining instructions receive the true
prefix's register bank and memory, including its physical row outputs. -/
theorem evaluation_geometry_iff (f : BroadcastFrame) (placement groups arguments occurrences : Code)
    {s m boot ready saved es t mt} (initial : Runs pub mac JointHeader.bootHeader s m boot ready saved)
    (stable : f.Stable (readings ready)) (mode : (saved f.dst).val ≠ 0) :
    Runs pub mac (assemble ExtendedFrame.install (.seq reconstruct placement) groups arguments occurrences) s m es t mt ↔
      ∃ y : Returns (withStartup pinGeometry) pub mac s m, ∃ gs, es = y.val.1++gs ∧
        Runs pub mac (afterGeometry placement groups arguments occurrences) y.val.2.1 y.val.2.2 gs t mt := by
  obtain ⟨z,mz,pre,head,_,start,copy⟩ := Runs.seq_iff.mp initial
  rw [← withStartup_evaluate,evaluation_startup_iff f _ start copy stable mode]
  constructor
  · rintro ⟨bs,rfl,go⟩
    obtain ⟨a,ma,fs,gs,rfl,front,last⟩ := Runs.seq_iff.mp ((evaluation_split placement groups arguments occurrences).mp go)
    have prefixRun := (evaluation_startup_iff f pinGeometry start copy stable mode).mpr ⟨fs,rfl,front⟩
    exact ⟨⟨(_,a,ma),prefixRun⟩,gs,(List.append_assoc ..).symm,last⟩
  · rintro ⟨y,gs,rfl,last⟩
    obtain ⟨fs,joined,first⟩ := (evaluation_startup_iff f pinGeometry start copy stable mode).mp y.property
    exact ⟨fs++gs,by rw [joined,List.append_assoc],(evaluation_split placement groups arguments occurrences).mpr (first.seq last)⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAEvalClock
section
/-! # Applying the team clock to the linked native passes

The core runs in the explicitly checked routing allowance. Public descriptors
are charged at the public-work scale plus the label/owner tables; local packet,
cell and entry work is charged at the exterior scale times a fixed polynomial
in the address length. The resulting cap has one threshold independent of
the batch size and of the contents of the directories.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open Filter TeamScales

/-- Public descriptor/geometry work at the chosen alphabet size. -/
noncomputable def publicWork (a : ℕ) (α : ℝ) (r n R : ℕ) : ℝ :=
  r*(n:ℝ)^(19/20:ℝ) + ((Routing.labelCount a α n:ℝ)+R)^10

/-- Per-team individual bit work and the finite-dimensional tables, with
their polynomial word-length overhead as in (8.3). -/
noncomputable def localWork (a D : ℕ) (α ξ : ℝ) (r n R : ℕ) : ℝ :=
  ((exterior ξ r n:ℝ) + ((Routing.labelCount a α n:ℝ)+R)^10) * (logWidth r n:ℝ)^D

/-- Once the public record and local bit counts of an evaluator have been
bounded at their respective scales, its measured core and both kinds of work
fit the actual rounded tick limit, uniformly over the stretched-exponential
range of processors. -/
theorem eventually_eval_clock (a D : ℕ) (ha : 1 ≤ a) {α ξ : ℝ} (hα : 0 ≤ α)
    (small : α*(a:ℝ)<1/10^6) (hξ : 0 < ξ) (hξ' : ξ<1/25) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      ∀ᶠ n : ℕ in atTop, ∀ r R N core publicSteps localSteps : ℕ, 1 ≤ r → 1 ≤ R →
        (r:ℝ) ≤ 2^((n:ℝ)^ω) → (R:ℝ) ≤ (n:ℝ)^(2*α) →
        core ≤ 2048*(exterior ξ r n+(R+1)^3+N+r+1) →
        (N:ℝ) ≤ A*publicWork a α r n R →
        (publicSteps:ℝ) ≤ B*publicWork a α r n R →
        (localSteps:ℝ) ≤ B*localWork a D α ξ r n R →
        core+publicSteps+localSteps ≤ ticks ξ r n := by
  obtain ⟨ω,hω,rate⟩ := Routing.eventually_team_ticks a D ha hα small hξ hξ'
  refine ⟨ω,hω,?_⟩
  intro A B hA hB
  let C := 2048*(11+A)+2*B
  have hC : 0 ≤ C := by dsimp [C]; positivity
  filter_upwards [rate C hC,eventually_ge_atTop 1] with n bound hn
  intro r R N core pubN locN hr hR batch teams hcore hrows hp hl
  let X : ℝ := exterior ξ r n
  let z : ℝ := Routing.labelCount a α n
  let g : ℝ := (z+R)^10
  let b : ℝ := r*(n:ℝ)^(19/20:ℝ)
  let p : ℝ := (logWidth r n:ℝ)^D
  let E : ℝ := b+(X+g)*p
  have npos : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have rpos : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have Rpos : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have zpos : 0 ≤ z := by dsimp [z]; positivity
  have Xpos : 0 ≤ X := by dsimp [X]; positivity
  have gpos : 0 ≤ g := by dsimp [g]; positivity
  have bR : (r:ℝ) ≤ b := by
    exact (mul_one (r:ℝ)) ▸ mul_le_mul_of_nonneg_left (Real.one_le_rpow npos (by norm_num : 0 ≤ (19/20:ℝ))) (by positivity)
  have ppos : 1 ≤ p := by
    apply one_le_pow₀
    exact_mod_cast (GeometryAdviceRate.indexWidths hr hn).1
  have gX : X+g ≤ (X+g)*p := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ppos (show 0 ≤ X+g by positivity)
  have bpos := rpos.trans bR
  have rb : (r:ℝ) ≤ E := by dsimp [E]; linarith
  have one : 1 ≤ E := rpos.trans rb
  have xb : X ≤ E := by dsimp [E]; linarith
  have gb : g ≤ E := by dsimp [E]; linarith
  have cubes : ((R:ℝ)+1)^3 ≤ 8*g := by
    have c : (R:ℝ)+1 ≤ 2*(z+R) := by linarith
    have a := pow_le_pow_left₀ (by positivity) c 3
    have hi := pow_le_pow_right₀ (show 1 ≤ z+(R:ℝ) by linarith) (show 3 ≤ 10 by decide)
    dsimp [g]
    nlinarith only [a,hi]
  have publicLe : publicWork a α r n R ≤ E := by change b+g ≤ b+(X+g)*p; linarith
  have localLe : localWork a D α ξ r n R ≤ E := by change (X+g)*p ≤ b+(X+g)*p; linarith
  have nr := hrows.trans (mul_le_mul_of_nonneg_left publicLe hA)
  have pp := hp.trans (mul_le_mul_of_nonneg_left publicLe hB)
  have ll := hl.trans (mul_le_mul_of_nonneg_left localLe hB)
  have hc : (core:ℝ) ≤ 2048*(X+((R:ℝ)+1)^3+N+r+1) := by dsimp [X]; exact_mod_cast hcore
  have finish := bound r R hr batch teams
  change C*E < (r:ℝ)*(n:ℝ)^(1-ξ/2) at finish
  apply Nat.le_floor
  push_cast
  apply le_trans _ finish.le
  dsimp only [C]
  linarith only [hc,xb,cubes,gb,nr,rb,one,pp,ll]

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end
