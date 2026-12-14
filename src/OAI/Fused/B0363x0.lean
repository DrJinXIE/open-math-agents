-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0345
import OAI.Fused.B0222
import Mathlib.Data.List.OfFn
import OAI.Fused.B0307x2

-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportCost
section
/-! # Charging the native report preparation to its physical sparse input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA DiagonalTallyOperandArray

/-- The one gadget block uses a single descriptor and one address vector per gadget. -/
theorem countWriter_cost (f : Frame) :
    f.cost .count=19+10*(f.gadgets*f.width)+105*f.gadgets := by
  unfold Frame.cost
  change 6+(f.gadgets*f.width*(6+3+1)+1)+5+(5*f.gadgets*(17+3+1)+1)+6=_
  ring

/-- The unary descriptor writer's cost is linear in the number of actual marked copies. -/
theorem unaryWriter_cost (f : Frame) : f.cost .unary=20+125*(f.marked*f.copies) := by
  unfold Frame.cost
  change 7+(f.marked*f.copies*(1+3+1)+1)+5+(5*(f.marked*f.copies)*(20+3+1)+1)+6=_
  ring

/-- The compact original-site scalar metadata costs one scan per bundle. Only the
marked positions incur the second, per-copy charge. -/
theorem ReportBundle.sparse_cost (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor) :
    b.cost l q ≤ 128*(1+b.positions.length)*(l.fieldWidth+1)+125*b.useCount := by
  have h := DiagonalTallyBits.ticks_le 1 l.fieldWidth
  have h' := DiagonalTallyBits.ticks_le (3*b.positions.length) l.fieldWidth
  unfold ReportBundle.cost
  rw [unaryWriter_cost]
  change 14+(5+DiagonalTallyBits.ticks 1 l.fieldWidth+3+
    DiagonalTallyBits.ticks (3*b.positions.length) l.fieldWidth+(28*b.positions.length+23)+
    (20+125*(b.positions.length*b.header.copies))+6) ≤
    128*(1+b.positions.length)*(l.fieldWidth+1)+125*(b.positions.length*b.header.copies)
  nlinarith [Nat.zero_le (b.positions.length*l.fieldWidth)]

/-- Number of weighted one-copy positions plus one header per genuine source bundle. -/
def originalFields (bs : List ReportBundle) := (bs.map (fun b => 1+b.positions.length)).sum

/-- Number of actual weighted copies, the only report work proportional to clone multiplicity. -/
def weightedCopies (bs : List ReportBundle) := (bs.map ReportBundle.useCount).sum

/-- Uniform bound on the actual retained-bundle loop, including its final guard. -/
theorem bundleTicks_sparse (l : ReportLayout) (bs : List ReportBundle) (q : LocalReportCursor) :
    bundleTicks l bs q ≤ 1+129*originalFields bs*(l.fieldWidth+1)+125*weightedCopies bs := by
  induction bs generalizing q with
  | nil => simp [bundleTicks,originalFields,weightedCopies]
  | cons b bs ih =>
    have step := b.sparse_cost l q
    have tail := ih (q.advance b)
    change 1+b.cost l q+bundleTicks l bs (q.advance b) ≤ _
    simp only [originalFields,weightedCopies,List.map_cons,List.sum_cons] at ⊢
    unfold originalFields weightedCopies at tail
    nlinarith [Nat.zero_le (b.positions.length*l.fieldWidth)]

/-- Cost of the whole per-cell prefix, counter publication and exact compact bit
sampling. The parameter count occurs only in addresses; no length-h array is visited here. -/
theorem ReportCell.sparse_cost {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :
    c.prefixCost q + publishCell.slots + (6*c.bits.length+6) ≤
      78+105*l.gadgets+16*(l.gadgets*l.countWidth)+
      129*originalFields c.bundles*(l.fieldWidth+1)+131*weightedCopies c.bundles := by
  have hb := bundleTicks_sparse l c.bundles (c.localStart q)
  rw [ReportCell.prefixCost,countWriter_cost,c.bits_length]
  change 34+(19+10*(l.gadgets*l.countWidth)+105*l.gadgets)+
    bundleTicks l c.bundles (c.localStart q)+18+
    (6*(l.gadgets*l.countWidth+weightedCopies c.bundles)+6) ≤ _
  omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportCell
section
/-! # Native execution and exact chronological choices of one owned cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

/-- Full native memory image for an owned cell, including its exact physically sampled tail. -/
def ReportCell.image {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) (m : ℕ → ℕ) :=
  c.finalImage (c.localEnd q) (c.prefixImage q m)

/-- All numeric input and allocation conditions of an owned cell, on its chronological
natural memory images. No machine execution is assumed. -/
def ReportCell.Input {l : ReportLayout} (c : ReportCell l) (q : ReportCursor)
    (w p description : ℕ) (m : ℕ → ℕ) :=
  c.PrefixInput q w p description m ∧ c.PublishFit (c.localEnd q) w (c.prefixImage q m)

/-- Work for exactly this cell's compiled native instructions. -/
def ReportCell.work {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :=
  c.prefixCost q+publishCell.slots+(6*c.bits.length+6)

/-- Each step preserves the uniform outer inputs and advances the four persistent cursors.
The only choices are the emitted count and use flags of this one cell. -/
theorem ReportCell.runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : ReportLayout) (c : ReportCell l) (q : ReportCursor)
    (p description : ℕ) (hs : l.stable (readings s)) (hq : q.loaded (readings s))
    (cursor : (s 0).val=p) (input : c.Input q w p description (readings m)) :
    ∃ es t mt, Runs pub mac cellReports s m es t mt ∧ TraceOK es c.bits es.length ∧
      traceCost es ≤ c.work q ∧ l.stable (readings t) ∧ (c.after q).loaded (readings t) ∧
      (t 0).val=p+6 ∧ readings mt=c.image q (readings m) := by
  obtain ⟨a,u,mu,r₁,c₁,pre,img⟩ := c.prefix_runs pub mac s m l q p description hs hq cursor input.1
  obtain ⟨loc,ptr,num,start,sbase⟩ := pre
  obtain ⟨ls,lq,_,_,ext,_,supp,rows⟩ := loc
  have regs : c.PublishRegs (c.localEnd q) (readings u) := ⟨ls.1,num,start,sbase,ext,supp,rows⟩
  obtain ⟨b,t,mt,r₂,tr₂,cb,img₂,keep⟩ := publishGuess_runs pub mac u mu l c (c.localEnd q)
    regs (img ▸ input.2) (c.external_end q)
  have fields := r₁.unsigned_events (by decide)
  have tr₁ : TraceOK a [] a.length :=
    ⟨rfl,List.flatMap_eq_nil_iff.mpr fun e he => (fields e he).1,fun e he => (fields e he).2⟩
  have run := r₁.seq r₂
  refine ⟨_,t,mt,run,?_,?_,l.stable_after run hs (by decide),?_,?_,?_⟩
  · rw [List.length_append,tr₂.1]
    simpa only [List.nil_append] using tr₁.append tr₂
  · rw [show traceCost (a++b)=traceCost a+traceCost b from VPVNP.RAMBuckets.cost_append ..,cb,work,
      Nat.add_assoc]
    exact Nat.add_le_add_right c₁ _
  · rw [c.global_end q] at lq
    obtain ⟨packed,desc,refs,prior⟩ := lq
    exact ⟨(congrArg Fin.val (keep 20 (by decide) (by decide) (by decide))).trans packed,
      (congrArg Fin.val (keep 30 (by decide) (by decide) (by decide))).trans desc,
      (congrArg Fin.val (keep 31 (by decide) (by decide) (by decide))).trans refs,
      (congrArg Fin.val (keep 32 (by decide) (by decide) (by decide))).trans prior⟩
  · exact (congrArg Fin.val (keep 0 (by decide) (by decide) (by decide))).trans ptr
  · rw [img₂,img,image]

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportBatch
section
/-! # Complete native report preparation over the true owned-cell array -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

/-- Physical memory after preparing the actual owned cells, in their stable order. -/
def cellImages {l : ReportLayout} : List (ReportCell l) → ReportCursor → (ℕ → ℕ) → ℕ → ℕ
  | [],_,m => m
  | c::cs,q,m => cellImages cs (c.after q) (c.image q m)

/-- Numeric and address conditions on the actual chronological intermediate memory,
including every private site literal and the checker's supplemental arena. -/
def cellInputs {l : ReportLayout} (w description : ℕ) :
    List (ReportCell l) → ReportCursor → ℕ → (ℕ → ℕ) → Prop
  | [],_,_,_ => True
  | c::cs,q,p,m => c.Input q w p description m ∧ cellInputs w description cs (c.after q) (p+6) (c.image q m)

/-- Sum of the actual variable cell charges and loop tests. -/
def cellTicks {l : ReportLayout} : List (ReportCell l) → ReportCursor → ℕ
  | [],_ => 1
  | c::cs,q => 1+c.work q+cellTicks cs (c.after q)

/-- Chronological order of the private report-bit choices. -/
def reportBits {l : ReportLayout} (cs : List (ReportCell l)) : List Bool := cs.flatMap ReportCell.bits

/-- The descriptor pointer and count advance together over all weighted copies. -/
theorem bundleOperands_length (bs : List ReportBundle) (q : ReportCursor) (p : ℕ) :
    (bundleOperands bs q p).length=weightedCopies bs := by
  induction bs generalizing q p with
  | nil => rfl
  | cons b bs ih => simp [bundleOperands,weightedCopies,ih]

private theorem fold_prior (bs : List ReportBundle) (q : ReportCursor) :
    (bs.foldl ReportCursor.afterBundle q).prior=q.prior+weightedCopies bs := by
  induction bs generalizing q with
  | nil => simp [weightedCopies]
  | cons b bs ih => simp [List.foldl_cons,ih,ReportCursor.afterBundle,weightedCopies,Nat.add_assoc]

/-- Number of five-word descriptors at the end of one cell. -/
theorem ReportCell.after_prior {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :
    (c.after q).prior=q.prior+(c.operands q).length := by
  simp [after,fold_prior,operands,ReportCursor.afterCounts,bundleOperands_length,Nat.add_assoc,countFrame]

/-- The aggregate count passed in frame slot 35 is the true emitted list length. -/
theorem cellOperands_count {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) :
    (cs.foldl (fun a c => c.after a) q).prior=q.prior+(cellOperands cs q).length := by
  induction cs generalizing q with
  | nil => simp [cellOperands]
  | cons c cs ih => simp [cellOperands,List.foldl_cons,ih,c.after_prior,Nat.add_assoc]

private theorem cells_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : ReportLayout) (cs : List (ReportCell l)) (q : ReportCursor) (p description : ℕ) (s : Bank w) (m : Memory w)
    (stable : l.stable (readings s)) (loaded : q.loaded (readings s)) (ptr : (s 0).val=p)
    (stop : (s 1).val=p+6*cs.length) (input : cellInputs w description cs q p (readings m)) :
    ∃ es t mt, Runs pub mac (.whileLt 0 1 cellReports) s m es t mt ∧ TraceOK es (reportBits cs) es.length ∧
      traceCost es ≤ cellTicks cs q ∧ (cs.foldl (fun a c => c.after a) q).loaded (readings t) ∧
      readings mt=cellImages cs q (readings m) := by
  induction cs generalizing q p s m with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at stop
    have guard : ¬s 0<s 1 := by change ¬(s 0).val<(s 1).val; rw [ptr,stop]; omega
    exact ⟨_,s,m,.whileDone guard,by simp [TraceOK,tick,reportBits],
      by simp [cellTicks,traceCost,tick,VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra],loaded,rfl⟩
  | cons c cs ih =>
    have endAddr : p+6*(c::cs).length=(p+6)+6*cs.length := by simp; omega
    have guard : s 0<s 1 := by change (s 0).val<(s 1).val; rw [ptr,stop,endAddr]; omega
    obtain ⟨a,u,mu,r₁,tr₁,c₁,st,ld,p',m₁⟩ := c.runs pub mac s m l q p description stable loaded ptr input.1
    have stp : (u 1).val=(p+6)+6*cs.length := (congrArg Fin.val (r₁.keepsReg (by decide))).trans (stop.trans endAddr)
    obtain ⟨b,t,mt,r₂,tr₂,c₂,final,image⟩ := ih (c.after q) (p+6) u mu st ld p' stp (m₁ ▸ input.2)
    refine ⟨_,t,mt,.whileStep guard r₁ r₂,?_,?_,final,?_⟩
    · simpa only [reportBits,List.flatMap_cons,List.length_cons,List.length_append] using (tr₁.append tr₂).cons_tick
    · change 1+traceCost (a++b) ≤ 1+c.work q+cellTicks cs (c.after q)
      rw [show traceCost (a++b)=traceCost a+traceCost b from VPVNP.RAMBuckets.cost_append ..]; omega
    · rw [image,m₁,cellImages]

/-- The actual pre-call owner traversal installs the true operand count and every physically
addressed report bit, private checker binding and tally descriptor. Only the represented
cell bits are guessed. All arithmetic and delivery preconditions refer to real input words
and the explicitly given intermediate memory writes. -/
theorem prepareCellReports_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : ReportLayout) (cs : List (ReportCell l)) (q : ReportCursor)
    (description : ℕ) (fp : (pub 0).val=l.frame) (zero : q.prior=0)
    (seed : l.seed q cs.length (readings m)) (frame : l.frame+95<2^w) (ctl : l.control+27<2^w)
    (headerRoom : l.headers+6*cs.length<2^w) (raw : l.fieldWidth+l.bodyCap<2^w)
    (input : cellInputs w description cs q l.headers (readings m)) :
    ∃ es t mt, Runs pub mac prepareCellReports s m es t mt ∧ TraceOK es (reportBits cs) es.length ∧
      traceCost es ≤ prepareSetup.slots+cellTicks cs q+(writeFrame 32 60 61 35).slots ∧
      readings mt=Function.update (cellImages cs q (readings m)) (l.frame+35) (cellOperands cs q).length := by
  obtain ⟨a,u,r₁,c₁,st,ld,ptr,stop⟩ := prepareSetup_runs pub mac s m l q cs.length fp zero seed frame ctl headerRoom raw
  obtain ⟨b,y,my,r₂,tr₂,c₂,final,img⟩ := cells_run pub mac l cs q l.headers description u m st ld ptr stop input
  let z := NatState.ofWords y my
  have count : z.reg 32=(cellOperands cs q).length := by
    have he := final.2.2.2
    change readings y 32=(cellOperands cs q).length
    simpa [cellOperands_count,zero] using he
  have safe : (writeFrame 32 60 61 35).fixedSafe w (readings pub) z := by
    simp [writeFrame,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
      Function.update,addressOpFits,readings,fp]; omega
  obtain ⟨d,t,mt,r₃,c₃,e₃⟩ := (writeFrame 32 60 61 35).runFixed pub mac y my safe
  have plain {code : Code} {s₀ m₀ xs s₁ m₁} (r : Runs pub mac code s₀ m₀ xs s₁ m₁) (h : code.unsigned=true) :
      TraceOK xs [] xs.length :=
    ⟨rfl,List.flatMap_eq_nil_iff.mpr fun e he => (r.unsigned_events h e he).1,fun e he => (r.unsigned_events h e he).2⟩
  refine ⟨_,t,mt,r₁.seq (r₂.seq r₃),?_,?_,?_⟩
  · simpa only [List.length_append,List.nil_append,List.append_nil] using
      (plain r₁ (by decide)).append (tr₂.append (plain r₃ (by decide)))
  · unfold traceCost
    simp only [VPVNP.RAMBuckets.cost_append]
    change traceCost a+(traceCost b+traceCost d) ≤ _
    omega
  · have he := congrArg NatState.mem e₃
    change readings mt=((writeFrame 32 60 61 35).fixedEval (readings pub) z).mem at he
    rw [he]
    have hm : z.mem=cellImages cs q (readings m) := img
    simp [writeFrame,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,readings,fp,count,hm]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- Once the actual report stream is fixed, two native returns are identical in every
event, register and shared-memory word, including all original load/store histories. -/
theorem prepareCellReports_unique {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m a t mt b u mu} (ra : Runs pub mac prepareCellReports s m a t mt)
    (rb : Runs pub mac prepareCellReports s m b u mu)
    (choice : a.flatMap TeamRAM.Event.choices=b.flatMap TeamRAM.Event.choices) :
    a=b ∧ t=u ∧ mt=mu :=
  unique_returns (c := prepareCellReports) (by decide) ra rb
    (tail := []) (tail' := []) (by simpa using choice)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportBatchCost
section
/-! # Sparse total native charge over the owning team's true cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA DiagonalResidueRAM

/-- Actual original-site header and one-copy weighted metadata volume. -/
def teamOriginal {l : ReportLayout} (cs : List (ReportCell l)) :=
  (cs.map fun c => originalFields c.bundles).sum

/-- Actual number of expanded marked occurrences among this owner's cells. -/
def teamWeighted {l : ReportLayout} (cs : List (ReportCell l)) :=
  (cs.map fun c => weightedCopies c.bundles).sum

/-- All loop guards, header decoding, supplemental rows, and sampled bits are
charged to the owned cells and genuine metadata. The multiplicity term charges
only the physically listed marked positions. -/
theorem cellTicks_sparse {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) :
    cellTicks cs q ≤ 1+(79+105*l.gadgets+16*(l.gadgets*l.countWidth))*cs.length+
      129*teamOriginal cs*(l.fieldWidth+1)+131*teamWeighted cs := by
  induction cs generalizing q with
  | nil => simp [cellTicks,teamOriginal,teamWeighted]
  | cons c cs ih =>
    have step := c.sparse_cost q
    have tail := ih (c.after q)
    change 1+(c.prefixCost q+publishCell.slots+(6*c.bits.length+6))+cellTicks cs (c.after q) ≤ _
    simp only [teamOriginal,teamWeighted,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    unfold teamOriginal teamWeighted at tail
    nlinarith

/-- Uniform ordinary-tick bound for the complete native owner program, with no
work on unused staging capacity and no per-cell scan of the parameter vector. -/
theorem prepare_sparse_charge {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) :
    prepareSetup.slots+cellTicks cs q+(writeFrame 32 60 61 35).slots ≤
      54+(79+105*l.gadgets+16*(l.gadgets*l.countWidth))*cs.length+
      129*teamOriginal cs*(l.fieldWidth+1)+131*teamWeighted cs := by
  have h := cellTicks_sparse cs q
  change 49+cellTicks cs q+4 ≤ _
  omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportWrites
section
/-! # Persistent reads from the actual chronological report writes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyPacketEmit Packing.BottomReports

/-- One physically contiguous block of report words written by the owner. -/
structure ReportWrite where
  /-- Absolute destination. -/
  address : ℕ
  /-- The actual successive natural scalar values. -/
  data : List ℕ

/-- Consecutive native stores as a numerical memory update. -/
def ReportWrite.apply (s : ReportWrite) (m : ℕ → ℕ) := Writer.write m s.address s.data

/-- Chronological execution of a list of compact write intervals. -/
def applyWrites (m : ℕ → ℕ) (ss : List ReportWrite) := ss.foldl (fun x s => s.apply x) m

/-- The two destination intervals have no shared word. -/
def ReportWrite.apart (s t : ReportWrite) :=
  s.address+s.data.length ≤ t.address ∨ t.address+t.data.length ≤ s.address

/-- Words outside every written range survive the whole report traversal. -/
theorem writes_outside (m : ℕ → ℕ) (ss : List ReportWrite) (a : ℕ)
    (no : ∀ t∈ss, a<t.address ∨ t.address+t.data.length ≤ a) : applyWrites m ss a=m a := by
  induction ss generalizing m with
  | nil => rfl
  | cons t ts ih =>
    change applyWrites (t.apply m) ts a=m a
    rw [ih _ (fun z hz => no z (.tail _ hz))]
    exact Writer.write_outside _ _ _ _ (no _ List.mem_cons_self)

/-- Every block is read back exactly after the whole write plan on disjoint physical intervals. -/
theorem writes_readback (m : ℕ → ℕ) (ss : List ReportWrite) (apart : ss.Pairwise ReportWrite.apart)
    (s : ReportWrite) (mem : s∈ss) :
    CellPacket.WordsAt (applyWrites m ss) s.address s.data := by
  induction ss generalizing m with
  | nil => simp at mem
  | cons t ts ih =>
    obtain ⟨dis,tail⟩ := List.pairwise_cons.mp apart
    rcases List.mem_cons.mp mem with rfl | ht
    · intro i
      change applyWrites (s.apply m) ts (s.address+i.val)=_
      rw [writes_outside _ _ _ (by
        intro u hu
        have h := dis u hu
        have hi := i.isLt
        rcases h with a | b <;> omega)]
      exact Writer.write_read _ _ _ i
    · exact ih (t.apply m) tail ht

private theorem written_as_words (base : ℕ) (values m : ℕ → ℕ) (len : ℕ) :
    written base values m len=Writer.write m base (List.ofFn fun i : Fin len => values i.val) := by
  funext p
  by_cases h : base ≤ p ∧ p<base+len
  · let i : Fin len := ⟨p-base,by omega⟩
    let j : Fin (List.ofFn fun k : Fin len => values k.val).length := ⟨i.val,by simp⟩
    have eq : p=base+i.val := by dsimp [i]; omega
    rw [eq,written_at _ _ _ i.isLt,show base+i.val=base+j.val by rfl,Writer.write_read]
    simp [j]
  · rw [written,ite_eq_right (by omega),Writer.write_outside _ _ _ _ (by simp; omega)]

/-- The actual bit-reference block and the five-word descriptor block of one writer. -/
def operandWrites (f : DiagonalTallyOperandArray.Frame) (k : DiagonalTallyOperandArray.Kind) : List ReportWrite :=
  [⟨f.refs,List.ofFn fun i : Fin (f.nrefs k) => f.refValue k i.val⟩,
   ⟨f.descriptors,List.ofFn fun i : Fin (5*f.nrows k) => f.field k i.val⟩]

theorem operandWrites_image (f : DiagonalTallyOperandArray.Frame) (k : DiagonalTallyOperandArray.Kind)
    (m : ℕ → ℕ) : f.image k m=applyWrites m (operandWrites f k) := by
  simp only [DiagonalTallyOperandArray.Frame.image,written_as_words,operandWrites,applyWrites,
    List.foldl_cons,List.foldl_nil,ReportWrite.apply]

/-- Chronological outputs for one original retained site. -/
def ReportBundle.writes (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor) :=
  [⟨q.packed,TallySidecar.fields b.positions⟩,⟨q.supplement,(b.rows q).flatMap CellSparse.Packet.record⟩] ++
    operandWrites (b.frame l q.toReportCursor q.external) .unary

theorem ReportBundle.writes_image (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor) (m : ℕ → ℕ) :
    b.image l q m=applyWrites m (b.writes l q) := by
  rw [image,operandWrites_image,writes]
  rfl

/-- The compact memory writes of all bundles in their stable physical order. -/
def bundleWrites (l : ReportLayout) : List ReportBundle → LocalReportCursor → List ReportWrite
  | [],_ => []
  | b::bs,q => b.writes l q ++ bundleWrites l bs (q.advance b)

theorem bundleWrites_image (l : ReportLayout) (bs : List ReportBundle) (q : LocalReportCursor) (m : ℕ → ℕ) :
    bundleImages l bs q m=applyWrites m (bundleWrites l bs q) := by
  induction bs generalizing q m with
  | nil => rfl
  | cons b bs ih =>
    rw [bundleImages,ih,b.writes_image,bundleWrites]
    simp only [applyWrites,List.foldl_append]

/-- Per-cell counter, width and sampled report words after emitting the physical bindings. -/
def ReportCell.finalWrites {l : ReportLayout} (c : ReportCell l) (endCursor : LocalReportCursor) :
    List ReportWrite :=
  [⟨l.counters+2*c.number,[endCursor.previousRows,endCursor.supplement-(l.supplement+c.number*l.supplementStride)]⟩,
   ⟨l.tailWidths+c.number,[endCursor.external-(c.external+c.supplied)]⟩,
   ⟨c.external+c.supplied,c.bits.map Bool.toNat⟩]

/-- True compact layout of the entire cell, including the scalar words in the typed task input. -/
def ReportCell.writes {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :=
  operandWrites (c.countFrame q) .count ++ bundleWrites l c.bundles (c.localStart q) ++
    c.finalWrites (c.localEnd q)

theorem ReportCell.writes_image {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) (m : ℕ → ℕ) :
    c.image q m=applyWrites m (c.writes q) := by
  simp only [image,finalImage,publishImage,prefixImage,bundleWrites_image,operandWrites_image,
    writes,finalWrites,applyWrites,List.foldl_append,List.foldl_cons,List.foldl_nil,ReportWrite.apply]
  rfl

/-- Complete chronological plan for the true owned headers. -/
def cellWrites {l : ReportLayout} : List (ReportCell l) → ReportCursor → List ReportWrite
  | [],_ => []
  | c::cs,q => c.writes q ++ cellWrites cs (c.after q)

theorem cellWrites_image {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) (m : ℕ → ℕ) :
    cellImages cs q m=applyWrites m (cellWrites cs q) := by
  induction cs generalizing q m with
  | nil => rfl
  | cons c cs ih =>
    rw [cellImages,ih,c.writes_image,cellWrites]
    simp only [applyWrites,List.foldl_append]

/-- Final dynamic count in the real frame word, after all owned-cell writes. -/
def prepareWrites {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) :=
  cellWrites cs q ++ [⟨l.frame+35,[(cellOperands cs q).length]⟩]

theorem prepareWrites_image {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) (m : ℕ → ℕ) :
    Function.update (cellImages cs q m) (l.frame+35) (cellOperands cs q).length =
      applyWrites m (prepareWrites cs q) := by
  rw [cellWrites_image,prepareWrites]
  simp only [applyWrites,List.foldl_append,List.foldl_cons,List.foldl_nil,ReportWrite.apply,Writer.write]

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportChoices
section
/-! # Coordinates for the complete native stream of checked cell reports -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

/-- Consecutive bits of an arbitrary native guess tape. -/
def reportSlice (a : ℕ → Bool) (p n : ℕ) := List.ofFn fun i : Fin n => a (p+i.val)

private theorem slice_append (a : ℕ → Bool) (p n m : ℕ) :
    reportSlice a p n ++ reportSlice a (p+n) m=reportSlice a p (n+m) := by
  simp [reportSlice,List.ofFn_add,Nat.add_assoc]

/-- Replace only the guessed use bits of an immutable bottom site. -/
def ReportBundle.withTape (b : ReportBundle) (a : ℕ → Bool) (p : ℕ) : ReportBundle :=
  {b with uses := fun i => a (p+i.val)}

/-- Copy every site header and one-copy payload, assigning its actual expanded number
of consecutive native choice bits. -/
def tapeBundles (a : ℕ → Bool) : ℕ → List ReportBundle → List ReportBundle
  | _,[] => []
  | p,b::bs => b.withTape a p :: tapeBundles a (p+b.useCount) bs

@[simp] theorem tapeBundles_length (a : ℕ → Bool) (p : ℕ) (bs : List ReportBundle) :
    (tapeBundles a p bs).length=bs.length := by
  induction bs generalizing p <;> simp [tapeBundles, *]

@[simp] theorem tapeBundles_useCount (a : ℕ → Bool) (p : ℕ) (bs : List ReportBundle) :
    (tapeBundles a p bs).map ReportBundle.useCount=bs.map ReportBundle.useCount := by
  induction bs generalizing p <;> simp [tapeBundles,ReportBundle.withTape,ReportBundle.useCount, *]

theorem tapeBundles_bits (a : ℕ → Bool) (p : ℕ) (bs : List ReportBundle) :
    (tapeBundles a p bs).flatMap (fun b => List.ofFn b.uses)=
      reportSlice a p (bs.map ReportBundle.useCount).sum := by
  induction bs generalizing p with
  | nil => simp [tapeBundles,reportSlice]
  | cons b bs ih =>
    simp only [tapeBundles,List.flatMap_cons,ih,List.map_cons,List.sum_cons]
    exact slice_append ..

/-- Row-major gadget fields, followed by the true retained sites' expanded flags. -/
def ReportCell.withTape {l : ReportLayout} (c : ReportCell l) (a : ℕ → Bool) (p : ℕ) : ReportCell l :=
  {c with counts := fun g j => a (p+(g.val*l.countWidth+j.val)),
          bundles := tapeBundles a (p+l.gadgets*l.countWidth) c.bundles}

@[simp] theorem ReportCell.withTape_tailWidth {l : ReportLayout} (c : ReportCell l) (a : ℕ → Bool) (p : ℕ) :
    (c.withTape a p).tailWidth=c.tailWidth := by simp [tailWidth,withTape]

@[simp] theorem ReportCell.withTape_headerWords {l : ReportLayout} (c : ReportCell l) (a : ℕ → Bool) (p : ℕ) :
    (c.withTape a p).headerWords=c.headerWords := by simp [headerWords,withTape]

theorem ReportCell.withTape_bits {l : ReportLayout} (c : ReportCell l) (a : ℕ → Bool) (p : ℕ) :
    (c.withTape a p).bits=reportSlice a p c.tailWidth := by
  simp only [bits,withTape,tapeBundles_bits,tailWidth]
  rw [← slice_append]
  exact congrArg (fun xs => xs++_) (List.ofFn_mul (fun i : Fin (l.gadgets*l.countWidth) => a (p+i.val))).symm

/-- Decode the complete native choice tape against the true ordered physical cells. -/
def tapeCells {l : ReportLayout} (a : ℕ → Bool) : ℕ → List (ReportCell l) → List (ReportCell l)
  | _,[] => []
  | p,c::cs => c.withTape a p :: tapeCells a (p+c.tailWidth) cs

@[simp] theorem tapeCells_length {l : ReportLayout} (a : ℕ → Bool) (p : ℕ) (cs : List (ReportCell l)) :
    (tapeCells a p cs).length=cs.length := by
  induction cs generalizing p <;> simp [tapeCells, *]

theorem tapeCells_bits {l : ReportLayout} (a : ℕ → Bool) (p : ℕ) (cs : List (ReportCell l)) :
    reportBits (tapeCells a p cs)=reportSlice a p (reportBits cs).length := by
  induction cs generalizing p with
  | nil => simp [reportBits,tapeCells,reportSlice]
  | cons c cs ih =>
    change (c.withTape a p).bits++reportBits (tapeCells a (p+c.tailWidth) cs)=_
    rw [c.withTape_bits,ih]
    simp only [reportBits,List.flatMap_cons,List.length_append,c.bits_length]
    exact slice_append ..

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportAllocation
section
/-! # Length-only address reservations for the native report and selected-cube stages -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyAllocation

/-- Length-only ceilings for the two private scratch partitions of a processor. -/
structure Bounds where
  /-- Total number of global cells, bounding the owned subset as well. -/
  cells : ℕ
  /-- Total number of retained one-copy site descriptions. -/
  bundles : ℕ
  /-- Upper bound on marked one-copy positions in a single retained description. -/
  marked : ℕ
  /-- Bound on the expanded marked copies among all cells of the processor. -/
  uses : ℕ
  /-- Fixed gadget coordinate count. -/
  gadgets : ℕ
  /-- Width of each cell gadget count. -/
  countWidth : ℕ
  /-- Bound on actual owned cube vertices. -/
  vertices : ℕ
  /-- Fixed number of bit references for a cube lookup. -/
  cubeWidth : ℕ
  /-- Upper bound on supplemental checker words in any one cell. -/
  supplementStride : ℕ

/-- The per-cell controls and true supplemental sources precede typed private task windows. -/
structure BeforeTasks where
  /-- First address available after the earlier geometry and receive banks. -/
  start : ℕ
  /-- Length-only maxima. -/
  bound : Bounds

/-- One width word per global cell. -/
def BeforeTasks.tailWidths (a : BeforeTasks) := a.start

/-- Reserved contiguous supplemental row stream of every global cell. -/
def BeforeTasks.supplement (a : BeforeTasks) := a.tailWidths+a.bound.cells

/-- Two returned scalar counters per global cell. -/
def BeforeTasks.counters (a : BeforeTasks) := a.supplement+a.bound.cells*a.bound.supplementStride

/-- Merged count scratch for typed calls. -/
def BeforeTasks.merged (a : BeforeTasks) := a.counters+2*a.bound.cells

/-- Compact four-word supplemental headers for the owned cells. -/
def BeforeTasks.four (a : BeforeTasks) := a.merged+a.bound.cells

/-- Independent six-word scanner headers for the owned cells. -/
def BeforeTasks.six (a : BeforeTasks) := a.four+4*a.bound.cells

/-- Two first/past bundle ordinals per global cell. -/
def BeforeTasks.ranges (a : BeforeTasks) := a.six+6*a.bound.cells

/-- The stable six-word list of genuine bottom bundles. -/
def BeforeTasks.bundleTable (a : BeforeTasks) := a.ranges+2*a.bound.cells

/-- First free word for later typed task windows. -/
def BeforeTasks.limit (a : BeforeTasks) := a.bundleTable+6*a.bound.bundles

/-- The exact pre-task footprint includes only address reservations; the program
writes the actual headers and rows counted in its sparse tick bounds. -/
theorem BeforeTasks.footprint (a : BeforeTasks) : a.limit =
    a.start+16*a.bound.cells+a.bound.cells*a.bound.supplementStride+6*a.bound.bundles := by
  simp [limit,bundleTable,ranges,six,four,merged,counters,supplement,tailWidths]; ring

/-- The lookup and tally partitions start after the typed call windows, earlier packet
vertex triples and immutable finite cube tables. -/
structure AfterTasks where
  /-- First fresh address after all previous input banks. -/
  start : ℕ
  /-- Length-only maxima. -/
  bound : Bounds

/-- Two begin/end reference words for each owned vertex. -/
def AfterTasks.lookupRows (a : AfterTasks) := a.start

/-- Gather references to actual incident physical packet bits. -/
def AfterTasks.lookupRefs (a : AfterTasks) := a.lookupRows+2*a.bound.vertices

/-- One chosen cube table ID per owned vertex. -/
def AfterTasks.ids (a : AfterTasks) := a.lookupRefs+a.bound.vertices*a.bound.cubeWidth

/-- The real packed count and three-word metadata rows for each original bundle. -/
def AfterTasks.packed (a : AfterTasks) := a.ids+a.bound.vertices+1

/-- Actual physical bit references for cell count and use operands. -/
def AfterTasks.refs (a : AfterTasks) := a.packed+a.bound.bundles*(1+3*a.bound.marked)+1

/-- The five-word descriptor array, also reserving the subsequent cube suffix. -/
def AfterTasks.descriptors (a : AfterTasks) :=
  a.refs+(a.bound.cells*a.bound.gadgets*a.bound.countWidth+a.bound.uses)+1

/-- Upper bound for the true cell-plus-cube operand count. -/
def Bounds.operands (b : Bounds) := b.cells*b.gadgets+b.uses+b.vertices

/-- Lowest permitted start of the generated scatter records. -/
def AfterTasks.fresh (a : AfterTasks) := a.descriptors+5*a.bound.operands+1

/-- Fixed address of the local subtotal bank, independently of the actual count.
The compiled alignment routine puts the generated records immediately before it. -/
def AfterTasks.localBase (a : AfterTasks) := a.fresh+2*a.bound.operands

/-- Exact tail allocation size before dynamic tally evaluation. Gaps separate source
words and output cursors even at degenerate dimensions. -/
theorem AfterTasks.footprint (a : AfterTasks) : a.fresh=a.start+4+3*a.bound.vertices+
    a.bound.vertices*a.bound.cubeWidth+a.bound.bundles*(1+3*a.bound.marked)+
    a.bound.cells*a.bound.gadgets*a.bound.countWidth+a.bound.uses+5*a.bound.operands := by
  simp [fresh,descriptors,refs,packed,ids,lookupRefs,lookupRows]; ring

/-- The pre-task reservations supply exactly the listed task/geometry control fields.
Other independently installed control scalars are read from the underlying layout. -/
def BeforeTasks.controls (a : BeforeTasks) (previous : ℕ → ℕ) : ℕ → ℕ
  | 7 => a.tailWidths | 11 => a.four | 12 => a.supplement | 13 => a.bound.supplementStride
  | 14 => a.counters | 15 => a.merged | 16 => 1+a.bound.gadgets*(1+a.bound.countWidth)
  | 17 => a.six | 18 => a.ranges | 19 => a.bundleTable | i => previous i

/-- The six post-task supplemental input controls are length-only scalar words. -/
def AfterTasks.controls (a : AfterTasks) (fieldWidth bodyCap : ℕ) (previous : ℕ → ℕ) : ℕ → ℕ
  | 22 => a.bound.countWidth | 23 => fieldWidth | 24 => bodyCap | 25 => a.packed
  | 26 => a.refs | 27 => a.bound.gadgets | i => previous i

/-- The post-task frame pointers share the existing vertex triples in slot 78 and the
immutable recipe, ID lookup, and literal addresses already installed by cube setup. -/
def AfterTasks.frameFields (a : AfterTasks) (previous : ℕ → ℕ) : ℕ → ℕ
  | 34 => a.localBase | 44 => a.descriptors | 45 => a.lookupRows | 71 => a.ids
  | 80 => a.lookupRefs | i => previous i

/-- One scalar ceiling suffices for the allocation proof; separately bounded geometric
dimensions retain their own concrete values in the actual address formulas. -/
structure Bounds.Le (b : Bounds) (K : ℕ) : Prop where
  /-- Global cell count. -/
  cells : b.cells ≤ K
  /-- Retained bottom-bundle count. -/
  bundles : b.bundles ≤ K
  /-- Maximum one-copy marked count. -/
  marked : b.marked ≤ K
  /-- Actual expanded marked-copy ceiling. -/
  uses : b.uses ≤ K
  /-- Gadget alphabet cardinality. -/
  gadgets : b.gadgets ≤ K
  /-- Count bit width. -/
  countWidth : b.countWidth ≤ K
  /-- Owned-vertex ceiling. -/
  vertices : b.vertices ≤ K
  /-- Fixed lookup digit width. -/
  cubeWidth : b.cubeWidth ≤ K
  /-- Per-cell supplemental address stride. -/
  supplementStride : b.supplementStride ≤ K

/-- Pre-task geometry/control allocation fits a fixed polynomial in the common length ceiling. -/
theorem BeforeTasks.polynomial_room (a : BeforeTasks) {K : ℕ} (h : a.bound.Le K) :
    a.limit ≤ a.start+23*(K+1)^2 := by
  rw [a.footprint]
  have prod := Nat.mul_le_mul h.cells h.supplementStride
  nlinarith [h.cells,h.bundles]

/-- The complete lookup/metadata/operand partition has a fixed cubic bound independent
of the profile and private assignment. -/
theorem AfterTasks.polynomial_room (a : AfterTasks) {K : ℕ} (h : a.bound.Le K) :
    a.fresh ≤ a.start+32*(K+1)^3 := by
  rw [a.footprint]
  unfold Bounds.operands
  have lu := Nat.mul_le_mul h.vertices h.cubeWidth
  have pm := Nat.mul_le_mul h.bundles (show 1+3*a.bound.marked ≤ 1+3*K by have := h.marked; omega)
  have cg := Nat.mul_le_mul h.cells h.gadgets
  have cw := Nat.mul_le_mul cg h.countWidth
  nlinarith [h.vertices,h.uses]

end DiagonalTallyAllocation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportRanges
section
/-! # Cursor advances and occupied physical intervals of report preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open Packing.BottomReports

/-- The number of compact packed source scalars in a list of genuine original bundles. -/
def packedWords (bs : List ReportBundle) := (bs.map fun b => 1+3*b.positions.length).sum

/-- Scalar length of the emitted supplemental checker rows for these genuine bundles. -/
def supplementWords (bs : List ReportBundle) := (bs.map fun b => 9*b.positions.length+6).sum

/-- Both cursor increments count actual emitted scalar words. -/
theorem bundle_fold_fields (bs : List ReportBundle) (q : LocalReportCursor) :
    let e := bs.foldl LocalReportCursor.advance q
    e.packed=q.packed+packedWords bs ∧ e.refs=q.refs+weightedCopies bs ∧
      e.descriptors=q.descriptors+5*weightedCopies bs ∧ e.supplement=q.supplement+supplementWords bs := by
  induction bs generalizing q with
  | nil => simp [packedWords,weightedCopies,supplementWords]
  | cons b bs ih =>
    dsimp only [List.foldl_cons]
    obtain ⟨p,r,d,s⟩ := ih (q.advance b)
    simp only [LocalReportCursor.advance,ReportCursor.afterBundle] at p r d s
    simp only [packedWords,weightedCopies,supplementWords,List.map_cons,List.sum_cons,Nat.mul_add]
    simp only [LocalReportCursor.advance,ReportCursor.afterBundle] at ⊢
    simp only [packedWords,weightedCopies,supplementWords] at p r d s
    omega

/-- Global streams after the count writer and every original bundle of one cell. -/
theorem cell_after_fields {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :
    (c.after q).packed=q.packed+packedWords c.bundles ∧
    (c.after q).refs=q.refs+l.gadgets*l.countWidth+weightedCopies c.bundles ∧
    (c.after q).descriptors=q.descriptors+5*(l.gadgets+weightedCopies c.bundles) := by
  obtain ⟨p,r,d,_⟩ := bundle_fold_fields c.bundles (c.localStart q)
  rw [← c.global_end q]
  exact ⟨p,r,by simpa [ReportCell.localEnd,ReportCell.localStart,ReportCursor.afterCounts,Nat.mul_add,Nat.add_assoc] using d⟩

/-- Total compact source-word stream of the selected team. -/
def teamPacked {l : ReportLayout} (cs : List (ReportCell l)) := (cs.map fun c => packedWords c.bundles).sum

/-- The actual terminal global cursors, including the fixed count block for every owned cell. -/
theorem cells_fold_fields {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) :
    let e := cs.foldl (fun a c => c.after a) q
    e.packed=q.packed+teamPacked cs ∧ e.refs=q.refs+cs.length*(l.gadgets*l.countWidth)+teamWeighted cs ∧
      e.descriptors=q.descriptors+5*(cs.length*l.gadgets+teamWeighted cs) := by
  induction cs generalizing q with
  | nil => simp [teamPacked,teamWeighted]
  | cons c cs ih =>
    dsimp only [List.foldl_cons]
    obtain ⟨p,r,d⟩ := ih (c.after q)
    obtain ⟨cp,cr,cd⟩ := cell_after_fields c q
    simp only [teamPacked,teamWeighted,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.mul_add]
    simp only [teamPacked,teamWeighted,Nat.mul_add] at p r d
    rw [Nat.mul_add] at cd
    omega

/-- Half-open containment of the entire store block, allowing zero-word arrays. -/
def ReportWrite.within (s : ReportWrite) (a b : ℕ) := a ≤ s.address ∧ s.address+s.data.length ≤ b

private theorem row_length (b : ReportBundle) (q : LocalReportCursor) :
    ((b.rows q).flatMap CellSparse.Packet.record).length=9*b.positions.length+6 := by
  rw [ReportBundle.rows,List.flatMap_append,List.length_append,Writer.Frame.rows_words_length]
  simp [Writer.Frame.zeroRow,
    CellSparse.Packet.record,CellSparse.Packet.port]

/-- The four physical output streams over a contiguous sequence of original bundles. -/
def bundleRange (q e : LocalReportCursor) (s : ReportWrite) :=
  s.within q.packed e.packed ∨ s.within q.refs e.refs ∨
    s.within q.descriptors e.descriptors ∨ s.within q.supplement e.supplement

theorem bundle_write_range (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor)
    (s : ReportWrite) (hs : s∈b.writes l q) : bundleRange q (q.advance b) s := by
  simp only [ReportBundle.writes,operandWrites,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with (rfl|rfl)|(rfl|rfl)
  · exact Or.inl ⟨le_rfl,by simp [LocalReportCursor.advance,ReportCursor.afterBundle,TallySidecar.fields_length]; omega⟩
  · exact Or.inr (Or.inr (Or.inr ⟨le_rfl,by rw [row_length]; change q.supplement+(9*b.positions.length+6) ≤ q.supplement+9*b.positions.length+6; omega⟩))
  · exact Or.inr (Or.inl ⟨le_rfl,by simp [ReportBundle.frame,DiagonalTallyOperandArray.Frame.nrefs,
      LocalReportCursor.advance,ReportCursor.afterBundle,ReportBundle.useCount]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨le_rfl,by simp [ReportBundle.frame,DiagonalTallyOperandArray.Frame.nrows,
      LocalReportCursor.advance,ReportCursor.afterBundle,ReportBundle.useCount]⟩))

theorem bundleWrites_range (l : ReportLayout) (bs : List ReportBundle) (q : LocalReportCursor)
    (s : ReportWrite) (hs : s∈bundleWrites l bs q) :
    bundleRange q (bs.foldl LocalReportCursor.advance q) s := by
  induction bs generalizing q with
  | nil => simp [bundleWrites] at hs
  | cons b bs ih =>
    rw [bundleWrites,List.mem_append] at hs
    simp only [List.foldl_cons]
    obtain ⟨p,r,d,a⟩ := bundle_fold_fields bs (q.advance b)
    rcases hs with hb|ht
    · have h := bundle_write_range b l q s hb
      unfold bundleRange ReportWrite.within at h ⊢
      omega
    · have h := ih (q.advance b) ht
      unfold bundleRange ReportWrite.within at h ⊢
      have hp : q.packed ≤ (q.advance b).packed := by change _ ≤ q.packed+1+3*b.positions.length; omega
      have hr : q.refs ≤ (q.advance b).refs := Nat.le_add_right ..
      have hd : q.descriptors ≤ (q.advance b).descriptors := Nat.le_add_right ..
      have ha : q.supplement ≤ (q.advance b).supplement := by change _ ≤ q.supplement+9*b.positions.length+6; omega
      omega

/-- The three globally contiguous output streams shared by all cells of one owner. -/
def cursorRange (q e : ReportCursor) (s : ReportWrite) :=
  s.within q.packed e.packed ∨ s.within q.refs e.refs ∨ s.within q.descriptors e.descriptors

/-- All other stores lie in the true global cell's supplemental rows, counter pair,
width word or freshly guessed tail of the receiving bank. -/
def cellRange {l : ReportLayout} (c : ReportCell l) (s : ReportWrite) :=
  let a := l.supplement+c.number*l.supplementStride
  s.within a (a+supplementWords c.bundles) ∨ s.within (l.counters+2*c.number) (l.counters+2*c.number+2) ∨
    s.within (l.tailWidths+c.number) (l.tailWidths+c.number+1) ∨
    s.within (c.external+c.supplied) (c.external+c.supplied+c.tailWidth)

theorem cell_write_range {l : ReportLayout} (c : ReportCell l) (q : ReportCursor)
    (s : ReportWrite) (hs : s∈c.writes q) : cursorRange q (c.after q) s ∨ cellRange c s := by
  obtain ⟨p,r,d⟩ := cell_after_fields c q
  simp only [ReportCell.writes,List.mem_append] at hs
  rcases hs with (hc|hb)|hf
  · simp only [operandWrites,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl <;> left
    · apply Or.inr; apply Or.inl
      simp [ReportWrite.within,ReportCell.countFrame,DiagonalTallyOperandArray.Frame.nrefs,r]
    · apply Or.inr; apply Or.inr
      simp [ReportWrite.within,ReportCell.countFrame,DiagonalTallyOperandArray.Frame.nrows,d,Nat.mul_add]
  · have h := bundleWrites_range l c.bundles (c.localStart q) s hb
    obtain ⟨_,_,_,a⟩ := bundle_fold_fields c.bundles (c.localStart q)
    change bundleRange (c.localStart q) (c.localEnd q) s at h
    change (c.localEnd q).supplement=(c.localStart q).supplement+supplementWords c.bundles at a
    simp only [bundleRange,c.global_end q,ReportCell.localStart,ReportCursor.afterCounts,a] at h
    unfold cursorRange cellRange ReportWrite.within at *
    omega
  · right
    simp only [ReportCell.finalWrites,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl <;> simp [cellRange,ReportWrite.within,c.bits_length]

/-- Each store from the whole chronological preparation belongs to an actual owned
cell or to one of the three persistent arrays between its initial and final cursors. -/
theorem cellWrites_range {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    (s : ReportWrite) (hs : s∈cellWrites cs q) :
    cursorRange q (cs.foldl (fun a c => c.after a) q) s ∨ ∃ c∈cs, cellRange c s := by
  induction cs generalizing q with
  | nil => simp [cellWrites] at hs
  | cons c cs ih =>
    simp only [cellWrites,List.mem_append] at hs
    simp only [List.foldl_cons]
    obtain ⟨p,r,d⟩ := cell_after_fields c q
    obtain ⟨ep,er,ed⟩ := cells_fold_fields cs (c.after q)
    rcases hs with hc|ht
    · rcases cell_write_range c q s hc with h|h
      · left; unfold cursorRange ReportWrite.within at h ⊢; omega
      · exact Or.inr ⟨c,List.mem_cons_self,h⟩
    · rcases ih (c.after q) ht with h|⟨v,hv,h⟩
      · left; unfold cursorRange ReportWrite.within at h ⊢; omega
      · exact Or.inr ⟨v,.tail _ hv,h⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportOperandSource
section
/-! # Reading the source fields and absolute pointer arrays of actual report operands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyMaterialize DiagonalTallyOperandArray TallySidecar

/-- Read a block after the full native write history. -/
def present {w : ℕ} (m : Memory w) (s : ReportWrite) := CellPacket.WordsAt (readings m) s.address s.data

/-- The genuine output segments give every pointer that the operand materializer probes. -/
theorem arraysAt_of_present {w : ℕ} (m : Memory w) (f : Frame) (k : Kind)
    (read : ∀ s∈operandWrites f k,present m s) : f.ArraysAt k (readings m) := by
  have refs := read ⟨f.refs,List.ofFn fun i : Fin (f.nrefs k) => f.refValue k i.val⟩ (by simp [operandWrites])
  have desc := read ⟨f.descriptors,List.ofFn fun i : Fin (5*f.nrows k) => f.field k i.val⟩ (by simp [operandWrites])
  constructor
  · intro i hi
    simpa using desc ⟨i,by simpa using hi⟩
  · intro i hi
    simpa using refs ⟨i,by simpa using hi⟩

private theorem source_fields (ps : List Position) (i : ℕ) :
    (ps.flatMap Position.fields)[3*i]?=(ps[i]?).map Position.parameter ∧
    (ps.flatMap Position.fields)[3*i+1]?=(ps[i]?).map Position.place := by
  induction ps generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => exact ⟨rfl,rfl⟩
    | succ i => simpa [Position.fields,Nat.mul_succ,Nat.add_assoc] using ih i

/-- Real packed scalar positions read the immutable parameter name and exponent place of each
specific clone. The bounds also handle bundles with no copies without any division probe. -/
theorem ReportBundle.sourceWords {w : ℕ} (b : ReportBundle) (q : ReportCursor) (m : Memory w)
    (stored : present m ⟨q.packed,fields b.positions⟩) (i : Fin b.useCount) :
    let a := q.packed+3*(i.val/b.header.copies)+1
    (m a).val=(b.source i).parameter ∧ (m (a+1)).val=(b.source i).place := by
  have hi := i.isLt
  change i.val<b.positions.length*b.header.copies at hi
  have hb : 0<b.header.copies := by
    by_contra! hz
    have e : b.header.copies=0 := by omega
    simp [e] at hi
  let j := i.val/b.header.copies
  have hj : j<b.positions.length := (Nat.div_lt_iff_lt_mul hb).mpr hi
  have h0 : 3*j+1<(fields b.positions).length := by rw [fields_length]; omega
  have h1 : 3*j+1+1<(fields b.positions).length := by rw [fields_length]; omega
  have a0 := stored ⟨3*j+1,h0⟩
  have a1 := stored ⟨3*j+1+1,h1⟩
  have src := source_fields b.positions j
  have f0 : (fields b.positions)[3*j+1]?=some (b.source i).parameter := by
    simpa [fields,source,List.getElem?_eq_getElem hj,j] using src.1
  have f1 : (fields b.positions)[3*j+1+1]?=some (b.source i).place := by
    simpa [fields,source,List.getElem?_eq_getElem hj,j] using src.2
  simp only [List.getElem?_eq_getElem h0,List.getElem?_eq_getElem h1,Option.some.injEq] at f0 f1
  change (m (q.packed+3*j+1)).val=_ ∧ (m (q.packed+3*j+1+1)).val=_
  constructor
  · simpa only [readings,Nat.add_assoc] using a0.trans f0
  · simpa only [readings,Nat.add_assoc] using a1.trans f1

/-- Every five-word descriptor is available to the native materializer at its actual position. -/
def residents {w : ℕ} (m : Memory w) : ℕ → List Operand → Prop
  | _,[] => True
  | p,o::os => o.resident m p ∧ residents m (p+5) os

/-- Concatenation preserves the five-word physical stride. -/
theorem residents_append {w : ℕ} (m : Memory w) (p : ℕ) (xs ys : List Operand)
    (hx : residents m p xs) (hy : residents m (p+5*xs.length) ys) : residents m p (xs++ys) := by
  induction xs generalizing p with
  | nil => simpa using hy
  | cons x xs ih =>
    exact ⟨hx.1,ih (p+5) hx.2 (by simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hy)⟩

/-- Per-ordinal physical reads imply readiness of the whole finite block. -/
theorem residents_ofFn {w n : ℕ} (m : Memory w) (p : ℕ) (os : Fin n → Operand)
    (each : ∀ i, (os i).resident m (p+5*i.val)) : residents m p (List.ofFn os) := by
  induction n generalizing p with
  | zero => simp [residents]
  | succ n ih =>
    rw [List.ofFn_succ]
    refine ⟨by simpa using each 0,ih (p+5) (fun i => os i.succ) ?_⟩
    intro i
    simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using each i.succ

/-- From actual operand reads, only address ranges and ordinary arithmetic bounds remain
to obtain the verified materializer's full source condition. -/
theorem supplied_of_residents {w : ℕ} (m : Memory w) (p limit : ℕ) (os : List Operand)
    (inputs : residents m p os) (room : p+5*os.length ≤ limit)
    (bounds : ∀ o∈os, o.before limit ∧ o.fits w) : supplied m limit p os := by
  induction os generalizing p with
  | nil => trivial
  | cons o os ih =>
    simp only [List.length_cons,Nat.mul_succ] at room
    have head := bounds o List.mem_cons_self
    exact ⟨by omega,head.1,inputs.1,head.2,ih (p+5) inputs.2 (by omega)
      (fun x hx => bounds x (.tail _ hx))⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportBitsRead
section
/-! # Absolute readback and uniqueness of the compact report choice bits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA VPVNP.BurstRAM VPVNP.TapeWord

/-- Each physical raw bit in a list occupies one ordinary word. -/
def literalBitsAt (m : ℕ → ℕ) (p : ℕ) (bs : List Bool) := CellPacket.WordsAt m p (bs.map Bool.toNat)

/-- Read a list of bundles in the same order as the actual use report tail. -/
def useBitsAt (m : ℕ → ℕ) : ℕ → List ReportBundle → Prop
  | _,[] => True
  | p,b::bs => (∀ i : Fin b.useCount,m (p+i.val)=(b.uses i).toNat) ∧
    useBitsAt m (p+b.useCount) bs

private theorem ofFn_bits {n : ℕ} (m : ℕ → ℕ) (p : ℕ) (f : Fin n → Bool)
    (h : literalBitsAt m p (List.ofFn f)) (i : Fin n) : m (p+i.val)=(f i).toNat := by
  simpa using h ⟨i.val,by simp⟩

private theorem count_bits {u H : ℕ} (m : ℕ → ℕ) (p : ℕ) (f : Fin u → Fin H → Bool)
    (h : literalBitsAt m p (List.ofFn fun g => List.ofFn (f g)).flatten) :
    ∀ g j, m (p+g.val*H+j.val)=(f g j).toNat := by
  induction u generalizing p with
  | zero => exact fun g => g.elim0
  | succ u ih =>
    rw [literalBitsAt,List.ofFn_succ,List.flatten_cons,List.map_append] at h
    intro g
    refine Fin.cases ?_ (fun i j => ?_) g
    · intro j
      simpa using ofFn_bits m p (f 0) h.left j
    · have hr : literalBitsAt m (p+H) (List.ofFn fun g => List.ofFn (f g.succ)).flatten := by
        simpa only [literalBitsAt,List.length_map,List.length_ofFn] using h.right
      simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih (p+H) (fun g => f g.succ) hr i j

private theorem use_bits (m : ℕ → ℕ) (p : ℕ) (bs : List ReportBundle)
    (h : literalBitsAt m p (bs.flatMap fun b => List.ofFn b.uses)) : useBitsAt m p bs := by
  induction bs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    rw [literalBitsAt,List.flatMap_cons,List.map_append] at h
    exact ⟨ofFn_bits m p b.uses h.left,ih (p+b.useCount) (by
      simpa only [literalBitsAt,List.length_map,List.length_ofFn,ReportBundle.useCount] using h.right)⟩

/-- Any later memory retaining the genuine contiguous choice words supplies the checked
gadget fields and exactly one use bit per represented marked copy. -/
theorem ReportCell.readBits {l : ReportLayout} (c : ReportCell l) (m : ℕ → ℕ)
    (h : literalBitsAt m (c.external+c.supplied) c.bits) :
    (∀ g j, m (c.external+c.supplied+g.val*l.countWidth+j.val)=(c.counts g j).toNat) ∧
    useBitsAt m (c.external+c.supplied+l.gadgets*l.countWidth) c.bundles := by
  rw [literalBitsAt,bits,List.map_append] at h
  refine ⟨count_bits _ _ _ h.left,use_bits _ _ _ ?_⟩
  simpa [literalBitsAt,List.length_flatten,List.map_ofFn,Function.comp_def,List.ofFn_const] using h.right

/-- Checking a fixed-width gadget multiplicity forces every physically guessed digit of it. -/
theorem countBits_unique {n : ℕ} (a b : Fin n → Bool)
    (h : value (List.ofFn a)=value (List.ofFn b)) : a=b :=
  List.ofFn_injective (eq_of_length_value (by simp) h)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyAllocatedInputsBundle
section
/-! # Recovering all private bundle inputs through the native chronological writes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open Packing.BottomReports RoutingISA

/-- Addresses containing original scanner input words survive the listed stores. -/
def ReportReadsClear (live : ℕ → Prop) (ss : List ReportWrite) :=
  ∀ a, live a → ∀ t ∈ ss, a < t.address ∨ t.address+t.data.length ≤ a

theorem ReportReadsClear.sublist {live : ℕ → Prop} {ss ts : List ReportWrite}
    (h : ReportReadsClear live ts) (incl : ss ⊆ ts) : ReportReadsClear live ss :=
  fun a ha t ht => h a ha t (incl ht)

theorem ReportReadsClear.read {live : ℕ → Prop} {ss : List ReportWrite}
    (h : ReportReadsClear live ss) (m : ℕ → ℕ) {a : ℕ} (ha : live a) :
    applyWrites m ss a=m a := writes_outside m ss a (h a ha)

/-- The opaque one-copy body and scalar sidecar fit in their delivered interval.
The two translated staging bounds are private-assignment address arithmetic. -/
structure ReportBundle.SiteRoom (b : ReportBundle) (l : ReportLayout) (w description : ℕ) : Prop where
  body : (CellSparse.Packet.Source.boxBody b.factors).length ≤ l.bodyCap
  descriptionRoom : l.fieldWidth+l.bodyCap+(TallySidecar.bits l.fieldWidth b.positions).length ≤ description
  values : TallySidecar.Fits l.fieldWidth b.positions
  marked : b.positions.length ≤ b.header.cap
  padding : b.header.boxBase+(b.header.orig+b.positions.length) < 2^w
  translated : ∀ i < b.positions.length, b.header.boxBase+b.relative i < 2^w

/-- All seven cursors are monotone over any suffix of the actual bundle stream. -/
theorem local_le_fold (bs : List ReportBundle) (q : LocalReportCursor) :
    let t := bs.foldl LocalReportCursor.advance q
    q.packed ≤ t.packed ∧ q.refs ≤ t.refs ∧ q.descriptors ≤ t.descriptors ∧
    q.prior ≤ t.prior ∧ q.external ≤ t.external ∧ q.privateUse ≤ t.privateUse ∧
    q.supplement ≤ t.supplement ∧ q.previousRows ≤ t.previousRows := by
  induction bs generalizing q with
  | nil => simp
  | cons b bs ih =>
    have h := ih (q.advance b)
    simp only [List.foldl_cons,LocalReportCursor.advance,ReportCursor.afterBundle] at h ⊢
    omega

/-- The actual compact endpoints fit in their length-only allocated partitions. -/
structure BundleScanRoom (w : ℕ) (bs : List ReportBundle) (q : LocalReportCursor) : Prop where
  packed : (bs.foldl LocalReportCursor.advance q).packed < q.refs
  refs : (bs.foldl LocalReportCursor.advance q).refs < q.descriptors
  descriptors : (bs.foldl LocalReportCursor.advance q).descriptors < 2^w
  prior : (bs.foldl LocalReportCursor.advance q).prior < 2^w
  external : (bs.foldl LocalReportCursor.advance q).external < 2^w
  privateUse : (bs.foldl LocalReportCursor.advance q).privateUse < 2^w
  supplement : (bs.foldl LocalReportCursor.advance q).supplement ≤ q.packed
  rows : (bs.foldl LocalReportCursor.advance q).previousRows < 2^w

/-- The original receipt consists of a complete private bit string at its delivered site address. -/
def ReportBundle.delivered (b : ReportBundle) (l : ReportLayout) (description : ℕ) (m : ℕ → ℕ) :=
  ∀ j : Fin description, m (b.header.siteSlot+j.val)=
    (CellSparse.Packet.Source.siteWithTally l.fieldWidth l.bodyCap b.factors
      (TallySidecar.bits l.fieldWidth b.positions) j).toNat

/-- Recover the header and opaque site string at *each* native iteration from the original
grouped table and receipt, including after earlier packed, checker and operand stores. -/
theorem bundleInputs_of_received (w : ℕ) (l : ReportLayout) (description : ℕ)
    (bs : List ReportBundle) (q : LocalReportCursor) (p : ℕ) (original m : ℕ → ℕ)
    (live : ℕ → Prop) (read : ∀ a, live a → m a=original a)
    (clear : ReportReadsClear live (bundleWrites l bs q))
    (headers : CellPacket.WordsAt original p (bs.flatMap fun b => b.header.words))
    (headerLive : ∀ i < 6*bs.length, live (p+i))
    (sites : ∀ b ∈ bs, b.delivered l description original ∧ b.SiteRoom l w description ∧
      b.header.siteSlot+description ≤ q.packed ∧ ∀ j : Fin description, live (b.header.siteSlot+j.val))
    (width : l.fieldWidth ≤ w) (coords : l.parameters+l.gadgets < 2^w)
    (headerEnd : p+6*bs.length < 2^w) (room : BundleScanRoom w bs q) :
    bundleInputs w l description bs q p m := by
  induction bs generalizing q p m with
  | nil => trivial
  | cons b bs ih =>
    let next := q.advance b
    let t := bs.foldl LocalReportCursor.advance next
    have mono := local_le_fold bs next
    obtain ⟨hp,hr,hd,hn,he,hu,hs,hw⟩ := room
    change t.packed < q.refs at hp
    change t.refs < q.descriptors at hr
    change t.descriptors < 2^w at hd
    change t.prior < 2^w at hn
    change t.external < 2^w at he
    change t.privateUse < 2^w at hu
    change t.supplement ≤ q.packed at hs
    change t.previousRows < 2^w at hw
    change next.packed ≤ t.packed ∧ next.refs ≤ t.refs ∧ next.descriptors ≤ t.descriptors ∧
      next.prior ≤ t.prior ∧ next.external ≤ t.external ∧ next.privateUse ≤ t.privateUse ∧
      next.supplement ≤ t.supplement ∧ next.previousRows ≤ t.previousRows at mono
    dsimp only [next,LocalReportCursor.advance,ReportCursor.afterBundle] at mono
    obtain ⟨arrived,site,raw,literal⟩ := sites b List.mem_cons_self
    simp only [List.flatMap_cons] at headers
    simp only [List.length_cons,Nat.mul_succ] at headerLive headerEnd
    have headLen : b.header.words.length=6 := rfl
    refine ⟨?_,?_⟩
    · refine ⟨?_,?_,site.body,site.descriptionRoom,width,site.values,by omega,by omega,
        .inl raw,?_,?_,by omega⟩
      · intro i
        rw [read _ (headerLive i.val (by have h : i.val<6 := i.isLt; omega))]
        exact headers.left i
      · intro j
        rw [read _ (literal j)]
        exact arrived j
      · refine ⟨site.marked,?_,?_,?_,?_,site.padding,site.translated,.inr ?_⟩
        all_goals simp only [BundleHeader.writer]
        all_goals unfold ReportBundle.useCount at mono
        all_goals omega
      · constructor
        all_goals try simp only [ReportBundle.frame,DiagonalTallyOperandArray.Frame.nrows,
          DiagonalTallyOperandArray.Frame.nrefs]
        all_goals unfold ReportBundle.useCount at mono
        all_goals omega
    · have headClear := clear.sublist (ss := b.writes l q) (fun _ h => List.mem_append_left _ h)
      apply ih next (p+6) (b.image l q m)
      · intro a ha
        rw [b.writes_image,headClear.read m ha,read a ha]
      · exact clear.sublist (fun _ h => List.mem_append_right _ h)
      · simpa only [headLen] using headers.right
      · intro i hi
        simpa only [Nat.add_assoc] using headerLive (6+i) (by omega)
      · intro s h
        obtain ⟨del,fit,addr,src⟩ := sites s (List.mem_cons_of_mem _ h)
        exact ⟨del,fit,by dsimp [next,LocalReportCursor.advance,ReportCursor.afterBundle]; omega,src⟩
      · omega
      · refine ⟨?_,?_,hd,hn,he,hu,?_,hw⟩
        · change t.packed < q.refs+b.useCount
          omega
        · change t.refs < q.descriptors+5*b.useCount
          omega
        · change t.supplement ≤ q.packed+1+3*b.positions.length
          omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyAllocatedInputsCell
section
/-! # Persistence of the true grouped headers and opaque sites across owned cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA Packing.BottomReports

/-- The per-cell read controls installed in the original frame-92 directory. -/
structure ReportLayout.ScannerControls (l : ReportLayout) (m : ℕ → ℕ) : Prop where
  supplement : m (l.control+12)=l.supplement
  stride : m (l.control+13)=l.supplementStride
  counters : m (l.control+14)=l.counters
  widths : m (l.control+7)=l.tailWidths

/-- Original grouped six-word rows and the literal one-copy private strings. -/
structure ReportCell.Received {l : ReportLayout} (c : ReportCell l) (w description : ℕ) (m : ℕ → ℕ) : Prop where
  headers : CellPacket.WordsAt m (l.bundleTable+6*c.first) (c.bundles.flatMap fun b => b.header.words)
  sites : ∀ b ∈ c.bundles, b.delivered l description m ∧ b.SiteRoom l w description

/-- Bounds on an individual global cell's actual private assignment and public arenas.
All these refer to the static input, before traversing any owned cell. -/
structure ReportCell.ScanRoom {l : ReportLayout} (c : ReportCell l) (w description packed : ℕ) : Prop where
  bundleEnd : l.bundleTable+6*(c.first+c.bundles.length)<2^w
  external : c.external+c.supplied+c.tailWidth<2^w
  privateWires : c.privateWires+c.supplied+c.tailWidth<2^w
  supplement : l.supplement+c.number*l.supplementStride+supplementWords c.bundles ≤ packed
  counterEnd : l.counters+2*c.number+1 < 2^w
  widthEnd : l.tailWidths+c.number < 2^w
  sites : ∀ b ∈ c.bundles, b.header.siteSlot+description ≤ packed

/-- Terminal cursors in the three global scratch streams. -/
structure CellScanRoom {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) (w : ℕ) : Prop where
  packed : (cs.foldl (fun a c => c.after a) q).packed < q.refs
  refs : (cs.foldl (fun a c => c.after a) q).refs < q.descriptors
  descriptors : (cs.foldl (fun a c => c.after a) q).descriptors < 2^w
  prior : (cs.foldl (fun a c => c.after a) q).prior < 2^w

private theorem private_fold (bs : List ReportBundle) (q : LocalReportCursor) :
    (bs.foldl LocalReportCursor.advance q).privateUse=q.privateUse+weightedCopies bs := by
  induction bs generalizing q with
  | nil => simp [weightedCopies]
  | cons b bs ih => simp [ih,LocalReportCursor.advance,weightedCopies,Nat.add_assoc]

private theorem rows_fold_le (bs : List ReportBundle) (q : LocalReportCursor) (h : q.previousRows ≤ q.supplement) :
    (bs.foldl LocalReportCursor.advance q).previousRows ≤ (bs.foldl LocalReportCursor.advance q).supplement := by
  induction bs generalizing q with
  | nil => exact h
  | cons b bs ih => exact ih (q.advance b) (by simp only [LocalReportCursor.advance]; omega)

/-- Every native scanner input at its actual chronological memory image is determined by
the original owned rows, grouped bundle headers, private receipts and address reservations. -/
theorem cellInputs_of_received {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    (w description p : ℕ) (original m : ℕ → ℕ) (live : ℕ → Prop)
    (read : ∀ a, live a → m a=original a) (clear : ReportReadsClear live (cellWrites cs q))
    (headers : CellPacket.WordsAt original p (cs.flatMap ReportCell.headerWords))
    (headerLive : ∀ i < 6*cs.length, live (p+i))
    (received : ∀ c ∈ cs, c.Received w description original)
    (sourceLive : ∀ c ∈ cs, (∀ i < 6*c.bundles.length, live (l.bundleTable+6*c.first+i)) ∧
      ∀ b ∈ c.bundles, ∀ j : Fin description, live (b.header.siteSlot+j.val))
    (controls : l.ScannerControls original) (ctlLive : ∀ j < 28, live (l.control+j))
    (controlEnd : l.control+27<2^w) (belowCounters : l.control+27<l.counters)
    (width : l.fieldWidth ≤ w) (coords : l.parameters+l.gadgets < 2^w)
    (headEnd : p+6*cs.length<2^w) (cellRoom : ∀ c ∈ cs, c.ScanRoom w description q.packed)
    (room : CellScanRoom cs q w) : cellInputs w description cs q p m := by
  induction cs generalizing q p m with
  | nil => trivial
  | cons c cs ih =>
    let e := cs.foldl (fun a c => c.after a) (c.after q)
    obtain ⟨ep,er,ed,en⟩ := room
    change e.packed < q.refs at ep
    change e.refs < q.descriptors at er
    change e.descriptors < 2^w at ed
    change e.prior < 2^w at en
    obtain ⟨dp,dr,dd⟩ := cell_after_fields c q
    obtain ⟨tep,ter,ted⟩ := cells_fold_fields cs (c.after q)
    have ten := cellOperands_count cs (c.after q)
    change e.packed=_ at tep
    change e.refs=_ at ter
    change e.descriptors=_ at ted
    change e.prior=_ at ten
    have cn : (c.after q).prior=q.prior+l.gadgets+weightedCopies c.bundles := by
      simp [c.after_prior,ReportCell.operands,bundleOperands_length,ReportCell.countFrame,Nat.add_assoc]
    have hlocal := c.global_end q
    have hpack := congrArg ReportCursor.packed hlocal
    have href := congrArg ReportCursor.refs hlocal
    have hdesc := congrArg ReportCursor.descriptors hlocal
    have hprior := congrArg ReportCursor.prior hlocal
    obtain ⟨_,_,_,hsupp⟩ := bundle_fold_fields c.bundles (c.localStart q)
    change (c.localEnd q).supplement=l.supplement+c.number*l.supplementStride+supplementWords c.bundles at hsupp
    have hprivate := private_fold c.bundles (c.localStart q)
    change (c.localEnd q).privateUse=c.privateWires+c.supplied+l.gadgets*l.countWidth+weightedCopies c.bundles at hprivate
    have hrows := rows_fold_le c.bundles (c.localStart q) (Nat.zero_le _)
    change (c.localEnd q).previousRows ≤ (c.localEnd q).supplement at hrows
    have ext := c.external_end q
    have tail : c.tailWidth=l.gadgets*l.countWidth+weightedCopies c.bundles := rfl
    have g := cellRoom c List.mem_cons_self
    obtain ⟨bh,ex,pr,sup,ce,we,raw⟩ := g
    obtain ⟨rows,sites⟩ := received c List.mem_cons_self
    obtain ⟨bhLive,rawLive⟩ := sourceLive c List.mem_cons_self
    simp only [List.flatMap_cons] at headers
    simp only [List.length_cons,Nat.mul_succ] at headEnd headerLive
    have hc := clear.sublist (ss := c.writes q) (fun _ h => List.mem_append_left _ h)
    have hprefix := hc.sublist (ss := operandWrites (c.countFrame q) .count ++
        bundleWrites l c.bundles (c.localStart q)) (fun _ h => List.mem_append_left _ h)
    have hcount := hprefix.sublist (ss := operandWrites (c.countFrame q) .count)
      (fun _ h => List.mem_append_left _ h)
    have countRead (a : ℕ) (ha : live a) : (c.countFrame q).image .count m a=original a := by
      rw [operandWrites_image,hcount.read _ ha,read a ha]
    have prefixRead (j : ℕ) (hj : j<28) : c.prefixImage q m (l.control+j)=original (l.control+j) := by
      rw [ReportCell.prefixImage,bundleWrites_image,operandWrites_image]
      rw [← show ∀ x y, applyWrites m (x ++ y)=applyWrites (applyWrites m x) y from
        fun x y => by simp [applyWrites,List.foldl_append]]
      rw [hprefix.read _ (ctlLive j hj),read _ (ctlLive j hj)]
    refine ⟨⟨?_,?_⟩,?_⟩
    · refine ⟨?_,?_,?_,?_,?_⟩
      · intro i
        rw [read _ (headerLive i.val (by have h : i.val<6 := i.isLt; omega))]
        exact headers.left i
      · unfold ReportCell.headerFits
        omega
      · rw [read _ (ctlLive 12 (by decide)),read _ (ctlLive 13 (by decide))]
        exact ⟨controls.supplement,controls.stride⟩
      · constructor
        all_goals try simp only [ReportCell.countFrame,DiagonalTallyOperandArray.Frame.nrefs,
          DiagonalTallyOperandArray.Frame.nrows,Nat.mul_zero,Nat.add_zero]
        all_goals omega
      · apply bundleInputs_of_received w l description c.bundles (c.localStart q) _ original _ live countRead
          (hprefix.sublist (fun _ h => List.mem_append_right _ h)) rows bhLive
          (fun b hb => ⟨(sites b hb).1,(sites b hb).2,raw b hb,rawLive b hb⟩) width coords (by omega)
        constructor
        · change (c.localEnd q).packed < q.refs+l.gadgets*l.countWidth
          omega
        · change (c.localEnd q).refs < q.descriptors+5*l.gadgets
          omega
        · change (c.localEnd q).descriptors < 2^w
          omega
        · change (c.localEnd q).prior < 2^w
          omega
        · change (c.localEnd q).external < 2^w
          omega
        · change (c.localEnd q).privateUse < 2^w
          omega
        · change (c.localEnd q).supplement ≤ q.packed
          omega
        · change (c.localEnd q).previousRows < 2^w
          omega
    · refine ⟨(prefixRead 14 (by decide)).trans controls.counters,(prefixRead 7 (by decide)).trans controls.widths,
        by omega,ce,we,by omega,by omega,by omega,by omega⟩
    · apply ih (c.after q) (p+6) (c.image q m)
      · intro a ha
        rw [c.writes_image,hc.read _ ha,read _ ha]
      · exact clear.sublist (fun _ h => List.mem_append_right _ h)
      · exact headers.right
      · intro i hi
        simpa only [Nat.add_assoc] using headerLive (6+i) (by omega)
      · exact fun d hd => received d (.tail _ hd)
      · exact fun d hd => sourceLive d (.tail _ hd)
      · omega
      · intro d hd
        obtain ⟨bh',ex',pr',su',ce',we',raw'⟩ := cellRoom d (.tail _ hd)
        exact ⟨bh',ex',pr',by omega,ce',we',fun b hb => (raw' b hb).trans (by omega)⟩
      · exact ⟨by change e.packed < (c.after q).refs; omega,by change e.refs < (c.after q).descriptors; omega,ed,en⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportDisjoint
section
/-! # Separation of chronological writes into the four bundle streams and cell banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open Packing.BottomReports

/-- Order of the four stream partitions over this range of original bundles. -/
def bundleOrdered (q e : LocalReportCursor) :=
  e.supplement ≤ q.packed ∧ e.packed ≤ q.refs ∧ e.refs ≤ q.descriptors

private theorem bundle_step_mono (q : LocalReportCursor) (b : ReportBundle) :
    q.supplement ≤ (q.advance b).supplement ∧ q.packed ≤ (q.advance b).packed ∧
      q.refs ≤ (q.advance b).refs ∧ q.descriptors ≤ (q.advance b).descriptors := by
  simp only [LocalReportCursor.advance,ReportCursor.afterBundle]
  omega

private theorem bundle_step_apart (l : ReportLayout) (q : LocalReportCursor) (b : ReportBundle)
    (h : bundleOrdered q (q.advance b)) : (b.writes l q).Pairwise ReportWrite.apart := by
  have len : ((b.rows q).flatMap CellSparse.Packet.record).length=9*b.positions.length+6 := by
    rw [ReportBundle.rows,List.flatMap_append,List.length_append,Writer.Frame.rows_words_length]
    simp [Writer.Frame.zeroRow,CellSparse.Packet.record,CellSparse.Packet.port]
  simp only [bundleOrdered,LocalReportCursor.advance,ReportCursor.afterBundle] at h
  simp only [ReportBundle.writes,operandWrites,List.cons_append,List.nil_append,List.pairwise_cons,
    List.mem_cons,List.not_mem_nil,or_false,List.Pairwise.nil,and_true,forall_eq_or_imp,
    forall_eq,false_implies,implies_true]
  simp only [ReportWrite.apart,ReportBundle.frame,DiagonalTallyOperandArray.Frame.nrows,
    DiagonalTallyOperandArray.Frame.nrefs,List.length_ofFn,TallySidecar.fields_length,len,ReportBundle.useCount] at *
  omega

/-- All bundle output blocks are pairwise disjoint once their actual four terminal
cursors fit before the next physical banks. -/
theorem bundleWrites_pairwise (l : ReportLayout) (bs : List ReportBundle) (q : LocalReportCursor)
    (h : bundleOrdered q (bs.foldl LocalReportCursor.advance q)) :
    (bundleWrites l bs q).Pairwise ReportWrite.apart := by
  induction bs generalizing q with
  | nil => simp [bundleWrites]
  | cons b bs ih =>
    simp only [List.foldl_cons,bundleOrdered] at h
    obtain ⟨p,r,d,a⟩ := bundle_fold_fields bs (q.advance b)
    have mono := bundle_step_mono q b
    rw [bundleWrites,List.pairwise_append]
    refine ⟨bundle_step_apart l q b (by unfold bundleOrdered; omega),
      ih (q.advance b) (by unfold bundleOrdered; omega),?_⟩
    intro s hs t ht
    have x := bundle_write_range b l q s hs
    have y := bundleWrites_range l bs (q.advance b) t ht
    unfold bundleRange ReportWrite.within at x y
    unfold ReportWrite.apart
    omega

/-- Every indexed bank used by this cell lies below the next shared partition. -/
def ReportCell.banksOrdered {l : ReportLayout} (c : ReportCell l) (packed : ℕ) :=
  c.external+c.supplied+c.tailWidth ≤ l.tailWidths ∧ l.tailWidths+c.number+1 ≤ l.supplement ∧
    l.supplement+c.number*l.supplementStride+supplementWords c.bundles ≤ l.counters ∧
    l.counters+2*c.number+2 ≤ packed

/-- The guess interval and supplemental reservation of two genuine distinct cells
are disjoint, along with their width and counter words. -/
def ReportCell.banksApart {l : ReportLayout} (c d : ReportCell l) :=
  (c.external+c.supplied+c.tailWidth ≤ d.external+d.supplied ∨
    d.external+d.supplied+d.tailWidth ≤ c.external+c.supplied) ∧
  (l.supplement+c.number*l.supplementStride+supplementWords c.bundles ≤ l.supplement+d.number*l.supplementStride ∨
    l.supplement+d.number*l.supplementStride+supplementWords d.bundles ≤ l.supplement+c.number*l.supplementStride) ∧
  c.number ≠ d.number

private theorem count_ranges {l : ReportLayout} (c : ReportCell l) (q : ReportCursor)
    (s : ReportWrite) (h : s∈operandWrites (c.countFrame q) .count) :
    s.within q.refs (c.localStart q).refs ∨ s.within q.descriptors (c.localStart q).descriptors := by
  simp only [operandWrites,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> simp [ReportWrite.within,ReportCell.localStart,ReportCursor.afterCounts,
    ReportCell.countFrame,DiagonalTallyOperandArray.Frame.nrows,DiagonalTallyOperandArray.Frame.nrefs]

private theorem final_ranges {l : ReportLayout} (c : ReportCell l) (q : LocalReportCursor)
    (s : ReportWrite) (h : s∈c.finalWrites q) :
    s.within (l.counters+2*c.number) (l.counters+2*c.number+2) ∨
    s.within (l.tailWidths+c.number) (l.tailWidths+c.number+1) ∨
    s.within (c.external+c.supplied) (c.external+c.supplied+c.tailWidth) := by
  simp only [ReportCell.finalWrites,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> simp [ReportWrite.within,c.bits_length]

private theorem one_cell_pairwise {l : ReportLayout} (c : ReportCell l) (q : ReportCursor)
    (bounds : c.banksOrdered q.packed)
    (separate : (c.after q).packed ≤ q.refs ∧ (c.after q).refs ≤ q.descriptors) :
    (c.writes q).Pairwise ReportWrite.apart := by
  obtain ⟨p,r,d⟩ := cell_after_fields c q
  have ⟨ep,er,ed,ea⟩ := bundle_fold_fields c.bundles (c.localStart q)
  change (c.localEnd q).supplement=(c.localStart q).supplement+supplementWords c.bundles at ea
  have hp : (c.localEnd q).packed=(c.after q).packed := congrArg ReportCursor.packed (c.global_end q)
  have hr : (c.localEnd q).refs=(c.after q).refs := congrArg ReportCursor.refs (c.global_end q)
  have hd : (c.localEnd q).descriptors=(c.after q).descriptors := congrArg ReportCursor.descriptors (c.global_end q)
  unfold ReportCell.banksOrdered at bounds
  have bp : (bundleWrites l c.bundles (c.localStart q)).Pairwise ReportWrite.apart :=
    bundleWrites_pairwise _ _ _ (by
      change bundleOrdered (c.localStart q) (c.localEnd q)
      simp only [bundleOrdered,hp,hr,ea,ReportCell.localStart,ReportCursor.afterCounts]
      omega)
  have cp : (operandWrites (c.countFrame q) .count).Pairwise ReportWrite.apart := by
    simp [operandWrites,ReportWrite.apart,ReportCell.countFrame,DiagonalTallyOperandArray.Frame.nrefs,
      DiagonalTallyOperandArray.Frame.nrows]
    omega
  have fp : (c.finalWrites (c.localEnd q)).Pairwise ReportWrite.apart := by
    simp [ReportCell.finalWrites,ReportWrite.apart,c.bits_length]
    omega
  simp only [ReportCell.writes,List.pairwise_append]
  refine ⟨⟨cp,bp,?_⟩,fp,?_⟩
  · intro s hs t ht
    have x := count_ranges c q s hs
    have y := bundleWrites_range l c.bundles (c.localStart q) t ht
    change bundleRange (c.localStart q) (c.localEnd q) t at y
    simp only [bundleRange,hp,hr,hd,ea,ReportCell.localStart,ReportCursor.afterCounts,ReportWrite.within] at x y
    unfold ReportWrite.apart
    omega
  · intro s hs t ht
    have y := final_ranges c (c.localEnd q) t ht
    unfold ReportWrite.within at y
    unfold ReportWrite.apart
    rcases List.mem_append.mp hs with h|h
    · have x := count_ranges c q s h
      simp only [ReportWrite.within,ReportCell.localStart,ReportCursor.afterCounts] at x
      omega
    · have x := bundleWrites_range l c.bundles (c.localStart q) s h
      change bundleRange (c.localStart q) (c.localEnd q) s at x
      simp only [bundleRange,hp,hr,hd,ea,ReportCell.localStart,ReportCursor.afterCounts,ReportWrite.within] at x
      omega

/-- The global streams advance monotonically across cells. The four cell-indexed
partitions can be visited in any order with distinct receiving-bank and cell ordinals. -/
theorem cellWrites_pairwise {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    (bank : ∀ c∈cs, c.banksOrdered q.packed) (distinct : cs.Pairwise ReportCell.banksApart)
    (ordered : let e := cs.foldl (fun a c => c.after a) q; e.packed ≤ q.refs ∧ e.refs ≤ q.descriptors) :
    (cellWrites cs q).Pairwise ReportWrite.apart := by
  induction cs generalizing q with
  | nil => simp [cellWrites]
  | cons c cs ih =>
    obtain ⟨bc,br⟩ := List.forall_mem_cons.mp bank
    obtain ⟨dc,dr⟩ := List.pairwise_cons.mp distinct
    dsimp only [List.foldl_cons] at ordered
    obtain ⟨p,r,d⟩ := cell_after_fields c q
    obtain ⟨ep,er,ed⟩ := cells_fold_fields cs (c.after q)
    rw [cellWrites,List.pairwise_append]
    refine ⟨one_cell_pairwise c q bc (by omega),ih (c.after q) (fun v hv => ?_) dr (by omega),?_⟩
    · have h := br v hv
      unfold ReportCell.banksOrdered at h ⊢
      omega
    · intro s hs t ht
      have x := cell_write_range c q s hs
      have y := cellWrites_range cs (c.after q) t ht
      unfold ReportCell.banksOrdered at bc
      unfold ReportWrite.apart
      rcases y with y|⟨v,hv,y⟩
      · simp only [cursorRange,cellRange,ReportWrite.within] at x y
        omega
      · have bv := br v hv
        have different := dc v hv
        simp only [ReportCell.banksOrdered,ReportCell.banksApart] at bv different
        simp only [cursorRange,cellRange,ReportWrite.within] at x y
        omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportResident
section
/-! # Every actual prepared cell operand can be consumed by the native materializer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyMaterialize DiagonalTallyOperandArray TallySidecar

private theorem bundle_residents {w : ℕ} (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor)
    (m : Memory w) (read : ∀ x∈b.writes l q,present m x)
    (flags : ∀ i : Fin b.useCount,(m (q.external+i.val)).val=(b.uses i).toNat) :
    residents m q.descriptors (List.ofFn (b.operand q.toReportCursor q.external)) := by
  let f := b.frame l q.toReportCursor q.external
  have arrays : f.ArraysAt .unary (readings m) :=
    arraysAt_of_present m f .unary (fun x hx => read x (List.mem_append_right _ hx))
  have src : present m ⟨q.packed,fields b.positions⟩ := read _ (List.mem_append_left _ List.mem_cons_self)
  apply residents_ofFn
  intro i
  have ⟨hp,hj⟩ := b.sourceWords q.toReportCursor m src i
  exact f.unary_resident m arrays i.val i.isLt _ _ _ hp hj (flags i)

private theorem uses_residents {w : ℕ} (bs : List ReportBundle) (l : ReportLayout)
    (q : LocalReportCursor) (m : Memory w) (read : ∀ x∈bundleWrites l bs q,present m x)
    (flags : useBitsAt (readings m) q.external bs) :
    residents m q.descriptors (bundleOperands bs q.toReportCursor q.external) := by
  induction bs generalizing q with
  | nil => trivial
  | cons b bs ih =>
    have fst := bundle_residents b l q m (fun x hx => read x (List.mem_append_left _ hx)) flags.1
    have snd := ih (q.advance b) (fun x hx => read x (List.mem_append_right _ hx)) flags.2
    apply residents_append _ _ _ _ fst
    simpa only [List.length_ofFn,LocalReportCursor.advance,ReportCursor.afterBundle] using snd

/-- The actual count and unary arrays are resident together in the later memory, with
the private macro's relative count wires relocated to absolute external addresses. -/
theorem ReportCell.residents {w : ℕ} {l : ReportLayout} (c : ReportCell l) (q : ReportCursor)
    (m : Memory w) (zero : (m l.zeroAddr).val=0) (read : ∀ x∈c.writes q,present m x) :
    DiagonalTallyCellReports.residents m q.descriptors (c.operands q) := by
  let f := c.countFrame q
  have countRead (s : ReportWrite) (hs : s∈operandWrites f .count) : present m s :=
    read s (List.mem_append_left _ (List.mem_append_left _ hs))
  have arrays := arraysAt_of_present m f .count countRead
  have raw : literalBitsAt (readings m) (c.external+c.supplied) c.bits :=
    read ⟨c.external+c.supplied,c.bits.map Bool.toNat⟩ (List.mem_append_right _ (by simp [ReportCell.finalWrites]))
  obtain ⟨digits,uses⟩ := c.readBits _ raw
  have fst := residents_ofFn m q.descriptors (fun g => f.countRow g (c.counts g))
    (fun g => f.count_resident m arrays zero g (c.counts g) (digits g))
  have snd := uses_residents c.bundles l (c.localStart q) m
    (fun x hx => read x (List.mem_append_left _ (List.mem_append_right _ hx))) uses
  apply residents_append _ _ _ _ fst
  simpa only [List.length_ofFn,localStart,ReportCursor.afterCounts,f,countFrame] using snd

private theorem fold_desc (bs : List ReportBundle) (q : ReportCursor) :
    (bs.foldl ReportCursor.afterBundle q).descriptors=q.descriptors+5*weightedCopies bs := by
  induction bs generalizing q with
  | nil => simp [weightedCopies]
  | cons b bs ih =>
    simp [List.foldl_cons,ih,ReportCursor.afterBundle,weightedCopies,Nat.mul_add,Nat.add_assoc]

/-- The next true physical descriptor position is the end of this cell's emitted list. -/
theorem ReportCell.after_descriptors {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :
    (c.after q).descriptors=q.descriptors+5*(c.operands q).length := by
  simp [after,fold_desc,operands,ReportCursor.afterCounts,bundleOperands_length,countFrame,Nat.mul_add,Nat.add_assoc]

/-- The entire actual owned-cell list has a consecutive sequence of resident descriptors. -/
theorem cellResidents {w : ℕ} {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    (m : Memory w) (zero : (m l.zeroAddr).val=0) (read : ∀ x∈cellWrites cs q,present m x) :
    residents m q.descriptors (cellOperands cs q) := by
  induction cs generalizing q with
  | nil => trivial
  | cons c cs ih =>
    apply residents_append
    · exact c.residents q m zero (fun x hx => read x (List.mem_append_left _ hx))
    · rw [← c.after_descriptors]
      exact ih (c.after q) (fun x hx => read x (List.mem_append_right _ hx))

/-- Direct physical precondition of the compiled materializer after the native report
preparation. Besides the original zero literal it uses only numerical address/word bounds
and separation of the concrete write intervals, rather than hypothesized operand contents. -/
theorem supplied_after_prepare {w : ℕ} {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    (m mt : Memory w) (limit : ℕ)
    (image : readings mt=Function.update (cellImages cs q (readings m)) (l.frame+35) (cellOperands cs q).length)
    (apart : (prepareWrites cs q).Pairwise ReportWrite.apart) (z : (m l.zeroAddr).val=0)
    (zeroRoom : ∀ t∈prepareWrites cs q, l.zeroAddr<t.address ∨ t.address+t.data.length ≤ l.zeroAddr)
    (room : q.descriptors+5*(cellOperands cs q).length ≤ limit)
    (bounds : ∀ o∈cellOperands cs q,o.before limit ∧ o.fits w) :
    supplied mt limit q.descriptors (cellOperands cs q) := by
  rw [prepareWrites_image] at image
  have zero : (mt l.zeroAddr).val=0 := by
    change readings mt l.zeroAddr=0
    rw [image,writes_outside _ _ _ zeroRoom]
    exact z
  apply supplied_of_residents _ _ _ _ (cellResidents cs q mt zero ?_) room bounds
  intro x hx
  unfold present
  rw [image]
  exact writes_readback _ _ apart _ (List.mem_append_left _ hx)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end
