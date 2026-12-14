-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.BorderVNP.DiagonalTallyRAMArena
import OAI.Fused.B0265
import OAI.Computability.BorderVNP.DiagonalTallyPacketLookup

-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyRAMEvaluation
section
/-! # The complete native tally evaluator on its physical allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyScatter
open DiagonalTallyMaterialize (Operand storeAll storeAll_before)
open private resident_congr from OAI.Fused.B0265

/-- Materialize the sparse records and initialize this team's local counter array. -/
def prepareTallies : Code := .seq DiagonalTallyMaterialize.materialize clear

/-- Compute the local increments, check the common row, aggregate and serialize every
parameter exponent and scalar multiplicity for the residue reader. -/
def evaluateTallies : Code := .seq prepareTallies complete

variable {w : ℕ}

/-- The initial data at the entry following the private cell and cube lookup calls.
Every condition concerns the input memory or natural sizes of the source records. -/
structure Arena.Source (a : Arena) (pub : Arg → Word w) (m : Memory w)
    (os : List Operand) (xs : List (List Bool)) (p : ℕ) : Prop where
  /-- Address space for this team's arena. -/
  fits : a.Fits w (pub 0).val
  /-- Scalar directory at entry. -/
  directory : a.frame.resident pub m
  /-- Output encoder directory at entry. -/
  bitsDirectory : serializeFrame pub m (a.bitFrame w) a.dim
  /-- First physical input descriptor, passed from cell and packet evaluation. -/
  inputPtr : (m ((pub 0).val+44)).val=p
  /-- Native inputs, including the actual returned values reached by the five-word descriptors. -/
  operands : DiagonalTallyMaterialize.supplied m a.fresh p os
  /-- Number of source operands. -/
  count : os.length=a.count
  /-- Every parameter and gadget ID belongs to this common coordinate bank. -/
  coords : ∀ o∈os,o.pair.1<a.dim
  /-- The sums of nonnegative local increments fit into a word. -/
  sums : ∀ j<a.dim,incrementAt a.frame.localBase (a.frame.localBase+j) (os.map Operand.pair)<2^w
  /-- The common prefix provides the actual raw bit words in memory. -/
  raw : DiagonalTallyBits.WordsAt m a.raw xs
  /-- Rectangular field count. -/
  number : xs.length=a.teams*a.dim
  /-- Fixed field width. -/
  lengths : ∀ x∈xs,x.length=a.width

/-- The natural increment at one true coordinate before the common claim is read. -/
def Arena.localRow (a : Arena) (os : List Operand) (c : ℕ) : ℕ :=
  incrementAt a.frame.localBase (a.frame.localBase+c) (os.map Operand.pair)

/-- Complete step bound with sparse input work and the explicit rectangular decode,
aggregation and serialization work. -/
def Arena.work (a : Arena) (w : ℕ) (os : List Operand) : ℕ :=
  DiagonalTallyMaterialize.setup.slots+21*os.length+8*(os.map fun o => o.digits.length).sum+1+
    (clearSetup.slots+4*a.dim+1)+costBound a.frame+serializeSetup.slots+10*(a.dim*w)+1

private theorem supplied_ptr_bound (m : Memory w) (limit p : ℕ) (os : List Operand)
    (h : DiagonalTallyMaterialize.supplied m limit p os) (pfit : p<2^w) (room : limit<2^w) :
    p+5*os.length < 2^w := by
  induction os generalizing p with
  | nil => simpa using pfit
  | cons o os ih =>
    obtain ⟨hp,_,_,_,tail⟩ := h
    have h := ih (p+5) tail (by omega)
    simp only [List.length_cons,Nat.mul_succ]; omega

private theorem Arena.prepare_runs (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (xs : List (List Bool)) (p : ℕ)
    (h : a.Source pub m os xs p) :
    ∃ es t, Runs pub mac prepareTallies s m es t (a.initialized m os) ∧
      traceCost es ≤ DiagonalTallyMaterialize.setup.slots+21*os.length+
        8*(os.map fun o => o.digits.length).sum+1+(clearSetup.slots+4*a.dim+1) := by
  have hf := h.fits.frameFit
  have hroom : a.fresh+2*a.count<2^w := hf.2.2.1
  have dir := h.fits.dir
  have hdir : (pub 0).val+44<2^w := by omega
  have hptr : p<2^w := h.inputPtr ▸ (m ((pub 0).val+44)).isLt
  have frame : DiagonalTallyMaterialize.frameAt pub m p a.fresh os.length :=
    ⟨h.inputPtr,h.directory.2.2.1,h.directory.2.2.2.1.trans h.count.symm⟩
  obtain ⟨x,t,rx,hx,_,_⟩ := DiagonalTallyMaterialize.materialize_runs pub mac s m os p a.fresh a.fresh
    frame h.operands le_rfl hdir (supplied_ptr_bound m _ _ os h.operands hptr (by omega)) (h.count ▸ hroom)
  have resident := resident_congr a.frame pub m (storeAll m a.fresh os) h.directory
    (fun j _ hj => storeAll_before m a.fresh j os (by omega))
  obtain ⟨y,u,ry,hy⟩ := clear_runs pub mac t (storeAll m a.fresh os) a.frame resident hf
  refine ⟨_,_,rx.seq ry,?_⟩
  rw [show traceCost (x++y) = traceCost x+traceCost y from VPVNP.RAMBuckets.cost_append ..]
  exact Nat.add_le_add hx hy

private theorem Arena.initialized_count (a : Arena) (m : Memory w) (os : List Operand) (c : ℕ) (hc : c<a.dim) :
    DiagonalTallyScatter.after a.frame.localBase (os.map Operand.pair) (a.initialized m os) (a.frame.localBase+c) =
      word w (a.localRow os c) := by
  simp [DiagonalTallyScatter.after,Arena.initialized,cleared,Arena.localRow,hc]

/-- Genuine execution from the source memory for every matching local row. Every output
bit is the corresponding low-to-high bit of the global sum read from the common prefix. -/
theorem evaluateTallies_runs (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (xs : List (List Bool)) (p : ℕ)
    (h : a.Source pub m os xs p)
    (matchRow : ∀ c<a.dim,word w (a.localRow os c)=claimWord a.frame xs a.team c) :
    ∃ es t m', Runs pub mac evaluateTallies s m es t m' ∧ traceCost es ≤ a.work w os ∧
      (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      ∀ c<a.dim, ∀ j<w, m' ((a.bitFrame w).dst+(c*w+j)) =
        word w (((∑ i : Fin a.teams,claimWord (w := w) a.frame xs i.val c).val.testBit j).toNat) := by
  obtain ⟨x,t,rx,hx⟩ := a.prepare_runs pub mac s m os xs p h
  have hi := a.input pub m os xs p h.fits h.directory h.operands h.count h.coords h.sums h.raw h.number h.lengths
  have hdir : (pub 0).val+43<2^w := by
    have hd := h.fits.dir
    have hroom : a.fresh+2*a.count<2^w := h.fits.frameFit.2.2.1
    omega
  obtain ⟨y,u,mu,ry,hy,_,bits⟩ := complete_runs pub mac t (a.initialized m os) a.frame (a.bitFrame w)
    (os.map Operand.pair) xs hi (fun c hc => (a.initialized_count m os c hc).trans (matchRow c hc))
    h.fits.bitFit hdir rfl (a.finalFrame pub m os xs h.fits h.bitsDirectory hi)
  have run := rx.seq ry
  refine ⟨_,_,_,run,?_,ordinary_run (show ordinary evaluateTallies = true by decide) run,bits⟩
  rw [show traceCost (x++y) = traceCost x+traceCost y from VPVNP.RAMBuckets.cost_append ..]
  change traceCost y ≤ costBound a.frame+serializeSetup.slots+10*(a.dim*w)+1 at hy
  unfold Arena.work; omega

/-- Conversely, every returning execution forces the numerical claim of this team. -/
theorem evaluateTallies_sound (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (xs : List (List Bool)) (p : ℕ)
    (h : a.Source pub m os xs p) {es t mt} (run : Runs pub mac evaluateTallies s m es t mt) :
    ∀ c<a.dim,word w (a.localRow os c)=claimWord a.frame xs a.team c := by
  obtain ⟨_,u,rx,_⟩ := a.prepare_runs pub mac s m os xs p h
  have hi := a.input pub m os xs p h.fits h.directory h.operands h.count h.coords h.sums h.raw h.number h.lengths
  cases run with
  | atom h _ _ => cases h
  | seq prep rest =>
    obtain ⟨_,rfl,rfl⟩ := rx.unique_of_deterministic (by decide) prep
    intro c hc
    exact (a.initialized_count m os c hc).symm.trans
      (complete_sound pub mac u (a.initialized m os) a.frame (os.map Operand.pair) xs hi rest c hc)

/-- When the actual natural rows are supplied in the common prefix, the physical
output bank carries the bits of their ordinary integer sums. This includes all carries
between little-endian digits and uses one instruction history for each fixed assignment. -/
theorem evaluateTallies_natural_runs (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (p : ℕ) (rows : Fin a.teams → Fin a.dim → ℕ)
    (h : a.Source pub m os (broadcast a.width rows) p) (rowFit : ∀ i c, rows i c<2^a.width)
    (localCounts : ∀ c, a.localRow os c.val = rows ⟨a.team,h.fits.team⟩ c)
    (sumFit : ∀ c, ∑ i, rows i c < 2^w) :
    ∃ es t m', Runs pub mac evaluateTallies s m es t m' ∧ traceCost es ≤ a.work w os ∧
      (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      ∀ c : Fin a.dim, ∀ j<w, m' ((a.bitFrame w).dst+(c.val*w+j)) =
        word w (((∑ i,rows i c).testBit j).toNat) := by
  have each (i : Fin a.teams) (c : Fin a.dim) :
      claimWord (w := w) a.frame (broadcast a.width rows) i.val c.val=word w (rows i c) := by
    exact (claimWord_fieldWord a.frame rfl _ i c).trans (fieldWord_broadcast rows rowFit i c)
  obtain ⟨es,t,mt,run,work,trace,bits⟩ := evaluateTallies_runs a pub mac s m os _ p h (fun c hc =>
    (congrArg (word w) (localCounts ⟨c,hc⟩)).trans (each ⟨a.team,h.fits.team⟩ ⟨c,hc⟩).symm)
  refine ⟨es,t,mt,run,work,trace,fun c j hj => ?_⟩
  exact (bits c.val c.isLt j hj).trans (congrArg (fun q : ℕ => word w (q.testBit j).toNat)
    (claimSum_val (w := w) a.frame _ c.val (fun i => rows i c) (fun i => each i c) (sumFit c)))

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyRAMAllocate
section
/-! # Installing count-dependent tally pointers by native word arithmetic -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

/-- The runtime count in slot 35 comes from the current operand schedule. All five
derived pointer and width fields are calculated and stored after that count is available. -/
def allocateTallies : Code := .block [
  readFrame 48 60 61 34,readFrame 49 60 61 35,readFrame 50 60 61 33,
  readFrame 51 60 61 38,readFrame 52 60 61 101,.constant 53 1,
  .binary .add 54 49 49,.binary .add 54 48 54,.binary .add 55 54 50,
  .binary .mul 56 51 50,.binary .add 56 55 56,.binary .add 56 56 50,
  .binary .add 57 56 50,.binary .add 57 57 53,
  writeFrame 54 60 61 32,writeFrame 55 60 61 37,writeFrame 56 60 61 41,
  writeFrame 57 60 61 42,writeFrame 52 60 61 43]

/-- Initial scalar words supplied by the earlier packet, cell, and broadcast phases. -/
def Arena.seed {w : ℕ} (a : Arena) (pub : Arg → Word w) (m : Memory w) (p : ℕ) : Prop :=
  let d := (pub 0).val
  (m (d+33)).val=a.dim ∧ (m (d+34)).val=a.fresh ∧ (m (d+35)).val=a.count ∧
    (m (d+36)).val=a.raw ∧ (m (d+38)).val=a.teams ∧ (m (d+39)).val=a.team ∧
    (m (d+40)).val=a.width ∧ (m (d+44)).val=p ∧ (m (d+101)).val=w

/-- The five shared-memory updates performed by the allocator. -/
def Arena.installed (a : Arena) (w d : ℕ) (m : ℕ → ℕ) : ℕ → ℕ :=
  let m₁ := Function.update m (d+32) a.frame.localBase
  let m₂ := Function.update m₁ (d+37) a.frame.claims
  let m₃ := Function.update m₂ (d+41) a.frame.totals
  let m₄ := Function.update m₃ (d+42) (a.bitFrame w).dst
  Function.update m₄ (d+43) w

/-- Every source outside the tally pointer slots survives installation. -/
theorem Arena.installed_outside (a : Arena) (w d : ℕ) (m : ℕ → ℕ) (q : ℕ)
    (hq : q≠d+32 ∧ q≠d+37 ∧ q≠d+41 ∧ q≠d+42 ∧ q≠d+43) :
    a.installed w d m q=m q := by
  simp [Arena.installed,Function.update_of_ne,hq]

variable {w : ℕ}

set_option maxRecDepth 6000 in
/-- Genuine fixed table execution writes the current count-dependent arena allocation,
including the final Fourier bit-buffer address and the actual machine word width. -/
theorem allocateTallies_runs (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (p : ℕ) (hseed : a.seed pub m p)
    (fit : a.Fits w (pub 0).val) (hdir : (pub 0).val+101<2^w) :
    ∃ es t m', Runs pub mac allocateTallies s m es t m' ∧ traceCost es ≤ allocateTallies.slots ∧
      readings m' = a.installed w (pub 0).val (readings m) ∧
      a.frame.resident pub m' ∧ serializeFrame pub m' (a.bitFrame w) a.dim ∧
      (m' ((pub 0).val+44)).val=p := by
  obtain ⟨hd,hfresh,he,hraw,hR,hi,hb,hp,hw⟩ := hseed
  let z := NatState.ofWords s m
  have room := fit.room
  simp only [Arena.bitFrame,Arena.frame] at room
  have hw' : w ≠ 0 := by rintro rfl; simp at hdir
  have safe : allocateTallies.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [allocateTallies,readFrame,writeFrame,Code.block,Code.fixedSafe,
      Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,Function.update,
      z,NatState.ofWords,readings,hd,hfresh,he,hR,hw']
    omega
  obtain ⟨es,t,mt,r,hc,eq⟩ := allocateTallies.runFixed pub mac s m safe
  have heq := congrArg NatState.mem eq
  have himage : readings mt = a.installed w (pub 0).val (readings m) := by
    simpa (config := {decide := true}) [Arena.installed,Arena.bitFrame,Arena.frame,
      allocateTallies,readFrame,writeFrame,Code.block,Code.fixedEval,Code.evalNat,addressOp,Function.update,
      NatState.ofWords,readings,hd,hfresh,he,hR,hw,two_mul] using heq
  have lookup (k : ℕ) : (mt ((pub 0).val+k)).val = a.installed w (pub 0).val (readings m) ((pub 0).val+k) :=
    congrFun himage _
  refine ⟨es,t,mt,r,hc,himage,?_,?_,?_⟩
  all_goals
    simp (config := {decide := true}) [Frame.resident,serializeFrame,lookup,Arena.installed,
      Arena.bitFrame,Arena.frame,Function.update,readings,hd,hfresh,he,hraw,hR,hi,hb,hp]

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyRAMAllocatedRun
section
/-! # The complete tally instruction path with its runtime allocator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyScatter
open DiagonalTallyMaterialize (Operand digitRefsAt supplied)

/-- Allocate from the delivered count, generate the records, clear the scratch bank,
verify the team's row and serialize the sums of the entire common table. -/
def allocateAndEvaluate : Code := .seq allocateTallies evaluateTallies

/-- Exact read footprint of the delivered sparse operand descriptors. -/
def operandReads (p : ℕ) (os : List Operand) (q : ℕ) : Prop :=
  match os with
  | [] => False
  | o::tail => (p≤q ∧ q<p+5) ∨ q=o.offsetAddr ∨ q=o.placeAddr ∨
    (o.digitsAddr≤q ∧ q<o.digitsAddr+o.digits.length) ∨ (∃ r∈o.digits,r.1=q) ∨ operandReads (p+5) tail q

/-- These are precisely the physical words updated by the allocator. -/
def outsidePointers (d q : ℕ) : Prop := q≠d+32 ∧ q≠d+37 ∧ q≠d+41 ∧ q≠d+42 ∧ q≠d+43

variable {w : ℕ}

private theorem refs_unchanged (m m' : Memory w) (p : ℕ) (ds : List (ℕ × Bool))
    (h : digitRefsAt m p ds) (he : ∀ q, (p≤q ∧ q<p+ds.length) ∨ (∃ r∈ds,r.1=q) → m' q=m q) :
    digitRefsAt m' p ds := by
  induction ds generalizing p with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨q,b⟩ := d
    refine ⟨(congrArg Fin.val (he p (.inl ⟨le_rfl,by simp⟩))).trans h.1,
      (congrArg Fin.val (he q (.inr ⟨(q,b),List.mem_cons_self,rfl⟩))).trans h.2.1,
      ih _ h.2.2 ?_⟩
    intro i hi
    rcases hi with hi | ⟨r,hr,rr⟩
    · apply he _ (.inl ⟨by omega,?_⟩); simp; omega
    · exact he _ (.inr ⟨r,.tail _ hr,rr⟩)

private theorem supplied_unchanged (m m' : Memory w) (p limit : ℕ) (os : List Operand)
    (hs : supplied m limit p os) (he : ∀ q, operandReads p os q → m' q=m q) :
    supplied m' limit p os := by
  induction os generalizing p with
  | nil => trivial
  | cons o os ih =>
    obtain ⟨hptr,before,⟨a,b,c,d,e,f,g,r⟩,fit,tail⟩ := hs
    have hq (j : ℕ) (hj : j<5) : (m' (p+j)).val=(m (p+j)).val :=
      congrArg Fin.val (he _ (.inl ⟨by omega,by omega⟩))
    have hOff := congrArg Fin.val (he _ (.inr (.inl rfl)))
    have hPlace := congrArg Fin.val (he _ (.inr (.inr (.inl rfl))))
    refine ⟨hptr,before,⟨?_,(hq 1 (by decide)).trans b,hOff.trans c,
      (hq 2 (by decide)).trans d,(hq 3 (by decide)).trans e,(hq 4 (by decide)).trans f,hPlace.trans g,
      refs_unchanged m m' o.digitsAddr o.digits r ?_⟩,fit,ih (p+5) tail ?_⟩
    · simpa using (hq 0 (by decide)).trans a
    · intro q h
      apply he _ (.inr (.inr (.inr ?_)))
      exact h.elim Or.inl (fun z => .inr (.inl z))
    · intro q h
      exact he _ (.inr (.inr (.inr (.inr (.inr h)))))

/-- Recover the full source-frame condition from the original memory after the allocator
writes its five pointer slots. The operand and raw-broadcast conditions require only the
physical words actually reached by the later probes. -/
theorem Arena.source_after_allocation (a : Arena) (pub : Arg → Word w) (m mt : Memory w)
    (os : List Operand) (xs : List (List Bool)) (p : ℕ) (fit : a.Fits w (pub 0).val)
    (image : readings mt=a.installed w (pub 0).val (readings m))
    (dir : a.frame.resident pub mt) (outFrame : serializeFrame pub mt (a.bitFrame w) a.dim)
    (ptr : (mt ((pub 0).val+44)).val=p) (ops : supplied m a.fresh p os)
    (opSep : ∀ q, operandReads p os q → outsidePointers (pub 0).val q)
    (rawSep : ∀ q, a.raw≤q → q<a.raw+(a.teams*a.dim)*a.width → outsidePointers (pub 0).val q)
    (count : os.length=a.count) (coords : ∀ o∈os,o.pair.1<a.dim)
    (sums : ∀ c<a.dim,a.localRow os c<2^w)
    (raw : DiagonalTallyBits.WordsAt m a.raw xs) (num : xs.length=a.teams*a.dim)
    (lengths : ∀ b∈xs,b.length=a.width) :
    a.Source pub mt os xs p := by
  have keep (q : ℕ) (h : outsidePointers (pub 0).val q) : mt q=m q := by
    apply Fin.ext
    change readings mt q = readings m q
    rw [image,a.installed_outside _ _ _ _ h]
  refine ⟨fit,dir,outFrame,ptr,supplied_unchanged m mt p a.fresh os ops (fun q hq => keep q (opSep q hq)),
    count,coords,sums,?_,num,lengths⟩
  apply DiagonalTallyBits.words_congr m mt a.raw a.width xs raw lengths
  intro q hq hi
  rw [num] at hi
  exact keep q (rawSep q hq hi)

/-- A single fixed instruction table computes the natural global sums directly from
the actual pre-allocation state and the canonical common bit prefix. -/
theorem allocateAndEvaluate_natural_runs (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (p : ℕ) (rows : Fin a.teams → Fin a.dim → ℕ)
    (seed : a.seed pub m p) (fit : a.Fits w (pub 0).val) (hdir : (pub 0).val+101 < 2^w)
    (ops : supplied m a.fresh p os) (opSep : ∀ q, operandReads p os q → outsidePointers (pub 0).val q)
    (rawSep : ∀ q, a.raw≤q → q<a.raw+(a.teams*a.dim)*a.width → outsidePointers (pub 0).val q)
    (count : os.length=a.count) (coords : ∀ o∈os,o.pair.1<a.dim)
    (bits : DiagonalTallyBits.WordsAt m a.raw (broadcast a.width rows))
    (localCounts : ∀ c, a.localRow os c.val=rows ⟨a.team,fit.team⟩ c)
    (rowFit : ∀ i c,rows i c<2^a.width) (sumFit : ∀ c, ∑ i, rows i c<2^w) :
    ∃ es t m', Runs pub mac allocateAndEvaluate s m es t m' ∧
      traceCost es ≤ allocateTallies.slots+a.work w os ∧
      (∀ e∈es,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      ∀ c : Fin a.dim, ∀ j<w, m' ((a.bitFrame w).dst+(c.val*w+j)) =
        word w (((∑ i,rows i c).testBit j).toNat) := by
  obtain ⟨x,t,mt,rx,hx,image,dir,output,ptr⟩ := allocateTallies_runs a pub mac s m p seed fit hdir
  have source := a.source_after_allocation pub m mt os (broadcast a.width rows) p fit image dir output ptr
    ops opSep rawSep count coords (fun j hj => by
      have he := localCounts ⟨j,hj⟩
      exact he ▸ (rowFit ⟨a.team,fit.team⟩ ⟨j,hj⟩).trans_le (Nat.pow_le_pow_right (by decide) fit.width))
    bits (by simp [broadcast]) (by
      intro b hb
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
      exact length_wordBits _)
  obtain ⟨y,u,mu,ry,hy,_,out⟩ := evaluateTallies_natural_runs a pub mac t mt os p rows source rowFit localCounts sumFit
  have run := rx.seq ry
  refine ⟨_,u,mu,run,?_,ordinary_run (show ordinary allocateAndEvaluate = true by decide) run,out⟩
  rw [show traceCost (x++y)=traceCost x+traceCost y from VPVNP.RAMBuckets.cost_append ..]
  exact Nat.add_le_add hx hy

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyPacketBank
section
/-! # Addressing the actual selector, antipodal ends and directed cube edges

Every packet has a fixed slot for its selector, a rectangle for the two kinds of
demand endpoints, and a rectangle for directed edges. Unused slots in the latter
are skipped by the lookup. Their contents are immaterial to the result.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Tally

open VPVNP.MotifBase VPVNP.RAMSerialization

/-- Little-endian integer code of a cube corner's binary coordinate tuple. -/
def vertexOrder (a : ℕ) : Vertex a ≃ Fin (Fintype.card (Vertex a)) :=
  (finFunctionFinEquiv : (Fin a → Fin 2) ≃ Fin (2^a)).trans (finCongr (by simp [Vertex]))

/-- Consecutive directed edges at one corner, ordered by their direction. -/
def edgeOrder (a : ℕ) : Edge a ≃ Fin (Fintype.card (Edge a)) :=
  ((vertexOrder a).prodCongr (Equiv.refl _)).trans
    (finProdFinEquiv.trans (finCongr (by simp [Edge])))

/-- Consecutive source and destination endpoint slots at each antipodal pair. -/
def endOrder (n : ℕ) : Ends n ≃ Fin (Fintype.card (Ends n)) :=
  ((vertexOrder n).prodCongr finTwoEquiv.symm).trans
    (finProdFinEquiv.trans (finCongr (by simp [Ends])))

/-- Copy number followed by the radix edge code of the ordered sequence in the selector. -/
def selectorOrder (n K h : ℕ) : Selector n K h ≃ Fin (Fintype.card (Selector n K h)) :=
  let tuple := (Equiv.piCongrRight fun _ : Fin h => edgeOrder (n+1)).trans finFunctionFinEquiv
  ((Equiv.refl (Fin K)).prodCongr tuple).trans
    (finProdFinEquiv.trans (finCongr (by simp [Selector])))

theorem edgeOrder_val (a : ℕ) (e : Edge a) :
    (edgeOrder a e).val = e.2.val+a*(vertexOrder a e.1).val := rfl

theorem endOrder_val (n : ℕ) (e : Ends n) :
    (endOrder n e).val = e.2.toNat+2*(vertexOrder n e.1).val := by
  cases e with
  | mk v b => cases b <;> rfl

variable {n b h K s D : ℕ}

/-- Per-edge public reservation for every possible selected term. -/
theorem supplyWidth_le (u : Selector n K h) (e : Edge (n+1)) (s : ℕ) :
    payload (onEdge s) u.2 e ≤ h*s := by
  unfold payload
  calc
    _ ≤ ∑ _ : Fin h, s := Finset.sum_le_sum fun _ _ => by unfold onEdge; split <;> omega
    _ = _ := by simp

/-- Width of the single physical selector field. -/
def selectorWidth (n K h : ℕ) : ℕ := Nat.clog 2 (Fintype.card (Selector n K h))

/-- Relative word address of one bit in a local demand endpoint. -/
def demandOffset (n b h K : ℕ) (e : Ends n) (j : Fin (h*b)) : ℕ :=
  selectorWidth n K h+(endOrder n e).val*(h*b)+j.val

/-- First supply word after the entire demand rectangle. -/
def supplyBase (n b h K : ℕ) : ℕ := selectorWidth n K h+Fintype.card (Ends n)*(h*b)

/-- Relative word address of one actual supply digit. The reservation uses the
uniform bound, so another term's narrower edge does not change this base. -/
def supplyOffset (n b h K s : ℕ) (e : Edge (n+1)) (j : ℕ) : ℕ :=
  supplyBase n b h K+(edgeOrder (n+1) e).val*(h*s)+j

/-- Total fixed reservation for one whole packet's publicly addressable bits. -/
def bankWidth (n b h K s : ℕ) : ℕ := supplyBase n b h K+Fintype.card (Edge (n+1))*(h*s)

private theorem rectangle_lt {m k : ℕ} (i : Fin m) {j : ℕ} (hj : j < k) :
    i.val*k+j < m*k := by
  have ht := Nat.mul_le_mul_right k (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at ht
  omega

/-- Endpoint words occupy the half-open interval between selector and supplies. -/
theorem demandOffset_range (e : Ends n) (j : Fin (h*b)) :
    selectorWidth n K h ≤ demandOffset n b h K e j ∧ demandOffset n b h K e j < supplyBase n b h K := by
  have hi := rectangle_lt (endOrder n e) j.isLt
  unfold demandOffset supplyBase; omega

/-- Every true supply edge bit lies inside the reserved packet region. -/
theorem supplyOffset_range (u : Selector n K h) (e : Edge (n+1)) (j : Fin (payload (onEdge s) u.2 e)) :
    supplyBase n b h K ≤ supplyOffset n b h K s e j.val ∧
      supplyOffset n b h K s e j.val < bankWidth n b h K s := by
  have hi := rectangle_lt (edgeOrder (n+1) e) (j.isLt.trans_le (supplyWidth_le u e s))
  unfold supplyOffset bankWidth; omega

private theorem rect_inj {m k : ℕ} {i i' : Fin m} {j j' : ℕ} (hj : j < k) (hj' : j' < k)
    (he : i.val*k+j = i'.val*k+j') : i = i' ∧ j = j' := by
  have h := congrArg (· % k) he
  simp [Nat.add_mod,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hj'] at h
  exact ⟨Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt hj) (Nat.add_right_cancel (h ▸ he))),h⟩

/-- The physical endpoint ordinal is recoverable uniquely from its bit address. -/
theorem demandOffset_injective {e e' : Ends n} {j j' : Fin (h*b)}
    (he : demandOffset n b h K e j = demandOffset n b h K e' j') : e = e' ∧ j = j' := by
  unfold demandOffset at he
  have hx : (endOrder n e).val*(h*b)+j.val = (endOrder n e').val*(h*b)+j'.val := by omega
  obtain ⟨a,z⟩ := rect_inj j.isLt j'.isLt hx
  exact ⟨(endOrder n).injective a, Fin.ext z⟩

/-- The shared supply edge and its digit are recoverable from the reserved address. -/
theorem supplyOffset_injective {e e' : Edge (n+1)} {j j' : ℕ} (hj : j<h*s) (hj' : j'<h*s)
    (he : supplyOffset n b h K s e j = supplyOffset n b h K s e' j') : e=e' ∧ j=j' := by
  unfold supplyOffset at he
  have hx : (edgeOrder (n+1) e).val*(h*s)+j = (edgeOrder (n+1) e').val*(h*s)+j' := by omega
  obtain ⟨a,z⟩ := rect_inj hj hj' hx
  exact ⟨(edgeOrder _).injective a,z⟩

/-- A relative packet address for each row digit. Incident half-edges at the two
vertices of a supply read the same edge-bit location. -/
def rowOffset (u : Selector n K h) (v : Vertex (n+1)) (k : RowBit u v b s) : ℕ :=
  match k with
  | .inl (.inl ⟨e,j⟩) => demandOffset n b h K (e.val,false) j
  | .inl (.inr ⟨e,j⟩) => demandOffset n b h K (e.val,true) j
  | .inr (.inl ⟨e,j⟩) => supplyOffset n b h K s e.val j.val
  | .inr (.inr ⟨e,j⟩) => supplyOffset n b h K s e.val j.val

/-- All locally referenced row digits belong to the packet. -/
theorem rowOffset_lt (u : Selector n K h) (v : Vertex (n+1)) (k : RowBit u v b s) :
    rowOffset u v k < bankWidth n b h K s := by
  cases k with
  | inl x =>
    cases x with
    | inl x | inr x =>
      exact (demandOffset_range ..).2.trans_le (Nat.le_add_right _ _)
  | inr x =>
    cases x with
    | inl x | inr x => exact (supplyOffset_range u _ _).2

end Cube.Tally

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyPacketRecipe
section
/-! # Fixed per-selector and per-vertex packet address recipes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Tally

open VPVNP.BurstRAM VPVNP.RAMSerialization VPVNP.MotifBase
open DiagonalResidueRAM DiagonalTallyGather

/-- One source for a lookup digit, given before the packet placement is known. -/
inductive Reference
  | literal (b : Bool)
  | packet (offset : ℕ)
  deriving DecidableEq

/-- A literal uses one of the two shared constant words. A packet offset is relative to
the actual packet bank selected by the current team's ownership record. -/
def Reference.address (base zeroAddr oneAddr : ℕ) : Reference → ℕ
  | .literal false => zeroAddr
  | .literal true => oneAddr
  | .packet k => base+k

/-- Compact native encoding in one public word. -/
def Reference.code : Reference → ℕ
  | .literal b => b.toNat
  | .packet k => k+2

variable {n b h K s D w : ℕ}

/-- The fixed numeric argument length of every lookup for this identity. -/
noncomputable def argumentWidth (n b h K s : ℕ) : ℕ :=
  selectorWidth n K h+Nat.clog 2 (Fintype.card (Vertex (n+1)))+maximumWidth n b h K s

/-- Static relative addresses, padding and vertex digits for one finite lookup template. -/
noncomputable def recipe (u : Selector n K h) (v : Vertex (n+1)) (b s : ℕ) : List Reference :=
  (List.ofFn fun j : Fin (selectorWidth n K h) => Reference.packet j.val).reverse ++
  (prefixDigits (vertexOrder _) v).map Reference.literal ++
  List.replicate (maximumWidth n b h K s-rowWidth u v b s) (.literal false) ++
  (List.ofFn fun k => Reference.packet (rowOffset u v ((bitOrder u v b s).symm k))).reverse

theorem recipe_length (u : Selector n K h) (v : Vertex (n+1)) (b s : ℕ) :
    (recipe u v b s).length = argumentWidth n b h K s := by
  have h := rowWidth_le u v b s
  simp [recipe,argumentWidth,prefixDigits]; omega

/-- Field values actually resident at the indicated physical packet base. Every
selector word has the finite radix encoding, and the reads of all supply endpoints
agree because they use the shared address for the edge. -/
structure BankAt (m : Memory w) (base : ℕ) (u : Selector n K h)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) : Prop where
  /-- The common packet selector in the fixed prefix. -/
  selector : ∀ j : Fin (selectorWidth n K h), (m (base+j.val)).val =
    ((VPVNP.RAMSerialization.wordBits _ ⟨(selectorOrder n K h u).val,
      (selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩) j).toNat
  /-- Both demand endpoint banks. -/
  demand : ∀ e j, (m (base+demandOffset n b h K e j)).val = (x e j).toNat
  /-- One supply word per directed edge. -/
  supply : ∀ e j, (m (base+supplyOffset n b h K s e j.val)).val = (z e j).toNat

/-- Local condition on the words a single owned cube vertex can actually read. Remote
ends and nonincident supply cables may occupy no initialized words on this team. -/
structure VertexAt (m : Memory w) (base : ℕ) (u : Selector n K h) (v : Vertex (n+1))
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) : Prop where
  /-- The common selector is available at the owner. -/
  selector : ∀ j : Fin (selectorWidth n K h), (m (base+j.val)).val =
    ((VPVNP.RAMSerialization.wordBits _ ⟨(selectorOrder n K h u).val,
      (selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩) j).toNat
  /-- The attached demand ends are local to the vertex. -/
  demand : ∀ e : Ends n, (if e.2 then stop e.1 else start e.1) = v → ∀ j,
    (m (base+demandOffset n b h K e j)).val = (x e j).toNat
  /-- Incident supply bits come either from the same group or the shared cut. -/
  supply : ∀ e : Edge (n+1), e.1=v ∨ head e=v → ∀ j,
    (m (base+supplyOffset n b h K s e j.val)).val = (z e j).toNat

/-- A complete physical packet bank induces every one of its local views. -/
theorem BankAt.atVertex {m : Memory w} {base : ℕ} {u : Selector n K h}
    {x : Ends n → Fin (h*b) → Bool} {z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool}
    (h : BankAt m base u x z) (v : Vertex (n+1)) : VertexAt m base u v x z :=
  ⟨h.selector,fun e _ => h.demand e,fun e _ => h.supply e⟩

/-- Concrete arguments to the table at a vertex of this physical packet. -/
def packetEntry (D b s : ℕ) (u : Selector n K h) (v : Vertex (n+1))
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    TableEntry n b h K s := ⟨u,v,packetRow D b s u v (fun i => z i.val) (fun i => x i.val)⟩

/-- Native reference words read exactly the bits of the actual packet table position. -/
theorem recipe_reads_at (m : Memory w) (base zeroAddr oneAddr : ℕ) (u : Selector n K h)
    (v : Vertex (n+1)) (x : Ends n → Fin (h*b) → Bool)
    (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool)
    (hb : VertexAt m base u v x z) (hzero : (m zeroAddr).val = 0) (hone : (m oneAddr).val = 1) :
    ((recipe u v b s).map fun r => (m (r.address base zeroAddr oneAddr)).val) =
      (lookupDigits (selectorOrder n K h) (vertexOrder _) (packetEntry D b s u v x z)).map Bool.toNat := by
  have lit (b : Bool) : (m ((Reference.literal b).address base zeroAddr oneAddr)).val = b.toNat := by
    cases b <;> assumption
  have selectorEq :
      (List.ofFn fun j : Fin (selectorWidth n K h) => (m (base+j.val)).val) =
        List.ofFn (fun j : Fin (selectorWidth n K h) => ((VPVNP.RAMSerialization.wordBits _
          ⟨(selectorOrder n K h u).val,(selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩) j).toNat) :=
    congrArg List.ofFn (funext hb.selector)
  have rowEq (k : RowBit u v b s) :
      (m (base+rowOffset u v k)).val = (rowBits u v b s (packetEntry D b s u v x z).2.2 k).toNat := by
    change _ = (rowBits u v b s (packetRow D b s u v (fun i => z i.val) (fun i => x i.val)) k).toNat
    rw [packetRow_bits (D := D) (s := s) (b := b) u v (fun i => z i.val) (fun i => x i.val) k]
    cases k with
    | inl j =>
      cases j with
      | inl j => exact hb.demand (j.1.val,false) j.1.property j.2
      | inr j => exact hb.demand (j.1.val,true) j.1.property j.2
    | inr j =>
      cases j with
      | inl j => exact hb.supply _ (.inl j.1.property) j.2
      | inr j => exact hb.supply _ (.inr j.1.property) j.2
  have atPacket (i : ℕ) : (Reference.packet i).address base zeroAddr oneAddr = base+i := rfl
  simp only [recipe,lookupDigits,packetEntry,List.map_append,List.map_reverse,List.map_ofFn,
    Function.comp_def,atPacket,List.map_replicate,lit,prefixDigits,
    VPVNP.BurstRAM.wordBits,physicalDigits,selectorEq]
  simp only [rowEq,packetEntry]
  rfl

/-- A complete bank also realizes every vertex's recipe. -/
theorem recipe_reads (m : Memory w) (base zeroAddr oneAddr : ℕ) (u : Selector n K h)
    (v : Vertex (n+1)) (x : Ends n → Fin (h*b) → Bool)
    (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool)
    (hb : BankAt m base u x z) (hzero : (m zeroAddr).val = 0) (hone : (m oneAddr).val = 1) :
    ((recipe u v b s).map fun r => (m (r.address base zeroAddr oneAddr)).val) =
      (lookupDigits (selectorOrder n K h) (vertexOrder _) (packetEntry D b s u v x z)).map Bool.toNat :=
  recipe_reads_at m base zeroAddr oneAddr u v x z (hb.atVertex v) hzero hone

/-- Fixed size of the row-ID directory: no lookup index exceeds this many slots. -/
theorem lookupIndex_lt (e : TableEntry n b h K s) :
    lookupIndex (selectorOrder n K h) (vertexOrder _) e < 2^argumentWidth n b h K s := by
  rw [← lookupDigits_index]
  let bs := lookupDigits (selectorOrder n K h) (vertexOrder _) e
  have hv := VPVNP.TapeWord.value_lt bs.reverse
  have hr := readDigits_reverse bs.reverse
  simp only [List.reverse_reverse,List.length_reverse] at hv hr
  have len : bs.length = argumentWidth n b h K s := by
    have h := rowWidth_le e.1 e.2.1 b s
    simp [bs,lookupDigits,prefixDigits,physicalDigits,argumentWidth,selectorWidth]; omega
  rw [← hr,len] at hv
  exact hv

end Cube.Tally

end BorderVNP
end Computability
end OAI
end
