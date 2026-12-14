-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0222

-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedPrepare
section
/-! # Preparing and classifying a physical row candidate

These fixed native fragments return stable packet or endpoint addresses together
with the mathematical validity bit for the local counter. The row loop can
branch directly on register 40 and hand the prepared addresses to its callback.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM Cube Cube.Physical.Owned

/-- Decode the row counter, compute its global packet address, and test its
other-coordinate symbol digits. -/
def packetCandidate (n : ℕ) : Code := .seq preparePacket (packetFilter n)

/-- Prepare both endpoint addresses and test whether the pair is a singleton. -/
def singleCandidate (n : ℕ) : Code := .seq prepareSingle (singleFilter n)

/-- Exact opcode count for a complete packet candidate. -/
theorem packetCandidate_slots (n : ℕ) : (packetCandidate n).slots = 6*n+19 := by
  change 18+(packetFilter n).slots = _
  rw [packetFilter_slots]
  omega

/-- Exact opcode count for a complete singleton candidate. -/
theorem singleCandidate_slots (n : ℕ) : (singleCandidate n).slots = 6*n+17 := by
  change 14+(singleFilter n).slots = _
  rw [singleFilter_slots]
  omega

/-- Packet preparation and classification have a unique native execution. -/
theorem packetCandidate_deterministic (n : ℕ) : (packetCandidate n).deterministic = true := by
  change (true && (packetFilter n).deterministic) = true
  simp [packetFilter_deterministic]

/-- Singleton preparation and classification have a unique native execution. -/
theorem singleCandidate_deterministic (n : ℕ) : (singleCandidate n).deterministic = true := by
  change (true && (singleFilter n).deterministic) = true
  simp [singleFilter_deterministic]

/-- Both halves of the packet fragment reserve the low registers for the row loop. -/
theorem packetCandidate_protects (n : ℕ) : (packetCandidate n).protects 24 = true := by
  change (true && (packetFilter n).protects 24) = true
  simp [packetFilter_protects n (by decide : 24 ≤ 29)]

/-- Both halves of the singleton fragment reserve the low registers for the row loop. -/
theorem singleCandidate_protects (n : ℕ) : (singleCandidate n).protects 24 = true := by
  change (true && (singleFilter n).protects 24) = true
  simp [singleFilter_protects n (by decide : 24 ≤ 29)]

/-- The native packet fragment returns the actual validity bit, packet-bank
address, orientation, and stable numeric index. On a passing candidate,
`trialPacketIndex_eq` identifies this index with that of the physical packet. -/
theorem packetCandidate_run {n d blocks w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (i : Fin (n+1)) (pair : Symbols d)
    (t : Fin (packetTrials n d blocks)) {stride base : ℕ}
    (r0 : readings r 0 = 0) (r1 : readings r 1 = 1) (r2 : readings r 2 = 2)
    (r10 : readings r 10 = d) (r11 : readings r 11 = d*d)
    (r12 : readings r 12 = (d*d)^i.val) (r13 : readings r 13 = blocks)
    (r14 : readings r 14 = pair.val.1.val) (r15 : readings r 15 = pair.val.2.val)
    (r16 : readings r 16 = stride) (r17 : readings r 17 = base) (r18 : readings r 18 = t.val)
    (hs : 0 < stride)
    (bound : base + trialPacketIndex d ((d*d)^i.val) blocks pair.val.1.val pair.val.2.val t.val * stride < 2^w) :
    BoundedRun pub macros (packetCandidate n) r m (6*n+19) (fun z =>
      let k := trialPacketIndex d ((d*d)^i.val) blocks pair.val.1.val pair.val.2.val t.val
      z.reg 24 = base + k*stride ∧ z.reg 25 = t.val/blocks%2 ∧ z.reg 26 = k ∧
      z.reg 40 = (if packetTrialValid t then 1 else 0) ∧
      (∀ j : Reg, j.val < 24 → z.reg j = readings r j) ∧ z.mem = readings m) := by
  have hd : 0 < d := Nat.zero_lt_of_lt pair.val.1.isLt
  have hb : 0 < blocks := by
    by_contra! h
    have hz : blocks = 0 := by omega
    have ht := t.isLt
    simp [packetTrials,hz] at ht
  have prep := preparePacket_run pub macros r m r2 r10 r11 r12 r13 r14 r15 r16 r17 r18
    (pow_pos (Nat.mul_pos hd hd) _) hb hs bound
  unfold packetCandidate
  rw [show 6*n+19 = 18+(6*n+1) by omega]
  apply prep.seq
  rintro u mu ⟨h24,h25,h26,h29,keep,hm⟩
  have run := packetFilter_run pub macros u mu n ((keep 0 (by decide)).trans r0)
    ((keep 1 (by decide)).trans r1) ((keep 10 (by decide)).trans r10)
    ((keep 11 (by decide)).trans r11) h29 hd
  apply run.mono le_rfl
  rintro z ⟨h40,stable,mem⟩
  refine ⟨(stable 24 (by decide)).trans h24, (stable 25 (by decide)).trans h25,
    (stable 26 (by decide)).trans h26, ?_,fun j hj => (stable j (by omega)).trans (keep j hj),mem.trans hm⟩
  simpa only [strictDigits_iff_trial t] using h40

/-- The singleton fragment returns the true whole endpoint label codes and
the exact validity bit for the ordered row. It preserves the low loop registers
and all shared memory, on accepted and rejected candidates alike. -/
theorem singleCandidate_run {n d w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (i : Fin (n+1)) (a b : Fin d)
    (t : Fin (singlePairTrials n d))
    (r0 : readings r 0 = 0) (r1 : readings r 1 = 1) (r10 : readings r 10 = d)
    (r11 : readings r 11 = d^n) (r12 : readings r 12 = d^i.val)
    (r14 : readings r 14 = a.val) (r15 : readings r 15 = b.val) (r18 : readings r 18 = t.val)
    (srcFit : (finFunctionFinEquiv (singleOrderedPairs i a b t).val.1).val < 2^w)
    (dstFit : (finFunctionFinEquiv (singleOrderedPairs i a b t).val.2).val < 2^w) :
    BoundedRun pub macros (singleCandidate n) r m (6*n+17) (fun z =>
      let p := (singleOrderedPairs i a b t).val
      z.reg 24 = (finFunctionFinEquiv p.1).val ∧ z.reg 25 = (finFunctionFinEquiv p.2).val ∧
      z.reg 40 = (if singleTrialValid i a b t then 1 else 0) ∧
      (∀ j : Reg, j.val < 24 → z.reg j = readings r j) ∧ z.mem = readings m) := by
  have hd : 0 < d := Nat.zero_lt_of_lt a.isLt
  obtain ⟨src,dst⟩ := singleEndpointCodes i a b t
  have prep := prepareSingle_run pub macros r m r10 r11 r12 r14 r15 r18 (pow_pos hd _) (pow_pos hd _)
    (src ▸ srcFit) (dst ▸ dstFit)
  unfold singleCandidate
  rw [show 6*n+17 = 14+(6*n+3) by omega]
  apply prep.seq
  rintro u mu ⟨h24,h25,h29,h30,keep,hm⟩
  have run := singleFilter_run pub macros u mu n ((keep 0 (by decide)).trans r0)
    ((keep 1 (by decide)).trans r1) ((keep 10 (by decide)).trans r10)
    ((keep 14 (by decide)).trans r14) ((keep 15 (by decide)).trans r15) h29 h30 hd
  apply run.mono le_rfl
  rintro z ⟨h40,stable,mem⟩
  refine ⟨(stable 24 (by decide)).trans (h24.trans src.symm),
    (stable 25 (by decide)).trans (h25.trans dst.symm), ?_,
    fun j hj => (stable j (by omega)).trans (keep j hj),mem.trans hm⟩
  simpa only [commonDigits_iff_trial i a b t] using h40

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISARowAccumSingleton
section
/-! # Counting singleton cut bits from the two packed endpoint labels

Repeated quotient and remainder by the alphabet size give the endpoint
symbols in coordinate order. A singleton contributes one bit in precisely
those directions in which the two symbols differ.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RowAccum

open RoutingISA VPVNP.BurstRAM Physical

/-- Crossing bit determined by the two radix digits at a candidate cut. -/
def unequalDigit (d x y i : ℕ) : ℕ :=
  if x / d^i % d = y / d^i % d then 0 else 1

/-- The native digit comparison gives the physical crossing bit for the actual endpoint labels. -/
theorem unequalDigit_crossCount {n d blocks h K : ℕ} (b s : ℕ)
    (select : Packet n d blocks → Selector n K h) (z : SingleSlot n d blocks (h*b)) (j : Fin (n+1)) :
    unequalDigit d (finFunctionFinEquiv z.1.val.1).val (finFunctionFinEquiv z.1.val.2).val j =
      crossCount b s select (.inr z) j := by
  have digit (u : Label (n+1) d) : (finFunctionFinEquiv u).val / d^j.val % d = (u j).val :=
    congrArg (fun v : Label (n+1) d => (v j).val) (finFunctionFinEquiv.symm_apply_apply u)
  rw [unequalDigit,digit z.1.val.1,digit z.1.val.2]
  by_cases eq : z.1.val.1 j = z.1.val.2 j <;> simp [crossCount,eq,Fin.val_inj]

/-- Image after the singleton has updated the first `i` candidate cuts. -/
def singleImage (original : ℕ → ℕ) (base d x y i a : ℕ) : ℕ :=
  original a + if base ≤ a ∧ a < base+i then unequalDigit d x y (a-base) else 0

private theorem singleImage_succ (old : ℕ → ℕ) (base d x y i : ℕ) :
    Function.update (singleImage old base d x y i) (base+i)
      (singleImage old base d x y i (base+i) + unequalDigit d x y i) =
    singleImage old base d x y (i+1) := by
  funext a
  by_cases eq : a = base+i
  · subst a
    simp [singleImage]
  · rw [Function.update_of_ne eq]
    have same : (base ≤ a ∧ a < base+i) ↔ (base ≤ a ∧ a < base+(i+1)) := by omega
    simp only [singleImage,same]

/-- The final memory word for cut `j` contains exactly the physical singleton contribution. -/
theorem singleImage_crossCount {n d blocks h K : ℕ} (old : ℕ → ℕ) (base b s : ℕ)
    (select : Packet n d blocks → Selector n K h) (z : SingleSlot n d blocks (h*b)) (j : Fin (n+1)) :
    singleImage old base d (finFunctionFinEquiv z.1.val.1) (finFunctionFinEquiv z.1.val.2)
        (n+1) (base+j) = old (base+j) + crossCount b s select (.inr z) j := by
  rw [singleImage, ite_eq_left (by have := j.isLt; omega), Nat.add_sub_cancel_left,
    unequalDigit_crossCount b s select z j]

/-- Registers 45–47 hold the row base, dimension and radix. Registers 51,52 are
successive quotients of the input labels. -/
def singleStep : RoutingISA.Code := .block [
  .binary .mod 53 51 47, .binary .mod 54 52 47,
  .ifEq 53 54 (.constant 54 0) (.copy 54 55),
  .binary .add 53 45 50, .load 56 53, .binary .add 56 56 54, .store 53 56,
  .binary .div 51 51 47, .binary .div 52 52 47, .binary .add 50 50 55]

/-- Tally all singleton cuts, taking the ordered packed labels from registers 24 and 25. -/
def singleLoop : RoutingISA.Code := .seq (.block [.constant 50 0,.constant 55 1,.copy 51 24,.copy 52 25])
  (.whileLt 50 46 singleStep)

private def singleReady (base dim d : ℕ) (z : NatState) : Prop :=
  z.reg 45 = base ∧ z.reg 46 = dim ∧ z.reg 47 = d

private theorem singleReady_keep {base dim d : ℕ} {z : NatState} {c : RoutingISA.Code}
    (hz : singleReady base dim d z) (hc : c.protects 50 = true) (env : Arg → ℕ) :
    singleReady base dim d (c.fixedEval env z) :=
  ⟨(c.fixedEval_protected env z hc 45 (by decide)).trans hz.1,
    (c.fixedEval_protected env z hc 46 (by decide)).trans hz.2.1,
    (c.fixedEval_protected env z hc 47 (by decide)).trans hz.2.2⟩

/-- Each scanned coordinate takes boundedly many physical instructions. The final
image adds one bit exactly on the differing coordinates and preserves every other word. -/
theorem singleLoop_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (base dim d x y : ℕ)
    (rb : (r 45).val = base) (rdim : (r 46).val = dim) (rd : (r 47).val = d)
    (rx : (r 24).val = x) (ry : (r 25).val = y)
    (hd : 0 < d) (room : base+dim ≤ 2^w)
    (fit : ∀ j < dim, readings m (base+j) + unequalDigit d x y j < 2^w) :
    BoundedRun pub macros singleLoop r m (13*dim+5) (fun z =>
      z.mem = singleImage (readings m) base d x y dim) := by
  let image := singleImage (readings m) base d x y
  let P i z := singleReady base dim d z ∧ z.reg 50 = i ∧ z.reg 55 = 1 ∧
    z.reg 51 = x / d^i ∧ z.reg 52 = y / d^i ∧ z.mem = image i
  have oneFit : 1 < 2^w := (Nat.succ_le_of_lt hd).trans_lt (rd ▸ (r 47).isLt)
  have regs i z (hz : P i z) : z.reg 50 = i ∧ z.reg 46 = dim := ⟨hz.2.1,hz.1.2.1⟩
  have step (i : ℕ) (hi : i < dim) (t : Bank w) (mt : Memory w) (hp : P i (.ofWords t mt)) :
      BoundedRun pub macros singleStep t mt 12 (P (i+1)) := by
    let z := NatState.ofWords t mt
    have hz : singleReady base dim d z := hp.1
    obtain ⟨b,_,rad⟩ := hz
    have idx : z.reg 50 = i := hp.2.1
    have one : z.reg 55 = 1 := hp.2.2.1
    have xq : z.reg 51 = x / d^i := hp.2.2.2.1
    have yq : z.reg 52 = y / d^i := hp.2.2.2.2.1
    have mem : z.mem = image i := hp.2.2.2.2.2
    have old : z.mem (base+i) = readings m (base+i) := by simp [mem,image,singleImage]
    have room' : base+i < 2^w := by omega
    have inc : i+1 < 2^w := (Nat.succ_le_of_lt hi).trans_lt (rdim ▸ (r 46).isLt)
    have safe : singleStep.fixedSafe w (readings pub) z := by
      have cap := fit i hi
      by_cases eq : x / d^i % d = y / d^i % d <;>
        simp [unequalDigit,eq] at cap <;>
        simp (config := {decide := true}) [singleStep,RoutingISA.Code.block,RoutingISA.Code.fixedSafe,
          RoutingISA.Code.fixedEval,RoutingISA.Code.safeReadOnly,RoutingISA.Code.evalNat,addressOpFits,
          addressOp,b,rad,idx,one,xq,yq,eq,old,cap,room',inc,hd]
    apply (singleStep.runFixed pub macros t mt safe).mono (by decide)
    rintro u rfl
    change P (i+1) (singleStep.fixedEval (readings pub) z)
    refine ⟨singleReady_keep hp.1 (by decide) _,?_⟩
    have endmem := singleImage_succ (readings m) base d x y i
    change Function.update (image i) (base+i) (image i (base+i) + unequalDigit d x y i) = image (i+1) at endmem
    rw [← mem] at endmem
    by_cases eq : x / d^i % d = y / d^i % d <;>
      simp (config := {decide := true}) [singleStep, RoutingISA.Code.block, RoutingISA.Code.fixedEval,
        RoutingISA.Code.evalNat,addressOp,rad,b,one,idx,xq,yq,eq,Nat.div_div_eq_div_mul,pow_succ] <;>
      simpa [unequalDigit,eq] using endmem
  let init := RoutingISA.Code.block [.constant 50 0,.constant 55 1,.copy 51 24,.copy 52 25]
  have ready : singleReady base dim d (.ofWords r m) := ⟨rb,rdim,rd⟩
  have run := (init.runFixed pub macros r m (by
    simp [init,RoutingISA.Code.block,RoutingISA.Code.fixedSafe,RoutingISA.Code.safeReadOnly,oneFit])).seq
    (b := .whileLt 50 46 singleStep) (t := (dim-0)*(12+1)+1) (Q := P dim)
    (fun t mt eq => run_counted_loop pub macros 50 46 singleStep dim 12 P regs step 0 (by omega) t mt (by
      rw [eq]
      refine ⟨singleReady_keep ready (by decide) _,?_⟩
      simp (config := {decide := true}) [init,RoutingISA.Code.block,RoutingISA.Code.fixedEval,
        RoutingISA.Code.evalNat,NatState.ofWords,readings,rx,ry]
      funext a
      simp [image,singleImage]))
  exact run.mono (by change 4+(dim-0)*(12+1)+1 ≤ _; omega) fun _ hz => hz.2.2.2.2.2

end Cube.RowAccum

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeCableHostScatter
section
/-! # The per-bit host scatter of a packed crossing cable -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Cached descriptor of one cable at one owned endpoint and its bank layout. -/
structure BitFields where
  /-- Width of this cable. -/
  width : ℕ
  /-- Directed bin index. -/
  key : ℕ
  /-- First physical ordinal of this cable in its bin. -/
  start : ℕ
  /-- Zero for a singleton bin, nonzero for a packet bin. -/
  kind : ℕ
  /-- First packet number of this oriented bin. -/
  first : ℕ
  /-- Cube vertex at this endpoint. -/
  vertex : ℕ
  /-- Zero or one for the selected port at this vertex. -/
  side : ℕ
  /-- First destination bit of this cable's incident port. -/
  dest : ℕ
  /-- Base of the singleton banks. -/
  singletonBase : ℕ
  /-- Base of the packet banks. -/
  packetBase : ℕ
  /-- Number of blocks in each bin. -/
  blocks : ℕ
  /-- Number of bits in one block. -/
  bc : ℕ
  /-- Width of one packet bank. -/
  bankWidth : ℕ
  /-- Size of the selector prefix of one packet bank. -/
  selectorWidth : ℕ

/-- Decode the actual cached words of the native row-stage ABI. -/
def BitFields.read (r : Reg → ℕ) : BitFields :=
  ⟨r 15,r 16,r 17,r 18,r 19,r 20,r 21,r 22,r 12,r 24,r 25,r 26,r 27,r 28⟩

/-- The two physical banks use the ordinal within the entire directed bin. -/
def BitFields.source (f : BitFields) (j : ℕ) : ℕ :=
  let ord := f.start+j
  if f.kind = 0 then f.singletonBase + f.key*(f.blocks*f.bc) + ord
  else f.packetBase + (f.first + ord/f.bc)*f.bankWidth + f.selectorWidth +
    (2*f.vertex+f.side)*f.bc + ord%f.bc

/-- The cached row fields and the three arithmetic constants have been loaded. -/
def BitFields.Ready (f : BitFields) (z : NatState) : Prop :=
  z.reg 0 = 0 ∧ z.reg 1 = 1 ∧ z.reg 2 = 2 ∧ read z.reg = f

/-- Physical word bounds needed by one cable's bit traversal. -/
structure BitFields.Fits (f : BitFields) (w : ℕ) : Prop where
  /-- The last actual within-bin ordinal fits. -/
  ordinals : f.start+f.width ≤ 2^w
  /-- The contiguous destination range fits. -/
  destination : f.dest+f.width ≤ 2^w
  /-- The singleton bin stride fits when the singleton branch runs. -/
  stride : f.kind = 0 → f.blocks*f.bc < 2^w
  /-- Every divisor on an executed packet branch is nonzero. -/
  divisor : f.kind ≠ 0 → 0 < f.width → 0 < f.bc
  /-- Every packet-number computation fits. -/
  packet : ∀ j < f.width, f.kind ≠ 0 → f.first+(f.start+j)/f.bc < 2^w
  /-- The doubled vertex and port index fit. -/
  port : f.kind ≠ 0 → 0 < f.width → 2*f.vertex+f.side < 2^w
  /-- Each actual bit source address fits. -/
  source : ∀ j < f.width, f.source j < 2^w

/-- All row and configuration registers, including the outer cable cursor, survive. -/
def Kept (r t : Reg → ℕ) := ∀ i : Reg, i.val < 30 → i ≠ 23 → t i = r i

/-- Contents after exactly the first `k` bits have been copied. -/
def BitFields.image (f : BitFields) (before : ℕ → ℕ) (k a : ℕ) :=
  if f.dest ≤ a ∧ a < f.dest+k then before (f.source (a-f.dest)) else before a

/-- Computing one singleton bit address uses the full directed-bin capacity. -/
def singletonSource : Code := .block [.binary .mul 31 25 26,.binary .mul 31 16 31,
  .binary .add 31 12 31,.binary .add 31 31 30]

/-- Compute the packet number, the endpoint's port and its lane within the block. -/
def packetSource : Code := .block [.binary .div 31 30 26,.binary .add 31 19 31,
  .binary .mul 31 31 27,.binary .add 31 24 31,.binary .add 31 31 28,
  .binary .mul 32 2 20,.binary .add 32 32 21,.binary .mul 32 32 26,
  .binary .add 31 31 32,.binary .mod 32 30 26,.binary .add 31 31 32]

/-- Read one source bit and write it to its cable-relative port position. -/
def copyBit : Code := .block [.binary .add 30 17 23,.ifEq 18 0 singletonSource packetSource,
  .load 32 31,.binary .add 33 22 23,.store 33 32]

/-- Advance only the within-cable cursor after the source read and destination store. -/
def scatterStep : Code := copyBit.seq (.binary .add 23 23 1)

/-- Scatter all real bits of this owned cable; zero-width cables only pay setup and the guard. -/
def scatterBits : Code := .seq (.copy 23 0) (.whileLt 23 15 scatterStep)

end Cube.HostScatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeCableHostScatterRun
section
/-! # Executing the singleton and packet host scatters in finite native words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

private theorem ready_of_kept {f : BitFields} {z t : NatState} (ready : f.Ready z)
    (keep : Kept z.reg t.reg) : f.Ready t := by
  refine ⟨(keep 0 (by decide) (by decide)).trans ready.1,
    (keep 1 (by decide) (by decide)).trans ready.2.1,
    (keep 2 (by decide) (by decide)).trans ready.2.2.1,?_⟩
  rw [← ready.2.2.2]
  simp only [BitFields.read]
  congr 1 <;> exact keep _ (by decide) (by decide)

private theorem image_succ (f : BitFields) (before : ℕ → ℕ) (j : ℕ) :
    Function.update (f.image before j) (f.dest+j) (before (f.source j)) = f.image before (j+1) := by
  funext a
  by_cases same : a = f.dest+j
  · subst a
    simp [BitFields.image]
  · rw [Function.update_of_ne same]
    by_cases h : f.dest ≤ a ∧ a < f.dest+j
    · simp [BitFields.image,h,show f.dest ≤ a ∧ a < f.dest+(j+1) by omega]
    · simp [BitFields.image,h,show ¬(f.dest ≤ a ∧ a < f.dest+(j+1)) by omega]

private theorem step_kept (pub : Arg → ℕ) (z : NatState) :
    Kept z.reg (scatterStep.fixedEval pub z).reg := by
  intro r hr ne
  change Function.update _ 23 _ r = _
  rw [Function.update_of_ne ne]
  exact copyBit.fixedEval_protected _ _ (by decide) _ hr

set_option maxHeartbeats 1200000 in
private theorem run_step {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (f : BitFields) (fit : f.Fits w) (before : ℕ → ℕ)
    (separate : ∀ j < f.width, f.source j < f.dest ∨ f.dest+f.width ≤ f.source j)
    (j : ℕ) (hj : j < f.width) (s : Bank w) (m : Memory w)
    (ready : f.Ready (.ofWords s m)) (index : (s 23).val = j) (mem : readings m = f.image before j) :
    BoundedRun pub macros scatterStep s m scatterStep.slots (fun t =>
      Kept (readings s) t.reg ∧ t.reg 23 = j+1 ∧ t.mem = f.image before (j+1)) := by
  let z := NatState.ofWords s m
  obtain ⟨r0,r1,r2,fields⟩ := ready
  change z.reg 0 = 0 at r0
  change z.reg 1 = 1 at r1
  change z.reg 2 = 2 at r2
  change z.reg 23 = j at index
  change BitFields.read z.reg = f at fields
  have r12 := congrArg BitFields.singletonBase fields
  have r16 := congrArg BitFields.key fields
  have r17 := congrArg BitFields.start fields
  have r18 := congrArg BitFields.kind fields
  have r19 := congrArg BitFields.first fields
  have r20 := congrArg BitFields.vertex fields
  have r21 := congrArg BitFields.side fields
  have r22 := congrArg BitFields.dest fields
  have r24 := congrArg BitFields.packetBase fields
  have r25 := congrArg BitFields.blocks fields
  have r26 := congrArg BitFields.bc fields
  have r27 := congrArg BitFields.bankWidth fields
  have r28 := congrArg BitFields.selectorWidth fields
  dsimp only [BitFields.read] at r12 r16 r17 r18 r19 r20 r21 r22 r24 r25 r26 r27 r28
  have src := fit.source j hj
  have dest : f.dest+j < 2^w := by have := fit.destination; omega
  have ordinal : f.start+j < 2^w := by have := fit.ordinals; omega
  have inc : j+1 < 2^w := by
    have r15 := congrArg BitFields.width fields
    have bound := (s 15).isLt
    change (s 15).val = f.width at r15
    omega
  have safe : scatterStep.fixedSafe w (readings pub) z := by
    by_cases single : f.kind = 0
    · rw [BitFields.source,ite_eq_left single] at src
      have a : f.key*(f.blocks*f.bc) < 2^w := by omega
      have b : f.singletonBase+f.key*(f.blocks*f.bc) < 2^w := by omega
      simp (config := {decide := true}) [scatterStep,copyBit,singletonSource,Code.block,Code.fixedSafe,
        Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,index,r0,r1,r12,r16,r17,
        r18,r22,r25,r26,single,ordinal,fit.stride single,a,b,src,dest,inc]
    · rw [BitFields.source,ite_eq_right single] at src
      have bpos := fit.divisor single (Nat.zero_lt_of_lt hj)
      have packet := fit.packet j hj single
      have port := fit.port single (Nat.zero_lt_of_lt hj)
      have a : (f.first+(f.start+j)/f.bc)*f.bankWidth < 2^w := by omega
      have b : f.packetBase+(f.first+(f.start+j)/f.bc)*f.bankWidth < 2^w := by omega
      have c : f.packetBase+(f.first+(f.start+j)/f.bc)*f.bankWidth+f.selectorWidth < 2^w := by omega
      have v : 2*f.vertex < 2^w := by omega
      have vs : (2*f.vertex+f.side)*f.bc < 2^w := by omega
      have s0 : f.packetBase+(f.first+(f.start+j)/f.bc)*f.bankWidth+f.selectorWidth+
        (2*f.vertex+f.side)*f.bc < 2^w := by omega
      simp (config := {decide := true}) [scatterStep,copyBit,packetSource,Code.block,Code.fixedSafe,
        Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,index,r0,r1,r2,r17,r18,r19,
        r20,r21,r22,r24,r26,r27,r28,single,ordinal,bpos,packet,port,a,b,c,v,vs,s0,src,dest,inc]
  apply (scatterStep.runFixed pub macros s m safe).mono le_rfl
  rintro t rfl
  refine ⟨step_kept _ _, ?_, ?_⟩
  · change (scatterStep.fixedEval (readings pub) z).reg 23 = _
    have k23 := copyBit.fixedEval_protected (readings pub) z (lo := 30) (by decide) 23 (by decide)
    have k1 := copyBit.fixedEval_protected (readings pub) z (lo := 30) (by decide) 1 (by decide)
    simp only [scatterStep,Code.fixedEval,Code.evalNat,addressOp,Function.update_self,k23,k1,index,r1]
  · have read : z.mem (f.source j) = before (f.source j) := by
      change readings m (f.source j) = _
      rw [mem,BitFields.image,ite_eq_right (by rcases separate j hj with hs|hs <;> omega)]
    have wrote : (scatterStep.fixedEval (readings pub) z).mem =
        Function.update z.mem (f.dest+j) (z.mem (f.source j)) := by
      by_cases single : f.kind = 0
      · simp (config := {decide := true}) [BitFields.source,scatterStep,copyBit,singletonSource,Code.block,
          Code.fixedEval,Code.evalNat,addressOp,index,r0,r12,r16,r17,r18,r22,r25,r26,single]
      · simp (config := {decide := true}) [BitFields.source,scatterStep,copyBit,packetSource,Code.block,
          Code.fixedEval,Code.evalNat,addressOp,index,r0,r2,r17,r18,r19,r20,r21,r22,r24,r26,r27,r28,single]
    change (scatterStep.fixedEval (readings pub) z).mem = _
    rw [wrote,read]
    change Function.update (readings m) _ _ = _
    rw [mem,image_succ]

/-- The actual finite-word scatter visits each bit once, retains all caller
registers except its inner cursor and scratch bank, and modifies only the
cable's contiguous port interval. Both branches read the original source bit. -/
theorem run_scatterBits {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (f : BitFields) (fit : f.Fits w)
    (separate : ∀ j < f.width, f.source j < f.dest ∨ f.dest+f.width ≤ f.source j)
    (s : Bank w) (m : Memory w) (ready : f.Ready (.ofWords s m)) :
    BoundedRun pub macros scatterBits s m (2+f.width*(scatterStep.slots+1)) (fun z =>
      Kept (readings s) z.reg ∧ z.reg 23 = f.width ∧ z.mem = f.image (readings m) f.width) := by
  let P (j : ℕ) (z : NatState) := Kept (readings s) z.reg ∧ z.reg 23 = j ∧ z.mem = f.image (readings m) j
  have regs (j : ℕ) (z : NatState) (hz : P j z) : z.reg 23 = j ∧ z.reg 15 = f.width := by
    exact ⟨hz.2.1,(hz.1 15 (by decide) (by decide)).trans (congrArg BitFields.width ready.2.2.2)⟩
  have step (j : ℕ) (hj : j < f.width) (u : Bank w) (mu : Memory w) (hz : P j (.ofWords u mu)) :
      BoundedRun pub macros scatterStep u mu scatterStep.slots (P (j+1)) := by
    apply (run_step pub macros f fit (readings m) separate j hj u mu (ready_of_kept ready hz.1) hz.2.1 hz.2.2).mono le_rfl
    rintro z ⟨keep,rest⟩
    exact ⟨fun r hr ne => (keep r hr ne).trans (hz.1 r hr ne),rest⟩
  have init := (Code.copy 23 0).runFixed pub macros s m trivial
  have run := init.seq (b := .whileLt 23 15 scatterStep) (t := (f.width-0)*(scatterStep.slots+1)+1) (Q := P f.width)
    (fun u mu hu => run_counted_loop pub macros 23 15 scatterStep f.width scatterStep.slots P regs step
      0 (Nat.zero_le _) u mu (by
        rw [hu]
        refine ⟨fun r _ ne => Function.update_of_ne ne ..,ready.1,?_⟩
        funext a
        change readings m a = f.image (readings m) 0 a
        simp only [BitFields.image,Nat.add_zero,ite_eq_right (show ¬(f.dest ≤ a ∧ a < f.dest) by omega)]))
  exact run.mono (by change 1+((f.width-0)*(scatterStep.slots+1)+1) ≤ _; rw [Nat.sub_zero]; omega)
    (fun _ x => x)

end Cube.HostScatter

end BorderVNP
end Computability
end OAI
end
