-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0263x0
import OAI.Fused.B0222
import OAI.Fused.B0255x3

-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorRestore
section
/-! # Private restoration at the original typed translator's input port -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Private

open CellSparse.Packet.Native CellMacro.Generator VPVNP.RAMTape ExactQuantumFactoring.BitStackProgram
open private ready emptyCounters from OAI.Fused.B0263x0

private def port : Register → IO ⊕ Register
  | .input => .inl .env
  | k => .inr k

private theorem port_inj : Function.Injective port := by
  intro i j eq
  cases i <;> cases j <;> simp_all [port]

/-- The original `env` port holds the compact external suffix at entry and the
dense logical input at return. All other ports and private registers are framed. -/
def restore : Fragment IO where
  Scratch := Register
  body := (PrivateProcedure.lower (.seq scan (reverseMove .output .input))).onPorts port

/-- The physical native stack routine restores all true input bits, inserting zeros
only inside omitted gaps. All temporary stacks are empty when the ordinary typed
compiler starts reading the retained original directory. -/
theorem restore_run (width pos : ℕ) (tail : List Bool) (spans : List Span) (metadata old : List Bool) :
    ∃ t ≤ cost width tail pos spans+2*(expand width tail pos spans).length+1,
      restore.Runs t (io metadata (encode width tail pos spans) old) (io metadata (expand width tail pos spans) old) := by
  let dense := expand width tail pos spans
  obtain ⟨t,ht,scanRun⟩ := scan_run width tail spans pos []
  simp only [List.append_nil] at scanRun
  have rev := reverseMove_runs Register.output Register.input (by decide) (ready [] dense.reverse)
  change ExactQuantumFactoring.BitStackProgram.Runs _ _
    (Function.update (Function.update (ready [] dense.reverse) .output []) .input (dense.reverse.reverse++[])) (2*dense.reverse.length+1) at rev
  have state : Function.update (Function.update (ready [] dense.reverse) .output []) .input dense = ready dense [] := by
    funext i; cases i <;> rfl
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,state] at rev
  have h := PrivateProcedure.lower_runs (ExactQuantumFactoring.BitStackProgram.Runs.seq scanRun rev)
  refine ⟨(2*dense.length+1)+t,by dsimp only [dense]; omega,?_⟩
  apply (PrivateProcedure.lower _).runs_onPorts_framed port_inj h
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · rintro (i|i) hi
    · cases i with
      | row | out => rfl
      | env => exact (hi .input rfl).elim
    · rfl

/-- The private clock is polynomial in the expanded local size. Positive-width
fragments ensure even a list of many tiny pieces fits the same local bound. -/
theorem restore_cost_le (width pos : ℕ) (tail : List Bool) (spans : List Span)
    (ordered : Ordered width pos spans) (positive : ∀ s ∈ spans, 0<s.bits.length) :
    cost width tail pos spans+2*(expand width tail pos spans).length+1 ≤ 100*(width+tail.length+1)^3 := by
  have calcCost {p : ℕ} (ss : List Span) (h : Ordered width p ss) (posBits : ∀ s ∈ ss, 0<s.bits.length) :
      cost width tail p ss ≤ 45*(width+1)^2*(width-p+1)+2*tail.length+3 := by
    induction ss generalizing p with
    | nil =>
      have le := Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.sub_le width p) 1) 2
      have hi : 45*(width+1)^2 ≤ 45*(width+1)^2*(width-p+1) := Nat.le_mul_of_pos_right _ (by omega)
      dsimp [cost]; omega
    | cons s ss ih =>
      have start := h.1
      have stop := expand_length [] ss h.2
      simp only [List.length_nil,Nat.add_zero] at stop
      have used : s.stop ≤ width := by omega
      have t := ih h.2 (fun a ha => posBits a (List.mem_cons_of_mem _ ha))
      have length : s.bits.length ≤ width := by unfold Span.stop at used; omega
      have next : p < s.stop := by
        have := posBits s List.mem_cons_self
        unfold Span.stop; omega
      have step : width-s.stop+1+1 ≤ width-p+1 := by omega
      have slot := Nat.mul_le_mul_left (45*(width+1)^2) step
      rw [Nat.mul_succ] at slot
      have startWidth : s.start ≤ width := (Nat.le_add_right s.start s.bits.length).trans used
      have gap := Nat.pow_le_pow_left (Nat.add_le_add_right ((Nat.sub_le s.start p).trans startWidth) 1) 2
      have widthSq : width+1 ≤ (width+1)^2 := Nat.le_self_pow (by decide) _
      dsimp only [cost]
      omega
  have bound := calcCost spans ordered positive
  have len := expand_length tail spans ordered
  have cub := Nat.mul_le_mul_left (45*(width+1)^2) (Nat.add_le_add_right (Nat.sub_le width pos) 1)
  have mono := Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_add_right width tail.length) 1) 3
  have size : width+tail.length+1 ≤ (width+tail.length+1)^3 := Nat.le_self_pow (by decide) _
  rw [show 45*(width+1)^2*(width+1)=45*(width+1)^3 from by ring] at cub
  omega

end RoutingISA.SparseExterior.Private

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorNativeFields
section
/-! # Genuine gap and live-field emissions of the sparse exterior writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Native

open VPVNP.BurstRAM CellPacketEncode RationalHitting.StackLanguage

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Compose two physical writes while retaining their exact memory images
and the instruction trace of the first pass. -/
theorem append_run {a b : Code} {s : Bank w} {m : Memory w} {d f : ℕ} {bs cs : List Bool}
    (first : BoundedRun pub mac a s m d (Output (.ofWords s m) bs))
    (rest : ∀ t mt es, Runs pub mac a s m es t mt → Output (.ofWords s m) bs (.ofWords t mt) →
      BoundedRun pub mac b t mt f (Output (.ofWords t mt) cs)) :
    BoundedRun pub mac (.seq a b) s m (d+f) (Output (.ofWords s m) (bs++cs)) := by
  obtain ⟨es,t,mt,r,hr,eff⟩ := first
  obtain ⟨fs,z,mz,g,hg,out⟩ := rest t mt es r eff
  exact ⟨_,z,mz,r.seq g,(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add hr hg),eff.append out⟩

/-- Physical preservation of the constants consumed by all field encoders. -/
theorem keeps_constants {c : Code} {s m t mt es} (r : Runs pub mac c s m es t mt)
    (h₀ : c.keeps 0=true) (h₁ : c.keeps 1=true) (h₂ : c.keeps 18=true)
    (h : Constants (readings s)) : Constants (readings t) :=
  ⟨(congrArg Fin.val (r.keepsReg h₀)).trans h.1,(congrArg Fin.val (r.keepsReg h₁)).trans h.2.1,
    (congrArg Fin.val (r.keepsReg h₂)).trans h.2.2⟩

/-- Write one list marker directly to shared memory. -/
theorem marker_run (v : Reg) (b : Bool) (s : Bank w) (m : Memory w) (const : Constants (readings s))
    (sep : v ≠ 20) (val : readings s v = b.toNat) (room : readings s 20+1<2^w) :
    BoundedRun pub mac (emit false v) s m 4 (Output (.ofWords s m) [b]) :=
  (emit_run false s m v sep b val const room).mono le_rfl fun _ h => ⟨h.cursor,h.mem⟩

/-- Encode an arbitrary fitting gap in time linear in its binary width. -/
theorem gap_run (s : Bank w) (m : Memory w) (a : ℕ) (const : Constants (readings s))
    (reg : readings s 16=a) (room : readings s 20+(codeWord a.bits).length<2^w) :
    BoundedRun pub mac gap s m (11*a.bits.length+3) (Output (.ofWords s m) (codeWord a.bits)) := by
  rw [codeWord_pair] at room ⊢
  simp only [List.length_append,List.length_singleton] at room
  have core := inner_run (pub:=pub) (macros:=mac) false a s m const reg
    (by change readings s 20+(pairWord a.bits).length<2^w; omega)
  apply (append_run (first := core.mono le_rfl fun z h => (⟨h.2.1,h.2.2⟩ : Output _ (pairWord a.bits) z))
    (f:=2) ?_).mono (by omega) fun _ h => h
  intro t mt es r eff
  have cursor : readings t 20=readings s 20+(pairWord a.bits).length := eff.cursor
  exact (CellPacketCopy.appendOne_run t mt (keeps_constants r (by decide) (by decide) (by decide) const)
    (by omega)).mono le_rfl fun _ h => ⟨h.cursor,h.mem⟩

/-- Read every true live bit once, quoting its value, then emit the delimiter. -/
theorem value_run (s : Bank w) (m : Memory w) (bs : List Bool) (const : Constants (readings s))
    (stop : readings s 15=readings s 14+bs.length) (input : CompactWrite.Source m (readings s 14) bs)
    (apart : CompactWrite.Disjoint (readings s 14) bs.length (readings s 20) (codeWord bs).length)
    (room : readings s 20+(codeWord bs).length<2^w) :
    BoundedRun pub mac value s m (7*bs.length+3) (Output (.ofWords s m) (codeWord bs)) := by
  rw [codeWord_pair] at apart room ⊢
  simp only [List.length_append,List.length_singleton] at apart room
  have core := CellPacketCopy.copy_run (pub:=pub) (macros:=mac) true s m bs const stop
    (fun i => input i i.isLt) (split_apart apart).1
    (by change readings s 20+(pairWord bs).length<2^w; omega)
  apply (append_run (first := core.mono le_rfl fun z h => (⟨h.2.2.1,h.2.2.2⟩ : Output _ (pairWord bs) z))
    (f:=2) ?_).mono (by omega) fun _ h => h
  intro t mt es r eff
  have cursor : readings t 20=readings s 20+(pairWord bs).length := eff.cursor
  exact (CellPacketCopy.appendOne_run t mt (keeps_constants r (by decide) (by decide) (by decide) const)
    (by omega)).mono le_rfl fun _ h => ⟨h.cursor,h.mem⟩

/-- An arbitrary disjoint raw source retains its bits after an encoded prefix. -/
theorem Output.source {s t : Bank w} {m mt : Memory w} {bs cs : List Bool}
    (effect : Output (.ofWords s m) bs (.ofWords t mt)) {addr : ℕ}
    (apart : CompactWrite.Disjoint addr cs.length (readings s 20) bs.length)
    (input : CompactWrite.Source m addr cs) : CompactWrite.Source mt addr cs := by
  intro i hi
  exact (effect.unchanged apart hi).trans (input i hi)

end RoutingISA.SparseExterior.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorNativeSpan
section
/-! # The native reads and writes for one live sparse exterior interval -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Native

open VPVNP.BurstRAM CellPacketEncode RationalHitting.StackLanguage

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- A list marker and canonical binary gap precede an arbitrary next output
field. The caller has both the real prefix execution and its bit image. -/
theorem prefix_then {next : Code} {suffix : List Bool} {f : ℕ} (s : Bank w) (m : Memory w)
    (v : Reg) (b : Bool) (a : ℕ) (const : Constants (readings s)) (distinct : v ≠ 20)
    (bit : readings s v=b.toNat) (count : readings s 16=a)
    (room : readings s 20+1+(codeWord a.bits).length<2^w)
    (more : ∀ t mt es, Runs pub mac (.seq (emit false v) gap) s m es t mt →
      Output (.ofWords s m) ([b]++codeWord a.bits) (.ofWords t mt) →
      BoundedRun pub mac next t mt f (Output (.ofWords t mt) suffix)) :
    BoundedRun pub mac (.seq (emit false v) (.seq gap next)) s m (4+(11*a.bits.length+3+f))
      (Output (.ofWords s m) (b::(codeWord a.bits++suffix))) := by
  obtain ⟨es,t,mt,r,hr,first⟩ := marker_run (pub:=pub) (mac:=mac) v b s m const distinct bit (by omega)
  have cursor : readings t 20=readings s 20+1 := first.cursor
  obtain ⟨fs,z,mz,g,hg,second⟩ := gap_run (pub:=pub) (mac:=mac) t mt a
    (keeps_constants r (by rfl) (by rfl) (by rfl) const)
    ((congrArg Fin.val (r.keepsReg (by rfl : (emit false v).keeps 16=true))).trans count) (by omega)
  obtain ⟨gs,u,mu,q,hq,third⟩ := more z mz _ (r.seq g) (first.append second)
  refine ⟨_,_,_,r.seq (g.seq q),?_,first.append (second.append third)⟩
  rw [show traceCost (es++(fs++gs))=traceCost es+traceCost (fs++gs) from VPVNP.RAMBuckets.cost_append ..,
    show traceCost (fs++gs)=traceCost fs+traceCost gs from VPVNP.RAMBuckets.cost_append ..]
  omega

/-- All three addresses and their values are the true physical descriptor. -/
structure Row {w : ℕ} (m : Memory w) (atWord : ℕ) (s : Span) : Prop where
  logical : readings m atWord=s.start
  physical : readings m (atWord+1)=s.source
  length : readings m (atWord+2)=s.bits.length

/-- Native execution for one complete span. The descriptor cursor advances
three words and the logical cursor advances directly to the end of the live
bits. The trace bound depends on the binary width of the gap. -/
theorem span_run (s : Bank w) (m : Memory w) (r : Span) (p pos : ℕ)
    (const : Constants (readings s)) (atRow : readings s 21=p) (logical : readings s 26=pos)
    (row : Row m p r) (ordered : pos ≤ r.start)
    (input : r.Reads m)
    (tableFit : p+3<2^w) (srcFit : r.source+r.bits.length<2^w) (logicalFit : r.stop<2^w)
    (apart : CompactWrite.Disjoint r.source r.bits.length (readings s 20)
      (1+(codeWord (r.start-pos).bits).length+(codeWord r.bits).length))
    (dstFit : readings s 20+1+(codeWord (r.start-pos).bits).length+(codeWord r.bits).length<2^w) :
    BoundedRun pub mac span s m (19+11*(r.start-pos).bits.length+7*r.bits.length) (fun z =>
      z.reg 21=p+3 ∧ z.reg 26=r.stop ∧
      Output (.ofWords s m) (true::(codeWord (r.start-pos).bits++codeWord r.bits)) z) := by
  have fit : loadSpan.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config:={decide:=true}) [loadSpan,Code.block,Code.safeReadOnly,Code.evalNat,addressOp,
      addressOpFits,const.2.1,atRow,logical,row.logical,row.physical,Nat.add_assoc,row.length]
    change r.start+r.bits.length<2^w at logicalFit
    omega
  obtain ⟨es,t,q,hq,eq⟩ := loadSpan.runReadOnly pub mac m s fit
  have regs : readings t 14=r.source ∧ readings t 15=r.source+r.bits.length ∧
      readings t 16=r.start-pos ∧ readings t 21=p+3 ∧ readings t 26=r.stop := by
    simp (config:={decide:=true}) [eq,loadSpan,Code.block,Code.evalNat,addressOp,const.2.1,
      atRow,logical,row.logical,row.physical,Nat.add_assoc,row.length,Span.stop]
  obtain ⟨src,past,num,ptr,logical'⟩ := regs
  have constants := keeps_constants q (by decide) (by decide) (by decide) const
  have dst : readings t 20=readings s 20 := congrArg Fin.val (q.keepsReg (by decide))
  have pref := prefix_then (pub:=pub) (mac:=mac) (next:=value) (suffix:=codeWord r.bits)
    (f:=7*r.bits.length+3) t m 1 true (r.start-pos) constants (by decide) constants.2.1 num
    (by omega) (fun u mu fs qr eff => by
      have offset : readings u 20=readings t 20+(1+(codeWord (r.start-pos).bits).length) := by
        simpa [NatState.ofWords,Nat.add_comm 1] using eff.cursor
      have source : readings u 14=r.source := (congrArg Fin.val (qr.keepsReg (by decide))).trans src
      have last : readings u 15=r.source+r.bits.length := (congrArg Fin.val (qr.keepsReg (by decide))).trans past
      have disj := split_apart apart
      apply value_run u mu r.bits (keeps_constants qr (by decide) (by decide) (by decide) constants)
        (by omega)
      · rw [source]
        apply eff.source _ input
        simpa [dst,Nat.add_comm 1] using disj.1
      · simpa [source,offset,dst] using disj.2
      · omega)
  obtain ⟨fs,u,mu,g,hg,effect⟩ := pref
  refine ⟨_,u,mu,q.seq g,?_,(congrArg Fin.val (g.keepsReg (by decide))).trans ptr,
    (congrArg Fin.val (g.keepsReg (by decide))).trans logical',?_⟩
  · change traceCost es ≤ 9 at hq
    rw [show traceCost (es++fs)=traceCost es+traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    omega
  · exact ⟨effect.cursor.trans (congrArg (·+_) dst),effect.memory.trans (congrArg (fun d => putDigits _ d _) dst)⟩

end RoutingISA.SparseExterior.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorNativeTail
section
/-! # The terminal zero run and the unquoted private report suffix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Native

open VPVNP.BurstRAM CellPacketEncode RationalHitting.StackLanguage

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The raw report tail is read at its actual address, after encoding the
last omitted run in a number of instructions linear in its binary size. -/
theorem finish_run (s : Bank w) (m : Memory w) (width pos tailBase : ℕ) (tail : List Bool)
    (const : Constants (readings s)) (hWidth : readings s 23=width) (hPos : readings s 26=pos)
    (hBase : readings s 24=tailBase) (hLen : readings s 25=tail.length)
    (ordered : pos ≤ width) (tailFit : tailBase+tail.length<2^w)
    (input : CompactWrite.Source m tailBase tail)
    (apart : CompactWrite.Disjoint tailBase tail.length (readings s 20)
      (1+(codeWord (width-pos).bits).length+tail.length))
    (dstFit : readings s 20+1+(codeWord (width-pos).bits).length+tail.length<2^w) :
    BoundedRun pub mac finish s m (11+11*(width-pos).bits.length+7*tail.length)
      (Output (.ofWords s m) (encode width tail pos [])) := by
  have fit : loadTail.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config:={decide:=true}) [loadTail,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits,
      hBase,hLen,hWidth,hPos,tailFit,ordered]
  obtain ⟨es,t,q,hq,eq⟩ := loadTail.runReadOnly pub mac m s fit
  have regs : readings t 14=tailBase ∧ readings t 15=tailBase+tail.length ∧ readings t 16=width-pos := by
    simp (config:={decide:=true}) [eq,loadTail,Code.block,Code.evalNat,addressOp,hBase,hLen,hWidth,hPos]
  obtain ⟨src,past,num⟩ := regs
  have constants := keeps_constants q (by decide) (by decide) (by decide) const
  have dst : readings t 20=readings s 20 := congrArg Fin.val (q.keepsReg (by decide))
  have pref := prefix_then (pub:=pub) (mac:=mac) (next:=CellPacketCopy.copy false) (suffix:=tail)
    (f:=7*tail.length+1) t m 0 false (width-pos) constants (by decide) constants.1 num
    (by omega) (fun u mu fs qr eff => by
      have offset : readings u 20=readings t 20+(1+(codeWord (width-pos).bits).length) := by
        simpa [NatState.ofWords,Nat.add_comm 1] using eff.cursor
      have source : readings u 14=tailBase := (congrArg Fin.val (qr.keepsReg (by decide))).trans src
      have last : readings u 15=tailBase+tail.length := (congrArg Fin.val (qr.keepsReg (by decide))).trans past
      have disj := split_apart apart
      have bits := eff.source (by simpa [dst,Nat.add_comm 1] using disj.1) input
      apply (CellPacketCopy.copy_run (pub:=pub) (macros:=mac) false u mu tail
        (keeps_constants qr (by decide) (by decide) (by decide) constants) (by omega)
        (fun i => by rw [source]; exact bits i i.isLt) ?_ ?_).mono le_rfl
        (fun z h => ⟨h.2.2.1,h.2.2.2⟩)
      · change CompactWrite.Disjoint (readings u 14) tail.length (readings u 20) tail.length
        simpa [source,offset,dst] using disj.2
      · change readings u 20+tail.length<2^w
        omega)
  obtain ⟨fs,u,mu,g,hg,effect⟩ := pref
  refine ⟨_,u,mu,q.seq g,?_,?_⟩
  · change traceCost es ≤ 3 at hq
    rw [show traceCost (es++fs)=traceCost es+traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    omega
  · exact ⟨effect.cursor.trans (congrArg (·+_) dst),effect.memory.trans (congrArg (fun d => putDigits _ d _) dst)⟩

end RoutingISA.SparseExterior.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorNativeLayout
section
/-! # Physical descriptor and source invariants for the exterior pass -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Native

open VPVNP.BurstRAM RationalHitting.StackLanguage

/-- True initial source rows and bits, checked at their absolute addresses. -/
structure Stored {w : ℕ} (m : Memory w) (table tailBase : ℕ) (ss : List Span) (tail : List Bool) : Prop where
  rows : ∀ i : Fin ss.length, Row m (table+3*i.val) ss[i]
  sources : ∀ r ∈ ss, r.Reads m
  reports : CompactWrite.Source m tailBase tail

/-- All real source addresses and exclusive output cursors fit. Each input
interval is disjoint from the complete compact destination. -/
structure Room (w table tailBase dst outLen : ℕ) (ss : List Span) (tail : List Bool) : Prop where
  tableFits : table+3*ss.length<2^w
  sourcesFit : ∀ r ∈ ss, r.source+r.bits.length<2^w
  reportFits : tailBase+tail.length<2^w
  outputFits : dst+outLen<2^w
  tableApart : CompactWrite.Disjoint table (3*ss.length) dst outLen
  sourcesApart : ∀ r ∈ ss, CompactWrite.Disjoint r.source r.bits.length dst outLen
  reportApart : CompactWrite.Disjoint tailBase tail.length dst outLen

/-- The serialized contribution of one interval before the remaining list. -/
def recordBits (pos : ℕ) (r : Span) : List Bool :=
  true :: (codeWord (r.start-pos).bits ++ codeWord r.bits)

theorem record_length (pos : ℕ) (r : Span) :
    (recordBits pos r).length=1+(codeWord (r.start-pos).bits).length+(codeWord r.bits).length := by
  simp only [recordBits,List.length_cons,List.length_append]; omega

theorem encode_cons (width pos : ℕ) (tail : List Bool) (r : Span) (ss : List Span) :
    encode width tail pos (r::ss)=recordBits pos r++encode width tail r.stop ss := by
  simp only [encode,recordBits,List.cons_append,List.append_assoc]

/-- Removing the first descriptor and its serialized prefix preserves all address bounds. -/
theorem Room.next {w table tb dst k l : ℕ} {r : Span} {ss : List Span} {tail : List Bool}
    (room : Room w table tb dst (k+l) (r::ss) tail) : Room w (table+3) tb (dst+k) l ss tail := by
  have ht := room.tableFits
  simp only [List.length_cons,Nat.mul_succ] at ht
  refine ⟨by omega,fun x hx => room.sourcesFit x (.tail _ hx),room.reportFits,?_,?_,
    fun x hx => (split_apart (room.sourcesApart x (.tail _ hx))).2,(split_apart room.reportApart).2⟩
  · have := room.outputFits
    omega
  · have sep := (split_apart room.tableApart).2
    simp only [List.length_cons,Nat.mul_succ,CompactWrite.Disjoint] at sep ⊢
    omega

theorem Output.unchanged_at {u z : NatState} {bs : List Bool} (effect : Output u bs z)
    {a n j : ℕ} (apart : CompactWrite.Disjoint a n (u.reg 20) bs.length) (lo : a ≤ j) (hi : j<a+n) :
    z.mem j=u.mem j := by
  rw [effect.memory,CellPacketEncode.putDigits_outside _ _ _ _ (by rcases apart with h | h <;> omega)]

/-- Every remaining triple, its original live source, and the raw suffix
survive the exact physical prefix writes. -/
theorem Stored.next {w table tb k : ℕ} {s t : Bank w} {m mt : Memory w} {r : Span} {ss : List Span}
    {tail prefixBits : List Bool} (stored : Stored m table tb (r::ss) tail)
    (room : Room w table tb (readings s 20) (prefixBits.length+k) (r::ss) tail)
    (effect : Output (.ofWords s m) prefixBits (.ofWords t mt)) : Stored mt (table+3) tb ss tail := by
  refine ⟨?_,fun x hx => effect.source (split_apart (room.sourcesApart x (.tail _ hx))).1
    (stored.sources x (.tail _ hx)),effect.source (split_apart room.reportApart).1 stored.reports⟩
  intro i
  have head : Row m (table+3+3*i.val) ss[i] := by
    simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_comm 3] using stored.rows i.succ
  have saved (j : ℕ) (hj : j<3) : readings mt (table+3+3*i.val+j)=readings m (table+3+3*i.val+j) := by
    apply effect.unchanged_at (split_apart room.tableApart).1
    · omega
    · have bound := i.isLt
      simp only [List.length_cons,Nat.mul_succ]
      omega
  exact ⟨(saved 0 (by decide)).trans head.logical,(saved 1 (by decide)).trans head.physical,
    (saved 2 (by decide)).trans head.length⟩

/-- The exclusive end of every ordered prefix stays in the declared logical bank. -/
theorem ordered_bound {width pos : ℕ} {ss : List Span} (ordered : Ordered width pos ss) : pos ≤ width := by
  induction ss generalizing pos with
  | nil => exact ordered
  | cons r rs ih => exact ordered.1.trans ((Nat.le_add_right ..).trans (ih ordered.2))

end RoutingISA.SparseExterior.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorNativeRun
section
/-! # Complete execution of the sparse exterior writer on a real cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Native

open VPVNP.BurstRAM CellPacketEncode RationalHitting.StackLanguage

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Cost for the loop and its terminal case. No term is proportional to the
logical width of an omitted interval. -/
def ticks (w : ℕ) (ss : List Span) (tail : List Bool) :=
  (20+11*w)*(ss.length+1)+7*(ss.map fun r => r.bits.length).sum+7*tail.length

private theorem scan_run (s : Bank w) (m : Memory w) (table width pos tb : ℕ) (ss : List Span) (tail : List Bool)
    (const : Constants (readings s)) (ptr : readings s 21=table) (past : readings s 22=table+3*ss.length)
    (logical : readings s 26=pos) (dense : readings s 23=width)
    (base : readings s 24=tb) (len : readings s 25=tail.length) (ordered : Ordered width pos ss)
    (stored : Stored m table tb ss tail)
    (room : Room w table tb (readings s 20) (encode width tail pos ss).length ss tail) :
    BoundedRun pub mac (.seq (.whileLt 21 22 span) finish) s m (ticks w ss tail)
      (Output (.ofWords s m) (encode width tail pos ss)) := by
  have bound : width<2^w := dense ▸ (s 23).isLt
  induction ss generalizing s m table pos with
  | nil =>
    have sep : CompactWrite.Disjoint tb tail.length (readings s 20)
        (1+(codeWord (width-pos).bits).length+tail.length) := by
      simpa [encode,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using room.reportApart
    have fit := room.outputFits
    simp only [encode,List.length_cons,List.length_append] at fit
    obtain ⟨es,t,mt,g,hg,effect⟩ := finish_run (pub:=pub) (mac:=mac) s m width pos tb tail
      const dense logical base len ordered room.reportFits stored.reports sep (by omega)
    have guard : ¬s 21 < s 22 := by change ¬readings s 21 < readings s 22; simp [ptr,past]
    refine ⟨_,t,mt,(Runs.whileDone guard).seq g,?_,effect⟩
    change 1+traceCost es ≤ ticks w [] tail
    have bits : (width-pos).bits.length ≤ w := Nat.size_eq_bits_len _ ▸
      Nat.size_le.mpr ((Nat.sub_le width pos).trans_lt bound)
    simp only [ticks,List.length_nil,Nat.zero_add,Nat.mul_one,List.map_nil,List.sum_nil,Nat.mul_zero,Nat.add_zero]
    omega
  | cons r rs ih =>
    let first := recordBits pos r
    let rest := encode width tail r.stop rs
    have split : encode width tail pos (r::rs)=first++rest := encode_cons ..
    rw [split,List.length_append] at room
    have tab := room.tableFits
    have source := stored.sources r List.mem_cons_self
    have after := ordered_bound ordered.2
    have row : Row m table r := by simpa using stored.rows ⟨0,by simp⟩
    have sep := (split_apart (room.sourcesApart r List.mem_cons_self)).1
    have fit := room.outputFits
    have hfirst : first.length=1+(codeWord (r.start-pos).bits).length+(codeWord r.bits).length := record_length ..
    rw [hfirst] at sep fit
    simp only [List.length_cons,Nat.mul_succ] at tab past
    obtain ⟨es,t,mt,g,hg,pointer,position,effect⟩ := span_run (pub:=pub) (mac:=mac) s m r table pos
      const ptr logical row ordered.1 source (by omega) (room.sourcesFit r List.mem_cons_self)
      (after.trans_lt bound) sep (by omega)
    have output : Output (.ofWords s m) first (.ofWords t mt) := effect
    have cursor : readings t 20=readings s 20+first.length := output.cursor
    have carry (j : Reg) (hj : span.keeps j=true) : readings t j=readings s j := congrArg Fin.val (g.keepsReg hj)
    have room' : Room w (table+3) tb (readings t 20) rest.length rs tail := cursor ▸ room.next
    have past' : readings t 22=table+3+3*rs.length := by rw [carry 22 (by decide),past]; omega
    obtain ⟨fs,u,mu,remaining,hr,more⟩ := ih t mt (table+3) r.stop
      (keeps_constants g (by decide) (by decide) (by decide) const) pointer past' position
      ((carry 23 (by decide)).trans dense) ((carry 24 (by decide)).trans base)
      ((carry 25 (by decide)).trans len) ordered.2 (stored.next room output) room'
    have bits : (r.start-pos).bits.length ≤ w := Nat.size_eq_bits_len _ ▸ Nat.size_le.mpr
      ((Nat.sub_le ..).trans_lt ((Nat.le_add_right r.start r.bits.length).trans_lt (after.trans_lt bound)))
    have guard : s 21<s 22 := show readings s 21<readings s 22 by omega
    cases remaining with
    | atom hc _ _ => contradiction
    | @seq _ _ _ _ vs _ _ ws _ _ before last =>
      refine ⟨_,_,_,(Runs.whileStep guard g before).seq last,?_,split ▸ output.append more⟩
      rw [show traceCost (_++ws)=traceCost _+traceCost ws from VPVNP.RAMBuckets.cost_append ..]
      change 1+traceCost (es++vs)+traceCost ws ≤ _
      rw [show traceCost (es++vs)=traceCost es+traceCost vs from VPVNP.RAMBuckets.cost_append ..]
      rw [show traceCost (vs++ws)=traceCost vs+traceCost ws from VPVNP.RAMBuckets.cost_append ..] at hr
      simp only [ticks,List.length_cons,List.map_cons,List.sum_cons,Nat.mul_succ,Nat.mul_add] at hr ⊢
      omega

/-- The full program reads the actual sorted three-word table, serializes only
its live bits, and appends the raw report suffix. The output cursor is exactly
the exclusive end of the encoded exterior. -/
theorem write_run (s : Bank w) (m : Memory w) (table width tb : ℕ) (ss : List Span) (tail : List Bool)
    (wide : 2<2^w) (ptr : readings s 21=table) (past : readings s 22=table+3*ss.length)
    (dense : readings s 23=width) (base : readings s 24=tb) (len : readings s 25=tail.length)
    (ordered : Ordered width 0 ss) (stored : Stored m table tb ss tail)
    (room : Room w table tb (readings s 20) (encode width tail 0 ss).length ss tail) :
    BoundedRun pub mac write s m (4+ticks w ss tail)
      (Output (.ofWords s m) (encode width tail 0 ss)) := by
  have safe : initRegs.safeReadOnly w (readings pub) (readings m) (readings s) := by
    change (0 < 2^w ∧ 1 < 2^w ∧ 2 < 2^w ∧ 0 < 2^w)
    omega
  obtain ⟨es,t,g,hg,regs⟩ := initRegs.runReadOnly pub mac m s safe
  have carry (j : Reg) (hj : initRegs.keeps j=true) : readings t j=readings s j := congrArg Fin.val (g.keepsReg hj)
  have state : Constants (readings t) ∧ readings t 26=0 := by
    simp (config:={decide:=true}) [Constants,regs,initRegs,Code.block,Code.evalNat]
  have dst := carry 20 (by decide)
  obtain ⟨fs,z,mz,q,hq,out⟩ := scan_run (pub:=pub) (mac:=mac) t m table width 0 tb ss tail state.1
    ((carry 21 (by decide)).trans ptr) ((carry 22 (by decide)).trans past) state.2
    ((carry 23 (by decide)).trans dense) ((carry 24 (by decide)).trans base)
    ((carry 25 (by decide)).trans len) ordered stored (dst ▸ room)
  exact ⟨_,z,mz,g.seq q,(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add hg hq),
    ⟨out.cursor.trans (congrArg (·+_) dst),out.memory.trans (congrArg (fun d => putDigits _ d _) dst)⟩⟩

end RoutingISA.SparseExterior.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketCopyHeaderLoop
section
/-! # Reading a little-endian length field on the physical team machine

The descending source cursor addresses the most significant unread digit. The
accumulator at that cursor is the length divided by the corresponding power of two.
Thus every intermediate integer is at most the final payload length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacketCopy

open VPVNP.BurstRAM CellPacketEncode

/-- One backwards step reads the next bit and appends it to the accumulator. -/
def headerStep : Code := .block [.binary .sub 21 21 1, .load 16 21,
  .binary .add 22 22 22, .binary .add 22 22 16]

/-- A length scan writes only the data temporary, backwards cursor and accumulator. -/
def HeaderFixed (s t : Reg → ℕ) : Prop := ∀ j, j ≠ 16 → j ≠ 21 → j ≠ 22 → t j = s j

private theorem next_digit (n k : ℕ) :
    n / 2^(k+1) + n / 2^(k+1) + (n.testBit k).toNat = n / 2^k := by
  have bit : (n.testBit k).toNat = n / 2^k % 2 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases h : n / 2^k % 2 = 1 <;> simp [h]
    omega
  rw [bit, pow_succ, ← Nat.div_div_eq_div_mul]
  omega

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem headerStep_run (s : Bank w) (m : Memory w) (n k : ℕ)
    (c : readings s 1 = 1) (cursor : readings s 21 = readings s 14 + (k+1))
    (acc : readings s 22 = n / 2^(k+1))
    (source : readings m (readings s 14 + k) = (n.testBit k).toNat) (fit : n < 2^w) :
    BoundedRun pub macros headerStep s m 4 (fun z => HeaderFixed (readings s) z.reg ∧
      z.reg 21 = readings s 14 + k ∧ z.reg 22 = n / 2^k ∧ z.mem = readings m) := by
  have cur : readings s 21 - readings s 1 = readings s 14 + k := by omega
  have subfit : readings s 1 ≤ readings s 21 := by omega
  have add := next_digit n k
  have small := (Nat.div_le_self n (2^k)).trans_lt fit
  have safe : headerStep.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [headerStep, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp, NatState.ofWords,
      cur, subfit, acc, source, add, small]
    omega
  apply (headerStep.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  refine ⟨fun j h16 h21 h22 => ?_, ?_, ?_, rfl⟩ <;>
    simp (config := {decide := true}) [headerStep, Code.block, Code.fixedEval, Code.evalNat,
      NatState.ofWords, addressOp, *]

/-- Starting at offset `k` with the upper digits already read, the loop loads precisely
those `k` remaining digits and returns the full length without modifying memory. -/
theorem headerLoop_run (s : Bank w) (m : Memory w) (n k : ℕ)
    (one : readings s 1 = 1) (cursor : readings s 21 = readings s 14 + k)
    (acc : readings s 22 = n / 2^k) (fit : n < 2^w)
    (source : ∀ i : Fin k, readings m (readings s 14 + i.val) = (n.testBit i.val).toNat) :
    BoundedRun pub macros (.whileLt 14 21 headerStep) s m (5*k+1) (fun z =>
      HeaderFixed (readings s) z.reg ∧ z.reg 22 = n ∧ z.mem = readings m) := by
  induction k generalizing s m with
  | zero =>
    have same : readings s 21 = readings s 14 := by simpa using cursor
    apply loop_done (show ¬ s 14 < s 21 from not_lt_of_ge same.le)
    exact ⟨fun _ _ _ _ => rfl, by simpa [NatState.ofWords] using acc, rfl⟩
  | succ k ih =>
    obtain ⟨es,t,mt,body,cost,regs,cur,acc',hm⟩ := headerStep_run (pub := pub) (macros := macros)
      s m n k one cursor acc (source ⟨k, by omega⟩) fit
    have hs : readings t 14 = readings s 14 := regs 14 (by decide) (by decide) (by decide)
    change readings t 21 = readings s 14 + k at cur
    change readings mt = readings m at hm
    obtain ⟨fs,z,mz,loop,cost',regs',total,mem⟩ := ih t mt
      ((regs 1 (by decide) (by decide) (by decide)).trans one) (by rw [hs,cur]) acc'
      (fun i => by rw [hm,hs]; exact source i.castSucc)
    refine ⟨_,z,mz,.whileStep (show readings s 14 < readings s 21 by omega) body loop, ?_,
      fun j a b c => (regs' j a b c).trans (regs j a b c), total, mem.trans hm⟩
    change 1 + traceCost (es ++ fs) ≤ _
    rw [show traceCost (es ++ fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    omega

end RoutingISA.CellPacketCopy

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketCopyHeader
section
/-! # Native opaque-payload header decoder

The two output registers delimit precisely the payload whose length was encoded
in the preceding field. They can be passed directly to the bit-slice copier.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacketCopy

open VPVNP.BurstRAM CellPacketEncode

private def headerInit : Code := .seq (.copy 21 15) (.copy 22 0)
private def headerFinish : Code := .seq (.copy 14 15) (.binary .add 15 15 22)

/-- Parse a little-endian length field and replace its address pair by the payload address pair. -/
def header : Code := .seq headerInit (.seq (.whileLt 14 21 headerStep) headerFinish)

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Every address in the header is a physical Boolean-valued word. With the exclusive
payload end fitting the bank width, this fragment reads the length and installs both
payload cursors. It leaves the destination, protected frame registers and memory intact. -/
theorem headerRun (s : Bank w) (m : Memory w) (H n : ℕ) (c : Constants (readings s))
    (stop : readings s 15 = readings s 14 + H)
    (source : ∀ i : Fin H, readings m (readings s 14 + i.val) = (n.testBit i.val).toNat)
    (fitsHeader : n < 2^H) (fit : readings s 15 + n < 2^w) :
    BoundedRun pub macros header s m (10*H+6) (fun z =>
      (∀ j, j ≠ 14 → j ≠ 15 → j ≠ 16 → j ≠ 21 → j ≠ 22 → z.reg j = readings s j) ∧
      z.reg 14 = readings s 15 ∧ z.reg 15 = readings s 15 + n ∧ z.mem = readings m) := by
  obtain ⟨es,t,mt,init,cost,he⟩ := headerInit.runFixed pub macros s m ⟨trivial,trivial⟩
  have ht := congrArg NatState.reg he
  have hm := congrArg NatState.mem he
  change readings mt = readings m at hm
  have fixed (j : Reg) (a : j ≠ 21) (b : j ≠ 22) : readings t j = readings s j := by
    simpa [headerInit, Code.fixedEval, Code.evalNat, NatState.ofWords, a,b] using congrFun ht j
  have hsrc := fixed 14 (by decide) (by decide)
  have h21 : readings t 21 = readings s 15 := by
    simpa (config := {decide := true}) [headerInit, Code.fixedEval, Code.evalNat, NatState.ofWords] using congrFun ht 21
  have h22 : readings t 22 = 0 := by
    simpa (config := {decide := true}) [headerInit, Code.fixedEval, Code.evalNat, NatState.ofWords, c.1] using congrFun ht 22
  obtain ⟨fs,u,mu,loop,cost',regs,hu,mem⟩ := headerLoop_run (pub := pub) (macros := macros) t mt n H
    ((fixed 1 (by decide) (by decide)).trans c.2.1) (by rw [hsrc,h21,stop])
    (by rw [Nat.div_eq_of_lt fitsHeader,h22]) (by omega)
    (fun i => by rw [hm,hsrc]; exact source i)
  change readings u 22 = n at hu
  have hu15 : readings u 15 = readings s 15 := (regs 15 (by decide) (by decide) (by decide)).trans
    (fixed 15 (by decide) (by decide))
  have safe : headerFinish.fixedSafe w (readings pub) (.ofWords u mu) := by
    simpa (config := {decide := true}) [headerFinish, Code.fixedSafe, Code.fixedEval, Code.safeReadOnly,
      Code.evalNat, addressOpFits, NatState.ofWords, hu15,hu] using fit
  obtain ⟨gs,z,mz,finish,cost'',hz⟩ := headerFinish.runFixed pub macros u mu safe
  have rz := congrArg NatState.reg hz
  refine ⟨_,z,mz,init.seq (loop.seq finish), ?_, fun j a b d e f => ?_, ?_, ?_, ?_⟩
  · rw [show traceCost (es ++ (fs ++ gs)) = traceCost es + traceCost (fs ++ gs) from VPVNP.RAMBuckets.cost_append ..,
      show traceCost (fs ++ gs) = traceCost fs + traceCost gs from VPVNP.RAMBuckets.cost_append ..]
    change traceCost es ≤ 2 at cost
    change traceCost gs ≤ 2 at cost''
    omega
  · have r : readings z j = readings u j := by
      simpa [headerFinish, Code.fixedEval, Code.evalNat, NatState.ofWords, a,b] using congrFun rz j
    exact (r.trans (regs j d e f)).trans (fixed j e f)
  · simpa (config := {decide := true}) [headerFinish, Code.fixedEval, Code.evalNat,
      NatState.ofWords, hu15] using congrFun rz 14
  · simpa (config := {decide := true}) [headerFinish, Code.fixedEval, Code.evalNat,
      NatState.ofWords, addressOp, hu15,hu] using congrFun rz 15
  · exact (congrArg NatState.mem hz).trans (mem.trans hm)

end RoutingISA.CellPacketCopy

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketLoad
section
/-! # Native reading of a three-word sparse cell descriptor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM CellPacketEncode

/-- The table opcode distinguishing natural-word and opaque-site ranges. -/
def Chunk.kind : Chunk → ℕ | .words .. => 0 | .box .. => 1

/-- Physical base of this range in the team memory. -/
def Chunk.base : Chunk → ℕ | .words a _ | .box a _ _ => a

/-- The public count field denotes words or length-header bits. -/
def Chunk.count : Chunk → ℕ | .words _ xs => xs.length | .box _ h _ => h

/-- The scalar descriptor's exclusive input end is within the declared total input extent. -/
theorem Chunk.count_end_le (c : Chunk) : c.base+c.count ≤ c.endSource := by
  cases c <;> simp [Chunk.base, Chunk.count, Chunk.endSource]

/-- The packet loop retains the stop register, external input range, scratch and burst bases,
and the fixed arithmetic constants. Register 2 is the advancing directory cursor. -/
def Persistent (a b : Reg → ℕ) : Prop :=
  ∀ i : Reg, (i.val ≤ 9 ∧ i ≠ 2) ∨ i = 18 → b i = a i

theorem Persistent.trans {a b c : Reg → ℕ} (f : Persistent a b) (g : Persistent b c) :
    Persistent a c := fun i hi => (g i hi).trans (f i hi)

/-- The integer zero, one and two are invariant under a persistent-register update. -/
theorem Persistent.constants {a b : Reg → ℕ} (h : Persistent a b) (hc : Constants a) : Constants b :=
  ⟨(h 0 (by decide)).trans hc.1, (h 1 (by decide)).trans hc.2.1, (h 18 (by decide)).trans hc.2.2⟩

/-- The word and bit emitters retain all persistent packet controls. -/
theorem persistent_of_fixed {a b : Reg → ℕ} (h : Fixed a b) : Persistent a b := by
  intro i hi
  have small : i.val ≤ 9 ∨ i = 18 := hi.imp And.left id
  apply h <;> intro he <;> subst i <;> norm_num at small

/-- Read kind, source and length from consecutive table cells. The source end in register
15 is computed from the count; for a private box this is the end of the length header. -/
def loadChunk : Code := .block [
  .load 10 2, .binary .add 2 2 1, .load 14 2, .binary .add 2 2 1,
  .load 15 2, .binary .add 2 2 1, .binary .add 15 14 15]

/-- Execute the descriptor reads with the actual initialized shared memory and preserve
the packet writer's destination cursor. -/
theorem loadChunk_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (c : Chunk) (a : ℕ) (hs : readings s 2 = a)
    (const : Constants (readings s)) (row : WordsAt (readings m) a c.descriptor)
    (hdesc : a+3 < 2^w) (hsrc : c.endSource < 2^w) :
    BoundedRun pub macros loadChunk s m 7 (fun z =>
      Persistent (readings s) z.reg ∧ z.reg 2 = a+3 ∧ z.reg 10 = c.kind ∧
      z.reg 14 = c.base ∧ z.reg 15 = c.base+c.count ∧ z.reg 20 = readings s 20 ∧ z.mem = readings m) := by
  have len : c.descriptor.length = 3 := by cases c <;> rfl
  have h0 : readings m a = c.kind := by
    have h := row ⟨0,by omega⟩
    cases c <;> exact h
  have h1 : readings m (a+1) = c.base := by
    have h := row ⟨1,by omega⟩
    cases c <;> exact h
  have h2 : readings m (a+2) = c.count := by
    have h := row ⟨2,by omega⟩
    cases c <;> exact h
  have hsum := c.count_end_le.trans_lt hsrc
  have hsafe : loadChunk.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [loadChunk, Code.block, Code.fixedSafe, Code.safeReadOnly,
      Code.fixedEval, Code.evalNat, addressOpFits, addressOp, NatState.ofWords,
      hs, const.2.1, h1, h2]
    omega
  apply (loadChunk.runFixed pub macros s m hsafe).mono (by decide)
  rintro z rfl
  constructor
  · intro i hi
    have n2 : i ≠ 2 := by rcases hi with h | rfl; exact h.2; decide
    have n10 : i ≠ 10 := by rcases hi with h | rfl; intro e; subst i; norm_num at h; decide
    have n14 : i ≠ 14 := by rcases hi with h | rfl; intro e; subst i; norm_num at h; decide
    have n15 : i ≠ 15 := by rcases hi with h | rfl; intro e; subst i; norm_num at h; decide
    simp [loadChunk, Code.block, Code.fixedEval, Code.evalNat, NatState.ofWords, n2, n10, n14, n15]
  · simp (config := {decide := true}) [loadChunk, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, NatState.ofWords, hs, const.2.1, h0, h1, h2]

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI
end
