-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0263x1
import OAI.Fused.B0263x0
import OAI.Fused.B0255x3
import OAI.Fused.B0224x1
import OAI.Fused.B0208
import OAI.Fused.B0233x0
import OAI.Fused.B0222
import Mathlib.Algebra.BigOperators.Intervals
import OAI.Computability.BorderVNP.RoutingISAFiniteScalarCall
import OAI.Fused.B0221
import OAI.Fused.B0239
import OAI.Fused.B0223

-- SOURCE OAI.Computability.BorderVNP.CellPacketDispatch
section
/-! # Dispatch of sparse cell sources in the physical word machine -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM CellPacketEncode

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- A public word range is encoded in place. A private box length is decoded from
the actual received header before copying the opaque payload. -/
def dispatch : Code := .ifEq 10 0 (encoder true) (.seq CellPacketCopy.header (CellPacketCopy.copy true))

/-- The full native iteration first obtains its three-word descriptor. -/
def oneChunk : Code := .seq loadChunk dispatch

/-- Shared postcondition of the public encoder and private box reader. -/
def emitted (s : Bank w) (m : Memory w) (bits : List Bool) (z : NatState) : Prop :=
  Persistent (readings s) z.reg ∧ z.reg 2 = readings s 2 ∧
  z.reg 20 = readings s 20 + bits.length ∧ z.mem = putDigits (readings m) (readings s 20) bits

private theorem branch_run {s : Bank w} {m : Memory w} {x y : Reg} {a b : Code}
    {d : ℕ} {P : NatState → Prop}
    (run : BoundedRun pub macros (if s x = s y then a else b) s m d P) :
    BoundedRun pub macros (.ifEq x y a b) s m (1+d) P := by
  obtain ⟨es,t,mt,h,hr,hp⟩ := run
  exact ⟨_,t,mt,.ifEq h,Nat.add_le_add_left hr 1,hp⟩

private theorem header_persistent {r t : Reg → ℕ}
    (h : ∀ j, j≠14 → j≠15 → j≠16 → j≠21 → j≠22 → t j = r j) :
    Persistent r t := by
  intro i hi
  have small : i.val ≤ 9 ∨ i=18 := hi.imp And.left id
  apply h <;> intro he <;> subst i <;> norm_num at small

/-- Execute one selected encoder, deriving the source length of a private range
entirely from its RAM contents. -/
theorem dispatch_run (c : Chunk) (s : Bank w) (m : Memory w) (hc : Constants (readings s))
    (kind : readings s 10 = c.kind) (base : readings s 14 = c.base)
    (stop : readings s 15 = c.base + c.count) (input : c.Stored (readings m))
    (apart : c.endSource ≤ readings s 20) (fit : readings s 20 + (tags true c.bits).length < 2^w) :
    BoundedRun pub macros dispatch s m (c.work w) (emitted s m (tags true c.bits)) := by
  cases c with
  | words a xs =>
    have eq : s 10 = s 0 := Fin.ext (kind.trans hc.1.symm)
    have run := encoder_run (pub := pub) (macros := macros) true xs a (readings s 20) s m hc base stop rfl
      (fun i hi => input ⟨i,hi⟩) (.inl apart) fit
    unfold dispatch
    apply (branch_run (x := 10) (y := 0) (b := .seq CellPacketCopy.header (CellPacketCopy.copy true))
      (by simpa [eq] using run)).mono
    · simp only [Chunk.work]; nlinarith
    · intro z h
      exact ⟨persistent_of_fixed h.fixed, h.fixed 2 (by decide) (by decide) (by decide) (by decide),
        h.destination,h.memory⟩
  | box a H bs =>
    have neq : s 10 ≠ s 0 := fun he => Nat.one_ne_zero (kind.symm.trans ((congrArg Fin.val he).trans hc.1))
    have s14 : readings s 14 = a := base
    have s15 : readings s 15 = a+H := stop
    change readings s 20 + (tags true bs).length < 2^w at fit
    have endLe : a+H+bs.length ≤ readings s 20 := apart
    obtain ⟨fitHeader,head,body⟩ := input
    have run := CellPacketCopy.headerRun (pub := pub) (macros := macros) s m H bs.length hc
      (by rw [s14,s15]) (by simpa only [s14] using head) fitHeader
      (by have h := (s 20).isLt; change readings s 20 < 2^w at h; omega)
    have both := run.seq (Q := emitted s m (tags true bs)) (t := 7*bs.length+1) (b := CellPacketCopy.copy true)
      (fun t mt ⟨fix,t14,t15,mem⟩ => by
        change readings mt = readings m at mem
        change readings t 14 = readings s 15 at t14
        change readings t 15 = readings s 15 + bs.length at t15
        have per := header_persistent fix
        have t20 : readings t 20 = readings s 20 := fix 20 (by decide) (by decide) (by decide) (by decide) (by decide)
        have copy := CellPacketCopy.copy_run (pub := pub) (macros := macros) true t mt bs (per.constants hc)
          (by rw [t15,t14]) (by simpa only [mem,t14,s15] using body)
          (.inl (by simpa only [t14,s15,t20] using endLe)) (by simpa only [t20] using fit)
        apply copy.mono le_rfl
        rintro z ⟨fixed,_,dst,out⟩
        refine ⟨per.trans (persistent_of_fixed fixed),?_,?_,?_⟩
        · exact (fixed 2 (by decide) (by decide) (by decide) (by decide)).trans
            (fix 2 (by decide) (by decide) (by decide) (by decide) (by decide))
        · simpa only [t20] using dst
        · simpa only [mem,t20] using out)
    unfold dispatch
    apply (branch_run (x := 10) (y := 0) (a := encoder true) (by simpa [neq] using both)).mono
    · simp only [Chunk.work]; omega
    · exact fun _ h => h

/-- Actual RAM descriptor load and both data-source cases under one cost bound. -/
theorem oneChunk_run (c : Chunk) (s : Bank w) (m : Memory w) (a : ℕ)
    (cursor : readings s 2 = a) (hc : Constants (readings s)) (row : WordsAt (readings m) a c.descriptor)
    (input : c.Stored (readings m)) (endDesc : a+3 < 2^w) (apart : c.endSource ≤ readings s 20)
    (fit : readings s 20 + (tags true c.bits).length < 2^w) :
    BoundedRun pub macros oneChunk s m (7+c.work w) (fun z =>
      Persistent (readings s) z.reg ∧ z.reg 2 = a+3 ∧ z.reg 20 = readings s 20 + (tags true c.bits).length ∧
      z.mem = putDigits (readings m) (readings s 20) (tags true c.bits)) := by
  apply (loadChunk_run pub macros s m c a cursor hc row endDesc (apart.trans_lt (s 20).isLt)).seq
  rintro t mt ⟨per,cur,kind,src,stop,dst,mem⟩
  change readings t 20 = readings s 20 at dst
  change readings mt = readings m at mem
  apply (dispatch_run (pub := pub) (macros := macros) c t mt (per.constants hc) kind src stop
    (mem ▸ input) (dst ▸ apart) (dst ▸ fit)).mono le_rfl
  rintro z ⟨hp,hc,hd,hm⟩
  exact ⟨per.trans hp,hc.trans cur,by simpa only [dst] using hd,by simpa only [mem,dst] using hm⟩

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketLoop
section
/-! # The native scan of a cell's sparse source descriptors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM CellPacketEncode

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Scan exactly the half-open interval of descriptors for the selected cell. -/
def chunksLoop : Code := .whileLt 2 3 oneChunk

/-- Runtime for the descriptor loop, with one terminal guard and eight non-encoding
ticks per range for reading the descriptor and testing the guard. -/
def chunksCost (w : ℕ) : List Chunk → ℕ
  | [] => 1
  | c::cs => 1+(7+c.work w)+chunksCost w cs

/-- Exact memory effect of the chunk scan. -/
def chunkResult (s : Bank w) (m : Memory w) (cs : List Chunk) (a dst : ℕ) (z : NatState) : Prop :=
  Persistent (readings s) z.reg ∧ z.reg 2 = a+3*cs.length ∧
  z.reg 20 = dst+(tags true (cs.flatMap Chunk.bits)).length ∧
  z.mem = putDigits (readings m) dst (tags true (cs.flatMap Chunk.bits))

/-- Scratch writes preserve a physical descriptor array that ends before the scratch. -/
theorem WordsAt.putDigits {mem : ℕ → ℕ} {a dst : ℕ} {xs : List ℕ} (h : WordsAt mem a xs)
    (bound : a+xs.length ≤ dst) (bs : List Bool) : WordsAt (putDigits mem dst bs) a xs := by
  intro i
  rw [putDigits_outside _ _ _ _ (.inl (by have := i.isLt; omega))]
  exact h i

/-- The physical word machine reads only the descriptors in this cell. Each chunk's
source is taken from memory, with the true length of each private box parsed from its
opaque header. The resulting scratch interval is the concatenated pair-tagged stream. -/
theorem chunks_run (cs : List Chunk) (s : Bank w) (m : Memory w) (a dst : ℕ)
    (hc : Constants (readings s)) (cursor : readings s 2 = a)
    (limit : readings s 3 = a+3*cs.length) (write : readings s 20 = dst)
    (table : WordsAt (readings m) a (descriptors cs))
    (source : ∀ c ∈ cs, c.Stored (readings m))
    (apart : ∀ c ∈ cs, c.endSource ≤ dst) (tableEnd : a+3*cs.length ≤ dst)
    (fit : dst+(tags true (cs.flatMap Chunk.bits)).length < 2^w) :
    BoundedRun pub macros chunksLoop s m (chunksCost w cs) (chunkResult s m cs a dst) := by
  induction cs generalizing s m a dst with
  | nil =>
    have guard : ¬ s 2 < s 3 := show ¬ readings s 2 < readings s 3 by simp [cursor,limit]
    apply loop_done guard
    simpa only [chunkResult,List.length_nil,Nat.mul_zero,Nat.add_zero,List.flatMap_nil,tags_nil,
      putDigits,NatState.ofWords] using
      (show Persistent (readings s) (readings s) ∧ readings s 2 = a ∧ readings s 20 = dst ∧ readings m = readings m
        from ⟨fun _ _ => rfl,cursor,write,rfl⟩)
  | cons c cs ih =>
    let part := tags true c.bits
    let rest := tags true (cs.flatMap Chunk.bits)
    have split : tags true ((c::cs).flatMap Chunk.bits) = part++rest := by
      simp [part,rest]
    have len : c.descriptor.length = 3 := by cases c <;> rfl
    change WordsAt (readings m) a (c.descriptor++descriptors cs) at table
    rw [split,List.length_append] at fit
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one] at limit tableEnd
    have guard : s 2 < s 3 := show readings s 2 < readings s 3 by omega
    have first := oneChunk_run (pub := pub) (macros := macros) c s m a cursor hc table.left
      (source c (by simp)) (by omega) (write ▸ apart c (by simp)) (by change readings s 20+part.length<2^w; omega)
    apply loop_step guard first
    rintro t mt ⟨per,cur,advance,mem⟩
    change readings t 2 = a+3 at cur
    change readings t 20 = readings s 20 + part.length at advance
    change readings mt = putDigits (readings m) (readings s 20) part at mem
    rw [write] at advance mem
    have end' : readings t 3 = a+3+3*cs.length := by
      change (NatState.ofWords t mt).reg 3 = _
      rw [per 3 (by decide)]; omega
    have table' : WordsAt (readings mt) (a+3) (descriptors cs) := by
      rw [mem]
      apply WordsAt.putDigits
      · simpa only [len] using table.right
      · rw [descriptors_length]; omega
    have source' : ∀ b ∈ cs, b.Stored (readings mt) := by
      intro b hb
      rw [mem]
      exact (source b (List.mem_cons_of_mem _ hb)).putDigits (apart b (List.mem_cons_of_mem _ hb)) part
    have run := ih t mt (a+3) (dst+part.length) (per.constants hc) cur end' advance table' source'
      (fun b hb => (apart b (List.mem_cons_of_mem _ hb)).trans (Nat.le_add_right _ _)) (by omega)
      (by change dst+part.length+rest.length < 2^w; omega)
    apply run.mono le_rfl
    rintro z ⟨fixed,pos,dest,out⟩
    refine ⟨per.trans fixed,?_,?_,?_⟩
    · simp only [List.length_cons,Nat.mul_add,Nat.mul_one]; omega
    · rw [split,List.length_append]
      change z.reg 20 = dst+part.length+rest.length at dest
      omega
    · rw [split,putDigits_append,←mem]
      exact out

/-- The loop charge is additive in the compact descriptors, even when their encoded
box records specify arbitrary copy multiplicities. -/
theorem chunksCost_eq (w : ℕ) (cs : List Chunk) :
    chunksCost w cs = 1+8*cs.length+(cs.map (Chunk.work w)).sum := by
  induction cs with
  | nil => simp [chunksCost]
  | cons c cs ih =>
    simp only [chunksCost,ih,List.length_cons,Nat.mul_add,Nat.mul_one,List.map_cons,List.sum_cons]
    omega

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketInitializer
section
/-! # A native sparse private-cell packet initializer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM RationalHitting.StackLanguage CellPacketEncode Packing.Directory.ISA

/-- Physical intervals of a single scheduled call together with the source interpretation. -/
structure Task where
  /-- First word of the three-word source descriptor array. -/
  descriptorBase : ℕ
  /-- First word of the external assignment bit array. -/
  externalBase : ℕ
  /-- First word of the Boolean scratch interval. -/
  scratchBase : ℕ
  /-- First packed word of the private call argument. -/
  burstBase : ℕ
  /-- Sparse input ranges in private generator order. -/
  chunks : List Chunk
  /-- External input assignment in physical stack order. -/
  external : List Bool

/-- Encoded sparse directory before the private input envelope is added. -/
def Task.packet (t : Task) : List Bool := t.chunks.flatMap Chunk.bits

/-- Complete argument of the sparse private cell, including its input assignment. -/
def Task.payload (t : Task) : List Bool := envelope t.packet t.external

/-- The exact physical packed argument returned by the writer. -/
def Task.burst (t : Task) (w : ℕ) : List (Word w) := CompactFrame.pack w t.payload

/-- Exact chronological memory effect, with scratch digits and actual burst words. -/
def Task.image {w : ℕ} (t : Task) (m : Memory w) : Memory w :=
  putWords (putWords m t.scratchBase (t.payload.map fun b => DiagonalResidueRAM.word w b.toNat))
    t.burstBase (t.burst w)

/-- Initial values of the packet initializer's nine live controls. -/
structure Task.Registers (t : Task) {w : ℕ} (s : Bank w) : Prop where
  constants : Constants (readings s)
  cursor : readings s 2 = t.descriptorBase
  stop : readings s 3 = t.descriptorBase+3*t.chunks.length
  externalBase : readings s 4 = t.externalBase
  externalLength : readings s 5 = t.external.length
  scratch : readings s 6 = t.scratchBase
  burst : readings s 7 = t.burstBase
  width : readings s 8 = w
  write : readings s 20 = t.scratchBase

/-- Source data in the scheduled team's memory before packet construction. -/
structure Task.Stored (t : Task) {w : ℕ} (m : Memory w) : Prop where
  descriptors : WordsAt (readings m) t.descriptorBase (CellPacket.descriptors t.chunks)
  chunks : ∀ c ∈ t.chunks, c.Stored (readings m)
  external : CompactWrite.Source m t.externalBase t.external

/-- Non-overlap and representability of physical machine addresses. -/
structure Task.Room (t : Task) (w : ℕ) : Prop where
  positive : 0 < w
  chunkEnd : ∀ c ∈ t.chunks, c.endSource ≤ t.scratchBase
  tableEnd : t.descriptorBase+3*t.chunks.length ≤ t.scratchBase
  externalApart : CompactWrite.Disjoint t.externalBase t.external.length t.scratchBase t.payload.length
  burstApart : CompactWrite.Disjoint t.scratchBase t.payload.length t.burstBase (t.burst w).length
  sourceFit : t.externalBase+t.external.length < 2^w
  scratchFit : t.scratchBase+t.payload.length < 2^w
  burstFit : t.burstBase+(t.burst w).length ≤ 2^w
  countFit : (t.burst w).length < 2^w

/-- Public code for a complete private-cell argument, independent of all directory data. -/
def initializer : Code := .seq chunksLoop finish

/-- Bound in source-word encoding, private one-copy descriptions, and transmitted bits. -/
def Task.cost (t : Task) (w : ℕ) : ℕ := chunksCost w t.chunks + finishCost t.packet t.external

/-- Execute the complete initializer against actual word-addressed sources. The returned
base and count are exactly the register arguments of the native private call. -/
theorem initializer_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (t : Task) (s : Bank w) (m : Memory w) (regs : t.Registers s) (src : t.Stored m) (room : t.Room w) :
    BoundedRun pub macros initializer s m (t.cost w) (fun z =>
      z.reg 5 = t.burstBase ∧ z.reg 15 = (t.burst w).length ∧ z.mem = readings (t.image m)) := by
  let pre := pairWord t.packet
  let post := [true] ++ t.external
  have eq : t.payload = pre++post := envelope_eq t.packet t.external
  have plen : t.payload.length = pre.length+post.length := by rw [eq,List.length_append]
  have fit := room.scratchFit
  rw [plen] at fit
  apply (chunks_run (pub := pub) (macros := macros) t.chunks s m t.descriptorBase t.scratchBase
    regs.constants regs.cursor regs.stop regs.write src.descriptors src.chunks room.chunkEnd room.tableEnd
    (by change t.scratchBase+pre.length<2^w; omega)).seq
  rintro s' m' ⟨per,_,cur,mem⟩
  change readings s' 20 = t.scratchBase + pre.length at cur
  change readings m' = putDigits (readings m) t.scratchBase pre at mem
  have prefixSource : CompactWrite.Source m' t.scratchBase pre := by
    intro i hi
    change readings m' (t.scratchBase+i) = _
    rw [mem]
    exact putDigits_read _ _ _ ⟨i,hi⟩
  have sep : t.externalBase + t.external.length ≤ t.scratchBase ∨
      t.scratchBase+t.payload.length ≤ t.externalBase := room.externalApart
  have ext : CompactWrite.Source m' t.externalBase t.external := by
    intro i hi
    change readings m' (t.externalBase+i) = _
    rw [mem,putDigits_outside _ _ _ _ (by omega)]
    exact src.external i hi
  have suffix : CompactWrite.Disjoint t.externalBase t.external.length (t.scratchBase+pre.length) post.length := by
    unfold CompactWrite.Disjoint; omega
  have stage : m' = putWords m t.scratchBase (pre.map fun b => DiagonalResidueRAM.word w b.toNat) :=
    funext fun i => Fin.ext (congrFun (mem.trans (putDigits_eq_putWords m t.scratchBase pre room.positive)) i)
  have run := finish_run (pub := pub) (macros := macros) s' m' t.packet t.external t.externalBase t.scratchBase
    t.burstBase room.positive (per.constants regs.constants) ((per 4 (by decide)).trans regs.externalBase)
    ((per 5 (by decide)).trans regs.externalLength) ((per 6 (by decide)).trans regs.scratch)
    ((per 7 (by decide)).trans regs.burst) ((per 8 (by decide)).trans regs.width) cur prefixSource ext
    suffix room.burstApart room.sourceFit room.scratchFit room.burstFit room.countFit
  apply run.mono le_rfl
  rintro z ⟨base,count,memory⟩
  refine ⟨base,count,?_⟩
  have join : suffixMemory m' (t.scratchBase+pre.length) t.external =
      putWords m t.scratchBase (t.payload.map fun b => DiagonalResidueRAM.word w b.toNat) := by
    rw [eq,List.map_append,putWords_append,List.length_map,←stage]
    rfl
  change z.mem = readings (putWords (suffixMemory m' (t.scratchBase+pre.length) t.external) t.burstBase (t.burst w)) at memory
  rw [join] at memory
  exact memory

/-- The burst read at the actual returned registers obtains exactly the sparse private input. -/
theorem initializer_burst {w : ℕ} {s : Bank w} {m m' : Memory w} (t : Task)
    (base : readings s 5 = t.burstBase) (count : readings s 15 = (t.burst w).length)
    (mem : readings m' = readings (t.image m)) :
    TeamRAM.previous m' (.burst (s 5).val (s 15).val) = t.burst w := by
  have eq : m' = t.image m := funext fun i => Fin.ext (congrFun mem i)
  change TeamRAM.previous m' (.burst (readings s 5) (readings s 15)) = _
  rw [base,count,eq,Task.image,CompactWrite.previous_putWords]

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATypedBatchModel
section
/-!
# A public task directory for preparing privately typed cell arguments

Each row names the chunk range, the live boundary range, the temporary bit region,
the compact output and the owner word of the final three-word call row. The caller
stores the *returned* pointer and word count into the two argument columns.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open VPVNP.BurstRAM Packing.Directory.ISA
open RationalHitting.StackLanguage

/-- Addresses and decoded contents of one task of the current team. -/
structure Task where
  /-- The actual public/private chunk initializer and its live memory interpretation. -/
  cell : CellPacket.Task
  /-- Address of the owner column in the outer call directory. -/
  callRow : ℕ

/-- Publish the returned start and word count to the directory read by the dispatch loop. -/
def Task.publish {w : ℕ} (t : Task) (m : Memory w) : Memory w :=
  Function.update (Function.update m (t.callRow+1) (DiagonalResidueRAM.word w t.cell.burstBase))
    (t.callRow+2) (DiagonalResidueRAM.word w (t.cell.burst w).length)

/-- Cumulative stores after the first tasks of this team. -/
def written {w : ℕ} (original : Memory w) (tasks : ℕ → Task) : ℕ → Memory w
  | 0 => original
  | j+1 => (tasks j).publish ((tasks j).cell.image (written original tasks j))

/-- Exact contents of the seven words consumed by a row of the task scan. -/
def Task.Stored {w : ℕ} (t : Task) (m : Memory w) (base i : ℕ) : Prop :=
  let a := base+7*i
  (m a).val=t.cell.descriptorBase ∧ (m (a+1)).val=(t.cell.descriptorBase+3*t.cell.chunks.length) ∧ (m (a+2)).val=t.cell.externalBase ∧
    (m (a+3)).val=t.cell.external.length ∧ (m (a+4)).val=t.cell.scratchBase ∧ (m (a+5)).val=t.cell.burstBase ∧
    (m (a+6)).val=t.callRow

/-- Set the independent outer cursor and constants for scanning seven-word tasks. -/
def setup : Code := .block [.constant 43 0, .constant 44 7, .constant 47 1]

/-- Fetch the seven actual parameters, then install the one-cell initializer's constants. -/
def fetch : Code := .block [
  .binary .mul 45 43 44, .binary .add 45 41 45, .load 2 45,
  .binary .add 45 45 47, .load 3 45,
  .binary .add 45 45 47, .load 4 45,
  .binary .add 45 45 47, .load 5 45,
  .binary .add 45 45 47, .load 6 45,
  .binary .add 45 45 47, .load 7 45,
  .binary .add 45 45 47, .load 46 45,
  .constant 0 0, .constant 1 1, .constant 18 2, .copy 8 40, .copy 20 6]

/-- Store the actual initializer outputs and advance the task cursor. -/
def publish : Code := .block [.binary .add 45 46 47, .store 45 5, .binary .add 45 45 47,
  .store 45 15, .binary .add 43 43 47]

/-- One physical task; the initializer is a fixed subprogram independent of the row. -/
def body : Code := .seq fetch (.seq CellPacket.initializer publish)

/-- The complete fixed scan of the current team's preparation tasks. -/
def scan : Code := .seq setup (.whileLt 43 42 body)

/-- High registers that survive each cell initializer and remain live between tasks. -/
def Ready {w : ℕ} (base count i : ℕ) (s : Bank w) : Prop :=
  (s 40).val=w ∧ (s 41).val=base ∧ (s 42).val=count ∧ (s 43).val=i ∧
    (s 44).val=7 ∧ (s 47).val=1

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATypedBatchRow
section
/-! # Fetch, initialize and publish one typed cell in the native team RAM -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem keepReady {base count i : ℕ} {s m es t mt c}
    (r : Runs pub macros c s m es t mt) (ready : Ready base count i s)
    (keep : c.keeps 40=true ∧ c.keeps 41=true ∧ c.keeps 42=true ∧ c.keeps 43=true ∧ c.keeps 44=true ∧ c.keeps 47=true) :
    Ready base count i t := by
  obtain ⟨h40,h41,h42,h43,h44,h47⟩ := keep
  simpa only [Ready,r.keepsReg h40,r.keepsReg h41,r.keepsReg h42,r.keepsReg h43,r.keepsReg h44,
    r.keepsReg h47] using ready

/-- Load the seven real initializer parameters from this local task row. -/
theorem fetch_run {base count i : ℕ} (a : Task) (s : Bank w) (m : Memory w)
    (ready : Ready base count i s) (row : a.Stored m base i) (hi : i < count)
    (space : base+7*count ≤ 2^w) :
    ∃ es t, Runs pub macros fetch s m es t m ∧ traceCost es ≤ fetch.slots ∧
      Ready base count i t ∧ a.cell.Registers t ∧ (t 46).val = a.callRow := by
  have ⟨width,b0,_,ix,stride,one⟩ := ready
  have two : 2 < 2^w := by have h := (s 44).isLt; rw [stride] at h; omega
  have positive : w ≠ 0 := by rintro rfl; simp at two
  change readings s 40 = w at width
  change readings s 41 = base at b0
  change readings s 43 = i at ix
  change readings s 44 = 7 at stride
  change readings s 47 = 1 at one
  have safe : fetch.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [fetch,Code.block,Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,
      b0,ix,stride,one]
    omega
  obtain ⟨es,t,r,c,hr⟩ := fetch.runReadOnly pub macros m s safe
  obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := row
  refine ⟨es,t,r,c,keepReady r ready (by decide),?_⟩
  have fields : readings t 0=0 ∧ readings t 1=1 ∧ readings t 18=2 ∧
      readings t 2=a.cell.descriptorBase ∧ readings t 3=a.cell.descriptorBase+3*a.cell.chunks.length ∧
      readings t 4=a.cell.externalBase ∧ readings t 5=a.cell.external.length ∧
      readings t 6=a.cell.scratchBase ∧ readings t 7=a.cell.burstBase ∧ readings t 8=w ∧
      readings t 20=a.cell.scratchBase ∧ readings t 46=a.callRow := by
    rw [hr]
    simp (config := {decide := true}) [fetch,Code.block,Code.evalNat,addressOp,
      b0,ix,stride,one,width,Nat.add_assoc,Nat.mul_comm] at a0 a1 a2 a3 a4 a5 a6 ⊢
    exact ⟨a0,a1,a2,a3,a4,a5,a4,a6⟩
  obtain ⟨h0,h1,h18,h2,h3,h4,h5,h6,h7,h8,h20,h46⟩ := fields
  exact ⟨⟨⟨h0,h1,h18⟩,h2,h3,h4,h5,h6,h7,h8,h20⟩,h46⟩

private theorem publish_run {base count i : ℕ} (a : Task) (s : Bank w) (m : Memory w)
    (ready : Ready base count i s) (hi : i < count) (fit : a.callRow+2 < 2^w)
    (row : (s 46).val=a.callRow) (dst : (s 5).val=a.cell.burstBase)
    (num : (s 15).val=(a.cell.burst w).length) :
    ∃ es t, Runs pub macros publish s m es t (a.publish m) ∧ traceCost es ≤ publish.slots ∧
      Ready base count (i+1) t := by
  obtain ⟨width,bas,ct,ix,stride,one⟩ := ready
  let u := Function.update s (45 : Reg) (BinaryOp.add.eval (s 46) (s 47))
  let z := Function.update u (45 : Reg) (BinaryOp.add.eval (u 45) (u 47))
  let last := Function.update z (43 : Reg) (BinaryOp.add.eval (z 43) (z 47))
  have a1 : (u 45).val = a.callRow+1 := by
    simp only [u,Function.update_self,BinaryOp.eval,Fin.val_add,row,one,Nat.mod_eq_of_lt (by omega : a.callRow+1 < 2^w)]
  have a2 : (z 45).val = a.callRow+2 := by
    have oneU : (u 47).val = 1 := (congrArg Fin.val (Function.update_of_ne (by decide : (47:Reg) ≠ 45) ..)).trans one
    simp only [z,Function.update_self,BinaryOp.eval,Fin.val_add,a1,oneU,Nat.mod_eq_of_lt fit]
  have v1 : u 5 = DiagonalResidueRAM.word w a.cell.burstBase := by
    rw [← dst]
    apply Fin.ext
    simp (config := {decide := true}) [u,DiagonalResidueRAM.word]
  have v2 : z 15 = DiagonalResidueRAM.word w (a.cell.burst w).length := by
    rw [← num]
    apply Fin.ext
    simp (config := {decide := true}) [u,z,DiagonalResidueRAM.word]
  have add₁ : Runs pub macros (.binary .add 45 46 47) s m [tick w] u m := .localStep m rfl rfl
  have store₁ := Runs.store pub macros 45 5 u m
  rw [a1,v1] at store₁
  let m₁ := Function.update m (a.callRow+1) (DiagonalResidueRAM.word w a.cell.burstBase)
  have add₂ : Runs pub macros (.binary .add 45 45 47) u m₁ [tick w] z m₁ := .localStep m₁ rfl rfl
  have store₂ := Runs.store pub macros 45 15 z m₁
  rw [a2,v2] at store₂
  have advance : Runs pub macros (.binary .add 43 43 47) z (a.publish m) [tick w] last (a.publish m) :=
    .localStep _ rfl rfl
  refine ⟨_,last,add₁.seq (store₁.seq (add₂.seq (store₂.seq advance))),le_rfl,?_⟩
  have room := ct ▸ (s 42).isLt
  simp (config := {decide := true}) [Ready,last,z,u,BinaryOp.eval,Fin.val_add,width,bas,ct,ix,stride,one,
    Nat.mod_eq_of_lt (by omega : i+1 < 2^w)]

/-- Execute a real directory read, a genuine fixed private-packet initializer and the
stores publishing its actual output registers. No argument pointer or count is guessed. -/
theorem body_run {base count i : ℕ} (a : Task) (s : Bank w) (m : Memory w)
    (ready : Ready base count i s) (stored : a.Stored m base i) (hi : i < count)
    (space : base+7*count ≤ 2^w) (fit : a.callRow+2 < 2^w) (data : a.cell.Stored m)
    (room : a.cell.Room w) :
    ∃ es t, Runs pub macros body s m es t (a.publish (a.cell.image m)) ∧
      traceCost es ≤ fetch.slots+a.cell.cost w+publish.slots ∧ Ready base count (i+1) t := by
  obtain ⟨gs,x,rx,cx,hx,entry,row⟩ := fetch_run (pub := pub) (macros := macros) a s m ready stored hi space
  obtain ⟨hs,y,mt,ry,cy,dst,num,mem⟩ := CellPacket.initializer_run pub macros a.cell x m entry data room
  have he : mt = a.cell.image m := funext fun k => Fin.ext (congrFun mem k)
  subst mt
  obtain ⟨fs,z,rz,cz,hz⟩ := publish_run (pub := pub) (macros := macros) a y (a.cell.image m)
    (keepReady ry hx (by decide)) hi fit
    ((congrArg Fin.val (ry.keepsReg (by decide : CellPacket.initializer.keeps 46=true))).trans row) dst num
  refine ⟨_,z,rx.seq (ry.seq rz),?_,hz⟩
  simp only [traceCost,VPVNP.RAMBuckets.cost_append] at *
  omega

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATypedBatchScan
section
/-! # Running every prepared typed cell of the current team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open VPVNP.BurstRAM Finset

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {base count : ℕ}

private theorem start (s : Bank w) (m : Memory w) (seven : 7 < 2^w)
    (width : (s 40).val=w) (table : (s 41).val=base) (length : (s 42).val=count) :
    ∃ es t, Runs pub macros setup s m es t m ∧ traceCost es ≤ setup.slots ∧ Ready base count 0 t := by
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    have hw : w ≠ 0 := by rintro rfl; simp at seven
    simp [setup,Code.block,Code.safeReadOnly]
    omega
  obtain ⟨es,t,r,h,hr⟩ := setup.runReadOnly pub macros m s safe
  refine ⟨es,t,r,h,?_⟩
  change readings t 40 = _ ∧ readings t 41 = _ ∧ readings t 42 = _ ∧ readings t 43 = _ ∧
    readings t 44 = _ ∧ readings t 47 = _
  rw [hr]
  simp (config := {decide := true}) [setup,Code.block,Code.evalNat,readings,width,table,length]

/-- Sum of fetch, private input assembly, public pointer publication and loop guard ticks. -/
def rowCharge (cost : ℕ → ℕ) (i : ℕ) := fetch.slots + cost i + publish.slots + 1

private theorem loop_run (m : Memory w) (tasks : ℕ → Task)
    (space : base+7*count ≤ 2^w)
    (rows : ∀ i < count, (tasks i).Stored (written m tasks i) base i ∧ (tasks i).callRow+2 < 2^w ∧
      (tasks i).cell.Stored (written m tasks i) ∧ (tasks i).cell.Room w)
    (i : ℕ) (le : i ≤ count) (s : Bank w) (ready : Ready base count i s) :
    ∃ es t, Runs pub macros (.whileLt 43 42 body) s (written m tasks i) es t (written m tasks count) ∧
      traceCost es ≤ (∑ j ∈ Ico i count, rowCharge (fun k => (tasks k).cell.cost w) j)+1 ∧ Ready base count count t := by
  by_cases last : i = count
  · subst i
    have guard : ¬ s 43 < s 42 := show ¬ (s 43).val < (s 42).val by rw [ready.2.2.1,ready.2.2.2.1]; omega
    exact ⟨_,s,.whileDone guard,by change 1 ≤ _; omega,ready⟩
  · have lt : i < count := by omega
    have guard : s 43 < s 42 := show (s 43).val < (s 42).val by rwa [ready.2.2.1,ready.2.2.2.1]
    obtain ⟨row,fit,data,room⟩ := rows i lt
    obtain ⟨es,u,r,h,hu⟩ := body_run (pub := pub) (macros := macros) (tasks i) s (written m tasks i) ready row lt space fit data room
    obtain ⟨fs,z,next,hn,hz⟩ := loop_run m tasks space rows (i+1) lt u hu
    refine ⟨_,z,.whileStep guard r next,?_,hz⟩
    change 1+traceCost (es++fs) ≤ _
    rw [show traceCost (es++fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..,
      sum_eq_sum_Ico_succ_bot lt]
    dsimp only [rowCharge] at hn ⊢
    omega
termination_by count-i

/-- The exact row-by-row native execution writes the true compact argument pointer
and length into each indicated call directory row at its own chronological step. -/
theorem scan_run (s : Bank w) (m : Memory w) (tasks : ℕ → Task)
    (seven : 7 < 2^w) (width : (s 40).val=w) (table : (s 41).val=base) (length : (s 42).val=count)
    (space : base+7*count ≤ 2^w)
    (rows : ∀ i < count, (tasks i).Stored (written m tasks i) base i ∧ (tasks i).callRow+2 < 2^w ∧
      (tasks i).cell.Stored (written m tasks i) ∧ (tasks i).cell.Room w) :
    ∃ es t, Runs pub macros scan s m es t (written m tasks count) ∧
      traceCost es ≤ setup.slots + (∑ j ∈ range count, rowCharge (fun k => (tasks k).cell.cost w) j) + 1 ∧ Ready base count count t := by
  obtain ⟨es,u,r,h,hu⟩ := start (pub := pub) (macros := macros) s m seven width table length
  obtain ⟨fs,z,next,hn,hz⟩ := loop_run (pub := pub) (macros := macros) m tasks space rows 0 (Nat.zero_le _) u hu
  refine ⟨_,z,r.seq next,?_,hz⟩
  rw [show traceCost (es++fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
  simp only [Nat.Ico_zero_eq_range] at hn
  omega

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAFiniteScalarRow
section
/-! # Recovering the true finite-field subtotal suffix from a prepared task

The seven-word task identifies its cell by the stored call-row address. The team
loads this cell's actual report width and packs the last bits of the external bank
into its reusable scratch region.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FiniteScalarBatch

open VPVNP.BurstRAM Packing.Directory.ISA CellDispatch

/-- Address computation after loading the existing seven-word task. Registers 50,
51, and 52 contain the call-directory base, the actual-tail table base, and three. -/
def suffix : Code := .block [.binary .sub 15 46 50,.binary .div 15 15 52,.binary .add 15 51 15,
  .load 12 15,.binary .sub 13 5 12,.binary .add 3 4 13,.copy 4 12,.copy 5 6,.copy 2 40]

/-- The row preparation is a deterministic native read of the compact directory and
the actual tail-length column. -/
def locate : Code := .seq TypedBatch.fetch suffix

/-- Counted cursor advance after returning from fixed field macro one. -/
def advance : Code := .binary .add 43 43 47

/-- Complete instructions of one scalar row of the team. -/
def body : Code := .seq locate (.seq FiniteScalarCall.code advance)

/-- Retained task-table and tail-table registers at each row. -/
def Ready {w : ℕ} (table count calls tails i : ℕ) (s : Bank w) : Prop :=
  TypedBatch.Ready table count i s ∧ (s 50).val=calls ∧ (s 51).val=tails ∧ (s 52).val=3

/-- The source task has this global cell number and these bit-major claim values.
The preceding bits in the exterior bank are the canonical supplied ports. -/
structure Row where
  /-- Decoded seven-word task specifying the cell buffers and its call-directory address. -/
  task : TypedBatch.Task
  /-- Global cell index recovered from the call-row address to look up the report length. -/
  cell : ℕ
  /-- Supplied port bits that precede the report in the external bank. -/
  supplied : List Bool
  /-- Bit-major subtotal claims packed into scratch words for the scalar routine. -/
  claims : List Bool

/-- The actual report-bit source address. -/
def Row.src (r : Row) := r.task.cell.externalBase+r.supplied.length

/-- The packed report words delivered to the scalar routine. -/
def Row.words (r : Row) (w : ℕ) := CompactFrame.pack w r.claims

/-- The new memory consists of the original bank with the packed claims stored
in the task's existing reusable scratch interval. -/
def Row.image {w : ℕ} (r : Row) (m : Memory w) := putWords m r.task.cell.scratchBase (r.words w)

/-- Exact addressing and contents in the shared bank on entry to this scalar row. -/
structure Stored {w : ℕ} (r : Row) (m : Memory w) (table calls tails i : ℕ) : Prop where
  task : r.task.Stored m table i
  call : r.task.callRow=calls+3*r.cell
  tail : (m (tails+r.cell)).val=r.claims.length
  bank : r.task.cell.external=r.supplied++r.claims
  bits : CompactWrite.Source m r.src r.claims

/-- Word-range and disjointness conditions for the public tail read and packed scratch output. -/
structure Fits (r : Row) (w tails : ℕ) : Prop where
  index : tails+r.cell < 2^w
  start : r.src < 2^w
  source : r.src+r.claims.length ≤ 2^w
  dest : r.task.cell.scratchBase+(r.words w).length ≤ 2^w
  count : (r.words w).length < 2^w
  apart : CompactWrite.Disjoint r.src r.claims.length r.task.cell.scratchBase (r.words w).length

variable {w table count calls tails i : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem locate_run (r : Row) (s : Bank w) (m : Memory w) (ready : Ready table count calls tails i s)
    (stored : Stored r m table calls tails i) (fit : Fits r w tails) (hi : i < count) (space : table+7*count ≤ 2^w) :
    ∃ es t, Runs pub mac locate s m es t m ∧ traceCost es ≤ locate.slots ∧
      readings t 2=w ∧ readings t 3=r.src ∧ readings t 4=r.claims.length ∧ readings t 5=r.task.cell.scratchBase := by
  obtain ⟨fs,u,fetch,hf,kept,reg,cr⟩ := TypedBatch.fetch_run (pub:=pub) (macros:=mac) r.task s m ready.1 stored.task hi space
  have c0 : readings u 50 = calls := (congrArg Fin.val (fetch.keepsReg (by decide : TypedBatch.fetch.keeps 50=true))).trans ready.2.1
  have t0 : readings u 51 = tails := (congrArg Fin.val (fetch.keepsReg (by decide : TypedBatch.fetch.keeps 51=true))).trans ready.2.2.1
  have three : readings u 52 = 3 := (congrArg Fin.val (fetch.keepsReg (by decide : TypedBatch.fetch.keeps 52=true))).trans ready.2.2.2
  have addr : readings u 46 = calls+3*r.cell := cr.trans stored.call
  have width : readings u 40=w := kept.1
  have ext : readings u 5 = r.supplied.length+r.claims.length := reg.externalLength.trans (by rw [stored.bank,List.length_append])
  have tail : readings m (tails+r.cell) = r.claims.length := stored.tail
  have safe : suffix.safeReadOnly w (readings pub) (readings m) (readings u) := by
    simp (config := {decide := true}) [suffix,Code.block,Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,
      c0,t0,three,addr,ext,reg.externalBase,tail]
    exact ⟨fit.index,fit.start⟩
  obtain ⟨gs,t,run,hg,hreg⟩ := suffix.runReadOnly pub mac m u safe
  refine ⟨_,t,fetch.seq run,?_,?_⟩
  · rw [show traceCost (fs++gs) = traceCost fs + traceCost gs from VPVNP.RAMBuckets.cost_append ..]
    exact Nat.add_le_add hf hg
  · rw [hreg]
    simp (config := {decide := true}) [suffix,Code.block,Code.evalNat,addressOp,
      c0,t0,three,addr,ext,reg.externalBase,reg.scratch,tail,width,Row.src]

/-- Native tick allowance for this one local task, including its scalar burst read.
The outer loop guard is charged separately. -/
def Row.cost (r : Row) (w : ℕ) := locate.slots + CompactWrite.setup.slots + (CompactWrite.step.slots+1)*r.claims.length +
  2+FiniteScalarCall.count.slots+1+(r.words w).length+1

/-- Every returning path of this row has the same positive outer trace and scalar
burst. The exposed deterministic prefix and exact event support field reweighting. -/
theorem body_run (r : Row) (s : Bank w) (m : Memory w) (hw : 0 < w) (ready : Ready table count calls tails i s)
    (stored : Stored r m table calls tails i) (fit : Fits r w tails) (hi : i < count) (space : table+7*count ≤ 2^w)
    (scalar : ∀ bs, mac 1 (r.words w) bs = if bs.isEmpty then some .plus else none) :
    ∃ pre u t, Runs pub mac (.seq locate FiniteScalarCall.prepare) s m pre u (r.image m) ∧
      let es := pre ++ [FiniteScalarCall.event r.task.cell.scratchBase (r.words w),tick w]
      Runs pub mac body s m es t (r.image m) ∧ traceCost es ≤ r.cost w ∧ Ready table count calls tails (i+1) t ∧
      ∀ gs v mv, Runs pub mac body s m gs v mv → gs=es ∧ v=t ∧ mv=r.image m := by
  obtain ⟨fs,a,loc,hf,width,src,num,dest⟩ := locate_run (pub:=pub) (mac:=mac) r s m ready stored fit hi space
  obtain ⟨gs,u,prep,call,cost,unique⟩ := FiniteScalarCall.run (pub:=pub) (macros:=mac) a m r.claims hw
    width src num dest stored.bits fit.apart fit.source fit.dest fit.count scalar
  have prior := loc.seq call
  have live : Ready table count calls tails i u := by
    simp only [Ready,TypedBatch.Ready,prior.keepsReg (by decide : (locate.seq FiniteScalarCall.code).keeps 40=true),
      prior.keepsReg (by decide : (locate.seq FiniteScalarCall.code).keeps 41=true),
      prior.keepsReg (by decide : (locate.seq FiniteScalarCall.code).keeps 42=true),
      prior.keepsReg (by decide : (locate.seq FiniteScalarCall.code).keeps 43=true),
      prior.keepsReg (by decide : (locate.seq FiniteScalarCall.code).keeps 44=true),
      prior.keepsReg (by decide : (locate.seq FiniteScalarCall.code).keeps 47=true),
      prior.keepsReg (by decide : (locate.seq FiniteScalarCall.code).keeps 50=true),
      prior.keepsReg (by decide : (locate.seq FiniteScalarCall.code).keeps 51=true),
      prior.keepsReg (by decide : (locate.seq FiniteScalarCall.code).keeps 52=true)]
    exact ready
  let v := Function.update u (43 : Reg) (VPVNP.BurstRAM.PrivateRAM.BinaryOp.add.eval (u 43) (u 47))
  have incr : Runs pub mac advance u (r.image m) [tick w] v (r.image m) := .localStep _ rfl rfl
  have eq : (fs++gs)++[FiniteScalarCall.event r.task.cell.scratchBase (r.words w),tick w] =
      fs++((gs++[FiniteScalarCall.event r.task.cell.scratchBase (r.words w)])++[tick w]) := by simp
  refine ⟨_,u,v,loc.seq prep,?_,?_,?_,?_⟩
  · rw [eq]; exact loc.seq (call.seq incr)
  · rw [eq]
    rw [show traceCost (fs++((gs++[_])++[_])) = traceCost fs+(traceCost (gs++[FiniteScalarCall.event r.task.cell.scratchBase (r.words w)])+1) by
      rw [traceCost,VPVNP.RAMBuckets.cost_append,VPVNP.RAMBuckets.cost_append]; rfl]
    dsimp only [Row.cost,Row.words]
    omega
  · obtain ⟨⟨hw0,hb,hn,hix,hs,h1⟩,hc,ht,h3⟩ := live
    have hlim := hn ▸ (u 42).isLt
    simp (config := {decide := true}) [Ready,TypedBatch.Ready,v,VPVNP.BurstRAM.PrivateRAM.BinaryOp.eval,
      Fin.val_add,hw0,hb,hn,hix,hs,h1,hc,ht,h3,Nat.mod_eq_of_lt (by omega : i+1 < 2^w)]
  · intro es z mz hr
    obtain ⟨a',m',ts,ys,rfl,first,rest⟩ := Runs.seq_iff.mp hr
    obtain ⟨rfl,rfl,rfl⟩ := loc.unique_of_deterministic (by decide) first
    obtain ⟨b',mb,hs,ks,rfl,second,last⟩ := Runs.seq_iff.mp rest
    obtain ⟨rfl,rfl,rfl⟩ := unique _ _ _ second
    obtain ⟨rfl,rfl,rfl⟩ := incr.unique_of_deterministic (by decide) last
    exact ⟨eq.symm,rfl,rfl⟩

end RoutingISA.FiniteScalarBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATypedBatchMemory
section
/-! # Chronological live memory in the typed packet task scan

Each task reads the declared public ranges and the delivered opaque box words before
writing its scratch string, compact burst and two call-row columns. Protection of
later reads and earlier results suffices even when read-only inputs overlap.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open VPVNP.BurstRAM Packing.Directory.ISA CellDispatch

/-- The four writes of a task leave this particular shared address untouched. -/
def Task.Outside (t : Task) (w a : ℕ) : Prop :=
  (a < t.cell.scratchBase ∨ t.cell.scratchBase+t.cell.payload.length ≤ a) ∧
  (a < t.cell.burstBase ∨ t.cell.burstBase+(t.cell.burst w).length ≤ a) ∧
  a ≠ t.callRow+1 ∧ a ≠ t.callRow+2

/-- Addresses needed before the two writes of the cell argument and the publication stores. -/
def Task.SourceAt (t : Task) (table i a : ℕ) : Prop :=
  (table+7*i ≤ a ∧ a < table+7*i+7) ∨
  (t.cell.descriptorBase ≤ a ∧ a < t.cell.descriptorBase+3*t.cell.chunks.length) ∨
  (t.cell.externalBase ≤ a ∧ a < t.cell.externalBase+t.cell.external.length) ∨
  ∃ c ∈ t.cell.chunks, c.base ≤ a ∧ a < c.endSource

/-- Memory separation needed by the actual chronology of a team batch. -/
structure Allocated (w table count : ℕ) (tasks : ℕ → Task) : Prop where
  /-- Any future source remains available until the reading task starts. -/
  reads : ∀ i j, i < j → j < count → ∀ a, (tasks j).SourceAt table j a → (tasks i).Outside w a
  /-- Publishing the two columns cannot overwrite this task's own output words. -/
  self : ∀ i < count, ∀ k < ((tasks i).cell.burst w).length,
    (tasks i).cell.burstBase+k ≠ (tasks i).callRow+1 ∧ (tasks i).cell.burstBase+k ≠ (tasks i).callRow+2
  /-- Later tasks preserve the actual packed output and the two published argument fields. -/
  output : ∀ i j, i < j → j < count → ∀ a,
    ((tasks i).cell.burstBase ≤ a ∧ a < (tasks i).cell.burstBase+((tasks i).cell.burst w).length) ∨
      a = (tasks i).callRow+1 ∨ a = (tasks i).callRow+2 → (tasks j).Outside w a

private theorem write_other {w : ℕ} (t : Task) (m : Memory w) (a : ℕ) (h : t.Outside w a) :
    t.publish (t.cell.image m) a = m a := by
  obtain ⟨scratch,burst,first,last⟩ := h
  rw [Task.publish,Function.update_of_ne last,Function.update_of_ne first,CellPacket.Task.image,
    putWords_outside _ _ _ _ burst,putWords_outside _ _ _ _ (by simpa only [List.length_map] using scratch)]

/-- A word is preserved through any number of intervening tasks that do not write its address. -/
theorem preserve {w : ℕ} (m : Memory w) (tasks : ℕ → Task) {i j : ℕ} (ij : i ≤ j) (a : ℕ)
    (h : ∀ k, i ≤ k → k < j → (tasks k).Outside w a) :
    written m tasks j a = written m tasks i a := by
  induction j with
  | zero => have := Nat.eq_zero_of_le_zero ij; subst i; rfl
  | succ j ih =>
    by_cases last : i = j+1
    · rw [last]
    · rw [written,write_other _ _ _ (h _ (by omega) (by omega))]
      exact ih (by omega) (fun k hk hj => h k hk (by omega))

/-- Originally supplied public task rows, chunk descriptors, private box data and
external assignment bits are still present on entry to each task of an allocated scan. -/
theorem Allocated.live {w table count : ℕ} {tasks : ℕ → Task} (layout : Allocated w table count tasks)
    (m : Memory w) (init : ∀ i < count, (tasks i).Stored m table i ∧ (tasks i).cell.Stored m)
    (i : ℕ) (hi : i < count) :
    (tasks i).Stored (written m tasks i) table i ∧ (tasks i).cell.Stored (written m tasks i) := by
  obtain ⟨row,src⟩ := init i hi
  have keep (a : ℕ) (h : (tasks i).SourceAt table i a) : written m tasks i a = m a :=
    preserve m tasks (i := 0) (Nat.zero_le _) a (fun k _ hk => layout.reads k i hk hi a h)
  have field (k : ℕ) (hk : k < 7) : written m tasks i (table+7*i+k) = m (table+7*i+k) :=
    keep _ (.inl ⟨by omega,by omega⟩)
  constructor
  · unfold Task.Stored
    simp only [show written m tasks i (table+7*i)=m (table+7*i) from field 0 (by decide),
      field 1 (by decide),field 2 (by decide),field 3 (by decide),field 4 (by decide),
      field 5 (by decide),field 6 (by decide)]
    exact row
  · constructor
    · intro j
      have hj := j.isLt.trans_eq (CellPacket.descriptors_length _)
      change (written m tasks i ((tasks i).cell.descriptorBase+j.val)).val = _
      rw [keep _ (.inr (.inl ⟨by omega,by omega⟩))]
      exact src.descriptors j
    · intro c hc
      have k (a : ℕ) (lo : c.base ≤ a) (high : a < c.endSource) :
          readings (written m tasks i) a = readings m a :=
        congrArg Fin.val (keep a (.inr (.inr (.inr ⟨c,hc,lo,high⟩))))
      have input := src.chunks c hc
      cases c with
      | words base xs =>
        intro j
        rw [k (base+j.val) (Nat.le_add_right ..) (by simp [CellPacket.Chunk.endSource])]
        exact input j
      | box base h bs =>
        obtain ⟨size,head,body⟩ := input
        refine ⟨size,fun j => ?_,fun j => ?_⟩
        · rw [k (base+j.val) (Nat.le_add_right ..) (by dsimp [CellPacket.Chunk.endSource]; have := j.isLt; omega)]
          exact head j
        · rw [k (base+h+j.val) (by dsimp [CellPacket.Chunk.base]; omega)
            (by dsimp [CellPacket.Chunk.endSource]; have := j.isLt; omega)]
          exact body j
    · intro j hj
      rw [keep _ (.inr (.inr (.inl ⟨by omega,by omega⟩)))]
      exact src.external j hj

/-- At the end of the whole scan the true published registers and all words they name
still equal the output of the corresponding physical task. -/
theorem Allocated.output_words {w table count : ℕ} {tasks : ℕ → Task}
    (layout : Allocated w table count tasks) (m : Memory w) (i : ℕ) (hi : i < count)
    (room : (tasks i).cell.Room w) :
    let t := tasks i
    let mt := written m tasks count
    (mt (t.callRow+1)).val = t.cell.burstBase ∧ (mt (t.callRow+2)).val = (t.cell.burst w).length ∧
      TeamRAM.previous mt (.burst (mt (t.callRow+1)).val (mt (t.callRow+2)).val) = t.cell.burst w := by
  let t := tasks i
  let xs := t.cell.burst w
  let mt := written m tasks count
  have saved (a : ℕ) (ha : (t.cell.burstBase ≤ a ∧ a < t.cell.burstBase+xs.length) ∨
        a = t.callRow+1 ∨ a = t.callRow+2) : mt a = t.publish (t.cell.image (written m tasks i)) a :=
    preserve m tasks (i := i+1) hi a (fun j hj hk => layout.output i j (by omega) hk a ha)
  have baseFit : t.cell.burstBase < 2^w := by
    have size := room.burstFit
    have h : 0 < xs.length := by
      change 0 < (CompactFrame.pack w t.cell.payload).length
      rw [CompactFrame.length_pack,Nat.div_pos_iff]
      have := room.positive; omega
    change t.cell.burstBase + xs.length ≤ 2^w at size
    omega
  have ptr : (mt (t.callRow+1)).val=t.cell.burstBase := by
    rw [saved _ (.inr (.inl rfl)),Task.publish,Function.update_of_ne (by omega),Function.update_self]
    exact DiagonalResidueRAM.word_val _ _ baseFit
  have cnt : (mt (t.callRow+2)).val=xs.length := by
    rw [saved _ (.inr (.inr rfl)),Task.publish,Function.update_self]
    exact DiagonalResidueRAM.word_val _ _ room.countFit
  refine ⟨ptr,cnt,?_⟩
  change TeamRAM.previous mt (.burst (mt (t.callRow+1)).val (mt (t.callRow+2)).val) = xs
  rw [ptr,cnt]
  change List.ofFn (fun k : Fin xs.length => mt (t.cell.burstBase+k.val)) = xs
  have val (k : Fin xs.length) : mt (t.cell.burstBase+k.val) = xs[k] := by
    rw [saved _ (.inl ⟨by omega,by have := k.isLt; omega⟩)]
    have h := layout.self i hi k k.isLt
    rw [Task.publish,Function.update_of_ne h.2,Function.update_of_ne h.1,CellPacket.Task.image]
    exact putWords_read ..
  simp_rw [val]
  exact List.ofFn_getElem ..

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATypedBatchEntry
section
/-! # Loading the typed argument directory from the live evaluator frame

Slot 30 gives the word width. Slots 89 and 90 hold this team's task array and
its current row count. A zero count falls through without calling a cell writer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open VPVNP.BurstRAM

/-- Fetch the three physical frame operands before any task-array access. -/
def loadDirectory : Code := .block [
  readFrame 40 62 63 30, readFrame 41 62 63 89, readFrame 42 62 63 90]

/-- The native argument-preparation stage on the common evaluator ABI. -/
def entry : Code := .seq loadDirectory scan

/-- The ABI loader visits the actual shared frame and leaves every other word intact. -/
theorem loadDirectory_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (fits : (pub 0).val+90 < 2^w) :
    ∃ es t, Runs pub macros loadDirectory s m es t m ∧ traceCost es ≤ loadDirectory.slots ∧
      (t 40).val=(m ((pub 0).val+30)).val ∧ (t 41).val=(m ((pub 0).val+89)).val ∧
      (t 42).val=(m ((pub 0).val+90)).val := by
  have safe : loadDirectory.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [loadDirectory,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
      addressOp,addressOpFits,readings]
    omega
  obtain ⟨es,t,run,cost,h⟩ := loadDirectory.runReadOnly pub macros m s safe
  refine ⟨es,t,run,cost,?_⟩
  change readings t 40=_ ∧ readings t 41=_ ∧ readings t 42=_
  rw [h]
  simp (config := {decide := true}) [loadDirectory,Code.block,readFrame,Code.evalNat,addressOp,readings]

/-- On a populated, allocated task table, the real ABI entry writes every packed
argument and publishes its start and length to the associated owner row. -/
theorem entry_run {w table count : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (tasks : ℕ → Task) (frame : (pub 0).val+90 < 2^w)
    (width : (m ((pub 0).val+30)).val=w) (base : (m ((pub 0).val+89)).val=table)
    (len : (m ((pub 0).val+90)).val=count) (space : table+7*count ≤ 2^w)
    (layout : Allocated w table count tasks)
    (source : ∀ i < count, (tasks i).Stored m table i ∧ (tasks i).cell.Stored m)
    (room : ∀ i < count, (tasks i).callRow+2 < 2^w ∧ (tasks i).cell.Room w) :
    ∃ es t, Runs pub macros entry s m es t (written m tasks count) ∧
      traceCost es ≤ loadDirectory.slots+setup.slots+(∑ j ∈ Finset.range count, rowCharge (fun k => (tasks k).cell.cost w) j)+1 ∧
      Ready table count count t := by
  obtain ⟨gs,u,r,h,hw,hb,hl⟩ := loadDirectory_run pub macros s m frame
  have rows := layout.live m source
  obtain ⟨fs,z,next,hn,hz⟩ := scan_run (pub := pub) (macros := macros) u m tasks (by omega)
    (hw.trans width) (hb.trans base) (hl.trans len) space (fun i hi =>
      ⟨(rows i hi).1,(room i hi).1,(rows i hi).2,(room i hi).2⟩)
  refine ⟨_,z,r.seq next,?_,hz⟩
  rw [show traceCost (gs++fs) = traceCost gs+traceCost fs from VPVNP.RAMBuckets.cost_append ..]
  omega

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATypedTaskBuilder
section
/-! # Native producer of the compact owned-cell task table

All teams reconstruct the same sparse cell order. A team writes each call's
public owner column, but emits the seven initializer words only for its own
cells. The descriptor bases and ends are two actual inverse-sort lookups.
The live external buffer and its bit length come from the cell-bank directory
and the compiled compact assignment allocation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open VPVNP.BurstRAM Packing.Directory.ISA

/-- Public bases for one execution of the cell-task producer. -/
structure Layout where
  /-- Start of the extended shared frame. -/
  frame : ℕ
  /-- Identity of the executing team. -/
  team : ℕ
  /-- Number of public cell rows. -/
  cells : ℕ
  /-- Number of public cable slots preceding the supplied-width section. -/
  cables : ℕ
  /-- Start of the global three-word owner/call directory. -/
  calls : ℕ
  /-- Start of the two-word owner and supplied-bank rows. -/
  banks : ℕ
  /-- Start of the combined endpoint-offset and supplied-width output. -/
  offsets : ℕ
  /-- Start of this team's compact seven-word initializer task directory. -/
  tasks : ℕ
  /-- Pointer in frame word 92 to the eight fixed allocation parameters. -/
  control : ℕ
  /-- Start of the sorted descriptor word output. -/
  sorted : ℕ
  /-- Padded number of descriptor words, preceding their inverse row ordinals. -/
  padded : ℕ
  /-- Raw ordinal of the first stop marker, after cell starts and all chunk words. -/
  stops : ℕ
  /-- Temporary bit arena for the packet builder. -/
  scratch : ℕ
  /-- Arena of compact bursts retained until the dispatch pass. -/
  bursts : ℕ
  /-- Reserved address span between two scratch starts. -/
  scratchStride : ℕ
  /-- Reserved address span between two burst starts. -/
  burstStride : ℕ
  /-- Array of actual compact report/use tail lengths produced for these cells. -/
  tails : ℕ

/-- Current owner selected by the physical two-word placement table. -/
def Layout.owner (l : Layout) (mem : ℕ → ℕ) (c : ℕ) := mem (l.banks+2*c)

/-- Start of the output owner, argument-address and word-length triple. -/
def Layout.call (l : Layout) (c : ℕ) := l.calls+3*c

/-- The seven task words consumed by the private packet initializer. -/
def Layout.row (l : Layout) (mem : ℕ → ℕ) (c : ℕ) : List ℕ :=
  let inv := l.sorted+l.padded
  [l.sorted+mem (inv+c)+1, l.sorted+mem (inv+(l.stops+c)), mem (l.banks+2*c+1),
    mem (l.offsets+2*l.cables+c)+mem (l.tails+c), l.scratch+l.scratchStride*c,
    l.bursts+l.burstStride*c, l.call c]

/-- Number of owned tasks strictly before the named global cell. -/
def Layout.before (l : Layout) (mem : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | c+1 => l.before mem c + if l.owner mem c = l.team then 1 else 0

/-- Each of the first cells contributes at most one task. -/
theorem Layout.before_le (l : Layout) (mem : ℕ → ℕ) (c : ℕ) : l.before mem c ≤ c := by
  induction c with
  | zero => rfl
  | succ i ih => simp only [before]; split <;> omega

/-- Addresses used to read current ownership, supplied bit length and the two sorted markers. -/
def Layout.inputAt (l : Layout) (c a : ℕ) : Prop :=
  a = l.banks+2*c ∨ a = l.banks+2*c+1 ∨ a = l.offsets+2*l.cables+c ∨
  a = l.sorted+l.padded+c ∨ a = l.sorted+l.padded+(l.stops+c) ∨ a = l.tails+c

/-- Every store of the task directory, owner columns, or final task count. -/
def Layout.outputAt (l : Layout) (a : ℕ) : Prop :=
  (l.tasks ≤ a ∧ a < l.tasks+7*l.cells) ∨ (∃ c < l.cells, a = l.call c) ∨ a = l.frame+90

/-- The actual frame words and the fixed task-builder allocation header. -/
structure Layout.Fields (l : Layout) (mem : ℕ → ℕ) : Prop where
  /-- Frame entries supplied by the placement, bank and call stages. -/
  outer : mem l.frame=l.team ∧ mem (l.frame+7)=l.cables ∧ mem (l.frame+14)=l.calls ∧
    mem (l.frame+15)=l.cells ∧ mem (l.frame+72)=l.banks ∧ mem (l.frame+87)=l.offsets ∧
    mem (l.frame+89)=l.tasks ∧ mem (l.frame+92)=l.control
  /-- The eight allocation words at the indirect control base. -/
  header : mem l.control=l.sorted ∧ mem (l.control+1)=l.padded ∧ mem (l.control+2)=l.stops ∧
    mem (l.control+3)=l.scratch ∧ mem (l.control+4)=l.bursts ∧
    mem (l.control+5)=l.scratchStride ∧ mem (l.control+6)=l.burstStride ∧ mem (l.control+7)=l.tails

/-- Numerical room for all native address arithmetic and separation of task rows from sources. -/
structure Layout.Room (l : Layout) (mem : ℕ → ℕ) (w : ℕ) : Prop where
  /-- Header addresses and constants fit the machine word. -/
  frame : l.frame+112 < 2^w
  /-- The indirect header is readable. -/
  control : l.control+8 < 2^w
  /-- End of the owner/call triples. -/
  calls : l.calls+3*l.cells < 2^w
  /-- End of the two-word owner/bank table. -/
  banks : l.banks+2*l.cells < 2^w
  /-- End of the supplied bit count array. -/
  offsets : l.offsets+2*l.cables+l.cells < 2^w
  /-- All per-cell tail extent words are addressable. -/
  tails : l.tails+l.cells < 2^w
  /-- The supplied width and measured report tail fit on each owned cell. -/
  external : ∀ c < l.cells, l.owner mem c = l.team → mem (l.offsets+2*l.cables+c)+mem (l.tails+c) < 2^w
  /-- One-past-the-end of the compact task table even if every cell belongs to this team. -/
  tasks : l.tasks+7*l.cells < 2^w
  /-- Both descriptor arrays fit the machine word. -/
  sorted : l.sorted+2*l.padded < 2^w
  /-- Start and stop markers are actual rows in the inverse descriptor array. -/
  markers : l.cells ≤ l.stops ∧ l.stops+l.cells ≤ l.padded
  /-- Returned descriptor marker ranks lie in the padded array. -/
  ranks : ∀ c < l.cells, mem (l.sorted+l.padded+c) < l.padded ∧
    mem (l.sorted+l.padded+(l.stops+c)) < l.padded
  /-- Allocated scratch starts fit for all cells. -/
  scratch : l.scratch+l.scratchStride*l.cells < 2^w
  /-- Allocated burst starts fit for all cells. -/
  bursts : l.bursts+l.burstStride*l.cells < 2^w
  /-- Every future read of the cell scan is disjoint from the task producer's stores. -/
  input : ∀ c < l.cells, ∀ a, l.inputAt c a → ¬l.outputAt a
  /-- Owner columns and the frame stay outside the compact task table. -/
  ownerTasks : l.calls+3*l.cells ≤ l.tasks ∨ l.tasks+7*l.cells ≤ l.calls
  /-- The frame stays outside both populated output arrays. -/
  outputs : l.frame+112 ≤ l.calls ∧ l.frame+112 ≤ l.tasks

/-- Fixed small indirect header loads, using register 61 as the control pointer. -/
private def controlWord (r : Reg) (f : Word 8) : Code :=
  .block [.constant 63 f, .binary .add 62 61 63, .load r 62]

/-- Fetch the immutable shared frame and header, and initialize both row cursors. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 2,.constant 3 3,
  readFrame 4 62 63 0,readFrame 5 62 63 15,readFrame 6 62 63 14,
  readFrame 7 62 63 72,readFrame 8 62 63 87,readFrame 60 62 63 7,
  .binary .mul 60 2 60,.binary .add 8 8 60,
  readFrame 61 62 63 92,controlWord 9 0,controlWord 10 1,.binary .add 10 9 10,
  controlWord 11 2,controlWord 12 3,controlWord 13 4,controlWord 14 5,controlWord 15 6,
  readFrame 16 62 63 89,.publicWord 17 0,.constant 63 90,.binary .add 17 17 63,
  .copy 18 0,.copy 19 0,controlWord 0 7]

/-- Resolve all word fields from the original sparse placement and sorted output.
Only an owned cell combines its supplied width and report tail. The owner is register 21, the task write pointer is 20, and the task words are 24 through 30. -/
def gather : Code := .block [
  .constant 20 7,.binary .mul 20 20 19,.binary .add 20 16 20,
  .binary .mul 31 2 18,.binary .add 31 7 31,.load 21 31,.binary .add 31 31 1,.load 26 31,
  .binary .add 31 10 18,.load 24 31,.binary .add 24 9 24,.binary .add 24 24 1,
  .binary .add 31 11 18,.binary .add 31 10 31,.load 25 31,.binary .add 25 9 25,
  .binary .add 31 8 18,.load 27 31,.binary .add 31 0 18,.load 32 31,
  .ifEq 21 4 (.binary .add 27 27 32) .nop,
  .binary .mul 28 14 18,.binary .add 28 12 28,.binary .mul 29 15 18,.binary .add 29 13 29,
  .binary .mul 30 3 18,.binary .add 30 6 30]

/-- Write a populated seven-word row, then advance the owned-row cursor. -/
def emit : Code := .seq (pushWords [24,25,26,27,28,29,30]) (.binary .add 19 19 1)

/-- Store the selected words and advance the global cell counter. -/
def commitRow : Code := .seq (.store 30 21) (.seq (.ifEq 21 4 emit .nop) (.binary .add 18 18 1))

/-- Publish the global owner and emit the local task exactly for its designated team. -/
def body : Code := .seq gather commitRow

/-- The owner-filtered task producer, including publication of frame word 90. -/
def program : Code := .seq setup (.seq (.whileLt 18 5 body) (.store 17 19))

/-- The first twenty register readings at the boundary of a loop iteration. -/
def Layout.regValue (l : Layout) (i j : ℕ) (r : Reg) : ℕ :=
  [l.tails,1,2,3,l.team,l.cells,l.calls,l.banks,l.offsets+2*l.cables,l.sorted,
    l.sorted+l.padded,l.stops,l.scratch,l.bursts,l.scratchStride,l.burstStride,
    l.tasks,l.frame+90,i,j].getD r.val 0

/-- Values surviving until the next row and the two current row counters. -/
def Layout.Ready (l : Layout) (i j : ℕ) (z : NatState) : Prop :=
  ∀ r : Reg, r.val < 20 → z.reg r = l.regValue i j r

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATypedTaskMemory
section
/-! # Memory image and ownership of the native task builder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

/-- Natural-word image of a run of consecutive scalar stores. -/
def putNat (mem : ℕ → ℕ) (base : ℕ) : List ℕ → ℕ → ℕ
  | [] => mem
  | v::vs => putNat (Function.update mem base v) (base+1) vs

/-- Stores preserve addresses on either side of their half-open interval. -/
theorem putNat_outside (mem : ℕ → ℕ) (base a : ℕ) (values : List ℕ)
    (h : a < base ∨ base+values.length ≤ a) : putNat mem base values a = mem a := by
  induction values generalizing mem base with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.length_cons] at h
    rw [putNat,ih (Function.update mem base v) (base+1) (by omega),Function.update_of_ne (by omega : a ≠ base)]

/-- Read back a word of the exact emitted row. -/
theorem putNat_read (mem : ℕ → ℕ) (base : ℕ) (values : List ℕ) (i : Fin values.length) :
    putNat mem base values (base+i.val) = values[i] := by
  induction values generalizing mem base with
  | nil => exact i.elim0
  | cons v vs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.val_zero,Nat.add_zero,putNat]
      rw [putNat_outside _ _ _ _ (Or.inl (by omega)),Function.update_self]
      rfl
    · simpa [putNat,Nat.add_assoc,Nat.add_comm 1] using ih (Function.update mem base v) (base+1) j

/-- Chronological shared-memory image through all cells before the given cursor. -/
def Layout.image (l : Layout) (original : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => original
  | c+1 =>
    let m := Function.update (l.image original c) (l.call c) (l.owner original c)
    if l.owner original c = l.team then putNat m (l.tasks+7*l.before original c) (l.row original c) else m

/-- Exact native image after publishing the populated task count. -/
def Layout.published (l : Layout) (mem : ℕ → ℕ) : ℕ → ℕ :=
  Function.update (l.image mem l.cells) (l.frame+90) (l.before mem l.cells)

private theorem row_len (l : Layout) (mem : ℕ → ℕ) (c : ℕ) : (l.row mem c).length = 7 := rfl

/-- Any address not reserved for this stage is still present at every iteration. -/
theorem Layout.image_outside (l : Layout) (mem : ℕ → ℕ) (i : ℕ) (hi : i ≤ l.cells)
    (a : ℕ) (h : ¬l.outputAt a) : l.image mem i a = mem a := by
  induction i with
  | zero => rfl
  | succ c ih =>
    have hc : c < l.cells := by omega
    have old : a ≠ l.call c := fun hh => h (Or.inr (Or.inl ⟨c,hc,hh⟩))
    have region : a < l.tasks ∨ l.tasks+7*l.cells ≤ a := by
      by_contra! hn
      exact h (Or.inl hn)
    have hj := l.before_le mem c
    rw [image]
    split
    · rw [putNat_outside _ _ _ _ (by rw [row_len]; omega),Function.update_of_ne old,ih (by omega)]
    · rw [Function.update_of_ne old,ih (by omega)]

/-- The actual addresses consulted by a cell gather still have their original values. -/
theorem Layout.image_input {w : ℕ} (l : Layout) (mem : ℕ → ℕ) (room : l.Room mem w)
    {i c a : ℕ} (hi : i ≤ l.cells) (hc : c < l.cells) (ha : l.inputAt c a) :
    l.image mem i a = mem a := l.image_outside mem i hi a (room.input c hc a ha)

/-- A previously emitted task remains strictly before all subsequent task starts. -/
theorem Layout.before_strict (l : Layout) (mem : ℕ → ℕ) {i j : ℕ} (h : i < j) (ho : l.owner mem i = l.team) :
    l.before mem i < l.before mem j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases eq : i = j
    · subst j; simp [before,ho]
    · exact (ih (by omega)).trans_le (by rw [before]; omega)

private theorem ownerOutside {w : ℕ} (l : Layout) {mem : ℕ → ℕ} (room : l.Room mem w)
    {c i : ℕ} (hc : c < l.cells) (hi : i < l.cells) :
    l.call c < l.tasks+7*l.before mem i ∨ l.tasks+7*l.before mem i+7 ≤ l.call c := by
  have := l.before_le mem i
  rcases room.ownerTasks with h|h <;> unfold Layout.call <;> omega

/-- All global call rows receive the actual owner, including rows owned by another team. -/
theorem Layout.image_owner {w : ℕ} (l : Layout) (mem : ℕ → ℕ) (room : l.Room mem w)
    {c i : ℕ} (hc : c < i) (hi : i ≤ l.cells) : l.image mem i (l.call c) = l.owner mem c := by
  induction i with
  | zero => omega
  | succ i ih =>
    have stable := ownerOutside l room (c := c) (i := i) (by omega) (by omega)
    rw [image]
    split
    · rw [putNat_outside _ _ _ _ (by rwa [row_len])]
      by_cases eq : c=i
      · subst c; exact Function.update_self ..
      · rw [Function.update_of_ne (by unfold Layout.call; omega : l.call c ≠ l.call i),ih (by omega) (by omega)]
    · by_cases eq : c=i
      · subst c; exact Function.update_self ..
      · rw [Function.update_of_ne (by unfold Layout.call; omega : l.call c ≠ l.call i),ih (by omega) (by omega)]

/-- Read any word of a previously emitted seven-word row in the compact local table. -/
theorem Layout.image_word {w : ℕ} (l : Layout) (mem : ℕ → ℕ) (room : l.Room mem w)
    {c i : ℕ} (hc : c < i) (hi : i ≤ l.cells) (ho : l.owner mem c=l.team) (b : Fin 7) :
    l.image mem i (l.tasks+7*l.before mem c+b.val) = (l.row mem c)[b.val]'(by rw [row_len]; exact b.isLt) := by
  induction i with
  | zero => omega
  | succ i ih =>
    have size := l.before_le mem c
    have idx := b.isLt
    have apart : l.tasks+7*l.before mem c+b.val ≠ l.call i := by
      rcases room.ownerTasks with ha|ha <;> unfold Layout.call <;> omega
    by_cases eq : c = i
    · subst i
      rw [image,ite_eq_left ho]
      exact putNat_read _ _ (l.row mem c) ⟨b.val,by rw [row_len]; exact b.isLt⟩
    · have lt := l.before_strict mem (show c < i by omega) ho
      rw [image]
      split
      · rw [putNat_outside _ _ _ _ (Or.inl (by omega)),Function.update_of_ne apart,ih (by omega) (by omega)]
      · rw [Function.update_of_ne apart,ih (by omega) (by omega)]

/-- Every populated local task index is produced by an owned global cell. -/
theorem Layout.before_surjective (l : Layout) (mem : ℕ → ℕ) {i j : ℕ} (hj : j < l.before mem i) :
    ∃ c < i, l.owner mem c=l.team ∧ l.before mem c=j := by
  induction i with
  | zero => exact (Nat.not_lt_zero _ hj).elim
  | succ i ih =>
    by_cases prev : j < l.before mem i
    · obtain ⟨c,hc,hh⟩ := ih prev
      exact ⟨c,by omega,hh⟩
    · have own : l.owner mem i=l.team := by by_contra hn; simp [before,hn,prev] at hj
      have := by simpa [before,own] using hj
      exact ⟨i,by omega,own,by omega⟩

/-- Unique owned global cell at every emitted task ordinal. -/
theorem Layout.before_unique (l : Layout) (mem : ℕ → ℕ) {i j : ℕ} (hj : j < l.before mem i) :
    ∃! c, c < i ∧ l.owner mem c=l.team ∧ l.before mem c=j := by
  obtain ⟨c,hc,ho,he⟩ := l.before_surjective mem hj
  refine ⟨c,⟨hc,ho,he⟩,?_⟩
  rintro d ⟨_,hd,hj'⟩
  rcases lt_trichotomy d c with h|h|h
  · have := l.before_strict mem h hd; omega
  · exact h
  · have := l.before_strict mem h ho; omega

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATypedTaskGather
section
/-! # Reading a typed initializer row from the actual sorted descriptor return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open VPVNP.BurstRAM

/-- The part of shared memory observed by one row gather. -/
def Layout.Reads (l : Layout) (original mem : ℕ → ℕ) (i : ℕ) : Prop :=
  ∀ a, l.inputAt i a → mem a = original a

/-- Computed output fields of a gather, retaining the immutable low register bank. -/
structure Layout.Gathered (l : Layout) (original : ℕ → ℕ) (i j : ℕ) (z : NatState) : Prop where
  /-- The row cursors and base registers. -/
  ready : l.Ready i j z
  /-- Next compact seven-word start. -/
  next : z.reg 20 = l.tasks+7*j
  /-- Public owner used for the native comparison. -/
  owner : z.reg 21 = l.owner original i
  /-- Exact seven words consumed by the packet initializer. -/
  fields : l.owner original i=l.team → [24,25,26,27,28,29,30].map z.reg = l.row original i
  /-- Address of the global owner column. -/
  call : z.reg 30 = l.call i

private theorem observed (l : Layout) (mem : ℕ → ℕ) (i : ℕ) (z : NatState) (hs : l.Reads mem z.mem i) :
    z.mem (l.banks+2*i) = mem (l.banks+2*i) ∧
    z.mem (l.banks+2*i+1) = mem (l.banks+2*i+1) ∧
    z.mem (l.offsets+2*l.cables+i) = mem (l.offsets+2*l.cables+i) ∧
    z.mem (l.sorted+l.padded+i) = mem (l.sorted+l.padded+i) ∧
    z.mem (l.sorted+l.padded+(l.stops+i)) = mem (l.sorted+l.padded+(l.stops+i)) ∧ z.mem (l.tails+i) = mem (l.tails+i) :=
  ⟨hs _ (.inl rfl),hs _ (.inr (.inl rfl)),hs _ (.inr (.inr (.inl rfl))),
    hs _ (.inr (.inr (.inr (.inl rfl)))),hs _ (.inr (.inr (.inr (.inr (.inl rfl))))),hs _ (.inr (.inr (.inr (.inr (.inr rfl)))))⟩

set_option maxHeartbeats 1600000 in
/-- All seven output columns are arithmetic and addressed loads of the current input rows. -/
theorem gather_eval (l : Layout) (mem : ℕ → ℕ) (pub : Arg → ℕ) (i j : ℕ) (z : NatState)
    (hr : l.Ready i j z) (hs : l.Reads mem z.mem i) :
    l.Gathered mem i j (gather.fixedEval pub z) ∧ (gather.fixedEval pub z).mem = z.mem := by
  have hv := hr
  unfold Layout.Ready at hv
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := observed l mem i z hs
  refine ⟨⟨fun r h => (Code.fixedEval_protected gather pub z (by decide) r h).trans (hr r h),?_,?_,?_,?_⟩,?_⟩
  all_goals by_cases own : mem (l.banks+2*i)=l.team <;> simp (config := {decide:=true}) [gather,Code.block,Code.fixedEval,Code.evalNat,own,
    addressOp,hv,Layout.regValue,Layout.owner,Layout.call,Layout.row,h1,h2,h3,h4,h5,h6]

set_option maxHeartbeats 1600000 in
/-- Every actual pointer and intermediate product is within the machine word. -/
theorem gather_safe {w : ℕ} (l : Layout) (mem : ℕ → ℕ) (room : l.Room mem w)
    (pub : Arg → ℕ) (i j : ℕ) (z : NatState) (hi : i < l.cells) (hj : j ≤ i)
    (hr : l.Ready i j z) (hs : l.Reads mem z.mem i) :
    gather.fixedSafe w pub z := by
  unfold Layout.Ready at hr
  obtain ⟨h1,_,h3,h4,h5,h6⟩ := observed l mem i z hs
  obtain ⟨rank0,rank1⟩ := room.ranks i hi
  have := room.frame
  have := room.calls
  have := room.banks
  have := room.tails
  have := room.offsets
  have := room.tasks
  have := room.sorted
  have := room.markers
  have ss := Nat.mul_le_mul_left l.scratchStride hi.le
  have sb := Nat.mul_le_mul_left l.burstStride hi.le
  have := room.scratch
  have := room.bursts
  by_cases own : mem (l.banks+2*i)=l.team
  · have extent := room.external i hi own
    simp (config := {decide:=true}) [gather,Code.block,Code.fixedEval,Code.fixedSafe,Code.safeReadOnly,
      Code.evalNat,addressOpFits,addressOp,hr,Layout.regValue,h1,h3,h4,h5,h6,own]
    omega
  · simp (config := {decide:=true}) [gather,Code.block,Code.fixedEval,Code.fixedSafe,Code.safeReadOnly,
      Code.evalNat,addressOpFits,addressOp,hr,Layout.regValue,h1,h3,h4,h5,h6,own]
    omega

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI
end
