-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0283x0
import OAI.Fused.B0304a
import OAI.Fused.B0313
import OAI.Fused.B0222
import OAI.Computability.VPVNP.CircuitComposition
import OAI.Fused.B0281x1
import OAI.Fused.B0270x0
import OAI.Computability.BorderVNP.DiagonalTallyPacketLookup
import OAI.Computability.BorderVNP.DiagonalTallyMaterialize
import OAI.Fused.B0285x1
import OAI.Fused.B0267
import OAI.Fused.B0294x7
import OAI.Computability.BorderVNP.CubePhysicalNativeTally
import OAI.Fused.B0312
import OAI.Fused.B0240

-- SOURCE OAI.Computability.BorderVNP.GeometryAdvicePipeline
section
/-! # From actual processor literals and profile bits to packed public placement words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvice

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open GeometryFrameEncoding DiagonalResidueRAM

variable {u o b w : ℕ}

/-- The gate program, input addresses, validity address, and row-major output addresses. -/
def packet (base start : ℕ) (t : Table (Fin u ⊕ Fin 0) o b) (src : Fin u → ℕ) : List (Word w) :=
  payload w base start t.circuit src ++ GeometryOutput.referenceWords w base t

/-- All staged words are included in the distributed literal length. -/
theorem packet_length (base start : ℕ) (t : Table (Fin u ⊕ Fin 0) o b) (src : Fin u → ℕ) :
    (packet (w := w) base start t src).length = GeometryOutput.packetCount u t.size o b := by
  simp [packet,payload_length,GeometryOutput.packetCount]

/-- The fixed native table, with literal deinterleaving, public gate evaluation, the
validity guard and packing of all selected geometry outputs. -/
def reconstruct : Code := .seq readStripe GeometryOutput.staged

/-- The physical start state of the reconstruction table. The circuit description is
present in actual literal fields and the profile inputs are read through the public
source-address list. This precondition places no decoded advice in scratch. -/
structure PhysicalInput (pub : Arg → Word w) (m : Memory w) (f : BroadcastFrame) (a : Stripe)
    (L : Pins.Layout) (P : Pins.ProcessorFields L) (l : GeometryOutput.Layout) (base start : ℕ)
    (src : Fin u → ℕ) (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool) : Prop where
  /-- The parser's field sizes agree with the broadcast program. -/
  dimensions : L.processors = f.processors ∧ L.literal = f.literal ∧ L.stride = f.stride
  /-- Actual time-zero words for the processor fields with geometry stripes installed. -/
  literal : (a.install P (serialized (packet (w := w) base start t src))).ContainsInput m
  /-- The physical input frame. -/
  broadcast : f.At (readings pub) (readings m)
  /-- The geometry stripe's start, per-processor length, dense base, word count and width. -/
  stripe : a.At w (readings pub) (readings m)
  /-- The count agrees with the serialized gate and output-address payload. -/
  count : a.words = GeometryOutput.packetCount u t.size o b
  /-- The unpacker's true directory (frame words 98–101). -/
  pack : GeometryAdvicePrepare.frame98 pub m a.dense start (GeometryOutput.packetCount u t.size o b)
  /-- Output array directory (frame words 104–108). -/
  output : l.loaded pub m
  /-- The circuit's actual public inputs. -/
  sources : ∀ i, m (src i) = wordBit w (x i)
  /-- Copying geometry advice preserves every profile input. -/
  disjoint : ∀ i, src i < a.dense ∨ a.dense+a.words*w ≤ src i

private theorem staged_input (pub : Arg → Word w) (m : Memory w) (f : BroadcastFrame) (a : Stripe)
    (L : Pins.Layout) (P : Pins.ProcessorFields L) (l : GeometryOutput.Layout) (base start : ℕ)
    (src : Fin u → ℕ) (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool)
    (space : a.Fits f w (pub 0).val) (h : PhysicalInput pub m f a L P l base start src t x) :
    GeometryOutput.Input pub (a.image f.stride m (a.words*w)) l base start a.dense src t x := by
  have field (j : ℕ) (hj : j ≤ 108) :
      a.image f.stride m (a.words*w) ((pub 0).val+j) = m ((pub 0).val+j) :=
    a.image_outside m (Or.inl (by have := space.afterFrame; omega))
  have hw : 0 < w := by
    by_contra! hw
    have he : w = 0 := by omega
    subst w
    have hn := space.denseFit
    have hb := space.afterFrame
    simp at hn
    omega
  constructor
  case packFrame =>
    unfold GeometryAdvicePrepare.frame98
    simp only [field 98 (by decide),field 99 (by decide),field 100 (by decide),field 101 (by decide)]
    exact h.pack
  case outputFrame =>
    unfold GeometryOutput.Layout.loaded
    simp only [field 104 (by decide),field 105 (by decide),field 106 (by decide),
      field 107 (by decide),field 108 (by decide)]
    exact h.output
  case bits =>
    have bits := a.dense_words P (packet base start t src) m h.literal space.positive
      (h.dimensions.2.1 ▸ space.literal) ((packet_length ..).trans h.count.symm)
      (h.dimensions.1 ▸ space.capacity) hw
    simpa only [h.dimensions.2.2,packet] using bits
  case sources =>
    exact fun i => (a.image_outside m (h.disjoint i)).trans (h.sources i)

/-- True cost bound for the whole ordinary instruction table. -/
def cost (w u k o b : ℕ) :=
  beginStripe.slots + GeometryOutput.packetCount u k o b*w*(copyStripeBit.slots+1) + 1 +
    GeometryOutput.stagedTicks w u k o b

set_option maxRecDepth 4000 in
/-- On a valid profile the native table produces the actual packed output words from the
original Boolean gate model. There are no private branch choices. The bound counts true
RAM ticks and the result includes every untouched memory position. -/
theorem reconstruct_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : BroadcastFrame) (a : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ) (t : Table (Fin u ⊕ Fin 0) o b)
    (x : Fin u → Bool) (fit : f.Fits w (pub 0).val) (space : a.Fits f w (pub 0).val)
    (layout : GeometryOutput.Placement pub l base start a.dense src t)
    (h : PhysicalInput pub m f a L P l base start src t x)
    (valid : GeometryOutput.validBit t (Sum.elim x Fin.elim0) = true) :
    ∃ es z mz, Runs pub mac reconstruct s m es z mz ∧ traceCost es ≤ cost w u t.size o b ∧
      es.flatMap TeamRAM.Event.choices = [] ∧
      GeometryOutput.Result (a.image f.stride m (a.words*w)) mz l base start t x := by
  obtain ⟨es,v,r,ct⟩ := readStripe_runs a f pub mac s m h.broadcast h.stripe fit space
  obtain ⟨z,mz,⟨fs,rs,tr⟩,result⟩ := GeometryOutput.staged_runs pub mac v _ l base start a.dense src t x
    layout (staged_input pub m f a L P l base start src t x space h) valid
  have actual := (plain_return GeometryOutput.staged (by decide) rs).1
  have used : es.flatMap TeamRAM.Event.choices = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    exact fun e he => (r.unsigned_events (by decide) e he).1
  refine ⟨_,z,mz,r.seq rs,?_,by simp only [List.flatMap_append,used,tr.2.1,List.nil_append],result⟩
  rw [show traceCost (es++fs) = traceCost es+traceCost fs from RAMBuckets.cost_append ..,actual,tr.1]
  exact Nat.add_le_add_right (h.count ▸ ct) _

/-- False validity prevents a return from every execution of the physical reconstruction
program, even when the caller supplies an arbitrary ambient choice tape. -/
theorem reconstruct_invalid (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : BroadcastFrame) (a : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ) (t : Table (Fin u ⊕ Fin 0) o b)
    (x : Fin u → Bool) (fit : f.Fits w (pub 0).val) (space : a.Fits f w (pub 0).val)
    (layout : GeometryOutput.Placement pub l base start a.dense src t)
    (h : PhysicalInput pub m f a L P l base start src t x)
    (invalid : GeometryOutput.validBit t (Sum.elim x Fin.elim0) = false)
    {es z mz} : ¬ Runs pub mac reconstruct s m es z mz := by
  obtain ⟨ds,v,r,ct⟩ := readStripe_runs a f pub mac s m h.broadcast h.stripe fit space
  intro run
  cases run with
  | atom hh _ _ => cases hh
  | seq first rest =>
    obtain ⟨rfl,rfl,rfl⟩ := first.unique_of_deterministic (by decide) r
    exact GeometryOutput.staged_invalid_no_run pub mac _ _ l base start a.dense src t x layout
      (staged_input pub m f a L P l base start src t x space h) invalid rest

end GeometryAdvice

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.GeometryAdviceFrame
section
/-! # Physical evaluation of every output of the Section 6 geometry frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvice

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryFrameEncoding

variable {σ : Type*} [Fintype σ] {w u o b : ℕ}

set_option maxRecDepth 4000 in
/-- Starting with the advised bits installed on the actual processor tapes, the fixed
native program accepts exactly the valid assignments of the original shared Boolean
frame. The accepting trace is unique. Every output word is the value of the original
MSB-first wires and the complete runtime obeys the charged serialization bound. -/
theorem frame_execute (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : BroadcastFrame) (a : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (frame : VerifierNetwork.Frame σ (Outputs o b)) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool)
    (x : Fin u → Bool) (fit : f.Fits w (pub 0).val) (space : a.Fits f w (pub 0).val) :
    let t := compile frame pins
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    GeometryOutput.Placement pub l base start a.dense src t →
    PhysicalInput pub m f a L P l base start src t x →
      ((∃ es bits, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,s⟩ m bits = some es) ↔
        frame.eval input (.inr ()) = true) ∧
      (frame.eval input (.inr ()) = true →
        ∃ es z mz, Runs pub mac reconstruct s m es z mz ∧
          traceCost es ≤ GeometryAdviceRate.ticks t.size u o b w ∧
          (∀ i : Fin o, mz (l.dest+i) = word w (ParseBatchSort.value fun j => frame.eval input (.inl (i,j)))) ∧
          (∀ bits fs, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
            fs = es ∧ bits = es.map TeamRAM.Event.choices)) := by
  intro t input layout h
  have eq : GeometryOutput.validBit t (Sum.elim x Fin.elim0) = frame.eval input (.inr ()) :=
    GeometryOutput.compiled_valid frame pins _
  have valid (hv : frame.eval input (.inr ()) = true) :=
    reconstruct_runs pub mac s m f a L P l base start src t x fit space layout h (eq.trans hv)
  constructor
  · constructor
    · rintro ⟨es,bits,accepted⟩
      by_contra bad
      obtain ⟨⟨z,mz,r⟩,_⟩ := (Code.execute_iff_runs (by decide : reconstruct.withoutAccept = true)).mp accepted
      exact reconstruct_invalid pub mac s m f a L P l base start src t x fit space layout h
        (eq.trans (Bool.eq_false_iff.mpr bad)) r
    · intro hv
      obtain ⟨es,z,mz,r,_,_,_⟩ := valid hv
      exact ⟨es,_,r.execute⟩
  · intro hv
    obtain ⟨es,z,mz,r,charge,choice,out⟩ := valid hv
    refine ⟨es,z,mz,r,?_,?_,?_⟩
    · simpa only [cost,GeometryOutput.stagedTicks,GeometryOutput.packetCount,
        GeometryAdviceRate.ticks,GeometryAdviceRate.packetWords,Nat.add_assoc] using charge
    · intro i
      rw [out.words i]
      exact congrArg (word w) (congrArg ParseBatchSort.value (funext fun j => bit_eval frame pins i j _))
    · intro bits fs
      rw [Code.execute_iff_runs (by decide : reconstruct.withoutAccept = true)]
      constructor
      · rintro ⟨⟨_,_,other⟩,order⟩
        obtain ⟨rfl,_,_⟩ := unique_returns (c := reconstruct) (by decide) r other
          (tail := fs.flatMap TeamRAM.Event.choices) (tail' := []) (by rw [choice]; simp)
        exact ⟨rfl,order.symm⟩
      · rintro ⟨rfl,rfl⟩
        exact ⟨⟨z,mz,r⟩,rfl⟩

end GeometryAdvice

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.GeometryTableReservation
section
/-! # Reserving a fixed gate count for a geometry program

The packet circuit may encode absolute addresses derived from the very
allocation containing its gates. Choose a public gate ceiling first, compile
at the resulting addresses, and append unused false AND gates up to that
ceiling. All original gate indices, output addresses and Boolean values
remain available at their genuine positions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryFrameEncoding.Table

open VPVNP BooleanTranscript VPVNP.BurstRAM DiagonalResidueRAM
open private read_reindex from OAI.Computability.VPVNP.CircuitComposition
open private refChunks from OAI.Fused.B0289

variable {σ : Type*} {o b n : ℕ}

private def appendFalse (p : BooleanTranscript.Program σ n) : (extra : ℕ) → BooleanTranscript.Program σ (n+extra)
  | 0 => p
  | k+1 => (appendFalse p k).snoc (.and (.const false) (.const false))

private theorem appendFalse_run (p : BooleanTranscript.Program σ n) (x : σ → Bool) (extra : ℕ) :
    (appendFalse p extra).run x ∘ Fin.castAdd extra = p.run x := by
  funext i
  induction extra with
  | zero => rfl
  | succ k ih =>
    simpa only [Function.comp_apply,appendFalse,BooleanTranscript.Program.run,← Fin.castSucc_castAdd,Fin.snoc_castSucc] using ih

/-- Pad only the physical AND/NOT table. The selected references keep their
original numerical gate indices. -/
def reserve (t : Table σ o b) (ceiling : ℕ) : Table σ o b :=
  let extra := ceiling-t.size
  ⟨t.size+extra,appendFalse t.program extra,t.valid.reindex (Fin.castAdd extra),
    fun i j => (t.bit i j).reindex (Fin.castAdd extra)⟩

/-- The reserved count equals the exact numerical ceiling whenever the
proved compilation bound fits that ceiling. -/
theorem reserve_size (t : Table σ o b) (ceiling : ℕ) (fit : t.size≤ceiling) :
    (t.reserve ceiling).size=ceiling := by change t.size+(ceiling-t.size)=_; omega

/-- The returning guard agrees on every input, including rejecting branches. -/
theorem reserve_valid (t : Table σ o b) (ceiling : ℕ) (x : σ → Bool) :
    GeometryOutput.validBit (t.reserve ceiling) x=GeometryOutput.validBit t x := by
  change (t.valid.reindex _).read id x ((appendFalse t.program _).run x) = t.valid.read id x (t.program.run x)
  rw [read_reindex,appendFalse_run]

/-- Every projected bit retains the value of its original reference. -/
theorem reserve_bit (t : Table σ o b) (ceiling : ℕ) (x : σ → Bool) (i : Fin o) (j : Fin b) :
    ((t.reserve ceiling).bit i j).read id x ((t.reserve ceiling).program.run x) =
      (t.bit i j).read id x (t.program.run x) := by
  change ((t.bit i j).reindex _).read id x ((appendFalse t.program _).run x) = _
  rw [read_reindex,appendFalse_run]

/-- Reserving additional gates does not shift any actual output's absolute
address in the native valuation bank. -/
theorem reserve_address {u v : ℕ} (t : Table (Fin u ⊕ Fin v) o b) (ceiling base : ℕ) :
    address base (t.reserve ceiling).valid = address base t.valid ∧
      ∀ i j, address base ((t.reserve ceiling).bit i j) = address base (t.bit i j) := by
  have addr {n : ℕ} (r : Ref Bool (Fin u ⊕ Fin v) n) (d : ℕ) :
      address base (r.reindex (Fin.castAdd d)) = address base r := by
    cases r with
    | var i => cases i <;> rfl
    | const | gate => rfl
  exact ⟨addr _ _,fun i j => addr _ _⟩

/-- The entire serialized output-address suffix is the original row-major
gather directory, including the guard word, at the new fixed packet end. -/
theorem reserve_referenceWords {u v : ℕ} (t : Table (Fin u ⊕ Fin v) o b) (ceiling W base : ℕ) :
    GeometryOutput.referenceWords W base (t.reserve ceiling) = GeometryOutput.referenceWords W base t := by
  obtain ⟨guard,ports⟩ := t.reserve_address ceiling base
  simp only [GeometryOutput.referenceWords,guard,List.map_flatten,refChunks,List.map_ofFn,Function.comp_def,List.map_reverse]
  simp only [ports]

end GeometryFrameEncoding.Table

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAStageLink
section
/-! # Physically staged instructions of the signed matrix evaluator

The literal and epoch-program loaders, raw data lowering, per-packet finite
table lookup, and tally materialization are part of the static word table.
The remaining group instructions specify the label and ownership computations
and the local scatter and cell argument preparation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM

/-- Prepare owners, emit original literal and pin delivery rows, and append the
shared selector and crossing lists computed from the declared group widths. -/
def publicGroups (owners shared : Code) : Code :=
  .block [owners, Transmission.DataWriter.program, shared]

/-- Only the true per-packet table lookup and checked per-cell reported data
supply the occurrence counts passed to the native tally stage. -/
def tallied (requests : Code) : Code :=
  .block [requests, DiagonalTallyPacket.packetLookup, DiagonalTallyMaterialize.materialize]

/-- Native staged evaluator, with its ordinary literal frame installation,
Boolean epoch-frame evaluation, concrete transmission-row writer and residue
query evaluator all included in the assembled instruction table. -/
def staged (owners shared arguments requests : Code) : Code :=
  assemble ExtendedFrame.install GeometryAdvice.reconstruct (publicGroups owners shared)
    arguments (tallied requests)

/-- A native path through the staged table runs through the physical loads,
validations and private calls in exactly the order encoded by the assembler. -/
theorem staged_execute_iff {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {owners shared arguments requests : Code}
    (ho : owners.withoutAccept = true) (hs : shared.withoutAccept = true)
    (ha : arguments.withoutAccept = true) (hr : requests.withoutAccept = true)
    {s : Bank w} {m bits es} :
    let c := staged owners shared arguments requests
    TeamRAM.execute (c.program.fetch pub macros) ⟨0,s⟩ m bits = some es ↔
      (∃ t mt, Runs pub macros c s m es t mt) ∧ es.map TeamRAM.Event.choices = bits := by
  have data : Transmission.DataWriter.program.withoutAccept = true := by decide
  have packet : DiagonalTallyPacket.packetLookup.withoutAccept = true := by decide
  have reports : DiagonalTallyMaterialize.materialize.withoutAccept = true := by decide
  exact execute_iff (by decide) (by decide)
    (by simp only [publicGroups,Code.block,Code.withoutAccept,ho,data,hs,Bool.and_self]) ha
    (by simp only [tallied,Code.block,Code.withoutAccept,hr,packet,reports,Bool.and_self])

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.GeometryAdviceAllocation
section
/-! # Concrete allocation of public geometry scratch and its extended frame words

Above the existing frame and public input-address range, reserve the gate valuation, gathered
output bits, packed result words, deinterleaved literal bits, and finally the decoded packet.
The output reference list is the suffix of this last array.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvice.Allocation

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryFrameEncoding
variable {w u o b : ℕ}

/-- Address where gathered output bits start, just after the shared gate valuation. -/
def temp (fresh u k : ℕ) := fresh+2+u+k

/-- Address where the final native words start, just after the gathered output bits. -/
def dest (fresh u k o b : ℕ) := temp fresh u k + o*b

/-- Address where the deinterleaved source bits start. -/
def dense (fresh u k o b : ℕ) := dest fresh u k o b + o

/-- Address where the decoded gate packet and output-reference list start. -/
def packed (fresh u k o b w : ℕ) :=
  dense fresh u k o b + GeometryOutput.packetCount u k o b*w

/-- One-past-the-last word of the complete geometry allocation. -/
def stop (fresh u k o b w : ℕ) :=
  packed fresh u k o b w + GeometryOutput.packetCount u k o b

/-- The output reader's directory derived from the preceding five contiguous regions. -/
def output (fresh u k o b w : ℕ) : GeometryOutput.Layout :=
  ⟨packed fresh u k o b w+(6+3*k+u),temp fresh u k,dest fresh u k o b,o,b⟩

/-- Number of bits per physical processor and their common literal offset. -/
def stripe (fresh u k o b off ell : ℕ) : Stripe :=
  ⟨off,ell,dense fresh u k o b,GeometryOutput.packetCount u k o b⟩

/-- The entire reservation is polynomial in the circuit's input/output and gate counts
and the machine word width. This bound includes even zero-width output words. -/
theorem stop_le (fresh u k o b w : ℕ) :
    stop fresh u k o b w ≤ fresh + (8+4*k+2*u+o*(b+1))*(w+2) := by
  unfold stop packed dense dest temp GeometryOutput.packetCount
  nlinarith only [Nat.zero_le k,Nat.zero_le u,Nat.zero_le o,Nat.zero_le b,Nat.zero_le w,
    Nat.zero_le (k*w),Nat.zero_le (u*w),Nat.zero_le (o*w)]

/-- A single upper bound on the end sentinel suffices for every scalar address and
every separation premise of the native geometry reader. -/
theorem placement (pub : Arg → Word w) (fresh : ℕ) (t : Table (Fin u ⊕ Fin 0) o b) (src : Fin u → ℕ)
    (frameRoom : (pub 0).val+112 ≤ fresh) (srcBefore : ∀ i, src i < fresh)
    (width : b ≤ w) (room : stop fresh u t.size o b w < 2^w) :
    GeometryOutput.Placement pub (output fresh u t.size o b w) fresh (packed fresh u t.size o b w)
      (dense fresh u t.size o b) src t := by
  unfold stop packed dense dest temp at room
  constructor
  case input =>
    constructor
    case sourceFit => intro i; have := srcBefore i; omega
    case sourceQuery => intro i; exact Or.inl (srcBefore i)
    case sourcePacked => intro i; left; have := srcBefore i; unfold packed dense dest temp; omega
    all_goals dsimp only [gateBase,packed,dense,dest,temp]; omega
  case output =>
    constructor
    case width => exact width
    all_goals dsimp only [output,packed,dense,dest,temp] at *; unfold GeometryOutput.packetCount at *; omega
  case count | width | directory => rfl
  case temporary => exact Or.inr (by simp [gateBase,output,temp])
  case frameFit => omega
  case frameOutside =>
    intro i lo hi
    exact ⟨Or.inl (by omega),Or.inl (by unfold packed dense dest temp; omega)⟩

/-- The deinterleaver's allocation and the geometry input-list source ranges fit at
the same end sentinel. No scratch word overlaps any profile bit below `fresh`. -/
theorem stripe_fits (pub : Arg → Word w) (fresh off ell : ℕ) (f : BroadcastFrame)
    (t : Table (Fin u ⊕ Fin 0) o b) (frameRoom : (pub 0).val+112 ≤ fresh)
    (ellPos : 0 < ell) (literalRoom : off+ell ≤ f.literal)
    (capacity : GeometryOutput.packetCount u t.size o b*w ≤ f.processors*ell)
    (room : stop fresh u t.size o b w < 2^w) :
    (stripe fresh u t.size o b off ell).Fits f w (pub 0).val := by
  refine ⟨ellPos,literalRoom,capacity,?_,?_⟩
  all_goals dsimp only [stripe,stop,packed,dense,dest,temp] at *; omega

/-- Choose the geometry operands inside the 81-word extended frame. Every other
operand retains its value for the tally, cube, public directory and entry routines. -/
def fields (old : Fin 81 → Word w) (fresh u k o b off ell : ℕ) (j : Fin 81) : Word w :=
  let l := output fresh u k o b w
  match j.val+31 with
  | 96 => word w off
  | 97 => word w ell
  | 98 => word w (dense fresh u k o b)
  | 99 => word w (packed fresh u k o b w)
  | 100 => word w (GeometryOutput.packetCount u k o b)
  | 101 => word w w
  | 104 => word w l.refs
  | 105 => word w l.temp
  | 106 => word w l.dest
  | 107 => word w l.count
  | 108 => word w l.width
  | _ => old j

/-- Existing core, tally, cube and placement-frame operands retain their selected
values when the geometry fields are filled. -/
theorem fields_other (old : Fin 81 → Word w) (fresh u k o b off ell : ℕ) (j : Fin 81)
    (other : j.val+31 ∉ [96,97,98,99,100,101,104,105,106,107,108]) :
    fields old fresh u k o b off ell j = old j := by
  unfold fields
  split <;> simp_all

private theorem atField (m : Memory w) (pub : Arg → Word w) (fs : Fin 81 → Word w)
    (j : ℕ) (hj : 31 ≤ j) (ht : j ≤ 111) :
    ExtendedFrame.installed m (pub 0).val fs ((pub 0).val+j) = fs ⟨j-31,by omega⟩ := by
  simpa only [Nat.add_assoc,Nat.add_sub_of_le hj] using
    ExtendedFrame.installed_at m (pub 0).val fs (⟨j-31,by omega⟩ : Fin 81)

/-- The exact memory image of the 81-word native frame installer supplies every
geometry-stage operand with its intended value. -/
theorem installed (m : Memory w) (pub : Arg → Word w) (old : Fin 81 → Word w)
    (fresh u k o b off ell : ℕ) (ho : off < 2^w) (he : ell < 2^w)
    (room : stop fresh u k o b w < 2^w) :
    let a := stripe fresh u k o b off ell
    let m' := ExtendedFrame.installed m (pub 0).val (fields old fresh u k o b off ell)
    a.At w (readings pub) (readings m') ∧
      GeometryAdvicePrepare.frame98 pub m' a.dense (packed fresh u k o b w) a.words ∧
      (output fresh u k o b w).loaded pub m' := by
  have hw : w < 2^w := Nat.lt_pow_self (by decide)
  have hcount : GeometryOutput.packetCount u k o b < 2^w := by unfold stop at room; omega
  have hd : dense fresh u k o b < 2^w := by unfold stop packed at room; omega
  let fs := fields old fresh u k o b off ell
  have field (j : ℕ) (lo : 31 ≤ j) (hi : j ≤ 111) := atField m pub fs j lo hi
  dsimp only
  change (stripe fresh u k o b off ell).At w (readings pub)
      (readings (ExtendedFrame.installed m (pub 0).val fs)) ∧ _
  simp (config := {decide := true}) [Stripe.At,stripe,frameField,readings,GeometryAdvicePrepare.frame98,
    GeometryOutput.Layout.loaded,field,fs,fields,word_val _ off ho,word_val _ ell he,
    word_val _ _ hd,word_val _ _ hcount,word_val _ _ hw]

end GeometryAdvice.Allocation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.GeometryOutputPrefix
section
/-! # Contiguous subarrays of the native geometry result

Prefixing a word array keeps its stable numerical order and preserves the other
frame's validity wire. The existing physical interpreter writes both arrays in
one execution.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryOutput

open VPVNP VerifierNetwork GeometryFrameEncoding

variable {σ : Type*} [Fintype σ] {a b o : ℕ}

/-- One physical word array followed by an arbitrary further array and a validity flag. -/
noncomputable def prepend (p : Frame σ (Fin a × Fin b)) (f : Frame σ (Outputs o b)) :
    Frame σ (Outputs (a+o) b) :=
  (Crossing.parallelFrame p f).select (Sum.elim
    (fun q => Fin.addCases (fun i => Sum.inl (i,q.2)) (fun i => Sum.inr (.inl (i,q.2))) q.1)
    (fun _ => Sum.inr (.inr ())))

@[simp] theorem prepend_first (p : Frame σ (Fin a × Fin b)) (f : Frame σ (Outputs o b))
    (x : σ → Bool) (i : Fin a) (j : Fin b) :
    (prepend p f).eval x (.inl (i.castAdd o,j)) = p.eval x (i,j) := by simp [prepend]

@[simp] theorem prepend_rest (p : Frame σ (Fin a × Fin b)) (f : Frame σ (Outputs o b))
    (x : σ → Bool) (i : Fin o) (j : Fin b) :
    (prepend p f).eval x (.inl (Fin.natAdd a i,j)) = f.eval x (.inl (i,j)) := by simp [prepend]

@[simp] theorem prepend_valid (p : Frame σ (Fin a × Fin b)) (f : Frame σ (Outputs o b))
    (x : σ → Bool) : (prepend p f).eval x (.inr ()) = f.eval x (.inr ()) := by simp [prepend]

@[simp] theorem prepend_size (p : Frame σ (Fin a × Fin b)) (f : Frame σ (Outputs o b)) :
    (prepend p f).size = p.size+f.size := by simp [prepend]

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA GeometryAdvice DiagonalResidueRAM
variable {u w : ℕ}

/-- A successful native reconstruction produces the two contiguous addressed arrays with
their original Boolean-frame values, and every address below the scratch allocation is preserved. -/
theorem prefix_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : BroadcastFrame) (st : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (l : Layout) (base start : ℕ) (src : Fin u → ℕ) (p : Frame σ (Fin a × Fin b))
    (rest : Frame σ (Outputs o b)) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (fit : f.Fits w (pub 0).val) (space : st.Fits f w (pub 0).val) :
    let t := compile (prepend p rest) pins
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    Placement pub l base start st.dense src t → PhysicalInput pub m f st L P l base start src t x →
    rest.eval input (.inr ()) = true →
    ∃ es z mz, Runs pub mac reconstruct s m es z mz ∧ traceCost es ≤ GeometryAdvice.cost w u t.size (a+o) b ∧
      (∀ i : Fin a, mz (l.dest+i.val) = word w (ParseBatchSort.value fun j => p.eval input (i,j))) ∧
      (∀ i : Fin o, mz (l.dest+a+i.val) = word w (ParseBatchSort.value fun j => rest.eval input (.inl (i,j)))) ∧
      ∀ addr, addr < base → addr < start → addr < l.temp → addr < l.dest → addr < st.dense → mz addr = m addr := by
  intro t input place h valid
  have hv : validBit t (Sum.elim x Fin.elim0) = true :=
    (compiled_valid (prepend p rest) pins _).trans ((prepend_valid p rest input).trans valid)
  obtain ⟨es,z,mz,run,ct,_,out⟩ := reconstruct_runs pub mac s m f st L P l base start src t x fit space place h hv
  have raw (i : Fin (a+o)) : mz (l.dest+i.val) = word w (ParseBatchSort.value fun j =>
      (prepend p rest).eval input (.inl (i,j))) :=
    (out.words i).trans (congrArg (word w) (congrArg ParseBatchSort.value (funext fun j => bit_eval ..)))
  refine ⟨es,z,mz,run,ct,fun i => ?_,fun i => ?_,?_⟩
  · simpa using raw (i.castAdd o)
  · simpa [Nat.add_assoc] using raw (Fin.natAdd a i)
  · intro addr hv hp ht hd hs
    exact (out.outside addr (Or.inl hv) (Or.inl hp) (Or.inl ht) (Or.inl hd)).trans
      (st.image_outside m (Or.inl hs))

end GeometryOutput

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.GeometryAdviceAllocatedInput
section
/-! # Geometry operands in the actual extended-frame initialization image -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvice.Allocation

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryFrameEncoding

variable {w u o b : ℕ}

/-- Initializing the extended frame preserves all seven core broadcast fields. -/
theorem broadcast_installed (m : Memory w) (pub : Arg → Word w) (fs : Fin 81 → Word w)
    (f : BroadcastFrame) (frame : f.At (readings pub) (readings m)) :
    f.At (readings pub) (readings (ExtendedFrame.installed m (pub 0).val fs)) := by
  have field (i : ℕ) (hi : i < 31) : frameField (readings pub)
      (readings (ExtendedFrame.installed m (pub 0).val fs)) i =
        frameField (readings pub) (readings m) i :=
    congrArg Fin.val (ExtendedFrame.installed_outside m _ fs _ (Or.inl (Nat.add_lt_add_left hi _)))
  simpa only [BroadcastFrame.At,field 0 (by decide),field 1 (by decide),field 2 (by decide),
    field 3 (by decide),field 4 (by decide),field 5 (by decide),field 25 (by decide)] using frame

/-- Placing the advised packet in physical processor literals and installing the fixed
extended frame produces the entire input to the placement circuit. All valuation, packed
descriptor, gather, and output banks can contain arbitrary scratch on entry. -/
theorem physicalInput (pub : Arg → Word w) (m : Memory w) (old : Fin 81 → Word w)
    (fresh off ell : ℕ) (f : BroadcastFrame) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (src : Fin u → ℕ) (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool)
    (dims : L.processors = f.processors ∧ L.literal = f.literal ∧ L.stride = f.stride)
    (frame : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (srcBefore : ∀ i, src i < fresh)
    (srcClear : ∀ i, src i < (pub 0).val+31 ∨ (pub 0).val+112 ≤ src i)
    (source : ∀ i, m (src i) = wordBit w (x i))
    (ho : off < 2^w) (he : ell < 2^w) (room : stop fresh u t.size o b w < 2^w) :
    let a := stripe fresh u t.size o b off ell
    let start := packed fresh u t.size o b w
    let l := output fresh u t.size o b w
    let fs := fields old fresh u t.size o b off ell
    let pins := a.install P (serialized (packet (w := w) fresh start t src))
    pins.ContainsInput m →
      PhysicalInput pub (ExtendedFrame.installed m (pub 0).val fs) f a L P l fresh start src t x := by
  intro a start l fs pins h
  obtain ⟨st,hpack,hoFrame⟩ := installed m pub old fresh u t.size o b off ell ho he room
  refine ⟨dims,?_,broadcast_installed m pub fs f frame,st,rfl,hpack,hoFrame,?_,?_⟩
  · intro j hj
    change j < pins.header.length at hj
    rw [Pins.ProcessorFields.header_length,dims.1,dims.2.2] at hj
    exact (ExtendedFrame.installed_outside m _ fs _ (Or.inl (by have := fit.input; omega))).trans
      (h j (by rw [Pins.ProcessorFields.header_length,dims.1,dims.2.2]; exact hj))
  · intro i
    exact (ExtendedFrame.installed_outside m _ fs _ (srcClear i)).trans (source i)
  · intro i
    left
    change src i < dense fresh u t.size o b
    unfold dense dest temp
    have := srcBefore i
    omega

end GeometryAdvice.Allocation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeExpansionValue
section
/-! # The native expansion as a sum of owned-cell products and checked residues

The pre-call code includes the real geometry reconstruction, public directories and
routing. Its returns determine the live private inputs. Each cell's independent
signed choices factor out of the actual post-call occurrence and tally continuation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM TeamContraction CellDispatch
open scoped BigOperators Classical

variable {w : ℕ}

/-- All stages that prepare the true cell-call arguments, including the complete route. -/
def prepareExpansion (epochs groups arguments : Code) : Code :=
  .block [epochs,Packing.Directory.ISA.program,groups,route,arguments]

/-- Populate the selected occurrence records and turn their checked subtotals into query bits. -/
def finishExpansion (occurrences : Code) : Code := .seq occurrences DiagonalTallyRAM.complete

private theorem expansion_split (epochs groups arguments occurrences : Code) {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {s m es t mt} :
    Runs pub mac (expansionBody epochs groups arguments occurrences) s m es t mt ↔
      Runs pub mac (.seq (prepareExpansion epochs groups arguments) (.seq callOwnedCells (finishExpansion occurrences))) s m es t mt :=
  Runs.block_append_iff (a := [epochs,Packing.Directory.ISA.program,groups,route,arguments])
    (b := [callOwnedCells,occurrences,DiagonalTallyRAM.complete]) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)

variable (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (epochs groups arguments occurrences : Code)

/-- The exact dependent product of the real preparation, private call directory and
final tally paths. No extra machine choices are introduced by the equivalence. -/
noncomputable def expansionReturnEquiv :
    (Σ p : Returns (prepareExpansion epochs groups arguments) pub mac s m,
      Σ c : Returns callOwnedCells pub mac p.val.2.1 p.val.2.2,
      Returns (finishExpansion occurrences) pub mac c.val.2.1 c.val.2.2) ≃
    Returns (expansionBody epochs groups arguments occurrences) pub mac s m := by
  let prepare := prepareExpansion epochs groups arguments
  let finish := finishExpansion occurrences
  let e : Returns (.seq prepare (.seq callOwnedCells finish)) pub mac s m ≃
      Returns (expansionBody epochs groups arguments occurrences) pub mac s m :=
    Equiv.subtypeEquivRight (fun _ => (expansion_split epochs groups arguments occurrences).symm)
  exact (Equiv.sigmaCongrRight fun p : Returns prepare pub mac s m => seqReturnEquiv callOwnedCells finish pub mac p.val.2.1 p.val.2.2).trans
    ((seqReturnEquiv prepare (.seq callOwnedCells finish) pub mac s m).trans e)

/-- Event histories and final states under the expansion path correspondence. -/
theorem expansionReturnEquiv_val (p : Returns (prepareExpansion epochs groups arguments) pub mac s m)
    (c : Returns callOwnedCells pub mac p.val.2.1 p.val.2.2)
    (z : Returns (finishExpansion occurrences) pub mac c.val.2.1 c.val.2.2) :
    (expansionReturnEquiv pub mac s m epochs groups arguments occurrences ⟨p,c,z⟩).val =
      (p.val.1 ++ (c.val.1 ++ z.val.1),z.val.2) := rfl

private theorem finish_det (hd : occurrences.deterministic = true) :
    (finishExpansion occurrences).deterministic = true := by
  simp only [finishExpansion,Code.deterministic,hd,
    show DiagonalTallyRAM.complete.deterministic = true by decide,Bool.and_self]

private theorem finish_sub (hd : occurrences.deterministic = true) :
    Subsingleton (Returns (finishExpansion occurrences) pub mac s m) := by
  constructor
  intro a b
  obtain ⟨he,hs,hm⟩ := a.property.unique_of_deterministic (finish_det occurrences hd) b.property
  exact Subtype.ext (Prod.ext he (Prod.ext hs hm))

/-- The actual post-call tally-and-entry value. Deterministic tally code either rejects
or supplies a unique serialized query to the staged matrix reader. -/
noncomputable def tallyValue (hd : occurrences.deterministic = true) : ℤ :=
  have := finish_sub pub mac s m occurrences hd
  letI := Fintype.ofFinite (Returns (finishExpansion occurrences) pub mac s m)
  ∑ z : Returns (finishExpansion occurrences) pub mac s m,
    pathWeight z.val.1 * leadMultiplicity pub mac z.val.2.1 z.val.2.2

/-- A successful unsigned subtotal and occurrence scan contributes precisely the
entry determined by its true output registers and serialized memory. -/
theorem tallyValue_of_return (hd : occurrences.deterministic = true) (hu : occurrences.unsigned = true)
    {es t mt} (r : Runs pub mac (finishExpansion occurrences) s m es t mt) :
    tallyValue pub mac s m occurrences hd = leadMultiplicity pub mac t mt := by
  let z : Returns (finishExpansion occurrences) pub mac s m := ⟨(es,t,mt),r⟩
  have := finish_sub pub mac s m occurrences hd
  let := Fintype.ofFinite (Returns (finishExpansion occurrences) pub mac s m)
  change (∑ y : Returns _ _ _ _ _, pathWeight y.val.1 * leadMultiplicity pub mac y.val.2.1 y.val.2.2) = _
  rw [Fintype.sum_subsingleton _ z]
  have unsigned : (finishExpansion occurrences).unsigned = true := by
    simp only [finishExpansion,Code.unsigned,hu,show DiagonalTallyRAM.complete.unsigned = true by decide,Bool.and_self]
  have plus : pathWeight es = 1 := by
    apply List.prod_eq_one
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    simp [(r.unsigned_events unsigned a ha).2,TeamRAM.Sign.value]
  change pathWeight es * _ = _
  rw [plus,one_mul]

/-- Every preparation return selects the corresponding physically addressed finite cell
histories. Their signed sum multiplies one common post-call tally value. -/
theorem expansion_signed_sum (hd : occurrences.deterministic = true)
    (choices : List (Word w) → Finset Outcome) (spec : ∀ v o, o ∈ choices v ↔ mac 0 v o.1 = some o.2)
    (frameFit : (pub 0).val+15 < 2^w)
    (room : ∀ p : Returns (prepareExpansion epochs groups arguments) pub mac s m,
      let f := Frame.ofMemory pub p.val.2.2
      f.base+3*f.count ≤ 2^w)
    [Fintype (Returns (prepareExpansion epochs groups arguments) pub mac s m)]
    [Fintype (Returns (expansionBody epochs groups arguments occurrences) pub mac s m)] :
    (∑ z : Returns (expansionBody epochs groups arguments occurrences) pub mac s m,
      pathWeight z.val.1 * leadMultiplicity pub mac z.val.2.1 z.val.2.2) =
    ∑ p : Returns (prepareExpansion epochs groups arguments) pub mac s m,
      let f := Frame.ofMemory pub p.val.2.2
      pathWeight p.val.1 * ((∑ es ∈ f.histories pub p.val.2.2 choices, pathWeight es) *
        tallyValue pub mac (cellBank pub mac p.val.2.1 p.val.2.2) p.val.2.2 occurrences hd) := by
  let Prep := Returns (prepareExpansion epochs groups arguments) pub mac s m
  let Calls (p : Prep) := Returns callOwnedCells pub mac p.val.2.1 p.val.2.2
  let Tally (p : Prep) (c : Calls p) := Returns (finishExpansion occurrences) pub mac c.val.2.1 c.val.2.2
  let : ∀ p : Prep, Fintype (Calls p) := fun p =>
    Fintype.ofEquiv _ (cellHistoriesEquiv pub mac p.val.2.1 p.val.2.2 spec frameFit (room p)).symm
  let : ∀ (p : Prep) (c : Calls p), Fintype (Tally p c) := fun p c => by
    have := finish_sub pub mac c.val.2.1 c.val.2.2 occurrences hd
    exact Fintype.ofFinite _
  let e := expansionReturnEquiv pub mac s m epochs groups arguments occurrences
  rw [← e.sum_comp (fun z => pathWeight z.val.1 * leadMultiplicity pub mac z.val.2.1 z.val.2.2),Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro p _
  dsimp only
  rw [Fintype.sum_sigma,← cell_sum_with pub mac p.val.2.1 p.val.2.2 spec frameFit (room p)
    (fun t mt => tallyValue pub mac t mt occurrences hd),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  change (∑ z : Tally p c, pathWeight (p.val.1 ++ (c.val.1 ++ z.val.1)) *
    leadMultiplicity pub mac z.val.2.1 z.val.2.2) = pathWeight p.val.1 *
      (pathWeight c.val.1 * ∑ z : Tally p c, pathWeight z.val.1 * leadMultiplicity pub mac z.val.2.1 z.val.2.2)
  simp only [Finset.mul_sum,pathWeight,List.map_append,List.prod_append,mul_assoc]

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativePreparedRoute
section
/-! # Native argument preparation after the true routing choices

A successful deterministic public geometry and directory prefix is shared by every
preparation path. Each admitted sender word then gives one route return. Its post-fold
memory and its bank are the input for the physical argument preparation, retaining
any further guesses made by that code.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM TeamContraction Transmission
open scoped BigOperators Classical

variable {w : ℕ}

/-- Public geometry, interval layout and group emission before the four native routing stages. -/
def beforeRoute (epochs groups : Code) : Code := .block [epochs,Packing.Directory.ISA.program,groups]

private theorem prepare_iff {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m es t mt}
    (epochs groups arguments : Code) :
    Runs pub mac (prepareExpansion epochs groups arguments) s m es t mt ↔
      Runs pub mac (.seq (beforeRoute epochs groups) (.seq route arguments)) s m es t mt :=
  Runs.block_append_iff (a := [epochs,Packing.Directory.ISA.program,groups]) (b := [route,arguments])
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)

variable (epochs groups arguments : Code) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es t mt} (pre : Runs pub mac (beforeRoute epochs groups) s m es t mt)
    (det : (beforeRoute epochs groups).deterministic = true)

include pre det in
/-- On rejected routed inputs, completing the entire argument preparation is impossible. -/
theorem prepare_empty_of_route (empty : IsEmpty (Returns route pub mac t mt)) :
    IsEmpty (Returns (prepareExpansion epochs groups arguments) pub mac s m) := by
  constructor
  rintro ⟨⟨fs,z,mz⟩,r⟩
  obtain ⟨_,_,_,_,_,start,next⟩ := Runs.seq_iff.mp ((prepare_iff epochs groups arguments).mp r)
  obtain ⟨_,rfl,rfl⟩ := pre.unique_of_deterministic det start
  obtain ⟨u,mu,hs,_,_,rt,_⟩ := Runs.seq_iff.mp next
  exact empty.false ⟨(hs,u,mu),rt⟩

/-- Appending each possible native argument construction to its particular routed
state identifies every complete preparation return, with exact multiplicities. -/
noncomputable def prepareRouteEquiv {B : Type*} (routePaths : B ≃ Returns route pub mac t mt) :
    (Σ b : B, Returns arguments pub mac (routePaths b).val.2.1 (routePaths b).val.2.2) ≃
      Returns (prepareExpansion epochs groups arguments) pub mac s m := by
  let go (a : Σ b : B, Returns arguments pub mac (routePaths b).val.2.1 (routePaths b).val.2.2) :
      Returns (prepareExpansion epochs groups arguments) pub mac s m :=
    ⟨(es ++ ((routePaths a.1).val.1 ++ a.2.val.1),a.2.val.2),
      (prepare_iff epochs groups arguments).mpr (pre.seq ((routePaths a.1).property.seq a.2.property))⟩
  refine Equiv.ofBijective go ⟨?_,?_⟩
  · rintro ⟨a,x⟩ ⟨b,y⟩ eq
    have he : (es++((routePaths a).val.1++x.val.1),x.val.2) =
      (es++((routePaths b).val.1++y.val.1),y.val.2) := congrArg Subtype.val eq
    obtain ⟨h,state⟩ := Prod.mk.inj he
    have same := List.append_cancel_left h
    obtain ⟨ev,reg,mem⟩ := (routePaths a).property.eq_of_shared_events (routePaths b).property same
    have ab : a = b := routePaths.injective (Subtype.ext (Prod.ext ev (Prod.ext reg mem)))
    subst b
    have xy : x = y := Subtype.ext (Prod.ext (List.append_cancel_left same) state)
    subst y
    rfl
  · rintro ⟨⟨fs,z,mz⟩,r⟩
    obtain ⟨_,_,_,_,rfl,start,next⟩ := Runs.seq_iff.mp ((prepare_iff epochs groups arguments).mp r)
    obtain ⟨rfl,rfl,rfl⟩ := pre.unique_of_deterministic det start
    obtain ⟨v,mv,rs,as,rfl,rt,ra⟩ := Runs.seq_iff.mp next
    obtain ⟨b,rb⟩ := routePaths.surjective ⟨(rs,v,mv),rt⟩
    have e := congrArg Subtype.val rb
    change (routePaths b).val = (rs,v,mv) at e
    have eqs : (routePaths b).val.2.1 = v := congrArg (fun x => x.2.1) e
    have eqm : (routePaths b).val.2.2 = mv := congrArg (fun x => x.2.2) e
    refine ⟨⟨b,⟨(as,z,mz),eqs ▸ eqm ▸ ra⟩⟩,?_⟩
    apply Subtype.ext
    change (es ++ ((routePaths b).val.1 ++ as),(z,mz)) = _
    rw [e]

/-- Exact chronological guess and post-state components, including all subsequent
argument-preparation choices after the public and physical routing history. -/
theorem prepareRouteEquiv_val {B : Type*} (routePaths : B ≃ Returns route pub mac t mt)
    (b : B) (x : Returns arguments pub mac (routePaths b).val.2.1 (routePaths b).val.2.2) :
    (prepareRouteEquiv epochs groups arguments pre det routePaths ⟨b,x⟩).val =
      (es ++ ((routePaths b).val.1 ++ x.val.1),x.val.2) := rfl

/-- In particular a fitted deterministic typed argument constructor gives a single
complete preparation for each admitted physical sender word. Its actual output bank
and memory are precisely the constructor's output. -/
noncomputable def deterministicPreparationEquiv {B : Type*} (routePaths : B ≃ Returns route pub mac t mt)
    (argDet : arguments.deterministic = true)
    (build : ∀ b : B, Returns arguments pub mac (routePaths b).val.2.1 (routePaths b).val.2.2) :
    B ≃ Returns (prepareExpansion epochs groups arguments) pub mac s m := by
  let choice : B ≃ (Σ b : B, Returns arguments pub mac (routePaths b).val.2.1 (routePaths b).val.2.2) :=
    { toFun b := ⟨b,build b⟩
      invFun p := p.1
      left_inv _ := rfl
      right_inv := fun ⟨b,x⟩ => by
        obtain ⟨he,hr,hm⟩ := (build b).property.unique_of_deterministic argDet x.property
        have eq : build b = x := Subtype.ext (Prod.ext he (Prod.ext hr hm))
        exact congrArg (Sigma.mk b) eq }
  exact choice.trans (prepareRouteEquiv epochs groups arguments pre det routePaths)

/-- The chronological value after deterministic argument initialization. -/
theorem deterministicPreparationEquiv_val {B : Type*} (routePaths : B ≃ Returns route pub mac t mt)
    (argDet : arguments.deterministic = true)
    (build : ∀ b : B, Returns arguments pub mac (routePaths b).val.2.1 (routePaths b).val.2.2) (b : B) :
    (deterministicPreparationEquiv epochs groups arguments pre det routePaths argDet build b).val =
      (es ++ ((routePaths b).val.1 ++ (build b).val.1),(build b).val.2) := rfl

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeOwnedProduct
section
/-! # The full native evaluation sum in terms of owned sparse cells

Each fresh substituted index gives one initial pin preparation. Every subsequent
successful argument preparation determines the true cell directory in memory.
Its signed contribution is the owned sparse product times the checked tally
and matrix-entry continuation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CellDispatch CompactMachine CellMacro.Generator Pins
open scoped BigOperators Classical

variable {w d h n : ℕ}

/-- Actual sparse inputs for the private directory after argument materialization.
Each owned burst contains the canonical serialized statement and meets its two clocks. -/
structure PreparedCells (d h n : ℕ) (pub : Arg → Word w) (m : Memory w) where
  /-- Local sparse statement and boundary bits per physical row. -/
  cell : ℕ → CellInput
  /-- The burst's end address fits in the machine address space. -/
  span : ∀ i < (CellDispatch.Frame.ofMemory pub m).count,
    (m ((CellDispatch.Frame.ofMemory pub m).address i)).val = (CellDispatch.Frame.ofMemory pub m).team →
    (m ((CellDispatch.Frame.ofMemory pub m).address i+1)).val+(m ((CellDispatch.Frame.ofMemory pub m).address i+2)).val ≤ 2^w
  /-- The burst fits the team's square-root allowance. -/
  cap : ∀ i < (CellDispatch.Frame.ofMemory pub m).count,
    (m ((CellDispatch.Frame.ofMemory pub m).address i)).val = (CellDispatch.Frame.ofMemory pub m).team →
    (m ((CellDispatch.Frame.ofMemory pub m).address i+2)).val ≤ TeamScales.width n (1/2)
  /-- The actual words fetched by each owned call decode to the stated local sparse input. -/
  words : ∀ i < (CellDispatch.Frame.ofMemory pub m).count,
    (m ((CellDispatch.Frame.ofMemory pub m).address i)).val = (CellDispatch.Frame.ofMemory pub m).team →
    TeamRAM.previous m ((CellDispatch.Frame.ofMemory pub m).burst m i) = CompactFrame.pack w (serialized d (cell i).stmt)
  /-- The compiled cell statement fits the fixed generator's stack depth. -/
  depth : ∀ i < (CellDispatch.Frame.ofMemory pub m).count,
    (m ((CellDispatch.Frame.ofMemory pub m).address i)).val = (CellDispatch.Frame.ofMemory pub m).team →
    ((cell i).directory.program (cell i).privateWires).FitsDepth d h
  /-- The complete private tape generator and validator fit the allowed private steps. -/
  clock : ∀ i < (CellDispatch.Frame.ofMemory pub m).count,
    (m ((CellDispatch.Frame.ofMemory pub m).address i)).val = (CellDispatch.Frame.ofMemory pub m).team →
    2*(cell i).allowance w d ≤ n^25

/-- Integer product of the actual sparse directories' private signed sums on this team. -/
noncomputable def PreparedCells.product {pub : Arg → Word w} {m : Memory w} (C : PreparedCells d h n pub m) : ℤ :=
  let f := CellDispatch.Frame.ofMemory pub m
  ((f.ownedRows m 0 f.count).map (fun i => (C.cell i).weight)).prod

/-- The finite private native outcomes on the prepared physical argument banks have
the same signed sum as their exact sparse cell product. -/
theorem PreparedCells.histories {pub : Arg → Word w} {m : Memory w} (C : PreparedCells d h n pub m) (hw : 0 < w) :
    (∑ es ∈ (CellDispatch.Frame.ofMemory pub m).histories pub m (choices (generate d h) n), pathWeight es) = C.product :=
  sparse_directory_sum pub C.cell hw C.span C.cap C.words C.depth C.clock

variable (pub : Arg → Word w) (routines : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (d h n : ℕ) (epochs groups arguments occurrences : Code)

local notation "mac" => install (generate d h) n routines

/-- Exact end-to-end evaluation-branch sum. The local clocks and addressing hypotheses
concern the physical cell inputs, and no assertion about the final polynomial is needed. -/
theorem evaluate_owned_product {k : ℕ} (pins : (Fin k → Bool) ≃ Pins.Return pub mac s m)
    (hd : occurrences.deterministic = true) (hw : 0 < w) (hf : (pub 0).val+15 < 2^w)
    (room : ∀ (b : Fin k → Bool) (p : Returns (prepareExpansion epochs groups arguments) pub mac
      (pins b).val.2.1 (pins b).val.2.2),
      let f := CellDispatch.Frame.ofMemory pub p.val.2.2
      f.base+3*f.count ≤ 2^w)
    (C : ∀ (b : Fin k → Bool) (p : Returns (prepareExpansion epochs groups arguments) pub mac
      (pins b).val.2.1 (pins b).val.2.2), PreparedCells d h n pub p.val.2.2)
    [Fintype (Returns (evaluate epochs groups arguments occurrences) pub mac s m)]
    [∀ b : Fin k → Bool, Fintype (Returns (prepareExpansion epochs groups arguments) pub mac (pins b).val.2.1 (pins b).val.2.2)]
    [∀ b : Fin k → Bool, Fintype (Returns (expansionBody epochs groups arguments occurrences) pub mac (pins b).val.2.1 (pins b).val.2.2)]
    [∀ (b : Fin k → Bool) (z : Returns (expansionBody epochs groups arguments occurrences) pub mac
      (pins b).val.2.1 (pins b).val.2.2), Fintype (Returns leadEntry pub mac z.val.2.1 z.val.2.2)] :
    (∑ z : Returns (evaluate epochs groups arguments occurrences) pub mac s m, pathWeight z.val.1) =
    ∑ b : Fin k → Bool, ∑ p : Returns (prepareExpansion epochs groups arguments) pub mac (pins b).val.2.1 (pins b).val.2.2,
      pathWeight p.val.1 * ((C b p).product * tallyValue pub mac
        (cellBank pub mac p.val.2.1 p.val.2.2) p.val.2.2 occurrences hd) := by
  rw [evaluate_sum pub mac epochs groups arguments occurrences s m pins]
  apply Finset.sum_congr rfl
  intro b _
  rw [expansion_signed_sum pub mac _ _ epochs groups arguments occurrences hd (choices (generate d h) n)
    (mem_choices (generate d h) n routines) hf (room b)]
  apply Finset.sum_congr rfl
  intro p _
  dsimp only
  rw [(C b p).histories hw]

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalNativeClaims
section
/-! # A common subtotal broadcast is forced by the actual allocated native team paths

The data conditions describe the RAM before allocation. Every returning native path reads
the words and claims of that original memory. Once the physical team rows have passed,
there is only one possible common subtotal broadcast; the post-call continuation uses the
same event trace and final state as the actual allocated tally instructions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM
open DiagonalTallyMaterialize (Operand supplied)
open private force_field from OAI.Fused.B0265

variable {w : ℕ}

/-- Data in the genuine pre-allocation memory used by the compiled subtotal allocator. -/
structure AllocationInput (a : Arena) (pub : Arg → Word w) (m : Memory w)
    (os : List Operand) (xs : List (List Bool)) (p : ℕ) : Prop where
  /-- The real source counts, width, team and allocation base. -/
  seed : a.seed pub m p
  /-- Actual arithmetic and scratch bounds. -/
  fit : a.Fits w (pub 0).val
  /-- The extended-frame fields are addressable. -/
  frameFit : (pub 0).val+101 < 2^w
  /-- Every descriptor has its actual stored coordinate, place and digit words. -/
  operands : supplied m a.fresh p os
  /-- The allocation does not overwrite any operand-source word. -/
  operandsDisjoint : ∀ q, operandReads p os q → outsidePointers (pub 0).val q
  /-- All common-broadcast source bits are preserved by allocation. -/
  broadcastDisjoint : ∀ q, a.raw≤q → q<a.raw+(a.teams*a.dim)*a.width → outsidePointers (pub 0).val q
  /-- The physical descriptor count matches its list. -/
  count : os.length = a.count
  /-- Each coordinate is in the tally array. -/
  coords : ∀ o∈os, o.pair.1 < a.dim
  /-- All local integer increments fit the machine words. -/
  sums : ∀ c<a.dim, a.localRow os c < 2^w
  /-- The common fields are actual words of the allocated input tape. -/
  raw : DiagonalTallyBits.WordsAt m a.raw xs
  /-- There is one field for every team and coordinate. -/
  number : xs.length = a.teams*a.dim
  /-- Each broadcast field has the chosen bit width. -/
  lengths : ∀ bs∈xs, bs.length = a.width

/-- Converse for the entire allocator followed by its true tally evaluator. This
forces the caller's row even when the common broadcast is an arbitrary guess. -/
theorem allocateAndEvaluate_sound (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (xs : List (List Bool)) (p : ℕ)
    (h : AllocationInput a pub m os xs p) {es t mt} (run : Runs pub mac allocateAndEvaluate s m es t mt) :
    ∀ c<a.dim, word w (a.localRow os c) = claimWord a.frame xs a.team c := by
  obtain ⟨bs,u,mu,first,_,image,dir,out,ptr⟩ := allocateTallies_runs a pub mac s m p h.seed h.fit h.frameFit
  obtain ⟨v,mv,_,_,_,alloc,tail⟩ := Runs.seq_iff.mp run
  obtain ⟨_,eq,eqm⟩ := alloc.unique_of_deterministic (by decide) first
  subst v
  subst mv
  exact evaluateTallies_sound a pub mac u mu os xs p
    (a.source_after_allocation pub m mu os xs p h.fit image dir out ptr h.operands h.operandsDisjoint
      h.broadcastDisjoint h.count h.coords h.sums h.raw h.number h.lengths) tail

/-- A shared guess accepted by every actual allocator and subtotal program is exactly
the canonical encoding of their physical natural rows, bit for bit. -/
theorem broadcast_of_allocated_runs {R d width : ℕ} (rows : Fin R → Fin d → ℕ)
    (xs : List (List Bool)) (length : xs.length = R*d) (sizes : ∀ bs∈xs, bs.length = width)
    (widthFit : width ≤ w) (rowFit : ∀ i c, rows i c < 2^width) (arenas : Fin R → Arena)
    (pub : Fin R → Arg → Word w) (mac : Fin R → TeamOpcode.Macros w 8) (state : Fin R → Bank w)
    (mem : Fin R → Memory w) (os : Fin R → List Operand) (ptr : Fin R → ℕ)
    (dim : ∀ i, (arenas i).dim = d) (team : ∀ i, (arenas i).team = i.val)
    (source : ∀ i, AllocationInput (arenas i) (pub i) (mem i) (os i) xs (ptr i))
    (actual : ∀ i (c : Fin d), (arenas i).localRow (os i) c.val = rows i c)
    (returns : ∀ i, ∃ es t mt, Runs (pub i) (mac i) allocateAndEvaluate (state i) (mem i) es t mt) :
    xs = broadcast width rows := by
  apply force_field rows widthFit rowFit xs length sizes
  intro i j
  obtain ⟨es,t,mt,run⟩ := returns i
  have h := allocateAndEvaluate_sound (arenas i) (pub i) (mac i) (state i) (mem i) (os i) xs
    (ptr i) (source i) run j.val (j.isLt.trans_eq (dim i).symm)
  rw [team i,claimWord_fieldWord _ (dim i) xs i j,actual] at h
  exact h.symm

/-- The allocator, materializer, clear and subtotal completion are exactly the same
chronological instructions as the native evaluator's post-call continuation. -/
theorem allocateAndEvaluate_iff_finish {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es t mt} :
    Runs pub mac allocateAndEvaluate s m es t mt ↔
      Runs pub mac (Evaluator.finishExpansion (.seq allocateTallies prepareTallies)) s m es t mt := by
  constructor
  · intro r
    obtain ⟨_,_,xs,_,rfl,first,tail⟩ := Runs.seq_iff.mp r
    obtain ⟨_,_,ys,zs,rfl,second,last⟩ := Runs.seq_iff.mp tail
    simpa only [Evaluator.finishExpansion,List.append_assoc] using (first.seq second).seq last
  · intro r
    obtain ⟨_,_,_,zs,rfl,both,last⟩ := Runs.seq_iff.mp r
    obtain ⟨_,_,xs,ys,rfl,first,second⟩ := Runs.seq_iff.mp both
    simpa only [allocateAndEvaluate,evaluateTallies,List.append_assoc] using first.seq (second.seq last)

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeSenderAssignments
section
/-! # Removing the sender predicate from the local choice domain

The true source and routed word are independent of the team's locally guessed wires
when those words lie outside every earlier write. Thus a failed sender check rejects
all guesses, and otherwise every fixed-width local word has its own complete return.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ} {f : BroadcastFrame} (rows : ℕ → Range w) (pub : Arg → Word w) (m : Memory w)
    (frame : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (sep : ∀ i < (directoryFrame pub m 13).val, (rows i).scheduleSeparated (directoryFrame pub m 0) pub m f.teams)
    (peer : ∀ i < (directoryFrame pub m 13).val, (rows i).teamB.val < f.teams)
    (kept : ∀ k < (directoryFrame pub m 13).val, (rows k).selected (directoryFrame pub m 0) = some (some .sendData) →
      ∀ j < (rows k).width.val, ∀ i < k, (rows i).protectsCell (directoryFrame pub m 0) ((rows k).source.val+j) ∧
        (rows i).protectsCell (directoryFrame pub m 0) ((rows k).senderAddress pub m j))

/-- The single chronological Boolean string naming the local shared-wire choices. -/
abbrev LocalSlots := Fin (choiceOffset rows (directoryFrame pub m 0) (directoryFrame pub m 13).val) → Bool

/-- The physical sender check before any destination is written. -/
def SendersMatch : Prop :=
  ∀ i < (directoryFrame pub m 13).val, (rows i).senderMatches (directoryFrame pub m 0) pub m

include frame fit sep peer kept in
/-- The typed sender predicate on each actual guessed word is precisely the original
read-only comparison. Both addresses are preserved through all preceding writes. -/
theorem localSlots_check (b : LocalSlots rows pub m) :
    (∀ i < (directoryFrame pub m 13).val, (rows i).senderMatches (directoryFrame pub m 0) pub
      (tableMemory rows (directoryFrame pub m 0) pub m (decodeChoices rows (directoryFrame pub m 0) (List.ofFn b)) i)) ↔
      SendersMatch rows pub m := by
  have ht : (directoryFrame pub m 0).val = f.team := by simpa [directoryFrame,frameField,readings] using frame.1
  exact forall_congr' fun i => forall_congr' fun hi =>
    table_senderMatches_stable rows _ pub m _ i frame fit ht (fun j hj => sep j (hj.trans hi)) (peer i hi) (kept i hi)

/-- On true sender words the reindexing changes only the proofs carried by the subtype. -/
def localSlotsEquiv (yes : SendersMatch rows pub m) :
    LocalSlots rows pub m ≃ SenderWords rows pub m where
  toFun b := ⟨b,(localSlots_check rows pub m frame fit sep peer kept b).mpr yes⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl

include frame fit sep peer kept in
/-- An incorrect physical sender word rejects the entire local choice domain. -/
theorem noSenderWords (bad : ¬ SendersMatch rows pub m) : IsEmpty (SenderWords rows pub m) :=
  ⟨fun b => bad ((localSlots_check rows pub m frame fit sep peer kept b.val).mp b.property)⟩

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativePackedProduct
section
/-! # Evaluation with the actual typed cell translator

The generator in the private routine slot is arbitrary here. Its physical packed-row
contract supplies a genuine bounded private execution for each owned cell. This
allows the evaluator to run the concrete typed translator over delivered packet bytes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CellDispatch CompactMachine CellMacro.Generator

variable {w : ℕ}

/-- The local cell inputs and the argument words of an installed finite private generator.
The verified generator produces the sparse statement on the exact fetched bytes. -/
structure GeneratedCells (gen : Fragment IO) (n : ℕ) (pub : Arg → Word w) (m : Memory w) where
  /-- The finite sparse input at each actual row of the native directory. -/
  cell : ℕ → CellInput
  /-- Typed payload bits serialized at the actual burst location. -/
  payload : ℕ → List Bool
  /-- The fitted true burst, canonical bytes and private generator execution. -/
  packed : PackedRows (Frame.ofMemory pub m) m gen n payload (fun i => (cell i).stmt.expand [])

/-- The product of all independent private choices on the team's owned rows. -/
noncomputable def GeneratedCells.product {gen : Fragment IO} {n : ℕ} {pub : Arg → Word w} {m : Memory w}
    (C : GeneratedCells gen n pub m) : ℤ :=
  let f := Frame.ofMemory pub m
  ((f.ownedRows m 0 f.count).map (fun i => (C.cell i).weight)).prod

/-- Product formula from the native private machine's true row-generation runs. -/
theorem GeneratedCells.histories {gen : Fragment IO} {n : ℕ} {pub : Arg → Word w} {m : Memory w}
    (C : GeneratedCells gen n pub m) :
    (∑ es ∈ (Frame.ofMemory pub m).histories pub m (choices gen n), pathWeight es) = C.product := by
  unfold pathWeight
  rw [sum_directory pub gen n C.packed]
  unfold product
  congr 1
  apply List.map_congr_left
  intro i _
  exact value_external_directory ..

variable (pub : Arg → Word w) (routines : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (gen : Fragment IO) (n : ℕ) (epochs groups arguments occurrences : Code)

local notation "mac" => install gen n routines

/-- The native evaluator sum with the physically installed private machine, including
the concrete translator that reads compressed typed cell packets. The sparse product
counts only choices that its actual bounded native runs admit. -/
theorem evaluate_packed_product {k : ℕ} (pins : (Fin k → Bool) ≃ Pins.Return pub mac s m)
    (hd : occurrences.deterministic = true) (hf : (pub 0).val+15 < 2^w)
    (room : ∀ (b : Fin k → Bool) (p : Returns (prepareExpansion epochs groups arguments) pub mac
      (pins b).val.2.1 (pins b).val.2.2),
      let f := Frame.ofMemory pub p.val.2.2
      f.base+3*f.count ≤ 2^w)
    (C : ∀ (b : Fin k → Bool) (p : Returns (prepareExpansion epochs groups arguments) pub mac
      (pins b).val.2.1 (pins b).val.2.2), GeneratedCells gen n pub p.val.2.2)
    [Fintype (Returns (evaluate epochs groups arguments occurrences) pub mac s m)]
    [∀ b : Fin k → Bool, Fintype (Returns (prepareExpansion epochs groups arguments) pub mac (pins b).val.2.1 (pins b).val.2.2)]
    [∀ b : Fin k → Bool, Fintype (Returns (expansionBody epochs groups arguments occurrences) pub mac (pins b).val.2.1 (pins b).val.2.2)]
    [∀ (b : Fin k → Bool) (z : Returns (expansionBody epochs groups arguments occurrences) pub mac
      (pins b).val.2.1 (pins b).val.2.2), Fintype (Returns leadEntry pub mac z.val.2.1 z.val.2.2)] :
    (∑ z : Returns (evaluate epochs groups arguments occurrences) pub mac s m, pathWeight z.val.1) =
    ∑ b : Fin k → Bool, ∑ p : Returns (prepareExpansion epochs groups arguments) pub mac (pins b).val.2.1 (pins b).val.2.2,
      pathWeight p.val.1 * ((C b p).product * tallyValue pub mac
        (cellBank pub mac p.val.2.1 p.val.2.2) p.val.2.2 occurrences hd) := by
  rw [evaluate_sum pub mac epochs groups arguments occurrences s m pins]
  apply Finset.sum_congr rfl
  intro b _
  rw [expansion_signed_sum pub mac _ _ epochs groups arguments occurrences hd (choices gen n)
    (mem_choices gen n routines) hf (room b)]
  apply Finset.sum_congr rfl
  intro p _
  dsimp only
  rw [(C b p).histories]

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeEvalStartup
section
/-! # Dispatch of the physically initialized evaluator on either common tag

All setup, header and dispatch instructions are deterministic and unsigned. They
consume actual ticks, but no burst words or private choices. The accepted histories
of the whole table are therefore the selected branch histories at the remaining clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM TeamContraction Pins
open scoped BigOperators Classical
open private linked_iff withoutAccept noBurst positiveWeight from OAI.Fused.B0313

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The chronological startup and broadcast events before the selected body starts. -/
def dispatchPrefix (f : BroadcastFrame) (mb : Memory w) (pre broadcast : List (TeamRAM.Event w)) :
    List (TeamRAM.Event w) := pre ++ (broadcast ++ [branchRead f.dst mb,tick w])

variable (f : BroadcastFrame) (eval : Code)
    {s m pre u mu hs b mb}
    (start : Runs pub mac unitStartup s m pre u mu)
    (header : Runs pub mac readBroadcast u mu hs b mb)
    (stable : f.Stable (readings b))

private def enterStartup
    (x : Returns (selected f eval mb) pub mac (Function.update b 10 (mb f.dst)) mb) :
    Returns (withStartup eval) pub mac s m := by
  let branch : Runs pub mac (select eval) b mb (dispatchEvents f mb x.val.1) x.val.2.1 x.val.2.2 :=
    (select_iff f eval b mb stable).mpr ⟨_,rfl,x.property⟩
  exact ⟨(pre ++ (hs ++ dispatchEvents f mb x.val.1),x.val.2),linked_iff.mpr (start.seq (header.seq branch))⟩

/-- Every full evaluator return traverses the uniquely completed prefix, and every
selected-body return extends to the entire actual assembled opcode table. -/
noncomputable def startupReturnEquiv :
    Returns (selected f eval mb) pub mac (Function.update b 10 (mb f.dst)) mb ≃
      Returns (withStartup eval) pub mac s m := by
  refine Equiv.ofBijective (enterStartup f eval start header stable) ⟨?_,?_⟩
  · intro x y h
    have e := congrArg Subtype.val h
    change (pre ++ (hs ++ dispatchEvents f mb x.val.1),x.val.2) =
      (pre ++ (hs ++ dispatchEvents f mb y.val.1),y.val.2) at e
    obtain ⟨events,state⟩ := Prod.mk.inj e
    exact Subtype.ext (Prod.ext (by simpa [dispatchEvents] using events) state)
  · rintro ⟨⟨es,z,mz⟩,r⟩
    obtain ⟨b',m',fs,tail,rfl,first,next⟩ := Runs.seq_iff.mp (linked_iff.mp r)
    obtain ⟨rfl,rfl,rfl⟩ := start.unique_of_deterministic (by decide) first
    obtain ⟨u',mu',gs,body,rfl,bc,sel⟩ := Runs.seq_iff.mp next
    obtain ⟨rfl,rfl,rfl⟩ := header.unique_of_deterministic (by decide) bc
    obtain ⟨fs,rfl,go⟩ := (select_iff f eval b mb stable).mp sel
    exact ⟨⟨(fs,z,mz),go⟩,rfl⟩

/-- The exact event and post-state projections of the startup equivalence. -/
theorem startupReturnEquiv_val
    (x : Returns (selected f eval mb) pub mac (Function.update b 10 (mb f.dst)) mb) :
    (startupReturnEquiv f eval start header stable x).val =
      (dispatchPrefix f mb pre hs ++ x.val.1,x.val.2) := by
  change (pre ++ (hs ++ dispatchEvents f mb x.val.1),x.val.2) = _
  simp [dispatchPrefix,dispatchEvents]

include start header in
/-- The common startup and dispatch contributes unit sign, no bursts, no private
choices, and exactly the lengths of the two traces plus the two selector instructions. -/
theorem dispatchPrefix_effects :
    Within (pre.length+hs.length+2) 0 0 (dispatchPrefix f mb pre hs) ∧
      pathWeight (dispatchPrefix f mb pre hs) = 1 := by
  have a := start.unsigned_events (by decide)
  have h := header.unsigned_events (by decide)
  have la := start.deterministic_cost (by decide)
  have lh := header.deterministic_cost (by decide)
  have ca := noBurst la
  have ch := noBurst lh
  have complete (x : TeamRAM.Event w) (hx : x ∈ dispatchPrefix f mb pre hs) :
      x.action.extra = 0 ∧ x.choices = [] ∧ x.sign = .plus := by
    simp only [dispatchPrefix,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with first | second | rfl | rfl
    · exact ⟨ca x first,a x first⟩
    · exact ⟨ch x second,h x second⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
  have cost : traceCost (dispatchPrefix f mb pre hs) = pre.length+hs.length+2 := by
    simp only [dispatchPrefix,traceCost,RAMBuckets.cost_append]
    change traceCost pre + (traceCost hs + 2) = _
    omega
  exact ⟨⟨cost.le,fun e he => (complete e he).1.le,fun e he => by rw [(complete e he).2.1]; rfl⟩,
    positiveWeight fun e he => (complete e he).2.2⟩

private theorem within_prefix {pre tail : List (TeamRAM.Event w)} {cost ticks burst clock : ℕ}
    (preBounds : Within cost 0 0 pre) (exactCost : traceCost pre = cost) (fits : cost ≤ ticks) :
    Within ticks burst clock (pre++tail) ↔ Within (ticks-cost) burst clock tail := by
  have total : traceCost (pre++tail) = cost + traceCost tail := by
    rw [← exactCost]; exact RAMBuckets.cost_append ..
  constructor
  · intro x
    refine ⟨?_,fun e he => x.length e (List.mem_append_right _ he),fun e he => x.choices e (List.mem_append_right _ he)⟩
    change traceCost tail ≤ _
    have h : traceCost (pre++tail) ≤ ticks := x.cost
    omega
  · intro x
    refine ⟨?_,fun e he => ?_,fun e he => ?_⟩
    · change traceCost (pre++tail) ≤ _
      have h : traceCost tail ≤ ticks-cost := x.cost
      omega
    · exact (List.mem_append.mp he).elim (fun h => (preBounds.length e h).trans (Nat.zero_le _)) (x.length e)
    · exact (List.mem_append.mp he).elim (fun h => (preBounds.choices e h).trans (Nat.zero_le _)) (x.choices e)

/-- At the real processor-memory initialization, removing the startup prefix gives
exactly the budgeted selected-body paths, including at a cutoff strictly below the
longest body trace. -/
noncomputable def chargedStartupEquiv {L : Layout} (fields : ProcessorFields L)
    (initial : m = processorMemory fields w) (he : eval.withoutAccept = true)
    (ticks burst clock : ℕ) (fits : pre.length+hs.length+2 ≤ ticks) :
    {x : Returns (selected f eval mb) pub mac (Function.update b 10 (mb f.dst)) mb //
      Within (ticks-(pre.length+hs.length+2)) burst clock x.val.1} ≃
      NativePath (processorMachine (withStartup eval) pub mac s fields) ticks burst clock := by
  subst m
  let E := (startupReturnEquiv f eval start header stable).trans
    (returnAcceptEquiv (withStartup eval) pub mac s (processorMemory fields w) (withoutAccept he))
  apply Equiv.trans _ (boundedAcceptEquiv (withStartup eval) pub mac s fields ticks burst clock)
  apply E.subtypeEquiv
  intro x
  change _ ↔ Within ticks burst clock ((startupReturnEquiv f eval start header stable) x).val.1
  rw [startupReturnEquiv_val]
  apply Iff.symm
  apply within_prefix (dispatchPrefix_effects f start header).1 _ fits
  simp only [dispatchPrefix,traceCost,RAMBuckets.cost_append]
  change traceCost pre + (traceCost hs + 2) = _
  rw [start.deterministic_cost (by decide),header.deterministic_cost (by decide)]
  omega

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeBudgetValue
section
/-! # The charged signed value of an evaluator continuation

The finite enumeration uses the actual chronological private choice blocks. It works
on a post-prefix RAM image, including all writes already made by the startup table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM TeamContraction Pins
open scoped BigOperators Classical
open private Tapes tapesFinite from OAI.Fused.B0135

variable {w : ℕ}

/-- Returning native histories satisfying all three paper resource cutoffs on the current RAM image. -/
abbrev BoundedReturns (c : Code) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (ticks burst clock : ℕ) := {p : Returns c pub mac s m // Within ticks burst clock p.val.1}

/-- On any actual RAM image, the exact chronological choice blocks uniquely identify
every bounded return, including its final registers and memory. -/
instance finiteBoundedReturns (c : Code) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (ticks burst clock : ℕ) : Finite (BoundedReturns c pub mac s m ticks burst clock) := by
  let := tapesFinite ticks clock
  let key (x : BoundedReturns c pub mac s m ticks burst clock) : Tapes ticks clock :=
    ⟨x.val.val.1.map TeamRAM.Event.choices, by
      constructor
      · rw [List.length_map]
        have h := x.property.cost
        rw [RAMBuckets.cost_eq_length_add_probes] at h
        omega
      · intro b hb
        obtain ⟨e,he,rfl⟩ := List.mem_map.mp hb
        exact x.property.choices e he⟩
  apply Finite.of_injective key
  intro a b he
  have tapes : a.val.val.1.map TeamRAM.Event.choices = b.val.val.1.map TeamRAM.Event.choices := congrArg Subtype.val he
  have hr := a.val.property.execute
  rw [tapes,b.val.property.execute] at hr
  have same := (Option.some.inj hr).symm
  obtain ⟨_,ht,hm⟩ := a.val.property.eq_of_shared_events b.val.property (congrArg (· ++ []) same)
  exact Subtype.ext (Subtype.ext (Prod.ext same (Prod.ext ht hm)))

/-- Actual signed continuation value at a specified tick, burst and private-choice cutoff. -/
noncomputable def boundedValue (c : Code) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (ticks burst clock : ℕ) : ℤ :=
  letI := Fintype.ofFinite (BoundedReturns c pub mac s m ticks burst clock)
  ∑ p : BoundedReturns c pub mac s m ticks burst clock, pathWeight p.val.val.1

/-- Removing startup and common-tag dispatch from the fully charged initialized machine
leaves precisely the selected body's signed value at the remaining instruction budget. -/
theorem startup_selected_value (f : BroadcastFrame) (eval : Code) {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {L : Layout} (fields : ProcessorFields L) (s : Bank w)
    {pre u mu hs b mb} (start : Runs pub mac unitStartup s (processorMemory fields w) pre u mu)
    (header : Runs pub mac readBroadcast u mu hs b mb) (stable : f.Stable (readings b))
    (he : eval.withoutAccept = true) (ticks burst clock : ℕ) (fit : pre.length+hs.length+2 ≤ ticks) :
    nativeValue (processorMachine (withStartup eval) pub mac s fields) ticks burst clock =
      boundedValue (selected f eval mb) pub mac (Function.update b 10 (mb f.dst)) mb
        (ticks-(pre.length+hs.length+2)) burst clock := by
  let := Fintype.ofFinite (BoundedReturns (selected f eval mb) pub mac (Function.update b 10 (mb f.dst)) mb
    (ticks-(pre.length+hs.length+2)) burst clock)
  let := Fintype.ofFinite (NativePath (processorMachine (withStartup eval) pub mac s fields) ticks burst clock)
  let E := chargedStartupEquiv f eval start header stable fields rfl he ticks burst clock fit
  change (∑ p : NativePath _ ticks burst clock, pathWeight p.val) = ∑ p : BoundedReturns _ _ _ _ _ _ _ _, pathWeight p.val.val.1
  rw [← E.sum_comp (fun z => pathWeight z.val)]
  apply Finset.sum_congr rfl
  intro x _
  have events : (E x).val = dispatchPrefix f mb pre hs ++ x.val.val.1 :=
    congrArg Prod.fst (startupReturnEquiv_val f eval start header stable x.val)
  have pos := (dispatchPrefix_effects f start header).2
  rw [events]
  simp only [pathWeight,List.map_append,List.prod_append] at pos ⊢
  rw [pos,one_mul]

/-- If all real continuations meet their remaining resource allowances, the bounded
value is the signed sum over every native return. -/
theorem boundedValue_eq_sum (c : Code) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (ticks burst clock : ℕ) (budget : ∀ z : Returns c pub mac s m, Within ticks burst clock z.val.1)
    [Fintype (Returns c pub mac s m)] :
    boundedValue c pub mac s m ticks burst clock = ∑ z : Returns c pub mac s m, pathWeight z.val.1 := by
  let := Fintype.ofFinite (BoundedReturns c pub mac s m ticks burst clock)
  let E : Returns c pub mac s m ≃ BoundedReturns c pub mac s m ticks burst clock :=
    ⟨fun z => ⟨z,budget z⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  exact (E.sum_comp (fun z => pathWeight z.val.val.1)).symm

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativePhaseLimits
section
/-! # Charged resource bounds of the signed evaluator's real phases -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.Within

variable {w : ℕ} {es fs : List (TeamRAM.Event w)} {t u b c : ℕ}

/-- Concatenating actual histories adds their tick allowances and preserves the maximum burst
and private-choice bounds. -/
theorem append (h : Within t b c es) (k : Within u b c fs) : Within (t+u) b c (es++fs) :=
  ⟨(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add h.cost k.cost),
    fun e he => (List.mem_append.mp he).elim (h.length e) (k.length e),
    fun e he => (List.mem_append.mp he).elim (h.choices e) (k.choices e)⟩

/-- Enlarge any of the three chronological resource cutoffs. -/
theorem mono {t' b' c' : ℕ} (h : Within t b c es) (ht : t ≤ t') (hb : b ≤ b') (hc : c ≤ c') :
    Within t' b' c' es := ⟨h.cost.trans ht,fun e he => (h.length e he).trans hb,fun e he => (h.choices e he).trans hc⟩

end TeamContraction.Within

namespace RoutingISA

open VPVNP.BurstRAM TeamContraction
variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem ordinaryBounds {S : Type} {i : TeamRAM.Instr w S} {a bits vs t sign}
    (ordinary : DiagonalResidueRAM.ordinary i = true) (ha : i.action = some a)
    (hb : i.advance bits vs = some (t,sign)) : a.extra = 0 ∧ bits.length ≤ 1 := by
  cases i with
  | accept | reject | call => contradiction
  | localStep | choose | load | store =>
    cases ha
    refine ⟨rfl,?_⟩
    cases bits with
    | nil => decide
    | cons b xs =>
      cases xs with
      | nil => simp
      | cons x xs => cases vs <;> simp [TeamRAM.Instr.advance] at hb

/-- Native-only assembly can guess a single bit at each event. It never reads a private burst. -/
theorem Runs.nativeOnly_limits {c : Code} {s m es t mt} (run : Runs pub mac c s m es t mt)
    (h : c.nativeOnly = true) : Within (traceCost es) 0 1 es := by
  have all : ∀ e ∈ es, e.action.extra = 0 ∧ e.choices.length ≤ 1 := by
    have pre := DiagonalResidueRAM.at_last run
    have ord (s) : DiagonalResidueRAM.ordinary (c.program.fetch pub mac s) = true := by
      simp only [TeamOpcode.Program.fetch,c.program_tag_native h]
      split
      · cases ((c.program.base.code s.pc).resize w).runLogged pub s.logged <;> try rfl
        rename_i out
        cases out <;> rfl
      · rfl
    clear run
    generalize eq : (⟨0,s⟩ : TeamOpcode.State w (c.slots+1) 64) = first at pre
    generalize eq' : (⟨Fin.last c.slots,t⟩ : TeamOpcode.State w (c.slots+1) 64) = final at pre
    clear eq eq'
    induction pre with
    | nil => simp
    | cons ha step _ ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ordinaryBounds (ord _) ha step
      · exact ih _ he
  exact ⟨le_rfl,fun e he => (all e he).1.le,fun e he => (all e he).2⟩

end RoutingISA

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CompactMachine CellDispatch CellMacro.Generator
open private scan_bounds from OAI.Fused.B0312
open scoped BigOperators Classical
variable {w : ℕ}

/-- The actual cost of traversing the cell directory, with the real burst length in each owned row. -/
def privateDirectoryTicks (pub : Arg → Word w) (m : Memory w) : ℕ :=
  let f := Frame.ofMemory pub m
  let owned := f.ownedRows m 0 f.count
  17+7*f.count+4*owned.length+(owned.map fun j => (m (f.address j+2)).val).sum

/-- The real accepted private choices, including zero-returning ones, satisfy all three
paper bounds using the actual packed input words and inclusive native clock. -/
theorem GeneratedCells.within {gen : Fragment IO} {n : ℕ} {pub : Arg → Word w} {s : Bank w} {m : Memory w}
    (C : GeneratedCells gen n pub m) (routines : TeamOpcode.Macros w 8)
    (hf : (pub 0).val+15 < 2^w) (room : (Frame.ofMemory pub m).base+3*(Frame.ofMemory pub m).count ≤ 2^w)
    (z : Returns callOwnedCells pub (install gen n routines) s m) :
    Within (privateDirectoryTicks pub m) (TeamScales.width n (1/2)) (n^25) z.val.1 := by
  let f := Frame.ofMemory pub m
  have mem := (cellHistoriesEquiv pub (install gen n routines) s m (mem_choices gen n routines) hf room z).property
  obtain ⟨xs,hx,ev⟩ := Finset.mem_image.mp mem
  obtain ⟨len,ad⟩ := (Frame.mem_rowProducts (mem_choices gen n routines) ..).mp hx
  change setupTrace pub m ++ f.scanTrace m 0 xs = z.val.1 at ev
  rw [← ev]
  have cost := f.directory_charge pub m (install gen n routines) xs ad
  rw [len] at cost
  have head : ∀ e ∈ setupTrace pub m, e.action.extra ≤ TeamScales.width n (1/2) ∧ e.choices.length ≤ n^25 := by
    simp [setupTrace,tick,loadEvent,TeamTranscript.Action.extra]
  have tail := scan_bounds gen routines f m C.packed.cap 0 xs (by simpa only [Nat.zero_add] using len.le) ad
  have all := fun e (he : e ∈ setupTrace pub m ++ f.scanTrace m 0 xs) =>
    (List.mem_append.mp he).elim (head e) (tail e)
  exact ⟨cost.le,fun e he => (all e he).1,fun e he => (all e he).2⟩

/-- A cost and finite per-instruction spelling bound suffice for finite enumeration even if
other parts of the evaluator later reject. -/
theorem finiteReturns_of_within (c : Code) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (t b k : ℕ) (h : ∀ z : Returns c pub mac s m, Within t b k z.val.1) :
    Finite (Returns c pub mac s m) :=
  Finite.of_injective (fun z => (⟨z,h z⟩ : BoundedReturns c pub mac s m t b k)) (fun _ _ eq => Subtype.mk.inj eq)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end
