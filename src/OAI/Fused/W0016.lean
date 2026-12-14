-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0341
import OAI.Fused.B0340x0
import OAI.Fused.W0008
import OAI.Fused.B0370x0
import OAI.Fused.B0358
import OAI.Fused.B0313
import OAI.Fused.B0325
import OAI.Fused.B0268x0
import OAI.Fused.B0254
import OAI.Fused.B0355x0
import OAI.Fused.B0321x1
import OAI.Fused.B0299x2
import OAI.Fused.W0007
import OAI.Fused.B0370x1
import OAI.Fused.W0010
import OAI.Fused.W0011

-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedTaskArena
section
/-! # Length-only scalar choices for the owned cells and the residue-entry query

The three-word call directory, compact seven-word tasks, scratch and burst
windows lie above all original routed inputs. The materialized cell and cube
reports lie above those windows. The Fourier query uses the one length-only
address reached by the aligned tally computation on every accepted history.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyAllocation

/-- Remaining public geometry, finite report and compiled task dimensions. -/
structure Parameters where
  /-- Length-only upper bounds on report sites, bits, vertices and supplemental words. -/
  report : Bounds
  /-- Absolute sorted primary descriptor word base, reconstructed from the geometry. -/
  sorted : ℕ
  /-- Width of the primary descriptor sort. -/
  padded : ℕ
  /-- First stop marker of the primary descriptor sort. -/
  stops : ℕ
  /-- Absolute result bank of the marked bundle sort. -/
  bundlePayload : ℕ
  /-- Absolute inverse-rank bank of the marked bundle sort. -/
  bundleInverse : ℕ
  /-- Reserved use and count bits between supplied data and opaque originals. -/
  privateGap : ℕ
  /-- Scratch words reserved for each potential cell. -/
  scratchStride : ℕ
  /-- Burst words reserved for each potential cell. -/
  burstStride : ℕ
  /-- Width of each original-site scalar field. -/
  siteWidth : ℕ
  /-- Length-only upper bound on the opaque body of an original box. -/
  bodyCap : ℕ
  /-- Number of curve parameters preceding the gadget-count coordinates. -/
  parameters : ℕ

/-- The physical placement combines the cube, fixed signed table and sparse report bounds. -/
structure Layout where
  /-- Cube, shared routing and host-input allocation. -/
  cube : CubeArena.Layout
  /-- Position IDs in the fixed cube identity. -/
  id : TableEntry cube.n cube.b cube.h cube.K cube.s → ℕ
  /-- Report and geometry scalar dimensions. -/
  p : Parameters

/-- Reserve genuine cable and free-literal fragments, their stable bucket
and the compact external payloads below all typed windows. -/
noncomputable def Layout.fragments (l : Layout) : FragmentArena.Layout :=
  ⟨CubeConstants.arenaEnd l.cube.stop l.id,l.cube.cables,l.cube.maxRows,l.cube.cells,l.p.scratchStride⟩

/-- Before the owned-cell scan, allocate its true counters, supplemental outputs,
six- and four-word rows and original bundle ordinal tables. -/
noncomputable def Layout.before (l : Layout) : BeforeTasks :=
  ⟨l.fragments.limit,l.p.report⟩

/-- The sparse fragment and report ranges lie above all fixed cube operands. -/
theorem Layout.constants_le_before (l : Layout) : CubeConstants.arenaEnd l.cube.stop l.id ≤ l.before.start := by
  change l.fragments.start ≤ l.fragments.limit
  rw [l.fragments.footprint]
  omega

/-- Windows matching the native seven-word task producer. -/
noncomputable def Layout.tasks (l : Layout) (team frame offsets control : ℕ) : TypedTaskBuilder.Layout :=
  let empty : TypedTaskBuilder.Layout := {
    frame := frame, team := team, cells := l.cube.cells, cables := l.cube.cables,
    calls := 0, banks := l.cube.hostDirectory, offsets := offsets, tasks := 0, control := control,
    sorted := l.p.sorted, padded := l.p.padded, stops := l.p.stops, scratch := 0, bursts := 0,
    scratchStride := 0, burstStride := 0, tails := l.before.tailWidths }
  empty.windows l.before.limit l.p.scratchStride l.p.burstStride

/-- Runtime operand buffers start after every task scratch and burst interval. -/
noncomputable def Layout.after (l : Layout) : AfterTasks :=
  let t := l.tasks 0 0 0 0
  ⟨t.windowsEnd l.before.limit l.p.scratchStride l.p.burstStride,l.p.report⟩

/-- The exact 37 natural values emitted as constant geometry output columns. -/
noncomputable def Layout.controls (l : Layout) : ℕ → ℕ :=
  let t := l.tasks 0 0 0 0
  let core : ℕ → ℕ
    | 0 => l.p.sorted | 1 => l.p.padded | 2 => l.p.stops
    | 3 => t.scratch | 4 => t.bursts | 5 => t.scratchStride | 6 => t.burstStride
    | 8 => l.p.privateGap | 9 => l.cube.cellBank | 10 => l.cube.cellStride
    | 20 => l.p.bundlePayload | 21 => l.p.bundleInverse | _ => 0
  l.fragments.controls (l.after.controls l.p.siteWidth l.p.bodyCap (l.before.controls core))

/-- Coordinate dimension of the signed residue matrix query. -/
def Layout.dim (l : Layout) := l.p.parameters+l.p.report.gadgets

/-- This absolute source is encoded once in the supplied entry-reader circuit
and is valid for every realized operand count and cube selector choice. -/
noncomputable def Layout.tallyBits (l : Layout) :=
  l.after.localBase+l.dim+l.cube.teams*l.dim+l.dim+l.dim+1

/-- The source encoded in the literal packet equals the true native serializer’s
output, even though the realized number of report and cube records can vary. -/
theorem Layout.tallyBits_actual (l : Layout) {e : ℕ} (fit : e ≤ l.p.report.operands)
    (raw team width w : ℕ) :
    ((l.after.arenaFor e raw l.dim l.cube.teams team width).bitFrame w).dst=l.tallyBits :=
  (l.after.fixed_outputs fit raw l.dim l.cube.teams team width w).2.2.2

/-- Initial tally fields. The operand and vertex counts are subsequently set
by the native cell, cube and sparse suffix scans. -/
noncomputable def Layout.reportFields (l : Layout) (raw team subtotalWidth : ℕ) (old : ℕ → ℕ) : ℕ → ℕ :=
  let t := l.tasks 0 0 0 0
  let base : ℕ → ℕ
    | 33 => l.dim | 35 => 0 | 36 => raw | 38 => l.cube.teams | 39 => team | 40 => subtotalWidth
    | 46 => 0 | 89 => t.tasks | 90 => 0 | 95 => l.p.parameters | i => old i
  l.after.frameFields base

/-- True extended literal words for all lookup, receiving-cell, and tally
scalars, preserving the independently placed geometry and static cube header. -/
noncomputable def Layout.extension {w : ℕ} (l : Layout) (raw team subtotalWidth : ℕ)
    (old : Fin 81 → Word w) (j : Fin 81) : Word w :=
  let cube := l.cube.extension old
  let previous : ℕ → ℕ := fun k ↦ (cube ⟨min (k-31) 80,by omega⟩).val
  TeamTapeInputEmit.word w (l.reportFields raw team subtotalWidth previous (31+j.val))

/-- Ordinary operand entries 15 and 16 designate the true call and count
words while the existing contiguous routing-address operands are supplied
from the same cube arena. -/
noncomputable def Layout.bootOperand (l : Layout) (frame : ℕ) : ℕ → Option ℕ
  | 15 => some l.before.limit
  | 16 => some l.cube.cells
  | i => l.cube.bootOperand frame i

/-- Physical consumer directories agree on the bank, stride and supplemental
locations. These equalities also pin the two marked bundle-sort result bases. -/
theorem Layout.consumer_words (l : Layout) :
    l.controls 7=l.before.tailWidths ∧ l.controls 8=l.p.privateGap ∧
    l.controls 9=l.cube.cellBank ∧ l.controls 10=l.cube.cellStride ∧
    l.controls 17=l.before.six ∧ l.controls 18=l.before.ranges ∧ l.controls 19=l.before.bundleTable ∧
    l.controls 20=l.p.bundlePayload ∧ l.controls 21=l.p.bundleInverse ∧
    l.controls 25=l.after.packed ∧ l.controls 26=l.after.refs :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedReaderArena
section
/-! # Physical addresses of the row, column and tally operands of the chosen reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM DiagonalResidueRAM ResidueEntryInput TeamContraction.ProcessorSlots

/-- Place gate valuations immediately after all serialized tally digits. -/
noncomputable def Layout.valuation (l : Layout) (w : ℕ) := l.tallyBits+l.dim*w+1

/-- Start of the six header words, three words per gate, and the actual gather addresses. -/
noncomputable def Layout.entry (l : Layout) (w u v k : ℕ) := gateBase (l.valuation w) u v+k

/-- One-past high-water word of the entire signed computation. -/
noncomputable def Layout.endAddress (l : Layout) (w u v k : ℕ) :=
  l.entry w u v k+(6+3*k+u)

/-- The matrix circuit's advised addresses are the same real row and column
arrays as the raw pin preparation, and the fixed output of the aligned tally. -/
noncomputable def Layout.readerPlacement {w : ℕ} (l : Layout) (A : StartupArena) (u v k raw team subt : ℕ)
    (old : Fin 81 → Word w) : Diagonal.ReaderPlacement w :=
  Diagonal.ReaderPlacement.inArena A (l.valuation w) (l.entry w u v k) l.tallyBits
    (l.extension raw team subt old)

/-- All true gather addresses lie before the entry valuation bank, including
all full-width tally digits at their actual native stride. -/
theorem Layout.source_lt_valuation {J : Type*} [Fintype J] (l : Layout) {w pin row col : ℕ}
    (g : Fintype.card J=l.p.report.gadgets)
    (rows : row+(l.p.parameters+2)*pin ≤ l.tallyBits)
    (cols : col+(l.p.parameters+2)*pin ≤ l.tallyBits) (x : Board.Physical l.p.parameters pin w J) :
    sourceAddress row col l.tallyBits x < l.valuation w := by
  have bit (k : ℕ) (hk : k<l.dim) (j : Fin w) :
      l.tallyBits+k*w+j.val<l.valuation w := by
    have t := Nat.mul_le_mul_right w hk
    rw [Nat.succ_mul] at t
    have := j.isLt
    unfold valuation
    omega
  rcases x with ⟨side,j⟩ | ⟨i | t,j⟩
  · cases side <;> simp only [sourceAddress,ite_false,ite_true,Bool.false_eq_true,valuation] <;>
      have := j.isLt <;> omega
  · exact bit _ (by have := i.isLt; unfold dim; omega) j
  · apply bit
    have hi := (Fintype.equivFin J t).isLt
    unfold dim
    omega

/-- A single physical end bound and the actual delivered packet's lower
location give the complete native entry layout, including every source probe. -/
theorem Layout.reader_layout {J : Type*} [Fintype J] (l : Layout) {w pin row col dense v k : ℕ}
    (g : Fintype.card J=l.p.report.gadgets)
    (rows : row+(l.p.parameters+2)*pin ≤ l.tallyBits)
    (cols : col+(l.p.parameters+2)*pin ≤ l.tallyBits) :
    let u := Fintype.card (Board.Physical l.p.parameters pin w J)
    let src := fun i : Fin u ↦ sourceAddress row col l.tallyBits ((Fintype.equivFin _).symm i)
    dense+(6+3*k+u)*w ≤ l.tallyBits → l.endAddress w u v k < 2^w →
      DiagonalResidueRAM.Layout (l.valuation w) (l.entry w u v k) dense src v k w := by
  intro u src low high
  have vst : l.valuation w ≤ l.entry w u v k := by unfold entry gateBase; omega
  have cap : l.entry w u v k < 2^w := by unfold endAddress at high; omega
  have denseSt : dense+(6+3*k+u)*w ≤ l.entry w u v k := by
    apply low.trans
    exact (show l.tallyBits ≤ l.valuation w by unfold valuation; omega).trans vst
  have all (i : Fin u) : src i < l.valuation w := l.source_lt_valuation g rows cols _
  exact ⟨le_rfl,high,denseSt.trans_lt cap,.inl denseSt,fun i ↦ (all i).trans_le (vst.trans cap.le),
    fun i ↦ .inl (all i),fun i ↦ .inl ((all i).trans_le vst)⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedReaderSources
section
/-! # The residue-reader controls and both bit indices on physical startup paths -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM DiagonalResidueRAM TeamContraction TeamContraction.JointHeader
open TeamContraction.ProcessorSlots Pins

variable {w : ℕ}

private theorem word_of_value (x : Word w) {v : ℕ} (hx : x.val=v) : x=word w v := by
  subst v
  exact Fin.ext (by simp [word])

/-- The real booted packet and the actual ordinary entry pointer supply
exactly the four word operands consumed by the final reader. -/
theorem boot_controls {d : ℕ} {L : Pins.Layout} {F : ProcessorFields L}
    {f : BroadcastFrame} {A : AdviceLayout} {p : ReferencePacket w d} {pub : Arg → Word w}
    {hdr : List Bool} {st : Bank w} {m : Memory w} (loaded : BootHeaderState F f A p pub hdr st m)
    {start : ℕ} (operand : pub 20=word w start) :
    packFrame pub m A.dst start p.entry.length := by
  obtain ⟨hd,hc,hw⟩ := loaded.frame.extension
  exact ⟨word_of_value _ hd,(loaded.core 19).trans operand,word_of_value _ hc,word_of_value _ hw⟩

/-- Pointwise survival of the four scalar reads and all genuine packed bits
transports the actual staged circuit and its operands to the final memory. -/
theorem reader_packet_after {d : ℕ} {L : Pins.Layout} {F : ProcessorFields L} {f : BroadcastFrame}
    {A : AdviceLayout} {p : ReferencePacket w d} {pub : Arg → Word w} {hdr : List Bool} {st : Bank w}
    {boot out : Memory w} (loaded : BootHeaderState F f A p pub hdr st boot)
    {start : ℕ} (operand : pub 20=word w start)
    (fields : ∀ k ∈ ([19,28,29,30] : List ℕ), out ((pub 0).val+k) = boot ((pub 0).val+k))
    (bytes : ∀ j < p.entry.length*w, out (A.dst+j)=boot (A.dst+j)) :
    packFrame pub out A.dst start p.entry.length ∧
      DiagonalTallyBits.WordsAt out A.dst (p.entry.map wordBits) := by
  obtain ⟨hd,hs,hc,hw⟩ := boot_controls loaded operand
  refine ⟨⟨(fields 28 (by decide)).trans hd,(fields 19 (by decide)).trans hs,
    (fields 29 (by decide)).trans hc,(fields 30 (by decide)).trans hw⟩,?_⟩
  apply DiagonalTallyBits.words_congr boot out A.dst w (p.entry.map wordBits) loaded.entry
  · intro x hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    exact length_wordBits v
  · intro j low high
    rw [List.length_map] at high
    have eq : A.dst+(j-A.dst)=j := by omega
    simpa only [eq] using bytes (j-A.dst) (by omega)

/-- Every physical return of the lead team's index preparation on its observed
guess tape contains both the guessed row and the independent live column. -/
theorem lead_pin_words {R r t d link inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (pin guess : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w)
    (physical : (G.processorFields 0 pin ext ibase hbase starbase).ContainsInput m)
    (frame : Frame (G.pinLayout 0 ibase hbase starbase) (readings pub) (readings m))
    (hframe : readings pub 0+24 < 2^w) (hs : (G.pinLayout 0 ibase hbase starbase).stride < 2^w)
    (hc : r*(G.program.length+t)<2^w) (room : d≤r*(G.program.length+t))
    (fit : LoopFits w (G.pinLayout 0 ibase hbase starbase))
    (sep : Separated (G.pinLayout 0 ibase hbase starbase))
    (actual : Pins.Return pub mac s m) (guessed : actual.val.1.flatMap TeamRAM.Event.choices=List.ofFn guess) :
    (∀ j, actual.val.2.2 (ibase+j.val)=wordBit w (guess j)) ∧
      (∀ j, actual.val.2.2 (hbase+j.val)=wordBit w (pin j)) := by
  obtain ⟨es,z,mz,run,_,choices,sub,col⟩ := G.preparePinIndices 0 pin guess ext ibase hbase starbase
    pub mac m s physical frame hframe hs hc room fit sep
  let a : Pins.Return pub mac s m := ⟨⟨es,z,mz⟩,run⟩
  have same : actual=a := Pins.return_eq_of_stream (u:=[]) (v:=[]) (by
    change actual.val.1.flatMap TeamRAM.Event.choices++[] = es.flatMap TeamRAM.Event.choices++[]
    simpa only [List.append_nil,guessed,ite_true] using choices.symm)
  rw [same]
  refine ⟨fun j ↦ ?_,fun j ↦ col rfl j⟩
  simpa [a,liveBit,j.isLt,wordBit,TeamTapeInputEmit.word] using sub j.val (j.isLt.trans_le room)

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedFrame
section
/-! # Ordinary length-only operands of the complete signed evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM TeamContraction.ProcessorSlots TeamContraction.JointHeader

/-- The preselected ordinary words for the seven-word demand and routing
directories, private calls, and physical residue-entry bank. All remaining
ordinary operands are initialized by the existing signed site-data encoder. -/
noncomputable def Layout.ordinary {w : ℕ} (l : Layout) (A : StartupArena)
    (cable plan u v k : ℕ) (old : Arg → Word w) (j : Arg) : Word w :=
  let own := l.bootOperand A.frame j.val
  let value := own.orElse fun _ => match j.val with
    | 7 => some cable | 8 => some l.cube.cables | 9 => some A.next | 10 => some 0
    | 11 => some plan | 12 => some l.cube.cells | 20 => some (l.entry w u v k) | _ => none
  value.elim (old j) (TeamTapeInputEmit.word w)

/-- The ordinary entry source in the actual packet-operand bank is its
length-only absolute address, and all three geometric and call pointers
agree with the genuine allocated output arrays. -/
theorem Layout.ordinary_receipts {w : ℕ} (l : Layout) (A : StartupArena) (B : PacketOperands)
    (cable plan u v k : ℕ) (old : Arg → Word w) :
    let pub := B.bank (l.ordinary A cable plan u v k old)
    pub 7 = TeamTapeInputEmit.word w cable ∧ pub 9=TeamTapeInputEmit.word w A.next ∧
      pub 13=TeamTapeInputEmit.word w l.cube.records ∧ pub 15=TeamTapeInputEmit.word w l.before.limit ∧
      pub 16=TeamTapeInputEmit.word w l.cube.cells ∧ pub 20=TeamTapeInputEmit.word w (l.entry w u v k) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The allocations installed by the two overlays agree on each extended
word outside the report-specific fields. -/
theorem Layout.report_other (l : Layout) (raw team subt : ℕ) (old : ℕ → ℕ) (i : ℕ)
    (other : i ∉ ([33,34,35,36,38,39,40,44,45,46,71,80,89,90,95] : List ℕ)) :
    l.reportFields raw team subt old i = old i := by
  simp only [reportFields,DiagonalTallyAllocation.AfterTasks.frameFields]
  split
  all_goals first | exact (other (by decide)).elim | skip
  split <;> first | exact (other (by decide)).elim | rfl

/-- A report-unclaimed word comes directly from the geometric cube overlay. -/
theorem Layout.extension_cube {w : ℕ} (l : Layout) (raw team subt : ℕ) (old : Fin 81 → Word w)
    (i : Fin 81) (report : 31+i.val ∉ ([33,34,35,36,38,39,40,44,45,46,71,80,89,90,95] : List ℕ)) :
    l.extension raw team subt old i = l.cube.extension old i := by
  let prev : ℕ → ℕ := fun k ↦ (l.cube.extension old ⟨min (k-31) 80,by omega⟩).val
  change TeamTapeInputEmit.word w (l.reportFields raw team subt prev (31+i.val)) = _
  rw [l.report_other raw team subt prev _ report]
  have idx : (⟨min (31+i.val-31) 80,by omega⟩ : Fin 81)=i := by
    apply Fin.ext
    have := i.isLt
    dsimp
    omega
  dsimp only [prev]
  rw [idx]
  exact Fin.ext (by simp [TeamTapeInputEmit.word])

/-- Physical words belonging to the geometry, header, or residue packet
survive both overlays. -/
theorem Layout.extension_other {w : ℕ} (l : Layout) (raw team subt : ℕ) (old : Fin 81 → Word w)
    (i : Fin 81) (cube : l.cube.operand (31+i.val)=none)
    (report : 31+i.val ∉ ([33,34,35,36,38,39,40,44,45,46,71,80,89,90,95] : List ℕ)) :
    l.extension raw team subt old i = old i :=
  (l.extension_cube raw team subt old i report).trans (l.cube.extension_other old i cube)

/-- Every genuine static cube operand surviving the report overlay has the
announced physical value on the installed 81-word startup. -/
theorem Layout.read_cube_operand {w : ℕ} (l : Layout) (raw team subt : ℕ) (old : Fin 81 → Word w)
    (m : ℕ → ℕ) (frame : ℕ)
    (resident : ∀ j : Fin 81,m (frame+31+j.val) = (l.extension raw team subt old j).val)
    {k x : ℕ} (bounds : 31 ≤ k ∧ k ≤ 111) (operand : l.cube.operand k=some x)
    (report : k ∉ ([33,34,35,36,38,39,40,44,45,46,71,80,89,90,95] : List ℕ)) (fit : x<2^w) :
    m (frame+k)=x := by
  let i : Fin 81 := ⟨k-31,by omega⟩
  have eq : 31+i.val=k := by dsimp [i]; omega
  have hr := resident i
  rw [Nat.add_assoc,eq,l.extension_cube raw team subt old i (eq ▸ report)] at hr
  simpa [CubeArena.Layout.extension,eq,operand,TeamTapeInputEmit.word,Nat.mod_eq_of_lt fit] using hr

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedStartupExtension
section
/-! # The same 81 startup words for the signed tasks, geometric packet and cube -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM TeamContraction.ProcessorSlots GeometryAdvice

variable {w : ℕ} (l : Layout) (raw team subtotal : ℕ) (old : Fin 81 → Word w)

/-- Every statically selected cube word is already installed in the signed task
frame. The other positions retain their actual signed and residue operands. -/
theorem Layout.cube_extension_signed :
    l.cube.extension (l.extension raw team subtotal old) = l.extension raw team subtotal old := by
  funext i
  by_cases selected : l.cube.operand (31+i.val) = none
  · exact l.cube.extension_other _ i selected
  · have separate : 31+i.val ∉ ([33,34,35,36,38,39,40,44,45,46,71,80,89,90,95] : List ℕ) := by
      intro h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> exact selected (by rw [h]; rfl)
    rw [l.extension_cube raw team subtotal old i separate]
    simp only [CubeArena.Layout.extension]
    cases h : l.cube.operand (31+i.val) with
    | none => exact (selected h).elim
    | some _ => rfl

private theorem sameWord (v : Word w) : TeamTapeInputEmit.word w v.val = v :=
  Fin.ext (Nat.mod_eq_of_lt v.isLt)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 5000 in
/-- Writing the seven bootstrap scalars and eleven geometry words before or
after the signed task operands gives the identical literal read by the processor. -/
theorem Layout.extension_joint (fresh profile gates outputs width off ell d n blocks b h s : ℕ) :
    CubeHeaderInstall.jointFields (l.extension raw team subtotal old) fresh profile gates outputs width off ell d n blocks b h s =
      l.extension raw team subtotal (CubeHeaderInstall.jointFields old fresh profile gates outputs width off ell d n blocks b h s) := by
  funext i
  fin_cases i <;> first | rfl | exact (sameWord _).symm

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedSiteOperands
section
/-! # Placing the shared frame and fixed Fourier-entry pointer in actual signed site literals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM TeamContraction.ProcessorSlots

variable {R r reg w a d : ℕ}

/-- Initialize the non-startup public operand positions of every actual
processor, retaining its independently chosen program and starting state. -/
noncomputable def withOrdinary (S : SiteData R r reg 32 w a) (l : Fin (R+1) → Layout)
    (A : StartupArena) (cable plan u v gates : Fin (R+1) → ℕ) : SiteData R r reg 32 w a :=
  { S with publicWords := fun t ↦ (l t).ordinary A (cable t) (plan t) (u t) (v t) (gates t) (S.publicWords t) }

/-- In the real combined site installation the public bank still contains the
entry address chosen by the reader allocation and the complete routing and call
pointers. Installing private literals and the two separate advice stripes cannot
change any of these six public words. -/
theorem joint_ordinary (S : SiteData R r reg 32 w a) (l : Fin (R+1) → Layout)
    (A : StartupArena) (cable plan u v gates : Fin (R+1) → ℕ)
    (B : Fin (R+1) → PacketOperands) (D : Packing.Directory.Layout) (start : ℕ)
    (p : Fin (R+1) → ReferencePacket w d) (boot geom : GeometryAdvice.Stripe)
    (bootBits geomBits : Fin (R+1) → List Bool) (strings : Fin D.entries → Fin D.description → Bool)
    (t : Fin (R+1)) :
    let trueSites := ((withOrdinary S l A cable plan u v gates).withOperands B).joint D start p boot geom bootBits geomBits strings
    let pub := trueSites.publicWords t
    pub 7=TeamTapeInputEmit.word w (cable t) ∧ pub 9=TeamTapeInputEmit.word w A.next ∧
      pub 13=TeamTapeInputEmit.word w (l t).cube.records ∧ pub 15=TeamTapeInputEmit.word w (l t).before.limit ∧
      pub 16=TeamTapeInputEmit.word w (l t).cube.cells ∧ pub 20=TeamTapeInputEmit.word w ((l t).entry w (u t) (v t) (gates t)) :=
  (l t).ordinary_receipts A (B t) (cable t) (plan t) (u t) (v t) (gates t) (S.publicWords t)

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseExteriorNativeBatchArena
section
/-! # Independence of all sparse exterior writes in the genuine task arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open DiagonalTallyAllocation VPVNP.BurstRAM

/-- Actual task and six-word directories, together with the controller's
published fragment arenas and the run-time number of owned cells. -/
noncomputable def batchLayout (a : SignedTaskArena.Layout) (frame control count : ℕ) : Layout :=
  ⟨frame,control,count,(a.tasks 0 0 0 0).tasks,a.before.six,a.fragments.pairs,a.fragments.triples,
    a.fragments.external,a.fragments.stride,a.fragments.counts⟩

/-- Both the true compact six-word and seven-word source headers lie above
all sparse outputs. Each later task begins beyond every earlier task row. -/
private theorem batch_regions (a : SignedTaskArena.Layout) :
    a.fragments.limit ≤ a.before.six ∧ a.before.six+6*a.p.report.cells ≤ (a.tasks 0 0 0 0).tasks := by
  constructor
  · dsimp only [SignedTaskArena.Layout.before,BeforeTasks.six,BeforeTasks.four,BeforeTasks.merged,
      BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths]; omega
  · change a.before.six+6*a.before.bound.cells ≤ a.before.limit+3*a.cube.cells
    dsimp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges]; omega

/-- The previously serialized compact fields, count words and task updates
are disjoint from the complete read footprint of each subsequent owned task. -/
theorem batch_independent (a : SignedTaskArena.Layout) (frame ctl count : ℕ) (owned : ℕ → Owned)
    (bounded : count ≤ a.p.report.cells) (global : ∀ i < count, (owned i).global<a.fragments.cells)
    (tables : ∀ i < count, (owned i).first+(owned i).field.spans.length≤a.fragments.capacity)
    (outputs : ∀ i < count, (owned i).field.bytes.length≤a.fragments.stride)
    (reports : ∀ i < count, (owned i).dense+(owned i).field.width+(owned i).field.tail.length≤a.fragments.start)
    (data : ∀ i < count, ∀ r ∈ (owned i).field.spans, r.source+r.bits.length≤a.fragments.start) :
    let l := batchLayout a frame ctl count
    ∀ i < count, ∀ j < i, ∀ addr, (owned i).Source l i addr → (owned j).Outside l j addr := by
  intro l i hi j hj addr source
  have hjc := hj.trans hi
  have gc := global i hi
  have gj := global j hjc
  have size := outputs j hjc
  have rowBound := Nat.mul_le_mul_left 3 (tables i hi)
  rw [Nat.mul_add] at rowBound
  have limit := batch_regions a
  have actual : (owned j).dest l=a.fragments.external+(owned j).global*a.fragments.stride := rfl
  have dstLow : a.fragments.external≤(owned j).dest l := by rw [actual]; omega
  have dstHigh : (owned j).dest l+(owned j).field.bytes.length≤a.fragments.counts := by
    have h := Nat.mul_le_mul_right a.fragments.stride (Nat.succ_le_of_lt gj)
    rw [Nat.succ_mul] at h
    rw [actual,FragmentArena.Layout.counts]; omega
  have high : a.fragments.counts+(owned j).global < a.fragments.limit := by
    rw [FragmentArena.Layout.limit]; omega
  have early : a.fragments.start≤a.fragments.external := by
    simp only [FragmentArena.Layout.external,FragmentArena.Layout.cursors,FragmentArena.Layout.triples,
      FragmentArena.Layout.pairs,FragmentArena.Layout.quads]; omega
  have middle : a.fragments.triples+3*a.fragments.capacity ≤ a.fragments.external := by
    simp only [FragmentArena.Layout.external,FragmentArena.Layout.cursors]; omega
  have pair : a.fragments.pairs+2*a.fragments.cells≤a.fragments.triples := le_rfl
  have later : a.fragments.external≤a.fragments.counts := by rw [FragmentArena.Layout.counts]; omega
  change (_ ∨ _) ∧ addr≠(a.tasks 0 0 0 0).tasks+7*j+2 ∧ addr≠(a.tasks 0 0 0 0).tasks+7*j+3 ∧
    addr≠a.fragments.counts+(owned j).global
  rcases source with keys | triples | report | ⟨r,mem,lower,upper⟩
  · simp only [Owned.addresses,List.mem_cons,List.not_mem_nil,or_false] at keys
    change addr=a.before.six+6*i ∨ addr=a.before.six+6*i+2 ∨ addr=(a.tasks 0 0 0 0).tasks+7*i+2 ∨
      addr=(a.tasks 0 0 0 0).tasks+7*i+3 ∨ addr=a.fragments.pairs+2*(owned i).global ∨
      addr=a.fragments.pairs+2*(owned i).global+1 at keys
    rcases keys with h|h|h|h|h|h <;> omega
  · change _ ∧ addr<a.fragments.triples+3*((owned i).first+(owned i).field.spans.length) at triples
    rw [Nat.mul_add] at triples
    omega
  · have := reports i hi; omega
  · have := data i hi r mem; omega

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRegisteredOwnerCoordinates
section
/-! # Native greedy owners on the registered planner coordinates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open BorderVNP.Cube Cube.Physical

/-- The actual greedy owner remains the owner of the declared packet when
the emitter layout and its receiving cells are reindexed together. -/
theorem Layout.greedyOwner_reindex {T : Type*} [Fintype T] {R : ℕ} {physical planner : Layout}
    (same : physical=planner)
    (label : Fin physical.cube.cells → Cube.Label (physical.cube.n+1) physical.cube.header.d)
    (recv : T → Fin physical.cube.cells) (widths : T → ℕ)
    {owner : (Cube.Packet planner.cube.n planner.cube.header.d planner.cube.header.blocks →
        Cube.Selector planner.cube.n planner.cube.K planner.cube.h) → Fin planner.cube.header.d → Fin (R+1)}
    (auth : HEq owner (greedyOwner (blocks:=physical.cube.header.blocks) (K:=physical.cube.K) (h:=physical.cube.h)
      R physical.cube.b physical.cube.s label recv widths)) :
    owner=greedyOwner (blocks:=planner.cube.header.blocks) (K:=planner.cube.K) (h:=planner.cube.h)
      R planner.cube.b planner.cube.s
      (cast (congrArg (fun t : Layout => Fin t.cube.cells → Cube.Label (t.cube.n+1) t.cube.header.d) same) label)
      (cast (congrArg (fun t : Layout => T → Fin t.cube.cells) same) recv) widths := by
  subst planner
  exact eq_of_heq auth

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteProfileControls
section
/-! # Secondary cell-bank controls in the published demand directory

The geometry circuit emits the control vector past its original and live placement
tables. The private slot writer touches only earlier counters and slots. Compaction
writes into the demand workspace reserved before the geometry output. Thus the
bank and stride read through frame 92 are the selected task arena's actual words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM VerifierNetwork RoutingISA GeometryFrameEncoding DiagonalResidueRAM ParseBatchSort
open Packing Packing.RoutingOutputs Diagonal.ExternalSew.FieldExport

variable {W frame origin edges cells entries desc gap live next : ℕ} {before placed : Memory W}

/-- Every addressed secondary control survives private-slot assignment and publication
of the positive-width directory in its reserved interval before the geometry output. -/
theorem directoryPublished_control (rows : List Directory.Row)
    (place : (privateLayout frame origin edges cells entries desc gap).Image (readings before) entries (readings placed))
    (lower : frame+112 ≤ next) (room : next+7*rows.length ≤ origin) (j : ℕ) :
    let c := controlsBase origin edges cells entries live+j
    Directory.ISA.publish placed frame next rows c = before c := by
  intro c
  have large : origin ≤ c := by dsimp [c,controlsBase,bases]; omega
  rw [CableTriples.published_outside placed frame next rows c (by omega) (Or.inr (by omega))]
  apply Fin.ext
  apply place.outside
  · intro j' hj
    dsimp [c,controlsBase,privateLayout,bases]
    omega
  · right
    dsimp [c,controlsBase,privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied]
    omega

/-- The original indirect pointer and every physical control word at the actual
pre-schedule memory, including both cell-bank controls. -/
theorem directoryPublished_controls (D : Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (values : Fin 28 → ℕ) (lower : frame+112 ≤ next) (room : next+7*D.candidates ≤ origin)
    (place : (privateLayout frame origin edges cells D.entries D.description gap).Image
      (readings before) D.entries (readings placed))
    (pointer : readings before (frame+92) = controlsBase origin edges cells D.entries (D.teams*D.sites))
    (words : ∀ j : Fin 28, readings before (controlsBase origin edges cells D.entries (D.teams*D.sites)+j.val) = values j) :
    let mem := readings (Directory.ISA.publish placed frame next (D.directory pp lp))
    mem (frame+92) = controlsBase origin edges cells D.entries (D.teams*D.sites) ∧
      ∀ j : Fin 28, mem (mem (frame+92)+j.val) = values j := by
  intro mem
  have p := (congrArg Fin.val (directoryPublished_low (D.directory pp lp) place (by omega : next ≤ origin)
    (frame+92) (by omega) (by omega))).trans pointer
  change mem (frame+92) = controlsBase origin edges cells D.entries (D.teams*D.sites) at p
  refine ⟨p,fun j => ?_⟩
  rw [p]
  have size := Nat.mul_le_mul_left 7 (D.directory_length_le pp lp)
  exact (congrArg Fin.val (directoryPublished_control (live := D.teams*D.sites) (D.directory pp lp) place lower
    (by omega) j.val)).trans (words j)

/-- The selected task allocator supplies the actual finite words referenced by the
geometry control emitter. -/
noncomputable def taskControlVector (task : SignedTaskArena.Layout) (bits : ℕ)
    (fits : ∀ i : Fin 28, task.controls i.val < 2^bits) (i : Fin 28) : Fin (2^bits) :=
  ⟨task.controls i.val,fits i⟩

/-- With the real geometry evaluator's terminal words, the published directory exposes
frame 92 and its two cell-bank operands at their original physical addresses. -/
theorem profile_cellBank_controls {S Z : Type*} [Fintype S] [Fintype Z] {s n d k b o : ℕ}
    (D : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (task : SignedTaskArena.Layout)
    (fits : ∀ i : Fin 28, task.controls i.val < 2^b)
    (F : CellAddressCircuit.Fields s edges n cells d k b (S ⊕ Bool)) (hk : k ≤ b)
    (old : Fin D.entries → Fin s) (ports : Fin (D.teams*D.sites) → Fin n)
    (rest : VerifierNetwork.Frame (S ⊕ Bool) (Outputs o b)) (source : VerifierNetwork.Frame Z S) (input : Z → Bool)
    (width : b ≤ W) (lower : frame+112 ≤ next) (room : next+7*D.candidates ≤ origin)
    (place : (privateLayout frame origin edges cells D.entries D.description gap).Image
      (readings before) D.entries (readings placed))
    (pointer : readings before (frame+92) = controlsBase origin edges cells D.entries (D.teams*D.sites))
    (out : ∀ i, readings before (origin+i.val) =
      value (fun j => (controlEmitter F hk old ports rest source (taskControlVector task b fits)).eval input (i,j))) :
    let mem := readings (Directory.ISA.publish placed frame next (D.directory pp lp))
    let addr := controlsBase origin edges cells D.entries (D.teams*D.sites)
    mem (frame+92) = addr ∧ mem (addr+9) = task.cube.cellBank ∧ mem (addr+10) = task.cube.cellStride := by
  intro mem addr
  have words := (profile_controls F hk old ports rest source (taskControlVector task b fits) input origin before width out).2.2
  obtain ⟨ptr,read⟩ := directoryPublished_controls D pp lp (fun i => task.controls i.val) lower room place pointer words
  change ∀ i : Fin 28, mem (mem (frame+92)+i.val) = _ at read
  change mem (frame+92) = addr at ptr
  rw [ptr] at read
  exact ⟨ptr,(read 9).trans task.consumer_words.2.2.1,(read 10).trans task.consumer_words.2.2.2.1⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorSignedCubeAllocation
section
/-! # Field lookup addresses in the signed evaluator's physical allocation

Its task and lookup buffers follow the full compressed-fragment allocation,
the report metadata and the actual private task windows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks
open FiniteEvaluator VPVNP.BurstRAM DiagonalTallyAllocation DiagonalTallyPacketEmit
open private packet_end_le from OAI.Fused.B0353x2

/-- The field lookup frame at the actual post-fragment task pointers. -/
noncomputable def Layout.lookupFrame (l : Layout) (count : ℕ) : Frame :=
  ⟨count,l.cube.vertexBase,l.cube.stop+2,l.after.lookupRefs,l.after.lookupRows,l.cube.stop,l.cube.stop+1,
    argumentWidth l.cube.n l.cube.b l.cube.h l.cube.K l.cube.s,Fintype.card (Vertex (l.cube.n+1))⟩

variable (l : Layout)

private theorem lookup_order : l.cube.header.header ≤ l.cube.header.packetBase ∧
    l.cube.header.packetBase ≤ l.cube.packetEnd ∧ l.cube.packetEnd ≤ l.cube.vertexBase ∧
    l.cube.publicBase ≤ l.cube.stop ∧ l.cube.stop ≤ CubeConstants.arenaEnd l.cube.stop l.id ∧
    CubeConstants.arenaEnd l.cube.stop l.id ≤ l.before.limit ∧ l.before.limit ≤ l.after.start := by
  have parts := l.cube.separated
  have before : l.before.start ≤ l.before.limit := by rw [BeforeTasks.footprint]; omega
  refine ⟨?_,Nat.le_add_right ..,?_,parts.2.2.2.1.trans ((Nat.le_add_right ..).trans parts.2.2.2.2.2),
    ?_,l.constants_le_before.trans before,?_⟩
  · unfold CubeHeaderInstall.Inputs.packetBase; omega
  · apply le_trans _ parts.2.1
    unfold CubeArena.Layout.singleBank
    omega
  · unfold CubeConstants.arenaEnd CubeConstants.idBase; omega
  · dsimp only [Layout.after,TypedTaskBuilder.Layout.windowsEnd]; omega

/-- The live triples and all packet payloads are below the installed field deck. The
real fragment area, report metadata and private tasks then separate that deck from
the actual generated descriptor, reference and ID arrays. -/
theorem Layout.lookup_rooms {w base count : ℕ}
    (A : Data l.cube.n l.cube.header.d l.cube.header.blocks l.cube.b l.cube.h l.cube.K l.cube.s)
    (placed : A.packetBase = l.cube.header.packetBase) (tripleCap : count ≤ l.cube.vertexCap)
    (reportCap : count ≤ l.p.report.vertices) (digits : argumentWidth l.cube.n l.cube.b l.cube.h l.cube.K l.cube.s ≤ l.p.report.cubeWidth)
    (primary : base+112 ≤ l.cube.header.header) (fit : l.after.packed ≤ 2^w) :
    let f := l.lookupFrame count
    base+112 ≤ l.cube.stop ∧ CubeConstants.arenaEnd l.cube.stop l.id ≤ f.descriptors ∧
      f.triples+3*f.count ≤ f.descriptors ∧
      (∀ p, A.packetAddr p+bankWidth l.cube.n l.cube.b l.cube.h l.cube.K l.cube.s ≤ f.descriptors) ∧
      f.descriptors+2*f.count ≤ f.refs ∧ f.refs+f.count*f.width ≤ l.after.ids ∧ l.after.ids+f.count < 2^w := by
  intro f
  obtain ⟨head,pack,ends,pub,deck,limit,tasks⟩ := lookup_order l
  have high : l.cube.vertexBase+3*count ≤ l.cube.publicBase := Nat.add_le_add_left (Nat.mul_le_mul_left 3 tripleCap) _
  have verts : l.cube.vertexBase ≤ l.cube.publicBase := Nat.le_add_right ..
  have cap : count ≤ l.after.bound.vertices := reportCap
  have separate := l.after.lookup_separated cap
  have space : f.refs+count*f.width ≤ f.refs+count*l.after.bound.cubeWidth :=
    Nat.add_le_add_left (Nat.mul_le_mul_left count digits) _
  change base+112 ≤ l.cube.stop ∧ CubeConstants.arenaEnd l.cube.stop l.id ≤ l.after.start ∧
    l.cube.vertexBase+3*count ≤ l.after.start ∧ (∀ p, A.packetAddr p+_ ≤ l.after.start) ∧ _ ∧ _ ∧ _
  refine ⟨by omega,by omega,by omega,?_,separate.1,space.trans separate.2.1,separate.2.2.1.trans_le fit⟩
  intro p
  have bound := packet_end_le A p
  rw [placed] at bound
  change A.packetAddr p+_ ≤ l.cube.packetEnd at bound
  omega

/-- All lookup inputs precede the genuine signed team's call and task outputs. -/
theorem Layout.lookup_sources {count : ℕ} (team frame offsets control : ℕ)
    (A : Data l.cube.n l.cube.header.d l.cube.header.blocks l.cube.b l.cube.h l.cube.K l.cube.s)
    (placed : A.packetBase = l.cube.header.packetBase) (cap : count ≤ l.cube.vertexCap) :
    let t := l.tasks team frame offsets control
    let endDeck := CubeConstants.arenaEnd l.cube.stop l.id
    t.SourceRange l.cube.stop (endDeck-l.cube.stop) ∧ t.SourceRange l.cube.vertexBase (3*count) ∧
      ∀ p, t.SourceRange (A.packetAddr p) (bankWidth l.cube.n l.cube.b l.cube.h l.cube.K l.cube.s) := by
  intro t endDeck
  obtain ⟨_,_,ends,pub,deck,limit,_⟩ := lookup_order l
  have bound : l.cube.vertexBase+3*count ≤ l.cube.publicBase := Nat.add_le_add_left (Nat.mul_le_mul_left 3 cap) _
  have keep (base len : ℕ) (low : base+len ≤ l.before.limit) : t.SourceRange base len :=
    ⟨low.trans (by dsimp [t,Layout.tasks,TypedTaskBuilder.Layout.windows]; omega),.inl low⟩
  refine ⟨keep _ _ (by dsimp only [endDeck]; omega),keep _ _ (by omega),fun p => keep _ _ ?_⟩
  have packet := packet_end_le A p
  rw [placed] at packet
  change A.packetAddr p+_ ≤ l.cube.packetEnd at packet
  omega

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeOpenLayouts
section
/-! # Signed addresses of the two directory writers after the host scatter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open Packing DiagonalTallyAllocation FiniteEvaluator

variable (t : Layout)

/-- Pointers from signed controls 18–21 and the true frame bundle and cell counts. -/
noncomputable def Layout.bundleLayout (frame control bundles : ℕ) : BundleDirectory.Layout :=
  ⟨frame,control,t.cube.cells,bundles,t.before.ranges,t.before.bundleTable,t.p.bundlePayload,t.p.bundleInverse⟩

/-- Native per-owned-cell controls use the same geometry, receiving banks, and
report reservations as the subsequent signed task and scanner. -/
noncomputable def Layout.controlRows (team frame offsets control live ports : ℕ) : CellControlRows.Layout :=
  { t.tasks team frame offsets control with
    ports := ports, live := live, four := t.before.four, supplemental := t.before.supplement,
    stride := t.before.bound.supplementStride, counters := t.before.counters, merged := t.before.merged,
    reportWords := 1+t.before.bound.gadgets*(1+t.before.bound.countWidth), six := t.before.six,
    ranges := t.before.ranges }

/-- The bundle groups of the fixed native suffix follow the geometry sort's stable
source order, including empty cells. -/
noncomputable def Layout.openInputs (team frame offsets control live ports bundles b : ℕ)
    (owner : Fin bundles → Fin t.cube.cells) (header : Fin bundles → BottomReports.BundleHeader) : OpenSuffix.Inputs :=
  ⟨t.bundleLayout frame control bundles,BundleDirectory.groups owner header,2^b,
    t.controlRows team frame offsets control live ports⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end
