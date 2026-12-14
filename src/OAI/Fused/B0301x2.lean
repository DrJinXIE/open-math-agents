-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0278x0
import OAI.Fused.B0287x1
import OAI.Computability.BorderVNP.CellPacketSupplementalNative
import OAI.Fused.B0208
import OAI.Fused.B0222

-- SOURCE OAI.Computability.BorderVNP.CellPacketTypedInitializer
section
/-! # The placed cell's physical packet and original site tables -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM CellSparse CellSparse.Packet.Source

/-- Numerical source addresses and typed placed records of one private macro call. -/
structure Placed (Site : Type) where
  /-- Number of local private wires. -/
  privateWires : ℕ
  /-- Original and public box descriptions in ordinal order. -/
  boxes : List (Box Site)
  /-- Compact repetition and wiring records. -/
  rows : List Record
  /-- Address vectors for reported multiplicities. -/
  reports : List (List ℕ)
  /-- Physical address of the received one-copy description for each original site. -/
  slot : Site → ℕ
  /-- Public width of the private length header. -/
  headerWidth : ℕ
  /-- Original private factors and relative wire positions at a site. -/
  factors : Site → List Factor
  /-- First public geometry word consumed by this cell. -/
  publicBase : ℕ
  /-- First three-word source descriptor for this cell. -/
  descriptorBase : ℕ
  /-- First external input word. -/
  externalBase : ℕ
  /-- First unpacked scratch word. -/
  scratchBase : ℕ
  /-- First output burst word. -/
  burstBase : ℕ
  /-- External input bits in private stack order. -/
  external : List Bool

/-- The typed private directory determined by the one-copy descriptions and public schedule. -/
def Placed.directory {Site : Type} (p : Placed Site) : CellSparse.Directory :=
  ⟨p.boxes.map (CellSparse.Packet.Source.factors p.factors),p.rows,p.reports⟩

/-- Compact parts of the placed cell in generator order. -/
def Placed.parts {Site : Type} (p : Placed Site) : List (CellSparse.Packet.Source.Part Site) :=
  plan p.privateWires p.boxes p.rows p.reports

/-- The physical initializer reads public words contiguously and original boxes at
their delivery slot, independently of the copy counts in the private directory. -/
def Placed.task {Site : Type} (p : Placed Site) : Task where
  descriptorBase := p.descriptorBase
  externalBase := p.externalBase
  scratchBase := p.scratchBase
  burstBase := p.burstBase
  chunks := chunks p.slot p.headerWidth p.factors p.publicBase p.parts
  external := p.external

/-- The payload emitted for this placed cell is its actual sparse private generator input. -/
theorem Placed.payload {Site : Type} (p : Placed Site) :
    p.task.payload = CellSparse.Packet.input p.directory p.privateWires p.external := by
  have eq := packet_bits p.slot p.headerWidth p.factors p.privateWires p.boxes p.rows p.reports p.publicBase
  change RationalHitting.StackLanguage.codeWord _ ++ p.external = RationalHitting.StackLanguage.codeWord _ ++ _
  exact congrArg (fun xs => RationalHitting.StackLanguage.codeWord xs ++ p.external) eq

/-- Instantiate the actual initializer from its public memory image, private source
deliveries and local external assignment. The private generator data is produced by
the RAM program and is not part of the input memory conditions. -/
theorem Placed.initialize {Site : Type} {w : ℕ} (p : Placed Site)
    (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (regs : p.task.Registers s) (room : p.task.Room w) (description : ℕ)
    (rows : WordsAt (readings m) p.descriptorBase (descriptors p.task.chunks))
    (words : WordsAt (readings m) p.publicBase (p.parts.flatMap Part.publicBuffer))
    (sent : ∀ j, Part.original j ∈ p.parts → Delivered (description := description) (readings m)
      (p.slot j) p.headerWidth (p.factors j))
    (bodyRoom : ∀ j, p.headerWidth+(boxBody (p.factors j)).length ≤ description)
    (bodyFits : ∀ j, (boxBody (p.factors j)).length < 2^p.headerWidth)
    (external : CompactWrite.Source m p.externalBase p.external) :
    BoundedRun pub macros initializer s m (p.task.cost w) (fun z =>
      z.reg 5 = p.burstBase ∧
      z.reg 15 = (CompactFrame.pack w (CellSparse.Packet.input p.directory p.privateWires p.external)).length ∧
      z.mem = readings (p.task.image m)) := by
  have input : p.task.Stored m :=
    ⟨rows,chunks_stored (readings m) p.slot p.headerWidth p.factors p.parts p.publicBase sent bodyRoom bodyFits words,
      external⟩
  apply (initializer_run pub macros p.task s m regs input room).mono le_rfl
  rintro z ⟨base,count,mem⟩
  exact ⟨base,by simpa only [Task.burst,p.payload] using count,mem⟩

/-- At the returned address and count, the original opaque tables occur in the exact
private-program packet read by the finite-width native call instruction. -/
theorem Placed.previous {Site : Type} {w : ℕ} (p : Placed Site) {s : Bank w} {m m' : Memory w}
    (base : readings s 5 = p.burstBase)
    (count : readings s 15 = (CompactFrame.pack w (CellSparse.Packet.input p.directory p.privateWires p.external)).length)
    (mem : readings m' = readings (p.task.image m)) :
    TeamRAM.previous m' (.burst (s 5).val (s 15).val) =
      CompactFrame.pack w (CellSparse.Packet.input p.directory p.privateWires p.external) := by
  have eq : p.task.burst w = _ := congrArg (CompactFrame.pack w) p.payload
  rw [←eq]
  exact initializer_burst p.task base (count.trans (congrArg List.length eq.symm)) mem

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketSupplementalTyped
section
/-! # Combining public geometry records with original-site supplemental checks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket.Supplement

open VPVNP.BurstRAM CellSparse CellSparse.Packet CellSparse.Packet.Source
open CellPacketEncode (packet)
open private chunks_bits box_parts frame_append from OAI.Fused.B0287x1

variable {Site : Type}

/-- The compact typed counts used by the fixed prepass. -/
def measured (geomBase : ℕ) (geom extra : List Record) : Data :=
  ⟨geomBase,geom.length,(geom.flatMap record).length,extra.length,(extra.flatMap record).length⟩

/-- Geometry-supplied header words and one-copy boxes, ending before the record count. -/
def prefixParts (p : Placed Site) : List (CellSparse.Packet.Source.Part Site) :=
  .publicWords [p.privateWires,p.boxes.length] :: p.boxes.map boxPart

/-- The fixed prefix keeps the same raw descriptor addresses when the number of
private supplemental rows varies. -/
def prefixChunks (p : Placed Site) : List Chunk :=
  chunks p.slot p.headerWidth p.factors p.publicBase (prefixParts p)

/-- The four native source intervals for the combined record count, ordinary rows,
supplemental rows and public report words, in private generator order. -/
def tailChunks (l : Layout) (p : Placed Site) (geomBase : ℕ) (extra : List Record) : List Chunk :=
  [.words l.merged [p.rows.length+extra.length],
   .words (geomBase+1) (p.rows.flatMap record),.words l.supplement (extra.flatMap record),
   .words (geomBase+1+(p.rows.flatMap record).length) (fieldList vector p.reports)]

/-- The initializer ABI stays fixed. Only the four reserved final source intervals
change after the true sidecar measurements become available. -/
def task (l : Layout) (p : Placed Site) (geomBase : ℕ) (extra : List Record) : Task :=
  {p.task with chunks := prefixChunks p ++ tailChunks l p geomBase extra}

/-- The actual four descriptors emitted by the native arithmetic routine select
the required typed data intervals. -/
theorem tail_descriptors (l : Layout) (p : Placed Site) (geomBase : ℕ) (extra : List Record)
    (reports : l.reportWords = (fieldList vector p.reports).length) :
    CellPacket.descriptors (tailChunks l p geomBase extra) = descriptors l (measured geomBase p.rows extra) := by
  simp [CellPacket.descriptors,tailChunks,Chunk.descriptor,descriptors,measured,reports]

/-- The complete spliced argument is the exact typed private program with all
site-dependent checks after the geometry records. In particular the true merged
record count is encoded even when the sidecar has variable length. -/
theorem payload_eq (l : Layout) (p : Placed Site) (geomBase : ℕ) (extra : List Record) :
    (task l p geomBase extra).payload =
      CellSparse.Packet.input {p.directory with records := p.rows++extra} p.privateWires p.external := by
  apply congrArg (fun xs => RationalHitting.StackLanguage.codeWord xs ++ p.external)
  change ((prefixChunks p ++ tailChunks l p geomBase extra).flatMap Chunk.bits) = _
  rw [List.flatMap_append,prefixChunks,chunks_bits]
  simp only [prefixParts,List.flatMap_cons,Part.denote,box_parts,tailChunks,List.flatMap_nil,List.append_nil,Chunk.bits]
  simp only [←frame_append,CellSparse.Packet.bits,CellSparse.Packet.words,fieldList,Placed.directory,
    List.length_append,List.flatMap_append,List.length_map,List.cons_append,List.nil_append,List.append_assoc]
  rfl

end RoutingISA.CellPacket.Supplement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketInitializerCost
section
/-! # Sparse resource bounds for the physical private-cell initializer

The geometry contributes one machine word per public field. Each original site
contributes its length header and a single bounded description, independently of
the number of times the private macro refers to it. The external assignment
contributes one bit per wire. These quantities bound the native ticks, scratch
addresses, and physical words passed to the private call.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM CellSparse CellSparse.Packet.Source RationalHitting.StackLanguage

variable {Site : Type} {w : ℕ}

/-- Public word scans, descriptor visits, original descriptions (including their header),
and the actual number of external inputs, in the schedule of a placed cell. -/
def Placed.units (p : Placed Site) (w description : ℕ) : ℕ :=
  (w+1)*((p.parts.flatMap Part.publicBuffer).length+p.parts.length+1) +
    (description+1)*(privateKeys p.parts).length + p.external.length

/-- In the concrete plan there are two fixed public blocks and one part per box ordinal.
Only original-site box ordinals contribute private descriptions. -/
theorem Placed.units_plan (p : Placed Site) (w description : ℕ) :
    p.units w description =
      (w+1)*((p.parts.flatMap Part.publicBuffer).length+p.boxes.length+3) +
        (description+1)*(p.boxes.filterMap Sum.getRight?).length + p.external.length := by
  have h : p.parts.length = p.boxes.length+2 := by simp [Placed.parts,plan]
  have k := privateKeys_plan p.privateWires p.boxes p.rows p.reports
  change privateKeys p.parts = p.boxes.filterMap Sum.getRight? at k
  rw [Placed.units,h,k]
  ring

/-- The encoded sparse packet itself, before the external bank and enclosing field markers.
All public scalar magnitudes are bounded by their actual physical word values. -/
theorem Placed.packet_length_le (p : Placed Site) (m : Memory w) (description : ℕ)
    (room : ∀ j, p.headerWidth+(boxBody (p.factors j)).length ≤ description)
    (words : WordsAt (readings m) p.publicBase (p.parts.flatMap Part.publicBuffer)) :
    p.task.packet.length ≤
      (2*w+2)*(p.parts.flatMap Part.publicBuffer).length + description*(privateKeys p.parts).length :=
  chunks_bits_length_le m p.slot p.headerWidth description p.factors p.parts p.publicBase room words

/-- The same estimate on the generator's actual typed input packet. -/
theorem Placed.typed_packet_length_le (p : Placed Site) (m : Memory w) (description : ℕ)
    (room : ∀ j, p.headerWidth+(boxBody (p.factors j)).length ≤ description)
    (words : WordsAt (readings m) p.publicBase (p.parts.flatMap Part.publicBuffer)) :
    (CellSparse.Packet.bits p.directory p.privateWires).length ≤
      (2*w+2)*(p.parts.flatMap Part.publicBuffer).length + description*(privateKeys p.parts).length := by
  have eq : p.task.packet = CellSparse.Packet.bits p.directory p.privateWires :=
    packet_bits p.slot p.headerWidth p.factors p.privateWires p.boxes p.rows p.reports p.publicBase
  rw [←eq]
  exact p.packet_length_le m description room words

/-- The actual native initializer fits 300 ticks per sparse resource unit. -/
theorem Placed.cost_le (p : Placed Site) (m : Memory w) (description : ℕ)
    (room : ∀ j, p.headerWidth+(boxBody (p.factors j)).length ≤ description)
    (words : WordsAt (readings m) p.publicBase (p.parts.flatMap Part.publicBuffer)) :
    p.task.cost w ≤ 300*p.units w description := by
  have packetBound := p.packet_length_le m description room words
  have work := chunks_work_total_le p.slot p.headerWidth description w p.factors p.parts p.publicBase room
  have n : p.task.chunks.length = p.parts.length := chunks_length p.slot p.headerWidth p.factors p.parts p.publicBase
  change (p.task.chunks.map (Chunk.work w)).sum ≤ _ at work
  have f := finishCost_le p.task.packet p.external
  change chunksCost w p.task.chunks + finishCost p.task.packet p.external ≤ _
  rw [chunksCost_eq,n]
  unfold Placed.units
  nlinarith only [work, f, packetBound, Nat.zero_le (w*(p.parts.flatMap Part.publicBuffer).length),
    Nat.zero_le (w*p.parts.length), Nat.zero_le (description*(privateKeys p.parts).length)]

/-- One scratch word holds one enclosing-field or external bit. -/
theorem Placed.scratch_length_le (p : Placed Site) (m : Memory w) (description : ℕ)
    (room : ∀ j, p.headerWidth+(boxBody (p.factors j)).length ≤ description)
    (words : WordsAt (readings m) p.publicBase (p.parts.flatMap Part.publicBuffer)) :
    p.task.payload.length ≤ 4*p.units w description := by
  have packetBound := p.packet_length_le m description room words
  change (codeWord p.task.packet ++ p.external).length ≤ _
  rw [List.length_append,codeWord_length]
  unfold Placed.units
  nlinarith only [packetBound, Nat.zero_le (w*p.parts.length), Nat.zero_le (description*(privateKeys p.parts).length)]

/-- The burst occupies the quotient of the framed payload size by machine width, plus
one final word containing its terminator and padding. -/
theorem Placed.burst_length_le (p : Placed Site) (m : Memory w) (description : ℕ) (hw : 0 < w)
    (room : ∀ j, p.headerWidth+(boxBody (p.factors j)).length ≤ description)
    (words : WordsAt (readings m) p.publicBase (p.parts.flatMap Part.publicBuffer)) :
    (p.task.burst w).length ≤ (8*p.units w description)/w+1 := by
  have size := p.scratch_length_le m description room words
  rw [Task.burst, CompactFrame.length_pack, ← CompactFrame.wordCount, CompactFrame.wordCount_terminator hw]
  exact Nat.succ_le_succ (Nat.div_le_div_right (by omega))

/-- Publicly reserved scratch and burst intervals imply the exact room assumptions of the
physical initializer, uniformly over all private descriptions of the stated size. -/
theorem Placed.room_of_reservation (p : Placed Site) (m : Memory w) (description : ℕ) (hw : 0 < w)
    (body : ∀ j, p.headerWidth+(boxBody (p.factors j)).length ≤ description)
    (words : WordsAt (readings m) p.publicBase (p.parts.flatMap Part.publicBuffer))
    (chunkEnd : ∀ c ∈ p.task.chunks, c.endSource ≤ p.scratchBase)
    (tableEnd : p.descriptorBase+3*p.parts.length ≤ p.scratchBase)
    (externalApart : CompactWrite.Disjoint p.externalBase p.external.length p.scratchBase (4*p.units w description))
    (burstApart : CompactWrite.Disjoint p.scratchBase (4*p.units w description) p.burstBase ((8*p.units w description)/w+1))
    (sourceFit : p.externalBase+p.external.length < 2^w)
    (scratchFit : p.scratchBase+4*p.units w description < 2^w)
    (burstFit : p.burstBase+((8*p.units w description)/w+1) ≤ 2^w)
    (countFit : (8*p.units w description)/w+1 < 2^w) : p.task.Room w := by
  have scratch := p.scratch_length_le m description body words
  have burst := p.burst_length_le m description hw body words
  have n : p.task.chunks.length = p.parts.length := chunks_length p.slot p.headerWidth p.factors p.parts p.publicBase
  refine ⟨hw,chunkEnd,?_,?_,?_,sourceFit,?_,?_,burst.trans_lt countFit⟩
  · rw [n]; exact tableEnd
  · change p.externalBase+p.external.length ≤ p.scratchBase ∨ p.scratchBase+p.task.payload.length ≤ p.externalBase
    rcases externalApart with h | h <;> omega
  · change p.scratchBase+p.task.payload.length ≤ p.burstBase ∨ p.burstBase+(p.task.burst w).length ≤ p.scratchBase
    rcases burstApart with h | h <;> omega
  · change p.scratchBase+p.task.payload.length < 2^w; omega
  · change p.burstBase+(p.task.burst w).length ≤ 2^w; omega

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketSupplementalMemory
section
/-! # The patched descriptor image and the true spliced cell input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket.Supplement

open VPVNP.BurstRAM DiagonalResidueRAM Packing.Directory.ISA CellSparse CellSparse.Packet

variable {w : ℕ} {Site : Type}

/-- Addresses outside both the merged count and the four reserved triples. -/
def Outside (l : Layout) (a : ℕ) : Prop := a ≠ l.merged ∧ (a < l.tail ∨ l.tail+12 ≤ a)

/-- The native count and descriptor prepass has no other memory effects. -/
theorem image_outside (l : Layout) (d : Data) (m : Memory w) {a : ℕ} (outside : Outside l a) :
    image l d m a = m a := by
  rw [image,putWords_outside,Function.update_of_ne outside.1]
  simpa [descriptors] using outside.2

/-- The actual native descriptor stores read back as natural values when all
declared addresses and counts fit the physical words. -/
theorem descriptor_read (l : Layout) (d : Data) (m : Memory w)
    (fit : ∀ x ∈ descriptors l d, x < 2^w) :
    WordsAt (readings (image l d m)) l.tail (descriptors l d) := by
  intro i
  change (putWords _ l.tail ((descriptors l d).map (DiagonalResidueRAM.word w)) (l.tail+i.val)).val = _
  have k : i.val < ((descriptors l d).map (DiagonalResidueRAM.word w)).length := by simpa only [List.length_map] using i.isLt
  have read := congrArg Fin.val (putWords_read (Function.update m l.merged (DiagonalResidueRAM.word w (d.geomCount+d.suppCount)))
    l.tail ((descriptors l d).map (DiagonalResidueRAM.word w)) ⟨i.val,k⟩)
  change (putWords _ _ _ (l.tail+i.val)).val = (((descriptors l d).map (DiagonalResidueRAM.word w))[i.val]).val at read
  simpa only [List.getElem_map,word_val _ _ (fit _ (List.getElem_mem i.isLt))] using read

/-- Scalar and address registers loaded by the prepass suffice for the descriptor
representability proof, even though the supplemental word count depends on the sidecars. -/
theorem descriptors_fit (l : Layout) (d : Data) (s : Bank w) (m : Memory w) (input : Input l d s m)
    (baseFit : d.geomBase+1+d.geomWords < 2^w) (hw : 0 < w) :
    ∀ x ∈ descriptors l d, x < 2^w := by
  have merged := input.merged.symm.trans_lt (s 5).isLt
  have extra := input.source.symm.trans_lt (s 3).isLt
  have words := input.suppWords.symm.trans_lt (m (l.counters+1)).isLt
  have report := input.report.symm.trans_lt (s 6).isLt
  have one : 1 < 2^w := Nat.one_lt_pow hw.ne' (by decide)
  intro x hx
  simp only [descriptors,List.mem_cons,List.not_mem_nil,or_false] at hx
  omega

private theorem append_words {mem : ℕ → ℕ} {a : ℕ} {xs ys : List ℕ}
    (hx : WordsAt mem a xs) (hy : WordsAt mem (a+xs.length) ys) : WordsAt mem a (xs++ys) := by
  intro i
  by_cases left : i.val < xs.length
  · simpa only [List.getElem_append_left left] using hx ⟨i.val,left⟩
  · have bound : i.val-xs.length < ys.length := by have h := i.isLt; simp only [List.length_append] at h; omega
    have h := hy ⟨i.val-xs.length,bound⟩
    simp only [List.getElem_append_right (by omega : xs.length ≤ i.val)]
    simpa only [show a+xs.length+(i.val-xs.length)=a+i.val by omega] using h

private theorem keepWords (l : Layout) (d : Data) (m : Memory w) (a : ℕ) (xs : List ℕ)
    (src : WordsAt (readings m) a xs) (away : ∀ i < xs.length, Outside l (a+i)) :
    WordsAt (readings (image l d m)) a xs := by
  intro i
  change (image l d m (a+i.val)).val = _
  rw [image_outside l d m (away _ i.isLt)]
  exact src i

private theorem keepChunk (l : Layout) (d : Data) (m : Memory w) (c : Chunk)
    (h : c.Stored (readings m)) (away : ∀ a, c.base ≤ a → a < c.endSource → Outside l a) :
    c.Stored (readings (image l d m)) := by
  cases c with
  | words a xs =>
    exact keepWords l d m a xs h (fun i hi => away (a+i) (Nat.le_add_right ..) (Nat.add_lt_add_left hi _))
  | box a H bs =>
    change ∀ j, a ≤ j → j < a+H+bs.length → Outside l j at away
    refine ⟨h.1,fun i => ?_, fun i => ?_⟩
    · change (image l d m (a+i.val)).val = _
      rw [image_outside l d m (away (a+i.val) (Nat.le_add_right ..) (by have := i.isLt; omega))]
      exact h.2.1 i
    · change (image l d m (a+H+i.val)).val = _
      rw [image_outside l d m (away (a+H+i.val) (by omega) (Nat.add_lt_add_left i.isLt _))]
      exact h.2.2 i

/-- The physical post-prepass memory satisfies the initializer input for the
merged typed directory. Public geometry and the true supplemental producer supply
separate word banks, and the count and four triples come from actual prepass stores. -/
theorem stored (p : Placed Site) (l : Layout) (base : ℕ) (extra : List Record) (m : Memory w)
    (report : l.reportWords = (fieldList vector p.reports).length)
    (endPrefix : p.descriptorBase+(CellPacket.descriptors (prefixChunks p)).length = l.tail)
    (prefixRows : WordsAt (readings m) p.descriptorBase (CellPacket.descriptors (prefixChunks p)))
    (boxes : ∀ c ∈ prefixChunks p, c.Stored (readings m))
    (geom : WordsAt (readings m) base (fieldList record p.rows++fieldList vector p.reports))
    (supp : WordsAt (readings m) l.supplement (extra.flatMap record))
    (external : CompactWrite.Source m p.externalBase p.external)
    (prefixAway : ∀ i < (CellPacket.descriptors (prefixChunks p)).length, Outside l (p.descriptorBase+i))
    (boxAway : ∀ c ∈ prefixChunks p, ∀ a, c.base ≤ a → a < c.endSource → Outside l a)
    (geomAway : ∀ i < (fieldList record p.rows++fieldList vector p.reports).length, Outside l (base+i))
    (suppAway : ∀ i < (extra.flatMap record).length, Outside l (l.supplement+i))
    (extAway : ∀ i < p.external.length, Outside l (p.externalBase+i))
    (countApart : l.merged < l.tail ∨ l.tail+12 ≤ l.merged)
    (countFit : p.rows.length+extra.length < 2^w)
    (descFit : ∀ x ∈ descriptors l (measured base p.rows extra), x < 2^w) :
    (task l p base extra).Stored (image l (measured base p.rows extra) m) := by
  let d := measured base p.rows extra
  let mt := image l d m
  have gs := keepWords l d m base _ geom geomAway
  have gs' : WordsAt (readings mt) base ([p.rows.length] ++
      ((p.rows.flatMap record)++fieldList vector p.reports)) := gs
  have ts : WordsAt (readings mt) (base+1) ((p.rows.flatMap record)++fieldList vector p.reports) := gs'.right
  have use := keepWords l d m _ _ supp suppAway
  have merge : (image l d m l.merged).val = p.rows.length+extra.length := by
    rw [image,putWords_outside,Function.update_self,word_val]
    · rfl
    · exact countFit
    · simpa [descriptors] using countApart
  constructor
  · change WordsAt (readings mt) p.descriptorBase
      ((prefixChunks p ++ tailChunks l p base extra).flatMap Chunk.descriptor)
    rw [List.flatMap_append]
    apply append_words (keepWords l d m _ _ prefixRows prefixAway)
    change WordsAt (readings mt) (p.descriptorBase+(CellPacket.descriptors (prefixChunks p)).length) (CellPacket.descriptors (tailChunks l p base extra))
    rw [endPrefix,tail_descriptors l p base extra report]
    exact descriptor_read l d m descFit
  · intro c hc
    change c ∈ prefixChunks p ++ tailChunks l p base extra at hc
    rcases List.mem_append.mp hc with hp | ht
    · exact keepChunk l d m c (boxes c hp) (boxAway c hp)
    · simp only [tailChunks,List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · change WordsAt (readings mt) l.merged [p.rows.length+extra.length]
        intro i
        change (image l d m (l.merged+i.val)).val = [p.rows.length+extra.length][i.val]
        simp [merge]
      · exact ts.left
      · exact use
      · exact ts.right
  · intro i hi
    change (image l d m (p.externalBase+i)).val = _
    rw [image_outside l d m (extAway i hi)]
    exact external i hi

end RoutingISA.CellPacket.Supplement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketSupplementalBatchMemory
section
/-! # Memory used by the supplemental record prepass over owned cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket.Supplement.Batch

open VPVNP.BurstRAM Packing.Directory.ISA DiagonalResidueRAM

/-- A single owned cell's geometry and two private sidecar counters. -/
structure Cell where
  /-- Four control words and the tail address derived from the task directory. -/
  layout : Layout
  /-- Measurements of the real private and public record streams. -/
  data : Data

/-- Addresses read before changing the four descriptors and the merged count. -/
def Cell.sources (c : Cell) (tasks controls i : ℕ) : List ℕ :=
  [tasks+7*i+1,controls+4*i,controls+4*i+1,controls+4*i+2,controls+4*i+3,
    c.layout.tail+1,c.layout.tail+2,c.data.geomBase,c.layout.counters,c.layout.counters+1]

/-- The existing seven-word task row gives the exclusive descriptor endpoint. The four
local controls and the original geometry and sidecar counters supply the remaining words. -/
structure Stored {w : ℕ} (c : Cell) (tasks controls i : ℕ) (m : Memory w) : Prop where
  tailEnd : readings m (tasks+7*i+1) = c.layout.tail+12
  source : readings m (controls+4*i) = c.layout.supplement
  counters : readings m (controls+4*i+1) = c.layout.counters
  merged : readings m (controls+4*i+2) = c.layout.merged
  report : readings m (controls+4*i+3) = c.layout.reportWords
  base : readings m (c.layout.tail+1) = c.data.geomBase
  tailLen : readings m (c.layout.tail+2) = 1+c.data.geomWords+c.layout.reportWords
  geomCount : readings m c.data.geomBase = c.data.geomCount
  suppCount : readings m c.layout.counters = c.data.suppCount
  suppWords : readings m (c.layout.counters+1) = c.data.suppWords

/-- Bounds of the arithmetic operations in the fixed per-cell code. -/
structure Room (c : Cell) (w : ℕ) : Prop where
  tail : c.layout.tail+12 < 2^w
  counters : c.layout.counters+1 < 2^w
  base : c.data.geomBase+1+c.data.geomWords < 2^w
  count : c.data.geomCount+c.data.suppCount < 2^w

/-- The address belongs to neither of this cell's two output regions. -/
def Cell.Outside (c : Cell) (addr : ℕ) : Prop :=
  Supplement.Outside c.layout addr

/-- Chronological effects of the owned-cell prepass, including every descriptor store. -/
def written {w : ℕ} (m : Memory w) (cells : ℕ → Cell) : ℕ → Memory w
  | 0 => m
  | i+1 => Supplement.image (cells i).layout (cells i).data (written m cells i)

/-- The scan leaves a physical word intact throughout every interval of cells whose
descriptor and count writes avoid it. -/
theorem preserve {w i j : ℕ} (m : Memory w) (cells : ℕ → Cell) (ij : i ≤ j) (addr : ℕ)
    (outside : ∀ k, i ≤ k → k < j → (cells k).Outside addr) :
    written m cells j addr = written m cells i addr := by
  induction j with
  | zero => have := Nat.eq_zero_of_le_zero ij; subst i; rfl
  | succ j ih =>
    by_cases done : i = j+1
    · rw [done]
    · rw [written,Supplement.image_outside _ _ _ (outside j (by omega) (by omega))]
      exact ih (by omega) fun k hk hj => outside k hk (by omega)

/-- A later owned cell reads the original producers when every earlier descriptor and
merged-count write avoids its ten source addresses. -/
theorem stored_prefix {w tasks controls i : ℕ} (m : Memory w) (cells : ℕ → Cell)
    (init : Stored (cells i) tasks controls i m)
    (separated : ∀ k < i, ∀ addr ∈ (cells i).sources tasks controls i, (cells k).Outside addr) :
    Stored (cells i) tasks controls i (written m cells i) := by
  have keep (addr : ℕ) (h : addr ∈ (cells i).sources tasks controls i) :
      readings (written m cells i) addr = readings m addr :=
    congrArg Fin.val (preserve m cells (i := 0) (Nat.zero_le _) addr (fun k _ hk => separated k hk addr h))
  constructor <;> rw [keep _ (by simp [Cell.sources])] <;> first
    | exact init.tailEnd | exact init.source | exact init.counters | exact init.merged | exact init.report
    | exact init.base | exact init.tailLen | exact init.geomCount | exact init.suppCount | exact init.suppWords

/-- The four actual triples of any owned cell survive the rest of the prepass when
later descriptor and count writes are disjoint from this cell's descriptor interval. -/
theorem descriptor_at {w i count : ℕ} (m : Memory w) (cells : ℕ → Cell) (hi : i < count)
    (j : Fin (Supplement.descriptors (cells i).layout (cells i).data).length)
    (apart : ∀ k, i < k → k < count → (cells k).Outside ((cells i).layout.tail+j.val)) :
    written m cells count ((cells i).layout.tail+j.val) =
      word w (Supplement.descriptors (cells i).layout (cells i).data)[j] := by
  rw [preserve m cells (i := i+1) hi _ (fun k hk hc => apart k hk hc),written,Supplement.image,
    putWords_read _ _ _ ⟨j.val,by simpa only [List.length_map] using j.isLt⟩]
  simp

/-- Read the actual merged public and private count at the end of the batch. -/
theorem merged_at {w i count : ℕ} (m : Memory w) (cells : ℕ → Cell) (hi : i < count)
    (self : (cells i).layout.merged < (cells i).layout.tail ∨
      (cells i).layout.tail+12 ≤ (cells i).layout.merged)
    (apart : ∀ k, i < k → k < count → (cells k).Outside (cells i).layout.merged) :
    written m cells count (cells i).layout.merged = word w ((cells i).data.geomCount+(cells i).data.suppCount) := by
  rw [preserve m cells (i := i+1) hi _ (fun k hk hc => apart k hk hc),written,Supplement.image,
    putWords_outside _ _ _ _ (by simpa only [List.length_map,Supplement.descriptors,
      List.length_cons,List.length_nil] using self),Function.update_self]

end RoutingISA.CellPacket.Supplement.Batch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketSupplementalCost
section
/-! # Sparse resource bounds with true sidecar-dependent use-check records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket.Supplement

open VPVNP.BurstRAM CellSparse CellSparse.Packet CellSparse.Packet.Source RationalHitting.StackLanguage

variable {w : ℕ} {Site : Type}

/-- Each physical integer word contributes at most a word-width factor. Each
opaque body is scanned just once together with its one length header. -/
def chunkUnits (w : ℕ) : Chunk → ℕ
  | .words _ xs => (w+1)*(xs.length+1)
  | .box _ H bs => H+bs.length+1

private theorem chunk_work (w : ℕ) (c : Chunk) : c.work w = 60*chunkUnits w c := by
  cases c <;> simp [Chunk.work,chunkUnits]
  ring

private theorem source_length (m : Memory w) (c : Chunk) (src : c.Stored (readings m)) :
    c.bits.length ≤ 2*chunkUnits w c := by
  cases c with
  | box a H bs => simp only [Chunk.bits,chunkUnits]; omega
  | words a xs =>
    have bound (x : ℕ) (hx : x ∈ xs) : x < 2^w := by
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
      exact (src ⟨i,hi⟩).symm.trans_lt (m (a+i)).isLt
    have h := CellPacketEncode.packet_length_le xs bound
    change (CellPacketEncode.packet xs).length ≤ 2*((w+1)*(xs.length+1))
    nlinarith

private theorem totals (m : Memory w) (cs : List Chunk) (src : ∀ c ∈ cs, c.Stored (readings m)) :
    (cs.flatMap Chunk.bits).length ≤ 2*(cs.map (chunkUnits w)).sum ∧
      cs.length ≤ (cs.map (chunkUnits w)).sum ∧
      (cs.map (Chunk.work w)).sum = 60*(cs.map (chunkUnits w)).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨length,count,work⟩ := ih fun b h => src b (List.mem_cons_of_mem _ h)
    have head := source_length m c (src c List.mem_cons_self)
    have pos : 0 < chunkUnits w c := by cases c <;> simp [chunkUnits]
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,List.length_cons,chunk_work w c,work]
    omega

/-- Resource units of the revised packet, including four tail descriptors and the
supplemental words actually produced from the original descriptions. -/
def units (p : Placed Site) (extra : List Record) (w description : ℕ) :=
  p.units w description + (w+1)*(3+(extra.flatMap record).length)

private theorem parts_units (p : Placed Site) (ps : List (CellSparse.Packet.Source.Part Site))
    (base description : ℕ) (room : ∀ j, p.headerWidth+(boxBody (p.factors j)).length ≤ description) :
    ((chunks p.slot p.headerWidth p.factors base ps).map (chunkUnits w)).sum ≤
      (w+1)*((ps.flatMap Part.publicBuffer).length+ps.length)+(description+1)*(privateKeys ps).length := by
  induction ps generalizing base with
  | nil => simp [chunks,privateKeys]
  | cons a ps ih =>
    cases a with
    | publicWords xs =>
      have h := ih (base+xs.length)
      simp only [chunks,List.map_cons,List.sum_cons,chunkUnits,List.flatMap_cons,Part.publicBuffer,
        List.length_append,List.length_cons,privateKeys,List.filterMap_cons_none] at h ⊢
      linarith
    | original j =>
      have h := ih base
      have key : (privateKeys (Part.original j::ps)).length = (privateKeys ps).length+1 := rfl
      rw [key]
      simp only [chunks,List.map_cons,List.sum_cons,chunkUnits,List.flatMap_cons,Part.publicBuffer,
        List.nil_append,List.length_cons] at h ⊢
      nlinarith only [h,room j,Nat.zero_le w]

private theorem revised_units (p : Placed Site) (l : Layout) (base : ℕ) (extra : List Record)
    (description : ℕ) (room : ∀ j, p.headerWidth+(boxBody (p.factors j)).length ≤ description) :
    (((task l p base extra).chunks.map (chunkUnits w)).sum+1+(task l p base extra).external.length) ≤
      units p extra w description := by
  have h := parts_units (w := w) p (prefixParts p) p.publicBase description room
  have shape : p.parts = prefixParts p ++ [.publicWords (fieldList record p.rows++fieldList vector p.reports)] := by
    simp [Placed.parts,plan,prefixParts]
  simp only [task,List.map_append,List.sum_append,prefixChunks,tailChunks,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,chunkUnits,List.length_cons,List.length_nil,units,Placed.units,shape,
    List.flatMap_append,List.flatMap_cons,List.flatMap_nil,Part.publicBuffer,List.append_nil,List.length_append,
    privateKeys,List.filterMap_append,List.filterMap_cons_none,List.filterMap_nil,fieldList] at h ⊢
  change _ + 1 + p.external.length ≤ _
  nlinarith only [h,Nat.zero_le w]

/-- The original bounds on true native initializer ticks, scratch words and
burst words still hold with the additional three descriptors and the dynamically
emitted use-check records. A separate 42-tick fixed arithmetic prepass suffices. -/
theorem limits (p : Placed Site) (l : Layout) (base : ℕ) (extra : List Record)
    (m : Memory w) (description : ℕ) (hw : 0 < w)
    (src : (task l p base extra).Stored m)
    (room : ∀ j, p.headerWidth+(boxBody (p.factors j)).length ≤ description) :
    let t := task l p base extra
    let U := units p extra w description
    t.cost w ≤ 300*U ∧ t.payload.length ≤ 4*U ∧ (t.burst w).length ≤ (8*U)/w+1 := by
  intro t U
  have compact := revised_units (w := w) p l base extra description room
  change (t.chunks.map (chunkUnits w)).sum+1+t.external.length ≤ U at compact
  obtain ⟨packet,count,work⟩ := totals m t.chunks src.chunks
  change t.packet.length ≤ _ at packet
  have finish := finishCost_le t.packet t.external
  have length : t.payload.length = 2*t.packet.length+1+t.external.length := by
    simp [Task.payload,envelope,codeWord_length]
  have scratch : t.payload.length ≤ 4*U := by omega
  refine ⟨?_,scratch,?_⟩
  · rw [Task.cost,chunksCost_eq,work]
    omega
  · rw [Task.burst,CompactFrame.length_pack,←CompactFrame.wordCount,CompactFrame.wordCount_terminator hw]
    exact Nat.succ_le_succ (Nat.div_le_div_right (by omega))

end RoutingISA.CellPacket.Supplement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketSupplementalBatch
section
/-! # The native supplemental record prepass over the team's owned task rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket.Supplement.Batch

open VPVNP.BurstRAM

/-- Read the exclusive descriptor endpoint from the seven-word task table and the
four control scalars from the local owned-cell table. -/
def readRow : Code := .block [
  .constant 44 7,.binary .mul 45 44 43,.binary .add 45 41 45,.constant 44 1,.binary .add 45 45 44,
  .load 46 45,.constant 47 12,.binary .sub 2 46 47,
  .constant 47 4,.binary .mul 45 47 43,.binary .add 45 42 45,
  .load 3 45,.binary .add 45 45 44,.load 4 45,.binary .add 45 45 44,.load 5 45,
  .binary .add 45 45 44,.load 6 45]

/-- Read, patch, then advance to the next owned row. -/
def body : Code := .seq readRow (.seq Supplement.code (.binary .add 43 43 44))

/-- The loop executes precisely once per owned cell, including teams with zero cells. -/
def scan : Code := .seq (.constant 43 0) (.whileLt 43 40 body)

/-- Initialize the count and two pointers from the genuine current geometry frame.
Control word 11 is read indirectly through the directory pointer in slot 92. -/
def loadDirectory : Code := .block [readFrame 40 62 63 90,readFrame 41 62 63 89,
  readFrame 42 62 63 92,.constant 63 11,.binary .add 62 42 63,.load 42 62]

/-- Public evaluator entry for the sparse supplemental prepass. -/
def entry : Code := .seq loadDirectory scan

/-- Register invariant shared by all loop iterations. -/
def Ready (tasks controls count i : ℕ) (s : Reg → ℕ) : Prop :=
  s 40 = count ∧ s 41 = tasks ∧ s 42 = controls ∧ s 43 = i

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {tasks controls count i : ℕ}

set_option maxRecDepth 3000 in
private theorem readRow_run (s : Bank w) (m : Memory w) (c : Cell) (hi : i < count)
    (h : Ready tasks controls count i (readings s)) (stored : Stored c tasks controls i m)
    (room : Room c w) (taskFit : tasks+7*count ≤ 2^w) (controlFit : controls+4*count ≤ 2^w) :
    ∃ es t, Runs pub mac readRow s m es t m ∧ traceCost es ≤ 18 ∧ Input c.layout c.data t m ∧
      Ready tasks controls count i (readings t) ∧ readings t 44 = 1 := by
  obtain ⟨hc,ht,hp,hi'⟩ := h
  have tail := room.tail
  have positive : w ≠ 0 := by rintro rfl; simp at tail
  have safe : readRow.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [readRow,Code.block,Code.safeReadOnly,Code.evalNat,
      addressOpFits,addressOp,ht,hp,hi']
    have endWord := stored.tailEnd
    omega
  obtain ⟨es,t,run,cost,eq⟩ := readRow.runReadOnly pub mac m s safe
  refine ⟨_,_,run,cost,⟨?_,?_,?_,?_,?_,stored.base,stored.tailLen,stored.geomCount,
    stored.suppCount,stored.suppWords⟩,?_,?_⟩
  all_goals
    simp (config := {decide := true}) [Ready,eq,readRow,Code.block,Code.evalNat,addressOp,
      hc,ht,hp,hi',stored.source]
  · rw [stored.tailEnd]; omega
  · exact stored.counters
  · simpa [Nat.add_assoc] using stored.merged
  · simpa [Nat.add_assoc] using stored.report

private theorem body_run (s : Bank w) (m : Memory w) (c : Cell) (hi : i < count)
    (h : Ready tasks controls count i (readings s)) (stored : Stored c tasks controls i m)
    (room : Room c w) (taskFit : tasks+7*count ≤ 2^w) (controlFit : controls+4*count ≤ 2^w) :
    ∃ es t, Runs pub mac body s m es t (Supplement.image c.layout c.data m) ∧
      traceCost es ≤ 61 ∧ Ready tasks controls count (i+1) (readings t) := by
  obtain ⟨xs,t,r₁,b₁,input,stable,one⟩ := readRow_run (pub := pub) (mac := mac) s m c hi h stored room taskFit controlFit
  obtain ⟨ys,v,mv,r₂,b₂,out⟩ := Supplement.run (pub := pub) (mac := mac) c.layout c.data t m
    input room.tail room.counters room.base room.count
  have same : mv = Supplement.image c.layout c.data m := funext fun j => Fin.ext (congrFun out j)
  subst mv
  have kept (j : Reg) (ok : Supplement.code.keeps j = true) : readings v j = readings t j :=
    congrArg Fin.val (r₂.keepsReg ok)
  have before : Ready tasks controls count i (readings v) :=
    ⟨(kept 40 (by decide)).trans stable.1,(kept 41 (by decide)).trans stable.2.1,
      (kept 42 (by decide)).trans stable.2.2.1,(kept 43 (by decide)).trans stable.2.2.2⟩
  have unit := (kept 44 (by decide)).trans one
  let inc : Code := .binary .add 43 43 44
  have safe : inc.safeReadOnly w (readings pub) (readings (Supplement.image c.layout c.data m)) (readings v) := by
    change readings v 43 + readings v 44 < 2^w
    rw [before.2.2.2,unit]
    have fits : count < 2^w := h.1.symm.trans_lt (s 40).isLt
    omega
  obtain ⟨zs,z,r₃,b₃,final⟩ := inc.runReadOnly pub mac _ v safe
  refine ⟨_,z,r₁.seq (r₂.seq r₃),?_,?_⟩
  · have last : traceCost zs ≤ 1 := b₃
    rw [show traceCost (xs++(ys++zs)) = traceCost xs+traceCost (ys++zs) from VPVNP.RAMBuckets.cost_append ..,
      show traceCost (ys++zs) = traceCost ys+traceCost zs from VPVNP.RAMBuckets.cost_append ..]
    omega
  · obtain ⟨hc,ht,hp,idx⟩ := before
    simp (config := {decide := true}) [Ready,final,inc,Code.evalNat,addressOp,hc,ht,hp,idx,unit]

/-- The native scan computes the chronological memory fold from the initially supplied
rows and numeric address separation. It uses at most 62 ticks per owned cell and two
additional ticks for initialization and the final guard. -/
theorem scan_run (s : Bank w) (m : Memory w) (cells : ℕ → Cell)
    (len : readings s 40 = count) (base : readings s 41 = tasks) (ctrl : readings s 42 = controls)
    (taskFit : tasks+7*count ≤ 2^w) (controlFit : controls+4*count ≤ 2^w)
    (init : ∀ i < count, Stored (cells i) tasks controls i m ∧ Room (cells i) w)
    (apart : ∀ j < count, ∀ k < j, ∀ addr ∈ (cells j).sources tasks controls j, (cells k).Outside addr) :
    ∃ es t, Runs pub mac scan s m es t (written m cells count) ∧ traceCost es ≤ 2+62*count ∧
      (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧ Ready tasks controls count count (readings t) := by
  let P (i : ℕ) (z : NatState) := Ready tasks controls count i z.reg ∧ z.mem = readings (written m cells i)
  have step (i : ℕ) (hi : i < count) (u : Bank w) (mu : Memory w) (p : P i (.ofWords u mu)) :
      BoundedRun pub mac body u mu 61 (P (i+1)) := by
    have live : mu = written m cells i := funext fun j => Fin.ext (congrFun p.2 j)
    subst mu
    obtain ⟨source,room⟩ := init i hi
    obtain ⟨xs,t,run,cost,ready⟩ := body_run (pub := pub) (mac := mac) u _ (cells i) hi p.1
      (stored_prefix m cells source (apart i hi)) room taskFit controlFit
    exact ⟨_,t,_,run,cost,ready,rfl⟩
  obtain ⟨xs,u,setup,b₁,regs⟩ := (Code.constant 43 0).runReadOnly pub mac m s (Nat.two_pow_pos _)
  have zero : P 0 (.ofWords u m) := by
    refine ⟨?_,rfl⟩
    change Ready tasks controls count 0 (readings u)
    simp (config := {decide := true}) [Ready,regs,Code.evalNat,len,base,ctrl]
  obtain ⟨ys,t,mt,loop,b₂,done⟩ := run_counted_loop pub mac 43 40 body count 61 P
    (fun _ _ h => ⟨h.1.2.2.2,h.1.1⟩) step 0 (Nat.zero_le _) u m zero
  have exactMem : mt = written m cells count := funext fun j => Fin.ext (congrFun done.2 j)
  subst mt
  have full := setup.seq loop
  refine ⟨_,t,full,?_,full.unsigned_events (by decide),done.1⟩
  rw [show traceCost (xs++ys) = traceCost xs+traceCost ys from VPVNP.RAMBuckets.cost_append ..]
  change traceCost xs ≤ 1 at b₁
  omega

/-- The outer frame and its indirect four-word table pointer are fetched by unsigned
native instructions before the owned-cell scan begins. -/
theorem entry_run (s : Bank w) (m : Memory w) (cells : ℕ → Cell)
    (frame : (pub 0).val+92 < 2^w) (pointer : readings m ((pub 0).val+92)+11 < 2^w)
    (len : readings m ((pub 0).val+90) = count) (base : readings m ((pub 0).val+89) = tasks)
    (ctrl : readings m (readings m ((pub 0).val+92)+11) = controls)
    (taskFit : tasks+7*count ≤ 2^w) (controlFit : controls+4*count ≤ 2^w)
    (init : ∀ i < count, Stored (cells i) tasks controls i m ∧ Room (cells i) w)
    (apart : ∀ j < count, ∀ k < j, ∀ addr ∈ (cells j).sources tasks controls j, (cells k).Outside addr) :
    ∃ es t, Runs pub mac entry s m es t (written m cells count) ∧ traceCost es ≤ 17+62*count ∧
      (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧ Ready tasks controls count count (readings t) := by
  have safe : loadDirectory.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [loadDirectory,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
      addressOpFits,addressOp,readings]
    change (m ((pub 0).val+92)).val+11 < 2^w at pointer
    omega
  obtain ⟨xs,u,first,b₁,eq⟩ := loadDirectory.runReadOnly pub mac m s safe
  have loaded : readings u 40 = count ∧ readings u 41 = tasks ∧ readings u 42 = controls := by
    simp (config := {decide := true}) [eq,loadDirectory,readFrame,Code.block,Code.evalNat,addressOp,
      show readings pub 0 = (pub 0).val from rfl,len,base,ctrl]
  obtain ⟨ys,t,rest,b₂,_,done⟩ := scan_run (pub := pub) (mac := mac) u m cells
    loaded.1 loaded.2.1 loaded.2.2 taskFit controlFit init apart
  have full := first.seq rest
  refine ⟨_,t,full,?_,full.unsigned_events (by decide),done⟩
  rw [show traceCost (xs++ys) = traceCost xs+traceCost ys from VPVNP.RAMBuckets.cost_append ..]
  change traceCost xs ≤ 15 at b₁
  omega

end RoutingISA.CellPacket.Supplement.Batch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketSupplementalBatchTyped
section
/-! # Reading each patched typed initializer from the completed supplemental batch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM

/-- A physical chunk stays readable when every address in its source interval is preserved. -/
theorem Chunk.Stored.congr {c : Chunk} {old new : ℕ → ℕ} (src : c.Stored old)
    (keep : ∀ a, c.base ≤ a → a < c.endSource → new a = old a) : c.Stored new := by
  cases c with
  | words a xs =>
    dsimp only [Chunk.base,Chunk.endSource] at keep
    intro j
    rw [keep _ (Nat.le_add_right ..) (Nat.add_lt_add_left j.isLt a)]
    exact src j
  | box a H xs =>
    dsimp only [Chunk.base,Chunk.endSource] at keep
    refine ⟨src.1,fun j => ?_,fun j => ?_⟩
    · rw [keep _ (Nat.le_add_right ..) (by have := j.isLt; omega)]
      exact src.2.1 j
    · rw [keep _ (by omega) (Nat.add_lt_add_left j.isLt _)]
      exact src.2.2 j

/-- Transfer a typed initializer through a physical memory update preserving the
same source addresses used by the genuine seven-word task scanner. -/
theorem Task.Stored.congr_sources {w table i : ℕ} {t : TypedBatch.Task} {m mt : Memory w}
    (src : t.cell.Stored m) (keep : ∀ a, t.SourceAt table i a → mt a = m a) : t.cell.Stored mt := by
  have value (a : ℕ) (h : t.SourceAt table i a) : readings mt a = readings m a := congrArg Fin.val (keep a h)
  constructor
  · intro j
    have len := j.isLt.trans_eq (descriptors_length t.cell.chunks)
    rw [value _ (.inr (.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left len _⟩))]
    exact src.descriptors j
  · intro c hc
    exact (src.chunks c hc).congr (fun a lo hi => value a (.inr (.inr (.inr ⟨c,hc,lo,hi⟩))))
  · intro j hj
    rw [keep _ (.inr (.inr (.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left hj _⟩)))]
    exact src.external j hj

namespace Supplement.Batch

open CellSparse CellSparse.Packet

variable {w i count tasks controls : ℕ} {Site : Type}

/-- The five original arrays consumed by the one-cell proof, before any supplemental
writes. Prefix chunks include actual length-delimited private boxes. -/
structure Original (p : Placed Site) (l : Layout) (base : ℕ) (extra : List Record) (m : Memory w) : Prop where
  prefixRows : WordsAt (readings m) p.descriptorBase (CellPacket.descriptors (prefixChunks p))
  boxes : ∀ c ∈ prefixChunks p, c.Stored (readings m)
  geom : WordsAt (readings m) base (fieldList record p.rows++fieldList vector p.reports)
  supp : WordsAt (readings m) l.supplement (extra.flatMap record)
  ext : CompactWrite.Source m p.externalBase p.external

/-- The true prepass needs these original typed source intervals only up to and
including this row's own descriptor patch. -/
def originalSource (p : Placed Site) (l : Layout) (base : ℕ) (extra : List Record) (a : ℕ) : Prop :=
  (p.descriptorBase ≤ a ∧ a < p.descriptorBase+(CellPacket.descriptors (prefixChunks p)).length) ∨
  (∃ c ∈ prefixChunks p, c.base ≤ a ∧ a < c.endSource) ∨
  (base ≤ a ∧ a < base+(fieldList record p.rows++fieldList vector p.reports).length) ∨
  (l.supplement ≤ a ∧ a < l.supplement+(extra.flatMap record).length) ∨
  (p.externalBase ≤ a ∧ a < p.externalBase+p.external.length)

private theorem Stored.desc_fit {c : Cell} {m : Memory w} (row : Stored c tasks controls i m) (room : Room c w) :
    ∀ x ∈ Supplement.descriptors c.layout c.data, x < 2^w := by
  have merged := row.merged.symm.trans_lt (m (controls+4*i+2)).isLt
  have source := row.source.symm.trans_lt (m (controls+4*i)).isLt
  have words := row.suppWords.symm.trans_lt (m (c.layout.counters+1)).isLt
  have reports := row.report.symm.trans_lt (m (controls+4*i+3)).isLt
  have tail := room.tail
  have base := room.base
  intro x hx
  simp only [Supplement.descriptors,List.mem_cons,List.not_mem_nil,or_false] at hx
  omega

/-- The task-table endpoint used by the actual batch loader is exactly twelve words
past the first tail descriptor, as there are four consecutive three-word chunks. -/
theorem tailEnd_of_taskRow (m : Memory w) (p : Placed Site) (l : Layout) (base callRow : ℕ) (extra : List Record)
    (prefixEnd : p.descriptorBase+(CellPacket.descriptors (prefixChunks p)).length = l.tail)
    (row : (⟨Supplement.task l p base extra,callRow⟩ : TypedBatch.Task).Stored m tasks i) :
    readings m (tasks+7*i+1) = l.tail+12 := by
  have value := row.2.1
  change readings m (tasks+7*i+1) = p.descriptorBase+3*(prefixChunks p++tailChunks l p base extra).length at value
  rw [CellPacket.descriptors_length] at prefixEnd
  rw [List.length_append,show (tailChunks l p base extra).length = 4 from rfl] at value
  omega

/-- All seven scalar fields of a typed task are still present after the supplemental
prepass, even though the descriptors to which they point have been rewritten. -/
theorem task_row (m : Memory w) (cells : ℕ → Cell) (t : TypedBatch.Task)
    (row : t.Stored m tasks i) (apart : ∀ k < count, ∀ j < 7, (cells k).Outside (tasks+7*i+j)) :
    t.Stored (written m cells count) tasks i := by
  have keep (j : ℕ) (hj : j < 7) : written m cells count (tasks+7*i+j) = m (tasks+7*i+j) :=
    preserve m cells (i := 0) (Nat.zero_le _) _ fun k _ hk => apart k hk j hj
  unfold TypedBatch.Task.Stored
  simp only [show written m cells count (tasks+7*i) = m (tasks+7*i) from keep 0 (by decide),
    keep 1 (by decide),keep 2 (by decide),keep 3 (by decide),keep 4 (by decide),keep 5 (by decide),keep 6 (by decide)]
  exact row

set_option maxRecDepth 2000 in
/-- The actual typed initializer for an owned cell can read its merged argument in the
completed batch. Before its patch all original inputs are protected. Afterward the
seven-word task's reads, including the new merged count and descriptors, are protected. -/
theorem typed_stored (m : Memory w) (cells : ℕ → Cell) (hi : i < count) (p : Placed Site)
    (base callRow : ℕ) (extra : List Record) (measures : (cells i).data = measured base p.rows extra)
    (report : (cells i).layout.reportWords = (fieldList vector p.reports).length)
    (endPrefix : p.descriptorBase+(CellPacket.descriptors (prefixChunks p)).length = (cells i).layout.tail)
    (row : Stored (cells i) tasks controls i m) (room : Room (cells i) w)
    (original : Original p (cells i).layout base extra m)
    (self : (cells i).layout.merged < (cells i).layout.tail ∨ (cells i).layout.tail+12 ≤ (cells i).layout.merged)
    (early : ∀ k ≤ i, ∀ a, originalSource p (cells i).layout base extra a → (cells k).Outside a)
    (later : ∀ k, i < k → k < count → ∀ a,
      (⟨Supplement.task (cells i).layout p base extra,callRow⟩ : TypedBatch.Task).SourceAt tasks i a →
        (cells k).Outside a) :
    (Supplement.task (cells i).layout p base extra).Stored (written m cells count) := by
  let l := (cells i).layout
  let t : TypedBatch.Task := ⟨Supplement.task l p base extra,callRow⟩
  have keep (a : ℕ) (h : originalSource p l base extra a) : written m cells i a = m a :=
    preserve m cells (i := 0) (Nat.zero_le _) a fun k _ hk => early k hk.le a h
  have take (a : ℕ) (xs : List ℕ) (before : WordsAt (readings m) a xs)
      (included : ∀ b, a ≤ b → b < a+xs.length → originalSource p l base extra b) :
      WordsAt (readings (written m cells i)) a xs := by
    intro j
    change (written m cells i (a+j.val)).val = _
    rw [keep _ (included _ (Nat.le_add_right ..) (Nat.add_lt_add_left j.isLt _))]
    exact before j
  have pref := take _ _ original.prefixRows fun _ lo up => Or.inl ⟨lo,up⟩
  have geo := take _ _ original.geom fun _ lo up => Or.inr (.inr (.inl ⟨lo,up⟩))
  have supp := take _ _ original.supp fun _ lo up => Or.inr (.inr (.inr (.inl ⟨lo,up⟩)))
  have boxes (c : Chunk) (hc : c ∈ prefixChunks p) : c.Stored (readings (written m cells i)) :=
    Chunk.Stored.congr (original.boxes c hc) fun a lo up => congrArg Fin.val (keep a (.inr (.inl ⟨c,hc,lo,up⟩)))
  have ext : CompactWrite.Source (written m cells i) p.externalBase p.external := by
    intro j hj
    rw [keep _ (.inr (.inr (.inr (.inr ⟨Nat.le_add_right ..,Nat.add_lt_add_left hj _⟩))))]
    exact original.ext j hj
  have countFit : p.rows.length+extra.length < 2^w := by
    have sumFit := room.count
    rw [measures] at sumFit
    exact sumFit
  have fits : ∀ x ∈ Supplement.descriptors l (measured base p.rows extra), x < 2^w := measures ▸ row.desc_fit room
  have now : t.cell.Stored (written m cells (i+1)) := by
    rw [written,measures]
    exact Supplement.stored p l base extra _ report endPrefix pref boxes geo supp ext
      (fun j hj => early i le_rfl _ (.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left hj _⟩))
      (fun c hc a lo up => early i le_rfl a (.inr (.inl ⟨c,hc,lo,up⟩)))
      (fun j hj => early i le_rfl _ (.inr (.inr (.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left hj _⟩))))
      (fun j hj => early i le_rfl _ (.inr (.inr (.inr (.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left hj _⟩)))))
      (fun j hj => early i le_rfl _ (.inr (.inr (.inr (.inr ⟨Nat.le_add_right ..,Nat.add_lt_add_left hj _⟩)))))
      self countFit fits
  exact now.congr_sources (t := t) fun a ha => preserve m cells (i := i+1) hi a (fun k hk hc => later k hk hc a ha)

end Supplement.Batch
end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI
end
