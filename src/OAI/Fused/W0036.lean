-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0019
import OAI.Computability.BorderVNP.CubePhysicalAlignedClaims
import OAI.Fused.W0008
import OAI.Fused.B0325
import OAI.Computability.BorderVNP.CubePhysicalAlignedTally
import OAI.Fused.B0345
import OAI.Fused.B0355x0
import OAI.Fused.W0016
import OAI.Fused.B0312
import OAI.Fused.B0369x1
import OAI.Fused.B0355x1
import OAI.Fused.B0365

-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyAllocatedSuffix
section
/-! # Complete materializer input after appending the owned cube vertices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyAllocation DiagonalTallyRAM DiagonalTallyMaterialize

open private reads_ofFn from OAI.Fused.W0011

variable {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}

/-- The allocated descriptor count pays exactly one per cell gadget and weighted copy. -/
theorem cellOperand_count_exact {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) :
    (cellOperands cs q).length=cs.length*l.gadgets+teamWeighted cs := by
  have end_ := (cells_fold_fields cs q).2.2
  rw [cellEnd_fold,cellEnd] at end_
  omega

theorem ReportAllocation.cellCount (h : ReportAllocation pre post banks l cs q) :
    (cellOperands cs q).length ≤ post.bound.cells*post.bound.gadgets+post.bound.uses := by
  have len : cs.length ≤ post.bound.cells := h.postCells ▸ h.owned_le
  rw [cellOperand_count_exact,h.gadgets]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ len) h.uses

/-- Every five-word descriptor of an owned vertex and every pointer it reaches lies
above the frame's tally pointers, including the slot-82 pointer to literal one. -/
theorem packet_reads_high (f : DiagonalTallyCubeSuffix.Frame)
    (dir trueAddr : ℕ) (ids : Fin f.count → ℕ) (p : ℕ)
    (idLo : dir+45 ≤ f.ids) (zeroLo : dir+45 ≤ f.zeroAddr) (oneLo : dir+45 ≤ trueAddr)
    (rowLo : dir+45 ≤ p) {a : ℕ} (read : operandReads p (f.packetOperands dir trueAddr ids) a) : dir+45 ≤ a := by
  have single {i : Fin f.count} {p' : ℕ} (pp : dir+45 ≤ p')
      (r : operandReads p' [packetOperand f.parameters (f.ids+i.val) f.zeroAddr (dir+82) trueAddr (ids i)] a) :
      dir+45 ≤ a := by
    simp only [operandReads,packetOperand,List.length_cons,List.length_nil,Nat.zero_add,List.mem_singleton,
      exists_eq_left,or_false] at r
    omega
  obtain ⟨i,r⟩ := reads_ofFn p a _ read
  exact single (by omega) r

/-- Read back the cell descriptors and the actual selected vertex IDs in the memory
returned by the native suffix program. Its terminal count fits the fixed alignment
reservation, and none of its source words is a frame pointer rewritten by allocation. -/
theorem ReportAllocation.fullSource {w : ℕ} (h : ReportAllocation pre post banks l cs q)
    (m mt : Memory w) (trueAddr : ℕ) {count : ℕ} (ids : Fin count → ℕ) (vertices : count ≤ post.bound.vertices)
    (zeroLo : banks.bankStart+banks.cells*banks.stride ≤ l.zeroAddr) (zeroHi : l.zeroAddr<pre.start)
    (oneLo : banks.bankStart ≤ trueAddr) (oneHi : trueAddr<pre.start)
    (old : DiagonalTallyMaterialize.supplied m (cellEnd cs q) q.descriptors (cellOperands cs q))
    (literalPtr : (m (l.frame+82)).val=trueAddr) (zeroValue : (m l.zeroAddr).val=0)
    (trueValue : (m trueAddr).val=1) (selected : ∀ i : Fin count,(m (post.ids+i.val)).val=ids i)
    (coordFit : ∀ i, l.parameters+ids i<2^w) (wpos : 0<w)
    (image : readings mt=(post.suffixFrame (cellOperands cs q).length count l.zeroAddr l.parameters).image
      l.frame (readings m)) :
    let cells := cellOperands cs q
    let f := post.suffixFrame cells.length count l.zeroAddr l.parameters
    let os := cells++f.packetOperands l.frame trueAddr ids
    DiagonalTallyMaterialize.supplied mt post.fresh post.descriptors os ∧
      (mt (l.frame+35)).val=os.length ∧ os.length ≤ post.bound.operands ∧
      ∀ a, operandReads post.descriptors os a → outsidePointers l.frame a ∧ a≠l.frame+34 := by
  intro cells f os
  have row : q.descriptors=post.descriptors := h.initial ▸ rfl
  have start : f.start=cellEnd cs q := by simp [f,cells,DiagonalTallyCubeSuffix.Frame.start,AfterTasks.suffixFrame,cellEnd,row]
  have old' : DiagonalTallyMaterialize.supplied m f.start f.descriptors cells := by
    rw [start]
    change DiagonalTallyMaterialize.supplied m (cellEnd cs q) post.descriptors (cellOperands cs q)
    rwa [← row]
  have bef := h.frameBefore
  have ext := h.bankBefore
  have limit : pre.start ≤ pre.limit := by rw [pre.footprint]; omega
  have middle := h.preBefore
  have dst : post.start ≤ f.ids := by
    simp only [f,AfterTasks.suffixFrame,AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]; omega
  have ⟨space,sep⟩ := post.suffix_room h.cellCount vertices l.zeroAddr l.parameters
  change f.start+5*count<post.fresh at space
  change f.ids+count<f.start at sep
  have noRead {a : ℕ} (read : operandReads f.descriptors cells a) : banks.bankStart ≤ a :=
    (h.read_extent zeroLo zeroHi (by simpa [f,AfterTasks.suffixFrame,row] using read)).1
  obtain ⟨source,countRead⟩ := f.supplied_after_append m mt l.frame post.fresh trueAddr cells ids image rfl old'
    (fun _ read => by have := noRead read; omega) (by omega) (by omega) sep.le
    (by change l.zeroAddr<f.start; omega) (by omega) (by change l.zeroAddr≠l.frame+35; omega) (by omega)
    literalPtr zeroValue trueValue selected space.le coordFit wpos
  refine ⟨source,?_,?_,?_⟩
  · simpa only [os,List.length_append] using countRead
  · simp only [os,DiagonalTallyCubeSuffix.Frame.packetOperands,List.length_append,List.length_ofFn]
    exact Nat.add_le_add h.cellCount vertices
  · intro a read
    rw [reads_append] at read
    have high : l.frame+45 ≤ a := by
      rcases read with first|packet
      · have := noRead first
        omega
      · apply packet_reads_high f l.frame trueAddr ids (post.descriptors+5*cells.length) (by omega)
          (by change l.frame+45 ≤ l.zeroAddr; omega) (by omega) _ packet
        change l.frame+45 ≤ f.start
        omega
    simp only [outsidePointers]
    omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallySelectedOperands
section
/-! # Native selection and materialization of all cell and cube operands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyAllocation DiagonalTallyMaterialize
open DiagonalTallyPacketEmit DiagonalTallyRAM

/-- Exact bound for the consecutive finite cube lookup and the five-word suffix writer. -/
def selectedOperandsTicks (count width : ℕ) :=
  DiagonalTallyPacketEmit.setup.slots+DiagonalTallyPacket.setup.slots+4+
    count*(2*(descStep.slots+1)+11)+(count*width)*(refStep.slots+1+8)+
    (DiagonalTallyCubeSuffix.setup.slots+count*(DiagonalTallyCubeSuffix.step.slots+1)+1+
      (writeFrame 15 62 63 35).slots)

/-- From the real packet bits and owned-vertex triples, execute both consecutive native
programs. The source supplied to the allocator now contains the IDs of those very
selected cube table entries. All previously routed common fields below the fresh
lookup area survive except the designated runtime count. -/
theorem ReportAllocation.selectedOperands {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    (a : ReportAllocation pre post banks l cs q) {w n b h K s count : ℕ} (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (bank : Bank w) (m : Memory w) (visits : Fin count → Visit n b h K s)
    (id : TableEntry n b h K s → ℕ) (D triples recipes trueAddr table : ℕ)
    (fp : (pub 0).val=l.frame) (vertices : count ≤ post.bound.vertices)
    (digits : argumentWidth n b h K s ≤ post.bound.cubeWidth)
    (zeroLo : banks.bankStart+banks.cells*banks.stride ≤ l.zeroAddr) (zeroHi : l.zeroAddr<pre.start)
    (oneLo : banks.bankStart ≤ trueAddr) (oneHi : trueAddr<pre.start)
    (old : DiagonalTallyMaterialize.supplied m (cellEnd cs q) q.descriptors (cellOperands cs q))
    (frameRoom : l.frame+101<post.start) (room : post.fresh<2^w)
    (h47 : (m (l.frame+47)).val=table) (tableFit : table+2^argumentWidth n b h K s ≤ post.start)
    (tableRead : ∀ k<2^argumentWidth n b h K s,(m (table+k)).val=idTable (selectorOrder n K h) (vertexOrder _) id k)
    (z : (m l.zeroAddr).val=0) (o : (m trueAddr).val=1)
    (banksAt : ∀ i,VertexAt m (visits i).base (visits i).selector (visits i).vertex (visits i).ends (visits i).supply)
    (sourceLo : ∀ i,∀ r∈recipe (visits i).selector (visits i).vertex b s,
      r.address (visits i).base l.zeroAddr trueAddr<post.start)
    (wordFit : ∀ i,l.parameters+id ((visits i).entry D)<2^w) :
    let packet := {(post.packetFrame count triples recipes l.zeroAddr trueAddr (Fintype.card (Vertex (n+1))))
      with width := argumentWidth n b h K s}
    let cells := cellOperands cs q
    let suffix := post.suffixFrame cells.length count l.zeroAddr l.parameters
    let os := cells++suffix.packetOperands l.frame trueAddr (fun i => id ((visits i).entry D))
    packet.resident (readings pub) (readings m) → packet.Fits (readings m) w l.frame →
    packet.recipeAt (readings m) n b h K s →
    (∀ i, (visits i).tripleAt (readings m) (triples+3*i.val)) →
    suffix.resident l.frame (readings m) →
    ∃ es t mt, Runs pub mac (.seq producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands) bank m es t mt ∧
      traceCost es ≤ selectedOperandsTicks count (argumentWidth n b h K s) ∧
      (∀ e∈es,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      DiagonalTallyMaterialize.supplied mt post.fresh post.descriptors os ∧
      (mt (l.frame+35)).val=os.length ∧ os.length ≤ post.bound.operands ∧
      (∀ k,operandReads post.descriptors os k → outsidePointers l.frame k ∧ k≠l.frame+34) ∧
      ∀ k, k<post.start → k≠l.frame+35 → mt k=m k := by
  intro packet cells suffix os packetAt packetRoom recipeAt triplesAt suffixAt
  have ⟨_,gap,ids,packed,refs,desc⟩ := post.lookup_separated vertices
  have refRoom : post.lookupRefs+count*argumentWidth n b h K s ≤ post.ids :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left count digits) _).trans gap
  have lower : post.start ≤ post.ids := by simp only [AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]; omega
  have hw : 0<w := by
    by_contra! bad
    have eq : w=0 := by omega
    rw [eq,pow_zero] at room
    omega
  obtain ⟨first,u,mu,run₁,cost₁,selected,keep,tr₁⟩ := producePacketIDs_runs_separated pub mac bank m packet visits id
    table post.ids D packetAt (fp ▸ packetRoom) recipeAt triplesAt banksAt z o sourceLo (fp ▸ h47)
    (fp ▸ suffixAt.2.2.2.1) tableRead tableFit refRoom (by change post.ids+count<2^w; omega)
  have word (k : ℕ) (low : k<post.start) : readings mu k=readings m k :=
    congrArg Fin.val (keep k (.inl low))
  have suffixAt' : suffix.resident (pub 0).val (readings mu) := by
    rw [fp]
    simp only [DiagonalTallyCubeSuffix.Frame.resident,word _ (show l.frame+35<post.start by omega),
      word _ (show l.frame+46<post.start by omega),word _ (show l.frame+44<post.start by omega),
      word _ (show l.frame+71<post.start by omega),word _ (show l.frame+81<post.start by omega),
      word _ (show l.frame+95<post.start by omega)]
    exact suffixAt
  obtain ⟨bound,idSpace⟩ := post.suffix_room a.cellCount vertices l.zeroAddr l.parameters
  obtain ⟨last,t,mt,run₂,cost₂,image,tr₂⟩ := DiagonalTallyCubeSuffix.appendCubeOperands_runs suffix pub mac u mu
    suffixAt' (by rw [fp]; omega) (bound.trans room) (by change post.ids+count<2^w; omega)
  rw [fp] at image
  have prefit : pre.start ≤ post.start := by have := a.preBefore; rw [pre.footprint] at this; omega
  have ptr : (mu (l.frame+82)).val=trueAddr := by
    change readings mu (l.frame+82)=_
    rw [word _ (by omega)]
    have he := packetAt.2.2.2.2.2.2.1
    change (m ((pub 0).val+82)).val=trueAddr at he
    exact fp ▸ he
  have z' : (mu l.zeroAddr).val=0 := (word _ (by omega)).trans z
  have o' : (mu trueAddr).val=1 := (word _ (by omega)).trans o
  have old' := a.supplied_after_lookup m mu count zeroLo zeroHi old vertices keep
  obtain ⟨valid,total,capacity,sep⟩ := a.fullSource mu mt trueAddr (fun i => id ((visits i).entry D)) vertices
    zeroLo zeroHi oneLo oneHi old' ptr z' o' selected wordFit hw image
  refine ⟨first++last,t,mt,run₁.seq run₂,?_,?_,valid,total,capacity,sep,?_⟩
  · rw [show traceCost (first++last)=traceCost first+traceCost last from VPVNP.RAMBuckets.cost_append ..]
    exact Nat.add_le_add cost₁ cost₂
  · intro e he
    exact (List.mem_append.mp he).elim (tr₁ e) (tr₂ e)
  · intro k low off
    apply Fin.ext
    change readings mt k=readings m k
    rw [image,suffix.image_before _ _ _ off,word k low]
    change k<post.descriptors+5*cells.length
    omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallySignedFinish
section
/-! # The linked signed evaluator's actual post-cell execution and subtotal check -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyAllocation DiagonalTallyMaterialize
open DiagonalTallyCellReports
open private seq_assoc from OAI.Fused.B0208

/-- The linked evaluator finishes the exact cube selection and operand program, then
runs the aligned subtotal calculation, with the same trace and final RAM state. -/
theorem signedFinish_split {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m es t mt} :
    Runs pub mac (Evaluator.finishExpansion Evaluator.signedOccurrences) s m es t mt ↔
      Runs pub mac (.seq (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
        alignedAllocateAndEvaluate) s m es t mt := by
  let sel := [DiagonalTallyPacketEmit.producePacketIDs,DiagonalTallyCubeSuffix.appendCubeOperands]
  let work := [alignTallies,allocateTallies,prepareTallies]
  have split {x mx ys y my} :
      Runs pub mac Evaluator.signedOccurrences x mx ys y my ↔
        Runs pub mac (.seq (.block sel) (.block work)) x mx ys y my :=
    Runs.block_append_iff (a:=sel) (b:=work) (by decide) (by decide)
  change Runs pub mac (.seq Evaluator.signedOccurrences complete) s m es t mt ↔
    Runs pub mac (.seq (.block sel) alignedAllocateAndEvaluate) s m es t mt
  conv_lhs => rw [Runs.seq_iff]; simp only [split,← Runs.seq_iff]
  rw [← seq_assoc]
  simp only [Runs.seq_iff,alignedAllocateAndEvaluate_iff_finish,Evaluator.finishExpansion,work,Code.block]

/-- Length-only scalar seed prior to the lookup and suffix program. Their native
frame-35 update supplies the remaining realized count. -/
structure SelectedSeed {w : ℕ} (post : AfterTasks) (pub : Arg → Word w) (m : Memory w)
    (raw dim teams team width : ℕ) : Prop where
  /-- Physical dimension and static local-bank endpoint. -/
  dimensions : (m ((pub 0).val+33)).val=dim ∧ (m ((pub 0).val+34)).val=post.localBase
  /-- The common raw fields and native team word. -/
  common : (m ((pub 0).val+36)).val=raw ∧ (m ((pub 0).val+38)).val=teams ∧
    (m ((pub 0).val+39)).val=team ∧ (m ((pub 0).val+40)).val=width
  /-- Physical descriptor pointer and the uniform machine word width. -/
  words : (m ((pub 0).val+44)).val=post.descriptors ∧ (m ((pub 0).val+101)).val=w

/-- Build the actual allocator inputs at the end of selected cube ID generation and
operand writing, with every common bit retained from the physically supplied old
tape and every fresh-bank inequality derived from the fixed reservation. -/
theorem SelectedSeed.alignedInput {w : ℕ} (post : AfterTasks) (pub : Arg → Word w) (m mt : Memory w)
    (raw dim teams team width : ℕ) (os : List Operand) (xs : List (List Bool))
    (seed : SelectedSeed post pub m raw dim teams team width)
    (preserved : ∀ k,k<post.start → k≠(pub 0).val+35 → mt k=m k)
    (frame : (pub 0).val+101<post.start) (rawLo : (pub 0).val+45 ≤ raw)
    (rawHi : raw+(teams*dim)*width ≤ post.start)
    (room : post.localBase+dim+teams*dim+dim+dim+1+dim*w<2^w)
    (validTeam : team<teams) (fitTeams : teams<2^w) (widthFit : width ≤ w) (wpos : 0<w)
    (operands : supplied mt post.fresh post.descriptors os) (count : (mt ((pub 0).val+35)).val=os.length)
    (capacity : os.length ≤ post.bound.operands)
    (separated : ∀ k, operandReads post.descriptors os k → outsidePointers (pub 0).val k ∧ k≠(pub 0).val+34)
    (coords : ∀ o∈os,o.pair.1<dim)
    (sums : ∀ c<dim,(post.arenaFor os.length raw dim teams team width).localRow os c<2^w)
    (rawData : DiagonalTallyBits.WordsAt m raw xs) (length : xs.length=teams*dim) (sizes : ∀ b∈xs,b.length=width) :
    AlignedAllocationInput (post.arenaFor os.length raw dim teams team width) pub mt os xs post.descriptors := by
  have read (i : ℕ) (lo : i ≤ 101) (ne : i≠35) : mt ((pub 0).val+i)=m ((pub 0).val+i) :=
    preserved _ (by omega) (by omega)
  have before : post.start ≤ post.fresh := by
    rw [post.footprint]; omega
  have localBefore : post.fresh ≤ post.localBase := Nat.le_add_right ..
  have fit := post.arena_fits (frame:=(pub 0).val) (raw:=raw) (dim:=dim) (teams:=teams) (team:=team) (width:=width) (w:=w) capacity (by omega) (by omega) room validTeam fitTeams widthFit wpos
  refine ⟨post.aligned_seed pub mt raw dim teams team width os.length capacity ?_ ?_ count ?_ ?_ ?_ ?_ ?_ ?_,
    fit,by omega,supplied_mono _ (post.arena_lower capacity raw dim teams team width) _ _ operands,
    separated,?_,rfl,coords,sums,?_,length,sizes⟩
  · rw [read 33 (by decide) (by decide)]; exact seed.dimensions.1
  · rw [read 34 (by decide) (by decide)]; exact seed.dimensions.2
  · rw [read 36 (by decide) (by decide)]; exact seed.common.1
  · rw [read 38 (by decide) (by decide)]; exact seed.common.2.1
  · rw [read 39 (by decide) (by decide)]; exact seed.common.2.2.1
  · rw [read 40 (by decide) (by decide)]; exact seed.common.2.2.2
  · rw [read 44 (by decide) (by decide)]; exact seed.words.1
  · rw [read 101 (by decide) (by decide)]; exact seed.words.2
  · intro k lo _
    change raw ≤ k at lo
    unfold outsidePointers
    omega
  · apply DiagonalTallyBits.words_congr _ _ raw width _ rawData sizes
    intro k lo hi
    rw [length] at hi
    exact preserved k (by omega) (by omega)

/-- Every accepting linked native suffix verifies the actual row, even if the
common-claim tape was chosen arbitrarily. The initial selected-operand run is
unique on its original physical memory and contains no private guesses. -/
theorem signedFinish_sound {w : ℕ} (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s u : Bank w) (m mu : Memory w) (earlier : List (TeamRAM.Event w)) (os : List Operand) (xs : List (List Bool))
    (p : ℕ) (prepared : Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      s m earlier u mu) (input : AlignedAllocationInput a pub mu os xs p)
    {es t mt} (run : Runs pub mac (Evaluator.finishExpansion Evaluator.signedOccurrences) s m es t mt) :
    ∀ c<a.dim,word w (a.localRow os c)=claimWord a.frame xs a.team c := by
  obtain ⟨v,mv,_,_,_,ids,tail⟩ := Runs.seq_iff.mp (signedFinish_split.mp run)
  obtain ⟨_,rfl,rfl⟩ := ids.unique_of_deterministic (by decide) prepared
  exact alignedAllocateAndEvaluate_sound a pub mac _ _ os xs p input tail

/-- Conversely, the true broadcast produces every bit of the summed natural row at
the fixed physical query location in the evaluator's linked program. -/
theorem signedFinish_runs {w : ℕ} (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s u : Bank w) (m mu : Memory w) (earlier : List (TeamRAM.Event w)) (os : List Operand) (p budget : ℕ)
    (rows : Fin a.teams → Fin a.dim → ℕ)
    (prepared : Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      s m earlier u mu) (cost : traceCost earlier ≤ budget) (input : AlignedAllocationInput a pub mu os (broadcast a.width rows) p)
    (localCounts : ∀ c, a.localRow os c.val=rows ⟨a.team,input.fit.team⟩ c)
    (rowFit : ∀ i c,rows i c<2^a.width) (sumFit : ∀ c, ∑ i, rows i c<2^w) :
    ∃ es t mt,Runs pub mac (Evaluator.finishExpansion Evaluator.signedOccurrences) s m es t mt ∧
      traceCost es ≤ budget+(alignTallies.slots+allocateTallies.slots+a.work w os) ∧
      (∀ e∈es,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      ∀ c : Fin a.dim,∀ j<w,mt ((a.bitFrame w).dst+(c.val*w+j))=word w (((∑ i,rows i c).testBit j).toNat) := by
  obtain ⟨last,t,mt,run,clock,_,output⟩ := alignedAllocateAndEvaluate_natural_runs a pub mac u mu os p rows
    input.seed input.fit input.frameFit input.operands input.operandsDisjoint input.broadcastDisjoint input.count input.coords
    input.raw localCounts rowFit sumFit
  have full := signedFinish_split.mpr (prepared.seq run)
  refine ⟨_,t,mt,full,?_,ordinary_run (by decide) full,output⟩
  rw [show traceCost (earlier++last)=traceCost earlier+traceCost last from VPVNP.RAMBuckets.cost_append ..]
  exact Nat.add_le_add cost clock

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedReaderKeepFinish
section
/-! # Reader fields survive the full aligned native subtotal calculation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyMaterialize
open private total_outside scatter_outside from OAI.Fused.B0265
open private serializeSetup_runs from OAI.Fused.B0265
open private Arena.prepare_runs from OAI.Fused.B0282x1b

variable {w : ℕ}

private theorem serialize_before (dst : ℕ) (bits : ℕ → Bool) (m : Memory w) (i n x : ℕ) (low : x<dst) :
    DiagonalTallyUnpack.writeSlice dst bits m i n x=m x := by
  induction n generalizing m i with
  | zero => rfl
  | succ n ih => rw [DiagonalTallyUnpack.writeSlice,ih,Function.update_of_ne (by omega)]

/-- Materialization and all four tally passes preserve the whole lower region
of the genuine dynamic tally allocation, even on an arbitrary accepting claim. -/
theorem evaluateTallies_before_fresh (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (xs : List (List Bool)) (p : ℕ)
    (h : a.Source pub m os xs p) {es t mt} (run : Runs pub mac evaluateTallies s m es t mt) {x : ℕ}
    (low : x<a.fresh) : mt x=m x := by
  obtain ⟨u,mu,_,_,_,prepared,comp⟩ := Runs.seq_iff.mp run
  obtain ⟨_,v,prep,_⟩ := Arena.prepare_runs a pub mac s m os xs p h
  obtain ⟨_,rfl,rfl⟩ := prepared.unique_of_deterministic (by decide) prep
  let initial := a.initialized m os
  let g := a.bitFrame w
  let rs := os.map Operand.pair
  have hi := a.input pub m os xs p h.fits h.directory h.operands h.count h.coords h.sums h.raw h.number h.lengths
  have matched := complete_sound pub mac u initial a.frame rs xs hi comp
  obtain ⟨_,v,st,_,_⟩ := stage_runs pub mac u initial a.frame rs xs hi matched
  obtain ⟨v',mv,_,_,_,first,rest⟩ := Runs.seq_iff.mp comp
  obtain ⟨_,rfl,rfl⟩ := first.unique_of_deterministic (by decide) st
  let bank := resultBank a.frame rs xs initial
  have dir := a.finalFrame pub m os xs h.fits h.bitsDirectory hi
  have span := h.fits.dir
  have bound : (pub 0).val+43 < 2^w := by
    have z : a.fresh+2*a.count<2^w := h.fits.frameFit.2.2.1
    omega
  obtain ⟨_,q,load,_,hl,zero⟩ := serializeSetup_runs pub mac v' bank g a.dim dir h.fits.bitFit bound
  obtain ⟨_,z,unpacked,_,_,_⟩ := DiagonalTallyUnpack.unpack_runs pub mac g q bank 0 g.total h.fits.bitFit hl zero (Nat.zero_add _)
  obtain ⟨_,_,hm⟩ := rest.unique_of_deterministic (by decide) (load.seq unpacked)
  rw [hm,serialize_before]
  · change resultBank a.frame rs xs initial x = m x
    have l : x < a.frame.localBase := by change x < a.fresh+2*a.count; omega
    have c : x < a.frame.claims := by change x < a.fresh+2*a.count+a.dim; omega
    have t : x < a.frame.totals := by change x < a.fresh+2*a.count+a.dim+a.teams*a.dim+a.dim; omega
    rw [resultBank,total_outside _ _ _ _ _ _ (Or.inl (by simpa only [Nat.add_zero] using t)),
      DiagonalTallyBits.outputMemory_outside _ _ _ _ (Or.inl c),
      scatter_outside initial a.frame.localBase a.frame.dim x rs hi.coords (Or.inl l)]
    exact a.initialized_before m os x low
  · change x < a.fresh+2*a.count+a.dim+a.teams*a.dim+a.dim+a.dim+1; omega

/-- The dynamic aligner and allocator touch only their dedicated directory
words before the tally arena. The complete accepting suffix keeps every
other earlier word. -/
theorem aligned_before_fresh (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (xs : List (List Bool)) (p : ℕ)
    (h : AlignedAllocationInput a pub m os xs p) {es t mt} (run : Runs pub mac alignedAllocateAndEvaluate s m es t mt)
    {x : ℕ} (low : x<a.fresh) (away : outsidePointers (pub 0).val x) (ptr : x ≠ (pub 0).val+34) :
    mt x=m x := by
  obtain ⟨v,mv,_,_,_,align,tail⟩ := Runs.seq_iff.mp run
  obtain ⟨_,u,mu,first,_,image,_⟩ := alignTallies_runs pub mac s m _ _ h.seed.2.1 h.seed.2.2.1
    (by have := h.frameFit; omega) (Nat.le_add_left _ _)
  obtain ⟨_,rfl,rfl⟩ := align.unique_of_deterministic (by decide) first
  change readings mv=Function.update (readings m) ((pub 0).val+34) (a.fresh+2*a.count-2*a.count) at image
  rw [Nat.add_sub_cancel] at image
  have src := h.after_align image
  obtain ⟨q,mq,_,_,_,alloc,rest⟩ := Runs.seq_iff.mp tail
  obtain ⟨_,_,_,install,_,mem,dir,out,op⟩ := allocateTallies_runs a pub mac v mv p src.seed src.fit src.frameFit
  obtain ⟨_,rfl,rfl⟩ := alloc.unique_of_deterministic (by decide) install
  have data := a.source_after_allocation pub mv mq os xs p src.fit mem dir out op src.operands src.operandsDisjoint
    src.broadcastDisjoint src.count src.coords src.sums src.raw src.number src.lengths
  rw [evaluateTallies_before_fresh a pub mac q mq os xs p data rest low]
  apply Fin.ext
  change readings mq x = readings m x
  rw [mem,a.installed_outside _ _ _ _ away,image,Function.update_of_ne ptr]

/-- The selected-ID producer preserves all earlier words except its dynamic count.
Combined with aligned allocation and serialization, the actual signed suffix
preserves each of the four reader regions. -/
theorem signedFinish_readerKept (A : TeamContraction.ProcessorSlots.StartupArena)
    (entries pins : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (a : Arena) (s u : Bank w) (boot pinMem m mu : Memory w) (earlier : List (TeamRAM.Event w))
    (os : List Operand) (xs : List (List Bool)) (p cut : ℕ)
    (first : Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      s m earlier u mu) (selected : ∀ x < cut, x ≠ (pub 0).val+35 → mu x=m x)
    (input : AlignedAllocationInput a pub mu os xs p) {es t mt}
    (run : Runs pub mac (Evaluator.finishExpansion Evaluator.signedOccurrences) s m es t mt)
    (frame : (pub 0).val=A.frame) (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (safe : A.next ≤ cut ∧ A.next ≤ a.fresh) (before : ReaderKept A entries pins boot pinMem m) :
    ReaderKept A entries pins boot pinMem mt := by
  obtain ⟨q,mq,_,_,_,r,tail⟩ := Runs.seq_iff.mp (signedFinish_split.mp run)
  obtain ⟨_,rfl,rfl⟩ := r.unique_of_deterministic (by decide) first
  apply before.advance
  intro x hx
  have lo := hx.below packet index
  have ne (k : ℕ) (hk : k < 112) (other : k ∉ readerControls) : x ≠ (pub 0).val+k :=
    frame ▸ hx.ne_field hk other
  exact (aligned_before_fresh a pub mac q mq os xs p input tail (lo.trans_le safe.2)
    ⟨ne 32 (by decide) (by decide),ne 37 (by decide) (by decide),ne 41 (by decide) (by decide),
     ne 42 (by decide) (by decide),ne 43 (by decide) (by decide)⟩ (ne 34 (by decide) (by decide))).trans
    (selected _ (lo.trans_le safe.1) (ne 35 (by decide) (by decide)))

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalSignedFinish
section
/-! # Physical path exponents and scalar multiplicities in the linked signed evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyRAM DiagonalTallyAllocation
open DiagonalTallyMaterialize DiagonalTallyCellReports RoutingISA DiagonalResidueRAM
open scoped BigOperators Classical

variable {l : ReportLayout} {n d blocks b h K s D B T w : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell] {N : Network D P bits} {cell : N.Site → Cell}
variable (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (tags : N.Tables (Entry (Fin l.parameters) (Fin l.gadgets))) (x : Ports bits)
    (pos : Packet n d blocks → TableEntry n b h K s → Fin l.gadgets)
    (words : PowerWords (Fin T) (Fin l.parameters) (Fin l.gadgets) B N tags)
    (label : Cell → Label (n+1) d) (team : Fin d → Fin T) (a : Path N cell n d blocks b h K s) (t : Fin T)
    (o : Orders tags words label team a t)
    (uses : PowerSlot (Fin T) (Fin l.parameters) B → UseRead)
    (cells : ∀ c : Cell, CellRead {v : N.Site // cell v = c} l.gadgets)
    (packets : Packet n d blocks × Vertex (n+1) → PacketRead)
    (reports : Cell → ReportCell l)

include packets in
/-- Starting with the real selected-ID and descriptor scan, the full post-cell stage
of the linked native evaluator writes the precise parameter powers and gadget counts
of this same path. Repeated selected IDs and zero-valued scalar positions contribute
their full multiplicity. The serialized output address is length-only. -/
theorem signedFinish_physical (post : AfterTasks) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (state bank : Bank w) (mem selected : Memory w) (es : List (TeamRAM.Event w))
    (q : ReportCursor) (raw width trueAddr budget : ℕ)
    (prepared : Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      state mem es bank selected) (clock : traceCost es ≤ budget)
    (seed : SelectedSeed post pub mem raw (l.parameters+l.gadgets) T t.val width)
    (kept : ∀ k,k<post.start → k≠(pub 0).val+35 → selected k=mem k)
    (frame : (pub 0).val+101<post.start) (rawLo : (pub 0).val+45 ≤ raw)
    (rawHi : raw+(T*(l.parameters+l.gadgets))*width ≤ post.start)
    (room : post.localBase+(l.parameters+l.gadgets)+T*(l.parameters+l.gadgets)+
      (l.parameters+l.gadgets)+(l.parameters+l.gadgets)+1+(l.parameters+l.gadgets)*w<2^w)
    (teamsFit : T<2^w) (widthFit : width ≤ w) (wpos : 0<w)
    (useBit : ∀ i, (uses i).bit=words.localUse (pathEdges slot a) (fun _ p => x p.val) i.1 i.2.1 i.2.2)
    (siteID : ∀ c (v : {v : N.Site // cell v=c}) g, (((cells c).observed v).filterMap Prod.snd).count g.val=
      (counters (tags v.val (pathEdges slot a v.val) (fun p => x p.val))).2 g)
    (source : UseOccurrence (teamReports tags words label team a t o reports) ≃
      {i // routedPowerOwner tags words label team a i=t})
    (align : ∀ u, let i := (source u).val
      occurrencePair (teamReports tags words label team a t o reports) u =
        (i.2.1.val,if (uses i).bit then 2^i.2.2.val else 0))
    (fields : ∀ c,(cells c).directory.reportedCounts =
      countFields ((reports c).privateWires+(reports c).supplied) l.gadgets l.countWidth)
    (digits : ∀ c g j,(reports c).counts g j=
      (cells c).bank ((reports c).privateWires+(reports c).supplied+g.val*l.countWidth+j.val)) :
    let cs := teamReports tags words label team a t o reports
    let earlier := cellOperands cs q
    let f := post.suffixFrame earlier.length o.nVertex l.zeroAddr l.parameters
    let ids := fun i => (pathPacketID pos a (o.vertices i).val).val
    let os := earlier++f.packetOperands (pub 0).val trueAddr ids
    let ar := post.arenaFor os.length raw (l.parameters+l.gadgets) T t.val width
    let rows := physicalRow slot tags x pos words label team a
    supplied selected post.fresh post.descriptors os → (selected ((pub 0).val+35)).val=os.length →
    os.length ≤ post.bound.operands →
    (∀ k,operandReads post.descriptors os k → outsidePointers (pub 0).val k ∧ k≠(pub 0).val+34) →
    DiagonalTallyBits.WordsAt mem raw (DiagonalTallyRAM.broadcast width rows) →
    (∀ i j,rows i j<2^width) → (∀ c, ∑ i,rows i c<2^w) →
    ∃ fs z mz, Runs pub mac (Evaluator.finishExpansion Evaluator.signedOccurrences) state mem fs z mz ∧
      traceCost fs ≤ budget+(alignTallies.slots+allocateTallies.slots+ar.work w os) ∧
      (∀ e∈fs,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      ∀ c : Fin (l.parameters+l.gadgets),∀ j<w,
        mz (post.localBase+(l.parameters+l.gadgets)+T*(l.parameters+l.gadgets)+
          (l.parameters+l.gadgets)+(l.parameters+l.gadgets)+1+(c.val*w+j)) =
        word w (((∑ i : Fin T,tallyRow (pathTally slot tags x pos words label team a) i c).testBit j).toNat) := by
  intro cs earlier f ids os ar rows suppliedRows count cap sep rawBits rowFit sumFit
  let item (i : Fin o.nVertex) := packetOperand l.parameters (post.ids+i.val) l.zeroAddr ((pub 0).val+82) trueAddr (ids i)
  have perm : (os.map Operand.pair).Perm ((operands tags pos words label team a t o uses cells packets).map Operand.pair) :=
    emittedPairs_perm tags pos words label team a t o uses cells packets reports q item source align fields digits
      (fun _ => packetOperand_pair ..)
  have correct (c : Fin (l.parameters+l.gadgets)) : ar.localRow os c.val=rows t c :=
    (increment_pair_perm perm ar.frame.localBase c.val).trans
      (increment_eq_row slot tags x pos words label team a t o uses cells packets ar.frame.localBase c useBit siteID)
  have coords (op : Operand) (hm : op∈os) : op.pair.1<l.parameters+l.gadgets := by
    obtain ⟨other,ho,eq⟩ := List.mem_map.mp (perm.mem_iff.mp (List.mem_map.mpr ⟨op,hm,rfl⟩))
    rw [←eq]
    exact operands_coordinates tags pos words label team a t o uses cells packets other ho
  have sums (c : ℕ) (hc : c<l.parameters+l.gadgets) : ar.localRow os c<2^w :=
    (correct ⟨c,hc⟩) ▸ (rowFit t ⟨c,hc⟩).trans_le (Nat.pow_le_pow_right (by decide) widthFit)
  have input := seed.alignedInput post pub mem selected raw _ T t.val width os _ kept frame rawLo rawHi room
    t.isLt teamsFit widthFit wpos suppliedRows count cap sep coords sums rawBits (by simp [DiagonalTallyRAM.broadcast])
    (by intro bs hb; obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hb; exact length_wordBits _)
  obtain ⟨fs,z,mz,run,cost,positive,data⟩ := signedFinish_runs ar pub mac state bank mem selected es os
    post.descriptors budget rows prepared clock input (fun c => correct c) rowFit sumFit
  refine ⟨fs,z,mz,run,cost,positive,fun c j hj => ?_⟩
  have actual := data c j hj
  have dst : (ar.bitFrame w).dst = post.localBase+(l.parameters+l.gadgets)+T*(l.parameters+l.gadgets)+
      (l.parameters+l.gadgets)+(l.parameters+l.gadgets)+1 := (post.fixed_outputs cap raw _ T t.val width w).2.2.2
  rw [dst] at actual
  exact actual.trans (congrArg (fun u : ℕ => word w (u.testBit j).toNat)
    (sum_physicalRow slot tags x pos words label team a c))

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalSignedClaim
section
/-! # Inverting an arbitrary common claim at the physical signed native tail -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyRAM DiagonalTallyAllocation
open DiagonalTallyMaterialize DiagonalTallyCellReports RoutingISA
open scoped BigOperators Classical

variable {n d blocks b h K s D B T H U w : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable {N : Network D P bits} {cell : N.Site → Cell}
variable (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (tags : N.Tables (Entry (Fin H) (Fin U)))
    (x : Ports bits) (pos : Packet n d blocks → TableEntry n b h K s → Fin U)
    (words : PowerWords (Fin T) (Fin H) (Fin U) B N tags)
    (label : Cell → Label (n+1) d) (team : Fin d → Fin T) (a : Path N cell n d blocks b h K s) (t : Fin T)
    (o : Orders tags words label team a t) (uses : PowerSlot (Fin T) (Fin H) B → UseRead)
    (cells : ∀ c : Cell, CellRead {v : N.Site // cell v=c} U)
    (packets : Packet n d blocks × Vertex (n+1) → PacketRead)

/-- On an arbitrary returning selected-operand prefix, the checked cell and packet
observations recover the actual local row of the physical path. The common tape can
still contain any claimed bits. This provides the concrete allocator inputs for the
all-team inversion of the common broadcast. -/
theorem signedClaim_source (post : AfterTasks) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (state bank : Bank w) (mem selected : Memory w) (es : List (TeamRAM.Event w))
    (raw width : ℕ) (os : List Operand) (xs : List (List Bool))
    (prepared : Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      state mem es bank selected)
    (seed : SelectedSeed post pub mem raw (H+U) T t.val width)
    (kept : ∀ k,k<post.start → k≠(pub 0).val+35 → selected k=mem k)
    (frame : (pub 0).val+101<post.start) (rawLo : (pub 0).val+45 ≤ raw) (rawHi : raw+T*(H+U)*width ≤ post.start)
    (room : post.localBase+(H+U)+T*(H+U)+(H+U)+(H+U)+1+(H+U)*w<2^w)
    (teamsFit : T<2^w) (widthFit : width ≤ w) (wpos : 0<w)
    (suppliedRows : supplied selected post.fresh post.descriptors os) (count : (selected ((pub 0).val+35)).val=os.length)
    (capacity : os.length ≤ post.bound.operands)
    (sep : ∀ k,operandReads post.descriptors os k → outsidePointers (pub 0).val k ∧ k≠(pub 0).val+34)
    (rawBits : DiagonalTallyBits.WordsAt mem raw xs) (size : xs.length=T*(H+U)) (widths : ∀ v∈xs,v.length=width)
    (perm : (os.map Operand.pair).Perm ((operands tags pos words label team a t o uses cells packets).map Operand.pair))
    (useBit : ∀ i,(uses i).bit=words.localUse (pathEdges slot a) (fun _ p => x p.val) i.1 i.2.1 i.2.2)
    (siteID : ∀ c (v : {v : N.Site // cell v=c}) g, (((cells c).observed v).filterMap Prod.snd).count g.val=
      (counters (tags v.val (pathEdges slot a v.val) (fun p => x p.val))).2 g)
    (bounded : ∀ j,physicalRow slot tags x pos words label team a t j<2^w)
    {fs u mu} (returned : Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      state mem fs u mu) :
    let ar := post.arenaFor os.length raw (H+U) T t.val width
    AlignedAllocationInput ar pub mu os xs post.descriptors ∧
      ∀ c : Fin (H+U), ar.localRow os c.val=physicalRow slot tags x pos words label team a t c := by
  intro ar
  obtain ⟨_,_,same⟩ := returned.unique_of_deterministic (by decide) prepared
  rw [same]
  have actual (c : Fin (H+U)) : ar.localRow os c.val=physicalRow slot tags x pos words label team a t c :=
    (increment_pair_perm perm ar.frame.localBase c.val).trans
      (increment_eq_row slot tags x pos words label team a t o uses cells packets ar.frame.localBase c useBit siteID)
  refine ⟨seed.alignedInput post pub mem selected raw (H+U) T t.val width os xs kept frame rawLo rawHi room t.isLt
    teamsFit widthFit wpos suppliedRows count capacity sep ?_ (fun c hc => (actual ⟨c,hc⟩) ▸ bounded ⟨c,hc⟩) rawBits size widths,actual⟩
  intro op hm
  obtain ⟨other,ho,eq⟩ := List.mem_map.mp (perm.mem_iff.mp (List.mem_map.mpr ⟨op,hm,rfl⟩))
  rw [←eq]
  exact operands_coordinates tags pos words label team a t o uses cells packets other ho

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyAllocatedTaskSource
section
/-! # Persistent report operands through the actual signed-task allocation and calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM DiagonalTallyAllocation DiagonalTallyCellReports DiagonalTallyMaterialize
open CellPacket.Supplement.Batch TypedTaskBuilder

/-- The actual zero and one literal addresses are the first two words after the last
host bank. Both precede every pre-task header, counter and supplement. -/
theorem Layout.literal_bounds (a : Layout) :
    a.cube.cellBank+a.cube.cells*a.cube.cellStride=a.cube.stop ∧ a.cube.stop+1<a.before.start := by
  refine ⟨rfl,?_⟩
  apply lt_of_lt_of_le _ a.constants_le_before
  simp only [CubeConstants.arenaEnd,CubeConstants.idBase]
  omega

/-- The three-word global calls and seven-word compact tasks begin above the merged
counters. The last burst window ends exactly at the post-task partition. -/
theorem Layout.task_bounds (a : Layout) (team frame offsets control : ℕ) :
    let task := a.tasks team frame offsets control
    a.before.merged ≤ task.calls ∧ a.before.merged ≤ task.tasks ∧
      task.bursts+task.burstStride*task.cells=a.after.start ∧ task.frame=frame := by
  have e : a.before.merged ≤ a.before.limit := by
    simp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four]; omega
  exact ⟨e,e.trans (Nat.le_add_right ..),rfl,rfl⟩

/-- The native producer's exclusive descriptor endpoint is the actual sorted stop
marker. Its four reserved triples start exactly twelve words earlier, and the
merged-count output is indexed by the same global cell as the true task row. -/
theorem produced_addresses {Site : Type} {w : ℕ} (rows : CellControlRows.Layout)
    (mem : ℕ → ℕ) (p : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (room : rows.toLayout.Room mem w) {i : ℕ} (hi : i < rows.before mem rows.cells)
    (span : ∀ c < rows.cells, mem (rows.sorted+rows.padded+(rows.stops+c))-mem (rows.sorted+rows.padded+c)-1 =
      3*((p c).parts.length+3)) :
    let c := globalCell rows.toLayout mem i
    let o := produced rows mem p geom extra i
    o.layout.merged=rows.merged+c ∧ o.layout.tail+12=rows.sorted+mem (rows.sorted+rows.padded+(rows.stops+c)) ∧
      o.layout.tail+12 < rows.sorted+rows.padded ∧ rows.sorted ≤ o.layout.tail := by
  intro c o
  have cn : c < rows.cells := (global_spec rows.toLayout mem hi).1
  have len := span c cn
  have atLeast : 1 ≤ (p c).parts.length := by simp [CellPacket.Placed.parts,CellSparse.Packet.Source.plan]
  have rank := (room.ranks c cn).2
  change mem (rows.sorted+rows.padded+(rows.stops+c)) < rows.padded at rank
  change rows.merged+c=rows.merged+c ∧
    rows.sorted+mem (rows.sorted+rows.padded+(rows.stops+c))-12+12=_ ∧
    rows.sorted+mem (rows.sorted+rows.padded+(rows.stops+c))-12+12<_ ∧
    rows.sorted ≤ rows.sorted+mem (rows.sorted+rows.padded+(rows.stops+c))-12
  omega

/-- The concrete producer's merged-count word and all twelve patched descriptor
words are outside the persistent cell operands. Frame 14 and 15 also survive both
prepasses, so the subsequent signed call run uses its real, bounded global directory. -/
theorem Layout.supplied_after_calls {w : ℕ} {Site : Type} (a : Layout) (team frame offsets control : ℕ)
    (banks : CellBanks.Layout) (rows : CellControlRows.Layout) (l : ReportLayout) (cs : List (ReportCell l)) (q : ReportCursor)
    (alloc : ReportAllocation a.before a.after banks l cs q) (taskLayout : rows.toLayout=a.tasks team frame offsets control)
    (reportFrame : l.frame=frame) (reportZero : l.zeroAddr=a.cube.stop)
    (bankStart : banks.bankStart=a.cube.cellBank) (bankCount : banks.cells=a.cube.cells)
    (bankStride : banks.stride=a.cube.cellStride) (merged : rows.merged=a.before.merged)
    (sortedLo : rows.frame+16 ≤ rows.sorted) (sortedHi : rows.sorted+rows.padded ≤ banks.bankStart)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (fp : (pub 0).val=rows.frame)
    (m m₁ : Memory w) (p : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (room : rows.toLayout.Room (readings m) w) (fields : rows.toLayout.Fields (readings m))
    (published : readings m₁=rows.toLayout.published (readings m))
    (span : ∀ c < rows.cells, readings m (rows.sorted+rows.padded+(rows.stops+c))-readings m (rows.sorted+rows.padded+c)-1 =
      3*((p c).parts.length+3))
    (old : supplied m (cellEnd cs q) q.descriptors (cellOperands cs q)) :
    let owned := produced rows (readings m) p geom extra
    let count := rows.before (readings m) rows.cells
    let patched := written m₁ (fun i => (owned i).cell) count
    let mt := TypedBatch.written patched (fun i => (owned i).typed) count
    rows.toLayout.Arenas (readings m) w (fun i => (owned i).typed) →
      ∀ {s es t mf}, Runs pub mac callOwnedCells s mt es t mf →
        supplied mf (cellEnd cs q) q.descriptors (cellOperands cs q) := by
  intro owned count patched mt ar s es t mf run
  have bounds := a.task_bounds team frame offsets control
  rw [←taskLayout] at bounds
  have frameEq : rows.frame=l.frame := bounds.2.2.2.trans reportFrame.symm
  have cellEq : rows.cells=a.cube.cells := by
    rw [taskLayout]
    rfl
  have below := a.literal_bounds
  have oldLo : banks.bankStart+banks.cells*banks.stride ≤ l.zeroAddr := by
    rw [reportZero,bankStart,bankCount,bankStride,below.1]
  have oldHi : l.zeroAddr<a.before.start := by rw [reportZero]; omega
  have head := alloc.frameBefore
  have bank := alloc.bankBefore
  have lower : a.before.start ≤ a.before.merged := by
    simp only [BeforeTasks.merged,BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths]; omega
  have mergedEnd : a.before.merged+a.before.bound.cells ≤ a.before.limit := by
    simp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four]; omega
  have post := alloc.preBefore
  have bankCells := alloc.bankCells
  have addresses (i : ℕ) (hi : i < count) := produced_addresses rows (readings m) p geom extra room hi span
  have fix (j : ℕ) (hj : j<16) : mt ((pub 0).val+j)=m₁ ((pub 0).val+j) := by
    let z := (pub 0).val+j
    have limit : z<rows.calls := by have h := room.outputs.1; change rows.frame+112 ≤ rows.calls at h; dsimp [z]; omega
    have scr : z<rows.scratch := by have h := ar.calls; change rows.calls+3*rows.cells ≤ rows.scratch at h; omega
    have hp : patched z=m₁ z := preserve m₁ _ (i:=0) (Nat.zero_le count) z (fun k _ hk => by
      obtain ⟨mrg,_,_,tail⟩ := addresses k hk
      change z≠(owned k).layout.merged ∧ (z<(owned k).layout.tail ∨ (owned k).layout.tail+12 ≤ z)
      change (owned k).layout.merged=rows.merged+_ at mrg
      change rows.sorted ≤ (owned k).layout.tail at tail
      rw [merged] at mrg
      dsimp only [z]
      omega)
    have ht : mt z=patched z := TypedBatch.preserve patched _ (i:=0) (Nat.zero_le count) z
      (fun k _ hk => TypedTaskBuilder.below rows.toLayout (readings m) ar hk scr (.inl limit))
    exact ht.trans hp
  have frameAfter : CellDispatch.Frame.ofMemory pub mt=CellDispatch.Frame.ofMemory pub m₁ := by
    simp only [CellDispatch.Frame.ofMemory,show mt (pub 0).val=m₁ (pub 0).val from fix 0 (by decide),
      fix 14 (by decide),fix 15 (by decide)]
  have actual := dispatch_frame rows.toLayout (readings m) pub m₁ fp fields room published
  have fr := room.frame
  have callRoom := room.calls
  refine alloc.supplied_after_calls pub mac m m₁ rows.toLayout owned oldLo oldHi old published ar
    bounds.1 bounds.2.1 bounds.2.2.1.le frameEq ?_ (by rw [fp]; omega) ?_ run
  · intro i hi
    obtain ⟨eqn,_,cap,_⟩ := addresses i hi
    have hc := (global_spec rows.toLayout (readings m) hi).1
    change globalCell rows.toLayout (readings m) i < rows.cells at hc
    change (owned i).layout.merged=rows.merged+globalCell rows.toLayout (readings m) i at eqn
    rw [merged] at eqn
    exact ⟨by omega,by omega,cap.le.trans sortedHi⟩
  · change (CellDispatch.Frame.ofMemory pub mt).base+3*(CellDispatch.Frame.ofMemory pub mt).count ≤ 2^w
    rw [frameAfter,actual]
    exact callRoom.le

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeSupplementWords
section
/-! # The delivered host and report bits through the typed producer and descriptor patches -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM CellPacket.Supplement.Batch TypedTaskBuilder

/-- Each raw word of the live host-bank interval, including its already written report
tail, survives both the seven-word task producer and the native supplemental patch loop.
The reserved descriptor positions lie below the host bank and the merged counters,
compact task table and call directory lie above it. -/
theorem supplement_cell_word {w : ℕ} {Site : Type} (rows : CellControlRows.Layout)
    (old next : Memory w) (placed : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ)
    (extra : ℕ → List CellSparse.Record) (room : rows.toLayout.Room (readings old) w)
    (image : readings next=rows.toLayout.published (readings old))
    (span : ∀ c < rows.cells, readings old (rows.sorted+rows.padded+(rows.stops+c))-readings old (rows.sorted+rows.padded+c)-1 =
      3*((placed c).parts.length+3))
    (bank stop : ℕ) (lo : rows.sorted+rows.padded ≤ bank ∧ rows.frame+91 ≤ bank)
    (hi : stop ≤ rows.merged ∧ stop ≤ rows.tasks ∧ stop ≤ rows.calls)
    {addr : ℕ} (mem : bank ≤ addr ∧ addr < stop) :
    let owned := produced rows (readings old) placed geom extra
    let count := rows.before (readings old) rows.cells
    written next (fun i => (owned i).cell) count addr = old addr := by
  intro owned count
  apply (preserve next _ (i:=0) (Nat.zero_le count) addr ?_).trans
  · apply Fin.ext
    change readings next addr = readings old addr
    rw [image,task_published_outside]
    change ¬((rows.tasks ≤ addr ∧ addr < _) ∨ (∃ c < rows.cells,addr=rows.calls+3*c) ∨ addr=rows.frame+90)
    rintro (⟨_,_⟩|⟨c,_,_⟩|_) <;> omega
  · intro i _ ix
    obtain ⟨merged,_,tail,_⟩ := produced_addresses rows (readings old) placed geom extra room ix span
    change (owned i).layout.merged=rows.merged+_ at merged
    change (owned i).layout.tail+12 < rows.sorted+rows.padded at tail
    change addr ≠ (owned i).layout.merged ∧ (_ ∨ (owned i).layout.tail+12 ≤ addr)
    exact ⟨by omega,Or.inr (by omega)⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockMergeRanges
section
/-! # Source protection for the native supplemental patches

Each compact task rewrites the final four descriptor triples of its own sorted
section and one merged count indexed by its global cell. The earlier public
words, opaque private boxes, report output, and seven-word task table occupy
separate ranges of the signed allocation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellPacket CellSparse CellSparse.Packet CellPacket.Supplement CellPacket.Supplement.Batch
open DiagonalTallyAllocation TypedTaskBuilder

/-- The addresses reserved by the pre-task arena for the supplemental records,
counters and four-word rows used by the descriptor patcher. -/
structure MergeArena (l : CellControlRows.Layout) : Prop where
  sorted : l.sorted+l.padded ≤ l.supplemental
  supplement : l.supplemental+l.stride*l.cells ≤ l.counters
  counters : l.counters+2*l.cells ≤ l.merged
  four : l.merged+l.cells ≤ l.four
  tasks : l.merged+l.cells ≤ l.tasks

/-- The allocated pre-task partition supplies these bounds even when an
owned cell uses its entire supplemental stride. -/
theorem MergeArena.of_before (l : CellControlRows.Layout) (pre : BeforeTasks)
    (cells : l.cells≤pre.bound.cells) (supplement : l.supplemental=pre.supplement)
    (stride : l.stride=pre.bound.supplementStride) (counts : l.counters=pre.counters)
    (merged : l.merged=pre.merged) (four : l.four=pre.four)
    (sort : l.sorted+l.padded ≤ pre.start) (tasks : pre.limit ≤ l.tasks) : MergeArena l := by
  obtain ⟨_,sup,cnt,mrg,fourEnd,sixEnd,rangesEnd,bundlesEnd⟩ := pre.ordered
  have start : pre.start ≤ pre.supplement := by simp [BeforeTasks.supplement,BeforeTasks.tailWidths]
  have prod := Nat.mul_le_mul_right pre.bound.supplementStride cells
  constructor <;> simp only [supplement,stride,counts,merged,four,Nat.mul_comm pre.bound.supplementStride]
  · exact sort.trans start
  · omega
  · omega
  · omega
  · omega

variable {Site : Type} {w : ℕ} (l : CellControlRows.Layout) (raw : ℕ → ℕ) (p : ℕ → Placed Site)
    (geom : ℕ → ℕ) (extra : ℕ → List Record)

set_option quotPrecheck false

local notation "os" => produced l raw p geom extra
local notation "count" => l.before raw l.cells
local notation "global" => globalCell l.toLayout raw

/-- Per-cell geometry and original private boxes occupy the public word bank or
the private input banks between the sorted descriptors and the report output.
The supplemental list consumes at most its allocated per-cell stride. -/
structure MergeSections (l : CellControlRows.Layout) (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record) : Prop where
  chunks : ∀ c < l.cells, ∀ u ∈ prefixChunks (p c), u.endSource ≤ l.sorted ∨
    l.sorted+l.padded ≤ u.base ∧ u.endSource ≤ l.supplemental
  geometry : ∀ c < l.cells, geom c+1+((p c).rows.flatMap record).length+(fieldList vector (p c).reports).length ≤ l.sorted
  supplement : ∀ c < l.cells, ((extra c).flatMap record).length ≤ l.stride

/-- Native owner order, stable inverse marker ranks, and the actual arena
intervals protect every address read before and after a supplemental patch. -/
theorem MergeRanges.of_sections (arena : MergeArena l) (sections : MergeSections l p geom extra)
    (room : l.toLayout.Room raw w)
    (span : ∀ c < l.cells, raw (l.sorted+l.padded+(l.stops+c))-raw (l.sorted+l.padded+c)-1 = 3*((p c).parts.length+3))
    (rankOrder : ∀ c c' : Fin l.cells, c<c' →
      raw (l.sorted+l.padded+(l.stops+c.val)) < raw (l.sorted+l.padded+c'.val))
    (ends : ∀ i < count, (os i).placed.descriptorBase+(CellPacket.descriptors (prefixChunks (os i).placed)).length=(os i).layout.tail) :
    MergeRanges os count l.tasks l.four := by
  have bounds (i : ℕ) (hi : i<count) := SignedTaskArena.produced_addresses l raw p geom extra room hi span
  have valid (i : ℕ) (hi : i<count) : global i<l.cells := (global_spec l.toLayout raw hi).1
  have sortedMerge : l.sorted+l.padded ≤ l.merged :=
    arena.sorted.trans ((Nat.le_add_right l.supplemental _).trans (arena.supplement.trans
      ((Nat.le_add_right l.counters _).trans arena.counters)))
  have low (k : ℕ) (hk : k<count) (a : ℕ) (ha : a<l.sorted) : (os k).cell.Outside a := by
    obtain ⟨mrg,_,_,lo⟩ := bounds k hk
    change a≠(os k).layout.merged ∧ (a<(os k).layout.tail ∨ (os k).layout.tail+12≤a)
    omega
  have gap (k : ℕ) (hk : k<count) (a : ℕ) (lo : l.sorted+l.padded≤a) (hi : a<l.merged) : (os k).cell.Outside a := by
    obtain ⟨mrg,_,stop,_⟩ := bounds k hk
    change a≠(os k).layout.merged ∧ (a<(os k).layout.tail ∨ (os k).layout.tail+12≤a)
    omega
  have high (k : ℕ) (hk : k<count) (a : ℕ) (ha : l.merged+l.cells≤a) : (os k).cell.Outside a := by
    obtain ⟨mrg,_,stop,_⟩ := bounds k hk
    have ck := valid k hk
    change a≠(os k).layout.merged ∧ (a<(os k).layout.tail ∨ (os k).layout.tail+12≤a)
    omega
  have separate {i k : ℕ} (ik : i<k) (hk : k<count) : (os i).layout.tail+12 ≤ (os k).placed.descriptorBase := by
    have hi := ik.trans hk
    have order := rankOrder ⟨global i,valid i hi⟩ ⟨global k,valid k hk⟩ (global_strict l.toLayout raw ik hk)
    change raw (l.sorted+l.padded+(l.stops+global i)) < raw (l.sorted+l.padded+global k) at order
    rw [(bounds i hi).2.1]
    change l.sorted+raw (l.sorted+l.padded+(l.stops+global i)) ≤ l.sorted+raw (l.sorted+l.padded+global k)+1
    omega
  have chunk {i k : ℕ} (hi : i<count) (hk : k<count) (u : Chunk) (hu : u ∈ prefixChunks (os i).placed)
      {a : ℕ} (ha : u.base≤a) (hb : a<u.endSource) : (os k).cell.Outside a := by
    obtain left | ⟨right,cap⟩ := sections.chunks (global i) (valid i hi) u hu
    · exact low k hk a (hb.trans_le left)
    · exact gap k hk a (right.trans ha) (hb.trans_le (cap.trans ((Nat.le_add_right _ _).trans
        (arena.supplement.trans ((Nat.le_add_right _ _).trans arena.counters)))))
  have supp {i k : ℕ} (hi : i<count) (hk : k<count) {a : ℕ} (ha : (os i).layout.supplement ≤ a)
      (hb : a < (os i).layout.supplement+((os i).extra.flatMap record).length) : (os k).cell.Outside a := by
    change l.supplemental+l.stride*global i ≤ a at ha
    change a<l.supplemental+l.stride*global i+((extra (global i)).flatMap record).length at hb
    have cap := sections.supplement (global i) (valid i hi)
    have room := Nat.mul_le_mul_left l.stride (valid i hi)
    rw [Nat.mul_succ] at room
    have start := arena.sorted
    have stop := arena.supplement
    have last := arena.counters
    apply gap k hk a <;> omega
  have geomEnd (i : ℕ) (hi : i<count) :
      (os i).geometry+1+((os i).placed.rows.flatMap record).length+(fieldList vector (os i).placed.reports).length ≤ l.sorted :=
    sections.geometry (global i) (valid i hi)
  have table (k : ℕ) (hk : k<count) (a : ℕ) (ha : l.tasks≤a) := high k hk a (arena.tasks.trans ha)
  constructor
  · intro i hi k hki a member
    have hk := hki.trans hi
    have sel := valid i hi
    have sep := separate hki hi
    have first := ends i hi
    have stop := (bounds i hi).2.2.1
    have mrg := (bounds k hk).1
    have g := geomEnd i hi
    have four := arena.four
    have cn := arena.counters
    have sp := arena.supplement
    have so := arena.sorted
    change a ∈ [l.tasks+7*i+1,l.four+4*i,l.four+4*i+1,l.four+4*i+2,l.four+4*i+3,
      (os i).layout.tail+1,(os i).layout.tail+2,(os i).geometry,l.counters+2*global i,l.counters+2*global i+1] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact table k hk _ (by omega)
    · exact high k hk _ (by omega)
    · exact high k hk _ (by omega)
    · exact high k hk _ (by omega)
    · exact high k hk _ (by omega)
    · change _ ≠ (os k).layout.merged ∧ (_ < (os k).layout.tail ∨ (os k).layout.tail+12 ≤ _)
      omega
    · change _ ≠ (os k).layout.merged ∧ (_ < (os k).layout.tail ∨ (os k).layout.tail+12 ≤ _)
      omega
    · exact low k hk _ (by omega)
    · exact gap k hk _ (by omega) (by omega)
    · exact gap k hk _ (by omega) (by omega)
  · intro i hi k hki a source
    have hk := hki.trans_lt hi
    obtain ⟨start,ha⟩ | ⟨u,member,lo,hi'⟩ | ⟨_,hg⟩ | ⟨lo,hs⟩ | ⟨lo,he⟩ := source
    · change a < (os i).placed.descriptorBase+(CellPacket.descriptors (prefixChunks (os i).placed)).length at ha
      rw [ends i hi] at ha
      have stop := (bounds i hi).2.2.1
      have mrg := (bounds k hk).1
      change a≠(os k).layout.merged ∧ (a<(os k).layout.tail ∨ (os k).layout.tail+12≤a)
      rcases hki.eq_or_lt with rfl|lt
      · omega
      · have between := separate lt hi
        change (os i).placed.descriptorBase ≤ a at start
        omega
    · exact chunk hi hk u member lo hi'
    · change a < (os i).geometry+(fieldList record (os i).placed.rows++fieldList vector (os i).placed.reports).length at hg
      simp only [fieldList,List.length_append,List.length_cons] at hg
      have h := geomEnd i hi
      simp only [fieldList,List.length_cons] at h
      exact low k hk a (by omega)
    · exact supp hi hk lo hs
    · change a < (os i).placed.externalBase+([] : List Bool).length at he
      change (os i).placed.externalBase ≤ a at lo
      simp only [List.length_nil,Nat.add_zero] at he
      omega
  · intro i hi k hik hk a source
    obtain ⟨lo,_⟩ | ⟨_,hd⟩ | ⟨lo,he⟩ | ⟨u,member,lo,hu⟩ := source
    · exact table k hk a (by omega)
    · have prefixEnd := ends i hi
      rw [CellPacket.descriptors_length] at prefixEnd
      change a < (os i).placed.descriptorBase+3*(prefixChunks (os i).placed++tailChunks (os i).layout
        (chunkPlacement (os i).placed) (os i).geometry (os i).extra).length at hd
      rw [List.length_append,show (tailChunks (os i).layout (chunkPlacement (os i).placed) (os i).geometry (os i).extra).length=4 from rfl,
        Nat.mul_add] at hd
      have next := separate hik hk
      have nextPrefix := ends k hk
      have stop := (bounds i hi).2.2.1
      have mrg := (bounds k hk).1
      change a≠(os k).layout.merged ∧ (a<(os k).layout.tail ∨ (os k).layout.tail+12≤a)
      omega
    · change a<(os i).placed.externalBase+([] : List Bool).length at he
      change (os i).placed.externalBase≤a at lo
      simp only [List.length_nil,Nat.add_zero] at he
      omega
    · change u ∈ prefixChunks (os i).placed++tailChunks (os i).layout (chunkPlacement (os i).placed) (os i).geometry (os i).extra at member
      obtain before | after := List.mem_append.mp member
      · exact chunk hi hk u before lo hu
      · simp only [tailChunks,List.mem_cons,List.not_mem_nil,or_false] at after
        rcases after with rfl|rfl|rfl|rfl <;> simp only [Chunk.base,Chunk.endSource,List.length_cons,List.length_nil] at lo hu
        · have first := (bounds i hi).1
          have last := (bounds k hk).1
          have separated := global_strict l.toLayout raw hik hk
          have stop := (bounds k hk).2.2.1
          change a≠(os k).layout.merged ∧ (a<(os k).layout.tail ∨ (os k).layout.tail+12≤a)
          omega
        · have h := geomEnd i hi
          change a < (os i).geometry+1+((os i).placed.rows.flatMap record).length at hu
          exact low k hk a (by omega)
        · exact supp hi hk lo hu
        · exact low k hk a (hu.trans_le (geomEnd i hi))
  · intro i _ k hk j _
    exact table k hk _ (by omega)

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockMergeRangesGeometry
section
/-! # Public and original chunk intervals in the supplemental allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source CellPacket.Supplement
open DiagonalTallyCellReports CellPacketGeometry

private theorem chunk_intervals {Site : Type} (slot : Site → ℕ) (width : ℕ) (fs : Site → List Factor)
    (parts : List (Source.Part Site)) (base lo hi stop : ℕ)
    (publicEnd : base+(parts.flatMap Part.publicBuffer).length ≤ lo)
    (original : ∀ j, Part.original j ∈ parts → hi ≤ slot j ∧ slot j+width+(boxBody (fs j)).length ≤ stop) :
    ∀ c ∈ chunks slot width fs base parts, c.endSource ≤ lo ∨ hi ≤ c.base ∧ c.endSource ≤ stop := by
  induction parts generalizing base with
  | nil => simp [chunks]
  | cons h ps ih =>
    cases h with
    | publicWords xs =>
      simp only [List.flatMap_cons,Part.publicBuffer,List.length_append] at publicEnd
      intro c member
      obtain rfl | rest := List.mem_cons.mp member
      · exact .inl (by change base+xs.length ≤ lo; omega)
      · exact ih (base+xs.length) (by omega) (fun j h => original j (List.mem_cons_of_mem _ h)) c rest
    | original j =>
      simp only [List.flatMap_cons,Part.publicBuffer,List.nil_append] at publicEnd
      intro c member
      obtain rfl | rest := List.mem_cons.mp member
      · exact .inr (original j List.mem_cons_self)
      · exact ih base publicEnd (fun j h => original j (List.mem_cons_of_mem _ h)) c rest

/-- The actual fixed-width public section, private site slots, and reserved
supplemental stride determine every chunk interval needed by the merge. -/
theorem MergeSections.of_public_private {Site : Type} (l : CellControlRows.Layout) (p : ℕ → Placed Site)
    (geom : ℕ → ℕ) (extra : ℕ → List Record) (description : ℕ)
    (publicEnd : ∀ c < l.cells, (p c).publicBase+((p c).parts.flatMap Part.publicBuffer).length ≤ l.sorted)
    (geometryBase : ∀ c < l.cells, geom c=(p c).publicBase+((prefixParts (p c)).flatMap Part.publicBuffer).length)
    (slots : ∀ c < l.cells, ∀ j, Sum.inr j ∈ (p c).boxes → l.sorted+l.padded ≤ (p c).slot j ∧
      (p c).slot j+description ≤ l.supplemental ∧ (p c).headerWidth+(boxBody ((p c).factors j)).length ≤ description)
    (supplement : ∀ c < l.cells, ((extra c).flatMap record).length ≤ l.stride) :
    MergeSections l p geom extra := by
  have whole (c : ℕ) : (p c).parts=prefixParts (p c)++[.publicWords (fieldList record (p c).rows++fieldList vector (p c).reports)] := rfl
  have endAt (c : ℕ) (hc : c<l.cells) := publicEnd c hc
  simp only [whole,List.flatMap_append,List.flatMap_singleton,Part.publicBuffer,List.length_append,fieldList,List.length_cons] at endAt
  constructor
  · intro c hc
    apply chunk_intervals _ _ _ _ _ _ _ _ (by have h := endAt c hc; omega)
    intro j member
    have site : Sum.inr j ∈ (p c).boxes := by
      obtain h | h := List.mem_cons.mp member
      · contradiction
      · obtain ⟨b,hb,eq⟩ := List.mem_map.mp h
        cases b with
        | inl fs => contradiction
        | inr k => cases eq; exact hb
    obtain ⟨lo,hi,fit⟩ := slots c hc j site
    exact ⟨lo,by omega⟩
  · intro c hc
    rw [geometryBase c hc]
    simp only [fieldList,List.length_cons]
    have h := endAt c hc
    omega
  · exact supplement

/-- The actual public inverse ranks put the complete ordinary words of
every cell before the descriptor bank, including its report-address suffix. -/
theorem publicSection_end {C p d H dest : ℕ} {S Orig E : Type} {D : SiteWords.Directory S Orig C}
    {pin : Orig → E} {arg : E → ℕ} {mem : ℕ → ℕ} {fit : C+D.words.length+C ≤ 2^p}
    {space : C+(Schema.coords (D.referenceRows pin).length).length+C ≤ 2^d} {π : Equiv.Perm (Fin (2^p))}
    (buf : Schema.Buffers D fit space dest H (fun i => ((D.referenceRows pin).get i).2)
      (fun i => ((D.referenceRows pin).get i).1) arg mem π) (c : Fin C) :
    let r := sectionRange mem dest (Markers.start fit c) (Markers.stop fit c)
    r.1+((plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c)).flatMap Part.publicBuffer).length ≤
      descriptorBank dest p := by
  intro r
  rw [←(buf.publicWords c).1]
  change dest+mem (dest+(2^p+(Markers.start fit c).val))+1+
    (mem (dest+(2^p+(Markers.stop fit c).val))-mem (dest+(2^p+(Markers.start fit c).val))-1) ≤ dest+(2^p+2^p)
  rw [buf.positions,buf.positions]
  have a := (π.symm (Markers.start fit c)).isLt
  have b := (π.symm (Markers.stop fit c)).isLt
  omega

/-- Obtain the public and opaque source intervals directly from the reconstructed
cell buffers, the actual received site slots, and the report stride. -/
theorem MergeSections.of_buffers {C bits d H dest description : ℕ} {S Orig E : Type}
    {D : SiteWords.Directory S Orig C} {pin : Orig → E} {arg : E → ℕ} {mem : ℕ → ℕ}
    {fit : C+D.words.length+C ≤ 2^bits} {space : C+(Schema.coords (D.referenceRows pin).length).length+C ≤ 2^d}
    {π : Equiv.Perm (Fin (2^bits))}
    (buf : Schema.Buffers D fit space dest H (fun i => ((D.referenceRows pin).get i).2)
      (fun i => ((D.referenceRows pin).get i).1) arg mem π)
    (l : CellControlRows.Layout) (p : ℕ → Placed Orig) (geom : ℕ → ℕ) (extra : ℕ → List Record)
    (cells : l.cells=C) (sorted : l.sorted=descriptorBank dest bits)
    (bases : ∀ c : Fin C, (p c.val).publicBase=(sectionRange mem dest (Markers.start fit c) (Markers.stop fit c)).1)
    (parts : ∀ c : Fin C, (p c.val).parts=plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c))
    (geometry : ∀ c < l.cells, geom c=(p c).publicBase+((prefixParts (p c)).flatMap Part.publicBuffer).length)
    (slots : ∀ c < l.cells, ∀ j, Sum.inr j ∈ (p c).boxes → l.sorted+l.padded ≤ (p c).slot j ∧
      (p c).slot j+description ≤ l.supplemental ∧ (p c).headerWidth+(boxBody ((p c).factors j)).length ≤ description)
    (supplement : ∀ c < l.cells, ((extra c).flatMap record).length ≤ l.stride) : MergeSections l p geom extra := by
  apply MergeSections.of_public_private l p geom extra description _ geometry slots supplement
  intro c hc
  let i : Fin C := ⟨c,hc.trans_eq cells⟩
  rw [bases i,parts i,sorted]
  exact publicSection_end buf i

/-- The signed arena locates the typed task table above the report partition,
and the actual descriptor bank ends before the receiving cube cells. -/
theorem MergeArena.of_signed_layout (l : CellControlRows.Layout) (a : SignedTaskArena.Layout) (team frame offsets ctl : ℕ)
    (tasks : l.toLayout=a.tasks team frame offsets ctl) (cells : l.cells≤a.before.bound.cells)
    (sort : l.sorted+l.padded ≤ a.cube.cellBank) (supplement : l.supplemental=a.before.supplement)
    (stride : l.stride=a.before.bound.supplementStride) (counters : l.counters=a.before.counters)
    (merged : l.merged=a.before.merged) (four : l.four=a.before.four) : MergeArena l := by
  apply MergeArena.of_before l a.before cells supplement stride counters merged four
  · apply sort.trans
    apply (show a.cube.cellBank ≤ a.cube.stop from Nat.le_add_right ..).trans
    apply le_trans _ a.constants_le_before
    simp only [CubeConstants.arenaEnd,CubeConstants.idBase]
    omega
  · rw [tasks]
    exact Nat.le_add_right ..

/-- The allocation for this emitted report bounds the actual supplemental
records in its cell's reservation for every choice of the local cursor. -/
theorem allocated_binding_stride {pre : DiagonalTallyAllocation.BeforeTasks} {post : DiagonalTallyAllocation.AfterTasks}
    {banks : CellBanks.Layout} {rl : ReportLayout} {cs : List (ReportCell rl)} {q : ReportCursor}
    (allocation : ReportAllocation pre post banks rl cs q) (c : ReportCell rl) (hc : c∈cs) (cursor : LocalReportCursor) :
    ((bindingRows c.bundles cursor).flatMap record).length ≤ pre.bound.supplementStride := by
  rw [binding_words]
  exact allocation.supplements c hc

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentRowsSparsePatch
section
/-! # The sparse reader after the native task and supplemental writers

The task producer replaces the owned count and emits the true seven-word
rows. The supplemental loop changes only the four descriptor triples and
the merged counter belonging to each of those rows. The sparse reader can
therefore read its controller, its dense pointers, and its physical inputs
from the chronological output of both programs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM CellPacket.Supplement.Batch TypedTaskBuilder DiagonalTallyAllocation

/-- The true typed producer image and the geometry of its supplemental patch. -/
structure SparsePatch {w : ℕ} (Site : Type) (rows : CellControlRows.Layout) (src : ℕ → ℕ) where
  /-- Word memory returned by the typed-task producer. -/
  built : Memory w
  /-- Descriptor geometry of each globally numbered cell. -/
  placed : ℕ → CellPacket.Placed Site
  /-- Address of the original public geometry records. -/
  geometry : ℕ → ℕ
  /-- Supplemental records of each cell. -/
  extra : ℕ → List CellSparse.Record
  room : rows.toLayout.Room src w
  image : readings built = rows.toLayout.published src
  span : ∀ c < rows.cells, src (rows.sorted+rows.padded+(rows.stops+c))-src (rows.sorted+rows.padded+c)-1 =
    3*((placed c).parts.length+3)

variable {w : ℕ} {Site : Type} {rows : CellControlRows.Layout} {src : ℕ → ℕ}

/-- Actual contents after all merged-count and descriptor stores. -/
noncomputable def SparsePatch.memory (x : SparsePatch (w:=w) Site rows src) : Memory w :=
  written x.built (fun i => (produced rows src x.placed x.geometry x.extra i).cell) (rows.before src rows.cells)

/-- Outside the actual sorted descriptor bank and the merged-count column,
any word retains the value emitted by the native seven-word writer. -/
theorem SparsePatch.preserved (x : SparsePatch (w:=w) Site rows src) (addr : ℕ)
    (sorted : addr < rows.sorted ∨ rows.sorted+rows.padded ≤ addr)
    (merged : addr < rows.merged ∨ rows.merged+rows.cells ≤ addr) :
    readings x.memory addr=readings x.built addr := by
  apply congrArg Fin.val (preserve x.built _ (i:=0) (Nat.zero_le _) addr ?_)
  intro j _ hj
  have bound := (global_spec rows.toLayout src hj).1
  obtain ⟨mrg,_,stop,start⟩ := produced_addresses rows src x.placed x.geometry x.extra x.room hj x.span
  let o := produced rows src x.placed x.geometry x.extra j
  change addr ≠ o.layout.merged ∧ (addr < o.layout.tail ∨ o.layout.tail+12 ≤ addr)
  change o.layout.merged=rows.merged+globalCell rows.toLayout src j at mrg
  rw [mrg]
  change globalCell rows.toLayout src j < rows.cells at bound
  exact ⟨by omega,by rcases sorted with h|h; exact .inl (h.trans_le start); exact .inr (stop.le.trans h)⟩

/-- The previous value survives both writers outside their explicit store intervals. -/
theorem SparsePatch.original (x : SparsePatch (w:=w) Site rows src) (addr : ℕ)
    (sorted : addr < rows.sorted ∨ rows.sorted+rows.padded ≤ addr)
    (merged : addr < rows.merged ∨ rows.merged+rows.cells ≤ addr)
    (clear : ¬ rows.outputAt addr) : readings x.memory addr=src addr := by
  rw [x.preserved addr sorted merged,x.image,task_published_outside _ _ addr clear]

/-- The addressed dense-bank start and full raw extent come from the two
words of the true owned seven-word row. -/
theorem SparsePatch.dense_task (x : SparsePatch (w:=w) Site rows src)
    (sorted : rows.sorted+rows.padded ≤ rows.tasks) (merged : rows.merged+rows.cells ≤ rows.tasks)
    {i : ℕ} (owned : i < rows.before src rows.cells) :
    let c := globalCell rows.toLayout src i
    readings x.memory (rows.tasks+7*i+2)=src (rows.banks+2*c+1) ∧
      readings x.memory (rows.tasks+7*i+3)=src (rows.offsets+2*rows.cables+c)+src (rows.tails+c) := by
  intro c
  obtain ⟨hc,ho,rank⟩ := global_spec rows.toLayout src owned
  have field (k : Fin 7) : readings x.memory (rows.tasks+7*i+k.val) =
      (rows.row src c)[k.val]'(by exact k.isLt) := by
    have above := x.room.outputs.2
    change rows.frame+112≤rows.tasks at above
    rw [x.preserved _ (.inr (by omega)) (.inr (by omega)),x.image,TypedTaskBuilder.Layout.published,
      Function.update_of_ne (by omega : rows.tasks+7*i+k.val ≠ rows.frame+90),←rank]
    exact rows.toLayout.image_word src x.room hc le_rfl ho k
  exact ⟨field 2,field 3⟩

variable (a : Layout) {team frame offsets ctl live ports : ℕ}
local notation "R" => a.controlRows team frame offsets ctl live ports

/-- Absolute address order of the geometry and the count reservations. -/
structure Layout.SparsePlacement (a : Layout) (frame ctl : ℕ) : Prop where
  beforeControl : frame+112 ≤ ctl
  primary : frame+112 ≤ a.p.sorted
  controller : ctl+37 ≤ a.p.sorted ∨ a.p.sorted+a.p.padded ≤ ctl
  beforeBank : ctl+37 ≤ a.cube.cellBank
  sortedBank : a.p.sorted+a.p.padded ≤ a.cube.cellBank
  cells : a.cube.cells ≤ a.p.report.cells

/-- Order of the occupied native bank, fragment arrays, merged counters,
six-word headers and typed tables in the single signed reservation. -/
theorem Layout.sparse_order (cells : a.cube.cells ≤ a.p.report.cells) :
    a.cube.cellBank ≤ a.cube.stop ∧ a.cube.stop ≤ a.fragments.start ∧ a.fragments.limit ≤ a.before.merged ∧
    a.before.merged+a.cube.cells ≤ a.before.six ∧ a.before.six+6*a.cube.cells ≤ a.before.limit ∧
    a.before.limit ≤ (a.tasks 0 0 0 0).tasks := by
  have below : a.cube.stop ≤ a.fragments.start := by
    change a.cube.stop ≤ CubeConstants.arenaEnd a.cube.stop a.id
    unfold CubeConstants.arenaEnd CubeConstants.idBase; omega
  have bounds : a.before.bound.cells=a.p.report.cells := rfl
  refine ⟨Nat.le_add_right ..,below,?_,?_,?_,Nat.le_add_right ..⟩
  · change a.before.start ≤ a.before.merged
    unfold BeforeTasks.merged BeforeTasks.counters BeforeTasks.supplement BeforeTasks.tailWidths; omega
  · unfold BeforeTasks.six BeforeTasks.four; omega
  · unfold BeforeTasks.limit BeforeTasks.bundleTable BeforeTasks.ranges; omega

/-- The three frame words and six indirect controls are physically present
after the two writers, including the newly published count in slot 90. -/
theorem SparsePatch.loaded_in_arena (x : SparsePatch (w:=w) Site (R) src)
    (place : a.SparsePlacement frame ctl) (fields : (R).toLayout.Fields src)
    (controls : ∀ k : Fin 37, k.val ≠ 29 → src (ctl+k.val)=a.controls k.val) :
    (SparseExterior.batchLayout a frame ctl ((R).before src (R).cells)).Loaded (readings x.memory) := by
  have order := a.sparse_order place.cells
  have extent : a.fragments.start ≤ a.fragments.limit := by rw [a.fragments.footprint]; omega
  have below : a.cube.cellBank ≤ (R).merged := order.1.trans (order.2.1.trans (extent.trans order.2.2.1))
  have primary (k : ℕ) (hk : k<112) : readings x.memory (frame+k)=readings x.built (frame+k) :=
    x.preserved _ (.inl (lt_of_lt_of_le (by omega : frame+k<frame+112) place.primary))
      (.inl (by have := place.beforeControl; have := place.beforeBank; omega))
  have scalars (k : ℕ) (hk : k<37) (ne : k≠29) : readings x.memory (ctl+k)=a.controls k := by
    have address : ctl+k < a.cube.cellBank := lt_of_lt_of_le (show ctl+k < ctl+37 by omega) place.beforeBank
    have sorted : ctl+k < (R).sorted ∨ (R).sorted+(R).padded ≤ ctl+k := by
      change ctl+k<a.p.sorted ∨ a.p.sorted+a.p.padded≤ctl+k
      rcases place.controller with h|h <;> omega
    apply (x.original _ sorted (.inl (address.trans_le below)) ?_).trans (controls ⟨k,hk⟩ ne)
    have call : (R).merged ≤ (R).calls := (a.task_bounds team frame offsets ctl).1
    have tasks : (R).merged ≤ (R).tasks := (a.task_bounds team frame offsets ctl).2.1
    have head := place.beforeControl
    change ¬(((R).tasks ≤ ctl+k ∧ _) ∨ (∃ c < (R).cells,ctl+k=(R).calls+3*c) ∨ ctl+k=frame+90)
    rintro (⟨_,_⟩|⟨c,_,_⟩|_) <;> omega
  have base (k : ℕ) (small : k<112) (other : k≠90) : readings x.memory (frame+k)=src (frame+k) := by
    rw [primary k small,x.image]; exact (R).toLayout.published_field src x.room other small
  refine ⟨?_,(base 89 (by decide) (by decide)).trans fields.outer.2.2.2.2.2.2.1,
    (base 92 (by decide) (by decide)).trans fields.outer.2.2.2.2.2.2.2,scalars 17 (by decide) (by decide),
    scalars 31 (by decide) (by decide),scalars 32 (by decide) (by decide),scalars 34 (by decide) (by decide),
    scalars 35 (by decide) (by decide),scalars 36 (by decide) (by decide)⟩
  change readings x.memory (frame+90)=(R).before src (R).cells
  rw [primary 90 (by decide),x.image]
  exact Function.update_self ..

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end
