-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0031
import OAI.Fused.W0016
import OAI.Fused.B0390x1
import OAI.Fused.B0356
import OAI.Fused.W0010
import OAI.Fused.W0029
import OAI.Fused.B0299x0
import OAI.Fused.W0036
import OAI.Fused.W0035
import OAI.Fused.B0374x0
import OAI.Fused.W0018a
import OAI.Fused.W0039
import OAI.Fused.W0004
import OAI.Fused.W0030
import OAI.Fused.W0027a
import OAI.Computability.BorderVNP.PackedInheritedDenseValue
import OAI.Fused.B0374x1
import OAI.Fused.W0040
import OAI.Fused.W0020

-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyGadgetReadback
section
/-! # Raw gadget position lookup from the signed evaluator's owned cube receipts -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks DiagonalTallyPacketEmit
open VPVNP.BurstRAM FiniteEvaluator

variable {w : ℕ} (a : Layout) (pub : Arg → Word w) (owner : Fin a.cube.header.d → ℕ) (team demand : ℕ)
variable (A : Data a.cube.n a.cube.header.d a.cube.header.blocks a.cube.b a.cube.h a.cube.K a.cube.s)

local notation "cnt" => List.length (CubeVisits.teamList A.axis a.cube.header.blocks owner team)
local notation "scan" => a.cube.scanner (Fin.val (pub 0)) team A.axis.val a.cube.rowSelectorBits
local notation "fr" => a.lookupFrame cnt
local notation "actual" => CubeTriple.visits (l:=scan) A owner
local notation "ptr" => CubeConstants.idBase a.cube.stop a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s

/-- The natural-word input stores each gadget's actual position ID and the three words
for each visited corner in the team's native order. -/
noncomputable def gadgetLookup : CubePacket.Inputs a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s ℕ :=
  CubeDeck.inputs a.id fr a.cube.stop actual a.after.ids demand

/-- Read the true finite recipe and arbitrary gadget ID words installed by the native
constant program. Every owned-vertex argument is provided by the same physical
return, in the exact order in which its triples were written. -/
theorem wordPrepared_after_owned (original out : Memory w)
    (receipt : CubeTriple.Readback (l:=scan) A owner a.cube.powerBase a.cube.vertexBase a.cube.publicBase original out)
    (installed : CubeDeck.WordsAt fr a.cube.stop a.id (readings original))
    (initial : DiagonalTallyPacketEmit.Frame.resident {fr with count:=readings original ((pub 0).val+46)}
      (readings pub) (readings original))
    (tablePtr : (original ((pub 0).val+47)).val=ptr) (idPtr : (original ((pub 0).val+71)).val=a.after.ids)
    (packet : A.packetBase=a.cube.header.packetBase) (capacity : cnt ≤ a.cube.vertexCap)
    (reserved : cnt ≤ a.p.report.vertices)
    (digits : argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s ≤ a.p.report.cubeWidth)
    (primary : (pub 0).val+112 ≤ a.cube.header.header) (word : a.after.packed ≤ 2^w) :
    CubePacket.WordPrepared (gadgetLookup a pub owner team demand A) a.id pub out := by
  have place : a.cube.publicBase ≤ a.cube.stop := by
    have parts := a.cube.separated
    have pairs : a.cube.pairBase ≤ a.cube.cellBank := Nat.le_add_right ..
    exact parts.2.2.2.1.trans (pairs.trans parts.2.2.2.2.2)
  have deck := CubeDeck.WordsAt.preserve fr a.cube.stop a.id installed fr
    (fun k lo _ => congrArg Fin.val (receipt.above k (place.trans lo)))
  have resident := receipt.resident fr (pub:=pub) rfl rfl initial
  obtain ⟨frameRoom,tableRoom,tripleRoom,bankRoom,outputRoom,separate,idRoom⟩ :=
    a.lookup_rooms A packet capacity reserved digits primary word
  apply CubeDeck.wordPrepared a.id fr a.cube.stop a.id actual a.after.ids demand pub out deck resident
    receipt.triples receipt.banks ((receipt.field 47 (by decide) (by decide)).trans tablePtr)
    ((receipt.field 71 (by decide) (by decide)).trans idPtr) frameRoom tableRoom tripleRoom _ outputRoom separate idRoom
  intro i
  exact bankRoom ((CubeVisits.teamList A.axis a.cube.header.blocks owner team).get i).1

/-- Both the task and private-call stages transport the actual raw gadget deck via the
address footprint. Private signs and choice bits have no shared-memory effects. -/
theorem wordPrepared_after_calls {P : CubePacket.Inputs a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s ℕ}
    {initial before : Memory w} (prepared : CubePacket.WordPrepared P a.id pub initial)
    (preparation : ∀ k,CubePacket.ReadAt P pub k → before k=initial k)
    {mac : TeamOpcode.Macros w 8} {s es t mt} (run : Runs pub mac callOwnedCells s before es t mt) :
    CubePacket.WordPrepared P a.id pub mt := by
  rw [CellDispatch.memory_after_owned_calls run]
  exact CubePacket.WordPrepared.transfer P prepared preparation

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyGadgetHandoff
section
/-! # Raw gadget IDs on the actual returned route and owned-row history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)} (sa : SignedTaskArena.Layout)
variable {decl : LengthDeclaration sa.cube.n sa.cube.header.d} {group : Fin sa.cube.header.d → Fin (R+1)}
variable {F : TeamRows.Returns (Fin (R+1)) sa.cube w}
variable {owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks → Selector sa.cube.n sa.cube.K sa.cube.h) →
  Fin sa.cube.header.d → Fin (R+1)} {template : Frame} {count : ℕ}

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9000 in
/-- From the original transmission and an actual owned return, recover the complete
raw gadget lookup precondition on the original team's output memory. The installed
words are the fixed position IDs chosen for this shortening identity. -/
theorem SharedWriters.returned_gadget_lookup (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) sa.cube.header.blocks sa.cube.K sa.cube.h decl group)
    (handoff : OwnedHandoff f g src sa.cube decl group template sa.id count F)
    {q : NativeAssignments.Routed (b := sa.cube.b) (s := sa.cube.s) owners}
    (receipt : ObservedOwned sa.cube decl group F owners (f.receivedRows g group) q)
    (u : Fin (R+1)) (demand : ℕ) :
    let data := bankData q.2 sa.cube.header.packetBase sa.cube.singleBank
    let numbering := Fin.valEmbedding ∘ owners q.1
    let amount := (CubeVisits.teamList data.axis sa.cube.header.blocks numbering u.val).length
    let lookup := SignedTaskArena.gadgetLookup sa (F.pub u) numbering u.val demand data
    LookupPointers (sa.lookupFrame amount) sa.after.ids (readings (F.pub u) 0) (src u) →
    sa.after.packed ≤ 2^w → amount ≤ sa.p.report.vertices →
    Tally.argumentWidth sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s ≤ sa.p.report.cubeWidth →
      CubePacket.WordPrepared lookup sa.id (F.pub u) (F.output u) := by
  intro data numbering amount lookup pointers fit capacity width
  let fr := sa.lookupFrame amount
  obtain ⟨deck,initial,tablePtr,idPtr⟩ := writer.owned_word_boot handoff u fr sa.after.ids rfl rfl rfl rfl pointers
  have read := writer.owned_readback symbols handoff receipt u
  have shape : decl=Assignment.Routed.trueDeclaration sa.cube.b sa.cube.s q.1 := receipt.observed.1.symm
  rw [shape] at read
  have cap := CubeAllocation.team_count sa.cube data.axis numbering u.val
  have primary : (F.pub u 0).val+112 ≤ sa.cube.header.header := handoff.pub u ▸ (handoff.room u).primary
  exact SignedTaskArena.wordPrepared_after_owned sa (F.pub u) numbering u.val demand data
    (F.input u) (F.output u) read deck initial tablePtr idPtr rfl cap capacity width primary fit

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedLookupRegions
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Address regions of the genuine signed lookup after the owned schedule -/

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM FiniteEvaluator DiagonalTallyPacketEmit BorderVNP.Cube BorderVNP.Cube.Tally
open BorderVNP.Cube.Padding.Banks

variable {w : ℕ} (a : Layout) (pub : Arg → Word w) (owner : Fin a.cube.header.d → ℕ)
    (team demand : ℕ) (A : Data a.cube.n a.cube.header.d a.cube.header.blocks a.cube.b a.cube.h a.cube.K a.cube.s)

/-- Every read of the raw gadget ID computation, including its selected
packet-bank references, lies in one of the three actual signed-arena regions. -/
theorem gadgetLookup_readAt {addr : ℕ} (packet : A.packetBase=a.cube.header.packetBase)
    (read : CubePacket.ReadAt (gadgetLookup a pub owner team demand A) pub addr) :
    (∃ j ∈ CubePacket.frameWords, addr=(pub 0).val+j) ∨
    (a.cube.header.packetBase ≤ addr ∧ addr<a.cube.cellBank) ∨
    (a.cube.stop ≤ addr ∧ addr<CubeConstants.arenaEnd a.cube.stop a.id) := by
  let f := a.lookupFrame ((CubeVisits.teamList A.axis a.cube.header.blocks owner team).length)
  let scan := a.cube.scanner (pub 0).val team A.axis.val a.cube.rowSelectorBits
  have cap := CubeAllocation.team_count a.cube A.axis owner team
  exact CubeAllocation.read_location_numbered a.cube a.id a.id f a.after.ids rfl A packet cap
    (CubeTriple.visits (l:=scan) A owner) (fun i => ⟨((CubeVisits.teamList A.axis a.cube.header.blocks owner team).get i).1,rfl⟩)
    demand pub read

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTypedTallyReader
section
/-! # Exact readback of the scalar coordinates in the typed path assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier
open DiagonalResidueRAM ResidueRates VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader
open scoped Classical BigOperators

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
    [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
    {T r mult w pin : ℕ} (reader : ChosenReader chart (T+1) r mult w w pin)

local notation "par" => pairedTableParameters (k+1) s
local notation "J" => G.Entry ⊕ ι
local notation "query" => Board.Physical par pin w J
local notation "guess" => Guess (Fin par) reader.gridRank (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)
local notation "bits" => (par+2)*pin

/-- The actual gate reader sees the typed scalar multiplicities after the
physical serializer has written the dense coordinate array. Its indexing
uses the same scalar enumeration for shortening and cube entries. -/
noncomputable def readerImageOfTypedPacketTally {sites t link inner length B : ℕ} {Edge : Type}
    (l : SignedTaskArena.Layout) (A : StartupArena) (pdim : l.p.parameters=par)
    (gdim : Fintype.card J=l.p.report.gadgets) (extension : Fin 81 → Word w)
    (W : Wiring T sites t bits link inner length Edge) (star : ℕ) (ext : Exterior T sites link → Bool)
    (row col : Fin bits → Bool) (f : BroadcastFrame) (off copied : ℕ) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (hdr : List Bool) (bank : Bank w) (boot out : Memory w)
    (selected : Pins.Return pub mac bank boot) (tape : selected.val.1.flatMap TeamRAM.Event.choices=List.ofFn row)
    (tally : Tally (Fin (T+1)) (Fin par) J B) :
    let u := Fintype.card query
    let v := Fintype.card guess
    let start := l.entry w u v reader.gates
    let packet := reader.nativePacket (l.valuation w) start A.ibase A.hbase l.tallyBits extension
    let source := W.processorFields 0 col ext A.ibase A.hbase star
    let pins := W.pinLayout 0 A.ibase A.hbase star
    BootHeaderState source f ⟨off,copied,A.dense⟩ packet pub hdr bank boot →
    pub 20=word w start → (pub 0).val=A.frame → A.frame+30<2^w →
    pins.stride<2^w → sites*(W.program.length+t)<2^w → bits ≤ sites*(W.program.length+t) →
    Pins.LoopFits w pins → Pins.Separated pins →
    ReaderKept A packet.entry.length bits boot selected.val.2.2 out →
    A.ibase+bits ≤ l.tallyBits → A.hbase+bits ≤ l.tallyBits →
    A.dense+(6+3*reader.gates+u)*w ≤ l.tallyBits → l.endAddress w u v reader.gates < 2^w →
    (∀ c : Fin (par+Fintype.card J), ∀ j<w,
      out (l.tallyBits+(c.val*w+j)) = word w (((∑ a : Fin (T+1),DiagonalTallyRAM.tallyRow (tally.numberScalars (Fintype.equivFin J)) a c).testBit j).toNat)) →
      ReaderImage reader pub out row col tally.exponents (fun x ↦ ∑ a : Fin (T+1),tally.counts a x) := by
  intro u v start packet source pins loaded op frame fr stride total room fits sep kept rowRoom colRoom denseRoom endRoom sums
  let numeric := tally.numberScalars (Fintype.equivFin J)
  have image := readerImageOfPacketTally reader l A pdim gdim extension W star ext row col f off copied pub
    mac hdr bank boot out selected tape numeric loaded op frame fr stride total room fits sep kept
    rowRoom colRoom denseRoom endRoom sums
  have counts : (fun x : J => ∑ i : Fin (T+1), numeric.counts i (Fintype.equivFin J x)) =
      fun x => ∑ i : Fin (T+1), tally.counts i x := by
    funext x
    simp only [numeric, Tally.numberScalars, Equiv.symm_apply_apply]
  rw [counts] at image
  exact image

/-- Specialization to the basic signed task extension. -/
noncomputable abbrev readerImageOfTypedTally {sites t link inner length B : ℕ} {Edge : Type}
    (l : SignedTaskArena.Layout) (A : StartupArena) (pdim : l.p.parameters=par)
    (gdim : Fintype.card J=l.p.report.gadgets) (raw team subt : ℕ) (old : Fin 81 → Word w) :=
  readerImageOfTypedPacketTally (sites := sites) (t := t) (link := link) (inner := inner) (length := length)
    (B := B) (Edge := Edge) reader l A pdim gdim (l.extension raw team subt old)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyGadgetOperands
section
/-! # The actual signed lookup deck produces the complete native tally operand list -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks DiagonalTallyPacketEmit
open VPVNP.BurstRAM FiniteEvaluator DiagonalTallyAllocation DiagonalTallyCellReports DiagonalTallyRAM

variable {w : ℕ} (a : Layout) (pub : Arg → Word w) (owner : Fin a.cube.header.d → ℕ) (team demand : ℕ)
variable (A : Data a.cube.n a.cube.header.d a.cube.header.blocks a.cube.b a.cube.h a.cube.K a.cube.s)

local notation "lookup" => gadgetLookup a pub owner team demand A

/-- Compose the actual post-private-call raw gadget deck with the verified cell
operand scan. Only the additional cell count, descriptor base and parameter width
are read from the suffix controls. All packet triples, bits and IDs are already
certified by the owned-group receipt. -/
theorem gadgetOperands {banks : CellBanks.Layout} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    (alloc : ReportAllocation a.before a.after banks l cs q)
    (bankStart : banks.bankStart=a.cube.cellBank) (bankCount : banks.cells=a.cube.cells)
    (bankStride : banks.stride=a.cube.cellStride) (zeroAddr : l.zeroAddr=a.cube.stop)
    (frame : (pub 0).val=l.frame) (mac : TeamOpcode.Macros w 8) (s : Bank w) (mem : Memory w)
    (prepared : CubePacket.WordPrepared lookup a.id pub mem)
    (report : DiagonalTallyMaterialize.supplied mem (cellEnd cs q) q.descriptors (cellOperands cs q))
    (count : (mem (l.frame+35)).val=(cellOperands cs q).length)
    (table : (mem (l.frame+44)).val=a.after.descriptors) (params : (mem (l.frame+95)).val=l.parameters)
    (vertices : (lookup).frame.count ≤ a.p.report.vertices)
    (digits : argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s ≤ a.p.report.cubeWidth)
    (frameRoom : l.frame+101<a.after.start) (room : a.after.fresh<2^w)
    (idCap : ∀ i, a.id (((lookup).visits i).entry demand)<l.gadgets)
    (dim : l.parameters+l.gadgets ≤ 2^w) :
    let X := lookup
    let cells := cellOperands cs q
    let suffix := a.after.suffixFrame cells.length X.frame.count l.zeroAddr l.parameters
    let os := cells++suffix.packetOperands l.frame (a.cube.stop+1) (fun i => a.id ((X.visits i).entry demand))
    ∃ es t mt, Runs pub mac (.seq producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands) s mem es t mt ∧
      traceCost es ≤ selectedOperandsTicks X.frame.count X.frame.width ∧
      (∀ e∈es,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      DiagonalTallyMaterialize.supplied mt a.after.fresh a.after.descriptors os ∧
      (mt (l.frame+35)).val=os.length ∧ os.length ≤ a.after.bound.operands ∧
      (∀ k,operandReads a.after.descriptors os k → outsidePointers l.frame k ∧ k≠l.frame+34) ∧
      ∀ k,k<a.after.start → k≠l.frame+35 → mt k=mem k := by
  intro X cells suffix os
  have lits := a.literal_bounds
  have lower : banks.bankStart+banks.cells*banks.stride ≤ l.zeroAddr := by
    rw [bankStart,bankCount,bankStride,zeroAddr,lits.1]
  have oneLo : banks.bankStart ≤ a.cube.stop+1 := by rw [bankStart]; have := lits.1; omega
  have frameFields := prepared.frame
  change X.frame.resident (readings pub) (readings mem) at frameFields
  obtain ⟨ct,_,_,_,_,z,_,_,_⟩ := frameFields
  simp only [readings,frame] at ct z
  have addr : (mem (l.frame+47)).val=X.table := frame ▸ prepared.tableWord
  have dest : (mem (l.frame+71)).val=a.after.ids := frame ▸ prepared.dstWord
  have before (i : Fin X.frame.count) (r : Reference) (hr : r∈recipe (X.visits i).selector (X.visits i).vertex a.cube.b a.cube.s) :
      r.address (X.visits i).base l.zeroAddr (a.cube.stop+1)<a.after.start := by
    rw [zeroAddr]
    exact prepared.below i r hr
  have capacity (i : Fin X.frame.count) : l.parameters+a.id ((X.visits i).entry demand)<2^w :=
    (Nat.add_lt_add_left (idCap i) _).trans_le dim
  let frame' := {(a.after.packetFrame X.frame.count X.frame.triples X.frame.recipes l.zeroAddr (a.cube.stop+1)
    (Fintype.card (Vertex (a.cube.n+1)))) with width:=argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s}
  have correct : frame'=X.frame := by unfold frame'; rw [zeroAddr]; rfl
  have args := alloc.selectedOperands pub mac s mem X.visits a.id demand X.frame.triples X.frame.recipes (a.cube.stop+1)
    X.table frame vertices digits lower (by rw [zeroAddr]; omega) oneLo lits.2 report frameRoom room addr
    prepared.tableFit prepared.deck (zeroAddr ▸ prepared.zero) prepared.one prepared.banks before capacity
  exact args (by change frame'.resident _ _; rw [correct]; exact prepared.frame)
    (by change frame'.Fits _ _ _; rw [correct,←frame]; exact prepared.fits)
    (by change frame'.recipeAt _ _ _ _ _ _; rw [correct]; exact prepared.recipe)
    prepared.triples ⟨count,ct,table,dest,zeroAddr ▸ z,params⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedLookupReports
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Signed table IDs survive every actual local report assignment -/

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyAllocation DiagonalTallyMaterialize DiagonalTallyRAM

variable {w : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}

/-- A cell publishes its guessed tail inside its receive bank. All remaining
report writes start in the pre-task or later descriptor allocation. -/
theorem ReportAllocation.bank_or_pre (h : ReportAllocation pre post banks l cs q)
    (seg : ReportWrite) (hs : seg ∈ cellWrites cs q) :
    seg.address+seg.data.length ≤ banks.bankStart+banks.cells*banks.stride ∨ pre.start ≤ seg.address := by
  rcases cellWrites_range cs q seg hs with streams|⟨c,hc,r⟩
  · right
    have a : pre.start ≤ pre.limit := by rw [pre.footprint]; omega
    have b := h.preBefore
    have p : post.start ≤ post.packed := by
      simp only [AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]; omega
    have t : post.packed ≤ post.refs := by unfold AfterTasks.refs; omega
    have u : post.refs ≤ post.descriptors := by unfold AfterTasks.descriptors; omega
    simp only [cursorRange,h.initial,ReportWrite.within] at streams
    omega
  · obtain ⟨base,room⟩ := h.receiving c hc
    have ordinal := Nat.mul_le_mul_right banks.stride (h.bankNumber c hc)
    rw [Nat.succ_mul] at ordinal
    change c.external = banks.bankStart+c.number*banks.stride at base
    simp only [cellRange,ReportWrite.within,h.widths,h.supplement,h.counters,
      BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths] at r
    omega

/-- All reported assignments, including rows later rejected by their cells,
preserve each protected primary, incoming packet or fixed-deck operand. -/
theorem ReportAllocation.read_before_tasks (h : ReportAllocation pre post banks l cs q)
    {m : Memory w} {pub : Arg → Word w} {description : ℕ}
    (seed : PreparedReportInput pub m cs q description) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (r : Returns prepareCellReports pub mac s m) (addr : ℕ)
    (clear : addr ≠ l.frame+35) (early : addr<banks.bankStart ∨
      (banks.bankStart+banks.cells*banks.stride ≤ addr ∧ addr<pre.start)) :
    r.val.2.2 addr=m addr := by
  let E := assignedReportReturnEquiv seed mac s
  let rows := E.symm r
  let tape := (reportAssignmentEquiv cs).symm rows
  have same : cellsOfTape cs tape = rows.val := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply rows)
  have actual : ReportAllocation pre post banks l rows.val q := same ▸ h.tape _ _
  have image := (assignedReportReturnEquiv_spec seed mac s rows).2
  change readings (E (E.symm r)).val.2.2=_ at image
  rw [E.apply_symm_apply,prepareWrites_image] at image
  apply Fin.ext
  change readings r.val.2.2 addr=readings m addr
  rw [image]
  apply writes_outside
  intro seg hs
  rcases List.mem_append.mp hs with cell|last
  · have lo := actual.aboveBankStart seg cell
    have gap := actual.bank_or_pre seg cell
    omega
  · rcases List.mem_singleton.mp last with rfl
    change addr<l.frame+35 ∨ l.frame+35+1 ≤ addr
    omega

end DiagonalTallyCellReports

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM FiniteEvaluator DiagonalTallyAllocation DiagonalTallyCellReports
open RoutingISA.Evaluator BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    (a : Layout) (owner : Fin a.cube.header.d → ℕ) (team demand : ℕ)
    (A : Data a.cube.n a.cube.header.d a.cube.header.blocks a.cube.b a.cube.h a.cube.K a.cube.s)
local notation "X" => gadgetLookup a pub owner team demand A
local notation "deckEnd" => CubeConstants.arenaEnd a.cube.stop a.id

/-- At every actual report return the fixed cube ID, selected references, and
all their source words are the ones recovered on the original owned return. -/
theorem wordPrepared_on_reports (V : SignedPrep.Visits a.id pub mac s m)
    (H : OpenSuffix.Inputs)
    (prepared : CubePacket.WordPrepared X a.id pub V.owned.val.2.2)
    (packet : A.packetBase=a.cube.header.packetBase)
    (primary : (pub 0).val+112 ≤ a.cube.header.packetBase)
    (placement : OpenSuffix.Placement H a.cube a.before (pub 0).val (readings V.owned.val.2.2))
    (ready : OpenSuffix.Ready H (pub 0).val (readings V.owned.val.2.2) w)
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {banks : CellBanks.Layout} {description : ℕ}
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after banks l cs q)
    (frame : l.frame=(pub 0).val) (start : banks.bankStart=a.cube.cellBank)
    (count : banks.cells=a.cube.cells) (stride : banks.stride=a.cube.cellStride) :
    CubePacket.WordPrepared X a.id pub V.reports.val.2.2 := by
  have past : a.cube.stop ≤ deckEnd := by simp only [CubeConstants.arenaEnd,CubeConstants.idBase]; omega
  have locus {j : ℕ} (read : CubePacket.ReadAt X pub j) := gadgetLookup_readAt a pub owner team demand A packet read
  have controls := OpenSuffix.placed_words H a.cube a.before deckEnd X ready placement V.controls.property
    primary past a.constants_le_before (fun _ => locus)
  apply CubePacket.WordPrepared.transfer X prepared
  intro addr read
  refine Eq.trans (alloc.read_before_tasks seed mac _ V.reports addr ?_ ?_) (controls addr read)
  · rcases locus read with ⟨j,hj,rfl⟩ | h | h
    · simp only [CubePacket.frameWords,List.mem_cons,List.not_mem_nil,or_false] at hj
      omega
    · omega
    · have headEnd := alloc.frameBefore
      have banksEnd := a.literal_bounds.1
      omega
  · rcases locus read with ⟨j,hj,rfl⟩ | h | h
    · left
      have hr := alloc.frameBefore
      simp only [CubePacket.frameWords,List.mem_cons,List.not_mem_nil,or_false] at hj
      omega
    · exact Or.inl (start ▸ h.2)
    · right
      rw [start,count,stride,a.literal_bounds.1]
      exact ⟨h.1,h.2.trans_le a.constants_le_before⟩

end RoutingISA.SignedTaskArena

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyAllocation DiagonalTallyMaterialize DiagonalTallyRAM

variable {w : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {a : SignedTaskArena.Layout} {banks : CellBanks.Layout}
    (alloc : ReportAllocation a.before a.after banks l cs q)

include alloc

/-- Reads of a report operand occupy a receive bank, an allocated supplement
word, or a post-task descriptor word. None intersects the fragment tables. -/
theorem ReportAllocation.signedOperand_region (addr : ℕ) (read : operandReads q.descriptors (cellOperands cs q) addr)
    (start : banks.bankStart=a.cube.cellBank) (count : banks.cells=a.cube.cells) (stride : banks.stride=a.cube.cellStride)
    (zero : l.zeroAddr=a.cube.stop) :
    a.cube.cellBank ≤ addr ∧ (addr<a.fragments.start ∨ (a.fragments.limit≤addr ∧ addr<a.before.merged) ∨
      a.after.start≤addr) := by
  have cubeEnd := a.literal_bounds
  have zeroLo : banks.bankStart+banks.cells*banks.stride ≤ l.zeroAddr := by rw [start,count,stride,zero,cubeEnd.1]
  have zeroHi : l.zeroAddr<a.before.start := by rw [zero]; omega
  have loc := alloc.read_extent zeroLo zeroHi read
  have pp : a.after.start ≤ a.after.packed := by
    simp only [AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]; omega
  have base : a.fragments.limit=a.before.start := rfl
  have low : a.cube.stop < a.fragments.start := by
    change a.cube.stop < CubeConstants.arenaEnd a.cube.stop a.id
    simp only [CubeConstants.arenaEnd,CubeConstants.idBase]
    omega
  refine ⟨start ▸ loc.1,?_⟩
  rcases cell_reads_covered cs q addr read with ⟨seg,hs,lo,hi⟩|rfl
  · have disjoint := alloc.bank_or_pre seg hs
    rw [start,count,stride,cubeEnd.1] at disjoint
    rcases loc.2.1 with small|big <;> omega
  · omega

variable {m : Memory w} {pub : Arg → Word w} {description : ℕ}
    (seed : PreparedReportInput pub m cs q description) (mac : TeamOpcode.Macros w 8) (s : Bank w)

/-- The true guessed owned-cell report supplies the exact descriptor inputs
and their count on its returning memory, for every possible proposed report. -/
theorem receivedOperands (r : Returns prepareCellReports pub mac s m)
    (start : banks.bankStart=a.cube.cellBank) (count : banks.cells=a.cube.cells) (stride : banks.stride=a.cube.cellStride)
    (zeroAddr : l.zeroAddr=a.cube.stop) (zero : (m l.zeroAddr).val=0) (wpos : 0<w)
    (dim : l.parameters+l.gadgets ≤ 2^w) (width : l.countWidth ≤ w)
    (source : ∀ c∈cs, ∀ b∈c.bundles, ∀ p∈b.positions, p.parameter<2^w ∧ p.place<w) :
    let rr := cellsOfTape cs ((reportReturnEquiv seed mac s).symm r)
    supplied r.val.2.2 (cellEnd rr q) q.descriptors (cellOperands rr q) ∧
      (r.val.2.2 ((pub 0).val+35)).val=(cellOperands rr q).length := by
  let E := reportReturnEquiv seed mac s
  intro rr
  have lo : banks.bankStart+banks.cells*banks.stride ≤ l.zeroAddr := by rw [start,count,stride,zeroAddr,a.literal_bounds.1]
  have hi : l.zeroAddr<a.before.start := zeroAddr ▸ (Nat.le_add_right a.cube.stop 1).trans_lt a.literal_bounds.2
  have got := reportReturnEquiv_supplied alloc seed mac s (E.symm r) lo hi zero wpos dim width source
  have post := (reportReturnEquiv_spec seed mac s (E.symm r)).2.2
  change supplied (E (E.symm r)).val.2.2 _ _ _ at got
  change readings (E (E.symm r)).val.2.2=_ at post
  rw [E.apply_symm_apply] at got post
  refine ⟨got,?_⟩
  change readings r.val.2.2 ((pub 0).val+35)=_
  rw [seed.framePointer,post,Function.update_self]

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTagProgramRead
section
/-! # Pointwise reads of original private site programs on parallel and sorted tables -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Lineage

open Crossing Shortening PublicParallel Parallel DirectoryCircuit Diagonal.CellEntries
open scoped Classical

variable {D M np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Param Gadget : Type*}

/-- A local tagged table and the original private checker at this site
agree at each physically ordered input, with its independent original
choices fixed. Later retention adds forced words to the current bank. -/
def TagModel (N : Network D P bits) (rows : N.Edge ↪ Fin M) (ports : P ↪ Fin np) (v : N.Site)
    (p : Site.Lineage (Inherited.incoming N v)) (compatible : (Fin p.birth.work → Bool) → Prop)
    (tags : N.Tables (Entry Param Gadget)) (number : Gadget ↪ ℕ) : Prop :=
  ∀ z x, Nonempty (TagRead p.birth (p.retention.readInput (inputWords N rows ports v z x ∘ Fin.cast p.size))
    compatible (tags v z x) number)

/-- Reading the physically retained work yields the same tags and
occurrences as the birth program, including its forced staging suffixes. -/
theorem TagModel.current {N : Network D P bits} {rows : N.Edge ↪ Fin M} {ports : P ↪ Fin np} {v : N.Site}
    {p : Site.Lineage (Inherited.incoming N v)} {compatible : (Fin p.birth.work → Bool) → Prop}
    {tags : N.Tables (Entry Param Gadget)} {number : Gadget ↪ ℕ}
    (model : TagModel N rows ports v p compatible tags number) (loc : p.birth.Local) (z x) :
    Nonempty (TagRead p.program (inputWords N rows ports v z x ∘ Fin.cast p.size)
      (fun g => compatible (p.retention.original g)) (tags v z x) number) := by
  obtain ⟨h⟩ := model z x
  exact ⟨h.retained p.retention loc _⟩

/-- A child site's private input vector and its true tag agree on each
copy of a disjoint parallel input. The old row and port orders are reused. -/
theorem TagModel.parallel {copies : ℕ} (p : Fin copies → Pack D P bits (Entry Param Gadget))
    (rows : ∀ i, (p i).layout.Edge ↪ Fin M) (ports : P ↪ Fin np) (i : Fin copies) (v : (p i).layout.Site)
    (s : Site.Lineage (Inherited.incoming (p i).layout v)) (compatible : (Fin s.birth.work → Bool) → Prop)
    (number : Gadget ↪ ℕ) (h : TagModel (p i).layout (rows i) ports v s compatible (p i).table number) :
    let L := Packing.parallelPacks p
    TagModel L.layout (parallelName rows) (portRows copies ports) ⟨i,v⟩
      (s.castWidth (incoming_eq (fun j => (p j).layout) i v).symm) compatible L.table number := by
  intro L z x
  have atWord (k : Fin s.program.incoming) := parallel_inputWords (fun j => (p j).layout) rows ports i v z x
    (Fin.cast s.size k)
  exact (congrArg (fun word => Nonempty (TagRead s.birth (s.retention.readInput word) compatible
    (L.table ⟨i,v⟩ z x) number)) (funext atWord)).mpr (h _ _)

/-- Sorting the edge directory preserves the physical incoming words and
the original checker, with its full pointwise fiber. -/
theorem TagModel.dense (p : Pack D P bits (Entry Param Gadget)) (rows : p.layout.Edge ↪ Fin M)
    (ports : P ↪ Fin np) (v : p.layout.Site) (s : Site.Lineage (Inherited.incoming p.layout v))
    (compatible : (Fin s.birth.work → Bool) → Prop) (number : Gadget ↪ ℕ)
    (h : TagModel p.layout rows ports v s compatible p.table number) :
    let L := densePack p rows
    TagModel L.layout (CutCircuit.denseRows p.layout rows) ports v (s.castWidth (dense_incoming p.layout rows v).symm)
      compatible L.table number := by
  intro L z x
  have atWord (k : Fin s.program.incoming) := dense_inputWords p.layout rows ports v z x (Fin.cast s.size k)
  exact (congrArg (fun word => Nonempty (TagRead s.birth (s.retention.readInput word) compatible
    (L.table v z x) number)) (funext atWord)).mpr (h _ _)

end Packing.Inherited.Site.Lineage

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTagReadRetained
section
/-! # Pointwise tagged birth reads through a true retained crossing site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Lineage

open Crossing Shortening Shortening.CombiningStep Shortening.SeedIntervals Diagonal.CellEntries MvPolynomial
open private extendWires extendPorts from OAI.Computability.BorderVNP.PackedInheritedRoundValue
open scoped Classical

variable {D m ne nf np : ℕ} [NeZero D] {K E : Type} [Field K] [Field E] {Param Gadget : Type}
    (e : PaidIdentity K D m) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      eval₂Hom (Int.castRingHom E) y f = 0)
    {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (name : A → ℕ)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (v : p.layout.Site) (oldID : p.layout.Edge ↪ Fin ne)
    (nextID : (output e p bin perm positive first q).layout.Edge ↪ Fin nf) (ports : P ↪ Fin np)

local notation3 "net" => (output e p bin perm positive first q).layout
local notation3 "cuts" => Layer.orderedCuts p oldID ports v e bin perm name positive first q nextID

/-- The lineage physically retained by the interval allocator, with its
birth checker and the real stable order of clipped cable and port words. -/
noncomputable def orderedLayer (s : Lineage (Inherited.incoming p.layout v)) :
    Lineage (Inherited.incoming net (.inl v)) :=
  ⟨s.birth,s.program.retain (Inherited.incoming net (.inl v)) cuts,
    orderedRetention e p bin perm name positive first q v oldID nextID ports s.retention s.size,rfl⟩

set_option maxHeartbeats 1500000 in
/-- Retaining a site preserves the exact birth work and occurrence counts
on every locally supplied successor cable and port word. The reference-field
layout is used also when the newly inserted factors are specialized to a
different characteristic. -/
theorem TagModel.orderedLayer (s : Lineage (Inherited.incoming p.layout v))
    (compatible : (Fin s.birth.work → Bool) → Prop) (tags : p.layout.Tables (Entry Param Gadget))
    (pos : e.Entry → Gadget) (number : Gadget ↪ ℕ)
    (old : TagModel p.layout oldID ports v s compatible tags number) :
    TagModel net nextID ports (.inl v) (orderedLayer e p bin perm name positive first q v oldID nextID ports s)
      compatible (roundTags ⟨p.layout,tags⟩ bin perm (e.specialize y hy) pos positive first q).table number := by
  intro z x
  let v' : (net).Site := .inl v
  let wires := extendWires net v' z
  let exterior := extendPorts net v' x
  have hz : (fun u : Incident net v' => wires u.val) = z := by
    funext u j
    exact dite_eq_left u.property
  have hx : (fun u : Attached net v' => exterior u.val) = x := by
    funext u j
    exact dite_eq_left u.property
  let source := oldWireWords e p bin perm positive first q wires v
  let outside := oldPortWords p exterior v
  have inputs := layerRead_inputs e p bin perm positive first q v oldID nextID ports wires exterior
  have tag := old_tagged_read e p bin perm positive first q tags pos wires exterior v
  change (roundTags ⟨p.layout,tags⟩ bin perm (e.specialize y hy) pos positive first q).table v'
    (fun u => wires u.val) (fun u => exterior u.val) = tags v source outside at tag
  change inputWords net nextID ports v' (fun u => wires u.val) (fun u => exterior u.val) ∘
    layerRead e p bin perm positive first q v oldID nextID ports = inputWords p.layout oldID ports v source outside at inputs
  rw [hz,hx] at inputs
  have localTag := (congrArg₂ (fun (a : ∀ u : Incident net v', Fin ((net).width u.val) → Bool)
    (b : ∀ u : Attached net v', Fin (bits u.val) → Bool) =>
      (roundTags ⟨p.layout,tags⟩ bin perm (e.specialize y hy) pos positive first q).table v' a b) hz hx).symm.trans tag
  have full := congrArg (fun word => s.retention.readInput (word ∘ Fin.cast s.size)) inputs
  exact (congrArg₂ (fun w t => Nonempty (TagRead s.birth w compatible t number)) full localTag).mpr (old source outside)

end Packing.Inherited.Site.Lineage

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTaggedProgramModels
section
/-! # Original work predicates along the actual embeddings of retained sites -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Programs

open Crossing Diagonal.CellEntries

/-- A birth work vector in common numerical coordinates, zero after
its physical end. This permits the same original predicate to follow
an old site through changes of its incident-word type. -/
def extendWork {n : ℕ} (bits : Fin n → Bool) (j : ℕ) : Bool := if h : j<n then bits ⟨j,h⟩ else false

/-- A retained site checks the predicate of its own original source.
Sites freshly inserted outside the injection have no original private
choice to compare. -/
def carryPred {A B : Type*} (host : A ↪ B) (p : A → (ℕ → Bool) → Prop) (v : B) (bits : ℕ → Bool) : Prop :=
  ∀ u, host u = v → p u bits

theorem carryPred_old {A B : Type*} (host : A ↪ B) (p : A → (ℕ → Bool) → Prop) (v : A) (bits : ℕ → Bool) :
    carryPred host p (host v) bits ↔ p v bits :=
  ⟨fun h => h v rfl,fun h _ eq => host.injective eq ▸ h⟩

theorem carryPred_new {A B : Type*} (host : A ↪ B) (p : A → (ℕ → Bool) → Prop) {v : B}
    (fresh : ∀ u, host u ≠ v) (bits : ℕ → Bool) : carryPred host p v bits := fun u hu => (fresh u hu).elim

/-- Composing two real site injections carries exactly the same
independent birth choices as the two stages in sequence. -/
theorem carryPred_trans {A B C : Type*} (f : A ↪ B) (g : B ↪ C) (p : A → (ℕ → Bool) → Prop) :
    carryPred g (carryPred f p) = carryPred (f.trans g) p := by
  funext c b
  apply propext
  exact ⟨fun h u e => h (f u) e u rfl,fun h v eq u e => h u ((congrArg g e).trans eq)⟩

variable {D M np : ℕ} {P : Type} [Fintype P] {width : P → ℕ} {Param Gadget : Type*}

/-- The program installed at every site models the full tagged fiber at
all local inputs. The supplied predicates fix precisely the original
bottom-grid private bits. -/
def TagModels (N : Network D P width) (rows : N.Edge ↪ Fin M) (ports : P ↪ Fin np)
    (progs : Site.Programs N) (tags : N.Tables (Entry Param Gadget)) (number : Gadget ↪ ℕ)
    (pred : N.Site → (ℕ → Bool) → Prop) : Prop :=
  ∀ v, Site.Lineage.TagModel N rows ports v (progs v) (fun g => pred v (extendWork g)) tags number

end Packing.Inherited.Site.Programs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalStageBirthTags
section
/-! # Pointwise tags of the actual newly installed private programs at a dense stage -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.DenseReplay

open Cover Crossing Shortening Adaptive CombiningStep StaticRows Packing Packing.Inherited PackedHistoryCircuit.Normalized
open Packing.InheritedProfile Packing.BankSite
open scoped Classical

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

variable {D m k d next exp : ℕ} [NeZero D] {P I K B E : Type} [Fintype P] [Fintype I] [Fintype B]
    [Field K] [Field E] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    {Team Param Gadget : Type} [Fintype Team] [Fintype Param]
    (s : Stage m B next child) (input : ∀ j, Tracked Team Param Gadget exp (child j).pack.layout)
    (e : PaidIdentity K D m) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ) (q : s.Index e)
    (old : ∀ j, Site.Programs (child j).pack.layout)
    {ns ne np : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns)
    (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne) (portID : (Fin k × P) ↪ Fin np)
    (seedName : ((I → Deck (next+1)) × B) → ℕ)

local notation3 "G₀" => (s.result e q).pack.layout
local notation3 "tags₀" => (stageOutput s input e y hy pos q).tags
local notation3 (prettyPrint := false) "programs₀" => s.privatePrograms e q old siteID edgeID portID seedName (num ∘ pos)

/-- All three kinds of fresh sites have their true sparse observation fiber on the
same sorted stage and histogram as the specialized tagged history. -/
theorem stage_birth_tagModel (a : (I → Deck (next+1)) × B) (v : TemplateSite e) :
    Site.Lineage.TagModel G₀ edgeID portID (.inr ⟨a,v⟩) (programs₀ (.inr ⟨a,v⟩))
      (fun _ => True) tags₀ num := by
  rcases v with ⟨⟩ | t | ⟨i,v⟩
  · intro z x
    let aux := workAt e s.input s.label s.perm s.orient (0,false) q
    let site := originSite e s.input s.label s.perm s.orient (0,false) q a siteID edgeID portID
    apply guard_tag_read G₀ (.inr ⟨a,.inl ()⟩) aux edgeID portID site rfl rfl
      (profile_noLoop e s.input s.label s.perm s.orient (0,false) q a (.inl ()))
      (s.result e q).pack.table (originWork e s.input s.label s.perm s.orient (0,false) q a siteID edgeID portID)
      (origin_observe e s.input s.label s.perm s.orient (0,false) q a siteID edgeID portID) z x _ num
    exact guard_agrees _
  · intro z x
    let aux := workAt e s.input s.label s.perm s.orient (0,false) q
    let site := terminalSite e s.input s.label s.perm s.orient (0,false) q a siteID edgeID portID seedName t
    apply guard_tag_read G₀ (.inr ⟨a,.inr (.inl t)⟩) aux edgeID portID site rfl rfl
      (profile_noLoop e s.input s.label s.perm s.orient (0,false) q a (.inr t))
      (s.result e q).pack.table (terminalWork e s.input s.label s.perm s.orient (0,false) q a siteID edgeID portID seedName t)
      (fun ext bank => terminal_observe e s.input s.label s.perm s.orient (0,false) q a siteID edgeID portID ext bank seedName t)
      z x _ num
    exact guard_agrees _
  · intro z x
    let src : Pack D (Fin k × P) (fun p => bits p.2) (Entry Param Gadget) :=
      ⟨s.input.layout,(ordered s input).tags⟩
    exact PaidSite.tag_read e src s.input.table s.label s.perm s.orient (0,false) q pos num a i v edgeID portID z x

end Diagonal.CellEntries.DenseReplay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalStageTagModels
section
/-! # Complete pointwise tagged models of a physically normalized crossing stage -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Lineage

open Crossing Diagonal.CellEntries

/-- Equal numerical sparse edge names give exactly the same physical input
and tagged work predicate, even when the capacity is presented differently. -/
theorem TagModel.numbered {D m n np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Param Gadget : Type*}
    (N : Network D P bits) (old : N.Edge ↪ Fin m) (new : N.Edge ↪ Fin n) (ports : P ↪ Fin np) (v : N.Site)
    (p : Lineage (Inherited.incoming N v)) (compatible : (Fin p.birth.work → Bool) → Prop)
    (t : N.Tables (Entry Param Gadget)) (number : Gadget ↪ ℕ) (cap : n=m) (rows : ∀ z, (new z).val=(old z).val)
    (model : TagModel N old ports v p compatible t number) : TagModel N new ports v p compatible t number := by
  subst n
  obtain rfl : new=old := DFunLike.ext _ _ fun z => Fin.ext (rows z)
  exact model

/-- Pointwise equivalent predicates select identical original private work. -/
theorem TagModel.congrPred {D m np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Param Gadget : Type*}
    {N : Network D P bits} {rows : N.Edge ↪ Fin m} {ports : P ↪ Fin np} {v : N.Site}
    {p : Lineage (Inherited.incoming N v)} {pred next : (Fin p.birth.work → Bool) → Prop}
    {tags : N.Tables (Entry Param Gadget)} {number : Gadget ↪ ℕ}
    (old : TagModel N rows ports v p pred tags number) (eq : ∀ g, pred g ↔ next g) :
    TagModel N rows ports v p next tags number :=
  (funext fun g => propext (eq g)) ▸ old

end Packing.Inherited.Site.Lineage

namespace Diagonal.CellEntries.DenseReplay

open Cover Crossing Shortening Adaptive PublicParallel Packing Packing.Inherited PackedHistoryCircuit.Normalized
open Diagonal.ExternalSew Site.Programs
open scoped Classical

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

variable {D m k d next exp : ℕ} [NeZero D] {P I K B E : Type} [Fintype P] [Fintype I] [Fintype B]
    [Field K] [Field E] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    {Team Param Gadget : Type} [Fintype Team] [Fintype Param]
    (s : Stage m B next child) (input : ∀ j, Tracked Team Param Gadget exp (child j).pack.layout)
    (e : PaidIdentity K D m) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ) (q : s.Index e)
    (old : ∀ j, Site.Programs (child j).pack.layout)
    {ns ne np cap : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns)
    (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (seed : ((I → Deck (next+1)) × B) → ℕ) (rows : ∀ j, (child j).pack.layout.Edge ↪ Fin cap)
    (hcap : s.rowCount=k*cap) (hslot : ∀ z, (s.slot z).val = (parallelName rows z).val)
    (pred : ∀ j, (child j).pack.layout.Site → (ℕ → Bool) → Prop)
    (models : ∀ j, TagModels (child j).pack.layout (rows j) port (old j) (input j).tags num (pred j))

local notation3 "ports" => Parallel.portRows k port
local notation3 "tagged" => (fun j : Fin k => (⟨(child j).pack.layout,(input j).tags⟩ : Pack D P bits (Entry Param Gadget)))
local notation3 "before" => CutCircuit.denseRows (raw child).layout s.slot

omit [Field K] in
include hcap hslot models in
/-- The physically ordered input carries the old birth program at each
child vertex, with the same prescribed independent choices. -/
theorem ordered_tagModel (i : Fin k) (v : (child i).pack.layout.Site) :
    Site.Lineage.TagModel s.input.layout before ports ⟨i,v⟩ ((old i v).castWidth (s.input_incoming i v).symm)
      (fun g => pred i v (extendWork g)) (ordered s input).tags num := by
  let p := old i v
  let parallel := parallelPacks tagged
  let t := p.castWidth (Parallel.incoming_eq (fun j => (child j).pack.layout) i v).symm
  let test := fun (g : Fin p.birth.work → Bool) => pred i v (extendWork g)
  have h := Site.Lineage.TagModel.parallel tagged rows port i v p test num (models i v)
  have atRows := Site.Lineage.TagModel.numbered parallel.layout (parallelName rows) s.slot ports ⟨i,v⟩ t test parallel.table
    num hcap hslot h
  exact Site.Lineage.TagModel.dense parallel s.slot ports ⟨i,v⟩ t test num atRows

include hcap hslot models in
/-- The entire actual stage, before the second dense save, preserves the
pointwise signed observation fiber on the specialized tags. Only retained
old sites carry independent bottom-work predicates. -/
theorem stage_tagModels :
    TagModels (s.result e q).pack.layout edgeID ports
      (s.privatePrograms e q old siteID edgeID ports seed (num ∘ pos)) (stageOutput s input e y hy pos q).tags num
      (carryPred (normalizedStage e s q).site (fun v => pred v.1 v.2)) := by
  intro v
  rcases v with v | ⟨a,v⟩
  · let prior := (old v.1 v.2).castWidth (s.input_incoming v.1 v.2).symm
    have hm := ordered_tagModel s input num old port rows hcap hslot pred models v.1 v.2
    have src := Site.Lineage.TagModel.orderedLayer e y hy s.input s.label s.perm seed s.orient (0,false) q v before
      edgeID ports prior (fun g => pred v.1 v.2 (extendWork g)) (ordered s input).tags pos num hm
    exact Site.Lineage.TagModel.congrPred src (fun g =>
      (carryPred_old (normalizedStage e s q).site (fun u => pred u.1 u.2) v (extendWork g)).symm)
  · have src := stage_birth_tagModel s input e y hy pos num q old siteID edgeID ports seed a v
    exact Site.Lineage.TagModel.congrPred src (fun g => ⟨fun _ =>
      carryPred_new (normalizedStage e s q).site _ (fun _ eq => Sum.inl_ne_inr eq) (extendWork g),fun _ => True.intro⟩)

end Diagonal.CellEntries.DenseReplay

end BorderVNP
end Computability
end OAI
end
