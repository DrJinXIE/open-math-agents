-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0075
import OAI.Fused.W0079
import OAI.Fused.W0076
import OAI.Computability.BorderVNP.DiagonalNativeSparseValues
import OAI.Fused.W0087
import OAI.Fused.B0312
import OAI.Fused.W0074
import OAI.Fused.W0048
import OAI.Fused.W0039
import OAI.Fused.W0010
import OAI.Fused.W0018a
import OAI.Fused.B0371x1b
import OAI.Fused.B0321x1
import OAI.Fused.W0077
import OAI.Fused.W0080
import OAI.Fused.W0084
import OAI.Fused.W0046
import OAI.Fused.W0051
import OAI.Fused.W0071

-- SOURCE OAI.Computability.BorderVNP.DiagonalTimedSiteColumns
section
/-! # All live reader columns on the single sewn startup and its real clock -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamScales TeamSite
open Branch Crossing MvPolynomial TeamContraction TeamContraction.ProcessorSlots
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {common : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch common} [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
variable {R r mult tally w pins e m g : ℕ} {Q Γ : Type} [Fintype Q] {α ξ : ℝ}
variable (reader : ChosenReader chart (R+1) r mult tally w pins)
variable (eval : Code) (lib : Fin 8 → Macro Q Γ m g) (mark : Fin 8 → Γ)
local notation "P" => Code.program (withStartup eval)
local notation "physical" => TimedProcessor.machine P lib mark
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pins
local notation "l" => link ξ (R+1) (k+1)
local notation "a" => freeWidth physical α 32 64 r w (k+1)
local notation "off" => adviceOffsetWith physical r 32 64 w (k+1)
variable (geo : Scale (TimedProcessor.machine (withStartup eval).program lib mark) ((withStartup eval).slots+1) 64 32 α ξ r (k+1) R w e)
variable (L : Routing.WireLayout (R+1) r (link ξ (R+1) (k+1)))
local notation "arena" => reader.startupArenaWith (n:=(k+1)) (reg:=64) physical a l L.header
variable (valuation entry totals : Fin (R+1) → ℕ) (extension : Fin (R+1) → Fin 81 → Word w)
local notation "place" => fun u : Fin (R+1) => ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extension u)
local notation "pack" => fun u : Fin (R+1) => reader.packetAt (place u)
variable (D : Packing.Directory.Layout) (boot geom : GeometryAdvice.Stripe)
variable (bootBits geomBits : Fin (R+1) → List Bool) (strings : Fin D.entries → Fin D.description → Bool)


open CellEntries ResiduePins ResidueIndex ResidueBox

local notation "pdim" => pairedTableParameters (k+1) s
local notation3 (prettyPrint := false) "live" j => (boxPinCodec pdim reader.rankFits reader.boxFits).encode j
local notation3 (prettyPrint := false) "mac" => TeamSiteEvents.macros lib ((k+1)^25+1)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
/-- Split every reader column into its unit and positive branches on the very
same installed field packet. The real boot fits its native cutoffs, and every
exterior rejected by a team header check has zero joint positive contribution.
The remaining-index expression uses exactly the sewn parse tape. -/
theorem ChosenReader.jointSiteColumns (modes : AllocatedPacketModes eval lib mark geo L.header reader.packetBitCount pack)
    (ready : AllocatedPacketReady eval lib mark geo L.header reader.packetBitCount pack)
    (rejects : AllocatedPacketRejects eval lib mark geo L.header reader.packetBitCount pack)
    (extra : Fin (R+1) → Arg → Word w) (regs : Fin (R+1) → Bank w)
    (advice : Fin (R+1) → Fin r → Bool) (free : Fin (R+1) → Fin r → Fin a → Bool) :
    let S := TimedProcessor.scaleData P lib mark geo extra regs advice free
    let T := reader.startupSitesWith physical P S place geo.fits D boot geom bootBits geomBits strings L.header
    let G := SewnTape.wiring (k:=k) (regs:=64) (w:=w) (ec:=e) (width:=w+1) physical geo.fits
      (T.enrichedFree physical P (k+1) e l) indexWidth
    let args := fun u => (arena).unitAddresses off (pack u)
    (∀ u, let ad := args u
      ad.Fitted G u (pack u) (T.publicWords u) off ∧
      packetUnitBudget ad.advice.count w (G.transferFrame u ad.header ad.dst)
        (G.pinLayout u ad.ibase ad.hbase ad.starbase) ≤ T.limit.val) ∧
    ∀ j : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin pdim) (chart.pinRadius (R+1) r),
      signedContraction G.slot (live j) = (if (live j)=(live reader.star) then 1 else 0)+
        ∑ ext, ∏ u, positiveMaskedNativeValue G eval mac T.publicWords T.registers args (live j)
          T.limit.val T.burst.val ((k+1)^25) ext u ∧
      ∀ ext, ¬ PositiveExterior G args (live j) w ext →
        (∏ u, positiveMaskedNativeValue G eval mac T.publicWords T.registers args (live j)
          T.limit.val T.burst.val ((k+1)^25) ext u)=0 := by
  intro S T G args
  have ok := reader.sewn_startup_checks eval lib mark geo L valuation entry totals extension D boot geom bootBits
    geomBits strings ready rejects extra regs advice free
  refine ⟨ok.1,fun j => ⟨?_,ok.2 (live j)⟩⟩
  exact reader.sewn_startup_modes eval lib mark geo L valuation entry totals extension D boot geom bootBits geomBits
    strings modes extra regs advice free (live j)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPhysicalSparseReportRead
section
/-! # Identifying the signed report recovered by the native sparse packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyAllocation CellSparse CellSparse.Packet
open private record_append from OAI.Fused.B0235x1

/-- Decode an arbitrary actual sparse-report return at its native ordinal.
Both the counters and the raw digits refer to this very returning state. -/
theorem returned_report_binding {w description : ℕ} {l : ReportLayout}
    {cs : List (ReportCell l)} {q : ReportCursor} {pub : Arg → Word w} {m : Memory w}
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    (alloc : ReportAllocation pre post banks l cs q) (seed : PreparedReportInput pub m cs q description)
    {mac : TeamOpcode.Macros w 8} {s : Bank w} (r : Returns prepareCellReports pub mac s m) :
    let rows := ((assignedReportReturnEquiv seed mac s).symm r).val
    ∀ i : Fin rows.length, rows[i.val].BindingReadback
      ((rows.take i.val).foldl (fun a c => c.after a) q) (readings r.val.2.2) := by
  intro rows i
  have actual := assignedReportReturn_bindingReadback alloc seed mac s ((assignedReportReturnEquiv seed mac s).symm r) i
  rwa [Equiv.apply_symm_apply] at actual

/-- On a shared returned report RAM, the sparse cell's entire physical
suffix is the sampled count and use string, including unused zero digits. -/
theorem ReportCell.BindingReadback.sparseTail {w : ℕ} {mem : Memory w} {l : ReportLayout}
    {report : ReportCell l} {cursor : ReportCursor}
    (readback : report.BindingReadback cursor (readings mem))
    {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {data : ℕ → ℕ → Bool} {i : ℕ}
    (c : FragmentRows.SparseCell a f mem data i) (global : c.number.val=report.number)
    (tailBase : a.before.tailWidths=l.tailWidths)
    (bank : readings mem (f.host.cells+2*c.number.val+1)=report.external)
    (supply : readings mem (f.supplied+c.number.val)=report.supplied) : c.tail=report.bits := by
  have len := c.tailLength
  rw [tailBase,global,readback.width] at len
  have same : c.tail.length=report.bits.length := len.symm.trans report.bits_length.symm
  apply List.ext_getElem same
  intro j hj hj'
  have observed := readback.bits ⟨j,by simpa using hj'⟩
  have physical := c.reports j hj
  rw [bank,supply] at physical
  rw [List.getElem_map] at observed
  have flags : c.tail[j].toNat=report.bits[j].toNat := physical.symm.trans observed
  cases h : c.tail[j] <;> cases h' : report.bits[j] <;> simp_all

/-- Recover the binding rows from the native supplement source and its two
published counters. The decoder uses only the builder's input memory. -/
def readBindingRows (mem : ℕ → ℕ) (supp ctr : ℕ) : List Record :=
  let fields := List.ofFn (fun j : Fin (mem (ctr+1)) => mem (supp+j.val))
  ((list readRecord (mem ctr :: fields)).map Prod.fst).getD []

/-- Read the actual source record sequence before the task builder splices
it onto a private directory. No prior decoded record sequence is required. -/
theorem ReportCell.SupplementStored.readBindingRows {l : ReportLayout} {c : ReportCell l}
    {q : ReportCursor} {mem : ℕ → ℕ} (stored : c.SupplementStored q mem) :
    readBindingRows mem (l.supplement+c.number*l.supplementStride) (l.counters+2*c.number) =
      bindingRows c.bundles (c.localStart q) := by
  let rs := bindingRows c.bundles (c.localStart q)
  obtain ⟨resident,recordCount,wordCount⟩ := stored
  have fields : List.ofFn (fun j : Fin (mem (l.counters+2*c.number+1)) =>
      mem (l.supplement+c.number*l.supplementStride+j.val)) = rs.flatMap record := by
    apply List.ext_getElem (by simpa only [List.length_ofFn] using wordCount)
    intro j hj hr
    rw [List.getElem_ofFn]
    exact resident ⟨j,hr⟩
  have parsed : list readRecord (rs.length :: rs.flatMap record) = some (rs,[]) := by
    simpa only [fieldList,List.append_nil] using list_append record readRecord record_append rs []
  change DiagonalTallyCellReports.readBindingRows _ _ _=rs
  unfold DiagonalTallyCellReports.readBindingRows
  rw [fields,recordCount]
  change ((list readRecord (rs.length :: rs.flatMap record)).map Prod.fst).getD [] = rs
  rw [parsed]
  rfl

/-- Uniqueness of the variable-length record sequence in the real typed
packet. Actual record and word counts are separate native address fields. -/
private theorem records_eq {xs ys : List Record} (count : xs.length=ys.length)
    (body : xs.flatMap record=ys.flatMap record) : xs=ys := by
  let d (rows : List Record) : Directory := ⟨[],rows,[]⟩
  have equal : words (d xs) 0=words (d ys) 0 := by simp [words,d,fieldList,count,body]
  have decoded := congrArg parse equal
  rw [parse_words,parse_words] at decoded
  exact congrArg (fun p : ℕ × Directory => p.2.records) (Option.some.inj decoded)

/-- The supplement retained through the true argument-building prefix
contains exactly the ordered bindings written by the chosen report. -/
theorem ReportCell.SupplementStored.mergeRows {w table controls i : ℕ} {Slot : Type}
    {o : CellPacket.Supplement.Batch.Owned Slot} {m : Memory w}
    {l : ReportLayout} {c : ReportCell l} {q : ReportCursor}
    (saved : c.SupplementStored q (readings m))
    (merge : Evaluator.ScheduleClock.MergeFields o table controls i m)
    (counter : o.layout.counters=l.counters+2*c.number)
    (source : o.layout.supplement=l.supplement+c.number*l.supplementStride) :
    o.extra=bindingRows c.bundles (c.localStart q) := by
  obtain ⟨bits,rc,wc⟩ := saved
  have count := merge.privateCount
  have len := merge.privateWords
  rw [counter,rc] at count
  rw [counter,wc] at len
  apply records_eq count.symm
  apply List.ext_getElem len.symm
  intro j hj hj'
  have first := merge.original.supp ⟨j,hj⟩
  rw [source] at first
  exact first.symm.trans (bits ⟨j,hj'⟩)

end DiagonalTallyCellReports

namespace Diagonal.ExternalSew.Fragments

open VPVNP.BurstRAM Crossing Packing Packing.Directory Packing.CellAddresses Packing.Inherited
open RoutingISA RoutingISA.SparseExterior RoutingISA.CompactMachine Cube.Physical CellSparse
open DiagonalTallyCellReports
open scoped Classical

variable {D R r literalWidth link V g m n entries desc w : ℕ}
variable (arena : SignedTaskArena.Layout) (N : Network D (FreeBlock R V) (fun _ => g))
variable (cell : N.Site → Fin arena.fragments.cells) (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin n)
variable (head base : ℕ) (old returned : Memory w)
local notation "f" => FragmentRows.Layout.fromFrame head (readings returned)
variable (fits : (FragmentRows.Layout.fromFrame head (readings returned)).Fits w (readings returned))
variable (cells : arena.fragments.cells=(FragmentRows.Layout.fromFrame head (readings returned)).cells)
variable (rows : CableRows N cell edgeID portID (FragmentRows.Layout.fromFrame head (readings returned)).host (readings returned))
variable (hg : 0<g) (room : r*(2*literalWidth+R*link) ≤ V*g) (pp lp : ℕ → ℕ × ℕ)
variable (place : LivePlacement N cell edgeID portID lp)
local notation "supplied" => (fun c : ℕ => (readings returned) (FragmentRows.Layout.supplied f+c))
variable (counts : ∀ c, (readings returned) ((FragmentRows.Layout.fromFrame head (readings returned)).supplied+c.val)=suppliedSize N cell c)
variable (privateAfter : ∀ j : Fin entries, (readings returned) ((FragmentRows.Layout.fromFrame head (readings returned)).supplied+(pp j.val).1) ≤ (pp j.val).2)
variable (input : FreePort R r literalWidth → Bool) (ends : Bool → LiveBit N cell → Bool)
local notation "bank" => fillFree hg room input (fun _ => false)
local notation "data" => endData N cell edgeID portID bank ends
local notation "dir" => freeDirectory R r literalWidth link V g entries desc
local notation "published" => readings (Directory.ISA.publish old head base (Packing.Directory.Layout.directory dir pp lp))

include rows place counts privateAfter in
/-- The compact source attached to an actual native cell restores its routed
bank followed by exactly the bits selected by the physical report scan. -/
theorem owned_report_values {ordinal : ℕ} (c : FragmentRows.SparseCell arena f returned data ordinal)
    {l : ReportLayout} (report : ReportCell l) (cursor : ReportCursor)
    (readback : report.BindingReadback cursor (readings returned))
    (global : c.number.val=report.number) (tailBase : arena.before.tailWidths=l.tailWidths)
    (external : (readings returned) ((f).host.cells+2*c.number.val+1)=report.external)
    (width : (readings returned) ((f).supplied+c.number.val)=report.supplied)
    (original : readings old (head+8)=base) (apart : head+9 < base)
    (rowRoom : ((dir).directory pp lp).length < 2^w)
    (words : ∀ i : Fin ((dir).directory pp lp).length, ∀ x ∈ ((dir).directory pp lp)[i.val].words, x<2^w)
    (ptr : (readings returned) (head+8)=published (head+8)) (num : (readings returned) (head+9)=published (head+9))
    (kept : ∀ addr, base ≤ addr → addr < base+7*((dir).directory pp lp).length → (readings returned) addr=published addr) :
    (c.owned (fit:=fits) (cells:=cells)).field.values =
      List.ofFn (Placement.endSupply N cell c.number edgeID portID bank ends) ++ report.bits := by
  have actual := emitted_owned_values (entries:=entries) (desc:=desc) arena N cell edgeID portID head base old (readings returned)
    fits cells rows hg room pp lp place counts privateAfter input ends c.number
    ((readings returned) ((f).host.cells+2*c.number.val+1)) c.tail original apart rowRoom words ptr num kept c.ordered
  exact actual.trans (congrArg (List.append _) (readback.sparseTail c global tailBase external width))

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedSparseCell
section
/-! # Sparse cell launch from the actual returned weighted-use report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyAllocation
open scoped Classical

private theorem six_at {l : ReportLayout} (m : ℕ → ℕ) (cs : List (ReportCell l)) (base : ℕ)
    (input : CellPacket.WordsAt m base (cs.flatMap ReportCell.headerWords)) (i : Fin cs.length) :
    CellPacket.WordsAt m (base+6*i.val) cs[i.val].headerWords := by
  induction cs generalizing base with
  | nil => exact i.elim0
  | cons c tail ih =>
    change CellPacket.WordsAt m base (c.headerWords++tail.flatMap ReportCell.headerWords) at input
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using input.left
    · have rest := ih (base+c.headerWords.length) input.right j
      have len : c.headerWords.length=6 := rfl
      simpa only [List.getElem_cons_succ,Fin.val_succ,len,Nat.mul_succ,Nat.add_assoc,
        Nat.add_left_comm,Nat.add_comm] using rest

/-- A genuine report return preserves the initial six-word header of every
owned cell, in its original team-local ordinal. -/
theorem returned_report_header {w description : ℕ} {l : ReportLayout} {cs : List (ReportCell l)}
    {q : ReportCursor} {pub : Arg → Word w} {m : Memory w} {mac : TeamOpcode.Macros w 8} {s : Bank w}
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    (alloc : ReportAllocation pre post banks l cs q) (seed : PreparedReportInput pub m cs q description)
    (input : CellPacket.WordsAt (readings m) l.headers (cs.flatMap ReportCell.headerWords))
    (r : Returns prepareCellReports pub mac s m) (i : Fin cs.length) :
    let rows := (assignedReportReturnEquiv seed mac s).symm r
    CellPacket.WordsAt (readings r.val.2.2) (pre.six+6*i.val)
      (rows.val[i.val]'(i.isLt.trans_eq rows.length.symm)).headerWords := by
  intro rows
  let e := assignedReportReturnEquiv seed mac s
  let tape := (reportAssignmentEquiv cs).symm rows
  have same : cellsOfTape cs tape=rows.val := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply rows)
  have alloc' : ReportAllocation pre post banks l (cellsOfTape cs tape) q := alloc.tape _ _
  rw [same] at alloc'
  have image := (assignedReportReturnEquiv_spec seed mac s rows).2
  rw [show assignedReportReturnEquiv seed mac s rows=r from e.apply_symm_apply r,prepareWrites_image] at image
  have head := six_at (readings m) cs l.headers input i
  rw [alloc.headers] at head
  have saved := congrArg ReportCell.headerWords (rows.row_eq i)
  rw [ReportCell.withTape_headerWords] at saved
  rw [saved]
  intro j
  have hj : j.val<6 := j.isLt
  have hi := i.isLt.trans_le alloc.owned_le
  have band : pre.merged≤pre.six ∧ pre.six+6*pre.bound.cells≤pre.limit := by
    simp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four]
    omega
  have last : post.start≤post.packed := by
    simp only [AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]
    omega
  have frame : l.frame+35<pre.six := by
    have := alloc.frameBefore
    have := alloc.bankBefore
    simp only [BeforeTasks.six,BeforeTasks.four,BeforeTasks.merged,BeforeTasks.counters,
      BeforeTasks.supplement,BeforeTasks.tailWidths]
    omega
  rw [image]
  refine (writes_outside _ _ _ ?_).trans (head j)
  intro z hz
  rw [prepareWrites,List.mem_append] at hz
  rcases hz with yes|yes
  · rcases alloc'.outsideMiddle z yes with lo|upper
    · exact Or.inr (lo.trans (by omega))
    · exact Or.inl (by have := alloc.preBefore; omega)
  · obtain rfl := List.mem_singleton.mp yes
    exact Or.inr (by change l.frame+35+1 ≤ pre.six+6*i.val+j.val; omega)

/-- Construct the original compact sparse row on the scanner's own returned
memory, at its actual global ordinal. Its suffix is chosen by the native
execution. The initial record header supplies both six-word fields. -/
noncomputable def sparseCellOfReportReturn {w description : ℕ} {l : ReportLayout} {cs : List (ReportCell l)}
    {q : ReportCursor} {pub : Arg → Word w} {m : Memory w} {mac : TeamOpcode.Macros w 8} {s : Bank w}
    (a : SignedTaskArena.Layout) (banks : CellBanks.Layout) (f : FragmentRows.Layout) (data : ℕ → ℕ → Bool)
    (alloc : ReportAllocation a.before a.after banks l cs q) (seed : PreparedReportInput pub m cs q description)
    (input : CellPacket.WordsAt (readings m) l.headers (cs.flatMap ReportCell.headerWords))
    (r : Returns prepareCellReports pub mac s m) (i : Fin cs.length) (c : Fin a.fragments.cells) :
    let mem := r.val.2.2
    let rows := (assignedReportReturnEquiv seed mac s).symm r
    let row := rows.val[i.val]'(i.isLt.trans_eq rows.length.symm)
    c.val=row.number →
    readings mem (f.host.cells+2*c.val+1)=row.external →
    readings mem (f.supplied+c.val)=row.supplied →
    banks.bankStart=a.cube.cellBank → banks.stride=a.cube.cellStride →
    SparseExterior.Ordered row.supplied 0 (Diagonal.ExternalSew.Fragments.spans (f.stream (readings mem)) data c.val) →
    (∀ span ∈ Diagonal.ExternalSew.Fragments.spans (f.stream (readings mem)) data c.val, span.Reads mem) →
    (SparseExterior.encode row.supplied row.bits 0
      (Diagonal.ExternalSew.Fragments.spans (f.stream (readings mem)) data c.val)).length≤a.fragments.stride →
    FragmentRows.SparseCell a f mem data i.val := by
  intro mem rows row num addr width start stride ordered sources extent
  let e := assignedReportReturnEquiv seed mac s
  let tape := (reportAssignmentEquiv cs).symm rows
  have same : cellsOfTape cs tape=rows.val := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply rows)
  have alloc' : ReportAllocation a.before a.after banks l (cellsOfTape cs tape) q := alloc.tape _ _
  rw [same] at alloc'
  have recv := alloc'.receiving row (List.getElem_mem _)
  have read := returned_report_binding alloc seed r ⟨i.val,i.isLt.trans_eq rows.length.symm⟩
  have six := returned_report_header alloc seed input r i
  refine ⟨c,row.bits,?_,?_,?_,?_,?_,width ▸ ordered,sources,?_,width ▸ extent⟩
  · rw [addr,recv.1,CellBanks.Layout.bank,start,stride,num]
  · rw [width,ReportCell.bits_length,←stride]
    exact recv.2
  · simpa only [Nat.add_zero,ReportCell.headerWords,List.getElem_cons_zero,num] using six ⟨0,(by decide : 0<6)⟩
  · rw [width]
    exact six ⟨2,(by decide : 2<6)⟩
  · rw [←alloc.widths,num,ReportCell.bits_length]
    exact read.width
  · intro j hj
    rw [addr,width]
    change readings mem (row.external+row.supplied+j)=row.bits[j].toNat
    have bits : CellPacket.WordsAt (readings mem) (row.external+row.supplied) (row.bits.map Bool.toNat) := read.bits
    simpa only [List.getElem_map] using bits ⟨j,by simpa using hj⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReportSupplyPreserved
section
/-! # The true input prefix of a receiving cell survives every report store -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyAllocation

variable {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}

private theorem ReportAllocation.unique_number (alloc : ReportAllocation pre post banks l cs q)
    {c v : ReportCell l} (hc : c∈cs) (hv : v∈cs) (number : c.number=v.number) : c=v := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hc
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hv
  obtain ⟨rows,names⟩ := alloc.owned
  have agree : rows i=rows j := Fin.ext ((names i).symm.trans (number.trans (names j)))
  exact congrArg cs.get (rows.injective agree)

private theorem ReportAllocation.before_tail (alloc : ReportAllocation pre post banks l cs q)
    {c v : ReportCell l} (hc : c∈cs) (hv : v∈cs) (j : Fin c.supplied) (s : ReportWrite)
    (writer : s.within (v.external+v.supplied) (v.external+v.supplied+v.tailWidth)) :
    c.external+j.val<s.address ∨ s.address+s.data.length≤c.external+j.val := by
  have jSmall := j.isLt
  obtain ⟨lo,hi⟩ := writer
  rcases lt_trichotomy c.number v.number with earlier|same|later
  · obtain ⟨start,size⟩ := alloc.receiving c hc
    obtain ⟨next,_⟩ := alloc.receiving v hv
    have endLe := Nat.mul_le_mul_right banks.stride earlier
    rw [Nat.succ_mul] at endLe
    simp only [CellBanks.Layout.bank] at start next
    omega
  · obtain rfl := alloc.unique_number hc hv same
    omega
  · obtain ⟨start,size⟩ := alloc.receiving v hv
    obtain ⟨next,_⟩ := alloc.receiving c hc
    have endLe := Nat.mul_le_mul_right banks.stride later
    rw [Nat.succ_mul] at endLe
    simp only [CellBanks.Layout.bank] at start next
    omega

/-- Every counted or weighted use entry is appended after the supplied
bits of its own bank. No other owned cell can overwrite this input range. -/
theorem ReportAllocation.suppliedPrefix (alloc : ReportAllocation pre post banks l cs q)
    (c : ReportCell l) (owned : c∈cs) (j : Fin c.supplied) :
    ∀ s∈prepareWrites cs q, c.external+j.val<s.address ∨ s.address+s.data.length≤c.external+j.val := by
  have ready := (alloc.banksOrdered c owned).1
  rw [alloc.widths] at ready
  change c.external+c.supplied+c.tailWidth ≤ pre.start at ready
  have index := j.isLt
  have bank := (alloc.receiving c owned).1
  have frame := alloc.frameBefore
  have mid : pre.start≤pre.limit := by rw [pre.footprint]; omega
  have packed : post.start≤post.packed ∧ post.packed≤post.refs ∧ post.refs≤post.descriptors := by
    simp only [AfterTasks.descriptors,AfterTasks.refs,AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,
      AfterTasks.lookupRows]
    omega
  intro z hz
  rw [prepareWrites,List.mem_append] at hz
  rcases hz with body|last
  · rcases cellWrites_range cs q z body with stream|⟨v,hv,cell⟩
    · simp only [cursorRange,ReportWrite.within,alloc.initial] at stream
      left
      have := alloc.preBefore
      omega
    · simp only [cellRange] at cell
      rcases cell with supp|counters|width|tail
      · left
        have low := supp.1
        rw [alloc.supplement] at low
        simp only [BeforeTasks.supplement,BeforeTasks.tailWidths] at low
        omega
      · left
        have low := counters.1
        rw [alloc.counters] at low
        simp only [BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths] at low
        omega
      · left
        have low := width.1
        rw [alloc.widths] at low
        change pre.start+v.number≤z.address at low
        omega
      · exact alloc.before_tail owned hv j z tail
  · obtain rfl := List.mem_singleton.mp last
    right
    change l.frame+35+1≤c.external+j.val
    simp only [CellBanks.Layout.bank] at bank
    omega

/-- On any returning report path, all originally supplied values in an
owned cell are exactly the words in memory before sampling its report. -/
theorem returned_report_supply {w description : ℕ} {pub : Arg → Word w} {m : Memory w}
    {mac : TeamOpcode.Macros w 8} {s : Bank w} (alloc : ReportAllocation pre post banks l cs q)
    (seed : PreparedReportInput pub m cs q description) (r : Returns prepareCellReports pub mac s m)
    (i : Fin cs.length) (j : Fin cs[i.val].supplied) :
    readings r.val.2.2 (cs[i.val].external+j.val)=readings m (cs[i.val].external+j.val) := by
  let e := assignedReportReturnEquiv seed mac s
  let rows := e.symm r
  let tape := (reportAssignmentEquiv cs).symm rows
  have same : cellsOfTape cs tape=rows.val := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply rows)
  have newAlloc : ReportAllocation pre post banks l rows.val q := same ▸ alloc.tape _ _
  let i' : Fin rows.val.length := Fin.cast rows.length.symm i
  let row := rows.val[i'.val]
  have addr := congrArg ReportCell.external (rows.row_eq i)
  change row.external=cs[i.val].external at addr
  have size := congrArg ReportCell.supplied (rows.row_eq i)
  change row.supplied=cs[i.val].supplied at size
  have image := (assignedReportReturnEquiv_spec seed mac s rows).2
  rw [show assignedReportReturnEquiv seed mac s rows=r from e.apply_symm_apply r,prepareWrites_image] at image
  rw [image,←addr]
  exact writes_outside _ _ _ (newAlloc.suppliedPrefix row (List.getElem_mem _) (j.cast size.symm))

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedHostSupply
section
/-! # The scattered endpoint and free-literal words after the signed report scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube DiagonalTallyCellReports DiagonalTallyAllocation
open FiniteEvaluator CompactMachine

/-- The public controls and the actual report scanner after an owned return. The
returned report may serve a fit proof before its sparse argument writer is run. -/
structure ReportsThrough {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) where
  /-- The host copies and public cell controls start at the returning owned registers and memory. -/
  controls : Returns SignedPrep.controls pub mac s m
  /-- The cell report scanner starts from that actual control return. -/
  reports : Returns prepareCellReports pub mac controls.val.2.1 controls.val.2.2

variable {w description : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    (V : ReportsThrough pub mac s m) {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}

/-- Every supplied source word remains exactly the one copied by the
host from its selected packet or singleton. This compares the actual
intermediate host image with the actual memory after both later blocks. -/
theorem ReportsThrough.report_host_word (a : CubeArena.Layout) (H : OpenSuffix.Inputs)
    (ready : OpenSuffix.Ready H (pub 0).val (readings m) w)
    (placed : OpenSuffix.Placement H a pre (pub 0).val (readings m))
    (alloc : ReportAllocation pre post banks l cs q)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (i : Fin cs.length) (j : Fin cs[i.val].supplied) :
    readings V.reports.val.2.2 (cs[i.val].external+j.val) =
      OpenSuffix.hostImage (pub 0).val (readings m) (cs[i.val].external+j.val) := by
  rw [returned_report_supply alloc seed V.reports i j]
  have member : cs[i.val]∈cs := List.getElem_mem _
  have low := (alloc.banksOrdered cs[i.val] member).1
  rw [alloc.widths] at low
  change cs[i.val].external+cs[i.val].supplied+cs[i.val].tailWidth≤pre.start at low
  have below : cs[i.val].external+j.val<pre.start := by have bound := j.isLt; omega
  have window : pre.start ≤ pre.four ∧ pre.start≤pre.six ∧ pre.start≤pre.ranges ∧ pre.start≤pre.bundleTable := by
    simp only [BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four,
      BeforeTasks.merged,BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths]
    omega
  apply HostScatter.read_host_after_controls H ready V.controls.property
  · exact Or.inl (below.trans_le (placed.ranges ▸ window.2.2.1))
  · exact Or.inl (below.trans_le (placed.bundles ▸ window.2.2.2))
  · rw [CellControlRows.Layout.outputs,placed.four,placed.six,ready.controlBase,seed.framePointer]
    have frame := alloc.frameBefore
    have bank := (alloc.receiving cs[i.val] member).1
    simp only [CellBanks.Layout.bank] at bank
    omega


/-- Discard the argument return from an already completed signed visit. -/
def Visits.throughReports {n b h copies symbols : ℕ} {id : TableEntry n b h copies symbols → ℕ}
    (V : Visits id pub mac s m) : ReportsThrough pub mac V.owned.val.2.1 V.owned.val.2.2 :=
  ⟨V.controls,V.reports⟩

variable {n b h copies symbols : ℕ} {id : TableEntry n b h copies symbols → ℕ}
    (visit : Visits id pub mac s m)

/-- Every supplied source word remains exactly the one copied by the
host from its selected packet or singleton. This compares the actual
intermediate host image with the actual memory after both later blocks. -/
theorem Visits.report_host_word (a : CubeArena.Layout) (H : OpenSuffix.Inputs)
    (ready : OpenSuffix.Ready H (pub 0).val (readings visit.owned.val.2.2) w)
    (placed : OpenSuffix.Placement H a pre (pub 0).val (readings visit.owned.val.2.2))
    (alloc : ReportAllocation pre post banks l cs q)
    (seed : PreparedReportInput pub visit.controls.val.2.2 cs q description)
    (i : Fin cs.length) (j : Fin cs[i.val].supplied) :
    readings visit.reports.val.2.2 (cs[i.val].external+j.val) =
      OpenSuffix.hostImage (pub 0).val (readings visit.owned.val.2.2) (cs[i.val].external+j.val) := by
  exact visit.throughReports.report_host_word a H ready placed alloc seed i j

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPublishedSparseCell
section
/-! # Source intervals of the sparse call on a published signed report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open VPVNP.BurstRAM Crossing Packing Packing.Directory Packing.CellAddresses Packing.Inherited
open RoutingISA RoutingISA.SparseExterior RoutingISA.CompactMachine Cube.Physical
open scoped Classical

variable {D R r literalWidth link V g m C entries desc w : ℕ}
    (N : Network D (FreeBlock R V) (fun _ => g)) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m)
    (head base : ℕ) (old returned : Memory w) (actual : Fin C → Memory w)
    (hg : 0<g) (room : r*(2*literalWidth+R*link) ≤ V*g)
    (pp lp : ℕ → ℕ × ℕ) (origin stride : ℕ)
    (place : LivePlacement N cell edgeID finProdFinEquiv.toEmbedding lp)
    (input : FreePort R r literalWidth → Bool) (ends : Bool → LiveBit N cell → Bool)
local notation3 (prettyPrint := false) "mem" => readings returned
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame head (readings returned)
local notation3 (prettyPrint := false) "supplied" => fun c : ℕ => (readings returned) ((f).supplied+c)
local notation3 (prettyPrint := false) "bank" => fillFree hg room input (fun _ => false)
local notation3 (prettyPrint := false) "data" => endData N cell edgeID finProdFinEquiv.toEmbedding bank ends
local notation3 (prettyPrint := false) "dir" => freeDirectory R r literalWidth link V g entries desc
local notation3 (prettyPrint := false) "published" =>
  readings (Directory.ISA.publish old head base (Packing.Directory.Layout.directory dir pp lp))

include place in
/-- The actual sparse emitter reads pairwise ordered logical intervals and their
true physical payloads at the selected recipient. The encoded-word bound uses
their actual span count, occupied bit count, and the report's literal tail. -/
theorem published_report_spans (c : Fin C) (tail : List Bool)
    (rows : CableRows N cell edgeID finProdFinEquiv.toEmbedding (f).host mem)
    (counts : ∀ v : Fin C, supplied v.val=suppliedSize N cell v)
    (privateAfter : ∀ j : Fin entries, supplied (pp j.val).1 ≤ (pp j.val).2)
    (bases : ∀ v : Fin C, mem ((f).host.cells+2*v.val+1)=origin+v.val*stride)
    (read : SourceWords N cell edgeID finProdFinEquiv.toEmbedding hg room lp origin stride input ends
      (fun v => readings (actual v)))
    (original : readings old (head+8)=base) (apart : head+9<base)
    (length : ((dir).directory pp lp).length<2^w)
    (words : ∀ i : Fin ((dir).directory pp lp).length, ∀ x∈((dir).directory pp lp)[i.val].words, x<2^w)
    (ptr : mem (head+8)=published (head+8)) (num : mem (head+9)=published (head+9))
    (kept : ∀ addr, base≤addr → addr<base+7*((dir).directory pp lp).length → mem addr=published addr) :
    let ss := spans ((f).stream mem) data c.val
    Ordered (supplied c.val) 0 ss ∧ (∀ span ∈ ss, span.Reads (actual c)) ∧
      (encode (supplied c.val) tail 0 ss).length ≤ (2*w+4)*(ss.length+1)+2*(ss.map (fun u => u.bits.length)).sum+
        tail.length := by
  intro ss
  have written := FragmentRows.stream_from_published old head base dir pp lp mem original apart length words ptr num kept
  have order : Ordered (supplied c.val) 0 ss := by
    dsimp only [ss]
    have width : readings returned ((f).supplied+c.val)=suppliedSize N cell c := counts c
    rw [written,width]
    exact physical_spans_ordered (entries:=entries) (desc:=desc) N cell edgeID pp lp place supplied counts
      privateAfter hg room rows data c
  refine ⟨order,?_,encode_length tail ss order (returned ((f).supplied+c.val)).isLt⟩
  exact published_span_reads (entries:=entries) (desc:=desc) N cell edgeID finProdFinEquiv.toEmbedding head base old mem
    actual hg room pp lp origin stride place input ends c rows counts privateAfter bases read original apart length words
    ptr num kept

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedSparseReportLaunch
section
/-! # A returned signed report launches its authentic compact native cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open VPVNP.BurstRAM Crossing Packing Packing.Directory Packing.CellAddresses Packing.Inherited
open RoutingISA RoutingISA.Evaluator RoutingISA.SparseExterior RoutingISA.CompactMachine
open Cube.Physical DiagonalTallyCellReports DiagonalTallyAllocation CellSparse
open scoped Classical
set_option maxHeartbeats 1400000

variable {D R r literalWidth link V g edges entries desc w : ℕ}
    (arena : SignedTaskArena.Layout) (N : Network D (FreeBlock R V) (fun _ => g))
    (cell : N.Site → Fin arena.fragments.cells) (edgeID : N.Edge ↪ Fin edges)
    (head base : ℕ) (old : Memory w) (actual : Fin arena.fragments.cells → Memory w)
    (hg : 0<g) (room : r*(2*literalWidth+R*link) ≤ V*g) (pp lp : ℕ → ℕ × ℕ)
    (place : LivePlacement N cell edgeID finProdFinEquiv.toEmbedding lp)
    (input : FreePort R r literalWidth → Bool) (ends : Bool → LiveBit N cell → Bool)
    {description : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pub : Arg → Word w} {m : Memory w} {mac : TeamOpcode.Macros w 8} {s : Bank w}
    (banks : CellBanks.Layout) (alloc : ReportAllocation arena.before arena.after banks l cs q)
    (seed : PreparedReportInput pub m cs q description)
    (header : CellPacket.WordsAt (readings m) l.headers (cs.flatMap ReportCell.headerWords))
    (run : Returns prepareCellReports pub mac s m) (i : Fin cs.length) (c : Fin arena.fragments.cells)
local notation3 (prettyPrint := false) "mem" => readings run.val.2.2
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame head (readings run.val.2.2)
local notation3 (prettyPrint := false) "supplied" => fun n : ℕ => mem ((f).supplied+n)
local notation3 (prettyPrint := false) "bank" => fillFree hg room input (fun _ => false)
local notation3 (prettyPrint := false) "data" => endData N cell edgeID finProdFinEquiv.toEmbedding bank ends
local notation3 (prettyPrint := false) "dir" => freeDirectory R r literalWidth link V g entries desc
local notation3 (prettyPrint := false) "publication" =>
  readings (Directory.ISA.publish old head base (Packing.Directory.Layout.directory dir pp lp))
local notation3 (prettyPrint := false) "chosen" => (assignedReportReturnEquiv seed mac s).symm run
local notation3 (prettyPrint := false) "report" => (chosen).val[i.val]'(i.isLt.trans_eq (chosen).length.symm)
local notation3 (prettyPrint := false) "ss" => spans ((f).stream mem) data c.val
local notation3 (prettyPrint := false) "field" => (⟨(report).supplied,ss,(report).bits⟩ : SparseExterior.Field)

include place alloc header in
/-- From an arbitrary scanner return, take the global row which its real
header names. The published seven-word directory and scattered native
source words determine its sparse spans. The clocked private packet bound
pays its physical byte window. Its restored value includes every logical
lane of the original end assignment, followed by exactly this report. -/
theorem exists_returned_sparse_cell (fits : (f).Fits w mem) (hCells : arena.fragments.cells=(f).cells)
    (global : c.val=(report).number) (executing : actual c=run.val.2.2)
    (address : mem ((f).host.cells+2*c.val+1)=(report).external) (sup : supplied c.val=(report).supplied)
    (bankStart : banks.bankStart=arena.cube.cellBank) (stride : banks.stride=arena.cube.cellStride)
    (rows : CableRows N cell edgeID finProdFinEquiv.toEmbedding (f).host mem)
    (counts : ∀ v : Fin arena.fragments.cells, supplied v.val=suppliedSize N cell v)
    (privateAfter : ∀ j : Fin entries, supplied (pp j.val).1≤(pp j.val).2)
    (bases : ∀ v : Fin arena.fragments.cells, mem ((f).host.cells+2*v.val+1)=arena.cube.cellBank+v.val*arena.cube.cellStride)
    (read : SourceWords N cell edgeID finProdFinEquiv.toEmbedding hg room lp arena.cube.cellBank arena.cube.cellStride
      input ends (fun v => readings (actual v)))
    (original : readings old (head+8)=base) (apart : head+9<base)
    (len : ((dir).directory pp lp).length<2^w)
    (words : ∀ j : Fin ((dir).directory pp lp).length, ∀ x∈((dir).directory pp lp)[j.val].words, x<2^w)
    (ptr : mem (head+8)=publication (head+8)) (num : mem (head+9)=publication (head+9))
    (kept : ∀ addr, base≤addr → addr<base+7*((dir).directory pp lp).length → mem addr=publication addr)
    {n p : ℕ} (packet : CellSparse.Directory) (hn : 1≤n) (hw : 0<w) (hw' : w≤n)
    (window : arena.p.scratchStride=SignedTaskArena.scratchWindow n)
    (paid : (CompactFrame.pack w (Packet.input packet p (field).bytes)).length≤TeamScales.width n (1/2)) :
    ∃ v : FragmentRows.SparseCell arena f run.val.2.2 data i.val, v.number=c ∧ v.tail=(report).bits ∧
      (v.owned (fit:=fits) (cells:=hCells)).field.values=
        List.ofFn (Placement.endSupply N cell c edgeID finProdFinEquiv.toEmbedding bank ends)++(report).bits := by
  have stream := published_report_spans (entries:=entries) (desc:=desc) N cell edgeID head base old run.val.2.2
    actual hg room pp lp arena.cube.cellBank arena.cube.cellStride place input ends c (report).bits rows counts
    privateAfter bases read original apart len words ptr num kept
  have order : SparseExterior.Ordered (report).supplied 0 ss := sup ▸ stream.1
  have sources : ∀ span ∈ ss, span.Reads run.val.2.2 := executing ▸ stream.2.1
  have occupied := (SignedTaskArena.windows_of_packet packet field hn hw hw' paid).1
  have extent : (SparseExterior.encode (report).supplied (report).bits 0 ss).length ≤ arena.fragments.stride :=
    occupied.trans_eq window.symm
  let v := sparseCellOfReportReturn arena banks f data alloc seed header run i c global address sup bankStart stride
    order sources extent
  refine ⟨v,rfl,rfl,?_⟩
  let pos : Fin (chosen).val.length := ⟨i.val,i.isLt.trans_eq (chosen).length.symm⟩
  let cursor := ((chosen).val.take i.val).foldl (fun a c => c.after a) q
  have reportRead : (report).BindingReadback cursor mem := returned_report_binding alloc seed run pos
  exact owned_report_values (entries:=entries) (desc:=desc) arena N cell edgeID finProdFinEquiv.toEmbedding head base old run.val.2.2
    fits hCells rows hg room pp lp place counts privateAfter input ends v report cursor reportRead global alloc.widths.symm
    address sup original apart len words ptr num kept

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSupportedSparseTeams
section
/-! # The supported signed teams read the exact sparse cells of every complete tuple -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine CellMacro.Generator BorderVNP.Cube
open PinStart CellDispatch ScheduleClock
open scoped Classical
set_option quotPrecheck false
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

variable {R r t d link inner n w dim box lanes selectors symbols : ℕ} {Edge : Type}
    (id : TableEntry dim box lanes selectors symbols → ℕ)
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w}
    {args : Fin (R+1) → UnitAddresses} {pin : Fin d → Bool}
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
local notation3 (prettyPrint := false) "X" => {ext // PositiveExterior G args pin w ext ∧
  preCallSupport (fun x u => (B x u).start) id ext}
local notation3 (prettyPrint := false) "bt(" x ", " u ")" => B ⟨Subtype.val x,(Subtype.property x).1⟩ u
local notation3 (prettyPrint := false) "U(" x ")" => fun u => BootedPinStart.start (bt(x,u))
local notation3 (prettyPrint := false) "used(" x ")" => fun u => BootedPinStart.used (bt(x,u))
local notation3 (prettyPrint := false) "logical(" src ")" => fun i => SparseExterior.logicalCell
  ((SparseSource.arguments src).placed i) ((SparseSource.arguments src).extra i) ((SparseSource.arguments src).field i)

/-- Select one true private continuation at each supported team. On all
joint preparations, regardless of later rejection or a zero scalar, its
dispatched cell at an owned ordinal is exactly the cell decoded from the
sparse packet prepared on that tuple. The same prefix may be compared
with any number of different complete tuples. -/
theorem exists_sparse_teams (limit burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst)
    (charges : PhaseCharges)
    (fits : charges.core+charges.before+charges.argumentsCalls+charges.finish+charges.reader ≤ limit)
    (measured : ∀ x : X, JointClock id (U(x)) (used(x)) charges)
    (source : ∀ (x : X) (a : JointPrefix id (U(x))) u, SparseSource id (U(x)) (a u)) :
    ∃ next : (x : X) → (u : Fin (R+1)) →
      let b := bt(x,u)
      PositiveContinuation id SparseExterior.driver n (pub u) b.start.routines b.start.bank b.memory b.pins b.used limit,
    ∀ (x : X) (a : JointPrefix id (U(x))) u,
      let team := supportedTeam id B limit burst cap next x u
      let frame := Frame.ofMemory team.pub (team.postMemory (a u))
      ∀ i < frame.count, readings (team.postMemory (a u)) (frame.address i)=frame.team →
        (team.generated (a u)).cell i = (logical(source x a u)) i := by
  let ok (x : X) : jointSupport id (U(x)) :=
    (preCallSupport_iff (fun z u => (B z u).start) x.val x.property.1).mp x.property.2
  let candidate (x : X) (u : Fin (R+1)) :=
    joint_sparse_continuation_on_inputs id (U(x)) (used(x)) charges (ok x) fits (measured x) (source x) u
  refine ⟨fun x u => (candidate x u).choose,?_⟩
  exact fun x a u => (candidate x u).choose_spec a

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSupportedNativeCalls
section
/-! # The selected native sparse continuations and their readbacks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine CellMacro.Generator BorderVNP.Cube
open PinStart CellDispatch ScheduleClock
open scoped Classical
set_option quotPrecheck false
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

variable {R r t d link inner n w dim box lanes selectors symbols : ℕ} {Edge : Type}
    (id : TableEntry dim box lanes selectors symbols → ℕ)
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w}
    {args : Fin (R+1) → UnitAddresses} {pin : Fin d → Bool}
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
local notation3 (prettyPrint := false) "X" => {ext // PositiveExterior G args pin w ext ∧
  preCallSupport (fun x u => (B x u).start) id ext}
local notation3 (prettyPrint := false) "bt(" x ", " u ")" => B ⟨Subtype.val x,(Subtype.property x).1⟩ u
local notation3 (prettyPrint := false) "U(" x ")" => fun u => BootedPinStart.start (bt(x,u))
local notation3 (prettyPrint := false) "used(" x ")" => fun u => BootedPinStart.used (bt(x,u))
local notation3 (prettyPrint := false) "logical(" src ")" => fun i => SparseExterior.logicalCell
  ((SparseSource.arguments src).placed i) ((SparseSource.arguments src).extra i) ((SparseSource.arguments src).field i)

variable (limit burst : ℕ) (cap : TeamScales.width n (1/2)≤burst)

universe u v

/-- A selected native continuation with its absolute boot bound and
the exact post-call readout certified for that continuation. -/
structure SelectedCalls (paidBound : Prop) {Continuations : Type u} (readback : Continuations → Prop) where
  /-- The original absolute boot times fit the deployed limit. -/
  paid : paidBound
  /-- The continuations selected on all genuinely productive exteriors. -/
  next : Continuations
  /-- The cell readback on every attained tuple for these same continuations. -/
  reads : readback next

private abbrev selectedBy {cost : Type v} {fits measured : cost → Prop}
    {continuations : Type u} {reads : continuations → Prop} (paid : Prop)
    (_ : ∀ c, fits c → measured c → ∃ k, reads k) := SelectedCalls paid reads

/-- Sparse sources of the actual complete tuples at the common physical boot. -/
abbrev NativeSources := ∀ (x : X) (p : JointPrefix id (U(x))) u, SparseSource id (U(x)) (p u)

/-- The selected family uses exactly the joint sparse team's native readback
predicate, on the prefix domain measured by the original boot. -/
abbrev NativeCalls (source : NativeSources id B) :=
  selectedBy (∀ x u, (B x u).used≤limit)
    (fun charges fits measured => exists_sparse_teams id B limit burst cap charges fits measured source)

/-- Select the continuations once, before inspecting any private result. -/
noncomputable def nativeCalls (source : NativeSources id B)
    (paid : ∀ v u, (B v u).used≤limit) (charges : PhaseCharges)
    (fits : charges.core+charges.before+charges.argumentsCalls+charges.finish+charges.reader≤limit)
    (measured : ∀ x : X, JointClock id (U(x)) (used(x)) charges) : NativeCalls id B limit burst cap source :=
  let checked := exists_sparse_teams id B limit burst cap charges fits measured source
  ⟨paid,checked.choose,checked.choose_spec⟩

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeSelectedContinuation
section
/-! # The native continuation of a supported, booted team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine CellMacro.Generator BorderVNP.Cube
open PinStart CellDispatch ScheduleClock
open scoped Classical

variable {R r t d link inner n w dim box lanes selectors symbols : ℕ} {Edge : Type}
    (id : TableEntry dim box lanes selectors symbols → ℕ)
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w}
    {args : Fin (R+1) → UnitAddresses} {pin : Fin d → Bool}
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
    (limit : ℕ)

/-- A physical continuation for each team in the actually supported exterior,
at the installed native routines and the original post-boot bank and memory. -/
def NativeNext : Type :=
  (x : {ext // PositiveExterior G args pin w ext ∧ preCallSupport (fun z u => (B z u).start) id ext}) →
  (u : Fin (R+1)) →
  let boot := B ⟨x.val,x.property.1⟩ u
  PositiveContinuation id SparseExterior.driver n (pub u)
    (TeamSiteEvents.macros (w := w) (siteLibrary SparseExterior.driver) (nativeClock n))
    boot.start.bank boot.memory boot.pins boot.used limit

variable (burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst) (source : NativeSources id B)
    (calls : NativeCalls id B limit burst cap source)

/-- Read the continuation chosen together with its genuine sparse input rows. -/
noncomputable def nativeNext : NativeNext id B limit := calls.next

/-- The rows certified by the sparse team are attached to this literal continuation. -/
theorem nativeNext_eq : nativeNext id B limit burst cap source calls = calls.next := rfl

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSubdivisionBirthInputs
section
/-! # Physical birth words on the installed endpoint subdivision -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Lineage

open Crossing Shortening Diagonal.CellEntries Diagonal.ExternalSew PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity DirectoryCircuit Site.Programs
open private sameStorage from OAI.Fused.B0300x5
open scoped Classical

variable {D ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (edges : N.Edge ↪ Fin ne) (ports : P ↪ Fin np)
    (progs : Site.Programs N)

/-- The zero-level and parent port enumerations sort the same incoming fields. -/
theorem birthInput_instance {D ne np : ℕ} {P : Type} {bits : P → ℕ} (f g : Fintype P)
    (N : Network D P bits) (edges : N.Edge ↪ Fin ne) (ports : P ↪ Fin np)
    (progs : @Site.Programs D P f bits N) (v : N.Site) (x : PowerInput N) :
    @birthInput D ne np P g bits N edges ports v (@changePrivateInstance D P bits N f g progs v) x =
      @birthInput D ne np P f bits N edges ports v (progs v) x := by
  obtain rfl : g = f := Subsingleton.elim _ _
  rfl

/-- A saved layout equality transports the numerical input together with its checker. -/
theorem birthInput_same {Q : Network D P bits} {sh : Shape} (h : N = Q)
    (rows : Rows sh N) (v : N.Site) (x : PowerInput Q) :
    birthInput Q (RowTrace.sameRows h rows).edge ports ((Retains.ofEq h).site v)
      (samePrivatePrograms h progs _) x =
      birthInput N rows.edge ports v (progs v) ((sameStorage h).powerInput x) := by
  subst Q
  rfl

/-- Changing the ambient port capacity preserves the word when its occupied numeric names agree. -/
theorem birthInput_portNumbered {np' : ℕ} (ports' : P ↪ Fin np') (cap : np' = np)
    (names : ∀ a, (ports' a).val = (ports a).val) (v : N.Site) (x : PowerInput N) :
    birthInput N edges ports' v (progs v) x = birthInput N edges ports v (progs v) x := by
  subst np'
  obtain rfl : ports' = ports := DFunLike.ext _ _ fun a => Fin.ext (names a)
  rfl

/-- The ordered subdivision cuts deliver the actual first or last hop selected at
the retained endpoint, also when a cable loops back to the same original site. -/
theorem birthInput_subdivide {nc : ℕ} (route : N.WireRoutes) (next : (N.subdivide route).Edge ↪ Fin nc)
    (v : N.Site) (x : PowerInput (N.subdivide route)) :
    birthInput (N.subdivide route) next ports (.inl v)
      (Subdivision.subdividePrivatePrograms N route edges next ports progs (.inl v)) x =
      birthInput N edges ports v (progs v) (x.beforeSubdivision route v) := by
  let wire := fun e : Incident (N.subdivide route) (.inl v) => x.edges e.val
  let port := fun p : Attached (N.subdivide route) (.inl v) => x.ports p.val
  have same : Subdivision.oldWires N route v wire = fun u : Incident N v => (x.beforeSubdivision route v).edges u.val := by
    funext e j
    by_cases h : N.src e.val = v <;> simp [Subdivision.oldWires,PowerInput.beforeSubdivision,h,wire]
  exact congrArg (fun a => extendWork ((progs v).retention.readInput (a ∘ Fin.cast (progs v).size)))
    ((Subdivision.read_inputs N route v edges next ports wire port).trans
      (congrArg (fun z => inputWords N edges ports v z (Subdivision.oldPorts N route v port)) same))

end Packing.Inherited.Site.Lineage

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

open Diagonal.ExternalSew Diagonal.CellEntries Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.Inherited Site.Lineage PublicCapacity
open private sameHost from OAI.Fused.W0046
open private sameStorage from OAI.Fused.B0300x5
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

universe u
variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P]
    {bits : P → ℕ} {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows) {oldCap newCap : ℕ}
    (oldPort : Port (fan S) P t ↪ Fin oldCap) (nextPort : Port (fan S) P (t+1) ↪ Fin newCap)
    (fieldRows : E.FieldRows rows oldPort nextPort)
    (c : Fin (fan S) → Admissible good t) (old : ∀ j, Site.Programs (c j).val.pack.layout)

/-- The attained child directory preserves every native birth lane on the endpoint
words reconstructed through its actual subdivision and sparse save. -/
theorem installedPrivatePrograms_birthInput (i : Fin (fan S)) (v : (c i).val.pack.layout.Site)
    (x : PowerInput (E.view 0 ((E.run c).flat i)).pack.layout) :
    let run := E.run c
    let host := (enrichedInstalledHosts run.flat run.initialSites run.originalPack i).site v
    birthInput (E.view 0 (run.flat i)).pack.layout (fieldRows.layout.edges 0 (run.flat i)) (rows.ports 0) host
      (E.installedPrivatePrograms rows c old i host) x =
      birthInput (c i).val.pack.layout (c i).val.rows.edge oldPort v (old i v)
        (EnrichedSiteReplay.installedPowerInput run i v x) := by
  intro run host
  let a := run.initialSites i
  let orig := congrArg Pack.layout (run.originalPack i).symm
  let saved := congrArg (fun p => p.pack.layout) a.realizes.symm
  let raw := RowTrace.sameRows orig (c i).val.rows
  let new := raw.siteRoutes a.routes S.radius
  let port₀ : Port (fan S) P t ↪ Fin (rows.nPort 0) := rows.ports 0
  let prior := samePrivatePrograms orig (old i)
  let r := a.routes.routes S.radius
  let f₀ := portFintype (k := fan S) (P := P) (b := t)
  let f₁ := portFintype (k := S.fanIn) (P := Port (fan S) P t) (b := 0)
  let prior' := @changePrivateInstance D _ _ a.pack.layout f₀ f₁ prior
  let v' := (Retains.ofEq orig).site v
  let sub := @Subdivision.subdividePrivatePrograms D _ _ _ _ f₁ _ a.pack.layout r raw.edge new.edge port₀ prior'
  let before := (sameStorage saved).powerInput x
  let original := before.beforeSubdivision r v'
  have agree : (sameStorage orig).powerInput original = EnrichedSiteReplay.installedPowerInput run i v x :=
    congrArg (fun u => (sameStorage orig).powerInput (before.beforeSubdivision r u)) (sameHost orig v).symm
  rw [←agree]
  exact (birthInput_numbered _ (E.installedFieldRows c i).edge port₀ host (E.installedPrivatePrograms rows c old i host)
    _ (fieldRows.inputCap c) (fieldRows.inputRows c i) x).trans
    ((@birthInput_same D _ _ f₁ _ _ port₀ sub _ _ saved new (.inl v') x).trans
    ((@birthInput_subdivide D _ _ _ f₁ _ _ raw.edge port₀ prior' _ r new.edge v' before).trans
    ((birthInput_instance f₀ f₁ _ raw.edge port₀ prior v' original).trans
    ((birthInput_same _ port₀ (old i) orig (c i).val.rows v original).trans
    (birthInput_portNumbered _ (c i).val.rows.edge oldPort (old i) port₀ fieldRows.inputPortCap fieldRows.inputPorts v _)))))

end PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

end BorderVNP
end Computability
end OAI
end
