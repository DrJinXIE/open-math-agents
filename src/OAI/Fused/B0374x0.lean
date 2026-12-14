-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0363x0
import OAI.Fused.B0239
import OAI.Fused.B0293x0
import OAI.Fused.B0364
import OAI.Fused.B0278x1
import OAI.Fused.B0233x2

-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportAllocatedWrites
section
/-! # Persistent report writes in the actual global-cell and post-task allocations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open DiagonalTallyAllocation RoutingISA

/-- The actual source and output bank assignments and the physical volume ceilings.
The finite global ordinal is shared by the receive bank, counters, width and supplement. -/
structure ReportAllocation (pre : BeforeTasks) (post : AfterTasks) (banks : CellBanks.Layout)
    (l : ReportLayout) (cs : List (ReportCell l)) (q : ReportCursor) : Prop where
  /-- The receiving banks have one index per physical cell. The later report tables can reserve more rows. -/
  bankCells : banks.cells ≤ pre.bound.cells
  postCells : post.bound.cells=pre.bound.cells
  /-- Public frame, receive banks and earlier source data precede the pre-task scratch. -/
  frameBefore : l.frame+96 ≤ banks.bankStart
  bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start
  /-- Typed call windows fit between the two named partitions. -/
  preBefore : pre.limit ≤ post.start
  /-- Actual pre-task pointers. -/
  headers : l.headers=pre.six
  table : l.bundleTable=pre.bundleTable
  widths : l.tailWidths=pre.tailWidths
  supplement : l.supplement=pre.supplement
  stride : l.supplementStride=pre.bound.supplementStride
  counters : l.counters=pre.counters
  /-- Fixed dimensional controls and actual initial global cursors. -/
  gadgets : l.gadgets=post.bound.gadgets
  countWidth : l.countWidth=post.bound.countWidth
  initial : q=⟨post.packed,post.descriptors,post.refs,0⟩
  /-- One distinct global cell number per genuine owned row. -/
  owned : ∃ ix : Fin cs.length ↪ Fin banks.cells, ∀ i, cs[i].number=(ix i).val
  /-- Receiving-bank base and true original-plus-guessed width of each row. -/
  receiving : ∀ c∈cs, c.external=banks.bank c.number ∧ c.supplied+c.tailWidth ≤ banks.stride
  /-- Actual supplemental record words of each owned cell. -/
  supplements : ∀ c∈cs, supplementWords c.bundles ≤ pre.bound.supplementStride
  /-- Total genuine original bundle count, maximum one-copy marks, and expanded weighted copies. -/
  bundleCount : (cs.map fun c => c.bundles.length).sum ≤ post.bound.bundles
  marked : ∀ c∈cs, ∀ b∈c.bundles, b.positions.length ≤ post.bound.marked
  uses : teamWeighted cs ≤ post.bound.uses

/-- Restrict the actual finite global cell order to the team's owned subset. -/
theorem ownedIndex_of_equiv {l : ReportLayout} {cs : List (ReportCell l)} {C : ℕ} {Team : Type*}
    (team : Fin C → Team) (t : Team) (cells : Fin cs.length ≃ {c : Fin C // team c=t})
    (num : ∀ i, cs[i].number=(cells i).val.val) :
    ∃ ix : Fin cs.length ↪ Fin C, ∀ i, cs[i].number=(ix i).val :=
  ⟨cells.toEmbedding.trans (Function.Embedding.subtype _),num⟩

private theorem bundle_packed_le (bs : List ReportBundle) (W : ℕ)
    (h : ∀ b∈bs, b.positions.length ≤ W) : packedWords bs ≤ bs.length*(1+3*W) := by
  induction bs with
  | nil => simp [packedWords]
  | cons b bs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
    have hb := ih tail
    unfold packedWords at hb ⊢
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [Nat.succ_mul bs.length]
    omega

theorem teamPacked_le {l : ReportLayout} (cs : List (ReportCell l)) (W : ℕ)
    (h : ∀ c∈cs, ∀ b∈c.bundles, b.positions.length ≤ W) :
    teamPacked cs ≤ (cs.map fun c => c.bundles.length).sum*(1+3*W) := by
  induction cs with
  | nil => simp [teamPacked]
  | cons c cs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
    have hc := bundle_packed_le c.bundles W head
    have ht := ih tail
    unfold teamPacked at ht ⊢
    simp only [List.map_cons,List.sum_cons,Nat.add_mul]
    omega

variable {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}

theorem ReportAllocation.owned_le (h : ReportAllocation pre post banks l cs q) :
    cs.length ≤ pre.bound.cells := by
  obtain ⟨ix,_⟩ := h.owned
  apply le_trans _ h.bankCells
  simpa using Fintype.card_le_of_injective ix ix.injective

/-- Each actual owned cell has a bank in the physical receive arena. -/
theorem ReportAllocation.bankNumber (h : ReportAllocation pre post banks l cs q)
    (c : ReportCell l) (hc : c∈cs) : c.number < banks.cells := by
  obtain ⟨ix,num⟩ := h.owned
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
  exact (num ⟨i,hi⟩) ▸ (ix ⟨i,hi⟩).isLt

theorem ReportAllocation.number_lt (h : ReportAllocation pre post banks l cs q)
    (c : ReportCell l) (hc : c∈cs) : c.number < pre.bound.cells := (h.bankNumber c hc).trans_le h.bankCells

/-- Exact terminal packed, reference and descriptor cursors stay in the three real
reservations, including the separating one-word gaps. -/
theorem ReportAllocation.ends (h : ReportAllocation pre post banks l cs q) :
    let e := cs.foldl (fun a c => c.after a) q
    e.packed<post.refs ∧ e.refs<post.descriptors ∧ e.descriptors<post.fresh := by
  have length : cs.length ≤ post.bound.cells := h.postCells ▸ h.owned_le
  have p := (teamPacked_le cs post.bound.marked h.marked).trans (Nat.mul_le_mul_right _ h.bundleCount)
  have g := Nat.mul_le_mul_right post.bound.gadgets length
  have r := Nat.mul_le_mul_right post.bound.countWidth g
  have u := h.uses
  obtain ⟨ep,er,ed⟩ := cells_fold_fields cs q
  rw [h.gadgets,h.countWidth,← Nat.mul_assoc] at er
  rw [h.gadgets] at ed
  simp only [h.initial] at ep er ed ⊢
  have rp : post.refs=post.packed+post.bound.bundles*(1+3*post.bound.marked)+1 := rfl
  have dr : post.descriptors=post.refs+(post.bound.cells*post.bound.gadgets*post.bound.countWidth+post.bound.uses)+1 := rfl
  have fd : post.fresh=post.descriptors+5*(post.bound.cells*post.bound.gadgets+post.bound.uses+post.bound.vertices)+1 := rfl
  omega

/-- Every indexed destination is below the next global physical bank. -/
theorem ReportAllocation.banksOrdered (h : ReportAllocation pre post banks l cs q)
    (c : ReportCell l) (hc : c∈cs) : c.banksOrdered q.packed := by
  have n := h.number_lt c hc
  have sb := h.supplements c hc
  obtain ⟨base,room⟩ := h.receiving c hc
  have ext := Nat.mul_le_mul_right banks.stride (h.bankNumber c hc)
  have su := Nat.mul_le_mul_right pre.bound.supplementStride n
  rw [Nat.succ_mul] at ext su
  have before := h.bankBefore
  have last : pre.counters+2*pre.bound.cells ≤ pre.limit := by
    simp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four,
      BeforeTasks.merged]
    omega
  have after : post.start ≤ post.packed := by
    simp only [AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]
    omega
  have middle := h.preBefore
  simp only [ReportCell.banksOrdered,base,CellBanks.Layout.bank,h.initial,h.widths,h.supplement,h.stride,h.counters]
  change banks.bankStart+c.number*banks.stride+c.supplied+c.tailWidth ≤ pre.start ∧
    pre.start+c.number+1 ≤ pre.start+pre.bound.cells ∧
    pre.supplement+c.number*pre.bound.supplementStride+supplementWords c.bundles ≤
      pre.supplement+pre.bound.cells*pre.bound.supplementStride ∧ pre.counters+2*c.number+2 ≤ post.packed
  omega

private theorem ReportAllocation.separateRows (h : ReportAllocation pre post banks l cs q)
    (c d : ReportCell l) (hc : c∈cs) (hd : d∈cs) (ne : c.number ≠ d.number) : c.banksApart d := by
  obtain ⟨cbase,cr⟩ := h.receiving c hc
  obtain ⟨dbase,dr⟩ := h.receiving d hd
  have csup := h.supplements c hc
  have dsup := h.supplements d hd
  simp only [ReportCell.banksApart,cbase,dbase,CellBanks.Layout.bank,h.stride]
  rcases lt_or_gt_of_ne ne with hn|hn
  all_goals
    have hr := Nat.mul_le_mul_right banks.stride hn
    have hs := Nat.mul_le_mul_right pre.bound.supplementStride hn
    rw [Nat.succ_mul] at hr hs
    omega

/-- Physical stores for every true owned cell start at or above the receiving arena. -/
theorem ReportAllocation.aboveBankStart (h : ReportAllocation pre post banks l cs q)
    (s : ReportWrite) (hs : s∈cellWrites cs q) : banks.bankStart ≤ s.address := by
  have bb := h.bankBefore
  have ab := h.preBefore
  have ps : pre.start ≤ pre.limit := by rw [pre.footprint]; omega
  have preS : pre.start ≤ pre.supplement := Nat.le_add_right ..
  have preC : pre.supplement ≤ pre.counters := Nat.le_add_right ..
  have lower : post.start ≤ post.packed := by
    simp only [AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]
    omega
  have r : post.packed ≤ post.refs := by unfold AfterTasks.refs; omega
  have d : post.refs ≤ post.descriptors := by unfold AfterTasks.descriptors; omega
  rcases cellWrites_range cs q s hs with stream|⟨c,hc,cell⟩
  · simp only [cursorRange,ReportWrite.within,h.initial] at stream
    omega
  · have base := (h.receiving c hc).1
    simp only [cellRange,ReportWrite.within,base,CellBanks.Layout.bank,h.widths,BeforeTasks.tailWidths,
      h.supplement,h.counters] at cell
    omega

/-- Every cell store preserves the earlier shared frame. -/
theorem ReportAllocation.afterFrame (h : ReportAllocation pre post banks l cs q)
    (s : ReportWrite) (hs : s∈cellWrites cs q) : l.frame+96 ≤ s.address :=
  h.frameBefore.trans (h.aboveBankStart s hs)

/-- The low writes stop before the merged counters. High writes stay inside the
actual packed-to-descriptor stream, even when the reserved maxima are larger. -/
theorem ReportAllocation.write_bank_interval (h : ReportAllocation pre post banks l cs q)
    (s : ReportWrite) (hs : s∈cellWrites cs q) :
    s.address+s.data.length ≤ pre.merged ∨
      s.within post.packed (cs.foldl (fun a c => c.after a) q).descriptors := by
  rcases cellWrites_range cs q s hs with streams|⟨c,hc,cell⟩
  · right
    obtain ⟨ep,er,_⟩ := h.ends
    obtain ⟨_,_,ed⟩ := cells_fold_fields cs q
    have r : post.packed ≤ post.refs := by unfold AfterTasks.refs; omega
    have d : post.refs ≤ post.descriptors := by unfold AfterTasks.descriptors; omega
    simp only [cursorRange,ReportWrite.within,h.initial] at streams ep er ed ⊢
    omega
  · left
    obtain ⟨ext,width,supp,_⟩ := h.banksOrdered c hc
    have n := h.number_lt c hc
    have wc : pre.tailWidths ≤ pre.supplement := Nat.le_add_right ..
    have sc : pre.supplement ≤ pre.counters := Nat.le_add_right ..
    simp only [cellRange,ReportWrite.within,h.widths,h.supplement,h.counters] at cell ext width supp
    change s.address+s.data.length ≤ pre.counters+2*pre.bound.cells
    omega

/-- Cell writes leave untouched the task windows and cube lookup banks. -/
theorem ReportAllocation.outsideMiddle (h : ReportAllocation pre post banks l cs q)
    (s : ReportWrite) (hs : s∈cellWrites cs q) : s.address+s.data.length ≤ pre.merged ∨ post.packed ≤ s.address :=
  (h.write_bank_interval s hs).imp_right And.left

/-- Every report store ends before the typed call windows or lies between the
post-task packed base and the true terminal five-word descriptor cursor. -/
theorem ReportAllocation.write_zone (h : ReportAllocation pre post banks l cs q)
    (s : ReportWrite) (hs : s∈cellWrites cs q) :
    s.address+s.data.length ≤ pre.limit ∨
      post.packed ≤ s.address ∧ s.address+s.data.length ≤ (cs.foldl (fun a c => c.after a) q).descriptors := by
  apply (h.write_bank_interval s hs).imp_left
  intro low
  simp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four]
  omega

/-- All native store blocks, including the final frame-35 count, are pairwise
disjoint in the allocated receiving, pre-task and post-task banks. -/
theorem ReportAllocation.prepareWrites_pairwise (h : ReportAllocation pre post banks l cs q) :
    (prepareWrites cs q).Pairwise ReportWrite.apart := by
  have distinct : cs.Pairwise ReportCell.banksApart := by
    obtain ⟨ix,num⟩ := h.owned
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    apply h.separateRows _ _ (List.getElem_mem ..) (List.getElem_mem ..)
    change cs[(⟨i,hi⟩ : Fin cs.length)].number ≠ cs[(⟨j,hj⟩ : Fin cs.length)].number
    rw [num,num]
    intro eq
    have x := ix.injective (Fin.ext eq)
    exact (Nat.ne_of_lt lt) (congrArg Fin.val x)
  obtain ⟨p,r,_⟩ := h.ends
  rw [prepareWrites,List.pairwise_append]
  refine ⟨cellWrites_pairwise cs q h.banksOrdered distinct ?_,by simp,?_⟩
  · have qr : q.refs=post.refs := h.initial ▸ rfl
    have qd : q.descriptors=post.descriptors := h.initial ▸ rfl
    exact ⟨p.le.trans qr.ge,r.le.trans qd.ge⟩
  · intro s hs t ht
    obtain rfl := List.mem_singleton.mp ht
    right
    have a := h.afterFrame s hs
    simp
    omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyAllocatedInputs
section
/-! # The native owned-cell scanner on its allocated physical inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open DiagonalTallyAllocation RoutingISA

variable {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}

/-- Opaque site strings live after the supplied and report words in their own
fixed-stride receive bank, at the address named by their genuine six-word row. -/
def SiteIntervals {l : ReportLayout} (cs : List (ReportCell l)) (description stride : ℕ) :=
  ∀ c ∈ cs, ∀ b ∈ c.bundles, c.external+c.supplied+c.tailWidth ≤ b.header.siteSlot ∧
    b.header.siteSlot+description ≤ c.external+stride

private theorem number_inj (h : ReportAllocation pre post banks l cs q)
    {c d : ReportCell l} (hc : c∈cs) (hd : d∈cs) (eqn : c.number=d.number) : c=d := by
  obtain ⟨ix,num⟩ := h.owned
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hd
  have e := ix.injective (Fin.ext ((num ⟨i,hi⟩).symm.trans (eqn.trans (num ⟨j,hj⟩))))
  have ij : i=j := congrArg Fin.val e
  subst j
  rfl

private theorem bank_past_le (h : ReportAllocation pre post banks l cs q) {c : ReportCell l}
    (hc : c∈cs) : c.external+banks.stride ≤ pre.start := by
  have n : c.number < banks.cells := h.bankNumber c hc
  have upper := Nat.mul_le_mul_right banks.stride n
  rw [Nat.succ_mul] at upper
  have before := h.bankBefore
  rw [(h.receiving c hc).1,CellBanks.Layout.bank]
  omega

private theorem guess_apart_site (h : ReportAllocation pre post banks l cs q) {description : ℕ}
    (site : SiteIntervals cs description banks.stride)
    {c d : ReportCell l} (hc : c∈cs) (hd : d∈cs) {b : ReportBundle} (hb : b∈c.bundles) :
    d.external+d.supplied+d.tailWidth ≤ b.header.siteSlot ∨
    b.header.siteSlot+description ≤ d.external+d.supplied := by
  obtain ⟨afterTail,within⟩ := site c hc b hb
  obtain ⟨dcap,droom⟩ := h.receiving d hd
  have cbase := (h.receiving c hc).1
  rcases lt_trichotomy c.number d.number with lt|same|gt
  · have bound := Nat.mul_le_mul_right banks.stride lt
    rw [Nat.succ_mul] at bound
    simp only [cbase,dcap,CellBanks.Layout.bank] at *
    omega
  · exact (number_inj h hc hd same) ▸ Or.inl afterTail
  · have bound := Nat.mul_le_mul_right banks.stride gt
    rw [Nat.succ_mul] at bound
    simp only [cbase,dcap,CellBanks.Layout.bank] at *
    omega

private def inputAddresses {l : ReportLayout} (cs : List (ReportCell l)) (banks : CellBanks.Layout)
    (pre : BeforeTasks) (description a : ℕ) : Prop :=
  a < banks.bankStart ∨ (pre.six ≤ a ∧ a < pre.limit) ∨
    ∃ c∈cs, ∃ b∈c.bundles, b.header.siteSlot ≤ a ∧ a < b.header.siteSlot+description

private theorem partitions (h : ReportAllocation pre post banks l cs q) :
    banks.bankStart ≤ pre.start ∧ pre.start ≤ pre.supplement ∧ pre.supplement ≤ pre.counters ∧
      pre.counters+2*pre.bound.cells ≤ pre.six ∧ pre.six+6*pre.bound.cells ≤ pre.bundleTable ∧
      pre.bundleTable+6*pre.bound.bundles ≤ pre.limit ∧ pre.limit ≤ post.start ∧
      post.start ≤ post.packed ∧ post.packed < post.refs ∧ post.refs < post.descriptors ∧ post.descriptors < post.fresh := by
  have bb := h.bankBefore
  have ab := h.preBefore
  simp only [BeforeTasks.supplement,BeforeTasks.tailWidths,BeforeTasks.counters,BeforeTasks.six,BeforeTasks.four,
    BeforeTasks.merged,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.limit,AfterTasks.packed,AfterTasks.ids,
    AfterTasks.lookupRefs,AfterTasks.lookupRows,AfterTasks.refs,AfterTasks.descriptors,AfterTasks.fresh] at ab ⊢
  omega

/-- Every original control, owned and grouped header, and delivered site remains readable
through every prefix of the chronological writes, including writes to another cell's bank. -/
private theorem readsClear (h : ReportAllocation pre post banks l cs q) {description : ℕ}
    (site : SiteIntervals cs description banks.stride) :
    ReportReadsClear (inputAddresses cs banks pre description) (cellWrites cs q) := by
  intro a ha s hs
  have parts := partitions h
  have aBound : a<pre.limit := by
    rcases ha with small|interval|⟨c,hc,b,hb,_,hi⟩
    · omega
    · exact interval.2
    · have within := (site c hc b hb).2
      have bound := bank_past_le h hc
      omega
  rcases cellWrites_range cs q s hs with stream|⟨d,hd,cell⟩
  · simp only [cursorRange,ReportWrite.within,h.initial] at stream
    omega
  · have db := h.banksOrdered d hd
    have dn := h.number_lt d hd
    have dx := (h.receiving d hd).1
    simp only [ReportCell.banksOrdered,h.widths,BeforeTasks.tailWidths,h.supplement,h.stride,h.counters] at db
    simp only [cellRange,ReportWrite.within,h.widths,BeforeTasks.tailWidths,h.supplement,h.stride,h.counters] at cell
    have dxLow : banks.bankStart ≤ d.external := by rw [dx,CellBanks.Layout.bank]; omega
    rcases ha with small|interval|⟨c,hc,b,hb,lo,hi⟩
    · omega
    · omega
    · have bEnd := (site c hc b hb).2.trans (bank_past_le h hc)
      have apart := guess_apart_site h site hc hd hb
      omega

private theorem prior_le_descriptor {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    (hq : 5*q.prior ≤ q.descriptors) :
    let e := cs.foldl (fun a c => c.after a) q
    5*e.prior ≤ e.descriptors := by
  induction cs generalizing q with
  | nil => exact hq
  | cons c cs ih =>
    apply ih (c.after q)
    rw [c.after_prior,(cell_after_fields c q).2.2]
    simp only [ReportCell.operands,List.length_append,List.length_ofFn,bundleOperands_length,ReportCell.countFrame]
    omega

/-- Physical preconditions for every native iteration, starting with the actual initial
cursors of the pre- and post-task allocations. All memory hypotheses are on the original
memory, before the first scanner instruction. -/
theorem ReportAllocation.cellInputs (h : ReportAllocation pre post banks l cs q) (w description : ℕ)
    (m : ℕ → ℕ) (controls : l.ScannerControls m)
    (headers : CellPacket.WordsAt m l.headers (cs.flatMap ReportCell.headerWords))
    (received : ∀ c ∈ cs, c.Received w description m)
    (site : SiteIntervals cs description banks.stride) (controlBefore : l.control+28 ≤ banks.bankStart)
    (range : ∀ c ∈ cs, c.first+c.bundles.length ≤ pre.bound.bundles)
    (privateEnd : ∀ c ∈ cs, c.privateWires+c.supplied+c.tailWidth<2^w)
    (width : l.fieldWidth ≤ w) (coords : l.parameters+l.gadgets<2^w) (room : post.fresh<2^w) :
    cellInputs w description cs q l.headers m := by
  have parts := partitions h
  have n := h.owned_le
  have heads : l.headers+6*cs.length ≤ pre.limit := by rw [h.headers]; omega
  have ep := h.ends
  have prior := prior_le_descriptor cs q (by simp [h.initial])
  refine cellInputs_of_received cs q w description l.headers m m (inputAddresses cs banks pre description)
      (fun _ _ => rfl) (readsClear h site) headers ?_ received ?_ controls ?_
      (by omega) (by rw [h.counters]; omega) width coords (by omega) ?_ ?_
  · intro i hi
    exact Or.inr (.inl ⟨by rw [h.headers]; omega,by omega⟩)
  · intro c hc
    constructor
    · intro i hi
      have bound := range c hc
      rw [h.table]
      exact Or.inr (.inl ⟨by omega,by omega⟩)
    · intro b hb j
      exact Or.inr (.inr ⟨c,hc,b,hb,by omega,by have := j.isLt; omega⟩)
  · intro j hj
    exact Or.inl (by omega)
  · intro c hc
    have g := h.banksOrdered c hc
    simp only [ReportCell.banksOrdered] at g
    have lim := range c hc
    have raw (b : ReportBundle) (hb : b∈c.bundles) :=
      (site c hc b hb).2.trans (bank_past_le h hc)
    have pq : q.packed=post.packed := h.initial ▸ rfl
    have w0 : l.tailWidths=pre.start := h.widths
    refine ⟨by rw [h.table]; omega,by omega,privateEnd c hc,by omega,by omega,?_,fun b hb => ?_⟩
    · rw [h.widths]
      have num := h.number_lt c hc
      change pre.start+c.number < 2^w
      have same : pre.supplement=pre.start+pre.bound.cells := rfl
      omega
    · exact (raw b hb).trans (by omega)
  · obtain ⟨p,r,d⟩ := ep
    refine ⟨?_,?_,d.trans room,?_⟩
    · exact h.initial ▸ p
    · exact h.initial ▸ r
    · omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyAllocatedInputsDirectory
section
/-! # Recovering the scanner input from the actual grouped directory and owned-row producers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open RoutingISA Packing.BundleDirectory DiagonalTallyAllocation
open TypedTaskBuilder

variable (d : Packing.BundleDirectory.Layout) (rows : CellControlRows.Layout) (l : ReportLayout)
    (owner : Fin d.bundles → Fin d.cells) (source : Fin d.bundles → ReportBundle)

/-- The marker-free public directory physically produced by stable grouping. -/
def grouped (m : ℕ → ℕ) :=
  d.image (groups owner fun j => (source j).header) m d.cells

/-- True private-assignment and receiving-bank bases are the same operands consumed
by the six-word native row producer, with the original sites in stable source order. -/
def directoryCell (mem : ℕ → ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool) (c : ℕ) : ReportCell l :=
  ⟨c,mem (rows.banks+2*c+1),mem (rows.offsets+2*rows.cables+c),mem (rows.live+2*rows.ports+c),
    «prefix» (groups owner fun j => (source j).header) c,(sourceRows owner c).map source,counts c⟩

/-- Compact traversal in the exact owned ordinal order published to frame slot 90. -/
noncomputable def directoryCells (mem : ℕ → ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool) :=
  List.ofFn fun i : Fin (rows.before mem rows.cells) =>
    directoryCell d rows l owner source mem counts (globalCell rows.toLayout mem i.val)

private theorem sixRows {α : Type*} (mem : ℕ → ℕ) (field : α → List ℕ) (fixed : ∀ a, (field a).length=6)
    (xs : List α) (base : ℕ) (atRow : ∀ i : Fin xs.length, CellPacket.WordsAt mem (base+6*i.val) (field xs[i.val])) :
    CellPacket.WordsAt mem base (xs.flatMap field) := by
  induction xs generalizing base with
  | nil => intro i; exact i.elim0
  | cons x xs ih =>
    have hx : CellPacket.WordsAt mem base (field x) := by simpa using atRow ⟨0,by simp⟩
    have tail := ih (base+6) (fun i => by
      have hh := atRow ⟨i.val+1,by simp⟩
      simpa [Nat.mul_add,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh)
    simp only [List.flatMap_cons]
    intro i
    by_cases before : i.val < (field x).length
    · rw [List.getElem_append_left before]
      exact hx ⟨i.val,before⟩
    · rw [List.getElem_append_right (Nat.le_of_not_gt before)]
      have hi := i.isLt
      simp only [List.length_append] at hi
      let j : Fin (xs.flatMap field).length := ⟨i.val-(field x).length,by omega⟩
      have addr : base+i.val=base+6+j.val := by dsimp [j]; have := fixed x; omega
      rw [addr]
      exact tail j

/-- The ABI and both independently produced tables use the allocated addresses. -/
structure Bindings (pre : BeforeTasks) (d : Packing.BundleDirectory.Layout) (rows : CellControlRows.Layout)
    (l : ReportLayout) : Prop where
  cells : rows.cells=d.cells
  cellLimit : d.cells ≤ pre.bound.cells
  bundleLimit : d.bundles ≤ pre.bound.bundles
  ranges : d.ranges=pre.ranges
  output : d.output=pre.bundleTable
  scannerRanges : rows.ranges=d.ranges
  frame : rows.frame=l.frame
  four : rows.four=pre.four
  six : rows.six=pre.six

private theorem published_read (r : CellControlRows.Layout) (m : ℕ → ℕ) (a : ℕ)
    (h : ¬r.outputs a) : r.published m a=m a := by
  have ne : a≠r.frame+90 := fun he => h (.inr (.inr he))
  rw [CellControlRows.Layout.published,Function.update_of_ne ne,CellControlRows.image_outside _ _ le_rfl h]

private theorem imageRows {pre : BeforeTasks} (bind : Bindings pre d rows l) {w : ℕ} (room : rows.Room w)
    (m : ℕ → ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool) (head : l.headers=pre.six) :
    let mem := grouped d owner source m
    CellPacket.WordsAt (rows.published mem) l.headers ((directoryCells d rows l owner source mem counts).flatMap
      ReportCell.headerWords) := by
  intro mem
  apply sixRows _ _ (fun _ => rfl)
  intro j
  have hj : j.val < rows.before mem rows.cells := by simpa [directoryCells] using j.isLt
  let n := globalCell rows.toLayout mem j.val
  have hn : n < d.cells := bind.cells ▸ (global_spec rows.toLayout mem hj).1
  let g := groups owner fun i => (source i).header
  have sep : apart d.ranges (2*d.cells) d.output (6*d.bundles) := Or.inl (by
    rw [bind.ranges,bind.output,BeforeTasks.bundleTable]; have := bind.cellLimit; omega)
  have ⟨range,_⟩ := d.image_cell g m (prefix_groups ..) sep d.cells le_rfl n hn
  have first : mem (d.ranges+2*n)=«prefix» g n := by simpa [mem,grouped,g] using range ⟨0,by simp⟩
  have past : mem (d.ranges+2*n+1)=«prefix» g (n+1) := by simpa [mem,grouped,g] using range ⟨1,by simp⟩
  have header := (CellControlRows.published_rows rows mem room hj).1
  change CellPacket.WordsAt (rows.published mem) (rows.six+6*j.val) (rows.rowSix mem n) at header
  rw [bind.six,←head] at header
  simp only [directoryCells,List.getElem_ofFn]
  change CellPacket.WordsAt (rows.published mem) (l.headers+6*j.val) (directoryCell d rows l owner source mem counts n).headerWords
  simpa only [CellControlRows.Layout.rowSix,bind.scannerRanges,first,past,prefix_succ,g,groups,
    List.length_map,ReportCell.headerWords,directoryCell] using header

private theorem data_banks {pre : BeforeTasks} (bind : Bindings pre d rows l) :
    rows.four+4*rows.cells ≤ d.output ∧ rows.six+6*rows.cells ≤ d.output ∧
      pre.start ≤ rows.four ∧ pre.start ≤ rows.six ∧ pre.start ≤ d.ranges ∧ pre.start ≤ d.output := by
  have n := bind.cellLimit
  simp only [bind.four,bind.six,bind.cells,bind.output,bind.ranges,BeforeTasks.bundleTable,BeforeTasks.ranges,
    BeforeTasks.six,BeforeTasks.four,BeforeTasks.merged,BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths]
  omega

/-- The original physical input obtained by composing the two directory producers. -/
structure InputData {l : ReportLayout} (cs : List (ReportCell l)) (w description bundleLimit : ℕ)
    (m : ℕ → ℕ) : Prop where
  controls : l.ScannerControls m
  headers : CellPacket.WordsAt m l.headers (cs.flatMap ReportCell.headerWords)
  received : ∀ c ∈ cs, c.Received w description m
  ranges : ∀ c ∈ cs, c.first+c.bundles.length ≤ bundleLimit

/-- The chronological pre-task scanner inputs follow from the actual marker-free sort output,
independent owned-row publisher, and the one-copy private strings in the incoming banks.
The two producers can execute before the scanner without invalidating the opaque payload. -/
theorem physicalInput_owned {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout} {q : ReportCursor}
    (bind : Bindings pre d rows l) (w description : ℕ) (m : ℕ → ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (rowRoom : rows.Room w) (ctl : l.ScannerControls m) (controlBefore : l.control+28 ≤ banks.bankStart)
    (ctlFrame : l.control+28 ≤ l.frame ∨ l.frame+96 ≤ l.control)
    (receipt : ∀ j, (∃ c∈directoryCells d rows l owner source (grouped d owner source m) counts, (owner j).val=c.number) →
      (source j).delivered l description m ∧ (source j).SiteRoom l w description) :
    let mem := grouped d owner source m
    let cs := directoryCells d rows l owner source mem counts
    ReportAllocation pre post banks l cs q → SiteIntervals cs description banks.stride →
      InputData cs w description pre.bound.bundles (rows.published mem) := by
  intro mem cs alloc slots
  let g := groups owner fun j => (source j).header
  have cuts := data_banks d rows l bind
  have before := alloc.bankBefore
  have frame := alloc.frameBefore
  have unchanged (a : ℕ) (lo : a<pre.start) (ne : a≠l.frame+90) : rows.published mem a=m a := by
    rw [published_read _ _ _ (by simp only [CellControlRows.Layout.outputs,bind.frame]; omega)]
    exact d.image_outside g m d.cells a (.inl (by omega)) (.inl (by omega))
  have cword (j : ℕ) (hj : j<28) := unchanged (l.control+j) (by omega) (by omega)
  have controls : l.ScannerControls (rows.published mem) :=
    ⟨(cword 12 (by decide)).trans ctl.supplement,(cword 13 (by decide)).trans ctl.stride,
      (cword 14 (by decide)).trans ctl.counters,(cword 7 (by decide)).trans ctl.widths⟩
  have canonical (c : ReportCell l) (hc : c∈cs) :
      c=directoryCell d rows l owner source mem counts c.number ∧ c.number<d.cells := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
    exact ⟨rfl,bind.cells ▸ (global_spec rows.toLayout mem i.isLt).1⟩
  refine ⟨controls,imageRows d rows l owner source bind rowRoom m counts alloc.headers,?_,?_⟩
  · intro c hc
    obtain ⟨real,hn⟩ := canonical c hc
    have first : c.first=«prefix» g c.number := congrArg ReportCell.first real
    have bundles : c.bundles=(sourceRows owner c.number).map source := congrArg ReportCell.bundles real
    have sep : apart d.ranges (2*d.cells) d.output (6*d.bundles) := Or.inl (by
      rw [bind.ranges,bind.output,BeforeTasks.bundleTable]; have := bind.cellLimit; omega)
    obtain ⟨_,row⟩ := d.image_cell g m (prefix_groups ..) sep d.cells le_rfl c.number hn
    constructor
    · rw [first,bundles,alloc.table,←bind.output]
      have same : ((sourceRows owner c.number).map source).flatMap (fun b => b.header.words)=cellWords g c.number := by
        simp [cellWords,g,groups,List.flatMap_map]
      rw [same]
      intro j
      rw [published_read _ _ _ (by
        have fr := rowRoom.outputApart.2.1
        simp only [CellControlRows.Layout.outputs]; omega)]
      exact row j
    · intro b hb
      have bounds := slots c hc b hb
      have cb := (alloc.receiving c hc).1
      have num : c.number < banks.cells := alloc.bankNumber c hc
      have stop := Nat.mul_le_mul_right banks.stride num
      rw [Nat.succ_mul] at stop
      rw [bundles,List.mem_map] at hb
      obtain ⟨i,hit,rfl⟩ := hb
      obtain ⟨raw,fit⟩ := receipt i ⟨c,hc,mem_sourceRows.mp hit⟩
      refine ⟨?_,fit⟩
      intro j
      rw [unchanged _ ?_ ?_]
      · exact raw j
      all_goals simp only [cb,CellBanks.Layout.bank] at bounds
      all_goals have := j.isLt
      all_goals omega
  · intro c hc
    obtain ⟨real,hn⟩ := canonical c hc
    have first : c.first=«prefix» g c.number := congrArg ReportCell.first real
    have bundles : c.bundles=(sourceRows owner c.number).map source := congrArg ReportCell.bundles real
    rw [first,bundles,List.length_map]
    have len : (sourceRows owner c.number).length=(g c.number).length := by simp [g,groups]
    rw [len,←prefix_succ]
    exact (prefix_mono g hn).trans ((prefix_groups ..).le.trans bind.bundleLimit)

/-- The same report inputs are available when all original bundle words are resident. -/
theorem physicalInput {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout} {q : ReportCursor}
    (bind : Bindings pre d rows l) (w description : ℕ) (m : ℕ → ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (rowRoom : rows.Room w) (ctl : l.ScannerControls m) (controlBefore : l.control+28 ≤ banks.bankStart)
    (ctlFrame : l.control+28 ≤ l.frame ∨ l.frame+96 ≤ l.control)
    (receipt : ∀ j, (source j).delivered l description m ∧ (source j).SiteRoom l w description) :
    let mem := grouped d owner source m
    let cs := directoryCells d rows l owner source mem counts
    ReportAllocation pre post banks l cs q → SiteIntervals cs description banks.stride →
      InputData cs w description pre.bound.bundles (rows.published mem) :=
  physicalInput_owned d rows l owner source bind w description m counts rowRoom ctl controlBefore ctlFrame (fun j _ => receipt j)

/-- The chronological pre-task scanner inputs follow from the actual marker-free sort output,
independent owned-row publisher, and the one-copy private strings in the incoming banks.
The two producers can execute before the scanner without invalidating the opaque payload. -/
theorem cellInputs {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout} {q : ReportCursor}
    (bind : Bindings pre d rows l) (w description : ℕ) (m : ℕ → ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (rowRoom : rows.Room w) (ctl : l.ScannerControls m) (controlBefore : l.control+28 ≤ banks.bankStart)
    (ctlFrame : l.control+28 ≤ l.frame ∨ l.frame+96 ≤ l.control)
    (receipt : ∀ j, (source j).delivered l description m ∧ (source j).SiteRoom l w description)
    (width : l.fieldWidth ≤ w) (coords : l.parameters+l.gadgets < 2^w) (space : post.fresh < 2^w) :
    let mem := grouped d owner source m
    let cs := directoryCells d rows l owner source mem counts
    ReportAllocation pre post banks l cs q → SiteIntervals cs description banks.stride →
      (∀ c ∈ cs, c.privateWires+c.supplied+c.tailWidth < 2^w) →
      DiagonalTallyCellReports.cellInputs w description cs q l.headers (rows.published mem) := by
  intro mem cs alloc slots privateEnd
  have data := physicalInput d rows l owner source bind w description m counts rowRoom ctl controlBefore
    ctlFrame receipt alloc slots
  exact alloc.cellInputs w description (rows.published mem) data.controls data.headers data.received
    slots controlBefore data.ranges privateEnd width coords space

end DiagonalTallyCellReports.ReportDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCanonicalReportDirectory
section
/-! # Original report cells from the mathematical owner and width arrays -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open Packing.BundleDirectory RoutingISA TypedTaskBuilder

variable {J C : ℕ} (l : ReportLayout) (home : Fin J → Fin C) (payload : Fin J → ReportBundle)

/-- A cell's unfilled report holds its original sidecars, at the same offset
as in the native stable bundle grouping. -/
def sourceCell (bank supply privateWidth : ℕ → ℕ) (digits : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (c : ℕ) : ReportCell l :=
  ⟨c,bank c,supply c,privateWidth c,«prefix» (groups home fun j => (payload j).header) c,
    (sourceRows home c).map payload,digits c⟩

/-- The source's per-team row list is determined even before a native
execution has been selected. It contains the actual owned cells in increasing
global order and uses the source bundle ordinal to break ties. -/
def sourceCells (team : ℕ) (who bank supply privateWidth : ℕ → ℕ)
    (digits : ℕ → Fin l.gadgets → Fin l.countWidth → Bool) : List (ReportCell l) :=
  ((List.range C).filter fun c => decide (who c=team)).map (sourceCell l home payload bank supply privateWidth digits)

variable (d : Packing.BundleDirectory.Layout) (rows : CellControlRows.Layout)
    (host : Fin d.bundles → Fin d.cells) (source : Fin d.bundles → ReportBundle)

/-- Reading the four physical columns suffices to identify every file of
actual native candidates with this independently indexed mathematical source. -/
theorem directoryCells_sourceCells (m : ℕ → ℕ) (size : rows.cells=d.cells)
    (who bank supply privateWidth : ℕ → ℕ) (digits : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (read : ∀ c<d.cells, rows.owner m c=who c ∧ m (rows.banks+2*c+1)=bank c ∧
      m (rows.offsets+2*rows.cables+c)=supply c ∧ m (rows.live+2*rows.ports+c)=privateWidth c) :
    directoryCells d rows l host source m digits=sourceCells l host source rows.team who bank supply privateWidth digits := by
  let ids := List.ofFn fun i : Fin (rows.before m rows.cells) => globalCell rows.toLayout m i.val
  have enumerated : ids=(List.range d.cells).filter (fun c => decide (who c=rows.team)) := by
    refine (globalCell_prefix rows.toLayout m _ le_rfl).trans ?_
    rw [size]
    apply List.filter_congr
    intro c hc
    rw [(read c (List.mem_range.mp hc)).1]
  change (List.ofFn _) = _
  rw [show (List.ofFn fun i : Fin (rows.before m rows.cells) =>
        directoryCell d rows l host source m digits (globalCell rows.toLayout m i.val)) =
      ids.map (directoryCell d rows l host source m digits) by simp [ids, List.map_ofFn,Function.comp_def]]
  rw [enumerated]
  apply List.map_congr_left
  intro c hc
  obtain ⟨_,b,s,p⟩ := read c (List.mem_range.mp (List.mem_filter.mp hc).1)
  simp only [directoryCell,sourceCell,b,s,p]

end DiagonalTallyCellReports.ReportDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyControlWordRoom
section
/-! # Word bounds for the native report controls -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace DiagonalTallyAllocation

/-- The reference and operand reservations for one cell contain the gadget
bits and the gadget-coordinate words counted by control 16. -/
theorem AfterTasks.stride_le_localBase (a : AfterTasks) (cells : 0 < a.bound.cells) :
    1 + a.bound.gadgets*(1+a.bound.countWidth) ≤ a.localBase := by
  have one := Nat.le_mul_of_pos_left a.bound.gadgets cells
  have bits := Nat.mul_le_mul_right a.bound.countWidth one
  rw [localBase, a.footprint]
  simp only [Bounds.operands, Nat.mul_add, Nat.mul_one]
  omega

/-- The before-task control addresses fit below the physical limit.
Control 16 takes its count stride from the same layout as the post-task bank. -/
theorem BeforeTasks.controls_fit {w : ℕ} (a : BeforeTasks) (post : AfterTasks)
    (bounds : post.bound = a.bound) (cells : 0 < a.bound.cells)
    (beforeFits : a.limit < 2^w) (postFits : post.localBase < 2^w)
    (previous : ℕ → ℕ) (prevFits : ∀ i < 37, previous i < 2^w) :
    ∀ i < 37, a.controls previous i < 2^w := by
  have supplement := Nat.le_mul_of_pos_left a.bound.supplementStride cells
  have stride : a.bound.supplementStride < 2^w := by
    rw [a.footprint] at beforeFits
    omega
  have digit := post.stride_le_localBase (bounds.symm ▸ cells)
  rw [bounds] at digit
  unfold BeforeTasks.limit BeforeTasks.bundleTable BeforeTasks.ranges BeforeTasks.six BeforeTasks.four
    BeforeTasks.merged BeforeTasks.counters BeforeTasks.supplement at beforeFits
  intro i hi
  unfold BeforeTasks.controls
  split <;> first
    | exact prevFits _ hi
    | exact stride
    | exact digit.trans_lt postFits
    | omega
    | (simp only [BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four,
        BeforeTasks.merged,BeforeTasks.counters,BeforeTasks.supplement]; omega)

/-- The post-task pointer fields and gadget count fit the allocated post-task
bank, while the two scanner format words and count bit width fit their types. -/
theorem AfterTasks.controls_fit {w : ℕ} (a : AfterTasks)
    (cells : 0 < a.bound.cells) (count : a.bound.countWidth ≤ w) {fieldWidth bodyCap : ℕ}
    (fieldFits : fieldWidth < 2^w) (bodyFits : bodyCap < 2^w) (postFits : a.localBase < 2^w)
    (previous : ℕ → ℕ) (prevFits : ∀ i < 37, previous i < 2^w) :
    ∀ i < 37, a.controls fieldWidth bodyCap previous i < 2^w := by
  have countFits : a.bound.countWidth < 2^w := count.trans_lt Nat.lt_two_pow_self
  have gadgetsFit : a.bound.gadgets < 2^w := by
    have stride := a.stride_le_localBase cells
    have gadget := Nat.le_mul_of_pos_right a.bound.gadgets (by omega : 0 < 1+a.bound.countWidth)
    omega
  unfold AfterTasks.localBase AfterTasks.fresh AfterTasks.descriptors AfterTasks.refs at postFits
  intro i hi
  unfold AfterTasks.controls
  split <;> first
    | exact prevFits _ hi
    | exact fieldFits
    | exact bodyFits
    | exact countFits
    | exact gadgetsFit
    | omega
    | (simp only [AfterTasks.refs]; omega)

end DiagonalTallyAllocation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyReportChoiceCover
section
/-! # Exhausting every native path of the sparse cell report preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- Every terminating native path has exactly the prescribed shape of choices, writes
the count and use bits from that very tape, and pays the sparse stage clock. The
arithmetic input condition is evaluated for each possible report tape. -/
theorem prepareCellReports_cover {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : ReportLayout) (cs : List (ReportCell l)) (q : ReportCursor)
    (description : ℕ) (fp : (pub 0).val=l.frame) (zero : q.prior=0)
    (seed : l.seed q cs.length (readings m)) (frame : l.frame+95<2^w) (ctl : l.control+27<2^w)
    (headerRoom : l.headers+6*cs.length<2^w) (raw : l.fieldWidth+l.bodyCap<2^w)
    (input : ∀ a : ℕ → Bool, cellInputs w description (tapeCells a 0 cs) q l.headers (readings m))
    {es t mt} (run : Runs pub mac prepareCellReports s m es t mt) :
    ∃ a : ℕ → Bool, let rows := tapeCells a 0 cs
      TraceOK es (reportBits rows) es.length ∧
      traceCost es ≤ prepareSetup.slots+cellTicks rows q+(writeFrame 32 60 61 35).slots ∧
      readings mt=Function.update (cellImages rows q (readings m)) (l.frame+35) (cellOperands rows q).length := by
  let n := (reportBits cs).length
  let stream := es.flatMap TeamRAM.Event.choices++List.replicate n false
  let a : ℕ → Bool := fun i => stream[i]?.getD false
  have long : n ≤ stream.length := by simp [stream]
  have exactBits : reportBits (tapeCells a 0 cs)=stream.take n := by
    rw [tapeCells_bits]
    apply List.ext_getElem
    · simp [reportSlice,n,long]
    · intro i hi hj
      have fit : i<stream.length := by simp [reportSlice] at hi; omega
      simp [reportSlice,a,fit]
  obtain ⟨fs,u,mu,r,tr,cost,mem⟩ := prepareCellReports_runs pub mac s m l (tapeCells a 0 cs) q description
    fp zero (by simpa using seed) frame ctl (by simpa using headerRoom) raw (input a)
  have same : es.flatMap TeamRAM.Event.choices++List.replicate n false=fs.flatMap TeamRAM.Event.choices++stream.drop n := by
    rw [tr.2.1,exactBits,List.take_append_drop]
  obtain ⟨rfl,_,rfl⟩ := unique_returns (c := prepareCellReports) (by decide) run r same
  exact ⟨a,tr,cost,mem⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyAllocatedInputsTape
section
/-! # The original received and allocated inputs support every possible report tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open DiagonalTallyAllocation RoutingISA

private theorem tape_map {l : ReportLayout} {α : Type*} (a : ℕ → Bool) (f : ReportCell l → α)
    (same : ∀ c j, f (c.withTape a j)=f c) (cs : List (ReportCell l)) (j : ℕ) :
    (tapeCells a j cs).map f=cs.map f := by
  induction cs generalizing j <;> simp [tapeCells, *]

private theorem from_cells {l : ReportLayout} (a : ℕ → Bool) (cs : List (ReportCell l)) (p : ℕ)
    {d : ReportCell l} (h : d ∈ tapeCells a p cs) : ∃ c∈cs, ∃ j, d=c.withTape a j := by
  induction cs generalizing p with
  | nil => simp [tapeCells] at h
  | cons c cs ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨c,List.mem_cons_self,p,rfl⟩
    · obtain ⟨b,hb,j,rfl⟩ := ih _ h
      exact ⟨b,.tail _ hb,j,rfl⟩

private theorem from_bundles (a : ℕ → Bool) (bs : List ReportBundle) (p : ℕ) {s : ReportBundle}
    (h : s ∈ tapeBundles a p bs) : ∃ b∈bs, ∃ j, s=b.withTape a j := by
  induction bs generalizing p with
  | nil => simp [tapeBundles] at h
  | cons b bs ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨b,List.mem_cons_self,p,rfl⟩
    · obtain ⟨d,hd,j,rfl⟩ := ih _ h
      exact ⟨d,.tail _ hd,j,rfl⟩

private theorem tape_supplement (a : ℕ → Bool) (bs : List ReportBundle) (p : ℕ) :
    supplementWords (tapeBundles a p bs)=supplementWords bs := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih =>
    simp only [tapeBundles,supplementWords,List.map_cons,List.sum_cons]
    exact congrArg (fun n => 9*b.positions.length+6+n) (ih _)

private theorem tape_headers (a : ℕ → Bool) (bs : List ReportBundle) (p : ℕ) :
    (tapeBundles a p bs).flatMap (fun b => b.header.words)=bs.flatMap (fun b => b.header.words) := by
  induction bs generalizing p <;> simp [tapeBundles,ReportBundle.withTape, *]

private theorem tape_Received {l : ReportLayout} {c : ReportCell l} {w description : ℕ} {m : ℕ → ℕ}
    (h : c.Received w description m) (a : ℕ → Bool) (p : ℕ) : (c.withTape a p).Received w description m := by
  refine ⟨?_,?_⟩
  · simpa only [ReportCell.withTape,tape_headers] using h.headers
  · intro b hb
    obtain ⟨d,hd,j,rfl⟩ := from_bundles a c.bundles _ hb
    obtain ⟨del,room⟩ := h.sites d hd
    exact ⟨del,⟨room.body,room.descriptionRoom,room.values,room.marked,room.padding,room.translated⟩⟩

variable {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}

/-- Replacing guessed bits changes none of the finite-index assignments, actual bank
volumes or original placement fields used by the physical allocation. -/
theorem ReportAllocation.tape (h : ReportAllocation pre post banks l cs q) (a : ℕ → Bool) (p : ℕ) :
    ReportAllocation pre post banks l (tapeCells a p cs) q := by
  refine ⟨h.bankCells,h.postCells,h.frameBefore,h.bankBefore,h.preBefore,h.headers,h.table,h.widths,
    h.supplement,h.stride,h.counters,h.gadgets,h.countWidth,h.initial,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨ix,number⟩ := h.owned
    let eqLen := tapeCells_length a p cs
    let ord := finCongr eqLen
    refine ⟨ord.toEmbedding.trans ix,?_⟩
    intro i
    have same := tape_map a ReportCell.number (fun _ _ => rfl) cs p
    have hn := congrArg (fun xs : List ℕ => xs[i.val]?) same
    have left : i.val < (tapeCells a p cs).length := i.isLt
    have right : i.val < cs.length := (ord i).isLt
    simp only [List.getElem?_map,List.getElem?_eq_getElem left,List.getElem?_eq_getElem right,
      Option.map_some,Option.some.injEq] at hn
    exact hn.trans (number (ord i))
  · intro d hd
    obtain ⟨c,hc,j,rfl⟩ := from_cells a cs p hd
    change c.external=banks.bank c.number ∧ c.supplied+(c.withTape a j).tailWidth ≤ banks.stride
    rw [ReportCell.withTape_tailWidth]
    exact h.receiving c hc
  · intro d hd
    obtain ⟨c,hc,j,rfl⟩ := from_cells a cs p hd
    simpa only [ReportCell.withTape,tape_supplement] using h.supplements c hc
  · rw [tape_map a _ (by intro c j; simp [ReportCell.withTape])]
    exact h.bundleCount
  · intro d hd b hb
    obtain ⟨c,hc,j,rfl⟩ := from_cells a cs p hd
    obtain ⟨s,hs,k,rfl⟩ := from_bundles a c.bundles _ hb
    exact h.marked c hc s hs
  · unfold teamWeighted
    rw [tape_map a _ (by intro c j; simp [ReportCell.withTape,weightedCopies])]
    exact h.uses

/-- The native traversal's original-memory precondition is valid for every report tape,
with precisely the same control words, private receipts and reserved capacities. -/
theorem ReportAllocation.cellInputs_tape (h : ReportAllocation pre post banks l cs q) (w description : ℕ)
    (m : ℕ → ℕ) (data : ReportDirectory.InputData cs w description pre.bound.bundles m)
    (site : SiteIntervals cs description banks.stride) (controlBefore : l.control+28 ≤ banks.bankStart)
    (privateEnd : ∀ c ∈ cs, c.privateWires+c.supplied+c.tailWidth<2^w)
    (width : l.fieldWidth ≤ w) (coords : l.parameters+l.gadgets<2^w) (room : post.fresh<2^w)
    (a : ℕ → Bool) (p : ℕ) : DiagonalTallyCellReports.cellInputs w description (tapeCells a p cs) q l.headers m := by
  refine (h.tape a p).cellInputs w description m data.controls ?_ ?_ ?_ controlBefore ?_ ?_ width coords room
  · have eqn := congrArg List.flatten (tape_map a ReportCell.headerWords (fun c j => c.withTape_headerWords a j) cs p)
    change (tapeCells a p cs).flatMap ReportCell.headerWords=cs.flatMap ReportCell.headerWords at eqn
    rw [eqn]
    exact data.headers
  · intro d hd
    obtain ⟨c,hc,j,rfl⟩ := from_cells a cs p hd
    exact tape_Received (data.received c hc) a j
  · intro d hd b hb
    obtain ⟨c,hc,j,rfl⟩ := from_cells a cs p hd
    obtain ⟨s,hs,k,rfl⟩ := from_bundles a c.bundles _ hb
    rw [ReportCell.withTape_tailWidth]
    exact site c hc s hs
  · intro d hd
    obtain ⟨c,hc,j,rfl⟩ := from_cells a cs p hd
    simpa only [ReportCell.withTape,tapeBundles_length] using data.ranges c hc
  · intro d hd
    obtain ⟨c,hc,j,rfl⟩ := from_cells a cs p hd
    rw [ReportCell.withTape_tailWidth]
    exact privateEnd c hc

namespace ReportDirectory

/-- Every choice tape is executable against the true published memory and the same
fixed allocation of the stable original bundle directory. -/
theorem cellInputs_tape (d : Packing.BundleDirectory.Layout) (rows : CellControlRows.Layout) (l : ReportLayout)
    (owner : Fin d.bundles → Fin d.cells) (source : Fin d.bundles → ReportBundle)
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout} {q : ReportCursor}
    (bind : Bindings pre d rows l) (w description : ℕ) (m : ℕ → ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (rowRoom : rows.Room w) (ctl : l.ScannerControls m) (controlBefore : l.control+28 ≤ banks.bankStart)
    (ctlFrame : l.control+28 ≤ l.frame ∨ l.frame+96 ≤ l.control)
    (receipt : ∀ j, (source j).delivered l description m ∧ (source j).SiteRoom l w description)
    (width : l.fieldWidth ≤ w) (coords : l.parameters+l.gadgets < 2^w) (space : post.fresh < 2^w) :
    let mem := grouped d owner source m
    let cs := directoryCells d rows l owner source mem counts
    ReportAllocation pre post banks l cs q → SiteIntervals cs description banks.stride →
      (∀ c ∈ cs, c.privateWires+c.supplied+c.tailWidth < 2^w) →
      ∀ a : ℕ → Bool, DiagonalTallyCellReports.cellInputs w description (tapeCells a 0 cs) q l.headers
        (rows.published mem) := by
  intro mem cs alloc slots privateEnd a
  have data := physicalInput d rows l owner source bind w description m counts rowRoom ctl controlBefore
    ctlFrame receipt alloc slots
  exact alloc.cellInputs_tape w description (rows.published mem) data slots controlBefore privateEnd width coords space a 0

end ReportDirectory

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepReports
section
/-! # The finite report tape of a native owned-cell traversal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalResidueRAM

variable {w : ℕ} {l : ReportLayout} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Chronological gadget count digits and expanded use flags on the actual owned cells. -/
abbrev ReportTape (cs : List (ReportCell l)) := Fin (reportBits cs).length → Bool

/-- Decode only the finite stream consumed by the stage into the physically ordered cells. -/
def cellsOfTape (cs : List (ReportCell l)) (tape : ReportTape cs) :=
  tapeCells (fun i => if h : i < (reportBits cs).length then tape ⟨i,h⟩ else false) 0 cs

@[simp] theorem cellsOfTape_bits (cs : List (ReportCell l)) (tape : ReportTape cs) :
    reportBits (cellsOfTape cs tape)=List.ofFn tape := by
  rw [cellsOfTape,tapeCells_bits]
  simp [reportSlice]

/-- Physical conditions at the entry of the compiled stage. The recursive input
condition concerns only actual addresses, stored literals and numerical room. -/
structure PreparedReportInput (pub : Arg → Word w) (m : Memory w) (cs : List (ReportCell l))
    (q : ReportCursor) (description : ℕ) : Prop where
  framePointer : (pub 0).val=l.frame
  first : q.prior=0
  seeded : l.seed q cs.length (readings m)
  frameRoom : l.frame+95<2^w
  controlRoom : l.control+27<2^w
  headerRoom : l.headers+6*cs.length<2^w
  rawRoom : l.fieldWidth+l.bodyCap<2^w
  inputs : ∀ a : ℕ → Bool, cellInputs w description (tapeCells a 0 cs) q l.headers (readings m)

variable {m : Memory w} {cs : List (ReportCell l)} {q : ReportCursor} {description : ℕ}
    (seed : PreparedReportInput pub m cs q description) (mac : TeamOpcode.Macros w 8) (s : Bank w)

/-- Given a tape, the report stage has a native return whose post-memory contains
the exact guess words, sidecar bindings, physical operand arrays and their count. -/
theorem exists_reportReturn (seed : PreparedReportInput pub m cs q description) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (tape : ReportTape cs) :
    ∃ x : Returns prepareCellReports pub mac s m, let rows := cellsOfTape cs tape
      TraceOK x.val.1 (List.ofFn tape) x.val.1.length ∧
      traceCost x.val.1 ≤ prepareSetup.slots+cellTicks rows q+(writeFrame 32 60 61 35).slots ∧
      readings x.val.2.2=Function.update (cellImages rows q (readings m)) (l.frame+35) (cellOperands rows q).length := by
  obtain ⟨es,t,mt,r,tr,cost,image⟩ := prepareCellReports_runs pub mac s m l (cellsOfTape cs tape) q description
    seed.framePointer seed.first (by simpa [cellsOfTape] using seed.seeded) seed.frameRoom seed.controlRoom
    (by simpa [cellsOfTape] using seed.headerRoom) seed.rawRoom (seed.inputs _)
  exact ⟨⟨(es,t,mt),r⟩,by simpa only [cellsOfTape_bits] using tr,cost,image⟩

/-- The equivalence includes every native return, with its own chronological event
sequence, final register bank and shared memory. It works for an empty owner too. -/
noncomputable def reportReturnEquiv (seed : PreparedReportInput pub m cs q description) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) : ReportTape cs ≃ Returns prepareCellReports pub mac s m := by
  apply Equiv.ofBijective (fun tape => (exists_reportReturn seed mac s tape).choose)
  constructor
  · intro a b same
    have ha := (exists_reportReturn seed mac s a).choose_spec.1.2.1
    have hb := (exists_reportReturn seed mac s b).choose_spec.1.2.1
    dsimp only at same
    rw [same] at ha
    exact List.ofFn_injective (ha.symm.trans hb)
  · intro x
    obtain ⟨a,tr,_,_⟩ := prepareCellReports_cover pub mac s m l cs q description
      seed.framePointer seed.first seed.seeded seed.frameRoom seed.controlRoom seed.headerRoom seed.rawRoom
      seed.inputs x.property
    let tape : ReportTape cs := fun i => a i.val
    have bits : reportBits (tapeCells a 0 cs)=List.ofFn tape := by simp [tape,tapeCells_bits,reportSlice]
    let y := (exists_reportReturn seed mac s tape).choose
    have same := prepareCellReports_unique y.property x.property
      ((exists_reportReturn seed mac s tape).choose_spec.1.2.1.trans (tr.2.1.trans bits).symm)
    exact ⟨tape,Subtype.ext (Prod.ext same.1 (Prod.ext same.2.1 same.2.2))⟩

/-- Exact choice stream, charged native work and post-memory of the forward bijection. -/
theorem reportReturnEquiv_spec (tape : ReportTape cs) :
    let x := reportReturnEquiv seed mac s tape
    let rows := cellsOfTape cs tape
    TraceOK x.val.1 (List.ofFn tape) x.val.1.length ∧
      traceCost x.val.1 ≤ prepareSetup.slots+cellTicks rows q+(writeFrame 32 60 61 35).slots ∧
      readings x.val.2.2=Function.update (cellImages rows q (readings m)) (l.frame+35) (cellOperands rows q).length :=
  (exists_reportReturn seed mac s tape).choose_spec

/-- Every finite report path has positive weight, with sparse work charged to its
owned cells, original site metadata, and actual expanded weighted occurrences. -/
theorem reportReturnEquiv_weight_cost (tape : ReportTape cs) :
    let x := reportReturnEquiv seed mac s tape
    let rows := cellsOfTape cs tape
    TeamContraction.pathWeight x.val.1 = 1 ∧
      traceCost x.val.1 ≤ 54+(79+105*l.gadgets+16*(l.gadgets*l.countWidth))*rows.length+
        129*teamOriginal rows*(l.fieldWidth+1)+131*teamWeighted rows := by
  obtain ⟨tr,cost,_⟩ := reportReturnEquiv_spec seed mac s tape
  refine ⟨?_,cost.trans (prepare_sparse_charge ..)⟩
  apply List.prod_eq_one
  intro v hv
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv
  simp [(tr.2.2 e he),TeamRAM.Sign.value]

/-- Recover the unique finite tape directly from the chronological choices of
any native return, including one obtained by cutting a longer evaluator trace. -/
theorem reportReturnEquiv_recover (x : Returns prepareCellReports pub mac s m) :
    x.val.1.flatMap TeamRAM.Event.choices=List.ofFn ((reportReturnEquiv seed mac s).symm x) := by
  have result := (reportReturnEquiv_spec seed mac s ((reportReturnEquiv seed mac s).symm x)).1.2.1
  simpa only [Equiv.apply_symm_apply] using result

/-- Finiteness of actual report paths follows from their prescribed finite choice count. -/
noncomputable abbrev reportReturnsFintype (seed : PreparedReportInput pub m cs q description)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) : Fintype (Returns prepareCellReports pub mac s m) :=
  Fintype.ofEquiv _ (reportReturnEquiv seed mac s)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepReportRows
section
/-! # Reindexing report returns by the actual cell count and use fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

private theorem redecodeBundles (a b : ℕ → Bool) (bs : List ReportBundle) (p r : ℕ) :
    tapeBundles a p (tapeBundles b r bs)=tapeBundles a p bs := by
  induction bs generalizing p r with
  | nil => rfl
  | cons c cs ih => simp [tapeBundles,ReportBundle.withTape,ReportBundle.useCount,ih]

private theorem redecodeCell {l : ReportLayout} (a b : ℕ → Bool) (c : ReportCell l) (p r : ℕ) :
    (c.withTape b r).withTape a p=c.withTape a p := by simp [ReportCell.withTape,redecodeBundles]

private theorem redecode {l : ReportLayout} (a b : ℕ → Bool) (cs : List (ReportCell l)) (p r : ℕ) :
    tapeCells a p (tapeCells b r cs)=tapeCells a p cs := by
  induction cs generalizing p r with
  | nil => rfl
  | cons c cs ih => simp [tapeCells,redecodeCell,ih]

private theorem recoverBundles (a : ℕ → Bool) (bs : List ReportBundle) (p : ℕ)
    (eqBits : (tapeBundles a p bs).flatMap (fun b => List.ofFn b.uses)=bs.flatMap (fun b => List.ofFn b.uses)) :
    tapeBundles a p bs=bs := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih =>
    simp only [tapeBundles,List.flatMap_cons] at eqBits ⊢
    have split := List.append_inj eqBits (by simp [ReportBundle.withTape])
    have uses := List.ofFn_injective split.1
    have same : b.withTape a p=b := by
      cases b
      simp only [ReportBundle.withTape,ReportBundle.mk.injEq,true_and]
      exact heq_of_eq uses
    rw [same,ih _ split.2]

private theorem countFields_injective {n d : ℕ} :
    Function.Injective (fun f : Fin n → Fin d → Bool => (List.ofFn fun i => List.ofFn (f i)).flatten) := by
  induction n with
  | zero => intro f g _; funext i; exact i.elim0
  | succ n ih =>
    intro f g h
    simp only [List.ofFn_succ,List.flatten_cons] at h
    obtain ⟨head,tail⟩ := List.append_inj h (by simp)
    have same := ih tail
    funext i
    exact Fin.cases (List.ofFn_injective head) (fun j => congrFun same j) i

private theorem recoverCell {l : ReportLayout} (a : ℕ → Bool) (c : ReportCell l) (p : ℕ)
    (eqBits : (c.withTape a p).bits=c.bits) : c.withTape a p=c := by
  unfold ReportCell.bits at eqBits
  have split := List.append_inj eqBits (by simp [List.length_flatten,List.map_ofFn,Function.comp_def])
  have counts := countFields_injective split.1
  have bundles := recoverBundles a c.bundles _ split.2
  cases c
  simp only [ReportCell.withTape,ReportCell.mk.injEq,true_and] at counts ⊢
  exact ⟨bundles,counts⟩

private theorem recover {l : ReportLayout} (a : ℕ → Bool) (cs : List (ReportCell l)) (p : ℕ)
    (eqBits : reportBits (tapeCells a p cs)=reportBits cs) : tapeCells a p cs=cs := by
  induction cs generalizing p with
  | nil => rfl
  | cons c cs ih =>
    change (c.withTape a p).bits ++ reportBits (tapeCells a (p+c.tailWidth) cs)=c.bits ++ reportBits cs at eqBits
    obtain ⟨head,tail⟩ := List.append_inj eqBits (by simp only [ReportCell.bits_length,ReportCell.withTape_tailWidth])
    exact congrArg₂ List.cons (recoverCell a c p head) (ih _ tail)

/-- Clear the sampled gadget digits and use flags while retaining the ordered physical
cell headers, bundle geometry, original private factor strings and marked positions. -/
def eraseReportBits {l : ReportLayout} (cs : List (ReportCell l)) := tapeCells (fun _ => false) 0 cs

/-- Exactly the count and use assignments to this list of actual received cells. -/
abbrev ReportAssignments {l : ReportLayout} (cs : List (ReportCell l)) :=
  {rows : List (ReportCell l) // eraseReportBits rows=eraseReportBits cs}

/-- The native stream is bijective with all count-digit and expanded use fields on the
given immutable cells. There is one assignment per bit sequence even for zero-width
counts, unmarked bundles, empty site lists and an owner with no cells. -/
noncomputable def reportAssignmentEquiv {l : ReportLayout} (cs : List (ReportCell l)) :
    ReportTape cs ≃ ReportAssignments cs := by
  apply Equiv.ofBijective (fun tape => ⟨cellsOfTape cs tape,redecode ..⟩)
  constructor
  · intro a b eq
    have bits := congrArg (fun r : ReportAssignments cs => reportBits r.val) eq
    exact List.ofFn_injective (by simpa only [cellsOfTape_bits] using bits)
  · intro rows
    have len := congrArg (fun xs => (reportBits xs).length) rows.property
    simp only [eraseReportBits,tapeCells_bits,reportSlice,List.length_ofFn] at len
    let tape : ReportTape cs := fun i => (reportBits rows.val)[i.val]'(i.isLt.trans_eq len.symm)
    have bits : List.ofFn tape=reportBits rows.val := by
      apply List.ext_getElem
      · simpa using len.symm
      · intro i hi hj; simp [tape]
    let a : ℕ → Bool := fun i => if h : i<(reportBits cs).length then tape ⟨i,h⟩ else false
    have aligned : cellsOfTape cs tape=tapeCells a 0 rows.val := by
      change tapeCells a 0 cs=_
      rw [← redecode a (fun _ => false) cs 0 0]
      change tapeCells a 0 (eraseReportBits cs)=_
      exact (congrArg (tapeCells a 0) rows.property.symm).trans (redecode ..)
    have restored := recover a rows.val 0 (by rw [←aligned,cellsOfTape_bits,bits])
    exact ⟨tape,Subtype.ext (aligned.trans restored)⟩

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalResidueRAM

variable {w description : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pub : Arg → Word w} {m : Memory w}

/-- Reindex the actual program return by its chronological, physically addressed report
cells. This keeps the supplied fields in the same representation used by tallying. -/
noncomputable def assignedReportReturnEquiv (seed : PreparedReportInput pub m cs q description)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) :
    ReportAssignments cs ≃ Returns prepareCellReports pub mac s m :=
  (reportAssignmentEquiv cs).symm.trans (reportReturnEquiv seed mac s)

/-- The post-memory and chronological choice stream for an assignment use its own
gadget bits and marked-copy flags on the original rows. -/
theorem assignedReportReturnEquiv_spec (seed : PreparedReportInput pub m cs q description)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (rows : ReportAssignments cs) :
    let x := assignedReportReturnEquiv seed mac s rows
    TraceOK x.val.1 (reportBits rows.val) x.val.1.length ∧
      readings x.val.2.2=Function.update (cellImages rows.val q (readings m))
        (l.frame+35) (cellOperands rows.val q).length := by
  let tape := (reportAssignmentEquiv cs).symm rows
  have same : cellsOfTape cs tape=rows.val := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply rows)
  have bits := (cellsOfTape_bits cs tape).symm
  obtain ⟨tr,_,image⟩ := reportReturnEquiv_spec seed mac s tape
  rw [bits,same] at tr
  rw [same] at image
  exact ⟨tr,image⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end
