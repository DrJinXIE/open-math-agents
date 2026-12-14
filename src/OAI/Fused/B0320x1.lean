-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0320x0
import OAI.Fused.B0307x1
import OAI.Fused.B0281x1
import OAI.Fused.B0270x1
import OAI.Fused.B0294x7
import OAI.Computability.BorderVNP.TransmissionJointPrivate
import OAI.Fused.B0249x1
import OAI.Fused.B0106x0

-- SOURCE OAI.Computability.BorderVNP.TransmissionDataReceipt
section
/-! # Actual receipts from local copies and checked remote data transfers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open CellSparse.Packet.Source (Receipt)
open Packing.Directory (Row)

variable {R r t d link inner n w : ℕ} {Edge : Type}
variable {G : Wiring R r t d link inner n Edge} {pin : Fin d → Bool}
variable {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}

open private sender_regs receiver_regs from OAI.Fused.B0307x0

/-- An actual returning native relay test implies all its physical comparisons at
their addressed positions in the initialized processor tapes. -/
theorem TransferBank.checked_of_return {v : Fin (R+1)} (V : TransferBank G pin ext L.width w L.header v)
    (hw : 0 < w) (macros : TeamOpcode.Macros w 8) (s : Bank w)
    (l : TableLayout) (row : ℕ → TableRow) (teams : l.teams = R+1)
    (widths : L.width = fun a b => l.widthMatrix row (a.cast teams.symm) (b.cast teams.symm))
    (al : l.Allocated w) (fit : l.RowsFit w row) (base : (V.pub 0).val = l.frame)
    (fields : l.frameFields (readings V.mem))
    (sizes : ∀ i < l.teams^2, readings V.mem (l.widths+i) = l.pairWidth row l.count i)
    (space : RelayRooms w l.teams (fun x y => l.partnerLength row x v.val y)
      (readings V.pub) (readings V.mem) v.val)
    {es final mt} (returning : Runs V.pub macros checkRelays s V.mem es final mt)
    (u : Fin (R+1)) (p : Hop L.three L.width u v) :
    RelayWordAgrees (readings V.pub) (readings V.mem) u v p.1 (p.2.val / (R+1-2)) :=
  (V.relay_hop_iff hw p).mpr (((V.native_relays hw macros s l row teams widths al fit base fields sizes space).sound
    returning).1 u p)

/-- On distinct endpoints the data sender selects the comparison handler. -/
private theorem sendingData {r : Range w} (hw : 0 < w) (tag : r.kind = 1) (hd : r.teamA ≠ r.teamB) :
    r.selected r.teamA = some (some .sendData) := by
  have one : (1 : Word w) ≠ 0 := fun h => by
    have v := congrArg Fin.val h
    simp only [Fin.val_one',Fin.val_zero,Nat.mod_eq_of_lt (Nat.one_lt_pow hw.ne' (by decide : 1 < 2))] at v
    omega
  simp [Range.selected,Range.bank,decision,Decision.role,tag,one,hd]

variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → ℕ} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}

/-- Every populated data bit has a real receipt at its allocated consumer address.
The local case copies the protected literal or substitution. The remote case
reconstructs the two native RAM snapshots and uses the checked physical relay.
No equality of the two endpoint values or final destination value is required. -/
theorem receipt_of_placed {cutoff : Fin (R+1) → ℕ} (hw : 0 < w)
    (bank : ∀ u, HistoryBank G pin ext L.width L.header u (H u) (cutoff u))
    (placed : ∀ u, PlacedImage (H u) D pp lp owner origin stride (pins u) (cutoff u))
    (relay : ∀ v, TransferBank G pin ext L.width w L.header v)
    (checked : ∀ u v, ∀ p : Hop L.three L.width u v, RelayWordAgrees (readings (relay v).pub)
      (readings (relay v).mem) u v p.1 (p.2.val/(R+1-2)))
    (ordinal : ℕ → ℕ)
    (ord : ∀ u, ∀ i : Fin (D.directory pp lp).length, ((H u).rows i).ordinal.val = ordinal i.val)
    (span : ∀ u, ∀ i : Fin (D.directory pp lp).length,
      ScheduledRange (G.transferFrame u L.header (bank u).initial.dst) L.width ((H u).rows i))
    (i : Fin (D.directory pp lp).length) (j : Fin (D.directory pp lp)[i.val].width) (u z : Fin (R+1))
    (srcTeam : (D.directory pp lp)[i.val].team = u.val)
    (dstTeam : owner (D.directory pp lp)[i.val].cell = z.val)
    (sourceLow : (D.directory pp lp)[i.val].sourceBase (pins u)+j.val < cutoff u) :
    Receipt (H u) (H z) ((D.directory pp lp)[i.val].sourceBase (pins u)+j.val)
      (D.deliveredAt pp lp origin stride ⟨i,j⟩) := by
  let su := (H u).rows i
  let rz := (H z).rows i
  have sa : su.teamA.val = u.val := ((placed u).sources.team i).trans srcTeam
  have sb : su.teamB.val = z.val := ((placed u).columns.team i).trans dstTeam
  have ra : rz.teamA.val = u.val := ((placed z).sources.team i).trans srcTeam
  have rb : rz.teamB.val = z.val := ((placed z).columns.team i).trans dstTeam
  have own : (H u).team = su.teamA := Fin.ext ((bank u).team.trans sa.symm)
  have dest : (H z).team = rz.teamB := Fin.ext ((bank z).team.trans rb.symm)
  have rowU := i.isLt.trans_le (placed u).count
  have slotU : j.val < su.width.val := ((placed u).columns.width i).symm ▸ j.isLt
  have source : su.source.val = (D.directory pp lp)[i.val].sourceBase (pins u) := (placed u).sources.source i
  have protect : ∀ k ≤ i.val, ((H u).rows k).protectsCell (H u).team (su.source.val+j.val) :=
    fun k hk => (placed u).low k (hk.trans_lt rowU) _ (by rwa [source])
  rw [← source]
  have writing := (placed z).write i j
  change LastWrite _ rz.teamB _ _ (if rz.teamA = rz.teamB then .dataHere else .receiveB) _ _ at writing
  by_cases same : u = z
  · subst z
    have eq : rz.teamA = rz.teamB := Fin.ext (ra.trans rb.symm)
    rw [ite_eq_left eq,← dest] at writing
    exact Receipt.localCopy _ _ _ _ writing (by rw [source]; exact sourceLow.trans_le (placed u).fits) protect
  · have unequal : su.teamA ≠ su.teamB := fun e => same (Fin.ext (sa.symm.trans ((congrArg Fin.val e).trans sb)))
    have different : rz.teamA ≠ rz.teamB := fun e => same (Fin.ext (ra.symm.trans ((congrArg Fin.val e).trans rb)))
    rw [ite_eq_right different,← dest] at writing
    have selected : su.selected (H u).team = some (some .sendData) :=
      own ▸ sendingData hw ((placed u).columns.kind i) unequal
    refine Receipt.relay _ _ _ _ _ rowU slotU selected writing ?_ (fun k hk => protect k hk.le)
    let A := (bank u).before (placed u) rowU.le
    let B := (bank z).bit (placed z) writing.row_lt writing.selected writing.slot_lt.le
    let v := Routing.relay L.three same (su.ordinal.val+j.val)
    have bound := (span u i).demand unequal
    have tA : (⟨su.teamA.val,(span u i).first⟩ : Fin (R+1)) = u := Fin.ext sa
    have tB : (⟨su.teamB.val,(span u i).second⟩ : Fin (R+1)) = z := Fin.ext sb
    change su.ordinal.val+su.width.val ≤ Routing.demand L.width ⟨su.teamA.val,_⟩ ⟨su.teamB.val,_⟩ at bound
    rw [tA,tB] at bound
    have hb : su.ordinal.val+j.val < Routing.demand L.width u z := (Nat.add_lt_add_left slotU _).trans_le bound
    let p : Hop L.three L.width u v := ⟨z,⟨su.ordinal.val+j.val,by simp [v,pairBits,same,hb]⟩⟩
    have fit := slotU.trans su.width.isLt
    have sreg := sender_regs su (H u).team j.val fit
    have rreg := receiver_regs rz (H z).team j.val fit
    have ordEq : su.ordinal.val = rz.ordinal.val := (ord u i).trans (ord z i).symm
    have wire := A.endpoint_eq same B hb (relay v) (checked u v p) 10 9 _ _
      (sreg.1.trans sb) (rreg.1.trans ra) sreg.2 (rreg.2.trans (congrArg (·+j.val) ordEq.symm))
    change (H u).before i.val (endpointNat 10 (bank u).initial.pub (su.bitBank (H u).team j.val) ((H u).before i.val)) =
      bitMemory _ _ _ _ _ _ _ _ (endpointNat 9 (bank z).initial.pub (rz.bitBank (H z).team j.val)
        (bitMemory _ _ _ _ _ _ _ _)) at wire
    rw [(bank u).args,(bank z).args] at wire
    unfold TeamHistory.linkWord
    convert wire using 2
    rw [endpointNat_eq]
    simp only [Range.senderAddress, sreg.1, sreg.2, su]

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionDeliveryReturns
section
/-! # Reading the placed directory using the common public scheduler -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open Packing.Directory (Row)
open CellSparse.Packet.Source (Receipt)

variable {R r t d link inner n w : ℕ} {Edge : Type}
variable {G : Wiring R r t d link inner n Edge} {pin : Fin d → Bool}
variable {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}

/-- The actual team returns on one common native scheduling table. Scalar room for
the processor and substitution regions locates every source before the receiver
banks, independently of data values. -/
structure ReturnedDelivery (G : Wiring R r t d link inner n Edge) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (L : WireLayout (R+1) r link)
    (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1))
    (origin stride : ℕ) (H : Fin (R+1) → TeamHistory w) (pins : Fin (R+1) → Pins.Layout) where
  /-- Positive native word width. -/
  word : 0 < w
  /-- The common public table layout. -/
  table : TableLayout
  /-- Physical entry snapshots of the actual transfer program. -/
  bank : ∀ u, HistoryBank G pin ext L.width L.header u (H u) (table.readExtent (pins u))
  /-- Actual destination assignments and source words from the installed tables. -/
  placed : ∀ u, PlacedImage (H u) D pp lp (fun c => (owner c).val) origin stride (pins u) (table.readExtent (pins u))
  /-- The RAM snapshots at the true native relay comparisons. -/
  relay : ∀ v, TransferBank G pin ext L.width w L.header v
  /-- All relay comparisons hold, obtained by `TransferBank.checked_of_return`. -/
  checked : ∀ u v, ∀ p : Hop L.three L.width u v, RelayWordAgrees (readings (relay v).pub)
    (readings (relay v).mem) u v p.1 (p.2.val/(R+1-2))
  /-- Its four public columns, identical at every team. -/
  row : ℕ → TableRow
  /-- Actual before-scheduling RAM at each team. -/
  before : Fin (R+1) → ℕ → ℕ
  /-- The integer team dimension agrees with the chosen cluster. -/
  teams : R+1 = table.teams
  /-- The physical wire schedule uses the widths computed by the row loop. -/
  widths : L.width = tableWidth table row teams
  /-- The true scheduler arrays fit the RAM. -/
  allocated : table.Allocated w
  /-- Endpoint numbers and interval-width arithmetic fit their native words. -/
  rowsFit : table.RowsFit w row
  /-- The four public input columns are stored at their descriptor addresses. -/
  records : ∀ u, table.recordsMatch row (before u)
  /-- The actual scheduler memory image survives to transmission. -/
  image : ∀ u, table.Image row (before u) (readings (H u).initial)
  /-- Each history parses the real two-cursor table from this RAM. -/
  ranges : ∀ u, (H u).rows = tableRange table (H u).initial
  /-- Each native return scanned the complete common directory. -/
  fullCount : ∀ u, (H u).count = table.count
  /-- The placed data prefix lies within the scheduler's public row count. -/
  prefixCount : (D.directory pp lp).length ≤ table.count
  /-- Nonempty physical processor population. -/
  positive : 0 < D.processors
  /-- Actual processor count and literal width at the compiled data writer. -/
  dimensions : ∀ u, D.processors = (pins u).processors ∧ D.literal = (pins u).literal
  /-- The processor input region and substituted source array end before the receiver banks. -/
  sourceRoom : ∀ u, (pins u).processors*(pins u).stride ≤ origin ∧ (pins u).ibase+(pins u).count ≤ origin

variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}

/-- A true populated raw row, at any source lane, is delivered to the consumer's
absolute slot by the returned native programs. Common ordinals and demand bounds
follow from each real scheduler image. -/
theorem ReturnedDelivery.receipt (f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins)
    (r : Row) (hr : r ∈ D.directory pp lp) (e : ℕ) (he : e < r.width)
    (u : Fin (R+1)) (sourceTeam : r.team = u.val) :
    Receipt (H u) (H (owner r.cell)) (r.sourceBase (pins u)+e) (origin+r.cell*stride+r.slot+e) := by
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hr
  let i : Fin (D.directory pp lp).length := ⟨k,hk⟩
  let j : Fin (D.directory pp lp)[i.val].width := ⟨e,he⟩
  apply receipt_of_placed f.word f.bank f.placed f.relay f.checked (f.table.ordinal f.row) _ _ i j u _ sourceTeam rfl
  · exact D.source_below pp lp (List.getElem_mem hk) f.positive he (pins u) (f.dimensions u).1 (f.dimensions u).2
      (f.table.readExtent (pins u)) (f.table.readExtent_bounds _).2.1 (f.table.readExtent_bounds _).2.2
  · intro v p
    rw [f.ranges]
    exact (tableRange_fields (f.image v) f.allocated (f.records v) (p.isLt.trans_le f.prefixCount)).2.2.2.2
  · intro v p
    generalize (f.bank v).initial.dst = dst
    rw [f.ranges,f.widths]
    exact ScheduledRange.of_table (f.image v) f.allocated f.rowsFit (f.records v) _ f.teams (p.isLt.trans_le f.prefixCount)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionPlacedRoute
section
/-! # Complete native routes entering and returning from the allocated cell banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM Transmission Packing.Directory Function
open private index_covered from OAI.Fused.B0301x0
open private route_iff from OAI.Fused.B0294x7

variable {w : ℕ}

/-- Resource conditions for the native route follow from the true populated
literal/pin rows, appended symbol pairs, and separated fitted address arenas.
The proof is available before constructing any transmission return. -/
theorem RouteRanges.of_banks {tab : TableLayout} {row : ℕ → TableRow} {before src : ℕ → ℕ}
    {m : Memory w} (pub : Arg → Word w) (image : tab.Image row before (readings m)) (al : tab.Allocated w)
    {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (placement : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (origin stride : ℕ) (room : ∀ c, DataSlabs.size cell width c ≤ stride)
    (hw : 0 < w) {owner : ℕ → ℕ} (cols : DataColumns (tableRange tab m) d pp lp owner origin stride)
    {pins : Pins.Layout} (sources : SourceColumns (tableRange tab m) d pp lp pins)
    (processors : d.processors = pins.processors) (literal : d.literal = pins.literal)
    (input : pins.processors*pins.stride ≤ origin) (substitute : pins.ibase+pins.count ≤ origin)
    {g : Cube.SharedRows.Layout} (shared : g.Emitted src before) (fit : g.Fits w src)
    (records : tab.records = g.records) (count : (d.directory pp lp).length = g.dataCount)
    (total : tab.count = g.dataCount+g.groups.choose 2) (after : tab.ordinals+tab.count ≤ origin)
    (sharedAfter : tab.ordinals+tab.count ≤ g.banks) (dataRoom : origin+cells*stride ≤ 2^w) (capacity : g.banks+g.stride*g.groups^2 ≤ 2^w) :
    RouteRanges tab pub m := by
  have sharedFields := Cube.SharedRows.Layout.LastWriteFields.of_scheduled image al fit records total shared.rows
  constructor
  · intro k hk r self mode sel reg dest
    by_cases data : k < (d.directory pp lp).length
    · obtain ⟨lo,hi⟩ := data_destination_bounds placement bound origin stride room hw cols ⟨k,data⟩
        (directoryFrame pub m 0) mode sel reg dest
      exact ⟨after.trans lo,hi.trans dataRoom⟩
    · obtain ⟨lo,hi⟩ := shared_destination_bounds sharedFields capacity k (by omega) (total ▸ hk)
        (directoryFrame pub m 0) mode reg dest
      exact ⟨sharedAfter.trans lo,hi⟩
  · intro k hk r _
    by_cases data : k < (d.directory pp lp).length
    · let i : Fin (d.directory pp lp).length := ⟨k,data⟩
      let r := (d.directory pp lp)[i.val]
      have pos : 0 < r.width := of_decide_eq_true (List.mem_filter.mp (List.getElem_mem i.isLt :
        r ∈ d.directory pp lp)).2
      have hi := d.source_below pp lp (List.getElem_mem i.isLt) bound.processors
        (Nat.sub_lt pos (by decide : 0 < 1)) pins processors literal origin input substitute
      change (tableRange tab m i).source.val+(tableRange tab m i).width.val ≤ 2^w
      rw [sources.source i,cols.width i]
      change r.sourceBase pins+(r.width-1) < origin at hi
      change r.sourceBase pins+r.width ≤ _
      omega
    · obtain ⟨t,ht,s,hs,rfl⟩ := index_covered g (by omega : g.dataCount ≤ k) (total ▸ hk)
      have zero := (g.shared_range_fields image al records total shared.rows hs ht).2.2.2.2.1
      rw [zero,Nat.zero_add]
      exact (tableRange tab m _).width.isLt.le

/-- The data-first physical placement specializes the independent bank bounds. -/
theorem RouteRanges.of_placed {tab : TableLayout} {row : ℕ → TableRow} {before src : ℕ → ℕ}
    {m : Memory w} (pub : Arg → Word w) (image : tab.Image row before (readings m)) (al : tab.Allocated w)
    {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (placement : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (origin stride : ℕ) (room : ∀ c, DataSlabs.size cell width c ≤ stride)
    (hw : 0 < w) {owner : ℕ → ℕ} (cols : DataColumns (tableRange tab m) d pp lp owner origin stride)
    {pins : Pins.Layout} (sources : SourceColumns (tableRange tab m) d pp lp pins)
    (processors : d.processors = pins.processors) (literal : d.literal = pins.literal)
    (input : pins.processors*pins.stride ≤ origin) (substitute : pins.ibase+pins.count ≤ origin)
    {g : Cube.SharedRows.Layout} (shared : g.Emitted src before) (fit : g.Fits w src)
    (records : tab.records = g.records) (count : (d.directory pp lp).length = g.dataCount)
    (total : tab.count = g.dataCount+g.groups.choose 2) (after : tab.ordinals+tab.count ≤ origin)
    (disjoint : origin+cells*stride ≤ g.banks) (capacity : g.banks+g.stride*g.groups^2 ≤ 2^w) :
    RouteRanges tab pub m :=
  of_banks pub image al placement bound origin stride room hw cols sources processors literal input substitute
    shared fit records count total after (by omega) (by omega) capacity

/-- An arbitrary return of the complete native route supplies a true transmission
history at exactly the memory produced by scheduling, successful relay and padding
checks, and precisely the same final words and chronological guesses. -/
theorem route_history_of_return (l : TableLayout) (row : ℕ → TableRow) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (al : l.Allocated w) (ordered : l.Ordered) (rowsFit : l.RowsFit w row)
    (hf : (pub 0).val = l.frame) (loaded : l.frameFields (readings m)) (initial : l.recordsMatch row (readings m))
    (f : BroadcastFrame) (im : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (teams : f.teams = l.teams)
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity)
    (safe : ∀ mt, l.Image row (readings m) (readings mt) → RouteRanges l pub mt)
    (z : Returns route pub mac s m) :
    ∃ h : TeamHistory w, h.pub = pub ∧ h.macros = mac ∧ h.rows = tableRange l h.initial ∧
      h.count = l.count ∧ l.Image row (readings m) (readings h.initial) ∧ routingChecks l row f pub fit teams h.initial ∧
      h.history.val.2 = z.val.2 ∧ h.history.val.1.flatMap TeamRAM.Event.choices = z.val.1.flatMap TeamRAM.Event.choices ∧
      ∃ log t, Runs pub mac scheduleTable s m log t h.initial := by
  obtain ⟨⟨log,endBank,endMem⟩,full⟩ := z
  obtain ⟨start,entry,pre,tail,rfl,setup,transmit⟩ := Runs.seq_iff.mp (route_iff.mp full)
  obtain ⟨mid,scheduled,ss,cc,rfl,sched,chk⟩ := Runs.seq_iff.mp setup
  obtain ⟨_,_,_,canonical,_,_,image⟩ := scheduleTable_image pub mac s m l row al rowsFit hf loaded initial
  obtain ⟨rfl,rfl,rfl⟩ := sched.unique_of_deterministic (by decide) canonical
  change l.Image row (readings m) (readings scheduled) at image
  have checked := (route_checks pub mac mid scheduled image al ordered rowsFit hf loaded f im fit teams capacity).sound chk
  obtain ⟨rfl,pass⟩ := checked
  have ranges := safe _ image
  obtain ⟨E,eff⟩ := image_sender_equiv image al rowsFit initial pub mac start hf loaded f
    (image.broadcast_of_ordered ordered hf im) fit teams capacity
    (fun i hi => Range.directorySeparated_of_ordered ordered _ _ (ranges.destinations i hi))
    (fun i hi => teams ▸ Range.scheduleSeparated_of_ordered image ordered pub hf loaded _ _ (ranges.destinations i hi))
    ranges.sources
  have ct := image_count image al pub hf loaded
  let h := TeamHistory.ofEquiv (tableRange l entry) pub mac entry start E
    (fun b => ⟨(eff b).1,((eff b).2.1).trans (congrArg (tableMemory _ _ _ _ _) ct.symm)⟩) ⟨(tail,endBank,endMem),transmit⟩
  refine ⟨h,rfl,rfl,rfl,ct,image,pass,rfl,?_,⟨_,_,sched⟩⟩
  change tail.flatMap TeamRAM.Event.choices = ((ss++cc)++tail).flatMap TeamRAM.Event.choices
  rw [List.flatMap_append,Pins.noChoices (sched.seq chk) (by decide),List.nil_append]

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionReceivedFields
section
/-! # Private site strings, programmed literals and substituted live pins at their actual receivers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM

/-- The actual prepared substitution array, including every zero padding position. -/
def SubstitutionAt {w : ℕ} (L : Layout) (guess : ℕ → Bool) (m : Memory w) : Prop :=
  ∀ x < L.count, m (L.ibase+x) = if L.active x then Fin.ofNat _ (guess x).toNat else 0

/-- Recover the substitute array from an actual native pin return. Only the
substitution cells must survive the following public-table writes. -/
theorem substitution_of_return {w : ℕ} (L : Layout) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (frame : Frame L (readings pub) (readings m))
    (hframe : readings pub 0+24 < 2^w) (teams : 0 < L.teams) (stride : L.stride < 2^w)
    (count : L.count < 2^w) (width : L.width ≤ L.count) (fits : LoopFits w L) (sep : Separated L)
    (z : Return pub macros s m) (current : Memory w)
    (keep : ∀ x < L.count, current (L.ibase+x) = z.val.2.2 (L.ibase+x)) :
    ∃ b : Fin L.guessWidth → Bool, z.val.1.flatMap TeamRAM.Event.choices = List.ofFn b ∧
      SubstitutionAt L (extendGuess b) current := by
  obtain ⟨E,eff⟩ := preparePins_exact L pub macros m s frame hframe teams stride count width fits
  obtain ⟨b,rfl⟩ := E.surjective z
  refine ⟨b,(eff b).1,fun x hx => ?_⟩
  rw [keep x hx,(eff b).2.2.2.2]
  exact preparedMemory_substitute L (extendGuess b) m sep le_rfl hx

end RoutingISA.Pins

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Pins Routing
open Packing.Directory (Row)

variable {R r t d link inner n w : ℕ} {Edge : Type}
variable {G : Wiring R r t d link inner n Edge} {pin : Fin d → Bool}
variable {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {ib hb sb : Fin (R+1) → ℕ}

local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "F" => ReturnedDelivery G pin ext wire D pp lp owner origin stride H PL

/-- The physical processor input at a native return's entry, independent of the
three private scratch pointers that the caller uses to interpret the pin layout. -/
theorem ReturnedDelivery.loaded (f : F) (u : Fin (R+1)) :
    (G.processorFields u pin ext (ib u) (hb u) (sb u)).ContainsInput (H u).initial := by
  let A := (f.bank u).initial
  rw [← (f.bank u).memory]
  exact A.physical

/-- A live field-zero bit in the consumer's native memory equals the programmed
literal at the true source processor. -/
theorem ReturnedDelivery.live_literal (f : F) (block : 0 < D.block) (fields : 0 < D.fields)
    (u : Fin (R+1)) (team : Fin D.teams) (tu : team.val = u.val) (p : Fin D.processors) (b : Fin D.literal) :
    let pos := p.val*D.stride+b.val
    let dst := lp (team.val*D.sites+pos/D.block)
    (H (owner dst.1)).history.val.2.2 (origin+dst.1*stride+dst.2+pos%D.block) =
      TeamTapeInputEmit.headerWord w ((G.processorFields u pin ext (ib u) (hb u) (sb u)).literal
        (p.cast (f.dimensions u).1)) b.val := by
  let pos := p.val*D.stride+b.val
  let dst := lp (team.val*D.sites+pos/D.block)
  obtain ⟨row,mem,e,he,ht,hp,hf,ho,hc,hs⟩ := D.live_delivered pp lp team p ⟨0,fields⟩ block b
  simp only [Nat.zero_mul,Nat.add_zero] at hc hs
  change row.cell = dst.1 at hc
  change row.slot+e = dst.2+pos%D.block at hs
  have read := (f.receipt row mem e he u (ht.trans tu)).read
  have addr : row.sourceBase (PL u)+e = p.val*(PL u).stride+b.val := by
    change row.field = 0 at hf
    rw [Row.sourceBase,ite_eq_left hf,Nat.add_assoc,ho,hp]
  rw [addr] at read
  have result := read.trans ((f.loaded u).literal (p.cast (f.dimensions u).1) (b.cast (f.dimensions u).2))
  rw [hc,Nat.add_assoc (origin+dst.1*stride),hs,← Nat.add_assoc (origin+dst.1*stride)] at result
  exact result

/-- The live field-one lane is the guessed substituted index on the active team,
and zero in every clamped slot, after the actual receiver has returned. -/
theorem ReturnedDelivery.live_substitute (f : F) (block : 0 < D.block) (fields : 1 < D.fields)
    (u : Fin (R+1)) (team : Fin D.teams) (tu : team.val = u.val) (p : Fin D.processors) (b : Fin D.literal)
    (guess : ℕ → Bool) (subst : SubstitutionAt (PL u) guess (H u).initial) :
    let pos := p.val*D.stride+(D.literal+(D.teams-1)*D.link)+b.val
    let dst := lp (team.val*D.sites+pos/D.block)
    let x := p.val*D.literal+b.val
    (H (owner dst.1)).history.val.2.2 (origin+dst.1*stride+dst.2+pos%D.block) =
      if (PL u).active x then Fin.ofNat _ (guess x).toNat else 0 := by
  let pos := p.val*D.stride+(D.literal+(D.teams-1)*D.link)+b.val
  let dst := lp (team.val*D.sites+pos/D.block)
  obtain ⟨row,mem,e,he,ht,hp,hf,ho,hc,hs⟩ := D.live_delivered pp lp team p ⟨1,fields⟩ block b
  simp only [Nat.one_mul] at hc hs
  change row.cell = dst.1 at hc
  change row.slot+e = dst.2+pos%D.block at hs
  change row.field = 1 at hf
  have addr : row.sourceBase (PL u)+e = (PL u).ibase+(p.val*D.literal+b.val) := by
    simp only [Row.sourceBase,hf,ite_eq_right (by decide : (1 : ℕ) ≠ 0),Nat.add_assoc,hp,ho,(f.dimensions u).2]
  have read := (f.receipt row mem e he u (ht.trans tu)).read
  rw [addr] at read
  have lim : p.val*D.literal+b.val < (PL u).count := by
    change p.val*D.literal+b.val < (PL u).processors*(PL u).literal
    rw [← (f.dimensions u).1,← (f.dimensions u).2]
    exact (Nat.add_lt_add_left b.isLt _).trans_le ((Nat.succ_mul _ _).symm ▸ Nat.mul_le_mul_right _ p.isLt)
  have result := read.trans (subst _ lim)
  rw [hc,Nat.add_assoc (origin+dst.1*stride),hs,← Nat.add_assoc (origin+dst.1*stride)] at result
  exact result

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionReceivedPrivate
section
/-! # Readback of the original one-copy site descriptions from the true joint wiring -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Transmission RoutingISA.Pins
open CellSparse.Packet.Source (siteString Delivered)

variable {pc reg k routines m g R r w a d link n e : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a) (D : Packing.Directory.Layout) (pack : Fin (R+1) → ReferencePacket w d)
variable (boot geom : GeometryAdvice.Stripe) (bootBits geomBits : Fin (R+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool) (fit : Fits P lib r w a R link n e)
variable (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
variable (wire : Routing.WireLayout (R+1) r link) (pp lp : ℕ → ℕ × ℕ)
variable (owner : ℕ → Fin (R+1)) (origin stride : ℕ) (H : Fin (R+1) → TeamHistory w)
variable (ib hb sb : Fin (R+1) → ℕ)

local notation "start" => freeStart P lib r w n
local notation "sites" => S.joint D start pack boot geom bootBits geomBits strings
local notation "wired" => wiring P lib sites d link n e fit
local notation "PL" => fun u => Wiring.pinLayout (wired) u (ib u) (hb u) (sb u)
local notation "Transfer" => ReturnedDelivery (wired) pin ext wire D pp lp owner origin stride H PL

/-- A native receipt at every original site's metadata reservation. This directly
retains the field-zero witness from the joint private-source construction, so
private readback only needs the genuine initialized processor literal. -/
theorem joint_private_received (delivery : Transfer) (room : JointRoom D start a boot geom)
    (teams : D.teams = R+1) (tail : 0 < D.literal/2) (short : D.description ≤ D.literal/2)
    (capacity : D.entries*D.description ≤ D.teams*D.processors*(D.literal/2))
    (entry : Fin D.entries) (b : Fin D.description) :
    (H (owner (pp entry).1)).history.val.2.2 (origin+(pp entry).1*stride+(pp entry).2+b.val) =
      Fin.ofNat _ (strings entry b).toNat := by
  obtain ⟨row,mem,j,hj,field,team,proc,off,hc,hs,bit⟩ :=
    D.private_literal_row pp lp (wired).literalHead strings entry b delivery.positive tail short capacity
  let u : Fin (R+1) := ⟨row.team,teams ▸ team⟩
  have count : D.processors = r := (delivery.dimensions u).1
  let p : Fin r := ⟨row.processor,count ▸ proc⟩
  let o : Fin (PL u).literal := ⟨row.offset+j,(delivery.dimensions u).2 ▸ off⟩
  have read := (delivery.receipt row mem j hj u rfl).read
  have src := (delivery.loaded u).literal p o
  change (H u).initial (row.processor*(PL u).stride+(row.offset+j)) =
    TeamTapeInputEmit.headerWord w (((wired).processorFields u pin ext (ib u) (hb u) (sb u)).literal p) (row.offset+j) at src
  have lit := joint_literal_row P lib S D pack boot geom bootBits geomBits strings fit pin ext room u p
    (ib u) (hb u) (sb u)
  rw [lit] at src
  have source : row.sourceBase (PL u)+j = row.processor*(PL u).stride+(row.offset+j) := by
    rw [Packing.Directory.Row.sourceBase,ite_eq_left field,Nat.add_assoc]
  rw [source] at read
  have exactBit : TeamTapeInputEmit.headerWord w
      (List.ofFn (fun x : Fin D.literal => D.literalBit (wired).literalHead strings u p x)) (row.offset+j) =
        Fin.ofNat _ (strings entry b).toNat := by
    simp [TeamTapeInputEmit.headerWord,off,u,p,bit]
  have result := read.trans (src.trans exactBit)
  rw [hc,Nat.add_assoc (origin+(pp entry).1*stride),hs,← Nat.add_assoc (origin+(pp entry).1*stride)] at result
  exact result

/-- The opaque native factor chunk can read its length header and every used factor
bit from the cell's returned physical reservation. -/
theorem joint_sites_delivered (width : ℕ) (fs : Fin D.entries → List CellSparse.Factor)
    (data : ∀ j b, strings j b = siteString width (fs j) b) (delivery : Transfer)
    (room : JointRoom D start a boot geom) (teams : D.teams = R+1)
    (tail : 0 < D.literal/2) (short : D.description ≤ D.literal/2)
    (capacity : D.entries*D.description ≤ D.teams*D.processors*(D.literal/2)) (entry : Fin D.entries) :
    Delivered (description := D.description) (readings (H (owner (pp entry).1)).history.val.2.2)
      (origin+(pp entry).1*stride+(pp entry).2) width (fs entry) := by
  intro b _
  have read := joint_private_received P lib S D pack boot geom bootBits geomBits strings fit pin ext wire pp lp
    owner origin stride H ib hb sb delivery room teams tail short capacity entry b
  change ((H _).history.val.2.2 _).val = _
  rw [read,Fin.val_ofNat,data]
  exact Nat.mod_eq_of_lt ((Bool.toNat_lt _).trans_le (Nat.one_lt_pow delivery.word.ne' (by decide : 1 < 2)))

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionRouteBank
section
/-! # The initialized transfer bank and relay checks supplied by a complete route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}

/-- A true scheduled processor bank, available before any transmission return exists. -/
def TransferBank.ofScheduled {tab : TableLayout} {row : ℕ → TableRow} {before mt : Memory w} (pub : Arg → Word w)
    (u : Fin (R+1)) (ib hb sb dst : ℕ) (teams : R+1 = tab.teams)
    (widths : wire.width = tableWidth tab row teams) (image : tab.Image row (readings before) (readings mt))
    (al : tab.Allocated w) (ordered : tab.Ordered) (base : (pub 0).val = tab.frame)
    (fields : tab.frameFields (readings before))
    (frame : (G.transferFrame u wire.header dst).At (readings pub) (readings before))
    (fit : (G.transferFrame u wire.header dst).Fits w (pub 0).val)
    (capacity : ∀ x y, wire.header + legLoad al.teamCount (tab.widthMatrix row) x y +
      legLoad al.teamCount (tab.widthMatrix row) y x ≤ (G.transferFrame u wire.header dst).capacity)
    (input : (G.processorFields u pin ext ib hb sb).ContainsInput before)
    (inputBefore : (G.processorFields u pin ext ib hb sb).header.length ≤ tab.records)
    : TransferBank G pin ext wire.width w wire.header u := by
  let physical : (G.processorFields u pin ext ib hb sb).ContainsInput mt := fun i hi =>
    (Fin.ext (image.before_records ordered (hi.trans_le inputBefore))).trans (input i hi)
  have schedule := Schedule.of_table image al pub base fields _ (image.broadcast_of_ordered ordered base frame)
    fit teams capacity
  exact ⟨pub,mt,ib,hb,sb,dst,physical,by rw [widths]; exact schedule⟩

/-- The scheduling pass and successful read-only checks supply the actual physical
entry bank of a native transfer. Its frame, table and original processor-tape words
survive below the cell banks. -/
def HistoryBank.ofScheduled {tab : TableLayout} {row : ℕ → TableRow} {before : Memory w} {H : TeamHistory w}
    (u : Fin (R+1)) (ib hb sb dst origin : ℕ) (teams : R+1 = tab.teams)
    (widths : wire.width = tableWidth tab row teams) (image : tab.Image row (readings before) (readings H.initial))
    (al : tab.Allocated w) (ordered : tab.Ordered) (base : (H.pub 0).val = tab.frame)
    (fields : tab.frameFields (readings before))
    (frame : (G.transferFrame u wire.header dst).At (readings H.pub) (readings before))
    (fit : (G.transferFrame u wire.header dst).Fits w (H.pub 0).val)
    (capacity : ∀ x y, wire.header + legLoad al.teamCount (tab.widthMatrix row) x y +
      legLoad al.teamCount (tab.widthMatrix row) y x ≤ (G.transferFrame u wire.header dst).capacity)
    (input : (G.processorFields u pin ext ib hb sb).ContainsInput before)
    (inputBefore : (G.processorFields u pin ext ib hb sb).header.length ≤ tab.records)
    (after : tab.ordinals+tab.count ≤ origin) : HistoryBank G pin ext wire.width wire.header u H origin := by
  let A := TransferBank.ofScheduled H.pub u ib hb sb dst teams widths image al ordered base fields frame fit
    capacity input inputBefore
  have protectedField (i : ℕ) (hi : i ≤ 25) :
      frameField (readings H.pub) (readings H.initial) i = readings before (tab.frame+i) := by
    unfold frameField readings; rw [base]; exact image.before_records ordered (by have := ordered.frame; omega)
  obtain ⟨fr,re,wd,ofst,use⟩ := ordered
  refine ⟨A,rfl,rfl,by change (G.processorFields u pin ext ib hb sb).header.length ≤ origin; omega,?_⟩
  change scheduleCeiling (readings H.pub) (readings H.initial) (R+1) ≤ origin
  rw [scheduleCeiling,protectedField 17 (by decide),protectedField 18 (by decide),fields.2.2.2.2.1,fields.2.2.2.2.2.1,teams]
  change max ((H.pub 0).val+26) (max (tab.offsets+tab.teams^3) (tab.used+tab.teams^2)) ≤ origin
  omega

/-- The complete route's sound relay predicate at its entry memory gives every
physical hop comparison used by the receipt theorem. -/
theorem HistoryBank.checked_of_route {tab : TableLayout} {row : ℕ → TableRow} {H : TeamHistory w} {origin dst : ℕ}
    {v : Fin (R+1)} (B : HistoryBank G pin ext wire.width wire.header v H origin)
    (teams : R+1 = tab.teams) (widths : wire.width = tableWidth tab row teams)
    (fit : (G.transferFrame v wire.header dst).Fits w (H.pub 0).val)
    (checked : routingChecks tab row (G.transferFrame v wire.header dst) H.pub fit teams H.initial)
    (u : Fin (R+1)) (p : Hop wire.three wire.width u v) :
    RelayWordAgrees (readings B.initial.pub) (readings B.initial.mem) u v p.1 (p.2.val/(R+1-2)) := by
  rw [B.args,B.memory]
  obtain ⟨f,count,k,records,ws,off,used,ord⟩ := tab
  change R+1 = count at teams
  subst count
  let l : TableLayout := ⟨f,R+1,k,records,ws,off,used,ord⟩
  have hw : wire.width = l.widthMatrix row := widths
  have check : RelayChecks (R+1) (fun x y => l.partnerLength row x v y) (readings H.pub) (readings H.initial) v := checked.2
  have all := (relayChecks_iff_hops l row wire.three v (readings H.pub) (readings H.initial)).mp check
  rw [← hw] at all
  exact all u p

end TeamContraction

namespace RoutingISA.Pins

open VPVNP.BurstRAM Transmission
open Packing.Directory.ISA (putWords_outside)

/-- The actual native data compiler, shared pair appender, and public scheduler all
preserve the prepared substitution array between the count header and record region.
This covers both an index team's guesses and every clamped zero. -/
theorem SubstitutionAt.through_writers {w : ℕ} {P : Layout} {guess : ℕ → Bool} {m mt : Memory w}
    (initial : SubstitutionAt P guess m) (emit : DataWriter.Layout) (pub : Arg → Word w)
    {g : Cube.SharedRows.Layout} {before : ℕ → ℕ}
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) before)
    (frame : g.frame = (pub 0).val) (records : g.records = emit.output)
    {tab : TableLayout} {row : ℕ → TableRow} (image : tab.Image row before (readings mt))
    (ordered : tab.Ordered) (out : tab.records = emit.output)
    (header : (pub 0).val+13 < P.ibase) (endAt : P.ibase+P.count ≤ emit.output) : SubstitutionAt P guess mt := by
  intro x hx
  apply Fin.ext
  have lo : P.ibase+x < emit.output := by omega
  have keep := image.before_records ordered (out ▸ lo)
  have other := shared.outside (P.ibase+x) (by rw [frame]; omega)
    (Or.inl (by unfold Cube.SharedRows.Layout.address; rw [records]; omega))
  have wrote : DataWriter.publish emit pub m (P.ibase+x) = m (P.ibase+x) := by
    rw [DataWriter.publish,Function.update_of_ne (by omega : P.ibase+x ≠ (pub 0).val+13),
      putWords_outside _ _ _ _ (Or.inl lo)]
  exact keep.trans (other.trans (congrArg Fin.val (wrote.trans (initial x hx))))

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionAssignedPayload
section
/-! # Assigning genuine data and shared bits to their scheduled unordered-pair ordinals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Interpret an assigned row/bit family on the actual public unordered-pair list.
Only positions outside the pair's true demand are padded. -/
noncomputable def TableLayout.recordPayload {N : ℕ} (l : TableLayout) (row : ℕ → TableRow)
    (value : Fin l.count → ℕ → Bool) (u z : Fin N) (j : ℕ) : Bool :=
  let key := l.pairKey u.val z.val
  if h : j < l.pairWidth row l.count key then
    let p := (l.recordBitsEquiv row key).symm ⟨j,h⟩
    value p.val.1 p.val.2
  else false

/-- At every transmitted offset this lookup recovers the indicated row and bit,
independently of the ordering of the two endpoints. -/
theorem TableLayout.recordPayload_eq {N : ℕ} (l : TableLayout) (row : ℕ → TableRow)
    (value : Fin l.count → ℕ → Bool) (u z : Fin N) (ne : u ≠ z) (i : Fin l.count)
    (first : (row i).first = u.val) (second : (row i).second = z.val) (j : ℕ) (hj : j < (row i).width) :
    l.recordPayload row value (min u z) (max u z) (l.ordinal row i+j) = value i j := by
  let key := l.pairKey (min u z).val (max u z).val
  have hkey : l.pairKey (row i).first (row i).second = key := by
    dsimp [key,TableLayout.pairKey]
    rw [first,second]
    rcases le_total u z with h | h <;> simp [h]
  let p : l.RecordBit row key :=
    ⟨(i,j),fun h => ne (Fin.ext (first.symm.trans (h.trans second))),hkey,hj⟩
  have atKey : l.ordinal row i+j = (l.recordBitsEquiv row key p).val := rfl
  change (if h : l.ordinal row i+j < l.pairWidth row l.count key then
    value ((l.recordBitsEquiv row key).symm ⟨l.ordinal row i+j,h⟩).val.1
      ((l.recordBitsEquiv row key).symm ⟨l.ordinal row i+j,h⟩).val.2 else false) = value i j
  rw [atKey,dite_eq_left (l.recordBitsEquiv row key p).isLt,Equiv.symm_apply_apply]

end RoutingISA

namespace Routing

open private source_swap source_endpoint from OAI.Fused.B0021

/-- Either endpoint of a checked transmission reads the assigned payload, since the
designated source reads it and the physical relay compares its two legs. -/
theorem Checks.hop_payload {N : ℕ} {h : 2 < N} {width : Fin N → Fin N → ℕ} {Header Pad : Type}
    {fixed : Block N} {header : Header} {high payload : Fin N → Fin N → ℕ → Bool}
    {m : Messages h width Header Pad} (checks : Checks h width fixed header high payload m)
    (u v : Fin N) (p : Hop h width u v) :
    m.hop u v p = payload (min u p.1) (max u p.1) p.2.val := by
  obtain ⟨_,_,source,relay,_⟩ := checks
  rcases source_endpoint high u p.1 p.2.val with here | other
  · exact source u v p here
  · have src := other.trans (source_swap high u p.1 p.2.val)
    have eq := source p.1 v (otherHop h width p) src
    rw [relay u v p]
    change m.hop p.1 v (otherHop h width p) = payload (min p.1 u) (max p.1 u) p.2.val at eq
    simpa only [min_comm p.1 u,max_comm p.1 u] using eq

end Routing

namespace TeamContraction

open VPVNP BurstRAM RoutingISA RoutingISA.Pins

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)

/-- Boolean forced by one raw data row before any exterior assignment is chosen.
The ordinary field is the programmed input. The extra field uses the independently
chosen substitute, including the inactive zero padding. -/
def Wiring.dataBit (guess : Fin (R+1) → ℕ → Bool) (row : Packing.Directory.Row) (j : ℕ) : Bool :=
  let u := Fin.ofNat (R+1) row.team
  let off := row.offset+j
  if row.field = 0 then
    if h : row.processor < r then ((G.program ++ List.ofFn (G.literal u ⟨row.processor,h⟩))[off]?).getD false else false
  else
    let x := row.processor*(G.program.length+t)+off
    if u.val=0 ∧ x<d then guess u x else false

/-- Every actual raw data source word is the corresponding Boolean value, both for
ordinary processor literals and for a prepared secondary pin. -/
theorem Wiring.read_dataBit (guess : Fin (R+1) → ℕ → Bool) (u : Fin (R+1)) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (ib hb sb : ℕ) (m : Memory w)
    (input : (G.processorFields u pin ext ib hb sb).ContainsInput m)
    (substituted : SubstitutionAt (G.pinLayout u ib hb sb) (guess u) m)
    (row : Packing.Directory.Row) (team : row.team = u.val) (proc : row.processor < r)
    (j : ℕ) (offset : row.offset+j < G.program.length+t) :
    m (row.sourceBase (G.pinLayout u ib hb sb)+j) = Fin.ofNat _ (G.dataBit guess row j).toNat := by
  have caller : Fin.ofNat (R+1) row.team = u := Fin.ext (by rw [team,Fin.val_ofNat,Nat.mod_eq_of_lt u.isLt])
  let L := G.pinLayout u ib hb sb
  by_cases field : row.field=0
  · have read := input.literal (⟨row.processor,proc⟩ : Fin L.processors) (⟨row.offset+j,offset⟩ : Fin L.literal)
    rw [Packing.Directory.Row.sourceBase,ite_eq_left field,Nat.add_assoc]
    apply read.trans
    change Fin.ofNat (2^w) (((G.program ++ List.ofFn (G.literal u ⟨row.processor,proc⟩))[row.offset+j]?).getD false).toNat = _
    unfold Wiring.dataBit
    rw [caller,ite_eq_left field,dite_eq_left proc]
  · let x := row.processor*L.literal+(row.offset+j)
    have lim : x < L.count := (Nat.add_lt_add_left offset _).trans_le
      ((Nat.succ_mul _ _).symm ▸ Nat.mul_le_mul_right (G.program.length+t) proc)
    have read := substituted x lim
    rw [Packing.Directory.Row.sourceBase,ite_eq_right field,Nat.add_assoc _ row.offset,Nat.add_assoc]
    change m (L.ibase+x) = _
    rw [read]
    simp only [Wiring.dataBit,ite_eq_right field,caller]
    change (if L.active x then Fin.ofNat _ (guess u x).toNat else 0) = Fin.ofNat _ (if L.active x then guess u x else false).toNat
    split <;> rfl

/-- The assigned value of a table row bit, independently of the exterior. Data rows
use their forced Boolean sources and each shared row uses the expansion assignment. -/
def Wiring.assignedRows (guess : Fin (R+1) → ℕ → Bool) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    {count : ℕ} (shared : Fin count → ℕ → Bool) (i : Fin count) (j : ℕ) : Bool :=
  if h : i.val < (D.directory pp lp).length then G.dataBit guess (D.directory pp lp)[i.val] j else shared i j

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFreeReceived
section
/-! # Used grouped inputs in the returning transmission memories

The directory supplies a cell and base for each original team and tile.
Reading that cell's final physical memory at the selected lane recovers
the programmed literal or the chosen substituted index of the route.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing TeamContraction RoutingISA RoutingISA.Transmission RoutingISA.Pins
open VPVNP.BurstRAM
open scoped Classical

variable {R r t pins link inner n w V g : ℕ} {Edge : Type} {G : Wiring R r t pins link inner n Edge}
    {inputPin : Fin pins → Bool} {ext : Exterior R r link → Bool} {wire : Routing.WireLayout (R+1) r link}
    {entries desc : ℕ} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {ib hb sb : Fin (R+1) → ℕ}

local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "D" => freeDirectory R r (G.program.length+t) link V g entries desc
local notation "Delivery" => ReturnedDelivery G inputPin ext wire D pp lp owner origin stride H PL

/-- The grouped input read from the actual receiver of this original team's
tile. Its base slot is the location populated by the live directory. -/
def receivedWord (lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (origin stride : ℕ)
    (H : Fin (R+1) → TeamHistory w) (a : FreeBlock R V) (j : Fin g) : Word w :=
  let dst := lp (a.1.val*V+a.2.val)
  (H (owner dst.1)).history.val.2.2 (origin+dst.1*stride+dst.2+j.val)

/-- Grouped Boolean ports as observed in the returned consumer memories.
Only the genuine literal and pin coordinates have prescribed contents. -/
def receivedBank (lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (origin stride : ℕ)
    (H : Fin (R+1) → TeamHistory w) : Ports (fun _ : FreeBlock R V => g) :=
  fun a j => decide ((receivedWord lp owner origin stride H a j).val = 1)

private theorem word_at_field (hg : 0 < g) (room : r*(2*(G.program.length+t)+R*link) ≤ V*g)
    (u : Fin (R+1)) (p : Fin r) (f : Fin 2) (j : Fin (G.program.length+t)) :
    let a := freeLane hg room (fromField u p f j)
    let x := freeFieldOrdinal p f j R link
    let dst := lp (u.val*V+x/g)
    receivedWord lp owner origin stride H a.1 a.2 =
      (H (owner dst.1)).history.val.2.2 (origin+dst.1*stride+dst.2+x%g) := by
  obtain ⟨hu,hs,hl⟩ := freeLane_field hg room u p f j
  dsimp only
  unfold receivedWord
  rw [hu,hs,hl]

private theorem substitute_word (i : Fin pins → Bool) (u : Fin (R+1)) (x : ℕ) :
    (if (PL u).active x then Fin.ofNat (2^w) (extendGuess i x).toNat else 0) =
      Fin.ofNat _ (liveBit u i x).toNat := by
  by_cases h : u = 0
  · subst u
    by_cases hx : x < pins <;> simp [Layout.active,Wiring.pinLayout,extendGuess,liveBit,hx]
  · have hu : u.val ≠ 0 := fun hu => h (Fin.ext hu)
    simp [Layout.active,Wiring.pinLayout,hu,h,liveBit]

/-- A returning native route delivers every used group coordinate, in the
actual machine-word encoding, for both programmed literals and prepared
substitution bits. The external live pin of the calling team may differ
from the index being substituted into the parse family. -/
theorem received_free_word (delivery : Delivery) (hg : 0 < g)
    (room : r*(2*(G.program.length+t)+R*link) ≤ V*g) (i : Fin pins → Bool)
    (subst : ∀ u, SubstitutionAt (PL u) (extendGuess i) (H u).initial)
    (z : FreePort R r (G.program.length+t)) :
    let a := freeLane hg room z
    receivedWord lp owner origin stride H a.1 a.2 = Fin.ofNat _ (freeBits G i z).toNat := by
  rcases z with ⟨u,p,j | j⟩
  · let observe (x : ℕ) : Word w :=
      let dst := lp (u.val*V+x/g)
      (H (owner dst.1)).history.val.2.2 (origin+dst.1*stride+dst.2+x%g)
    have obs := word_at_field (lp := lp) (H := H) (owner := owner) (origin := origin)
      (stride := stride) hg room u p 0 j
    have pos : freeFieldOrdinal p 0 j R link = p.val*(D).stride+j.val := by
      simp [freeFieldOrdinal,freeDirectory,Packing.Directory.Layout.stride]
    have result := delivery.live_literal hg (by change 0 < 2; decide) u u rfl p j
    exact (obs.trans (congrArg observe pos)).trans (result.trans (by
      change TeamTapeInputEmit.headerWord w (G.program ++ List.ofFn (G.literal u p)) j.val = _
      simp [TeamTapeInputEmit.headerWord,freeBits]))
  · let observe (x : ℕ) : Word w :=
      let dst := lp (u.val*V+x/g)
      (H (owner dst.1)).history.val.2.2 (origin+dst.1*stride+dst.2+x%g)
    have obs := word_at_field (lp := lp) (H := H) (owner := owner) (origin := origin)
      (stride := stride) hg room u p 1 j
    have pos : freeFieldOrdinal p 1 j R link =
        p.val*(D).stride+((D).literal+((D).teams-1)*(D).link)+j.val := by
      simp [freeFieldOrdinal,freeDirectory,Packing.Directory.Layout.stride]
    have result := delivery.live_substitute hg (by change 1 < 2; decide) u u rfl p j (extendGuess i) (subst u)
    have field : (finProdFinEquiv (p,j)).val = p.val*(D).literal+j.val := by
      change j.val+(G.program.length+t)*p.val = p.val*(G.program.length+t)+j.val
      ac_rfl
    refine (obs.trans (congrArg observe pos)).trans (result.trans ?_)
    simp only [freeBits,field]
    exact substitute_word (G := G) (ib := ib) (hb := hb) (sb := sb) i u _

/-- Reading a genuine used lane as a Boolean recovers the original raw
substitution, including inputs outside the residue box. -/
theorem received_raw_bank (delivery : Delivery) (hg : 0 < g)
    (room : r*(2*(G.program.length+t)+R*link) ≤ V*g) (bits : Fin pins → Bool)
    (subst : ∀ u, SubstitutionAt (PL u) (extendGuess bits) (H u).initial)
    (z : FreePort R r (G.program.length+t)) :
    let a := freeLane hg room z
    receivedBank lp owner origin stride H a.1 a.2 = freeBits G bits z := by
  have read := received_free_word delivery hg room bits subst z
  change decide ((receivedWord lp owner origin stride H (freeLane hg room z).1 (freeLane hg room z).2).val = 1) = _
  rw [read]
  have lim : 1 < 2^w := Nat.one_lt_pow delivery.word.ne' (by decide)
  cases freeBits G bits z <;> simp [Nat.mod_eq_of_lt lim]

/-- The free-bank premise of the numbered tensor expansion follows from the
native transmission memories for any successfully decoded canonical pin. -/
theorem received_free_bank {I : Type*} (codec : PinCodec I pins) (delivery : Delivery)
    (hg : 0 < g) (room : r*(2*(G.program.length+t)+R*link) ≤ V*g)
    {bits : Fin pins → Bool} {i : I} (decoded : codec.decode bits = some i)
    (subst : ∀ u, SubstitutionAt (PL u) (extendGuess bits) (H u).initial)
    (z : FreePort R r (G.program.length+t)) :
    let a := freeLane hg room z
    receivedBank lp owner origin stride H a.1 a.2 = freeBits G (codec.encode i) z := by
  rw [← (codec.decode_eq_some bits i).mp decoded]
  exact received_raw_bank delivery hg room bits subst z

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionRouteFactory
section
/-! # Pre-scheduler layout certificates from the two native descriptor writers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM Transmission Packing.Directory Function
open private index_covered from OAI.Fused.B0301x0

variable {w : ℕ}

/-- The incoming data and shared descriptors provide fitted routes and final-writer
facts at every genuine scheduler image and returning history. -/
structure WrittenPlacement (tab : TableLayout) (row : ℕ → TableRow) (before : Memory w)
    (pub : Arg → Word w) (d : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → ℕ)
    (origin stride : ℕ) (pins : Pins.Layout) : Prop where
  /-- Positive native word width. -/
  word : 0 < w
  /-- The populated data prefix precedes the end of the combined scheduler table. -/
  count : (d.directory pp lp).length ≤ tab.count
  /-- At least one processor supplies a data field. -/
  positive : 0 < d.processors
  /-- Physical input dimensions read by the data writer. -/
  dimensions : d.processors = pins.processors ∧ d.literal = pins.literal
  /-- Both arrays of actual data sources precede the cell banks. -/
  sourceRoom : pins.processors*pins.stride ≤ origin ∧ pins.ibase+pins.count ≤ origin
  /-- The final scheduler interval precedes all destination banks. -/
  after : tab.ordinals+tab.count ≤ origin
  /-- Full word room for all reached stores and sender reads. -/
  route : ∀ mt, tab.Image row (readings before) (readings mt) → RouteRanges tab pub mt
  /-- Actual raw source, destination, and width columns before the first transfer. -/
  columns : ∀ mt : Memory w, tab.Image row (readings before) (readings mt) →
    DataColumns (tableRange tab mt) d pp lp owner origin stride ∧ SourceColumns (tableRange tab mt) d pp lp pins
  /-- Appended symbol-pair rows have the native shared tag. -/
  sharedTag : ∀ mt : Memory w, tab.Image row (readings before) (readings mt) → ∀ i,
    (d.directory pp lp).length ≤ i → i < tab.count → (tableRange tab mt i).kind = 0
  /-- Every reached store of the installed table avoids the complete lower region. -/
  protects : ∀ mt : Memory w, tab.Image row (readings before) (readings mt) → ∀ i < tab.count, ∀ self a,
    a < tab.readExtent pins → (tableRange tab mt i).protectsCell self a
  /-- Data columns and actual final destinations at every native return. -/
  placed : ∀ h : TeamHistory w, h.rows = tableRange tab h.initial → h.count = tab.count →
    tab.Image row (readings before) (readings h.initial) → PlacedImage h d pp lp owner origin stride pins (tab.readExtent pins)

/-- Build the complete pre-scheduler certificate from the memory written by the
data lowering and the shared appender, together with the canonical cell slab placement.
The raw rows can be read directly using `DataWriter.demandAt_published`. -/
theorem WrittenPlacement.of_disjoint_writers {tab : TableLayout} {row : ℕ → TableRow} {before m : Memory w}
    (pub : Arg → Word w) (al : tab.Allocated w) (emit : DataWriter.Layout) (g : Cube.SharedRows.Layout)
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) (readings before))
    (fit : g.Fits w (readings (DataWriter.publish emit pub m)))
    (frame : g.frame = (pub 0).val) (output : g.records = emit.output)
    (sched : tab.records = emit.output) (count : g.dataCount = emit.count)
    (d : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → ℕ) (origin stride : ℕ)
    (data : (d.directory pp lp).length = emit.count) (total : tab.count = g.dataCount+g.groups.choose 2)
    (sep : (pub 0).val+13 < emit.output ∨ emit.output+emit.count*7 ≤ (pub 0).val+13)
    (raw : ∀ i : Fin (d.directory pp lp).length,
      DataWriter.demandAt (readings m) (emit.input+i.val*7) = (d.directory pp lp)[i.val])
    (fitted : ∀ i : Fin (d.directory pp lp).length,
      ∀ x ∈ DataWriter.record emit (readings m) (d.directory pp lp)[i.val], x < 2^w)
    (owners : ∀ i : Fin (d.directory pp lp).length,
      let cell := (d.directory pp lp)[i.val].cell
      readings m (emit.owners+cell*2) = owner cell ∧ readings m (emit.owners+cell*2+1) = origin+cell*stride)
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (placement : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (room : ∀ c, DataSlabs.size cell width c ≤ stride) (hw : 0 < w)
    (processors : d.processors = emit.pins.processors) (literal : d.literal = emit.pins.literal)
    (input : emit.pins.processors*emit.pins.stride ≤ origin) (substitute : emit.pins.ibase+emit.pins.count ≤ origin)
    (after : tab.ordinals+tab.count ≤ origin)
    (disjoint : origin+cells*stride ≤ g.banks ∨ g.banks+g.stride*g.groups^2 ≤ origin)
    (dataRoom : origin+cells*stride ≤ 2^w) (readRoom : tab.readExtent emit.pins ≤ g.banks) (capacity : g.banks+g.stride*g.groups^2 ≤ 2^w) :
    WrittenPlacement tab row before pub d pp lp owner origin stride emit.pins := by
  have cut : tab.readExtent emit.pins ≤ min origin g.banks := by
    exact le_min (by unfold TableLayout.readExtent; omega) readRoom
  have sharedAfter := (tab.readExtent_bounds emit.pins).1.trans readRoom
  have full : emit.count ≤ tab.count := by omega
  have columns {mt : Memory w} (image : tab.Image row (readings before) (readings mt)) :=
    DataColumns.of_writers image al d pp lp owner origin stride emit pub m g shared frame output sched count
      data full sep raw fitted owners
  have sources {mt : Memory w} (image : tab.Image row (readings before) (readings mt)) :=
    SourceColumns.of_writers image al d pp lp emit pub m g shared frame output sched count data full sep raw fitted
  have recBase := sched.trans output.symm
  have cnt := data.trans count.symm
  refine ⟨hw,data.trans_le full,bound.processors,⟨processors,literal⟩,⟨input,substitute⟩,after,?_,?_,?_,?_,?_⟩
  · intro mt image
    exact RouteRanges.of_banks pub image al placement bound origin stride room hw (columns image) (sources image)
      processors literal input substitute shared fit recBase cnt total after sharedAfter dataRoom capacity
  · exact fun _ image => ⟨columns image,sources image⟩
  · intro mt image i lo hi
    obtain ⟨t,ht,s,hs,rfl⟩ := index_covered g (cnt ▸ lo) (total ▸ hi)
    exact Fin.ext (g.shared_range_fields image al recBase total shared.rows hs ht).1
  · intro mt image i hi self a ha
    have pairs := Cube.SharedRows.Layout.LastWriteFields.of_scheduled image al fit recBase total shared.rows
    exact placed_protects_below_banks placement bound origin stride room hw (columns image) pairs cnt dataRoom capacity
      (total ▸ hi) self (ha.trans_le cut)
  · intro h rows returned image
    have pairs := Cube.SharedRows.Layout.LastWriteFields.of_scheduled image al fit recBase total shared.rows
    apply PlacedImage.of_disjoint_layout placement bound origin stride room hw (rows ▸ columns image) (rows ▸ sources image)
      (rows ▸ pairs) cnt (returned.trans total) disjoint dataRoom cut capacity

/-- The layout with data cells first and pair banks last remains a special case. -/
theorem WrittenPlacement.of_writers {tab : TableLayout} {row : ℕ → TableRow} {before m : Memory w}
    (pub : Arg → Word w) (al : tab.Allocated w) (emit : DataWriter.Layout) (g : Cube.SharedRows.Layout)
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) (readings before))
    (fit : g.Fits w (readings (DataWriter.publish emit pub m)))
    (frame : g.frame = (pub 0).val) (output : g.records = emit.output)
    (sched : tab.records = emit.output) (count : g.dataCount = emit.count)
    (d : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → ℕ) (origin stride : ℕ)
    (data : (d.directory pp lp).length = emit.count) (total : tab.count = g.dataCount+g.groups.choose 2)
    (sep : (pub 0).val+13 < emit.output ∨ emit.output+emit.count*7 ≤ (pub 0).val+13)
    (raw : ∀ i : Fin (d.directory pp lp).length,
      DataWriter.demandAt (readings m) (emit.input+i.val*7) = (d.directory pp lp)[i.val])
    (fitted : ∀ i : Fin (d.directory pp lp).length,
      ∀ x ∈ DataWriter.record emit (readings m) (d.directory pp lp)[i.val], x < 2^w)
    (owners : ∀ i : Fin (d.directory pp lp).length,
      let cell := (d.directory pp lp)[i.val].cell
      readings m (emit.owners+cell*2) = owner cell ∧ readings m (emit.owners+cell*2+1) = origin+cell*stride)
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (placement : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (room : ∀ c, DataSlabs.size cell width c ≤ stride) (hw : 0 < w)
    (processors : d.processors = emit.pins.processors) (literal : d.literal = emit.pins.literal)
    (input : emit.pins.processors*emit.pins.stride ≤ origin) (substitute : emit.pins.ibase+emit.pins.count ≤ origin)
    (after : tab.ordinals+tab.count ≤ origin)
    (disjoint : origin+cells*stride ≤ g.banks) (capacity : g.banks+g.stride*g.groups^2 ≤ 2^w) :
    WrittenPlacement tab row before pub d pp lp owner origin stride emit.pins :=
  of_disjoint_writers pub al emit g shared fit frame output sched count d pp lp owner origin stride data total sep
    raw fitted owners placement bound room hw processors literal input substitute after (Or.inl disjoint)
    (by omega) (by unfold TableLayout.readExtent; omega) capacity

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionNativeDelivery
section
/-! # Assembling the placed delivery from actual complete four-stage native routes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}

/-- Actual full native route returns on every team reconstruct a single delivery
context for all private and live lanes. The complete final register/memory pair
and chronological choices are those of the given physical runs. The written
layout is constructed from the two descriptor writers by `WrittenPlacement.of_writers`. -/
theorem exists_delivery_of_routes (tab : TableLayout) (row : ℕ → TableRow)
    (pub : Fin (R+1) → Arg → Word w) (mac : Fin (R+1) → TeamOpcode.Macros w 8)
    (s : Fin (R+1) → Bank w) (before : Fin (R+1) → Memory w) (pins : Fin (R+1) → Pins.Layout)
    (z : ∀ u, Returns route (pub u) (mac u) (s u) (before u))
    (al : tab.Allocated w) (ordered : tab.Ordered) (rowsFit : tab.RowsFit w row)
    (teams : R+1 = tab.teams) (widths : wire.width = tableWidth tab row teams)
    (base : ∀ u, (pub u 0).val = tab.frame)
    (fields : ∀ u, tab.frameFields (readings (before u))) (records : ∀ u, tab.recordsMatch row (readings (before u)))
    (dst ib hb sb : Fin (R+1) → ℕ)
    (frame : ∀ u, (G.transferFrame u wire.header (dst u)).At (readings (pub u)) (readings (before u)))
    (fit : ∀ u, (G.transferFrame u wire.header (dst u)).Fits w (pub u 0).val)
    (capacity : ∀ u x y, wire.header+legLoad al.teamCount (tab.widthMatrix row) x y+
      legLoad al.teamCount (tab.widthMatrix row) y x ≤ (G.transferFrame u wire.header (dst u)).capacity)
    (physical : ∀ u, (G.processorFields u pin ext (ib u) (hb u) (sb u)).ContainsInput (before u))
    (inputBefore : ∀ u, (G.processorFields u pin ext (ib u) (hb u) (sb u)).header.length ≤ tab.records)
    (written : ∀ u, WrittenPlacement tab row (before u) (pub u) D pp lp (fun c => (owner c).val) origin stride (pins u)) :
    ∃ (H : Fin (R+1) → TeamHistory w) (f : ReturnedDelivery G pin ext wire D pp lp owner origin stride H pins),
      f.table = tab ∧ f.row = row ∧ f.before = (fun u => readings (before u)) ∧
      ∀ u, (H u).history.val.2 = (z u).val.2 ∧
        (H u).history.val.1.flatMap TeamRAM.Event.choices = (z u).val.1.flatMap TeamRAM.Event.choices ∧
        tab.Image row (readings (before u)) (readings (H u).initial) ∧ (H u).rows = tableRange tab (H u).initial ∧
        (H u).pub = pub u ∧ (H u).macros = mac u ∧
        (∃ log t, Runs (pub u) (mac u) scheduleTable (s u) (before u) log t (H u).initial) ∧
        routingChecks tab row (G.transferFrame u wire.header (dst u)) (pub u) (fit u) teams (H u).initial := by
  choose H hpub hmac hr hc image checked final choices log bank installed using fun u =>
    route_history_of_return tab row (pub u) (mac u) (s u) (before u) al ordered rowsFit (base u)
      (fields u) (records u) _ (frame u) (fit u) teams (capacity u) (written u).route (z u)
  have transferred u := (written u).placed (H u) (hr u) (hc u) (image u)
  have B (u : Fin (R+1)) : HistoryBank G pin ext wire.width wire.header u (H u) (tab.readExtent (pins u)) :=
    HistoryBank.ofScheduled u (ib u) (hb u) (sb u) (dst u) (tab.readExtent (pins u)) teams widths (image u) al ordered
      ((hpub u).symm ▸ base u) (fields u) ((hpub u).symm ▸ frame u) ((hpub u).symm ▸ fit u)
      (capacity u) (physical u) (inputBefore u) (tab.readExtent_bounds _).1
  have relays u v (p : Hop wire.three wire.width u v) := (B v).checked_of_route teams widths
    ((hpub v).symm ▸ fit v) (by simpa only [hpub v] using checked v) u p
  refine ⟨H,⟨(written 0).word,tab,B,transferred,fun v => (B v).initial,relays,row,fun u => readings (before u),
    teams,widths,al,rowsFit,records,image,hr,hc,(written 0).count,(written 0).positive,
    fun u => (written u).dimensions,fun u => (written u).sourceRoom⟩,rfl,rfl,rfl,
    fun u => ⟨final u,choices u,image u,hr u,hpub u,hmac u,⟨log u,bank u,installed u⟩,checked u⟩⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionPairViews
section
/-! # Both physical views of a shared pair in the native cell banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open private sender_regs from OAI.Fused.B0307x0

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
local notation "Delivery" => ReturnedDelivery G pin ext L D pp lp owner origin stride H pins

private theorem shared_info (f : Delivery) (g : Cube.SharedRows.Layout) (u : Fin (R+1))
    {src : ℕ → ℕ} (em : g.Emitted src (f.before u)) (fit : g.Fits w src) (recBase : f.table.records = g.records)
    (ct : f.table.count = g.dataCount+g.groups.choose 2) {s t : ℕ} (hs : s < t) (ht : t < g.groups) :
    let i := g.rowIndex s t
    let row := (H u).rows i
    row.kind = 0 ∧ row.teamA.val = (f.row i).first ∧ row.teamB.val = (f.row i).second ∧
      row.width.val = (f.row i).width ∧ row.ordinal.val = f.table.ordinal f.row i ∧ g.LastWriteFields (H u).rows := by
  rw [f.ranges]
  let p := g.shared_range_fields (f.image u) f.allocated recBase ct em.rows hs ht
  let cols := tableRange_fields (f.image u) f.allocated (f.records u) (ct ▸ g.index_lt hs ht)
  exact ⟨Fin.ext p.1,cols.2.1,cols.2.2.1,cols.2.2.2.1,cols.2.2.2.2,
    Cube.SharedRows.Layout.LastWriteFields.of_scheduled (f.image u) f.allocated fit recBase ct em.rows⟩

/-- A co-located symbol pair gets the same single chronological guess in its
forward and reverse views. The width and the two addresses are the emitted ones. -/
theorem ReturnedDelivery.local_pair (f : Delivery) (g : Cube.SharedRows.Layout) (u : Fin (R+1))
    {src : ℕ → ℕ} (em : g.Emitted src (f.before u)) (fit : g.Fits w src)
    (recBase : f.table.records = g.records) (ct : f.table.count = g.dataCount+g.groups.choose 2)
    (room : g.banks+g.stride*g.groups^2 ≤ 2^w) {s t j : ℕ} (hs : s < t) (ht : t < g.groups)
    (first : (f.row (g.rowIndex s t)).first = u.val) (second : (f.row (g.rowIndex s t)).second = u.val)
    (inside : j < (f.row (g.rowIndex s t)).width) :
    let b := if (H u).bits (g.rowIndex s t) j then (1 : Word w) else 0
    (H u).history.val.2.2 (g.view s t+j) = b ∧ (H u).history.val.2.2 (g.view t s+j) = b := by
  let i := g.rowIndex s t
  let a := (H u).rows i
  obtain ⟨tag,ha,hb,hw,_,fields⟩ := shared_info f g u em fit recBase ct hs ht
  have self : (H u).team = a.teamA := Fin.ext ((f.bank u).team.trans (ha.trans first).symm)
  have same : a.teamA = a.teamB := Fin.ext ((ha.trans first).trans (hb.trans second).symm)
  have sel : a.selected (H u).team = some (some .sharedHere) := by
    change a.kind = 0 at tag
    rw [self]
    simp [Range.selected,Range.bank,decision,Decision.role,tag,same]
  have count := (f.fullCount u).trans ct
  apply (H u).local_shared
  · rw [count]; exact Cube.SharedRows.Layout.shared_lastWrite_A fields room _ hs ht sel (hw ▸ inside) (by decide)
  · rw [count]; exact Cube.SharedRows.Layout.shared_lastWrite_B fields room _ hs ht sel (hw ▸ inside) (by decide)

/-- Both ends of a remote pair read the *specified* shared exterior coordinate.
The relay and hop ordinal are computed from the public scheduler's prefix, and
both values are read from the returned RAM at their distinct ordered views. -/
theorem ReturnedDelivery.remote_pair (f : Delivery) (g : Cube.SharedRows.Layout) (u z : Fin (R+1))
    (different : u ≠ z) (src : Fin (R+1) → ℕ → ℕ) (em : ∀ v, g.Emitted (src v) (f.before v))
    (fit : ∀ v, g.Fits w (src v)) (recBase : f.table.records = g.records)
    (ct : f.table.count = g.dataCount+g.groups.choose 2) (room : g.banks+g.stride*g.groups^2 ≤ 2^w)
    {s t j : ℕ} (hs : s < t) (ht : t < g.groups) (first : (f.row (g.rowIndex s t)).first = u.val)
    (second : (f.row (g.rowIndex s t)).second = z.val) (inside : j < (f.row (g.rowIndex s t)).width) :
    let i := g.rowIndex s t
    let k := f.table.ordinal f.row i+j
    let v := Routing.relay L.three different k
    ∃ p : Hop L.three L.width u v, p.1 = z ∧ p.2.val = k ∧
      let val := Fin.ofNat (2^w) ((L.exteriorEquiv ext).hop u v p).toNat
      (H u).history.val.2.2 (g.view s t+j) = val ∧ (H z).history.val.2.2 (g.view t s+j) = val := by
  let i := g.rowIndex s t
  let a := (H u).rows i
  let b := (H z).rows i
  obtain ⟨tagA,ua,ub,uw,uo,uFields⟩ := shared_info f g u (em u) (fit u) recBase ct hs ht
  obtain ⟨tagB,za,zb,zw,zo,zFields⟩ := shared_info f g z (em z) (fit z) recBase ct hs ht
  have selfA : (H u).team = a.teamA := Fin.ext ((f.bank u).team.trans (ua.trans first).symm)
  have selfB : (H z).team = b.teamB := Fin.ext ((f.bank z).team.trans (zb.trans second).symm)
  have neA : a.teamA ≠ a.teamB := fun eq => different (Fin.ext ((ua.trans first).symm.trans ((congrArg Fin.val eq).trans (ub.trans second))))
  have neB : b.teamA ≠ b.teamB := fun eq => different (Fin.ext ((za.trans first).symm.trans ((congrArg Fin.val eq).trans (zb.trans second))))
  have selA : a.selected (H u).team = some (some .receiveA) := by
    change a.kind = 0 at tagA
    rw [selfA]; simp [Range.selected,Range.bank,decision,Decision.role,tagA,neA]
  have selB : b.selected (H z).team = some (some .receiveB) := by
    change b.kind = 0 at tagB
    rw [selfB]; simp [Range.selected,Range.bank,decision,Decision.role,tagB,neB.symm]
  have lw := Cube.SharedRows.Layout.shared_lastWrite_A uFields room _ hs ht selA (uw ▸ inside) (by decide)
  have rw' := Cube.SharedRows.Layout.shared_lastWrite_B zFields room _ hs ht selB (zw ▸ inside) (by decide)
  rw [← ct,← f.fullCount u] at lw
  rw [← ct,← f.fullCount z] at rw'
  let A := (f.bank u).bit (f.placed u) lw.row_lt selA lw.slot_lt.le
  let B := (f.bank z).bit (f.placed z) rw'.row_lt selB rw'.slot_lt.le
  let k := f.table.ordinal f.row i+j
  let v := Routing.relay L.three different k
  have lim : k < demand L.width u z := by
    let frame := G.transferFrame u L.header (f.bank u).initial.dst
    have span : ScheduledRange frame L.width a := by
      change ScheduledRange frame L.width ((H u).rows i)
      rw [f.ranges]
      exact f.widths.symm ▸ ScheduledRange.of_table (f.image u) f.allocated f.rowsFit (f.records u) frame f.teams
        (ct ▸ g.index_lt hs ht)
    have bound := span.demand neA
    have sa : (⟨a.teamA.val,span.first⟩ : Fin (R+1)) = u := Fin.ext (ua.trans first)
    have sb : (⟨a.teamB.val,span.second⟩ : Fin (R+1)) = z := Fin.ext (ub.trans second)
    change a.ordinal.val+a.width.val ≤ demand L.width ⟨a.teamA.val,_⟩ ⟨a.teamB.val,_⟩ at bound
    rw [sa,sb] at bound
    change a.ordinal.val = f.table.ordinal f.row i at uo
    change a.width.val = (f.row i).width at uw
    dsimp only [k]; rw [← uo]
    exact (Nat.add_lt_add_left (uw ▸ inside) _).trans_le bound
  let p : Hop L.three L.width u v := ⟨z,⟨k,by simp [v,pairBits,different,lim]⟩⟩
  let vv := Routing.relay L.three different (a.ordinal.val+j)
  have ordA : a.ordinal.val+j=k := congrArg (·+j) uo
  have rel : RelayWordAgrees (readings (f.relay vv).pub) (readings (f.relay vv).mem)
      u vv z ((a.ordinal.val+j)/(R+1-2)) := by
    dsimp only [vv]; rw [ordA]; exact f.checked u v p
  have wireEq := TransferBank.remote_shared different (H u) (H z) lw rw' A B (f.bank u).args rfl (f.bank z).args rfl
    (ub.trans second) (za.trans first) (uo.trans zo.symm) (ordA ▸ lim) (f.relay vv) rel
  have peek := A.read_source_hop f.word p
  have regs := sender_regs a (H u).team j (lw.slot_lt.trans a.width.isLt)
  have actual := (H u).readback lw
  change (H u).history.val.2.2 (g.view s t+j) = A.mem (endpointNat 10 (H u).pub (a.bitBank (H u).team j) A.mem) at actual
  have args : A.pub = (H u).pub := (f.bank u).args
  have own := A.schedule.frame.1
  have teams := A.schedule.frame.2.1
  change frameField (readings A.pub) (readings A.mem) 0 = u.val at own
  change frameField (readings A.pub) (readings A.mem) 1 = R+1 at teams
  have peerA : a.teamB.val = z.val := ub.trans second
  have addr : endpointNat 10 (H u).pub (a.bitBank (H u).team j) A.mem =
      routedAddress (readings A.pub) (readings A.mem) u v z (k/(R+1-2)) := by
    calc _ = endpointNat 10 A.pub (a.bitBank (H u).team j) A.mem :=
            congrArg (fun p => endpointNat 10 p (a.bitBank (H u).team j) A.mem) args.symm
         _ = _ := by simp only [endpointNat_eq,own,teams,regs.1,peerA,regs.2,ordA,endpointRelay_eq L.three different,v]
  rw [addr] at actual
  have value : (H u).history.val.2.2 (g.view s t+j) =
      Fin.ofNat (2^w) ((L.exteriorEquiv ext).hop u v p).toNat := by
    rw [actual]; apply Fin.ext
    exact peek.trans (Nat.mod_eq_of_lt ((Bool.toNat_lt _).trans_le (Nat.one_lt_pow f.word.ne' (by decide : 1<2)))).symm
  exact ⟨p,rfl,rfl,value,wireEq.symm.trans value⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterHopRecord
section
/-! # Inverting a physical relay hop to its nonlocal source record -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Routing

private theorem pairKey_eq_ends (tab : TableLayout) {a b c d : ℕ}
    (ha : a < tab.teams) (hb : b < tab.teams) (hc : c < tab.teams) (hd : d < tab.teams)
    (key : tab.pairKey a b = tab.pairKey c d) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  let x : Fin tab.teams × Fin tab.teams := (⟨min a b,(min_le_left ..).trans_lt ha⟩,⟨max a b,max_lt ha hb⟩)
  let y : Fin tab.teams × Fin tab.teams := (⟨min c d,(min_le_left ..).trans_lt hc⟩,⟨max c d,max_lt hc hd⟩)
  have eqn : finProdFinEquiv x = finProdFinEquiv y := by
    apply Fin.ext
    change max a b+tab.teams*min a b = max c d+tab.teams*min c d
    simpa only [TableLayout.pairKey,Nat.add_comm,Nat.mul_comm] using key
  have same := finProdFinEquiv.injective eqn
  have lo : min a b = min c d := congrArg (fun z : Fin tab.teams × Fin tab.teams => z.1.val) same
  have hi : max a b = max c d := congrArg (fun z : Fin tab.teams × Fin tab.teams => z.2.val) same
  omega

/-- Every hop recovers its actual descriptor, its interior bit offset, both endpoints
up to orientation and its assigned data bit from the packed unordered list. -/
theorem TableLayout.hop_record {w N : ℕ} {hR : 2 < N} {width : Fin N → Fin N → ℕ} {u v : Fin N}
    (tab : TableLayout) (row : ℕ → TableRow) (fit : tab.RowsFit w row) (teams : N = tab.teams)
    (widthEq : width = Transmission.tableWidth tab row teams) (value : Fin tab.count → ℕ → Bool)
    (p : Hop hR width u v) :
    ∃ (i : Fin tab.count) (j : ℕ), j < (row i).width ∧ tab.ordinal row i+j = p.2.val ∧
      (((row i).first = u.val ∧ (row i).second = p.1.val) ∨
        ((row i).first = p.1.val ∧ (row i).second = u.val)) ∧
      tab.recordPayload row value (min u p.1) (max u p.1) p.2.val = value i j := by
  have hp : p.2.val ∈ pairBits hR u p.1 v (demand width u p.1) := p.2.property
  have ne : u ≠ p.1 := by
    rintro he
    simp only [pairBits,dite_eq_right (not_ne_iff.mpr he),Finset.notMem_empty] at hp
  simp only [pairBits,dite_eq_left ne] at hp
  have bound : p.2.val < demand width u p.1 := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
  simp only [demand,ite_eq_right ne,widthEq] at bound
  let key := tab.pairKey u.val p.1.val
  have hq : p.2.val < tab.pairWidth row tab.count key := bound
  let e := tab.recordBitsEquiv row key
  let x := e.symm ⟨p.2.val,hq⟩
  obtain ⟨_,hk,inside⟩ := x.property
  have ordinal : tab.ordinal row x.val.1+x.val.2 = p.2.val := congrArg Fin.val (e.apply_symm_apply _)
  obtain ⟨_,first,second⟩ := fit.labels x.val.1 x.val.1.isLt
  have ends := pairKey_eq_ends tab first second (teams ▸ u.isLt) (teams ▸ p.1.isLt) hk
  refine ⟨x.val.1,x.val.2,inside,ordinal,ends,?_⟩
  rw [← ordinal]
  rcases ends with h | h
  · exact tab.recordPayload_eq row value u p.1 ne _ h.1 h.2 _ inside
  · simpa only [min_comm p.1 u,max_comm p.1 u] using
      tab.recordPayload_eq row value p.1 u ne.symm _ h.1 h.2 _ inside

end RoutingISA

end BorderVNP
end Computability
end OAI
end
