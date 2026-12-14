-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.B0309x1
import OAI.Fused.W0060
import OAI.Fused.W0043
import OAI.Fused.W0031
import OAI.Fused.B0357
import OAI.Fused.W0047
import OAI.Fused.W0032
import OAI.Fused.W0039
import OAI.Fused.W0011
import OAI.Fused.W0037
import OAI.Fused.W0029
import OAI.Fused.B0369x1
import OAI.Fused.B0287x1
import OAI.Fused.W0015
import OAI.Fused.W0048

-- SOURCE OAI.Computability.BorderVNP.CubeHostScatterPreparedColumns
section
/-! # Recovering the host's source columns from the native interval and pair-directory images -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA RoutingISA.Evaluator RoutingISA.CubeArena RoutingISA.LocalRow VPVNP.BurstRAM Physical Physical.Owned Tally
open private array_word from OAI.Fused.W0060

variable {ar : CubeArena.Layout} {il : NativeIntervals.Layout} {w frame controls R broadcast : ℕ}
variable {axis : Fin (ar.n+1)} {before dir orig after mem : ℕ → ℕ}

/-- Geometry of the genuine processed cable and chooser arrays. Every cable row is
stored below the secondary header, and its labels and ordinal belong to the public arena. -/
structure CableColumns (ar : CubeArena.Layout) (frame : ℕ) (il : NativeIntervals.Layout) (before : ℕ → ℕ) : Prop where
  labels : il.labels = ar.publicBase
  ordinals : il.ordinals = ar.ordinalBase
  cables : frame+112 ≤ il.cables ∧ il.cables+3*il.count ≤ ar.header.header
  count : il.count ≤ ar.cables
  endpoints : ∀ i < il.count, il.src before i < ar.cells ∧ il.dst before i < ar.cells

/-- Actual pre-transmission directory construction and the returned interval image
supply all host columns, including unused rows and diagonal or antipodal label pairs.
Only memory words outside the evaluator's mutating arrays are transported. -/
theorem residentRows_of_columns (l : Layout) (space : CableColumns ar frame il before)
    (fit : NativeIntervals.Layout.Fits il w before) (interval : il.Image before il.count dir)
    (low : ∀ x < ar.publicBase, dir x = orig x)
    (entry : NativeEntry ar frame controls axis R (powerHeaderImage ar broadcast dir) orig after)
    (primary : frame+112 ≤ ar.header.header)
    (transfer : ∀ x, x < ar.records → (x < ar.header.header+13 ∨ ar.publicBase ≤ x) →
      x ≠ frame+13 → x ≠ frame+46 → mem x = after x)
    (shape : l.count = il.count ∧ l.alphabet = il.alphabet ∧ l.cables = il.cables ∧ l.labels = il.labels ∧
      l.ordinals = il.ordinals ∧ l.pairs = ar.pairDirectory)
    (banks : l.blocks = ar.header.blocks ∧ l.bc = ar.h*ar.b ∧ l.bankWidth = bankWidth ar.n ar.b ar.h ar.K ar.s ∧
      l.selectorWidth = selectorWidth ar.n ar.K ar.h) :
    ResidentRows l il before dir mem ar.n ar.header.d ar.header.blocks ar.b ar.h ar.K ar.s := by
  obtain ⟨num,alpha,cables,labels,ordinals,pairs⟩ := shape
  obtain ⟨scheduled,result,written⟩ := entry.image
  obtain ⟨hdr,labHi,group,owners,pairEnd,hostEnd,_,_⟩ := ar.writer_order
  have groupLow : ar.publicBase ≤ ar.groupWeights := (Nat.le_add_right ..).trans labHi
  have power : ar.powerBase ≤ ar.groupWeights := (Nat.le_add_right ..).trans ar.group_order.2.2.2.2.2.2.2.1
  have above (x : ℕ) (lo : ar.publicBase ≤ x) (hi : x < ar.records) : mem x = after x :=
    transfer x hi (.inr lo) (by omega) (by omega)
  have selected (x : ℕ) (lo : ar.publicBase ≤ x) (hi : x < ar.powerBase) : mem x = dir x :=
    (above x lo (by omega)).trans ((scheduled_before ar result written.pairRows ⟨rfl,rfl,rfl,rfl,rfl⟩ (by omega)).trans
      (array_word ar dir broadcast lo hi))
  have cable (r : Fin il.count) (off : ℕ) (lim : off < 3)
      (word : il.cables+3*r.val+off ∈ [il.cables+3*r.val,il.cables+3*r.val+1,il.cables+3*r.val+2,
        il.labels+il.src before r.val,il.labels+il.dst before r.val]) :
      mem (il.cables+3*r.val+off) = before (il.cables+3*r.val+off) := by
    have bounds := space.cables
    have valid := r.isLt
    have preserve := fit.input r.val valid _ word
    exact (transfer _ (by omega) (.inl (by omega)) (by omega) (by omega)).trans
      ((entry.low _ (by omega)).trans ((low _ (by omega)).symm.trans (interval.outside _ preserve.1 preserve.2)))
  have endpoints (r : Fin il.count) : l.cell mem r.val false = il.src before r.val ∧
      l.cell mem r.val true = il.dst before r.val ∧ l.width mem r.val = il.width before r.val := by
    simp only [Layout.cell,Layout.width,NativeIntervals.Layout.src,NativeIntervals.Layout.dst,NativeIntervals.Layout.width,
      cables,Bool.toNat_false,Bool.toNat_true,Nat.add_zero]
    exact ⟨cable r 0 (by decide) (by simp),cable r 1 (by decide) (by simp),cable r 2 (by decide) (by simp)⟩
  have labelHi := (arena_label_arrays ar).2.1
  have ordinalLo := ar.group_order.2.2.2.2.2.1
  have ordinalEnd : ar.ordinalBase+ar.cables = ar.powerBase := rfl
  refine ⟨num,alpha,endpoints,?_,?_,?_,banks⟩
  · intro r side
    rw [labels]
    have valid := space.endpoints r.val r.isLt
    have cell : l.cell mem r.val side < ar.cells := by cases side <;> first
      | exact (endpoints r).1 ▸ valid.1
      | exact (endpoints r).2.1 ▸ valid.2
    have atLabel : il.labels+l.cell mem r.val side ∈
        [il.cables+3*r.val,il.cables+3*r.val+1,il.cables+3*r.val+2,il.labels+il.src before r.val,il.labels+il.dst before r.val] := by
      cases side
      · simp [(endpoints r).1]
      · simp [(endpoints r).2.1]
    have preserve := fit.input r.val r.isLt _ atLabel
    exact (selected _ (space.labels ▸ Nat.le_add_right ..) (by rw [space.labels]; omega)).trans (interval.outside _ preserve.1 preserve.2)
  · intro r
    rw [ordinals]
    have bound := r.isLt.trans_le space.count
    exact selected _ (space.ordinals ▸ ordinalLo.trans (Nat.le_add_right ..)) (by rw [space.ordinals]; omega)
  · have result := Padding.tripleWords_of_image (n := ar.n) written.pairRows rfl
    intro u v
    let x := ar.pairDirectory+3*(HostAddress.code u*ar.header.d^(ar.n+1)+HostAddress.code v)
    have pos : ar.publicBase ≤ x := by dsimp only [x]; omega
    have upper : x+2 < ar.records := by
      have key := (finProdFinEquiv (finFunctionFinEquiv u,finFunctionFinEquiv v)).isLt
      change HostAddress.code v+ar.header.d^(ar.n+1)*HostAddress.code u < ar.header.d^(ar.n+1)*ar.header.d^(ar.n+1) at key
      have small : HostAddress.code u*ar.header.d^(ar.n+1)+HostAddress.code v < ar.alphabet^2 := by
        simpa only [CubeArena.Layout.alphabet,pow_two,Nat.add_comm,Nat.mul_comm] using key
      dsimp only [x]; omega
    rw [pairs]
    exact ⟨(above x pos (by omega)).trans (result u v).1,(above _ (by omega) (by omega)).trans (result u v).2.1,
      (above _ (by omega) upper).trans (result u v).2.2⟩

end Cube.HostScatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeHostScatterChooserReceipt
section
/-! # The real physical cable numbering at a returning label and interval computation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open Crossing Physical MeanChoice RoutingISA LocalRow NativeIntervals VPVNP.BurstRAM

variable {D w : ℕ} {P : Type*} {bits : P → ℕ} {C : Type} [Fintype C] [DecidableEq C]
variable {A : Type*} [Fintype A] {ar : CubeArena.Layout}
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {r z : Bank w} {m dir : Memory w} {events : List (TeamRAM.Event w)}

/-- The actual label and interval return supplies the intermediate RAM, interval
image, native cable endpoint bounds and physical edge order needed by the host. -/
theorem chooser_columns (N : Network D P bits) (cell : N.Site → C) (recv : A → C) (dataWidth : A → ℕ)
    (fit : LabelPrefixFits (pub 0).val w (readings m))
    (run : Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) r m events z dir) :
    let orig := readings m
    let frame := (pub 0).val
    let t := LabelIndex.layout frame orig
    let il := chooserLayout t frame (orig (frame+48)) (orig (frame+57)) (orig (frame+58))
    ∀ (cells : C ≃ Fin t.cells) (edges : N.CrossingEdge cell ↪ Fin t.cableCount) (data : A ↪ Fin t.deliveryCount)
      (positive : 0 < ar.header.d) (alphabet : ar.header.d^(ar.n+1) = t.labels),
      MeanChoice.RowPlacement (networkRows N cell recv dataWidth) (LabelIndex.fromTables t orig fit.endpoints)
        cells (edges.sumMap data) →
      t.deliveries+t.deliveryCount*7 ≤ il.labels → frame+112 ≤ t.cables →
      t.cables+3*t.cableCount ≤ ar.header.header → t.cells=ar.cells → t.cableCount ≤ ar.cables →
      il.labels=ar.publicBase → il.ordinals=ar.ordinalBase →
      ∃ before : Memory w, il.Image (readings before) il.count (readings dir) ∧ il.Fits w (readings before) ∧
        il.Fields (readings before) ∧ CableColumns ar frame il (readings before) ∧
        (∀ x < ar.publicBase, readings dir x = orig x) ∧
        ∃ (ord : N.CrossingEdge cell ≃ Fin (Fintype.card (N.CrossingEdge cell))) (row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin il.count),
          (∀ e, row (ord e) = edges e) ∧ NativeIntervals.PhysicalRows N cell il (readings before) ord row
            (cells.toEmbedding.trans Fin.valEmbedding) (meanPackedLabel N cell recv dataWidth ((List.finRange t.cells).map cells.symm) ar.n ar.header.d positive)
            (productCode ar.n ar.header.d il.alphabet alphabet) := by
  intro orig frame t il cells edges data positive alphabet placed dataEnd above below nCells cableBound lab ordinal
  obtain ⟨_,mid,before,_,_,chooser,interval⟩ := CellDispatch.seq_split run
  have chooserTrace := native_chooser_rows N cell recv dataWidth pub mac ar.n ar.header.d positive r m fit.endpoints cells
    edges data alphabet placed fit.allocated fit.cables dataEnd fit.heads (by have lo := fit.frame; have hi := fit.heads; omega) fit.means fit.envelope
  obtain ⟨_,u,m',canon,_,off,codes,ord,row,aligned,physical⟩ := chooserTrace
  obtain ⟨_,rfl,rfl⟩ := chooser.unique_of_deterministic (by decide) canon
  have keep (a : ℕ) (ha : a < il.labels) : readings before a = orig a := congrArg Fin.val (off a ha)
  have bound (i : Fin t.cells) : readings before (il.labels+i.val) < t.labels := by
    have pos := pow_pos positive (ar.n+1)
    have shape : ar.header.d^(ar.n+1)-1+1 = t.labels := by omega
    exact (codes i).trans_lt ((Physical.tableCodes t orig fit.endpoints (ar.header.d^(ar.n+1)-1) i).isLt.trans_le shape.le)
  have room := chooser_interval_fits t orig (readings before) frame il.labels il.widths il.ordinals w
    fit.endpoints keep bound fit.positive fit.cables fit.frame fit.widths fit.ordinals fit.space fit.envelope
  have field (j : ℕ) (hj : j ≤ 58) := keep (frame+j) (by have lo := fit.frame; change frame+58 < il.labels at lo; omega)
  have fields : il.Fields (readings before) := ⟨field 6 (by decide),field 7 (by decide),field 48 (by decide),field 56 (by decide),
    field 57 (by decide),field 58 le_rfl⟩
  obtain ⟨_,_,_,actual,_,_,img⟩ := run_prepare pub mac il mid before room rfl fields
  obtain ⟨_,_,rfl⟩ := interval.unique_of_deterministic (by decide) actual
  refine ⟨before,img,room,fields,⟨lab,ordinal,⟨above,below⟩,cableBound,?_⟩,?_,ord,row,aligned,physical⟩
  · intro i hi
    have old := fit.endpoints.cables i hi
    have cab := fit.cables
    change t.cables+t.cableCount*3 ≤ il.labels at cab
    have hs : il.src (readings before) i = (LabelIndex.cableAt t orig i).src := by
      change readings before (t.cables+3*i) = orig (t.cables+i*3)
      rw [Nat.mul_comm i 3,keep _ (by change i < t.cableCount at hi; omega)]
    have hd : il.dst (readings before) i = (LabelIndex.cableAt t orig i).dst := by
      change readings before (t.cables+3*i+1) = orig (t.cables+i*3+1)
      rw [Nat.mul_comm i 3,keep _ (by change i < t.cableCount at hi; omega)]
    exact ⟨hs ▸ nCells ▸ old.1,hd ▸ nCells ▸ old.2⟩
  · intro x hx
    have wi : il.labels+t.cells ≤ il.widths := fit.widths
    have oi : il.widths+t.labels^2 ≤ il.ordinals := fit.ordinals
    have lo : x < il.labels := lab ▸ hx
    exact (img.outside x (by omega) (by omega)).trans (keep x lo)

end Cube.HostScatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterOwnedHostColumns
section
/-! # Source rows at the physical host program after a genuine distributed return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator Evaluator

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

/-- The complete returned team image retains the input of the actual data descriptor
compiler at every immutable low geometry or public table word below the records. -/
theorem SharedWriters.owned_data_input_static (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q) (u : Fin (R+1))
    {width : ℕ} {rr rt : Bank w} {initial last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory ar.n width (H u).pub (H u).macros rr initial es rt last)
    (ready : DataReady (H u).pub W.dataInput)
    (records : (DataWriter.layout (readings (H u).pub) (readings W.dataInput)).output = ar.records)
    (source : src u = readings W.sharedInput)
    (x : ℕ) (before : x < ar.records) (extent : x < ar.header.header+13 ∨ ar.publicBase ≤ x)
    (emitter : x ≠ readings (H u).pub 0+13) (directory : x ≠ readings (H u).pub 0+46) :
    readings (F.output u) x = readings W.dataInput x := by
  have no13 : x ≠ g.frame+13 := (handoff.frame u) ▸ emitter
  have no46 : x ≠ readings (F.pub u) 0+46 := (handoff.pub u) ▸ directory
  have returned := writer.owned_output_static symbols handoff receipt u x before extent no13 no46
  have same : W.sharedInput x = W.dataInput x := by
    rw [W.dataImage ready,DataWriter.publish,Function.update_of_ne (show x ≠ ((H u).pub 0).val+13 from emitter),
      Packing.Directory.ISA.putWords_outside _ _ _ _ (.inl (records ▸ before))]
  exact returned.trans ((congrFun source x).trans (congrArg Fin.val same))

/-- At an actual owned return, the host reads exactly the true cells, widths, chosen
product labels, within-bin ordinal and packet triples from the physical geometry.
The table indices and all five dynamic host sizes refer to that team's returned RAM. -/
theorem SharedWriters.owned_host_columns (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q) (u : Fin (R+1))
    {controls broadcast width : ℕ} {rr rt : Bank w} {initial last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory ar.n width (H u).pub (H u).macros rr initial es rt last)
    (ready : DataReady (H u).pub W.dataInput)
    (records : (DataWriter.layout (readings (H u).pub) (readings W.dataInput)).output = ar.records)
    (source : src u = readings W.sharedInput)
    (il : NativeIntervals.Layout) (before dir : ℕ → ℕ)
    (interval : il.Image before il.count dir) (fit : il.Fits w before)
    (fields : il.Fields before) (atFrame : il.frame = readings (H u).pub 0)
    (space : HostScatter.CableColumns ar il.frame il before) (widths : il.widths = ar.widthBase)
    (low : ∀ x < ar.publicBase, dir x = readings initial x)
    (entry : NativeEntry ar il.frame controls decl.1 R (LocalRow.powerHeaderImage ar broadcast dir) (readings initial) (readings W.dataInput))
    (pair : readings initial (il.frame+91) = ar.pairDirectory)
    (packetWidth : readings initial (il.frame+93) = Tally.bankWidth ar.n ar.b ar.h ar.K ar.s)
    (selWidth : readings initial (il.frame+94) = Tally.selectorWidth ar.n ar.K ar.h) :
    HostScatter.ResidentRows (HostScatter.Layout.fromFrame (readings (F.pub u) 0) (readings (F.output u)))
      il before dir (readings (F.output u)) ar.n ar.header.d ar.header.blocks ar.b ar.h ar.K ar.s := by
  let out := readings (F.output u)
  let host := HostScatter.Layout.fromFrame il.frame out
  have base : readings (F.pub u) 0 = il.frame := (congrFun (congrArg readings (handoff.pub u)) 0).trans atFrame.symm
  have gFrame : g.frame = il.frame := (handoff.frame u).trans atFrame.symm
  have primary : il.frame+112 ≤ ar.header.header := atFrame ▸ (handoff.room u).primary
  have same (x : ℕ) (hx : x < ar.records) (extents : x < ar.header.header+13 ∨ ar.publicBase ≤ x)
      (emitter : x ≠ il.frame+13) (directory : x ≠ il.frame+46) : out x = readings W.dataInput x := by
    exact writer.owned_data_input_static symbols handoff receipt u W ready records source x hx extents
      (atFrame ▸ emitter) (atFrame ▸ directory)
  have htop := ar.writer_order.1
  have original (j : ℕ) (hj : j < 112) (h13 : j ≠ 13) (h46 : j ≠ 46) :
      out (il.frame+j) = readings initial (il.frame+j) := by
    have lo := (Nat.add_lt_add_left hj _).trans_le primary
    exact (same _ (lo.trans_le (secondary_le_records ar)) (.inl (by omega)) (Nat.add_left_cancel.mt h13)
      (Nat.add_left_cancel.mt h46)).trans (entry.low _ lo)
  have beforeFrame (j : ℕ) (hj : j < 112) (h13 : j ≠ 13) (h46 : j ≠ 46) : out (il.frame+j) = before (il.frame+j) := by
    have lo : il.frame+j < ar.publicBase := by omega
    have wi := ar.group_order.2.2.2.2.1
    have oi := ar.group_order.2.2.2.2.2.1
    have unchanged := interval.outside (il.frame+j) (by rw [widths]; omega) (by rw [space.ordinals]; omega)
    exact (original j hj h13 h46).trans ((low _ lo).symm.trans unchanged)
  have ptrs := handoff.source u
  have keep (j : ℕ) (hj : j < 112) (h13 : j ≠ 13) (h46 : j ≠ 46) :
      out (il.frame+j) = src u (il.frame+j) :=
    writer.owned_output_static symbols handoff receipt u _ ((Nat.add_lt_add_left hj _).trans_le
      (primary.trans (secondary_le_records ar))) (.inl (by omega)) (gFrame ▸ Nat.add_left_cancel.mt h13)
      (base ▸ Nat.add_left_cancel.mt h46)
  have hd : out (il.frame+63) = ar.header.header := (keep 63 (by decide) (by decide) (by decide)).trans (atFrame ▸ ptrs.setup.header)
  have payload : out (il.frame+61) = ar.h*ar.b := (keep 61 (by decide) (by decide) (by decide)).trans (atFrame ▸ ptrs.setup.bc)
  have hostHeader : out (ar.header.header+7) = ar.header.blocks := by
    obtain ⟨_,_,_,_,pairEnd,hostEnd,_,_⟩ := ar.writer_order
    have group := ar.group_order
    apply (writer.owned_output_static symbols handoff receipt u _ (by omega) (.inl (by omega))
      (by rw [gFrame]; omega) (by rw [base]; omega)).trans
    exact ptrs.setup.blocks
  rw [base]
  apply HostScatter.residentRows_of_columns host space fit interval low entry primary same
  · obtain ⟨c,num,lab,alpha,_,ordinal⟩ := fields
    exact ⟨(beforeFrame 7 (by decide) (by decide) (by decide)).trans num,
      (beforeFrame 56 (by decide) (by decide) (by decide)).trans alpha,
      (beforeFrame 6 (by decide) (by decide) (by decide)).trans c,
      (beforeFrame 48 (by decide) (by decide) (by decide)).trans lab,
      (beforeFrame 58 (by decide) (by decide) (by decide)).trans ordinal,
      (original 91 (by decide) (by decide) (by decide)).trans pair⟩
  · exact ⟨by change out (out (il.frame+63)+7) = _; rw [hd,hostHeader],payload,
      (original 93 (by decide) (by decide) (by decide)).trans packetWidth,
      (original 94 (by decide) (by decide) (by decide)).trans selWidth⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeHostRetention
section
/-! # Original geometry and true cell banks at the returned host memory

The data writer appends its real records and publishes their count. The
shared routing, deck installation and arbitrary owned-group return preserve
the earlier geometry and the true directory columns. This transports whole
profile bank regions as well as each scalar word that the host scatter needs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeAllocation

open RoutingISA Packing VPVNP.BurstRAM

/-- Returned physical words on the two public regions of the host pass. -/
structure HostRetention (a : CubeArena.Layout) (frame : ℕ) (initial written returned : ℕ → ℕ) : Prop where
  primary : frame+112 ≤ a.header.header
  lower : ∀ x < a.header.header, x≠frame+13 → x≠frame+46 → returned x=initial x
  tables : ∀ x, a.publicBase ≤ x → x<a.records → returned x=written x

variable {a : CubeArena.Layout} {frame : ℕ} {initial written returned : ℕ → ℕ}
variable (h : HostRetention a frame initial written returned)
include h

/-- The same retention starts at the genuine native directory output when
the immutable lower region is read there. Thus the bundle headers may use
the actual receiving bank written by the directory program. -/
theorem HostRetention.from_written (low : ∀ x<a.header.header, written x=initial x) :
    HostRetention a frame written written returned :=
  ⟨h.primary,fun x hx ne13 ne46 => (h.lower x hx ne13 ne46).trans (low x hx).symm,h.tables⟩

/-- The ten public frame fields of the signed post-ownership suffix. -/
theorem HostRetention.open_frame : ∀ j ∈ ([0,1,7,15,65,66,67,72,87,92] : List ℕ),
    returned (frame+j)=initial (frame+j) := by
  intro j hj
  have base := h.primary
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  apply h.lower <;> omega

/-- Every profile or packed cable word above the complete boot frame and below
the secondary header survives all the native programs. -/
theorem HostRetention.geometry {start : ℕ} (low : frame+112 ≤ start) : ∀ x, start ≤ x → x<a.header.header → returned x=initial x :=
  fun x hx high => h.lower x high (by omega) (by omega)

/-- Every routing-header pointer used at the host pass is still the real geometry pointer. -/
theorem HostRetention.header {origin J : ℕ} (hdr : RoutingOutputs.Header frame origin a.cables a.cells J initial) :
    RoutingOutputs.Header frame origin a.cables a.cells J returned := by
  have keep (j : ℕ) (hj : j<112) (n13 : j≠13) (n46 : j≠46) : returned (frame+j)=initial (frame+j) :=
    h.lower _ ((Nat.add_lt_add_left hj frame).trans_le h.primary) (by omega) (by omega)
  exact ⟨(keep 6 (by decide) (by decide) (by decide)).trans hdr.cables,
    (keep 7 (by decide) (by decide) (by decide)).trans hdr.edges,
    (keep 11 (by decide) (by decide) (by decide)).trans hdr.cells,
    (keep 64 (by decide) (by decide) (by decide)).trans hdr.privatePairs,
    (keep 65 (by decide) (by decide) (by decide)).trans hdr.livePairs,
    (keep 87 (by decide) (by decide) (by decide)).trans hdr.ends⟩

/-- All second words of the native two-word cell directory are still available. -/
theorem HostRetention.banks : ∀ c<a.cells, returned (a.hostDirectory+c*2+1)=written (a.hostDirectory+c*2+1) := by
  intro c hc
  obtain ⟨_,labels,weights,owners,pair,host,_,_⟩ := a.writer_order
  apply h.tables <;> omega

end FiniteEvaluator.CubeAllocation

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator Evaluator

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

/-- Read the earlier geometry and actual native directory image through the
observed transmission and arbitrary return of the owned program. -/
theorem SharedWriters.owned_host_retention (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q) (u : Fin (R+1))
    {controls width : ℕ} {rr rt : Bank w} {initial last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory ar.n width (H u).pub (H u).macros rr initial es rt last)
    (ready : DataReady (H u).pub W.dataInput)
    (records : (DataWriter.layout (readings (H u).pub) (readings W.dataInput)).output=ar.records)
    (source : src u=readings W.sharedInput) (profile : ℕ → ℕ)
    (entry : NativeEntry ar (readings (H u).pub 0) controls decl.1 R profile (readings initial) (readings W.dataInput)) :
    CubeAllocation.HostRetention ar (readings (F.pub u) 0) (readings initial) (readings W.dataInput) (readings (F.output u)) := by
  let frame := readings (H u).pub 0
  have base : readings (F.pub u) 0=frame := congrFun (congrArg readings (handoff.pub u)) 0
  have primary := (handoff.room u).primary
  change frame+112 ≤ ar.header.header at primary
  have keep := writer.owned_data_input_static symbols handoff receipt u W ready records source
  rw [base]
  obtain ⟨header,labels,weights,owners,pair,host,_,_⟩ := ar.writer_order
  refine ⟨primary,fun x lo ne13 ne46 => (keep x (by omega) (.inl (by omega)) ne13 ne46).trans (entry.low x lo),?_⟩
  intro x low high
  exact keep x high (.inr low) (by omega) (by omega)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterOwnedPaddingWidths
section
/-! # Actual occupied-width pointer and full square array after the owned return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA RoutingISA.Evaluator RoutingISA.CubeArena RoutingISA.LocalRow
open private array_word from OAI.Fused.W0060

/-- The original interval directory supplies both the width-array pointer and
all its occupied bin widths in the later returned host memory. -/
theorem owned_widths {ar : CubeArena.Layout} {il : NativeIntervals.Layout} {frame controls R broadcast : ℕ}
    {axis : Fin (ar.n+1)} {before dir initial written mem : ℕ → ℕ}
    (keep : FiniteEvaluator.CubeAllocation.HostRetention ar frame initial written mem)
    (entry : NativeEntry ar frame controls axis R (powerHeaderImage ar broadcast dir) initial written)
    (atFrame : il.frame=frame) (fields : il.Fields before) (image : il.Image before il.count dir)
    (low : ∀ x < ar.publicBase, dir x=initial x) (width : il.widths=ar.widthBase) (ord : il.ordinals=ar.ordinalBase) :
    mem (frame+57)=ar.widthBase ∧ ∀ k < ar.alphabet^2, mem (ar.widthBase+k)=dir (il.widths+k) := by
  have primary := keep.primary
  have header := ar.writer_order.1
  obtain ⟨_,_,_,_,widthLo,ordinalLo,_,powHi,groupHi,teamHi,pairHi,hostHi,recordHi⟩ := ar.group_order
  have widthEnd : ar.widthBase+ar.alphabet^2=ar.ordinalBase := rfl
  have ordEnd : ar.ordinalBase+ar.cables=ar.powerBase := rfl
  obtain ⟨scheduled,res,im⟩ := entry.image
  constructor
  · have ptr := fields.2.2.2.2.1
    rw [atFrame,width] at ptr
    have preserved := image.outside (frame+57) (by rw [width]; omega) (by rw [ord]; omega)
    exact (keep.lower _ (by omega) (by omega) (by omega)).trans ((low _ (by omega)).symm.trans (preserved.trans ptr))
  · intro k hk
    have lo : ar.publicBase ≤ ar.widthBase+k := by omega
    have hi : ar.widthBase+k < ar.powerBase := by omega
    rw [width]
    exact (keep.tables _ lo (by omega)).trans ((scheduled_before ar res im.pairRows
      ⟨rfl,rfl,rfl,rfl,rfl⟩ (by omega)).trans (array_word ar dir broadcast lo hi))

end Cube.Padding

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeOwnedOpen
section
/-! # Opening inputs on a genuine returned host memory

The host reads the initial geometry and the two physical directory columns
through the observed native history. These true words and the actual padded
source embedding suffice for the fixed host program and its concrete output
intervals. Together with the earlier geometry's marked bundle certificate
and signed controls this gives the full four-stage opening precondition.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeAllocation

open BorderVNP.Cube BorderVNP.Crossing Physical NativeIntervals HostAddress
open RoutingISA RoutingISA.Evaluator Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs VPVNP.MotifBase

variable (a : CubeArena.Layout) (frame : ℕ) (mem : ℕ → ℕ) (w : ℕ)
local notation "H" => HostScatter.Layout.fromFrame frame mem

/-- Verified numerical state of the host program and the genuine receiving-cell bounds. -/
structure HostReady : Prop where
  fits : (H).Fits w mem
  pointer : mem (frame+72)=a.hostDirectory
  banks : ∀ c<a.cells, mem (a.hostDirectory+2*c+1)=a.cellBank+c*a.cellStride
  ends : ∀ i < (H).count, ∀ side, (H).Owned mem i side →
    (H).cell mem i side < a.cells ∧ mem ((H).relative+2*i+side.toNat)+(H).width mem i ≤ a.cellStride

variable {D v n d k geometryBits J A origin m : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → Fin a.cells) (aux : N.Site → ℕ)
variable (siteID : N.Site ↪ Fin v) (edgeID : N.Edge ↪ Fin a.cables) (portID : P ↪ Fin n)
variable (F : Fields v a.cables n a.cells d k geometryBits σ) {x : σ → Bool} {old : Fin J → Fin v} {ports : Fin A → Fin n}
variable {il : NativeIntervals.Layout} {previous dir : ℕ → ℕ} {ord : N.CrossingEdge cell ≃ Fin m}
variable {row : Fin m ↪o Fin il.count} {label : Fin a.cells → Label (a.n+1) a.header.d} {hz : a.header.d^(a.n+1)=il.alphabet}
variable (data : HostScatter.ResidentRows (HostScatter.Layout.fromFrame frame mem) il previous dir mem a.n a.header.d a.header.blocks a.b a.h a.K a.s)
variable (rows : PhysicalRows N cell il previous ord row Fin.valEmbedding label (productCode a.n a.header.d il.alphabet hz))
variable (interval : il.Image previous il.count dir)
variable (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
  (crossWidth N cell ∘ ord.symm) u ≤ a.header.blocks*(a.h*a.b))

include data rows interval cap in
/-- On the genuine distributed return, the geometry certificate is used at the
preceding profile's memory. The host-bank words are obtained from the observed
cell writer, and the real routing table's source and ordinal bounds come from
the packed slot embedding of the original crossing edge. -/
theorem host_ready_of_retention {initial written : ℕ → ℕ} (keep : HostRetention a frame initial written mem)
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^geometryBits)
    (supplyRoom : ∀ c, suppliedSize N cell c ≤ a.cellStride) {geometry : ℕ → ℕ}
    (header : Header frame origin a.cables a.cells J initial) (image : Image F old ports x origin geometry)
    (previousGeo : ∀ z, origin ≤ z → z < origin+5*a.cables → initial z=geometry z)
    (start : frame+112 ≤ origin) (before : origin+5*a.cables ≤ a.header.header)
    (words : HostWords a frame mem) (packet : (H).packets=a.header.packetBase) (single : (H).singles=a.singleBank)
    (radix : 0<a.header.d) (width : 0<a.h*a.b) (room : a.stop < 2^w)
    {controls teams : ℕ} (axis : Fin (a.n+1)) {profile : ℕ → ℕ}
    (entry : NativeEntry a frame controls axis teams profile initial written) : HostReady a frame mem w := by
  obtain ⟨scheduled,_,directory⟩ := entry.image
  have readGeo (z : ℕ) (lo : origin ≤ z) (hi : z < origin+5*a.cables) : mem z=geometry z :=
    (keep.geometry start z lo (hi.trans_le before)).trans (previousGeo z lo hi)
  have hdr := keep.header header
  have ends := host_ends_geometry a frame mem N cell aux siteID edgeID portID F rep codes fieldRoom supplyRoom hdr image readGeo
  have fit := host_fits_of_publication a frame mem N cell aux siteID edgeID portID F data rows interval cap rep codes
    fieldRoom supplyRoom hdr image readGeo before words packet single radix width room axis directory keep.banks
  exact ⟨fit,words.cells,fun c hc => by rw [Nat.mul_comm 2 c,keep.banks c hc]; exact (directory.hostRows c hc).2,ends⟩

end FiniteEvaluator.CubeAllocation

namespace RoutingISA.SignedTaskArena

open Packing BottomReports BorderVNP.Cube FiniteEvaluator

variable (t : Layout) {team frame offsets control live ports bundles b w : ℕ}
variable (owner : Fin bundles → Fin t.cube.cells) (header : Fin bundles → BottomReports.BundleHeader)
local notation "H" => t.openInputs team frame offsets control live ports bundles b owner header

/-- The host's actual readback and the signed profile's input fields yield the
two complete preconditions for both directions of the physical opening suffix. -/
theorem Layout.owned_open_ready {initial written mem : ℕ → ℕ}
    (keep : CubeAllocation.HostRetention t.cube frame initial written mem)
    (host : CubeAllocation.HostReady t.cube frame mem w)
    (fields : t.OpenFields team frame offsets control live ports bundles initial)
    (controls : ∀ i : Fin 37, initial (control+i.val)=t.controls i.val)
    (room : t.OpenRoom frame offsets control live ports bundles (2^b) w)
    (bank : t.p.bundleInverse=t.p.bundlePayload+2^b)
    (sort : BundleSort.SectionSpec room.markers owner header initial t.p.bundlePayload)
    (first : frame+112 ≤ control) (payload : control ≤ t.p.bundlePayload)
    (padding : Padding.HeaderFits w frame mem) (padFit : (Padding.Layout.fromFrame frame mem).Fits w mem) :
    OpenSuffix.Ready (H) frame mem w ∧ OpenSuffix.Placement (H) t.cube t.before frame mem := by
  have dest := CubeAllocation.host_dest t.cube frame mem host.pointer host.banks host.ends
  exact ⟨t.ready_of_resident owner header fields controls room bank sort keep.open_frame (keep.geometry first)
    payload padding padFit host.fits (fun i hi side own => (dest i hi side own).1),
    host.pointer,host.banks,host.ends,rfl,rfl,rfl,rfl⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPublishedHostCables
section
/-! # The host's cable rows after the actual placement, publication, and owned pass -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open RoutingISA VPVNP.BurstRAM Crossing

variable {dir : Directory.Layout} {frame origin cables cells base gap w : ℕ}
    {profile placed : Memory w} (pp lp : ℕ → ℕ × ℕ)

local notation3 (prettyPrint := false) "pr" => privateLayout frame origin cables cells dir.entries dir.description gap
local notation3 (prettyPrint := false) "pubMem" => readings (Directory.ISA.publish placed frame base (dir.directory pp lp))

/-- The cable triples and endpoint pointers precede every private-placement write,
and follow the actual sparse demand directory. -/
theorem published_cable_words (place : (pr).Image (readings profile) dir.entries (readings placed))
    (first : frame+112 ≤ base) (reserve : base+7*dir.candidates ≤ origin) :
    ∀ a, origin ≤ a → a < origin+5*cables → pubMem a=readings profile a := by
  intro a lo hi
  have plen := Nat.mul_le_mul_left 7 (dir.directory_length_le pp lp)
  have p := place.outside a (fun j hj => by dsimp only [privateLayout,bases]; omega)
    (.inl (by dsimp only [privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied]; omega))
  exact (congrArg Fin.val (CableTriples.published_outside placed frame base (dir.directory pp lp) a
    (by omega) (.inr (by omega)))).trans p

/-- Publication rewrites one header entry. All six routing header fields of the
actual emitted geometry survive both private placement and directory publication. -/
theorem published_routing_header (place : (pr).Image (readings profile) dir.entries (readings placed))
    (hdr : Header frame origin cables cells dir.entries (readings profile))
    (first : frame+112 ≤ base) (reserve : base+7*dir.candidates ≤ origin) :
    Header frame origin cables cells dir.entries pubMem := by
  have keep (i : ℕ) (lt : i<112) (ne : i≠9) : pubMem (frame+i)=readings profile (frame+i) := by
    have p := place.outside (frame+i) (fun j hj => by dsimp only [privateLayout,bases]; omega)
      (.inl (by dsimp only [privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied]; omega))
    exact (congrArg Fin.val (CableTriples.published_outside placed frame base (dir.directory pp lp) (frame+i)
      (by omega) (.inl (by omega)))).trans p
  exact ⟨(keep 6 (by decide) (by decide)).trans hdr.cables,
    (keep 7 (by decide) (by decide)).trans hdr.edges,
    (keep 11 (by decide) (by decide)).trans hdr.cells,
    (keep 64 (by decide) (by decide)).trans hdr.privatePairs,
    (keep 65 (by decide) (by decide)).trans hdr.livePairs,
    (keep 87 (by decide) (by decide)).trans hdr.ends⟩

end Packing.RoutingOutputs

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical
open Packing.RoutingOutputs BorderVNP.Cube RoutingISA ParseBatchSort VPVNP.BurstRAM FiniteEvaluator
open scoped Classical

variable {D sz n d k b w frame origin base gap : ℕ} {P σ : Type*} [Fintype P] [Fintype σ]
    {bits : P → ℕ} {ar : CubeArena.Layout} {dir : Directory.Layout}
    (N : Network D P bits) (cell : N.Site → Fin ar.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin sz) (edgeID : N.Edge ↪ Fin ar.cables) (portID : P ↪ Fin n)
    (F : Fields sz ar.cables n ar.cells d k b σ) {x : σ → Bool} {A : ℕ}
    {old : Fin dir.entries → Fin sz} {ports : Fin A → Fin n}
    {profile placed : Memory w} {written out : ℕ → ℕ}
local notation3 (prettyPrint := false) "pr" => privateLayout frame origin ar.cables ar.cells dir.entries dir.description gap

/-- The two cable passes at the owned return see the true cable and endpoint addresses
from the emitted geometry, including vacant ordinals and zero-width edges. -/
theorem CableRows.ofPublished (rep : Represents N cell aux siteID edgeID portID F x)
    (ids : ∀ c,(F.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (img : Image F old ports x origin (readings profile))
    (pp lp : ℕ → ℕ × ℕ)
    (place : (pr).Image (readings profile) dir.entries (readings placed))
    (hdr : Header frame origin ar.cables ar.cells dir.entries (readings profile))
    (first : frame+112 ≤ base) (reserve : base+7*dir.candidates ≤ origin)
    (endGeo : origin+5*ar.cables ≤ ar.header.header)
    (retention : CubeAllocation.HostRetention ar frame
      (readings (Directory.ISA.publish placed frame base (dir.directory pp lp))) written out) :
    CableRows N cell edgeID portID (HostScatter.Layout.fromFrame frame out) out := by
  have pointers := retention.header (published_routing_header pp lp place hdr first reserve)
  apply CableRows.ofImage N cell edgeID portID _ _ aux siteID F rep ids fieldRoom img
    pointers.cables pointers.ends pointers.edges
  intro a lo hi
  exact (retention.geometry (by omega) a lo (hi.trans_le endGeo)).trans
    (published_cable_words pp lp place first reserve a lo hi)

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorOwnedReportSeed
section
/-! # The finite report seed on the actual opening image

The host writes inside the receiving-cell banks. The bundle writer and the
cell-control writer place their tables above the banks, and the latter stores
the owned count in frame word 90. This identifies the report setup words,
the receiving-team and bank columns, and the earlier canonical input widths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open Packing FiniteEvaluator BorderVNP.Cube VPVNP.BurstRAM

variable (t : Layout) {team frame offsets control live ports bundles b w : ℕ}
variable (owner : Fin bundles → Fin t.cube.cells) (header : Fin bundles → BottomReports.BundleHeader)
local notation "H" => t.openInputs team frame offsets control live ports bundles b owner header

/-- Physical layout of the finite report preparation on the signed arena. -/
noncomputable def Layout.allocatedReports (frame control : ℕ) : Reports.Layout :=
  Reports.allocatedLayout t.before frame control t.p.report.gadgets t.p.report.countWidth

variable {m : ℕ → ℕ}
variable (place : OpenSuffix.Placement (t.openInputs team frame offsets control live ports bundles b owner header)
  t.cube t.before frame m)
include place

/-- The host's true destinations and both compact bundle tables leave every
word below the cell banks intact at the input of the control writer. -/
theorem Layout.open_bundle_low (a : ℕ) (low : a<t.cube.cellBank) :
    (H).bundleImage frame m a=m a := by
  have dest := CubeAllocation.host_dest t.cube frame m place.pointer place.bank place.ends
  have clear := OpenSuffix.afterDeck_of_allocation (H) t.before t.open_table_order.2.2
    place.ranges place.bundles place.four place.six
  apply ((H).bundles.image_outside _ _ _ _ (.inl (low.trans_le clear.ranges))
    (.inl (low.trans_le clear.bundles))).trans
  exact HostScatter.Layout.prefix_outside _ _ _ _ (fun i hi side own => .inl (low.trans_le (dest i hi side own).1))

/-- The complete opening additionally writes the populated count in frame word
90. Every other address below the cell banks still has its original word. -/
theorem Layout.open_image_low (a : ℕ) (low : a<t.cube.cellBank) (count : a≠frame+90) :
    (H).image frame m a=m a := by
  have clear := OpenSuffix.afterDeck_of_allocation (H) t.before t.open_table_order.2.2
    place.ranges place.bundles place.four place.six
  have four := low.trans_le clear.four
  have six := low.trans_le clear.six
  have ne : a≠(H).control.frame+90 := count
  have outside : ¬(H).control.outputs a :=
    fun h => h.elim (fun v => four.not_ge v.1) (fun v => v.elim (fun z => six.not_ge z.1) ne)
  rw [OpenSuffix.Inputs.image,CellControlRows.Layout.published,Function.update_of_ne ne,
    CellControlRows.image_outside _ _ le_rfl outside]
  exact t.open_bundle_low owner header place a low

variable (room : t.OpenRoom frame offsets control live ports bundles (2^b) w)
include room

/-- All seven setup words for the finite preparer come from the actual control
vector and the freshly published count of the preceding owned-cell scan. -/
theorem Layout.allocatedReport_seed (ready : OpenSuffix.Ready (H) frame m w)
    (controls : ∀ i : Fin 37, m (control+i.val)=t.controls i.val) (first : frame+112 ≤ control) :
    (t.allocatedReports frame control).Seed ((H).control.before ((H).bundleImage frame m) (H).control.cells)
      ((H).image frame m) := by
  have hctl := room.controlEnd.trans t.open_table_order.1
  have atControl (i : Fin 37) : (H).image frame m (control+i.val)=t.controls i.val :=
    (t.open_image_low owner header place _ (by have := i.isLt; omega) (by omega)).trans (controls i)
  have kept (a : ℕ) (low : a<t.cube.cellBank) (ne : a≠frame+90) :
      (H).image frame m a=(H).bundleImage frame m a :=
    (t.open_image_low owner header place a low ne).trans (t.open_bundle_low owner header place a low).symm
  have fw : (H).bundleImage frame m (frame+92)=control := ready.fields.frame.2.2.2.2.2.2.2
  refine ⟨(kept (frame+92) (by omega) (by omega)).trans fw,?_,atControl 17,atControl 27,atControl 22,atControl 14,atControl 7⟩
  exact Function.update_self _ _ _

/-- The signed arena's finite seed at the exact output of any native execution
of all four opening stages. -/
theorem Layout.report_seed_after_return {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s z : Bank w} {input output : Memory w} {events : List (TeamRAM.Event w)}
    (base : (pub 0).val=frame) (initial : readings input=m)
    (ready : OpenSuffix.Ready (H) frame m w)
    (controls : ∀ i : Fin 37, m (control+i.val)=t.controls i.val) (first : frame+112 ≤ control)
    (run : Runs pub mac OpenSuffix.code s input events z output) :
    (t.allocatedReports frame control).Seed ((H).control.before ((H).bundleImage frame m) (H).control.cells)
      (readings output) := by
  have native : OpenSuffix.Ready (H) (pub 0).val (readings input) w := by rwa [base,initial]
  have image : readings output=(H).image (pub 0).val (readings input) := ((OpenSuffix.run (H) native).sound run).2
  rw [image,base,initial]
  exact t.allocatedReport_seed owner header place room ready controls first

/-- A genuine native directory entry supplies the owner and bank address of each
physical cell. The canonical width comes from the earlier routing geometry,
preserved through both native writers and the first three opening stages. -/
theorem Layout.open_report_sources {input original written : ℕ → ℕ} {R : ℕ}
    (axis : Fin (t.cube.n+1))
    (entry : Evaluator.NativeEntry t.cube frame control axis R input original written)
    (keep : CubeAllocation.HostRetention t.cube frame original written m)
    (widthEnd : offsets+2*t.cube.cables+t.cube.cells ≤ t.cube.header.header)
    (c : ℕ) (hc : c<t.cube.cells) :
    (H).bundleImage frame m (t.cube.hostDirectory+2*c)=(t.cube.receivingOwner frame axis R input c).val ∧
    (H).bundleImage frame m (t.cube.hostDirectory+2*c+1)=t.cube.cellBank+c*t.cube.cellStride ∧
    (H).bundleImage frame m (offsets+2*t.cube.cables+c)=original (offsets+2*t.cube.cables+c) := by
  have high := t.open_table_order.2.1
  have lower := room.offsetsLow
  have upper := room.offsetsEnd
  obtain ⟨_,labels,weights,owners,pair,host,_,_⟩ := t.cube.writer_order
  obtain ⟨_,_,dir⟩ := entry.image
  have own := (dir.hostRows c hc).1
  rw [Nat.mul_comm c 2] at own
  refine ⟨(t.open_bundle_low owner header place _ (by omega)).trans ((keep.tables _ (by omega) (by omega)).trans own),
    (t.open_bundle_low owner header place _ (by omega)).trans (place.bank c hc),?_⟩
  exact (t.open_bundle_low owner header place _ (by omega)).trans (keep.geometry lower _ (by omega) (by omega))

omit place room

/-- The physical routing allocator places the whole canonical-width column
before the signed control vector. This supplies the header bound for every
owned cell's canonical-width readback. -/
theorem Layout.OpenRoom.routing_width_end {t : Layout} {frame origin control live ports bundles width w : ℕ}
    (room : t.OpenRoom frame (RoutingOutputs.bases origin t.cube.cables t.cube.cells bundles).ends control
      live ports bundles width w)
    (address : control=RoutingOutputs.controlsBase origin t.cube.cables t.cube.cells bundles ports) :
    (RoutingOutputs.bases origin t.cube.cables t.cube.cells bundles).ends+2*t.cube.cables+t.cube.cells ≤
      t.cube.header.header := by
  have hi := room.controlEnd
  rw [address] at hi
  dsimp only [RoutingOutputs.bases,RoutingOutputs.controlsBase] at hi ⊢
  omega

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorRetainedClockGeometry
section
/-! # The public geometry counts used by the finite post-routing clock -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open FiniteEvaluator Packing BorderVNP.Cube VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator ScheduleClock
open private host_order from OAI.Fused.W0047

variable (a : Layout) {team frame offsets control live ports bundles b : ℕ}
    (owner : Fin bundles → Fin a.cube.cells) (hdr : Fin bundles → BottomReports.BundleHeader)
local notation "H" => a.openInputs team frame offsets control live ports bundles b owner hdr

/-- The published label chooser and later host scan use precisely the same
cable count. The three remaining opening-loop lengths fit in the physical
word array of the retained emitter, including its private controls and tail. -/
theorem Layout.retained_open_counts {initial written ready : ℕ → ℕ}
    (keep : CubeAllocation.HostRetention a.cube frame initial written ready)
    (liveCount controls packetWords : ℕ) :
    let out := a.cube.cables*3+(RoutingOutputs.count a.cube.cables a.cube.cells bundles liveCount+
      ((a.cube.cells+(bundles+a.cube.cells))+(controls+packetWords)))
    (HostScatter.Layout.fromFrame frame ready).count=(LabelIndex.layout frame initial).cableCount ∧
      (H).bundles.cells ≤ out ∧ (H).bundles.bundles ≤ out ∧ (H).control.cells ≤ out ∧ packetWords ≤ out := by
  intro out
  have base := keep.primary
  refine ⟨keep.lower (frame+7) (by omega) (by omega) (by omega),?_⟩
  change a.cube.cells ≤ out ∧ bundles ≤ out ∧ a.cube.cells ≤ out ∧ packetWords ≤ out
  dsimp only [out]
  omega

/-- The physical task columns lie in the same public power-of-two buffer as
the actual packet geometry template, including the degenerate empty grid. -/
theorem Layout.retained_cell_fit {E I Orig : Type} {s : ℕ}
    (T : CellPacketGeometry.LiveWords.Template E I Orig s a.cube.cells) (team frame offsets control : ℕ) :
    (a.tasks team frame offsets control).cells ≤ 2^T.publicDepth := by
  change a.cube.cells ≤ 2^T.publicDepth
  exact (Nat.le_add_right a.cube.cells T.atoms.length).trans ((Nat.le_add_right _ _).trans T.sort_rooms.1)

variable {w : ℕ} {s : Bank w} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {entry : Memory w}
    {initial written : ℕ → ℕ} (base : (pub 0).val=frame)
    (keep : CubeAllocation.HostRetention a.cube frame initial written (readings entry))
    (valid : OpenSuffix.Ready (a.openInputs team frame offsets control live ports bundles b owner hdr) frame (readings entry) w)
    (place : OpenSuffix.Placement (a.openInputs team frame offsets control live ports bundles b owner hdr)
      a.cube a.before frame (readings entry))
    (opened : Returns OpenSuffix.code pub mac s entry)
    {banks : CellBanks.Layout} {scalars digits : ℕ} {source : ℕ → ℕ}
    (directory : Reports.Directory pub opened.val.2.2 a.before banks
      (a.controlRows team frame offsets control live ports) source scalars digits)
    (bankAt : banks.bankStart=a.cube.cellBank)
    (reported : Returns prepareReports pub mac opened.val.2.1 opened.val.2.2)
    (fr : FragmentDirectoryInput pub reported.val.2.2)

include base keep valid place directory bankAt in
/-- On every actual open and scalar-report return, the three sparse input scans
use exactly the earlier charged public chooser counts, including holes in the
cable table and only populated delivery rows. The report matrix can be arbitrary. -/
theorem Layout.retained_fragment_counts :
    fr.layout.host.count=(LabelIndex.layout frame initial).cableCount ∧
      fr.layout.count=(LabelIndex.layout frame initial).deliveryCount ∧
      fr.layout.cells=(LabelIndex.layout frame initial).cells := by
  have atFrame : OpenSuffix.Ready (H) (pub 0).val (readings entry) w := by
    simpa only [base] using valid
  have read : readings opened.val.2.2=(H).image (pub 0).val (readings entry) :=
    ((OpenSuffix.run (H) atFrame).sound opened.property).2
  have image : readings opened.val.2.2=(H).image frame (readings entry) :=
    read.trans (congrArg (fun z => (H).image z (readings entry)) base)
  have preserves (j : ℕ) (old : j<112) (h13 : j ≠ 13) (h46 : j ≠ 46) (h90 : j ≠ 90) :
      readings reported.val.2.2 (frame+j)=initial (frame+j) := by
    have rb := keep.primary
    have low : frame+j<a.cube.cellBank := (show frame+j < a.cube.header.header by omega).trans_le (host_order a.cube).1
    exact (directory.low reported _ (bankAt.symm ▸ low)).trans ((congrFun image _).trans
      ((a.open_image_low owner hdr place _ low (by omega)).trans (keep.lower _ (by omega) (by omega) (by omega))))
  rw [fr.loaded]
  change readings reported.val.2.2 ((pub 0).val+7)=initial (frame+7) ∧
    readings reported.val.2.2 ((pub 0).val+9)=initial (frame+9) ∧
    readings reported.val.2.2 ((pub 0).val+11)=initial (frame+11)
  rw [base]
  exact ⟨preserves 7 (by decide) (by decide) (by decide) (by decide),
    preserves 9 (by decide) (by decide) (by decide) (by decide),
    preserves 11 (by decide) (by decide) (by decide) (by decide)⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorOpenBoxDelivery
section
/-! # Retained opaque finite boxes across all four genuine opening passes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeAllocation

open BorderVNP.Cube RoutingISA Packing Crossing

variable (a : CubeArena.Layout) (frame : ℕ) (mem : ℕ → ℕ)
local notation "H" => HostScatter.Layout.fromFrame frame mem

/-- An opaque word above its cell's supplied prefix is outside the true host
scatter destination on either endpoint and on every other cell. Empty cable
rows require no address assumption. -/
theorem host_avoids_private (supply : Fin a.cells → ℕ) (room : ∀ c, supply c≤a.cellStride)
    (pointer : mem (frame+72)=a.hostDirectory)
    (banks : ∀ c<a.cells, mem (a.hostDirectory+2*c+1)=a.cellBank+c*a.cellStride)
    (ends : ∀ i<(H).count, ∀ side, (H).width mem i ≠ 0 → ∃ c : Fin a.cells,
      (H).cell mem i side=c.val ∧ mem ((H).relative+2*i+side.toNat)+(H).width mem i ≤ supply c)
    (c : Fin a.cells) (k : ℕ) (after : supply c ≤ k) (inside : k < a.cellStride) :
    ∀ i<(H).count, ∀ side, (H).Owned mem i side →
      a.cellBank+c.val*a.cellStride+k < (H).dest mem i side ∨
        (H).dest mem i side+(H).width mem i ≤ a.cellBank+c.val*a.cellStride+k := by
  intro i hi side _
  by_cases zero : (H).width mem i=0
  · rw [zero,Nat.add_zero]
    omega
  obtain ⟨other,codes,bound⟩ := ends i hi side zero
  have dest : (H).dest mem i side = a.cellBank+other.val*a.cellStride+mem ((H).relative+2*i+side.toNat) := by
    change mem (mem (frame+72)+2*(H).cell mem i side+1)+_ = _
    rw [pointer,codes,banks _ other.isLt]
  rw [dest]
  rcases lt_trichotomy other.val c.val with before|same|later
  · have edge := (Nat.mul_le_mul_right a.cellStride (Nat.succ_le_of_lt before))
    rw [Nat.succ_mul] at edge
    have fits := bound.trans (room other)
    omega
  · obtain rfl := Fin.ext same
    omega
  · have edge := (Nat.mul_le_mul_right a.cellStride (Nat.succ_le_of_lt later))
    rw [Nat.succ_mul] at edge
    omega

end FiniteEvaluator.CubeAllocation

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM RoutingISA.Evaluator FiniteEvaluator Packing Crossing
open CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs BorderVNP.Cube
open CellSparse.Packet.Source (Delivered)
open private host_order from OAI.Fused.W0047

variable (a : Layout) {team frame offsets control live portCount bundles b bits : ℕ}
    (owner : Fin bundles → Fin a.cube.cells) (header : Fin bundles → BottomReports.BundleHeader)
    {D s m n d k J A origin : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {width : P → ℕ}
    (N : Network D P width) (cell : N.Site → Fin a.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : Fields s m n a.cube.cells d k bits σ) {x : σ → Bool} {original : Fin J → Fin s} {ports : Fin A → Fin n}
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^bits)
    (space : ∀ c, suppliedSize N cell c ≤ a.cube.cellStride)
local notation "H" => a.openInputs team frame offsets control live portCount bundles b owner header

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {entry : Memory w}
    {geo : ℕ → ℕ} (atFrame : (pub 0).val=frame)
    (old : Header frame origin m a.cube.cells J (readings entry)) (image : Image F original ports x origin geo)
    (retained : ∀ z, origin ≤ z → z<origin+5*m → readings entry z=geo z)
    (first : frame+112 ≤ a.cube.header.header)
    (ready : OpenSuffix.Ready (a.openInputs team frame offsets control live portCount bundles b owner header)
      frame (readings entry) w)
    (placed : OpenSuffix.Placement (a.openInputs team frame offsets control live portCount bundles b owner header)
      a.cube a.before frame (readings entry))
    (opened : Returns OpenSuffix.code pub mac reg entry)

include rep codes fit space old image retained atFrame first ready placed in
/-- Every meaningful bit of an actually delivered opaque original remains at
its emitted absolute address on the successful open return, even within a bank
whose other slots receive both endpoints of nonempty crossing cables. -/
theorem Layout.opened_delivered {description : ℕ} (c : Fin a.cube.cells) (start length : ℕ)
    (fs : List CellSparse.Factor) (beyond : suppliedSize N cell c ≤ start)
    (small : start+description ≤ a.cube.cellStride)
    (received : Delivered (description:=description) (readings entry) (a.cube.cellBank+c.val*a.cube.cellStride+start) length fs) :
    Delivered (description:=description) (readings opened.val.2.2) (a.cube.cellBank+c.val*a.cube.cellStride+start) length fs := by
  have past : a.cube.stop ≤ a.before.start := by
    apply le_trans _ a.constants_le_before
    unfold CubeConstants.arenaEnd CubeConstants.idBase
    omega
  have deck := OpenSuffix.afterDeck_of_allocation (H) a.before past
    placed.ranges placed.bundles placed.four placed.six
  have atBase : OpenSuffix.Ready (H) (pub 0).val (readings entry) w := by simpa only [atFrame] using ready
  have output : readings opened.val.2.2=(H).image (pub 0).val (readings entry) :=
    ((OpenSuffix.run (H) atBase).sound opened.property).2
  rw [atFrame] at output
  have ends := CubeAllocation.host_ends_supplied a.cube frame (readings entry) N cell aux siteID edgeID portID F
    rep codes fit old image retained
  intro j used
  let addr := a.cube.cellBank+c.val*a.cube.cellStride+(start+j.val)
  have smaller : start+j.val<a.cube.cellStride := by have := j.isLt; omega
  have below : addr<a.cube.stop := by
    have bound := Nat.mul_le_mul_right a.cube.cellStride c.isLt
    rw [Nat.succ_mul] at bound
    change a.cube.cellBank+c.val*a.cube.cellStride+(start+j.val)<a.cube.cellBank+a.cube.cells*a.cube.cellStride
    omega
  have bankLow : frame+112 ≤ a.cube.cellBank := first.trans (host_order a.cube).1
  have clear := OpenSuffix.image_outside (H) frame (readings entry) addr
    (CubeAllocation.host_avoids_private a.cube frame (readings entry) (fun c => suppliedSize N cell c) space
      placed.pointer placed.bank ends c (start+j.val) (beyond.trans (Nat.le_add_right ..)) smaller)
    (.inl (below.trans_le deck.ranges)) (.inl (below.trans_le deck.bundles)) (by
      have four := deck.four
      have six := deck.six
      have base : (H).control.frame=frame := rfl
      simp only [CellControlRows.Layout.outputs,base]
      dsimp only [addr] at *
      omega)
  have preserved := (congrFun output addr).trans clear
  change readings opened.val.2.2 (a.cube.cellBank+c.val*a.cube.cellStride+start+j.val)=_
  rw [Nat.add_assoc _ start j.val]
  exact preserved.trans (by simpa only [addr,Nat.add_assoc] using received j used)


include atFrame ready placed in
/-- All unchanged public packet words between the primary frame and the cube
header survive the owned traversal and all four opening passes. This single
range includes public box descriptors, serialized records and the original
pointer directory wherever their native output extent lies in it. -/
theorem Layout.opened_public_word {initial written : ℕ → ℕ}
    (keep : CubeAllocation.HostRetention a.cube frame initial written (readings entry))
    (addr : ℕ) (lo : frame+112 ≤ addr) (hi : addr<a.cube.header.header) :
    readings opened.val.2.2 addr = initial addr := by
  have atBase : OpenSuffix.Ready (H) (pub 0).val (readings entry) w := by simpa only [atFrame] using ready
  have got := congrFun ((OpenSuffix.run (H) atBase).sound opened.property).2 addr
  change readings opened.val.2.2 addr=(H).image (pub 0).val (readings entry) addr at got
  rw [atFrame] at got
  exact got.trans ((a.open_image_low owner header placed addr (hi.trans_le (host_order a.cube).1) (by omega)).trans
    (keep.lower addr hi (by omega) (by omega)))

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOwnedWriterCellWord
section
/-! # The descriptor writer and the later owned interpreter read the same host cell word -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator Evaluator

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

open Crossing Packing.RoutingOutputs BorderVNP.Cube.NativeIntervals Cube.HostScatter
open Diagonal.ExternalSew.Fragments
open scoped Classical

/-- Every bank owner read while emitting the seven-word directory is the corresponding
number at the later owned return. The sender and receiver use their actual frame
arguments, including the physical pointer in word 72. -/
theorem SharedWriters.data_owner_after_owned (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q) (u : Fin (R+1))
    {width : ℕ} {r s : Bank w} {m last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory ar.n width (H u).pub (H u).macros r m es s last)
    (ready : DataReady (H u).pub W.dataInput)
    (records : (DataWriter.layout (readings (H u).pub) (readings W.dataInput)).output=ar.records)
    (source : src u=readings W.sharedInput)
    (pointer : (hostLayout F.pub F.output u).cells=ar.hostDirectory) (c : Fin ar.cells) :
    readings W.dataInput ((DataWriter.layout (readings (H u).pub) (readings W.dataInput)).owners+2*c.val)=
      readings (F.output u) ((hostLayout F.pub F.output u).cells+2*c.val) := by
  let frame := readings (H u).pub 0
  have hframe : readings (F.pub u) 0=frame := congrFun (congrArg readings (handoff.pub u)) 0
  have low := (handoff.room u).primary
  change frame+112≤ar.header.header at low
  obtain ⟨hw,labels,weights,ownersBefore,pairs,banks,_,_⟩ := ar.writer_order
  have keep := writer.owned_data_input_static symbols handoff receipt u W ready records source
  have at72 := keep (frame+72) (by omega) (.inl (by omega)) (by change frame+72≠frame+13; omega)
    (by change frame+72≠frame+46; omega)
  have host : readings (F.output u) (frame+72)=ar.hostDirectory := by
    rw [← hframe]; exact pointer
  have origin : (DataWriter.layout (readings (H u).pub) (readings W.dataInput)).owners=ar.hostDirectory :=
    at72.symm.trans host
  rw [origin,pointer]
  have bound := c.isLt
  exact (keep _ (by omega) (.inr (by omega)) (by change _≠frame+13; omega)
    (by change _≠frame+46; omega)).symm

end TeamContraction

end BorderVNP
end Computability
end OAI
end
