-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0062
import OAI.Fused.W0081
import OAI.Fused.W0006
import OAI.Fused.W0048
import OAI.Fused.W0082
import OAI.Fused.W0015
import OAI.Fused.W0060
import OAI.Fused.W0054
import OAI.Fused.W0018a
import OAI.Fused.W0063
import OAI.Fused.W0037

-- SOURCE OAI.Computability.BorderVNP.CubeScatterReturnedPadding
section
/-! # Real occupied widths, owner and packet addresses at the distributed padding guard -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA VPVNP.BurstRAM

/-- The allocated scalar cache, real checked owner and width tables and all
numerical startup conditions of this native guard. -/
structure Returned (ar : CubeArena.Layout) {R : ℕ} (axis : Fin (ar.n+1)) (group : Fin ar.header.d → Fin (R+1))
    (u : Fin (R+1)) (frame w : ℕ) (mem used : ℕ → ℕ) : Prop where
  layout : Layout.fromFrame frame mem = (arenaPointers ar).layout frame u.val ar.header.packetBase axis
    ar.header.d ar.header.blocks ar.b ar.h ar.K ar.s
  header : HeaderFits w frame mem
  tail : TailHeader axis group Fin.valEmbedding u (Layout.fromFrame frame mem) mem used ar.header.blocks ar.b ar.h ar.K ar.s
  fits : (Layout.fromFrame frame mem).Fits w mem

end Cube.Padding

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator Evaluator
open BorderVNP.Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open NativeIntervals HostAddress VPVNP.MotifBase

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

variable {dim m : ℕ} {P : Type*} {bits : P → ℕ}
variable (N : Network dim P bits) (cell : N.Site → Fin ar.cells)
variable (il : NativeIntervals.Layout) (previous dir : ℕ → ℕ) {ord : N.CrossingEdge cell ≃ Fin m}
variable {row : Fin m ↪o Fin il.count} {label : Fin ar.cells → Label (ar.n+1) ar.header.d} {hz : ar.header.d^(ar.n+1)=il.alphabet}
variable (rows : PhysicalRows N cell il previous ord row Fin.valEmbedding label (productCode ar.n ar.header.d il.alphabet hz))
variable (interval : il.Image previous il.count dir)
variable (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
  (crossWidth N cell ∘ ord.symm) u ≤ ar.header.blocks*(ar.h*ar.b))

include rows interval cap in
/-- The earlier native interval and pair producers, true boot pointers, actual
data writer and arbitrary owned traversal supply every operand and bound at
the padding instruction's true entry. -/
theorem SharedWriters.returned_padding (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q) (u : Fin (R+1))
    {controls broadcast width : ℕ} {rr rt : Bank w} {initial last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory ar.n width (H u).pub (H u).macros rr initial es rt last)
    (ready : DataReady (H u).pub W.dataInput)
    (records : (DataWriter.layout (readings (H u).pub) (readings W.dataInput)).output=ar.records)
    (source : src u=readings W.sharedInput)
    (fit : il.Fits w previous) (fields : il.Fields previous) (atFrame : il.frame=readings (H u).pub 0)
    (space : HostScatter.CableColumns ar il.frame il previous) (widths : il.widths=ar.widthBase)
    (low : ∀ z<ar.publicBase, dir z=readings initial z)
    (entry : NativeEntry ar il.frame controls decl.1 R (LocalRow.powerHeaderImage ar broadcast dir) (readings initial) (readings W.dataInput))
    (fixed : CubeAllocation.HostPointers ar il.frame (readings initial)) :
    Padding.Returned ar decl.1 group u (readings (F.pub u) 0) w (readings (F.output u)) (fun k => dir (il.widths+k)) := by
  let frame := readings (F.pub u) 0
  let mem := readings (F.output u)
  have base : frame=il.frame := (congrFun (congrArg readings (handoff.pub u)) 0).trans atFrame.symm
  have entry' := atFrame ▸ entry
  have keep := writer.owned_host_retention symbols handoff receipt u W ready records source _ entry'
  have input : CubeAllocation.HostPointers ar g.frame (src u) := by
    rw [source,handoff.frame u]
    exact (show CubeAllocation.HostPointers ar (readings (H u).pub 0) (readings initial) from atFrame ▸ fixed).after_data
      W entry' ready records (handoff.room u).primary
  have widthRead := Padding.owned_widths keep (base ▸ entry) base.symm fields interval low widths space.ordinals
  obtain ⟨layout,header,ownersWord⟩ := writer.owned_padding_frame symbols handoff receipt u input widthRead.1
  obtain ⟨host,_,_,_⟩ := writer.owned_host_words symbols handoff receipt u input
  have data := writer.owned_host_columns symbols handoff receipt u W ready records source il previous dir interval fit fields
    atFrame space widths low entry (fixed 91 (by decide) _ rfl) (fixed 93 (by decide) _ rfl) (fixed 94 (by decide) _ rfl)
  have triples := data.triples
  rw [host.pairs] at triples
  have room := handoff.room u
  let l := (Padding.arenaPointers ar).layout frame u.val ar.header.packetBase decl.1 ar.header.d ar.header.blocks ar.b ar.h ar.K ar.s
  have tail : Padding.TailHeader decl.1 group Fin.valEmbedding u l mem (fun k => dir (il.widths+k))
      ar.header.blocks ar.b ar.h ar.K ar.s := by
    refine ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,rfl,ownersWord,?_,triples⟩
    intro k hk
    exact widthRead.2 k (by simpa only [l,Padding.Pointers.layout,Padding.Layout.count,pow_two,CubeArena.Layout.alphabet] using hk)
  have bounds := Padding.physicalRoom_of_arena ar frame u.val decl.1 room.alphabet room.stopFit
  have all := tail.fits_of_room room.alphabet bounds (Padding.occupied_le rows interval cap)
  exact ⟨layout,header,layout ▸ tail,layout ▸ all⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterReturnedPaddingFamily
section
/-! # Common native padding widths and the observed physical endpoint banks -/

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

open BorderVNP.Crossing NativeIntervals HostAddress VPVNP.MotifBase

variable {dim m : ℕ} {P : Type*} {bits : P → ℕ} {N : Network dim P bits} {cell : N.Site → Fin ar.cells}
variable {il : NativeIntervals.Layout} {before dir : Fin (R+1) → ℕ → ℕ} {ord : N.CrossingEdge cell ≃ Fin m}
variable {row : Fin (R+1) → Fin m ↪o Fin il.count} {label : Fin ar.cells → Label (ar.n+1) ar.header.d}
variable {hz : ar.header.d^(ar.n+1)=il.alphabet}
local notation "pad" u => Padding.Layout.fromFrame (readings (F.pub u) 0) (readings (F.output u))

/-- The endpoint banks of the recovered assignment have the two bases actually
read by the padding programs. The per-team true width tables also agree with
the original interval scan at any designated team, including empty bins. -/
theorem ObservedOwned.padding_family {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    {raw : Symbols ar.header.d → List Bool} (receipt : ObservedOwned ar decl group F owners raw q)
    (rows : ∀ u, PhysicalRows N cell il (before u) ord (row u) Fin.valEmbedding label (productCode ar.n ar.header.d il.alphabet hz))
    (images : ∀ u, il.Image (before u) il.count (dir u))
    (localWords : ∀ u, Padding.Returned ar decl.1 group u (readings (F.pub u) 0) w (readings (F.output u)) (fun k => dir u (il.widths+k)))
    (representative : Fin (R+1)) :
    EndBanks decl.1 group (fun u => (pad u).packets) (fun u => (pad u).singles) (fun u => readings (F.output u))
      (fun z => lookup q.2 (.inl z)) (demands q.2) ar.K ar.s ∧
    ∀ u, Padding.TailHeader decl.1 group Fin.valEmbedding u (pad u) (readings (F.output u))
      (fun k => dir representative (il.widths+k)) ar.header.blocks ar.b ar.h ar.K ar.s := by
  have axis : chosen ar.b ar.s q.1 = decl.1 := congrArg Prod.fst receipt.observed.1
  have packet : (fun u => (pad u).packets) = fun _ => ar.header.packetBase := funext fun u => by rw [(localWords u).layout]; rfl
  have single : (fun u => (pad u).singles) = fun _ => ar.singleBank := funext fun u => by rw [(localWords u).layout]; rfl
  refine ⟨?_,?_⟩
  · rw [packet,single,←axis,←receipt.allocation]
    exact receipt.recovered.endBanks
  · intro u
    have localTail := (localWords u).tail
    refine { localTail with widths := ?_ }
    intro k hk
    apply (localTail.widths k hk).trans
    apply (rows u).same_widths (rows representative) (images u) (images representative)
    change k < (pad u).labels*(pad u).labels at hk
    simpa only [←hz,pow_two,localTail.alphabet.1] using hk

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteExteriorTables
section
/-! # Equality of the actual ordered tables and physical wire layouts across exteriors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical Packing.Directory RoutingISA

/-- Equality of the native routing columns only requires equal receivers at cells present in the compact data list. -/
theorem combinedRow_congr {R a q : ℕ} {xs ys : List Row} {left right : ℕ → Fin (R+1)}
    (blocks K h : ℕ) (D : LengthDeclaration a q) {g g' : Fin q → Fin (R+1)}
    (data : xs=ys) (hosts : ∀ i : Fin xs.length, left xs[i.val].cell=right xs[i.val].cell) (groups : g=g') :
    combinedRow xs left blocks K h D g = combinedRow ys right blocks K h D g' := by
  subst ys
  subst g'
  funext k
  unfold combinedRow
  split
  · rename_i hk
    cases e : (ordinal xs.length q).symm ⟨k,hk⟩ with
    | inl i => simp only [Sum.elim_inl,dataRow,hosts i]
    | inr p => rfl
  · rfl

end Cube.RouteRecords

namespace Routing.WireLayout

/-- Header and width uniquely determine the full typed four-region wire layout. -/
theorem eq_of_fields {N r link : ℕ} (L M : WireLayout N r link) (head : L.header=M.header) (wid : L.width=M.width) :
    L=M := by
  cases L
  cases M
  cases head
  cases wid
  rfl

end Routing.WireLayout

namespace TeamContraction

open VPVNP BurstRAM Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube BorderVNP.Cube.Physical Packing.Directory

/-- The computed table on each exterior, at exactly the frame and count read by the native route. -/
def exteriorTable (a : CubeArena.Layout) (frame : ℕ) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) :=
  a.table frame ((D.directory pp lp).length+a.header.d.choose 2)

/-- The common four columns, indexed by their genuine populated ordinal. -/
noncomputable def exteriorRows {R : ℕ} (a : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (owner : ℕ → Fin (R+1)) (decl : LengthDeclaration a.n a.header.d) (group : Fin a.header.d → Fin (R+1)) :=
  RouteRecords.combinedRow (D.directory pp lp) owner a.header.blocks a.K a.h decl group

/-- If the same network and source placements produced the native owners, the entire routing table and
typed wire allocation agree across the two exterior inputs. Slots outside the populated data list may
have arbitrary values in either placement memory. -/
theorem exterior_tables_of_placement {R r link : ℕ} {T : Type*} (ref : T)
    (a : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : T → ℕ → ℕ × ℕ) (frame : ℕ)
    {I : Type*} [Fintype I] (cell : I → Fin a.cells) (id : I ↪ ℕ) (width : I → ℕ)
    (place : ∀ t, BankPlacement D (pp t) (lp t) I cell id width) (keys : ∀ t k, (place t).key k=(place ref).key k)
    (bound : D.DestinationBounds) (owner : T → ℕ → Fin (R+1)) (decl : LengthDeclaration a.n a.header.d)
    (group : T → Fin a.header.d → Fin (R+1))
    (owners : ∀ t, group t=group ref ∧ ∀ c < a.cells, owner t c=owner ref c)
    (L : T → WireLayout (R+1) r link) (header : ℕ) (teams : R+1=a.teams)
    (calibrated : ∀ t, (L t).header=header ∧ (L t).width=tableWidth (exteriorTable a frame D (pp t) (lp t))
      (exteriorRows a D (pp t) (lp t) (owner t) decl (group t)) teams) :
    ∀ t, D.directory (pp t) (lp t)=D.directory (pp ref) (lp ref) ∧
      exteriorTable a frame D (pp t) (lp t)=exteriorTable a frame D (pp ref) (lp ref) ∧
      exteriorRows a D (pp t) (lp t) (owner t) decl (group t) =
        exteriorRows a D (pp ref) (lp ref) (owner ref) decl (group ref) ∧ (L t).width=(L ref).width ∧ L t=L ref := by
  intro t
  have data := (place t).directory_eq (place ref) (keys t) bound
  have tab : exteriorTable a frame D (pp t) (lp t) = exteriorTable a frame D (pp ref) (lp ref) := by
    simp only [exteriorTable,data]
  have row : exteriorRows a D (pp t) (lp t) (owner t) decl (group t) =
      exteriorRows a D (pp ref) (lp ref) (owner ref) decl (group ref) :=
    RouteRecords.combinedRow_congr _ _ _ _ data (fun i => (owners t).2 _ (BankPlacement.populated_cell_lt (place t) bound i)) (owners t).1
  have sameWidth : (L t).width=(L ref).width := by
    rw [(calibrated t).2,(calibrated ref).2,row]
    exact congrArg (fun count : ℕ => tableWidth (a.table frame (count+a.header.d.choose 2))
      (exteriorRows a D (pp ref) (lp ref) (owner ref) decl (group ref)) teams) (congrArg List.length data)
  exact ⟨data,tab,row,sameWidth,WireLayout.eq_of_fields _ _ ((calibrated t).1.trans (calibrated ref).1.symm) sameWidth⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRoutePackedExteriorLayouts
section
/-! # Physical wire-layout independence for genuine exterior-indexed public executions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube LocalRow CubeArena CubeHeaderInstall Crossing Physical MeanChoice LabelIndex
open BorderVNP.TeamContraction BorderVNP.Routing BorderVNP.RoutingISA.Transmission

/-- All executions on the common packed network and copied header yield one compact data list, one ordered
routing table, and one typed wire layout. The common group and cell owners follow from the label and
directory programs on the separate processor memories. The calibrated layout fields are the actual
outputs of the public budget guard and descriptor writers. -/
theorem packed_exterior_layouts {R w D : ℕ} {T : Type*} (team : T → Fin (R+1)) (ref : T) (a : CubeArena.Layout) (frame controls : ℕ) (axis : Fin (a.n+1))
    (pub : T → Arg → Word w) (mac : T → TeamOpcode.Macros w 8)
    (banks afterLabels : T → Bank w) (mem selected : T → Memory w)
    (trace : T → List (TeamRAM.Event w)) (final : T → ℕ → ℕ)
    (f : T → BroadcastFrame) (old : T → Fin 81 → Word w)
    (fresh profile gates outputs bits off ell : ℕ) (raw : List Bool)
    (pins : ∀ u, BootPins (pub u) (f u) (jointFields (a.extension (old u)) fresh profile gates outputs bits off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) raw (mem u))
    (fit : ∀ u, LabelPrefixFits (pub u 0).val w (readings (mem u)))
    (labelRun : ∀ u, Runs (pub u) (mac u) (.seq LabelIndex.directoryProgram NativeIntervals.prepare)
      (banks u) (mem u) (trace u) (afterLabels u) (selected u))
    (count : ∀ u, readings (mem u) ((pub u 0).val+11)=a.cells) (room : a.stop < 2^w)
    (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ) (axes : a.header.a=a.n+1) (positive : 0 < a.header.d)
    {P : Type*} {pinWidth : P → ℕ} (N : Network D P pinWidth) (cell : N.Site → Fin a.cells)
    {A : Type*} [Fintype A] (recv : A → Fin a.cells) (width : A → ℕ)
    {r link : ℕ} (directory : Packing.Directory.Layout) (pp lp : T → ℕ → ℕ × ℕ)
    {I : Type*} [Fintype I] (hostCell : I → Fin a.cells) (id : I ↪ ℕ) (bitsAt : I → ℕ)
    (placed : ∀ u, Packing.Directory.BankPlacement directory (pp u) (lp u) I hostCell id bitsAt)
    (keys : ∀ u k, (placed u).key k=(placed ref).key k) (bounds : directory.DestinationBounds)
    (L : T → WireLayout (R+1) r link) (teams : R+1=a.teams) :
    let dir := fun u => LabelIndex.layout (pub u 0).val (readings (mem u))
    let cells := fun u => finCongr ((count u).symm : a.cells=(dir u).cells)
    let input := fun u => powerHeaderImage a (f u).dst (readings (selected u))
    let group := fun u (g : Fin a.header.d) => TeamNative.owner R ((weightLayout a frame axis.val).weight (input u)) g.val
    let owner := fun u => a.receivingOwner frame axis R (input u)
    ∀ (edges : ∀ u, N.CrossingEdge cell ↪ Fin (dir u).cableCount) (data : ∀ u, A ↪ Fin (dir u).deliveryCount),
      (∀ u, RowPlacement (networkRows N cell recv width) (fromTables (dir u) (readings (mem u)) (fit u).endpoints)
        (cells u) ((edges u).sumMap (data u))) →
      (∀ u, NativeEntry a frame controls axis R (input u) (readings (mem u)) (final u)) →
      (∀ u, DirectorySources a frame controls axis (fun m => a.ScannerWords frame (team u).val axis.val
        (fun g => (group u g).val) (readings (pub u)) m rows) w (final u)) →
      (∀ u, (L u).header=raw.length ∧ (L u).width=tableWidth (exteriorTable a frame directory (pp u) (lp u))
        (exteriorRows a directory (pp u) (lp u) (owner u) ⟨axis,rows⟩ (group u)) teams) →
      ∀ u, directory.directory (pp u) (lp u)=directory.directory (pp ref) (lp ref) ∧
        exteriorTable a frame directory (pp u) (lp u)=exteriorTable a frame directory (pp ref) (lp ref) ∧
        exteriorRows a directory (pp u) (lp u) (owner u) ⟨axis,rows⟩ (group u) =
          exteriorRows a directory (pp ref) (lp ref) (owner ref) ⟨axis,rows⟩ (group ref) ∧
        (L u).width=(L ref).width ∧ L u=L ref := by
  intro dir cells input group owner edges data labelPlace native sources calibrated
  have owners := packed_exterior_owners team ref a frame controls axis pub mac banks afterLabels mem selected trace final
    f old fresh profile gates outputs bits off ell raw pins fit labelRun count room rows axes positive
    N cell recv width edges data labelPlace native sources
  exact exterior_tables_of_placement ref a directory pp lp frame hostCell id bitsAt placed keys bounds
    owner ⟨axis,rows⟩ group owners L raw.length teams calibrated

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteCommonSchedules
section
/-! # Common native writer receipts at the actual joint public return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube LocalRow CubeArena CubeHeaderInstall Crossing Physical MeanChoice LabelIndex
open BorderVNP.TeamContraction BorderVNP.Routing BorderVNP.RoutingISA.Transmission

/-- Canonicalize every received eleven-stage writer receipt on the exact nine-stage prefix of
its own run. Directory, symbol owner and receiving-cell agreement follow from the original
placements and the two native label passes. All processor states and trace words are retained. -/
theorem packed_returned_writers {R w D : ℕ} {T : Type*} (team : T → Fin (R+1)) (ref : T) (a : CubeArena.Layout) (frame controls : ℕ) (axis : Fin (a.n+1))
    (pub : T → Arg → Word w) (mac : T → TeamOpcode.Macros w 8)
    (banks afterLabels : T → Bank w) (mem selected : T → Memory w)
    (trace : T → List (TeamRAM.Event w))
    (f : T → BroadcastFrame) (old : T → Fin 81 → Word w)
    (fresh profile gates outputs bits off ell : ℕ) (raw : List Bool)
    (pins : ∀ u, BootPins (pub u) (f u) (jointFields (a.extension (old u)) fresh profile gates outputs bits off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) raw (mem u))
    (fit : ∀ u, LabelPrefixFits (pub u 0).val w (readings (mem u)))
    (labelRun : ∀ u, Runs (pub u) (mac u) (.seq LabelIndex.directoryProgram NativeIntervals.prepare)
      (banks u) (mem u) (trace u) (afterLabels u) (selected u))
    (count : ∀ u, readings (mem u) ((pub u 0).val+11)=a.cells) (room : a.stop < 2^w)
    (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ) (axes : a.header.a=a.n+1) (positive : 0 < a.header.d)
    {P : Type*} {pinWidth : P → ℕ} (N : Network D P pinWidth) (cell : N.Site → Fin a.cells)
    {A : Type*} [Fintype A] (recv : A → Fin a.cells) (width : A → ℕ)
    (directory : Packing.Directory.Layout) (pp lp : T → ℕ → ℕ × ℕ)
    {I : Type*} [Fintype I] (hostCell : I → Fin a.cells) (id : I ↪ ℕ) (bitsAt : I → ℕ)
    (placed : ∀ u, Packing.Directory.BankPlacement directory (pp u) (lp u) I hostCell id bitsAt)
    (keys : ∀ u k, (placed u).key k=(placed ref).key k) (bounds : directory.DestinationBounds)
    (ports : T → Pins.Layout) (preTicks : T → ℕ) (pass : T → Prop) (regs : T → Bank w) (memOut : T → Memory w)
    (events : T → List (TeamRAM.Event w)) (who : ∀ u, (f u).team=(team u).val) :
    let dir := fun u => LabelIndex.layout (pub u 0).val (readings (mem u))
    let cells := fun u => finCongr ((count u).symm : a.cells=(dir u).cells)
    let input := fun u => powerHeaderImage a (f u).dst (readings (selected u))
    let group := fun u (g : Fin a.header.d) => TeamNative.owner R ((weightLayout a frame axis.val).weight (input u)) g.val
    let owner := fun u => a.receivingOwner frame axis R (input u)
    ∀ (edges : ∀ u, N.CrossingEdge cell ↪ Fin (dir u).cableCount) (data : ∀ u, A ↪ Fin (dir u).deliveryCount),
      (∀ u, RowPlacement (networkRows N cell recv width) (fromTables (dir u) (readings (mem u)) (fit u).endpoints)
        (cells u) ((edges u).sumMap (data u))) →
      (∀ u, TestRun (pub u) (mac u) (.block (beforeWriters a.n (Tally.selectorWidth a.n a.K a.h))) (banks u)
        (mem u) (preTicks u) (pass u) (fun z => WriterSources a frame controls (f u).team R ⟨axis,rows⟩ (group u)
          (readings (pub u)) (input u) (readings (mem u)) z.mem w)) →
      ∀ H : ∀ u, WriterHistory a.n (Tally.selectorWidth a.n a.K a.h) (pub u) (mac u) (banks u) (mem u)
        (events u) (regs u) (memOut u),
      (∀ u, ReturnedWriters a directory (pp u) (lp u) (owner u) ⟨axis,rows⟩ (group u) (ports u) (H u)) →
      ∀ u, pass u ∧ ReturnedWriters a directory (pp ref) (lp ref) (owner ref) ⟨axis,rows⟩ (group ref) (ports u) (H u) := by
  intro dir cells input group owner edges data labelPlace before H done
  have post u := (before u).sound (H u).prefixRun
  have owners := packed_exterior_owners team ref a frame controls axis pub mac banks afterLabels mem selected trace
    (fun u => readings (H u).dataInput) f old fresh profile gates outputs bits off ell raw pins fit labelRun count
    room rows axes positive N cell recv width edges data labelPlace (fun u => (post u).2.1)
    (fun u => by rw [← who u]; exact (post u).2.2)
  intro u
  exact ⟨(post u).1,(done u).congr_tables ((placed u).directory_eq (placed ref) (keys u) bounds) (placed ref)
    bounds (owners u).2 (owners u).1⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteCalibratedPinned
section
/-! # Constructing the joint route on the actual pinned public schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open BorderVNP.Cube BorderVNP.Cube.Physical Tally LocalRow CubeHeaderInstall JointHeader PackedHistoryCircuit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {header : ℕ}
variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {frame : ℕ}
variable {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
variable {startReg endReg : Fin (R+1) → Bank w} {initial final : Fin (R+1) → Memory w}
variable {log : Fin (R+1) → List (TeamRAM.Event w)} {dst ib hb sb : Fin (R+1) → ℕ}
variable {guess : Fin (R+1) → ℕ → Bool}

local notation "entries" => List.length (D.directory pp lp)
local notation "tab" => ar.table frame (List.length (D.directory pp lp)+ar.header.d.choose 2)
local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "PF" => fun u => G.processorFields u pin ext (ib u) (hb u) (sb u)
local notation "BF" => fun u => G.transferFrame u header (dst u)

/-- Bind the table's size, every receiving cell, the group histogram, its scaled guard, and the link
capacities to the real pre-scheduling word image at team zero. The canonical receipts of all teams
come from their actual eleven-stage returns. The only preliminary wire parameter is the length of
the common header. -/
theorem pinned_sharedRoutePrepared {α ξ : ℝ} {scale : ℕ} (calibrated : RouteRecords.FitsLinksAt α ξ scale)
    (H : ∀ u, WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) (pub u) (mac u) (startReg u) (initial u)
      (log u) (endReg u) (final u))
    (teamCount : R+1=ar.teams) (enough : 2 < ar.teams) (space : entries+ar.header.d.choose 2 ≤ ar.maxRows)
    (arenaFit : ar.stop < 2^w) (low : frame+112 ≤ ar.header.header) (base : ∀ u, (pub u 0).val=frame)
    (pointers : ∀ u, TablePointers tab (readings (initial u)))
    (sources : ∀ u, ProfileRouteInputs ((PF) u) ((BF) u) (pub u) (guess u) (initial u))
    (inputRoom : ∀ u, ((PF) u).header.length ≤ frame)
    (subRoom : ∀ u, frame+13 < ib u ∧ ib u+((PL) u).count ≤ ar.header.header)
    (frameFit : ∀ u, ((BF) u).Fits w (pub u 0).val)
    {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (id : I ↪ ℕ) (widths : I → ℕ)
    (slotted : Memory w) (dest : ℕ) (P : SlottedWriter ar D pp lp ((PL) 0) (pub 0) slotted dest cell id widths)
    (published : initial 0=Packing.Directory.ISA.publish slotted (pub 0 0).val dest (D.directory pp lp))
    (processors : D.processors=r) (literal : D.literal=G.program.length+t) (sourceTeams : D.teams=R+1)
    (procs : 0 < D.processors) (fieldBound : D.fields ≤ 2) (block : 0 < D.block)
    (literalRoom : D.literal ≤ TeamScales.literal α scale)
    (teamRoom : (ar.teams : ℝ) ≤ (scale:ℝ)^(2*α)) (headerRoom : (header : ℝ) ≤ r*(scale:ℝ)^(24/25:ℝ))
    (linkRoom : link=TeamScales.link ξ ar.teams scale)
    (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell : ℕ) (profile : List Bool) (claims : List (List Bool))
    (pad : ℕ) (rawDecl : Broadcast ar.n ar.header.d ar.header.cap) (selected : Memory w) {fs reg}
    (labelRun : Runs (pub 0) (mac 0) (.seq LabelIndex.directoryProgram NativeIntervals.prepare) (startReg 0) (initial 0) fs reg selected) :
    let f := (BF) 0
    let raw := padded (spelling (profile++DeclarationBits.spelling rawDecl) claims) pad
    let physical := geometryInputs fresh profile.length gates outputs bitWidth w ar.header.d ar.n ar.header.blocks ar.b ar.h ar.s
    let fields := jointFields (ar.extension old) fresh profile.length gates outputs bitWidth off ell
      ar.header.d ar.n ar.header.blocks ar.b ar.h ar.s
    let axis := Fin.ofNat (ar.n+1) (readCode (ar.n+1) rawDecl.1)
    let decl : LengthDeclaration ar.n ar.header.d := ⟨axis,fun p j => readCode (ar.header.cap+1) (rawDecl.2 p j)⟩
    let orig := powerHeaderImage ar f.dst (readings selected)
    let wl := weightLayout ar frame axis.val
    let group := fun g : Fin ar.header.d => TeamNative.owner R (wl.weight orig) g.val
    let owner := ar.receivingOwner frame axis R orig
    let g := ar.sharedRows frame axis.val entries
    let row := RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h decl group
    BootPins (pub 0) f fields raw (initial 0) → ar.header=physical → f.dst+raw.length ≤ ar.header.header →
      0 < ar.header.d → 0 < ar.header.blocks → 0 < bankWidth ar.n ar.b ar.h ar.K ar.s →
      LabelPrefixFits frame w (readings (initial 0)) → readings (initial 0) (frame+11)=ar.cells →
      (old 0).val=TeamScales.exterior ξ r scale → 1000000 < 2^w → 1000000*TeamScales.exterior ξ r scale*(R+1) < 2^w →
      declarationInRange rawDecl → 1000000*(ar.stop+3*D.teams*(D.processors*D.literal))+2*ar.stop < 2^w →
      (∀ u, ReturnedWriters ar D pp lp owner decl group ((PL) u) (H u)) →
      ∃ L : WireLayout (R+1) r link, L.header=header ∧ L.width=tableWidth tab row teamCount ∧
        SharedRoutePrepared G pin ext L D pp lp owner ar.cellBank ar.cellStride tab row pub final dst ib hb sb guess ∧
        ∀ u, g.Emitted (readings (H u).sharedInput) (readings (final u)) ∧ g.Fits w (readings (H u).sharedInput) ∧
          SymbolFrame g (readings (H u).sharedInput) ar.header.blocks ar.K ar.h decl group := by
  intro f raw physical fields axis decl orig wl group owner g row pins shape copied groups blocks stride fit cellCount
    budget million scaled valid rawRoom done
  have columns := P.guard_columns arenaFit
  dsimp only at columns
  rw [← published] at columns
  have rawMass := P.raw_histogram_room f old fresh gates outputs bitWidth off ell (mac 0) (startReg 0)
    profile claims pad rawDecl
  dsimp only at rawMass
  rw [← published,base 0] at rawMass
  have mass : (∑ i ∈ Finset.range ar.header.d, wl.weight orig i) < 2^w := by
    change (∑ i ∈ Finset.range ar.header.d, (weightLayout ar frame axis.val).weight orig i) < 2^w
    have axisEq : axis.val=readCode (ar.n+1) rawDecl.1 := Nat.mod_eq_of_lt valid.1
    rw [axisEq]
    exact rawMass pins shape low copied groups blocks stride arenaFit fit cellCount procs block fieldBound rawRoom labelRun valid
  have native := native_guard_inventory (pub 0) f ar old fresh gates outputs bitWidth off ell (mac 0) (startReg 0)
    (initial 0) profile claims pad rawDecl R (TeamScales.exterior ξ r scale) (D.directory pp lp) selected labelRun
  dsimp only at native
  rw [base 0] at native columns
  obtain ⟨label,recv,image,setup,cells,accepted⟩ := native pins shape low copied groups blocks stride arenaFit fit
    cellCount rfl teamCount.symm budget million scaled valid mass columns.1 columns.2
  exact calibrated_sharedRoutePrepared calibrated H done teamCount enough space arenaFit low base pointers sources
    inputRoom subRoom frameFit cell id widths P.placement P.destinations P.slabs processors literal orig label recv
    (fun j : Fin entries => (D.directory pp lp)[j.val].width) image setup (Equiv.refl _) (fun _ => rfl)
    (fun i => (cells i).2) sourceTeams P.tailRoom procs P.fields fieldBound block literalRoom teamRoom headerRoom linkRoom accepted

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepWriterFrame
section
/-! # The signed preparation frame on the actual four published routing stages -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally TeamContraction
open private groups_deterministic from OAI.Fused.W0018a
open private schedule_native from OAI.Fused.W0018a

variable {n K h w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s t : Bank w} {m mt : Memory w}
    (epoch : Returns epochPlacement pub mac s m)
    (directory : Returns Packing.Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2)
    {es : List (TeamRAM.Event w)}
    (W : WriterHistory n (selectorWidth n K h) pub mac directory.val.2.1 directory.val.2.2 es t mt)

/-- The signed pre-route return on the chronological public stages. -/
def returnedSchedule : Returns (schedule n K h) pub mac s m :=
  ⟨(epoch.val.1++(directory.val.1++es),t,mt),epoch.property.seq (directory.property.seq W.runs)⟩

/-- Each deterministic writer introduces zero choices; the entire schedule
shares the actual silent epoch's choice stream. -/
theorem returnedSchedule_empty (empty : epoch.val.1.flatMap TeamRAM.Event.choices=[]) :
    (returnedSchedule epoch directory W).val.1.flatMap TeamRAM.Event.choices=[] := by
  have data := Pins.noChoices directory.property (by decide)
  have groups := Pins.noChoices W.runs (groups_deterministic ..)
  simp only [returnedSchedule,List.flatMap_append,empty,data,groups,List.append_nil]

include W in
/-- Every returning history of the schedule has the exact measured sum of
the genuine epoch, publication and group-writer charges. -/
theorem returnedSchedule_cost (empty : epoch.val.1.flatMap TeamRAM.Event.choices=[])
    (p : Returns (schedule n K h) pub mac s m) :
    traceCost p.val.1=traceCost epoch.val.1+traceCost directory.val.1+traceCost es := by
  have same := return_eq_of_empty pub mac (schedule_native ..) (returnedSchedule epoch directory W) p
    (returnedSchedule_empty epoch directory W empty)
  rw [←same]
  change traceCost (epoch.val.1++(directory.val.1++es))=_
  rw [Transmission.cost_append,Transmission.cost_append,Nat.add_assoc]

end RoutingISA.Evaluator.SignedPrep

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Tally SharedRows PackedHistoryCircuit
open private groups_deterministic from OAI.Fused.W0018a

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (wire : WireLayout (R+1) r link) (ar : CubeArena.Layout) (D : Packing.Directory.Layout)
    (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (decl : LengthDeclaration ar.n ar.header.d)
    (group : Fin ar.header.d → Fin (R+1)) (frame : ℕ) (header : List Bool) (len : header.length=wire.header)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)
local notation "X" => HeaderExterior wire header
local notation "entries" => List.length (D.directory pp lp)
local notation "rows" => ar.sharedRows frame (Fin.val (Prod.fst decl)) entries
local notation "tab" => ar.table frame (entries+ar.header.d.choose 2)
local notation "row" => RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h decl group
local notation "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "BF" u => G.transferFrame u wire.header (dst u)

variable (pub : HeaderExterior wire header → Fin (R+1) → Arg → Word w) (mac : HeaderExterior wire header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior wire header → Fin (R+1) → Bank w) (mem : HeaderExterior wire header → Fin (R+1) → Memory w)
    (epoch : ∀ x u, Returns epochPlacement (pub x u) (mac x u) (reg x u) (mem x u))
    (published : ∀ x u, Returns Packing.Directory.ISA.program (pub x u) (mac x u)
      (epoch x u).val.2.1 (epoch x u).val.2.2)
    (endReg : HeaderExterior wire header → Fin (R+1) → Bank w) (out : HeaderExterior wire header → Fin (R+1) → Memory w)
    (events : HeaderExterior wire header → Fin (R+1) → List (TeamRAM.Event w))
    (W : ∀ x u, WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) (pub x u) (mac x u)
      (published x u).val.2.1 (published x u).val.2.2 (events x u) (endReg x u) (out x u))

/-- Transport the per-exterior native guard's calibrated wire layout to the
fixed physical one. Equality of the common header length and the two matrix
indices is sufficient because the relay order is fixed by the team count. -/
noncomputable def PreparationFrame.ofPinnedWriters
    (empty : ∀ x u, (epoch x u).val.1.flatMap TeamRAM.Event.choices=[])
    (teams : R+1=ar.teams) (widths : wire.width=tableWidth tab row teams)
    (copied : ∀ x : X, ReturnedHeaders G pin x.val wire w)
    (calibrated : ∀ x : X, ∃ v : WireLayout (R+1) r link, v.header=header.length ∧
      v.width=tableWidth tab row teams ∧
      SharedRoutePrepared G pin x.val v D pp lp owner ar.cellBank ar.cellStride tab row
        (pub x) (out x) dst ib hb sb guess ∧
      ∀ u, (rows).Emitted (readings (W x u).sharedInput) (readings (out x u)) ∧
        (rows).Fits w (readings (W x u).sharedInput) ∧
        SymbolFrame rows (readings (W x u).sharedInput) ar.header.blocks ar.K ar.h decl group) :
    PreparationFrame G wire ar decl header pin pub mac reg mem := by
  let start (x : X) (u : Fin (R+1)) := SignedPrep.returnedSchedule (epoch x u) (published x u) (W x u)
  have actual (x : X) : SharedRoutePrepared G pin x.val wire D pp lp owner ar.cellBank ar.cellStride tab row
      (pub x) (out x) dst ib hb sb guess ∧
      ∀ u, (rows).Emitted (readings (W x u).sharedInput) (readings (out x u)) ∧
        (rows).Fits w (readings (W x u).sharedInput) ∧
        SymbolFrame rows (readings (W x u).sharedInput) ar.header.blocks ar.K ar.h decl group := by
    obtain ⟨v,head,wid,ready,read⟩ := calibrated x
    have same := Routing.WireLayout.eq_of_fields v wire (head.trans len) (wid.trans widths.symm)
    exact ⟨same ▸ ready,read⟩
  let x₀ : X := ⟨JointHeader.exterior wire header len (fun _ _ _ => false),
    observed_exterior wire header len (fun _ _ _ => false)⟩
  exact ⟨len,tab,row,D,pp,lp,owner,ar.cellBank,ar.cellStride,dst,ib,hb,sb,guess,rows,
    fun x u => readings (W x u).sharedInput,group,0,start,
    fun x u => SignedPrep.returnedSchedule_empty (epoch x u) (published x u) (W x u) (empty x u),
    fun x => (actual x).1,copied,fun x u => ((actual x).2 u).1,fun x u => ((actual x).2 u).2.1,
    rfl,rfl,rfl,(((actual x₀).2 0).2.1).viewsFit,fun x => ((actual x).2 0).2.2⟩

set_option maxHeartbeats 1400000 in
/-- The actual epoch, directory publisher, and group scheduler produce every return
of the frame. At each exterior the shared table keeps its own untouched input words.
The logical demand rows and group owners agree across all exteriors. -/
noncomputable def PreparationFrame.ofCompleteWriters
    (empty : ∀ x u, (epoch x u).val.1.flatMap TeamRAM.Event.choices=[])
    (done : ∀ x u, ReturnedWriters ar D pp lp owner decl group (PL u) (W x u))
    (teams : R+1=ar.teams) (enough : 2<ar.teams) (widths : wire.width=tableWidth tab row teams)
    (space : entries+ar.header.d.choose 2 ≤ ar.maxRows) (arena : ar.stop < 2^w) (rowFit : (tab).RowsFit w row)
    (links : ∀ u v z, wire.header+legLoad enough ((tab).widthMatrix row) v z +
      legLoad enough ((tab).widthMatrix row) z v ≤ (BF u).capacity)
    (low : frame+112 ≤ ar.header.header) (base : ∀ x u, (pub x u 0).val=frame)
    (pointers : ∀ x u, TablePointers tab (readings (published x u).val.2.2))
    (sources : ∀ (x : X) u, ProfileRouteInputs (G.processorFields u pin x.val (ib u) (hb u) (sb u))
      (BF u) (pub x u) (guess u) (published x u).val.2.2)
    (inputRoom : ∀ (x : X) u, (G.processorFields u pin x.val (ib u) (hb u) (sb u)).header.length ≤ frame)
    (subRoom : ∀ u, frame+13 < ib u ∧ ib u+(PL u).count ≤ ar.header.header)
    (frameFit : ∀ x u, (BF u).Fits w (pub x u 0).val)
    {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (key : I ↪ ℕ) (bits : I → ℕ)
    (placement : Packing.Directory.BankPlacement D pp lp I cell key bits) (bounds : D.DestinationBounds)
    (slabs : ∀ c, Packing.Directory.DataSlabs.size cell bits c ≤ ar.cellStride)
    (processors : D.processors=r) (literal : D.literal=G.program.length+t)
    (copied : ∀ x : X, ReturnedHeaders G pin x.val wire w) :
    PreparationFrame G wire ar decl header pin pub mac reg mem := by
  apply PreparationFrame.ofPinnedWriters G wire ar D pp lp owner decl group frame header len pin guess dst ib hb sb
    pub mac reg mem epoch published endReg out events W empty teams widths copied
  intro x
  have actual := SharedRoutePrepared.of_complete_schedules (wire := wire) (W x) (done x)
    teams enough widths space arena rowFit links low (base x) (pointers x) (sources x) (inputRoom x)
    subRoom (frameFit x) cell key bits placement bounds slabs processors literal
  exact ⟨wire,len.symm,widths,actual.1,fun u => (actual.2 u).2⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteProfileCommonLabels
section
/-! # One common delivery traffic array across positive finite exteriors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM Crossing RoutingISA RoutingISA.Evaluator Packing.Directory
open BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

private theorem transfer_rows {D C : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (r q : List Row) (same : r=q) (dest : Fin r.length → Fin C)
    (named : ∀ i,(dest i).val=r[i.val].cell) (l : LabelIndex.Layout) (m : ℕ → ℕ)
    (cn : l.cells=C) (ep : Endpoints l m) :
    (∃ (count : l.cells=C) (endpoints : Endpoints l m) (edges : N.CrossingEdge cell ↪ Fin l.cableCount)
      (data : Fin q.length ≃ Fin l.deliveryCount) (recv : Fin q.length → Fin C),
      (∀ i,(recv i).val=q[i.val].cell) ∧ RowPlacement (networkRows N cell recv (fun i => q[i.val].width))
        (fromTables l m endpoints) (finCongr count.symm) (edges.sumMap data.toEmbedding)) →
    ∃ (edges : N.CrossingEdge cell ↪ Fin l.cableCount) (data : Fin r.length ≃ Fin l.deliveryCount),
      RowPlacement (networkRows N cell dest (fun i => r[i.val].width)) (fromTables l m ep)
        (finCongr cn.symm) (edges.sumMap data.toEmbedding) := by
  subst q
  rintro ⟨_,_,edges,data,recv,atCell,placed⟩
  have eq : dest=recv := funext fun i => Fin.ext ((named i).trans (atCell i).symm)
  exact ⟨edges,data,eq.symm ▸ placed⟩

/-- From the actual publication certificates on arbitrary team/exterior
pairs, obtain a single canonical delivery domain, receiver, width and
slot key. The count casts are the ones consumed by the native group scheduler. -/
theorem common_published_labels {D C : ℕ} {P T I : Type*} {bits : P → ℕ} [Fintype I]
    (N : Network D P bits) (cell : N.Site → Fin C) (dir : Packing.Directory.Layout) (ref : T)
    (pp lp : T → ℕ → ℕ × ℕ) (sc : I → Fin C) (id : I ↪ ℕ) (sw : I → ℕ)
    (place : ∀ u, BankPlacement dir (pp u) (lp u) I sc id sw)
    (keys : ∀ u k,(place u).key k=(place ref).key k) (bounds : dir.DestinationBounds)
    (l : T → LabelIndex.Layout) (m : T → ℕ → ℕ) (count : ∀ u,(l u).cells=C) (ep : ∀ u, Endpoints (l u) (m u)) :
    let rows := fun u => dir.directory (pp u) (lp u)
    (∀ u, ∃ (n : (l u).cells=C) (endpoints : Endpoints (l u) (m u))
      (e : N.CrossingEdge cell ↪ Fin (l u).cableCount) (a : Fin (rows u).length ≃ Fin (l u).deliveryCount)
      (v : Fin (rows u).length → Fin C), (∀ i,(v i).val=(rows u)[i.val].cell) ∧
        RowPlacement (networkRows N cell v (fun i => (rows u)[i.val].width)) (fromTables (l u) (m u) endpoints)
          (finCongr n.symm) (e.sumMap a.toEmbedding)) →
    ∃ (dest : Fin (rows ref).length → Fin C) (edges : ∀ u,N.CrossingEdge cell ↪ Fin (l u).cableCount)
      (data : ∀ u,Fin (rows ref).length ↪ Fin (l u).deliveryCount), ∀ u,
      RowPlacement (networkRows N cell dest (fun i => (rows ref)[i.val].width)) (fromTables (l u) (m u) (ep u))
        (finCongr (count u).symm) ((edges u).sumMap (data u)) := by
  intro rows placed
  obtain ⟨_,_,_,_,dest,base,_⟩ := placed ref
  have same (u : T) : rows ref = rows u := ((place u).directory_eq (place ref) (keys u) bounds).symm
  choose e a localRows using fun u => transfer_rows N cell (rows ref) (rows u) (same u) dest base (l u) (m u)
    (count u) (ep u) (placed u)
  exact ⟨dest,e,fun u => (a u).toEmbedding,localRows⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeReturnedHost
section
/-! # The host cable scatter at an actual all-team owned return

The fetched signed scalar fields, reached group schedule, emitted
cell/pair directory, directed crossing ordinals and receiving banks all
refer to one chronology. Every execution of the host cable copy therefore
has its actual numerical and source-separation prerequisites at that memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator Evaluator
open BorderVNP.Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open NativeIntervals HostAddress VPVNP.MotifBase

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

variable {dim sites ports cellBits lenBits geometryBits J A geoOrigin m : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
variable (N : Network dim P bits) (cell : N.Site → Fin ar.cells) (aux : N.Site → ℕ)
variable (siteID : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin ar.cables) (portID : P ↪ Fin ports)
variable (geoFields : Fields sites ar.cables ports ar.cells cellBits lenBits geometryBits σ) {x : σ → Bool}
variable {old : Fin J → Fin sites} {live : Fin A → Fin ports}
variable (il : NativeIntervals.Layout) (previous dir : ℕ → ℕ) {ord : N.CrossingEdge cell ≃ Fin m}
variable {row : Fin m ↪o Fin il.count} {label : Fin ar.cells → Label (ar.n+1) ar.header.d} {hz : ar.header.d^(ar.n+1)=il.alphabet}
variable (rows : PhysicalRows N cell il previous ord row Fin.valEmbedding label (productCode ar.n ar.header.d il.alphabet hz))
variable (interval : il.Image previous il.count dir)
variable (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
  (crossWidth N cell ∘ ord.symm) u ≤ ar.header.blocks*(ar.h*ar.b))

include rows interval cap in
/-- The physical post-owned state satisfies the host program, including all
protected read addresses. The proof consumes the previously emitted geometry,
selected input labels and intervals, and the genuine native directory history. -/
theorem SharedWriters.returned_host_ready (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q) (u : Fin (R+1))
    {controls broadcast width : ℕ} {rr rt : Bank w} {initial last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory ar.n width (H u).pub (H u).macros rr initial es rt last)
    (ready : DataReady (H u).pub W.dataInput)
    (records : (DataWriter.layout (readings (H u).pub) (readings W.dataInput)).output=ar.records)
    (source : src u=readings W.sharedInput)
    (fit : il.Fits w previous) (fields : il.Fields previous) (atFrame : il.frame=readings (H u).pub 0)
    (space : HostScatter.CableColumns ar il.frame il previous) (widths : il.widths=ar.widthBase)
    (low : ∀ z<ar.publicBase, dir z=readings initial z)
    (entry : NativeEntry ar il.frame controls decl.1 R (LocalRow.powerHeaderImage ar broadcast dir) (readings initial) (readings W.dataInput))
    (fixed : CubeAllocation.HostPointers ar il.frame (readings initial))
    (rep : Represents N cell aux siteID edgeID portID geoFields x) (codes : ∀ c, (geoFields.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^geometryBits)
    (supplyRoom : ∀ c, suppliedSize N cell c ≤ ar.cellStride) {geometry : ℕ → ℕ}
    (header : Header il.frame geoOrigin ar.cables ar.cells J (readings initial)) (image : Image geoFields old live x geoOrigin geometry)
    (previousGeo : ∀ z, geoOrigin ≤ z → z<geoOrigin+5*ar.cables → readings initial z=geometry z)
    (start : il.frame+112 ≤ geoOrigin) (before : geoOrigin+5*ar.cables ≤ ar.header.header)
    (radix : 0 < ar.header.d) (chunk : 0 < ar.h*ar.b) (room : ar.stop < 2^w) :
    let frame := readings (F.pub u) 0
    let mem := readings (F.output u)
    CubeAllocation.HostRetention ar frame (readings initial) (readings W.dataInput) mem ∧
      CubeAllocation.HostReady ar frame mem w := by
  intro frame mem
  have base : frame=il.frame := (congrFun (congrArg readings (handoff.pub u)) 0).trans atFrame.symm
  have entry' := atFrame ▸ entry
  have keep := writer.owned_host_retention symbols handoff receipt u W ready records source _ entry'
  have input : CubeAllocation.HostPointers ar g.frame (src u) := by
    rw [source,handoff.frame u]
    exact (show CubeAllocation.HostPointers ar (readings (H u).pub 0) (readings initial) from atFrame ▸ fixed).after_data
      W entry' ready records (handoff.room u).primary
  obtain ⟨host,packet,single,_⟩ := writer.owned_host_words symbols handoff receipt u input
  have data := writer.owned_host_columns symbols handoff receipt u W ready records source il previous dir interval fit fields
    atFrame space widths low entry (fixed 91 (by decide) _ rfl) (fixed 93 (by decide) _ rfl) (fixed 94 (by decide) _ rfl)
  have atOutput : NativeEntry ar frame controls decl.1 R (LocalRow.powerHeaderImage ar broadcast dir) (readings initial) (readings W.dataInput) := by
    rwa [base]
  exact ⟨keep,CubeAllocation.host_ready_of_retention ar frame mem w N cell aux siteID edgeID portID geoFields data rows interval cap
    keep rep codes fieldRoom supplyRoom (base ▸ header) image previousGeo (base ▸ start) before host packet single radix chunk room decl.1 atOutput⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorReturnedControlEntry
section
/-! # All four control stages on one recovered evaluator memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator Evaluator
open BorderVNP.Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open NativeIntervals HostAddress VPVNP.MotifBase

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

variable {dim sites ports cellBits lenBits geometryBits J A geoOrigin m : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
variable (N : Network dim P bits) (cell : N.Site → Fin ar.cells) (aux : N.Site → ℕ)
variable (siteID : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin ar.cables) (portID : P ↪ Fin ports)
variable (geoFields : Fields sites ar.cables ports ar.cells cellBits lenBits geometryBits σ) {x : σ → Bool}
variable {old : Fin J → Fin sites} {live : Fin A → Fin ports}
variable (il : NativeIntervals.Layout) (previous dir : ℕ → ℕ) {ord : N.CrossingEdge cell ≃ Fin m}
variable {row : Fin m ↪o Fin il.count} {label : Fin ar.cells → Label (ar.n+1) ar.header.d} {hz : ar.header.d^(ar.n+1)=il.alphabet}
variable (rows : PhysicalRows N cell il previous ord row Fin.valEmbedding label (productCode ar.n ar.header.d il.alphabet hz))
variable (interval : il.Image previous il.count dir)
variable (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
  (crossWidth N cell ∘ ord.symm) u ≤ ar.header.blocks*(ar.h*ar.b))

include rows interval cap in
/-- The actual returned owned memory is the input of the native four-program
control suffix. Its padding and copy operands come from the same authentic
history. The signed control and stable-sort words refer to the directory
producer's memory, before the data, shared and private packet writers. -/
theorem SharedWriters.returned_control_entry (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q) (u : Fin (R+1))
    {controls broadcast width : ℕ} {rr rt : Bank w} {initial last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory ar.n width (H u).pub (H u).macros rr initial es rt last)
    (ready : DataReady (H u).pub W.dataInput)
    (records : (DataWriter.layout (readings (H u).pub) (readings W.dataInput)).output=ar.records)
    (source : src u=readings W.sharedInput)
    (fit : il.Fits w previous) (fields : il.Fields previous) (atFrame : il.frame=readings (H u).pub 0)
    (space : HostScatter.CableColumns ar il.frame il previous) (widths : il.widths=ar.widthBase)
    (low : ∀ z<ar.publicBase, dir z=readings initial z)
    (entry : NativeEntry ar il.frame controls decl.1 R (LocalRow.powerHeaderImage ar broadcast dir) (readings initial) (readings W.dataInput))
    (fixed : CubeAllocation.HostPointers ar il.frame (readings initial))
    (rep : Represents N cell aux siteID edgeID portID geoFields x) (codes : ∀ c, (geoFields.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^geometryBits)
    (supplyRoom : ∀ c, suppliedSize N cell c ≤ ar.cellStride) {geometry : ℕ → ℕ}
    (header : Header il.frame geoOrigin ar.cables ar.cells J (readings initial)) (image : Image geoFields old live x geoOrigin geometry)
    (previousGeo : ∀ z, geoOrigin ≤ z → z<geoOrigin+5*ar.cables → readings initial z=geometry z)
    (start : il.frame+112 ≤ geoOrigin) (before : geoOrigin+5*ar.cables ≤ ar.header.header)
    (task : SignedTaskArena.Layout) (arena : task.cube=ar)
    {offsets control liveBase portsCount bundles bankBits : ℕ}
    (bundleOwner : Fin bundles → Fin task.cube.cells) (bundleHeader : Fin bundles → Packing.BottomReports.BundleHeader)
    (openFields : task.OpenFields u.val il.frame offsets control liveBase portsCount bundles (readings W.dataInput))
    (controlWords : ∀ j : Fin 37, readings W.dataInput (control+j.val)=task.controls j.val)
    (openRoom : task.OpenRoom il.frame offsets control liveBase portsCount bundles (2^bankBits) w)
    (bank : task.p.bundleInverse=task.p.bundlePayload+2^bankBits)
    (sort : Packing.BottomReports.BundleSort.SectionSpec openRoom.markers bundleOwner bundleHeader (readings W.dataInput) task.p.bundlePayload)
    (first : il.frame+112 ≤ control) (payload : control ≤ task.p.bundlePayload) :
    let program := task.openInputs u.val il.frame offsets control liveBase portsCount bundles bankBits bundleOwner bundleHeader
    let frame := readings (F.pub u) 0
    let mem := readings (F.output u)
    Padding.Returned ar decl.1 group u frame w mem (fun k => dir (il.widths+k)) ∧
      OpenSuffix.Ready program frame mem w ∧ OpenSuffix.Placement program ar task.before frame mem := by
  subst ar
  intro program frame mem
  have base : frame=il.frame := (congrFun (congrArg readings (handoff.pub u)) 0).trans atFrame.symm
  have room := handoff.room u
  have chunk : 0 < task.cube.h*task.cube.b := by
    by_contra! zero
    have positive := room.payload
    simp [Nat.eq_zero_of_le_zero zero] at positive
  obtain ⟨keep,host⟩ := writer.returned_host_ready N cell aux siteID edgeID portID geoFields il previous dir rows interval cap
    symbols handoff receipt u W ready records source fit fields atFrame space widths low entry fixed rep codes fieldRoom supplyRoom
    header image previousGeo start before room.alphabet chunk room.stopFit
  have pad := writer.returned_padding N cell il previous dir rows interval cap symbols handoff receipt u W ready records
    source fit fields atFrame space widths low entry fixed
  have written := keep.from_written entry.low
  change Padding.Returned task.cube decl.1 group u frame w mem _ at pad
  change CubeAllocation.HostRetention task.cube frame (readings W.dataInput) (readings W.dataInput) mem at written
  change CubeAllocation.HostReady task.cube frame mem w at host
  rw [base] at pad written host ⊢
  exact ⟨pad,task.owned_open_ready bundleOwner bundleHeader written host openFields controlWords openRoom bank sort first payload pad.header pad.fits⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorPhysicalControlReturns
section
/-! # Simultaneous control returns on the genuine received evaluator state -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator Evaluator
open BorderVNP.Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open NativeIntervals HostAddress VPVNP.MotifBase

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

variable {dim sites ports cellBits lenBits geometryBits J A geoOrigin m : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
variable (N : Network dim P bits) (cell : N.Site → Fin ar.cells) (aux : N.Site → ℕ)
variable (siteID : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin ar.cables) (portID : P ↪ Fin ports)
variable (geoFields : Fields sites ar.cables ports ar.cells cellBits lenBits geometryBits σ) {x : σ → Bool}
variable {old : Fin J → Fin sites} {live : Fin A → Fin ports}
variable (il : NativeIntervals.Layout) (previous dir : Fin (R+1) → ℕ → ℕ) {ord : N.CrossingEdge cell ≃ Fin m}
variable {row : Fin (R+1) → Fin m ↪o Fin il.count} {label : Fin ar.cells → Label (ar.n+1) ar.header.d}
variable {hz : ar.header.d^(ar.n+1)=il.alphabet}
variable (rows : ∀ u, PhysicalRows N cell il (previous u) ord (row u) Fin.valEmbedding label (productCode ar.n ar.header.d il.alphabet hz))
variable (interval : ∀ u, il.Image (previous u) il.count (dir u))
variable (cap : ∀ v, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
  (crossWidth N cell ∘ ord.symm) v ≤ ar.header.blocks*(ar.h*ar.b))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
include rows interval cap in
/-- The four deterministic stages return simultaneously from the recovered
selector and endpoint assignment exactly when both padding pins vanish at
every unused physical slot. The witness consists of the real team traces,
register banks and complete memories passed to the private report program.
Its control inputs are derived here from the earlier routing and profile
producer words on the same native execution. -/
theorem SharedWriters.controls_iff_pins (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q)
    {controls broadcast width : ℕ} {rr rt : Fin (R+1) → Bank w} {initial last : Fin (R+1) → Memory w}
    {es : Fin (R+1) → List (TeamRAM.Event w)}
    (W : ∀ u, WriterHistory ar.n width (H u).pub (H u).macros (rr u) (initial u) (es u) (rt u) (last u))
    (ready : ∀ u, DataReady (H u).pub (W u).dataInput)
    (records : ∀ u, (DataWriter.layout (readings (H u).pub) (readings (W u).dataInput)).output=ar.records)
    (source : ∀ u, src u=readings (W u).sharedInput)
    (fit : ∀ u, il.Fits w (previous u)) (fields : ∀ u, il.Fields (previous u)) (atFrame : ∀ u, il.frame=readings (H u).pub 0)
    (space : ∀ u, HostScatter.CableColumns ar il.frame il (previous u)) (widths : il.widths=ar.widthBase)
    (low : ∀ u z, z<ar.publicBase → dir u z=readings (initial u) z)
    (entry : ∀ u, NativeEntry ar il.frame controls decl.1 R (LocalRow.powerHeaderImage ar broadcast (dir u))
      (readings (initial u)) (readings (W u).dataInput))
    (fixed : ∀ u, CubeAllocation.HostPointers ar il.frame (readings (initial u)))
    (rep : Represents N cell aux siteID edgeID portID geoFields x) (codes : ∀ c, (geoFields.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^geometryBits)
    (supplyRoom : ∀ c, suppliedSize N cell c ≤ ar.cellStride) {geometry : Fin (R+1) → ℕ → ℕ}
    (header : ∀ u, Header il.frame geoOrigin ar.cables ar.cells J (readings (initial u)))
    (image : ∀ u, Image geoFields old live x geoOrigin (geometry u))
    (previousGeo : ∀ u z, geoOrigin ≤ z → z<geoOrigin+5*ar.cables → readings (initial u) z=geometry u z)
    (start : il.frame+112 ≤ geoOrigin) (before : geoOrigin+5*ar.cables ≤ ar.header.header)
    (task : SignedTaskArena.Layout) (arena : task.cube=ar)
    {offsets control liveBase portsCount bundles bankBits : ℕ}
    (bundleOwner : Fin bundles → Fin task.cube.cells) (bundleHeader : Fin (R+1) → Fin bundles → Packing.BottomReports.BundleHeader)
    (openFields : ∀ u, task.OpenFields u.val il.frame offsets control liveBase portsCount bundles (readings (W u).dataInput))
    (controlWords : ∀ u (j : Fin 37), readings (W u).dataInput (control+j.val)=task.controls j.val)
    (openRoom : task.OpenRoom il.frame offsets control liveBase portsCount bundles (2^bankBits) w)
    (bank : task.p.bundleInverse=task.p.bundlePayload+2^bankBits)
    (sort : ∀ u, BottomReports.BundleSort.SectionSpec openRoom.markers bundleOwner (bundleHeader u) (readings (W u).dataInput) task.p.bundlePayload)
    (first : il.frame+112 ≤ control) (payload : control ≤ task.p.bundlePayload) :
    let program := fun u : Fin (R+1) => task.openInputs u.val il.frame offsets control liveBase portsCount bundles bankBits bundleOwner (bundleHeader u)
    OpenSuffix.ControlFamily program F.pub F.macros F.finalRegs F.output
      (∀ slot ∉ Set.range (packedSlotEmbedding N cell ord label ar.header.blocks (ar.h*ar.b) cap),
        readEnd (fun z => lookup q.2 (.inl z)) (demands q.2) false slot=false ∧
        readEnd (fun z => lookup q.2 (.inl z)) (demands q.2) true slot=false) := by
  intro program
  have localData (u : Fin (R+1)) := writer.returned_control_entry N cell aux siteID edgeID portID geoFields il (previous u) (dir u)
    (rows u) (interval u) cap symbols handoff receipt u (W u) (ready u) (records u) (source u) (fit u) (fields u) (atFrame u)
    (space u) widths (low u) (entry u) (fixed u) rep codes fieldRoom supplyRoom (header u) (image u) (previousGeo u) start before
    task arena bundleOwner (bundleHeader u) (openFields u) (controlWords u) openRoom bank (sort u) first payload
  obtain ⟨banks,headers⟩ := receipt.padding_family rows interval (fun u => (localData u).1) anchor
  apply OpenSuffix.ControlFamily.of_ready (fun u => (localData u).2.1)
  exact OpenSuffix.team_returns_iff_pins (rows anchor) (interval anchor) cap program F.pub F.macros F.finalRegs F.output
    (fun u => (localData u).2.1) banks headers

end TeamContraction

end BorderVNP
end Computability
end OAI
end
