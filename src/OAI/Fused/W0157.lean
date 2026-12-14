-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0115
import OAI.Fused.B0363x0
import OAI.Fused.W0138
import OAI.Fused.W0081
import OAI.Fused.W0146
import OAI.Fused.B0374x0
import OAI.Fused.W0136
import OAI.Fused.W0150
import OAI.Fused.W0032
import OAI.Fused.W0015
import OAI.Fused.W0076
import OAI.Fused.W0135
import OAI.Fused.B0370x1
import OAI.Fused.W0131
import OAI.Fused.W0125
import OAI.Fused.W0126
import OAI.Fused.W0045
import OAI.Fused.W0036

-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenOwnedBundleTransport
section
/-! # The full original marked site at the actual owned host scatter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator
open private detOfUnsigned from OAI.Fused.B0323x1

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

open CellSparse.Packet.Source
open private host_order from OAI.Fused.W0047

open DiagonalTallyCellReports

/-- Retain the complete original site, including every mark, tally and padding bit, across
the actual routed and owned-group runs on this receiving team. -/
theorem SharedWriters.owned_bundle_at (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q)
    (u : Fin (R+1)) (l : ReportLayout) (bundle : ReportBundle) (description : ℕ)
    (begins : ar.cellBank ≤ bundle.header.siteSlot) (ends : bundle.header.siteSlot+description ≤ ar.stop)
    (arrived : bundle.delivered l description (readings (H u).history.val.2.2)) :
    bundle.delivered l description (readings (F.output u)) := by
  have low : ar.publicBase ≤ ar.cellBank := (Nat.le_add_right ..).trans (host_order ar).2.1
  intro bit
  have inRange := bit.isLt
  have stored := writer.owned_delivery_word symbols handoff receipt u (bundle.header.siteSlot+bit.val)
    (by omega) (Or.inl (by omega))
  exact (congrArg Fin.val stored).trans (arrived bit)

end TeamContraction

namespace FiniteEvaluator.CubeAllocation

open BorderVNP.Cube RoutingISA Packing Crossing
open CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs DiagonalTallyCellReports

/-- The host scatter writes only in the supplied prefix of each actual cable endpoint.
The complete original interval in its claimed cell therefore survives, including unused
padding and all tally-sidecar positions needed by the native signed report reader. -/
theorem hostImage_bundle_at (ar : CubeArena.Layout) (frame : ℕ) (returned : ℕ → ℕ)
    {D m s n d k b J P₀ origin : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin ar.cells) (aux : N.Site → ℕ)
    (sites : N.Site ↪ Fin s) (edges : N.Edge ↪ Fin m) (ports : P ↪ Fin n)
    (F : Fields s m n ar.cells d k b σ) {x : σ → Bool} {old : Fin J → Fin s} {live : Fin P₀ → Fin n}
    (rep : Represents N cell aux sites edges ports F x) (ids : ∀ c, (F.cells c).val=c.val)
    (room : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (space : ∀ c, suppliedSize N cell c ≤ ar.cellStride)
    {geo : ℕ → ℕ} (hdr : Header frame origin m ar.cells J returned) (img : Image F old live x origin geo)
    (sectionWords : ∀ z, origin ≤ z → z < origin+5*m → returned z=geo z)
    (pointer : returned (frame+72)=ar.hostDirectory)
    (banks : ∀ c<ar.cells, returned (ar.hostDirectory+2*c+1)=ar.cellBank+c*ar.cellStride)
    (c : Fin ar.cells) (l : ReportLayout) (bundle : ReportBundle) (description : ℕ)
    (above : ar.cellBank+c.val*ar.cellStride+suppliedSize N cell c ≤ bundle.header.siteSlot)
    (inside : bundle.header.siteSlot+description ≤ ar.cellBank+c.val*ar.cellStride+ar.cellStride)
    (entry : bundle.delivered l description returned) :
    bundle.delivered l description (OpenSuffix.hostImage frame returned) := by
  let base := ar.cellBank+c.val*ar.cellStride
  let offset := bundle.header.siteSlot-base
  have low : base+suppliedSize N cell c ≤ bundle.header.siteSlot := above
  have high : bundle.header.siteSlot+description ≤ base+ar.cellStride := inside
  have address : bundle.header.siteSlot=base+offset := by dsimp only [offset]; omega
  have ends := host_ends_supplied ar frame returned N cell aux sites edges ports F rep ids room hdr img sectionWords
  intro bit
  have bfit := bit.isLt
  have avoid := host_avoids_private ar frame returned (fun v => suppliedSize N cell v) space
    pointer banks ends c (offset+bit.val) (by omega) (by omega)
  have read := HostScatter.Layout.prefix_outside (HostScatter.Layout.fromFrame frame returned) returned
    (HostScatter.Layout.fromFrame frame returned).count (base+(offset+bit.val)) avoid
  change OpenSuffix.hostImage frame returned (bundle.header.siteSlot+bit.val)=_
  rw [address, Nat.add_assoc]
  exact read.trans (by simpa only [address,Nat.add_assoc] using entry bit)

end FiniteEvaluator.CubeAllocation


namespace TeamContraction

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator Packing Crossing FiniteEvaluator
open CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs DiagonalTallyCellReports

/-- The actual data-writer, published seven-word directory and control-entry return together
transport every bit of a received original site into its physical signed report source. -/
theorem FrozenControlEntry.published_bundle_at {t : SignedTaskArena.Layout} {prog : OpenSuffix.Inputs}
    {frame current control offsets w raw gap origin : ℕ} {dir : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {profile placed out : Memory w} {input written : ℕ → ℕ} {axis : Fin (t.cube.n+1)} {R : ℕ}
    (entry : NativeEntry t.cube frame control axis R input
      (readings (Directory.ISA.publish placed frame raw (dir.directory pp lp))) written)
    {D s n d k b P₀ : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin t.cube.cells) (aux : N.Site → ℕ)
    (sites : N.Site ↪ Fin s) (edges : N.Edge ↪ Fin t.cube.cables) (ports : P ↪ Fin n)
    (F : Fields s t.cube.cables n t.cube.cells d k b σ)
    {x : σ → Bool} {old : Fin dir.entries → Fin s} {live : Fin P₀ → Fin n}
    (controlEntry : FrozenControlEntry t prog frame current control offsets w (fun c => suppliedSize N cell c) written (readings out))
    (rep : Represents N cell aux sites edges ports F x) (ids : ∀ c, (F.cells c).val=c.val)
    (room : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (space : ∀ c, suppliedSize N cell c ≤ t.cube.cellStride)
    (hdr : Header frame origin t.cube.cables t.cube.cells dir.entries (readings profile))
    (image : Image F old live x origin (readings profile))
    (placement : (privateLayout frame origin t.cube.cables t.cube.cells dir.entries dir.description gap).Image
      (readings profile) dir.entries (readings placed))
    (first : frame+112 ≤ raw) (reserve : raw+7*dir.candidates ≤ origin)
    (geoEnd : origin+5*t.cube.cables ≤ t.cube.header.header)
    (l : ReportLayout) (bundle : ReportBundle) (c : Fin t.cube.cells)
    (above : t.cube.cellBank+c.val*t.cube.cellStride+suppliedSize N cell c ≤ bundle.header.siteSlot)
    (inside : bundle.header.siteSlot+dir.description ≤ t.cube.cellBank+c.val*t.cube.cellStride+t.cube.cellStride)
    (arrived : bundle.delivered l dir.description (readings out)) :
    bundle.delivered l dir.description (OpenSuffix.hostImage frame (readings out)) := by
  have kept : CubeAllocation.HostRetention t.cube frame
      (readings (Directory.ISA.publish placed frame raw (dir.directory pp lp))) written (readings out) :=
    ⟨controlEntry.retained.primary,
      fun z hi ne13 ne46 => (controlEntry.retained.lower z hi ne13 ne46).trans (entry.low z hi),
      controlEntry.retained.tables⟩
  have last := kept.header (published_routing_header pp lp placement hdr first reserve)
  apply CubeAllocation.hostImage_bundle_at t.cube frame (readings out) N cell aux sites edges ports F
    rep ids room space last image _ controlEntry.placement.pointer controlEntry.placement.bank c l bundle dir.description
    above inside arrived
  intro z lo hi
  exact (kept.geometry (by omega) z lo (hi.trans_le geoEnd)).trans
    (published_cable_words pp lp placement first reserve z lo hi)

end TeamContraction


namespace RoutingISA.Evaluator.SignedPrep

open DiagonalTallyCellReports DiagonalTallyCellReports.ReportDirectory

/-- Membership of an actual visited original bundle identifies its true receiving team,
also after changing report use flags, tally digits, or physical layout indices. -/
theorem SameReportCells.source_owner {l l' : ReportLayout} {C J : ℕ}
    {cs : List (ReportCell l)} {host : Fin J → Fin C} {payload : Fin J → ReportBundle}
    {team : ℕ} {who bank supply privateWidth : ℕ → ℕ} {digits : ℕ → Fin l'.gadgets → Fin l'.countWidth → Bool}
    (same : SameReportCells cs (sourceCells l' host payload team who bank supply privateWidth digits))
    (j : Fin J) (visited : ∃ c∈cs, (host j).val=c.number) : who (host j).val=team := by
  obtain ⟨c,inList,atCell⟩ := visited
  have member : (host j).val ∈ cs.map ReportCell.number :=
    List.mem_map.mpr ⟨c,inList,atCell.symm⟩
  rw [same.numbers] at member
  obtain ⟨row,arrived,num⟩ := List.mem_map.mp member
  obtain ⟨i,own,rfl⟩ := List.mem_map.mp arrived
  change i=(host j).val at num
  exact num ▸ of_decide_eq_true (List.mem_filter.mp own).2

end RoutingISA.Evaluator.SignedPrep

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator
open private detOfUnsigned from OAI.Fused.B0323x1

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

open DiagonalTallyCellReports DiagonalTallyCellReports.ReportDirectory RoutingISA.Evaluator.SignedPrep

/-- Each actually visited site uses the delivery to its own routed team. The membership
test is read from the computed signed report directory, and the protected memory word
comes from the return on that same team for every original descriptor bit. -/
theorem SharedWriters.owned_report_deliveries (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q)
    (u : Fin (R+1)) {l l' : ReportLayout} {J : ℕ} (description : ℕ) (host : Fin J → Fin ar.cells)
    (packets : Fin J → ReportBundle) {rows : List (ReportCell l)} {templatePackets : Fin J → ReportBundle}
    {who bank supply privateWidth : ℕ → ℕ} {digits : ℕ → Fin l'.gadgets → Fin l'.countWidth → Bool}
    (same : SameReportCells rows (sourceCells l' host templatePackets u.val who bank supply privateWidth digits))
    (ownerAt : ∀ c : Fin ar.cells, who c.val=(owner c.val).val)
    (begins : ∀ j, ar.cellBank ≤ (packets j).header.siteSlot)
    (ends : ∀ j, (packets j).header.siteSlot+description ≤ ar.stop)
    (delivered : ∀ j, (packets j).delivered l description (readings (H (owner (host j).val)).history.val.2.2)) :
    ∀ j, (∃ c∈rows, (host j).val=c.number) →
      (packets j).delivered l description (readings (F.output u)) := by
  intro j visited
  have atTeam : owner (host j).val=u := Fin.ext ((ownerAt _).symm.trans (same.source_owner j visited))
  have arrived := delivered j
  rw [atTeam] at arrived
  exact writer.owned_bundle_at symbols handoff receipt u l (packets j) description (begins j) (ends j) arrived

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalReportDelivery
section
/-! # Complete received original reports on the actual owned control entry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Crossing Packing CellAddresses DiagonalTallyCellReports RoutingISA

/-- All marked words in the routed receiving cell, their physical bank bounds, and the
room for interpreting the header, original factors and native tally sidecar. -/
structure OriginalReportDelivery {D C w teams : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (t : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits)
    (cell : N.Site → Fin C) (hosts : Fin dir.entries → N.Site) (owner : ℕ → Fin teams)
    (issued : Fin teams → Memory w) (report : ReportLayout) (packets : Fin dir.entries → ReportBundle) : Prop where
  cells : C=t.cube.cells
  words : ∀ j, (packets j).delivered report dir.description (readings (issued (owner (cell (hosts j)).val)))
  supplied : ∀ c, suppliedSize N cell c ≤ t.cube.cellStride
  lower : ∀ j, t.cube.cellBank+(cell (hosts j)).val*t.cube.cellStride+suppliedSize N cell (cell (hosts j)) ≤
    (packets j).header.siteSlot
  upper : ∀ j, (packets j).header.siteSlot+dir.description ≤
    t.cube.cellBank+(cell (hosts j)).val*t.cube.cellStride+t.cube.cellStride
  site : ∀ j, (packets j).SiteRoom report w dir.description

/-- Transport the public enumeration to the cube parameter's definitionally indexed cell
type. This preserves the exact numeric addresses and works with controls indexed by the
allocator even when equality of the two rounded cover counts uses a depth equation. -/
theorem OriginalReportDelivery.onCube {D C w teams : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {t : SignedTaskArena.Layout} {dir : Directory.Layout} {N : Network D P bits} {cell : N.Site → Fin C}
    {hosts : Fin dir.entries → N.Site} {owner : ℕ → Fin teams} {issued : Fin teams → Memory w}
    {report : ReportLayout} {packets : Fin dir.entries → ReportBundle}
    (original : OriginalReportDelivery t dir N cell hosts owner issued report packets) :
    OriginalReportDelivery t dir N (Fin.cast original.cells ∘ cell) hosts owner issued report packets := by
  have h := original.cells
  subst C
  exact original

open VPVNP Diagonal.Layout RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator CellAddressCircuit CellAddressPhysical RoutingOutputs
open DiagonalTallyCellReports.ReportDirectory RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open private detOfUnsigned from OAI.Fused.B0323x1

variable {R r time pins link inner n w : ℕ} {Edge : Type} {G : Wiring R r time pins link inner n Edge}
variable {pin : Fin pins → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {dir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)}
variable {H : Fin (R+1) → TeamHistory w} {layout : Fin (R+1) → Pins.Layout}
variable {t : SignedTaskArena.Layout}
variable {issuedDir : Packing.Directory.Layout} {issuedPP issuedLP : ℕ → ℕ × ℕ} {start stride : ℕ}
variable {f : ReturnedDelivery G pin ext L issuedDir issuedPP issuedLP owner start stride H layout}
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {decl : LengthDeclaration t.cube.n t.cube.header.d}
variable {group : Fin t.cube.header.d → Fin (R+1)} {result : TeamRows.Returns (Fin (R+1)) t.cube w}
variable {owners : (Packet t.cube.n t.cube.header.d t.cube.header.blocks → Selector t.cube.n t.cube.K t.cube.h) →
  Fin t.cube.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry t.cube.n t.cube.b t.cube.h t.cube.K t.cube.s → ℕ} {count : ℕ}

/-- The marked-report premise of the actual returned report builder. A visited row's
receiving team is determined by the checked source directory, and the host scatter on
that execution changes only the supplied data before the indicated original report. -/
theorem OriginalReportDelivery.hostImage {D C : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} {cell : N.Site → Fin C} {hosts : Fin dir.entries → N.Site}
    {report : ReportLayout} {packets : Fin dir.entries → ReportBundle}
    (original : OriginalReportDelivery t dir N cell hosts owner (fun u => (H u).history.val.2.2) report packets)
    (u : Fin (R+1)) (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) t.cube.header.blocks t.cube.K t.cube.h decl group)
    (handoff : OwnedHandoff f g src t.cube decl group template id count result)
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owners}
    (observed : ObservedOwned t.cube decl group result owners (f.receivedRows g group) q)
    {l' : ReportLayout} {rows : List (ReportCell report)} {source : Fin dir.entries → ReportBundle}
    {who bank supply privateWidth : ℕ → ℕ} {digits : ℕ → Fin l'.gadgets → Fin l'.countWidth → Bool}
    (same : SameReportCells rows (sourceCells l' (cell ∘ hosts) source u.val who bank supply privateWidth digits))
    (ownerAt : ∀ c : Fin C, who c.val=(owner c.val).val)
    {prog : OpenSuffix.Inputs} {frame current control offsets raw gap origin : ℕ}
    {axis : Fin (t.cube.n+1)} {input written : ℕ → ℕ} {profile placed : Memory w}
    (entry : NativeEntry t.cube frame control axis R input
      (readings (Directory.ISA.publish placed frame raw (dir.directory pp lp))) written)
    {sz np levels keyWidth field portsN : ℕ} {σ : Type} [Fintype σ]
    (aux : N.Site → ℕ) (sites : N.Site ↪ Fin sz) (edges : N.Edge ↪ Fin t.cube.cables) (ports : P ↪ Fin np)
    (F : Fields sz t.cube.cables np C levels keyWidth field σ) {x : σ → Bool} {live : Fin portsN → Fin np}
    (controlEntry : FrozenControlEntry t prog frame current control offsets w
      (fun c => suppliedSize N cell (Fin.cast original.cells.symm c)) written (readings (result.output u)))
    (rep : Represents N cell aux sites edges ports F x) (ids : ∀ c,(F.cells c).val=c.val)
    (room : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^field)
    (hdr : Header frame origin t.cube.cables C dir.entries (readings profile))
    (image : Image F (sites ∘ hosts) live x origin (readings profile))
    (placement : (privateLayout frame origin t.cube.cables C dir.entries dir.description gap).Image
      (readings profile) dir.entries (readings placed))
    (first : frame+112≤raw) (reserve : raw+7*dir.candidates≤origin) (geoEnd : origin+5*t.cube.cables≤t.cube.header.header) :
    ∀ j, (∃ c ∈ rows, (cell (hosts j)).val=c.number) →
      (packets j).delivered report dir.description (OpenSuffix.hostImage frame (readings (result.output u))) ∧
      (packets j).SiteRoom report w dir.description := by
  have equality := original.cells
  subst C
  have begins j : t.cube.cellBank ≤ (packets j).header.siteSlot := by have bound := original.lower j; omega
  have ends j : (packets j).header.siteSlot+dir.description ≤ t.cube.stop := by
    have bound := original.upper j
    have top := Nat.mul_le_mul_right t.cube.cellStride (cell (hosts j)).isLt
    rw [Nat.succ_mul] at top
    change _ ≤ t.cube.cellBank+t.cube.cells*t.cube.cellStride
    omega
  have held := writer.owned_report_deliveries symbols handoff observed u dir.description (cell ∘ hosts) packets
    same ownerAt begins ends original.words
  intro j visited
  refine ⟨?_,original.site j⟩
  exact controlEntry.published_bundle_at entry N cell aux sites edges ports F rep ids room original.supplied hdr image
    placement first reserve geoEnd report (packets j) (cell (hosts j)) (original.lower j) (original.upper j) (held j visited)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalReportParameters
section
/-! # Original description bytes in the receiver's local report layout -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Crossing Packing CellAddresses DiagonalTallyCellReports RoutingISA

/-- Changing the report scanner's other registers preserves each supplied
description, provided the field width and opaque-body capacity agree. -/
theorem OriginalReportDelivery.atReport {D C w teams : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {t t' : SignedTaskArena.Layout} {dir : Directory.Layout} {N : Network D P bits} {cell : N.Site → Fin C}
    {hosts : Fin dir.entries → N.Site} {owner : ℕ → Fin teams} {issued : Fin teams → Memory w}
    {report target : ReportLayout} {packets : Fin dir.entries → ReportBundle}
    (original : OriginalReportDelivery t dir N cell hosts owner issued report packets)
    (arena : t=t') (width : target.fieldWidth=report.fieldWidth) (capacity : target.bodyCap=report.bodyCap) :
    OriginalReportDelivery t' dir N cell hosts owner issued target packets := by
  subst t'
  refine ⟨original.cells,?_,original.supplied,original.lower,original.upper,?_⟩
  · intro j
    simpa only [ReportBundle.delivered,width,capacity] using original.words j
  · intro j
    obtain ⟨body,description,values,marked,padding,translated⟩ := original.site j
    exact ⟨by simpa only [capacity] using body,by simpa only [width,capacity] using description,
      by simpa only [width] using values,marked,padding,translated⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenReportOwnerWords
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Owner words of a returned report on the actual frozen writer -/

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyAllocation DiagonalTallyCellReports FiniteEvaluator
open TeamContraction.ProcessorSlots FragmentRows TeamContraction BorderVNP.Cube TypedTaskBuilder

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {m : Memory w}
    (V : ReportsThrough pub mac reg m) (a : SignedTaskArena.Layout)
    {R team base offsets ctl live ports bundles bits description : ℕ}
    (owner : Fin bundles → Fin a.cube.cells) (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {l : ReportLayout} {q : ReportCursor} {cs : List (ReportCell l)} {banks : CellBanks.Layout}
local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "H" => a.openInputs team base offsets ctl live ports bundles bits owner header
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)
local notation3 (prettyPrint := false) "cols" => a.controlRows team head offsets ctl live ports

/-- On this team's actual proposed report, the control pointer still addresses the frozen control vector
and every emitted owner word is the one written by the original native directory program. -/
theorem ReportsThrough.frozenNativeOwners {axis : Fin (a.cube.n+1)} {nativeControl : ℕ}
    {input original written : ℕ → ℕ} {supply : Fin a.cube.cells → ℕ}
    (native : NativeEntry a.cube base nativeControl axis R input original written)
    (who : ℕ → ℕ) (selected : ∀ c : Fin a.cube.cells,
      (a.cube.receivingOwner base axis R input c.val).val=who c.val)
    (frozen : FrozenControlEntry a H base head ctl offsets w supply written (readings m))
    (room : a.OpenRoom base offsets ctl live ports bundles (2^bits) w)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after banks l cs q) (bankStart : banks.bankStart=a.cube.cellBank)
    {fit : (f).Fits w (readings V.reports.val.2.2)} {cells : a.fragments.cells=(f).cells}
    (e : SparseEmission a f V.reports.val.2.2 fit cells) :
    readings V.reports.val.2.2 (head+92)=ctl ∧
      ∀ c : Fin a.cube.cells, (cols).owner (readings e.output) c.val=who c.val := by
  have same := frozen.frame
  subst base
  obtain ⟨_,_,image⟩ := native.image
  obtain ⟨hh,lab,gw,ow,pair,host,_,_⟩ := a.cube.writer_order
  have low := a.open_table_order
  have primary := room.primary
  have endCtl := room.controlEnd
  have afterFrame := frozen.frameEnd
  have opened := ((OpenSuffix.run _ frozen.ready).sound V.controls.property).2
  have keep (x : ℕ) (inBanks : x<a.cube.cellBank) (n35 : x≠head+35) (n90 : x≠head+90) :
      readings V.reports.val.2.2 x=readings m x := by
    have chart := seed.framePointer
    have saved := ScheduleClock.report_return_before_cells seed alloc V.reports
      (x:=x) (bankStart ▸ inBanks) (chart ▸ n35)
    exact (congrArg Fin.val saved).trans ((congrFun opened x).trans
      (a.open_image_low owner header frozen.placement x inBanks n90))
  have ptr := (keep (head+92) (by omega) (by omega) (by omega)).trans frozen.controlWord
  refine ⟨ptr,fun c => ?_⟩
  let x := a.cube.hostDirectory+2*c.val
  have hc := c.isLt
  have inside : x<a.cube.cellBank := by dsimp only [x]; omega
  have order := a.sparse_order room.cells
  have control : (f).control=ctl := ptr
  have emitted := e.original x (by rw [control]; dsimp only [x]; omega)
    (.inl (inside.trans_le (order.1.trans order.2.1)))
  have keepOwner := keep x inside (by dsimp only [x]; omega) (by dsimp only [x]; omega)
  have originalOwner := (image.hostRows c.val hc).1
  rw [Nat.mul_comm c.val 2] at originalOwner
  have table := frozen.retained.tables x (by dsimp only [x]; omega) (by dsimp only [x]; omega)
  exact emitted.trans (keepOwner.trans (table.trans (originalOwner.trans (selected c))))

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedBundleBankRoom
section
/-! # The two original-bundle banks following the selected signed cell packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open CellPacketGeometry Packing.RoutingOutputs GeometryAdvice TerminalCells

/-- The original-bundle payloads and their inverse ranks begin after every
word of the signed cell packet. The next arena can start at the real geometry
allocation's stop. This bounds all three sort regions at the same word
width used by the actual output instruction. -/
theorem signed_bundle_bank_room (fresh reserve gates cables cells originals live p d depth field w : ℕ) :
    let ordinary := signedGridOutputCount cables cells originals live 37 (Total p d)
    let outputs := ordinary+(2^depth+2^depth)
    let dest := Allocation.dest fresh reserve gates outputs field
    let ctrl := controlsBase dest cables cells originals live
    let start := packetBase dest cables cells originals live 37
    let payload := start+Total p d
    let inverse := payload+2^depth
    let next := Allocation.stop fresh reserve gates outputs field w
    next < 2^w →
      start=ctrl+37 ∧ payload=dest+ordinary ∧ inverse+2^depth=dest+outputs ∧
      ctrl+37 ≤ next ∧ payload+2^depth ≤ next ∧ inverse+2^depth ≤ next ∧
      start+2^p < 2^w ∧ 2^d ≤ 2^w ∧ start+Total p d < 2^w ∧ 2^depth ≤ 2^w := by
  intro ordinary outputs dest ctrl start payload inverse next fit
  have last : dest+outputs ≤ next := by
    change dest+outputs ≤ dest+outputs+_+_
    omega
  have packet : payload=dest+ordinary := by
    dsimp only [payload,start,ordinary,signedGridOutputCount,packetBase,controlsBase,bases,count]
    omega
  have endBanks : inverse+2^depth=dest+outputs := by dsimp only [inverse,outputs]; omega
  have positive : 0<(2:ℕ)^depth := by positivity
  have pubPositive : 0<(2:ℕ)^p := by positivity
  have descPositive : 0<(2:ℕ)^d := by positivity
  have ranks : inverse=payload+2^depth := rfl
  have total : start+((2^p+2^p)+(2^d+2^d))=payload := rfl
  have history : start=ctrl+37 := rfl
  omega

open RoutingISA.SignedTaskArena

/-- The real output offsets fill the open cell scanner's entire address
rectangle, including both original-bundle banks. Its only later allocation
bound is the task's own end, supplied by the selected signed task range. -/
theorem openRoom_of_appended_banks (t : Layout)
    (frame fresh reserve gates originals live p d depth field w chunks : ℕ) :
    let ordinary := signedGridOutputCount t.cube.cables t.cube.cells originals live 37 (Total p d)
    let outputs := ordinary+(2^depth+2^depth)
    let dest := Allocation.dest fresh reserve gates outputs field
    let ptr := bases dest t.cube.cables t.cube.cells originals
    let ctrl := controlsBase dest t.cube.cables t.cube.cells originals live
    let start := packetBase dest t.cube.cables t.cube.cells originals live 37
    let dirs := GeometryDirectories.published start p d (t.cube.cells+1) chunks ctrl (Total p d) depth
    let next := Allocation.stop fresh reserve gates outputs field w
    frame+112 ≤ fresh → t.cube.header.header = next → next<2^w →
      t.p.bundlePayload = dirs.bundlePayload → t.p.bundleInverse = dirs.bundleInverse →
      t.cube.cells+6*originals+t.cube.cells ≤ 2^depth → t.cube.cells ≤ t.p.report.cells →
      originals ≤ t.p.report.bundles → t.before.limit < 2^w →
      t.OpenRoom frame ptr.ends ctrl ptr.livePairs live originals (2^depth) w := by
  intro ordinary outputs dest ptr ctrl start dirs next low head stop first second markers cells bundles top
  have room := signed_bundle_bank_room fresh reserve gates t.cube.cables t.cube.cells originals live p d depth field w stop
  have after : fresh ≤ dest := by dsimp only [dest,Allocation.dest,Allocation.temp]; omega
  have address : ctrl+37 ≤ t.cube.header.header := head.symm ▸ room.2.2.2.1
  have host : t.cube.header.header ≤ t.cube.hostDirectory := by
    obtain ⟨_,_,_,_,_,_,_,_⟩ := t.cube.writer_order
    omega
  have crop : dest ≤ ptr.ends ∧ ptr.ends+2*t.cube.cables+t.cube.cells ≤ ctrl ∧
      dest ≤ ptr.livePairs ∧ ptr.livePairs+2*live+t.cube.cells ≤ ctrl := by
    dsimp only [ctrl,ptr,controlsBase,bases]
    omega
  have bank := t.open_table_order.1
  have lower := low.trans after
  have roomP : t.p.bundlePayload+2^depth ≤ t.cube.header.header := by
    rw [first,head]
    exact room.2.2.2.2.1
  have roomI : t.p.bundleInverse+2^depth ≤ t.cube.header.header := by
    rw [second,head]
    exact room.2.2.2.2.2.1
  exact ⟨by omega,by omega,by omega,by omega,by omega,address,roomP,roomI,markers,cells,bundles,top⟩

end PackedHistoryCircuit.Retained

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenPacketNumerals
section
/-! # Numerical operands of the selected signed cell-packet emitter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Epoch TeamScales Packing DeckGrid Packing.Inherited FrozenTape
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open EnrichedOuter ExternalSew CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.LiveWords
open CellPacketGeometry.SiteWords CellSparse.Packet GeometryAdvice TerminalCells
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}

/-- The printed scalar widths of the signed packet on a chosen length. Here
`header` is the bit width used by the original opaque factor descriptors. -/
structure FrozenPacketNumerals (e : PaidIdentity K D m) (number : e.Entry → ℕ)
    (gadgets header word scalar mass : ℕ) : Prop where
  operands : scalar < 2^word
  counts : 15*mass+gadgets*word ≤ 2^word
  tags : ProgramSchemas.signedTagCapacity (e:=e) < 2^word
  paid : BoxRoster.paidWordLimit e < 2^word
  three : 3 < 2^word
  scalarIDs : ∀ t, number t < 2^word
  gadgetCount : gadgets < 2^word
  headerWidth : header < 2^word

variable {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- All scalar, record-operand and report-count budgets hold simultaneously
for the actual schedule, before choosing a candidate, frozen history or team.
The same assertion applies at every extension of the short history width. -/
theorem JointSchedule.eventually_frozen_packet_numerals (b : JointSchedule s E deg Q A B j)
    (headerFactor gadgets : ℕ) (number : e.Entry → ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let length := S.publicProgramFactor^(epochs s.τ n)*initialMass (D:=D) n r d (TeamScales.width n s.α) headerFactor
      let birth := max 2 (max (TeamScales.width n s.α) (seedBoxCapacity n r (Fintype.card (Cube D)) d
        (Fintype.card (Direction (Fintype.card (Cube D))))))
      let coefficient := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
      let scalar := max (15*length) (boundary S (d+1) (epochs s.τ n)).sites +
        max (max birth (coefficient*(length+1))) (max 1 (15*length))+1
      ∀ w ≥ 60*logWidth r n, FrozenPacketNumerals e number gadgets (headerFactor*logWidth r n) w scalar length := by
  filter_upwards [b.eventually_frozen_operand_room headerFactor number,
    b.eventually_signed_count_room headerFactor gadgets,
    eventually_ge_atTop (1+headerFactor+gadgets+ProgramSchemas.signedTagCapacity (e:=e))] with n fields counts hn
  intro r d length birth coefficient scalar w ext
  have hr : 1 ≤ r := stretch_one ..
  have nbits : n < 2^(logWidth r n) := Nat.size_le.mp (CellMacro.Generator.size_le_logWidth n r hr)
  have hc : 2^(logWidth r n) ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
  have kfit : headerFactor < 2^(logWidth r n) := by omega
  have header : headerFactor*logWidth r n < 2^w := by
    have hh : headerFactor*logWidth r n < 2^(logWidth r n)*2^(logWidth r n) :=
      Nat.mul_lt_mul_of_lt_of_le kfit Nat.lt_two_pow_self.le (Nat.two_pow_pos _)
    exact hh.trans_le (by rw [←pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨operand,paid,three,ids⟩ := fields w ext
  exact ⟨operand,counts w ext,by omega,paid,three,ids,by omega,header⟩

variable {start T cells live short native H E₁ A₁ hooks : ℕ}
    {seed : Format} {dir : Directory.Layout} {count : dir.entries=(fan S)^T*dir.sites}
    {number : e.Entry → ℕ} {scalar mass head : ℕ}

set_option maxRecDepth 5000 in
/-- The operands of the public ordered source, including the spare cell and
all printed paid lookup tables. The two address bounds use the actual
allocation of the complete frame containing the final bundle sort banks. -/
theorem SignedPacketInputBounds.emitter_words
    (input : SignedPacketInputBounds S start T cells live short native H E₁ A₁ hooks seed dir count number)
    (numbers : FrozenPacketNumerals e number hooks head native scalar mass)
    (pos : 0 < (boundaryShape S start T).sites) (fragments cables : ℕ)
    (fragmentCount : fragments=2*(boundaryShape S start T).edges+6*live)
    (cableCount : cables=(boundaryShape S start T).edges+4*live) :
    let boxes := scheduledBoxes dir count number pos
    let source := (ProgramSchemas.epoch S start short seed T).schema.append (Sewn.schema fragments short)
    let lastTape := FinalTies.tieSchema cables live native
    let cap := ProgramSchemas.signedTagCapacity (e:=e)
    let report := FinalReports.Spare.reports (C:=cells) (g:=hooks) (digits:=native) (E:=Fin dir.entries)
    let priv := FinalReports.Spare.priv (C:=cells) (g:=hooks) (digits:=native) (E:=Fin dir.entries)
    ∀ (sh : ∀ j, (source.tags j).length≤cap) (th : ∀ j, (lastTape.tags j).length≤cap),
      let tpl := template source lastTape boxes sh th priv report
      tpl.recordDepth ≤ native ∧ (∑ i, (boxes i).length)<2^native ∧
        source.rows.length+lastTape.rows.length<2^native ∧ cap<2^native ∧ 3<2^native ∧
        (∀ i v, v∈boxWords (boxes i) → v<2^native) ∧
        (∀ c, (report c).length < 2^native) ∧ (∀ c r, r ∈ report c → r.length<2^native) ∧
        ∀ fresh reserve gates depth,
          let ordinary := signedGridOutputCount cables cells dir.entries live 37
            (Total tpl.publicDepth tpl.chunkDepth)
          let outputs := ordinary+(2^depth+2^depth)
          let dest := Allocation.dest fresh reserve gates outputs native
          let start := Retained.packetBase dest cables cells dir.entries live 37
          Allocation.stop fresh reserve gates outputs native native < 2^native →
            start+2^tpl.publicDepth < 2^native ∧ 2^tpl.chunkDepth ≤ 2^native ∧ head < 2^native := by
  subst fragments cables
  let shape := boundaryShape S start T
  intro boxes source lastTape cap report priv sh th tpl
  obtain ⟨_,_,_,_,sh₀,th₀,small,_,length,_,_,records,_,_⟩ := input pos
  have rows : source.rows.length+lastTape.rows.length<2^native := by
    simp only [roster,List.length_append,List.length_map,List.length_finRange,List.length_cons,List.length_nil] at length
    change shape.sites+1+source.rows.length+lastTape.rows.length < 2^native at length
    omega
  have tags : tpl.recordDepth ≤ native := records
  have reportFit := FinalReports.Spare.packet_lengths (C:=cells) (E:=Fin dir.entries) numbers.gadgetCount
    (Nat.lt_two_pow_self (n:=native))
  refine ⟨tags, (scheduledBoxes_count dir count number pos).trans_lt small,
    rows,numbers.tags,numbers.three,scheduledBoxes_literal_words dir count number pos numbers.paid numbers.three numbers.scalarIDs,
    reportFit.1,reportFit.2,?_⟩
  intro fresh reserve gates depth ordinary outputs dest start stopped
  have address := Retained.signed_bundle_bank_room fresh reserve gates (shape.edges+4*live) cells dir.entries live
    tpl.publicDepth tpl.chunkDepth depth native native stopped
  exact ⟨address.2.2.2.2.2.2.1,address.2.2.2.2.2.2.2.1,numbers.headerWidth⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenPacketDirectories
section
/-! # Fixed descriptor and original-bundle addresses of the signed geometry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited Packing.BankPacket Packing.Word FrozenTape LiveWords SiteWords

variable {a C cap d t : ℕ} {R B U V E Orig : Type}
variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))

/-- The native descriptor range uses the static number of chunk labels.
Every possible geometry, field assignment and anchored row order has exactly
this many reference rows, including the real spare-cell reservations. -/
theorem directory_reference_count (args : E → ℕ) (x : Pins R B d → Bool) (y : Pins U V t → Bool)
    (cells : Fin a → Fin C) (off box : Fin a → ℕ)
    (ptr : Orig → (template S L boxes sh lh priv rep).Fields) :
    ((directory S L boxes sh lh priv rep args x y cells off box).referenceRows ptr).length =
      (template S L boxes sh lh priv rep).chunkLabels.length := by
  let T := template S L boxes sh lh priv rep
  let labels := cellOf S L x y cells
  let words := fun i => scalarArgs (cap := cap) S L x y off box ((roster a S L).get i)
  let G := T.directory labels args words
  have h := (T.chunkLabels_eval labels args words ptr).trans ((G.regroup_owners (anchor S L x y) ptr).symm)
  simpa only [directory,G,T,labels,words,List.length_map] using (congrArg List.length h).symm

end CellPacketGeometry.History

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open CellPacketGeometry LiveWords RoutingISA.SignedTaskArena Packing.RoutingOutputs GeometryAdvice
open Retained

variable {E I Orig : Type} {slots cells : ℕ} (tpl : Template E I Orig slots (cells+1))
    (origin cables originals live bundleBits : ℕ)

/-- The fixed native directory of the two signed geometry sorts and both
appended bundle banks. The descriptor stream includes its spare receiver.
The 37 controls and the six-word bundle reader count the real receivers. -/
def frozenPacketDirectories : GeometryDirectories :=
  GeometryDirectories.published (packetBase origin cables cells originals live 37)
    tpl.publicDepth tpl.chunkDepth (cells+1) tpl.chunkLabels.length
    (controlsBase origin cables cells originals live) (Total tpl.publicDepth tpl.chunkDepth) bundleBits

local notation3 (prettyPrint := false) "dirs" => frozenPacketDirectories tpl origin cables originals live bundleBits
local notation "start" => packetBase origin cables cells originals live 37
local notation3 (prettyPrint := false) "ordinary" =>
  TerminalCells.signedGridOutputCount cables cells originals live 37 (Total tpl.publicDepth tpl.chunkDepth)

/-- All five bases are positions in the one fixed output of the signed
terminal. The two bundle arrays follow the ordinary emitter consecutively. -/
theorem frozenPacketDirectories_locations :
    (dirs).sorted=descriptorBank start tpl.publicDepth ∧ (dirs).padded=2^tpl.chunkDepth ∧
    (dirs).stops=cells+1+3*tpl.chunkLabels.length ∧ (dirs).bundlePayload=origin+ordinary ∧
    (dirs).bundleInverse=origin+ordinary+2^bundleBits := by
  refine ⟨rfl,rfl,rfl,?_,?_⟩ <;>
    dsimp only [frozenPacketDirectories,GeometryDirectories.published,TerminalCells.signedGridOutputCount,
      controlsBase,bases,count] <;> omega

/-- The raw ordinal of each of the two sort markers has the exact rank-bank
address consumed by the native task. The rank of a spare-cell marker is not
used by any of the real receivers. -/
theorem frozenPacketDirectories_markers (c : Fin cells) :
    let room := tpl.sort_rooms.2.1
    (dirs).sorted+(dirs).padded+c.val = descriptorBank start tpl.publicDepth+2^tpl.chunkDepth+
      (Markers.start room c.castSucc).val ∧
    (dirs).sorted+(dirs).padded+((dirs).stops+c.val)=descriptorBank start tpl.publicDepth+2^tpl.chunkDepth+
      (Markers.stop room c.castSucc).val ∧ (dirs).stops+cells≤(dirs).padded := by
  intro room
  obtain ⟨first,last,fit⟩ := GeometryDirectories.published_markers start tpl.publicDepth
    (controlsBase origin cables cells originals live) (Total tpl.publicDepth tpl.chunkDepth) bundleBits c.castSucc room
  exact ⟨first,last,(Nat.add_le_add_left (Nat.le_succ _) _).trans fit⟩

/-- A readback of the physical inverse permutation gives the two bounds used
by the task builder for every real cell. The start and exclusive stop in each
read use the spare-inclusive order of the actual descriptor sort. -/
theorem frozenPacketDirectories_of_inverse (mem : ℕ → ℕ)
    (rank : ∀ i : Fin (2^tpl.chunkDepth),
      mem (descriptorBank start tpl.publicDepth+(2^tpl.chunkDepth+i.val)) < 2^tpl.chunkDepth) :
    (dirs).MarkerBounds cells mem := by
  have h := tpl.sort_rooms.2.1
  rw [CellPacketGeometry.Schema.coords_length] at h
  have span : cells ≤ (dirs).stops ∧ (dirs).stops+cells ≤ (dirs).padded := by
    change cells ≤ cells+1+3*tpl.chunkLabels.length ∧ cells+1+3*tpl.chunkLabels.length+cells ≤ 2^tpl.chunkDepth
    omega
  refine ⟨span,fun c hc => ?_⟩
  let cell : Fin cells := ⟨c,hc⟩
  obtain ⟨a,b,_⟩ := frozenPacketDirectories_markers tpl origin cables originals live bundleBits cell
  change mem ((dirs).sorted+(dirs).padded+cell.val) < (dirs).padded ∧ mem ((dirs).sorted+(dirs).padded+((dirs).stops+cell.val)) < (dirs).padded
  have read (i : Fin (2^tpl.chunkDepth)) :
      mem (descriptorBank start tpl.publicDepth+2^tpl.chunkDepth+i.val) < 2^tpl.chunkDepth :=
    (congrArg mem (Nat.add_assoc (descriptorBank start tpl.publicDepth) (2^tpl.chunkDepth) i.val)).le.trans_lt (rank i)
  rw [a,b]
  exact ⟨read _,read _⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenOpenRoom
section
/-! # The whole receiving-cell scanner fits the selected signed task -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

/-- Both the end of the public geometry and the quota for the receiving
calls precede the reader's measured end address in this layout. -/
theorem Layout.open_limits {t : Layout} {w u v k : ℕ} (high : t.endAddress w u v k < 2^w) :
    t.cube.header.header < 2^w ∧ t.before.limit < 2^w := by
  have after : t.before.limit ≤ t.after.start := by
    change t.before.limit ≤ t.before.limit+3*t.cube.cells+7*t.cube.cells+
      t.p.scratchStride*t.cube.cells+t.p.burstStride*t.cube.cells
    omega
  have before : t.before.start ≤ t.before.limit := by rw [t.before.footprint]; omega
  have fresh : t.after.start ≤ t.after.fresh := by rw [t.after.footprint]; omega
  have endFit : t.tallyBits < 2^w := by
    unfold Layout.endAddress Layout.entry Layout.valuation DiagonalResidueRAM.gateBase at high
    omega
  have localFit : t.after.fresh ≤ t.tallyBits := by
    unfold Layout.tallyBits DiagonalTallyAllocation.AfterTasks.localBase
    omega
  have bound := (after.trans (fresh.trans localFit)).trans_lt endFit
  exact ⟨(t.open_table_order.1.trans (t.open_table_order.2.2.trans before)).trans_lt bound,bound⟩

end RoutingISA.SignedTaskArena

namespace Diagonal

open Branch Crossing Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena TeamContraction TeamContraction.ProcessorSlots
open GeometryAdvice CellPacketGeometry CellPacketGeometry.LiveWords Packing.RoutingOutputs PackedHistoryCircuit.Retained
open scoped Classical BorderVNP.Epoch.Cube
set_option maxRecDepth 5200
set_option maxHeartbeats 1800000

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)
    {Entry I O : Type} {slots C : ℕ} (tpl : Template Entry I O slots (C+1))

/-- On the same frozen gate ceiling and static spare-inclusive descriptor
template, the scheduled signed task supplies the real receiving program's
frame, cable endpoints, live-pair and control blocks and both complete
marked original-bundle banks. The only numerical premise from the reader
is its already measured final end address. -/
theorem JointSchedule.frozenSignedTask_openRoom (n l size headerFactor profile ceiling field : ℕ)
    (initial : StartupArena) (dir : Directory.Layout) (u v gates : ℕ) :
    let r := stretch b.ρ n
    let R := b.physical.teamsPred n+1
    let W := b.physical.word n
    let start := CoverScale.initialDepth (Epoch.Cube D) r n
    let T := epochs s.τ n
    let V := CoverScale.sites (Epoch.Cube D) start
    let cables := (boundary S start T).edges+4*(R*V)
    let originals := (epochCopies S)^T*V
    let live := R*V
    let depth := BottomReports.BundleSort.markedDepth C originals
    let ordinary := PackedHistoryCircuit.TerminalCells.signedGridOutputCount cables C originals live 37 (Total tpl.publicDepth tpl.chunkDepth)
    let outputs := ordinary+(2^depth+2^depth)
    let fresh := initial.next+7*dir.candidates
    let dest := Allocation.dest fresh profile ceiling outputs field
    let dirs := SeedPlan.frozenPacketDirectories tpl dest cables originals live depth
    let task := b.frozenSignedTask cube n l size headerFactor initial dir profile ceiling outputs field dirs
    let ptr := bases dest cables C originals
    let ctrl := controlsBase dest cables C originals live
    ( (Epoch.Cube D → Deck (EnrichedOuter.depth S start T+1)) ≃ Fin C ) →
    task.endAddress W u v gates < 2^W →
      task.OpenRoom initial.frame ptr.ends ctrl ptr.livePairs live originals (2^depth) W := by
  intro r R W start T V cables originals live depth ordinary outputs fresh dest dirs task ptr ctrl cellNumber high
  have census : CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)=C :=
    (Fintype.card_congr cellNumber).trans (Fintype.card_fin _)
  have cells : task.cube.cells=C := census
  have edges : task.cube.cables=cables := rfl
  have direct := openRoom_of_appended_banks task initial.frame fresh profile ceiling originals live
    tpl.publicDepth tpl.chunkDepth depth field W tpl.chunkLabels.length
  dsimp only at direct
  rw [cells,edges] at direct
  have low : initial.frame+112 ≤ fresh := by
    dsimp only [fresh,StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]
    omega
  have room := Layout.open_limits high
  have head : task.cube.header.header=Allocation.stop fresh profile ceiling outputs field W := rfl
  have stop : Allocation.stop fresh profile ceiling outputs field W < 2^W := head ▸ room.1
  refine direct low head stop rfl rfl (Nat.le_pow_clog (by decide : 1<2) _) ?_ le_rfl room.2
  change C ≤ task.cube.cells
  exact cells.ge

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenDirectoryExtent
section
/-! # Extent of the five directory fields in the signed geometry output -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open CellPacketGeometry LiveWords Packing.RoutingOutputs Retained

/-- The descriptor-bank base, its two size fields, and both appended bundle
bank bases fit within the output extent of the frozen packet. -/
theorem frozenPacketDirectories_extent {E I Orig : Type} {slots cells : ℕ}
    (tpl : Template E I Orig slots (cells+1)) (origin cables originals live bundleBits : ℕ) :
    let dirs := frozenPacketDirectories tpl origin cables originals live bundleBits
    let outputs := TerminalCells.signedGridOutputCount cables cells originals live 37
      (Total tpl.publicDepth tpl.chunkDepth)+(2^bundleBits+2^bundleBits)
    dirs.sorted ≤ origin+outputs ∧ dirs.padded ≤ origin+outputs ∧
      dirs.stops ≤ origin+outputs ∧ dirs.bundlePayload ≤ origin+outputs ∧ dirs.bundleInverse ≤ origin+outputs := by
  dsimp only
  obtain ⟨sorted,padded,stops,payload,inverse⟩ := frozenPacketDirectories_locations tpl origin cables originals live bundleBits
  have packet : packetBase origin cables cells originals live 37+Total tpl.publicDepth tpl.chunkDepth =
      origin+TerminalCells.signedGridOutputCount cables cells originals live 37 (Total tpl.publicDepth tpl.chunkDepth) := payload
  have marker : cells+1+3*tpl.chunkLabels.length ≤ 2^tpl.chunkDepth :=
    (Nat.le_add_right _ (cells+1)).trans (Nat.le_pow_clog (by decide : 1 < 2) _)
  rw [sorted,padded,stops,payload,inverse]
  let ordinary := TerminalCells.signedGridOutputCount cables cells originals live 37 (Total tpl.publicDepth tpl.chunkDepth)
  have extend : origin+ordinary ≤ origin+(ordinary+(2^bundleBits+2^bundleBits)) :=
    Nat.add_le_add_left (Nat.le_add_right _ _) _
  have prim : descriptorBank (packetBase origin cables cells originals live 37) tpl.publicDepth ≤ origin+ordinary := by
    rw [←packet]
    exact Nat.add_le_add_left (Nat.le_add_right _ _) _
  have pad : 2^tpl.chunkDepth ≤ origin+ordinary := by
    rw [←packet]
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))
  refine ⟨prim.trans extend,pad.trans extend,(marker.trans pad).trans extend,extend,?_⟩
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_add_right _ _) _) _

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedLocatedWriterRoom
section
/-! # Writer address bounds for the selected seven-word directory and signed packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Packing Packing.RoutingOutputs PackedHistoryCircuit.TerminalCells RoutingISA GeometryAdvice

/-- The appended output word count covers every routing operand, including
the control prefix read on the local dictionary branch. The same frontier
bounds every candidate and its full native cell stride. -/
theorem SelectedRawWriterRoom.located_writer_fields {ar : CubeArena.Layout} {dir : Directory.Layout}
    {w X next profile gates outputs field : ℕ}
    (room : SelectedRawWriterRoom ar dir w X next profile gates outputs field)
    (pack depth : ℕ) (words : outputs=signedGridOutputCount ar.cables ar.cells dir.entries (dir.teams*dir.sites) 37 pack+
      (2^depth+2^depth)) (short : dir.description≤dir.literal) :
    let origin := Allocation.dest (next+7*dir.candidates) profile gates outputs field
    let control := controlsBase origin ar.cables ar.cells dir.entries (dir.teams*dir.sites)
    let table := bases origin ar.cables ar.cells dir.entries
    control+37≤ar.header.header ∧
      Directory.ISA.wordBound (Directory.ISA.placementBound dir table.privatePairs table.livePairs ar.cellStride)<2^w := by
  intro origin control table
  have prefixSize : ar.cables*3+count ar.cables ar.cells dir.entries (dir.teams*dir.sites)+
      (ar.cells+(dir.entries+ar.cells)+37)≤outputs := by
    rw [words]
    unfold signedGridOutputCount
    have positive : 0<(2:ℕ)^depth := by positivity
    omega
  have frontier : control+37≤origin+outputs := by
    dsimp only [control,controlsBase,bases,count] at *
    omega
  have top := congrArg CubeHeaderInstall.Inputs.header room.template
  change ar.header.header=Allocation.stop (next+7*dir.candidates) profile gates outputs field w at top
  refine ⟨frontier.trans ?_,room.placement short prefixSize _ le_rfl⟩
  rw [top]
  change origin+outputs ≤ origin+outputs+_+_
  omega

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPrefixFinishCalibration
section
/-! # The physical directories and word sizes used after the signed calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open GeometryAdvice Packing.RoutingOutputs CellPacketGeometry TerminalCells
open TeamContraction.ProcessorSlots RoutingISA RoutingISA.SignedTaskArena

/-- In the public geometry output the primary descriptor sort follows the
37 scalar controls. Both fit before the routed packet bank, including the
entire padded primary payload. -/
theorem signed_finish_directories (t : Layout) (A : StartupArena)
    (candidates reserve gates originals live p d depth field w chunks : ℕ) :
    let fresh := A.next+7*candidates
    let ordinary := signedGridOutputCount t.cube.cables t.cube.cells originals live 37 (Total p d)
    let outputs := ordinary+(2^depth+2^depth)
    let dest := Allocation.dest fresh reserve gates outputs field
    let ctl := controlsBase dest t.cube.cables t.cube.cells originals live
    let start := packetBase dest t.cube.cables t.cube.cells originals live 37
    let dirs := GeometryDirectories.published start p d (t.cube.cells+1) chunks ctl (Total p d) depth
    t.cube.header.header = Allocation.stop fresh reserve gates outputs field w →
      t.p.sorted = dirs.sorted → t.p.padded = dirs.padded → t.cube.cells ≤ t.p.report.cells →
      t.SparsePlacement A.frame ctl ∧ t.p.sorted+t.p.padded ≤ t.cube.header.packetBase ∧
        ctl+37 ≤ t.cube.header.packetBase := by
  intro fresh ordinary outputs dest ctl start dirs base sorted padded cells
  have frame : A.frame+112 ≤ fresh := by
    dsimp only [fresh,StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]
    omega
  have left : fresh ≤ dest := by dsimp only [dest,Allocation.dest,Allocation.temp]; omega
  have lower : dest ≤ ctl := by dsimp only [ctl,controlsBase,bases]; omega
  have low : A.frame+112 ≤ ctl := frame.trans (left.trans lower)
  have row : start=ctl+37 := rfl
  have spread : t.p.sorted=start+(2^p+2^p) ∧ t.p.padded=2^d := ⟨sorted,padded⟩
  have region : start+((2^p+2^p)+(2^d+2^d))=dest+ordinary := by
    dsimp only [ordinary,start,signedGridOutputCount,packetBase,controlsBase,bases,count,Total]
    omega
  have high : dest+ordinary ≤ t.cube.header.header := by
    calc
      dest+ordinary ≤ dest+outputs := Nat.add_le_add_left (Nat.le_add_right ..) _
      _ ≤ t.cube.header.header := by
        rw [base]
        change dest+outputs ≤ dest+outputs+_+_
        omega
  have head : t.cube.header.header ≤ t.cube.header.packetBase := by
    unfold CubeHeaderInstall.Inputs.packetBase; omega
  have bank := t.open_table_order.1
  have split : ctl+37 ≤ t.p.sorted := by rw [spread.1,row]; exact Nat.le_add_right ..
  have full : t.p.sorted+t.p.padded ≤ t.cube.header.header := by
    apply le_trans _ (region.le.trans high)
    rw [spread.1,spread.2]; omega
  have below : ctl+37 ≤ t.cube.header.header := split.trans ((Nat.le_add_right ..).trans full)
  exact ⟨⟨low,(low.trans (Nat.le_add_right ..)).trans split,Or.inl split,below.trans bank,full.trans bank,cells⟩,
    full.trans head,below.trans head⟩

end PackedHistoryCircuit.Retained

namespace RoutingISA.SignedTaskArena

open BorderVNP.Cube BorderVNP.Cube.Padding.Banks DiagonalTallyAllocation
open FiniteEvaluator VPVNP.BurstRAM

/-- The physical parameters allocate a full machine word for every count and
exactly the scalar argument width for every cube table. The vertex count seen
by the lookup is bounded by the complete enumeration reserved in this arena. -/
theorem physical_finish_widths (arena : CubeArena.Layout) (dirs : GeometryDirectories)
    (n bundles marked params exponentWidth gadgets w fieldWidth bodyCap frame ctl : ℕ)
    (id : TableEntry arena.n arena.b arena.h arena.K arena.s → ℕ)
    (pub : Arg → Word w) (owner : Fin arena.header.d → ℕ) (team demand : ℕ)
    (data : Data arena.n arena.header.d arena.header.blocks arena.b arena.h arena.K arena.s) :
    let task : Layout := ⟨arena,id,physicalParameters arena dirs n bundles marked params exponentWidth gadgets w fieldWidth bodyCap⟩
    (reportLayout task.before task.after frame ctl params fieldWidth bodyCap arena.stop).countWidth = w ∧
      Tally.argumentWidth arena.n arena.b arena.h arena.K arena.s = task.p.report.cubeWidth ∧
      (gadgetLookup task pub owner team demand data).frame.count ≤ task.p.report.vertices :=
  ⟨rfl,rfl,CubeAllocation.team_count arena data.axis owner team⟩

/-- The high-water word bounds the team number and the report dimension,
including a team with an empty actual vertex enumeration. -/
theorem Layout.finish_word_room (t : Layout) {w u v k : ℕ} (fit : t.endAddress w u v k < 2^w) :
    0 < w ∧ t.dim < 2^w ∧ t.cube.teams < 2^w ∧ t.before.limit < 2^w := by
  have teams : t.cube.teams ≤ t.cube.hostDirectory+2*t.cube.cells := by
    unfold CubeArena.Layout.hostDirectory CubeArena.Layout.pairDirectory CubeArena.Layout.ownerBase; omega
  have before := (teams.trans t.open_table_order.2.1).trans t.open_table_order.2.2
  have extent : t.before.start ≤ t.before.limit := by rw [t.before.footprint]; omega
  have between : t.before.limit ≤ t.after.start := by
    change t.before.limit ≤ t.before.limit+3*t.cube.cells+7*t.cube.cells+
      t.p.scratchStride*t.cube.cells+t.p.burstStride*t.cube.cells
    omega
  have post : t.after.start ≤ t.after.fresh := by rw [t.after.footprint]; omega
  have localBase : t.after.fresh ≤ t.after.localBase := Nat.le_add_right ..
  have one : 1 < 2^w := by
    unfold endAddress entry DiagonalResidueRAM.gateBase at fit
    omega
  have pos : 0 < w := by cases w with | zero => simp at one | succ n => omega
  unfold endAddress entry valuation tallyBits DiagonalResidueRAM.gateBase at fit
  exact ⟨pos,by omega,by omega,by omega⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end
