-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0192
import OAI.Fused.W0132
import OAI.Fused.W0170
import OAI.Fused.W0130
import OAI.Fused.W0066
import OAI.Fused.W0188
import OAI.Fused.W0195
import OAI.Fused.W0181
import OAI.Computability.BorderVNP.DiagonalSuppliedAtRosterRoutes
import OAI.Fused.W0199

-- SOURCE OAI.Computability.BorderVNP.PackedFrozenTemplateSourceSlots
section
/-! # Original source addresses read by the attained signed template on the frozen history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open TerminalCells FieldExport GridHosts Diagonal.ExternalSew.RowTrace Packing.CellAddressCircuit Packing.SewnField
open scoped Classical BorderVNP.Epoch.Cube
open CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.History.Native CellPacketGeometry.LiveWords
open Packing.CellAddresses Packing.CellAddressPhysical Packing.RoutingOutputs CellSparse.Packet SiteWords
set_option quotPrecheck false
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator ParseBatchSort
open Diagonal DiagonalResidueRAM Branch TeamContraction.ProcessorSlots RoutingISA.Pins GeometryAdvice GeometryFrameEncoding
attribute [local instance] portFintype
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {R time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {state : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "w" => 60*logWidth r n
local notation "V" => CoverScale.sites (Cube D) (d+1)
local notation "extent" => copies*GridHosts.inputBlockWidth r n axes d
local notation "header" => WorkWords.grouped V extent
local notation "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "geom" => (plan.execute G order position σ).choose.eval x
local notation3 (prettyPrint := false) "a₀" => Boundary.seedState S G d order position copies table geom
local notation3 (prettyPrint := false) "old₀" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geom
local notation3 (prettyPrint := false) "fmt" => Boundary.seedFormat G order position copies
local notation3 (prettyPrint := false) "source" => plan.frozenStart G order position σ

local notation3 (prettyPrint := false) "seed₀" => plan.frozenLeaf G order position W tag sites edges ports table x

variable (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < m)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ)

local notation3 (prettyPrint := false) "compiled" => plan.compiled
local notation3 (prettyPrint := false) "steps" => (compiled).tapeSteps fmt header key wr hm
local notation3 (prettyPrint := false) "names" => (compiled).privateSiteRows key seeds


variable {reserve : ℕ} (widths : ℕ → ℕ)
    (ord : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) j ≃ Fin (widths j))
    (fit : broadcastWidth (fan S) widths T ≤ reserve)

local notation3 (prettyPrint := false) "epochFormat" => ProgramSchemas.epoch S (d+1) w fmt T
local notation3 (prettyPrint := false) "aug" => compile steps T le_rfl (repeatLeaf (fan S) source T)
local notation3 (prettyPrint := false) "base" => (plan.execute G order position σ).choose


variable {rTime rPins ell rInner : ℕ} {Wire : Type}
    (actual : Wiring R r rTime rPins ell rInner n Wire) (count : (fan S)^T*copies=R+1)
    {cells k packetWidth : ℕ} (cellNumber : (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin cells)
    (vf : (boundaryShape S (d+1) T).sites ≤ 2^(60*logWidth r n)) (cf : cells ≤ 2^k)
    (hg : 0 < inputBlockWidth r n (Fintype.card (Cube D)) d) (short : inputBlockWidth r n (Fintype.card (Cube D)) d ≤ ell)
    (pw : copies*inputBlockWidth r n (Fintype.card (Cube D)) d < 2^(60*logWidth r n))
    (extend : 60*logWidth r n ≤ packetWidth) (room : 15*(S.publicProgramFactor^T*initialMass (D:=D) n r d copies headerFactor) < 2^(60*logWidth r n))
    (hook : Compiled.HookRoom S T (60*logWidth r n) (initialMass (D:=D) n r d copies headerFactor))
    (q : (packHistory (plan.frozenLeaf G order position W tag sites edges ports table x) plan.compiled.machine.epoch T).Index)

local notation3 (prettyPrint := false) "s₁" => ((packHistory seed₀ (compiled).machine.epoch T).term q).val
local notation3 (prettyPrint := false) "N₀" => (flattenPack T (s₁).pack).layout
local notation3 (prettyPrint := false) "code₁" => ((compiled).machine.nativeCode seed₀ base x rfl widths ord fit q).val
local notation3 (prettyPrint := false) "input₁" => Retained.branch aug (broadcastOrder (fan S) widths ord T) fit x code₁
local notation3 (prettyPrint := false) "prior₁" => (compiled).machine.terminalPrivatePrograms names number seed₀ old₀ q
local notation "offs" => flatOffset (compiledOffset S (d+1)) T
local notation "g₁" => inputBlockWidth r n axes d
local notation3 (prettyPrint := false) "p₁" => (⟨R,r,actual.program.length+rTime,ell,g₁,tiles⟩ : FieldExport.Params)
local notation3 (prettyPrint := false) "hp₁" => (⟨hg,short,gridRoom actual Fintype.card_pos⟩ : (p₁).Valid)
local notation3 (prettyPrint := false) "h₁" => attachedHosts actual Fintype.card_pos count N₀
local notation3 (prettyPrint := false) "lane₁" => groupedLane actual tiles Fintype.card_pos ((fan S)^T) copies count
local notation3 (prettyPrint := false) "edge₁" => mergedEdges p₁ hp₁ (s₁).rows.edge
local notation3 (prettyPrint := false) "port₁" => (finProdFinEquiv : FreeBlock R tiles ≃ Fin ((R+1)*tiles)).toEmbedding
local notation3 (prettyPrint := false) "oldPort" => Flat.portRows T (privatePorts S key T)
local notation3 (prettyPrint := false) "finalN" => finalLayout p₁ h₁
local notation3 (prettyPrint := false) "cells₁" => fun v => cellNumber (reduceMove (EnrichedOuter.depth S (d+1) T) ((s₁).route.origin v))
local notation3 (prettyPrint := false) "F₀" => TerminalCells.fields (Move := allowedMoves (Cube D) S.budget) (q := axes)
  (d := EnrichedOuter.depth S (d+1) T) (E := (boundaryShape S (d+1) T).edges) vf cf (@groupRow ((fan S)^T) tiles offs)
  (fun _ => copies*g₁)
local notation3 (prettyPrint := false) "route₁" => Retained.Terminal.route (X := σ) (reserve := reserve) epochFormat
local notation3 (prettyPrint := false) "ext₁" => Retained.Terminal.width (X := σ) (reserve := reserve) epochFormat true
local notation3 (prettyPrint := false) "source₁" => withSewnFields (boundFrame (factorEnum D) cellNumber cf route₁ ext₁)
local notation3 (prettyPrint := false) "F₁" => FieldExport.fields F₀ p₁ (attachedName offs copies)
local notation3 (prettyPrint := false) "source₂" => stagedSource F₁ source₁
local notation3 (prettyPrint := false) "F₂" => Fields.widenWidths (stagedFields F₁) extend (Sum.inr false)
local notation3 (prettyPrint := false) "hist₁" => stagedHistory (Sewn.terminalHistory epochFormat (F₀).sites
  (Grid.physicalOperands actual Fintype.card_pos count hg short F₀ (attachedName offs copies) FinalTies.routePresent))
local notation3 (prettyPrint := false) "saved₁" => (Retained.Terminal.saved epochFormat).eval input₁
local notation3 (prettyPrint := false) "rawState" => sewnPrograms N₀ lane₁ (h₁).bundle (fun _ : FreeBlock R tiles => g₁)
    (freeLane hg (gridRoom actual Fintype.card_pos)) (h₁).groupOwner ((h₁).groupAligned hg (gridRoom actual Fintype.card_pos))
    (s₁).rows.edge oldPort edge₁ port₁ prior₁
local notation3 (prettyPrint := false) "scp" => (epochFormat).schema.append
  (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*tiles) w)

open private oldWire staged_old from OAI.Fused.W0109p1
open private profilePaths_eq from OAI.Fused.B0358

variable (dir : Directory.Layout) (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (cellPos : 0 < cells) (ownerFits : k ≤ packetWidth)
local notation "H₁" => boundaryShape S (d+1) T
local notation "J₁" => (fan S)^T*tiles
local notation "live₁" => (R+1)*tiles
local notation "actualShape" => (⟨(H₁).sites,(H₁).edges+(p₁).slots⟩ : Shape)
local notation3 (prettyPrint := false) "publicDir" => {dir with sites := tiles, entries := J₁}
local notation3 (prettyPrint := false) "boxes₁" => scheduledBoxes publicDir rfl number sitePos
local notation3 (prettyPrint := false) "old₁" => (originalPins sitePos offs : Fin J₁ → Fin (H₁).sites)
local notation3 (prettyPrint := false) "roles₁" => (⟨(s₁).rows.site,edge₁⟩ : Rows actualShape finalN)
local notation3 (prettyPrint := false) "channels" => (groupedGridRows G axes d order position copies).edge
local notation "groups" => Equiv.toEmbedding (Equiv.refl (Fin tiles))
local notation3 (prettyPrint := false) "body₁" => fun j : Fin J₁ => W.seedStored position tag sites edges ports channels groups
  (order (finProdFinEquiv.symm j).2)
local notation3 (prettyPrint := false) "occupied₁" => fun i => oldWire (FinalTies.sewnPresent p₁ FinalTies.routePresent i)
local notation3 (prettyPrint := false) "keep₁" => Retained.Terminal.saved (X := σ) (reserve := reserve) epochFormat

variable {qbits tagCap control : ℕ} (arena stride gap desc gadgets digits : ℕ)
    (controls : Fin control → Fin (2^packetWidth))
local notation3 (prettyPrint := false) "final₁" => FinalTies.tieSchema ((H₁).edges+(p₁).slots) live₁ packetWidth
local notation3 (prettyPrint := false) "priv₁" => FinalReports.Spare.priv (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J₁)
local notation3 (prettyPrint := false) "reports₁" => FinalReports.Spare.reports (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J₁)
local notation3 (prettyPrint := false) "signed₁" => SignedFields.liveFrame F₂ boxes₁ old₁ arena stride gap desc gadgets digits
local notation3 (prettyPrint := false) "feeds₁" => Terminal.feeds (s:=actualShape) F₂ occupied₁ (fun _ => true) boxes₁ hist₁ signed₁ (.inr true)
variable (hs : ∀ j, (((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).tags j).length≤tagCap) (hf : ∀ j, ((FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth).tags j).length≤tagCap)
    (keyFits : 60*logWidth r n≤qbits) (sitesFit : (boundaryShape S (d+1) T).sites<2^qbits)
    (keysFit : cells+1<2^k) (sw : ∀ j, ((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).width j≤packetWidth)
local notation3 (prettyPrint := false) "tpl₁" => template scp final₁ boxes₁ hs hf priv₁ reports₁
local notation3 (prettyPrint := false) "ptr₁" => (fun i : Fin J₁ => Sum.inl (Sum.inr i) : Fin J₁ → (tpl₁).Fields)
local notation3 (prettyPrint := false) "read₁" => Sum.elim ((source₂).eval input₁) saved₁
local notation3 (prettyPrint := false) "cell₁" => TerminalTable.cell F₂ cellPos ((source₂).eval input₁)
local notation3 (prettyPrint := false) "bit₁" => TerminalTable.bitStart F₂ ((source₂).eval input₁)
local notation3 (prettyPrint := false) "box₁" => TerminalTable.boxStart F₂ boxes₁ cellPos ((source₂).eval input₁)
local notation3 (prettyPrint := false) "args₁" => (feeds₁).arguments read₁
local notation3 (prettyPrint := false) "directory₁" => directory scp final₁ boxes₁ hs hf priv₁ reports₁
  args₁ ((hist₁).eval read₁) ((feeds₁).binding.eval read₁) cell₁ bit₁ box₁
local notation3 (prettyPrint := false) "field₁" => fun (i : Fin (roster (H₁).sites scp final₁).length) =>
  scalarArgs (cap := tagCap) scp final₁ ((hist₁).eval read₁) ((feeds₁).binding.eval read₁) bit₁ box₁ ((roster (H₁).sites scp final₁).get i)


local notation3 (prettyPrint := false) "actualDir" =>
  freeDirectory R r (actual.program.length+rTime) ell tiles g₁ J₁ desc
local notation3 (prettyPrint := false) "hosts" =>
  originalDescriptionRows (compiled).machine seed₀ q actualDir rfl order
local notation3 (prettyPrint := false) "live" => Function.Embedding.refl (Fin (R+1) × Fin tiles)

include pw room hook in
/-- Every public template reference reads the signed original absolute pointer on this
chosen seed and native code. The owner, edge and port order and prefix displacement
all come from that history's sewn network. -/
theorem frozen_template_sourceSlots
    (sizes : ∀ c, guessedSize finalN cells₁ c+
      siteSize finalN cells₁ c (fun v => (rawState v).program.size)+suppliedSize finalN cells₁ c<2^packetWidth)
    (fits : arena+cells*stride<2^packetWidth)
    (extents : ∀ c, suppliedSize finalN cells₁ c+gap+J₁*desc ≤ stride) (j : Fin J₁) :
    (tpl₁).arguments args₁ field₁ (ptr₁ j) = arena+(cells₁ (hosts j)).val*stride+
      (NativeDemands.destination finalN cells₁ edge₁ port₁ actualDir hosts live gap (.inl j)).2 := by
  have physical := (plan.frozen_signed_packet_geometry G order position W tag sites edges ports table x wr hm
    seeds number widths ord fit actual count cellNumber vf cf hg short pw extend room hook q).2.1
  have selected := plan.frozen_original_pins G order position W tag sites edges ports table x q actualDir sitePos
  exact SignedFields.template_native_destination (s:=actualShape) actualDir F₂ occupied₁ (fun _ => true) boxes₁ hist₁
    old₁ arena stride gap gadgets digits (.inr true) ((source₂).eval input₁) saved₁ (tpl₁) field₁
    finalN cells₁ (fun v => (rawState v).program) (s₁).rows.site edge₁ port₁ physical sizes hosts live
    (fun i => congrFun selected i) fits extents j

include pw room hook in
/-- On the equal enriched terminal host assignment these same issued reference words
are the addresses of the selected report sources, using the genuine enriched
cell and port order for every prefix. -/
theorem frozen_template_enrichedSourceSlots
    (installed : (seed₀).val.pack.layout = (wiredGrid actual axes d order position).groupedRepeat
      (fun _ : Fin tiles => g₁) order copies) :
    let N := enrichedSewnLayout actual axes d order position count (compiled).machine seed₀ installed q
    let ps := enrichedSewnPrograms actual axes d order position count (compiled).machine seed₀ installed oldPort hp₁ q prior₁
    (∀ c, guessedSize N cells₁ c+siteSize N cells₁ c (fun v => (ps v).program.size)+suppliedSize N cells₁ c<2^packetWidth) →
    arena+cells*stride<2^packetWidth → (∀ c : Fin cells, Nat.le (suppliedSize N cells₁ c+gap+J₁*desc) stride) → ∀ j : Fin J₁,
      (tpl₁).arguments args₁ field₁ (ptr₁ j) = arena+(cells₁ (hosts j)).val*stride+
        (NativeDemands.destination N cells₁ edge₁ port₁ actualDir hosts live gap (.inl j)).2 := by
  intro N ps sizes fits extents j
  have physical := plan.frozen_issued_enriched_rep G order position W tag sites edges ports table x wr hm seeds
    number widths ord fit actual count cellNumber vf cf hg short pw extend room hook q installed
  have selected := plan.frozen_original_pins G order position W tag sites edges ports table x q actualDir sitePos
  exact SignedFields.template_native_destination (s:=actualShape) actualDir F₂ occupied₁ (fun _ => true) boxes₁ hist₁
    old₁ arena stride gap gadgets digits (.inr true) ((source₂).eval input₁) saved₁ (tpl₁) field₁
    N cells₁ (fun v => (ps v).program) (s₁).rows.site edge₁ port₁ physical sizes hosts live
    (fun i => congrFun selected i) fits extents j

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenChosenPublication
section
/-! # Publishing the chosen frozen packet on its original signed physical pin -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open TerminalCells FieldExport GridHosts Diagonal.ExternalSew.RowTrace Packing.CellAddressCircuit Packing.SewnField
open scoped Classical BorderVNP.Epoch.Cube
open CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.History.Native CellPacketGeometry.LiveWords
open Packing.CellAddresses Packing.CellAddressPhysical Packing.RoutingOutputs CellSparse.Packet SiteWords
set_option quotPrecheck false
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator ParseBatchSort
open Diagonal DiagonalResidueRAM Branch TeamContraction.ProcessorSlots RoutingISA.Pins GeometryAdvice GeometryFrameEncoding
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

private theorem before_publication_room (a : StartupArena) {gap reserve gates outputs bits hw : ℕ}
    (room : Allocation.stop (a.next+gap) reserve gates outputs bits hw<2^hw) : a.next<2^hw ∧ 1<2^hw := by
  have head_le (fresh u k o b w : ℕ) : fresh ≤ Allocation.stop fresh u k o b w := by
    unfold Allocation.stop Allocation.packed Allocation.dense Allocation.dest Allocation.temp
    omega
  have first := (Nat.le_add_right a.next gap).trans_lt ((head_le _ _ _ _ _ _).trans_lt room)
  exact ⟨first,(show 1≤a.next by rw [StartupArena.next_eq]; omega).trans_lt first⟩

private theorem header_positive {reserve c group cap teams num bits n : ℕ}
    (p : JointHeader.PositiveFields reserve c group cap teams num bits) (length : p.bits.length=n) : 0<n := by
  rw [←length,p.bits_length]
  unfold JointHeader.PositiveFields.width
  omega

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {R time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {state : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "w" => 60*logWidth r n
local notation "mass" => initialMass (D:=D) n r d copies headerFactor
local notation "V" => CoverScale.sites (Cube D) (d+1)
local notation "extent" => copies*GridHosts.inputBlockWidth r n axes d
local notation "header" => WorkWords.grouped V extent
local notation "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "geom" => (plan.execute G order position σ).choose.eval x
local notation3 (prettyPrint := false) "a₀" => Boundary.seedState S G d order position copies table geom
local notation3 (prettyPrint := false) "old₀" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geom
local notation3 (prettyPrint := false) "fmt" => Boundary.seedFormat G order position copies
local notation3 (prettyPrint := false) "source" => plan.frozenStart G order position σ

local notation3 (prettyPrint := false) "seed₀" => plan.frozenLeaf G order position W tag sites edges ports table x

variable (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < m)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ)

local notation3 (prettyPrint := false) "compiled" => plan.compiled
local notation3 (prettyPrint := false) "steps" => (compiled).tapeSteps fmt header key wr hm
local notation3 (prettyPrint := false) "names" => (compiled).privateSiteRows key seeds


variable {reserve : ℕ} (widths : ℕ → ℕ)
    (ord : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) j ≃ Fin (widths j))
    (fit : broadcastWidth (fan S) widths T ≤ reserve)

local notation3 (prettyPrint := false) "epochFormat" => ProgramSchemas.epoch S (d+1) w fmt T
local notation3 (prettyPrint := false) "aug" => compile steps T le_rfl (repeatLeaf (fan S) source T)
local notation3 (prettyPrint := false) "base" => (plan.execute G order position σ).choose


variable {rTime rPins ell rInner : ℕ} {Wire : Type}
    (actual : Wiring R r rTime rPins ell rInner n Wire) (count : (fan S)^T*copies=R+1)
    {cells k packetWidth : ℕ} (cellNumber : (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin cells)
    (vf : (boundaryShape S (d+1) T).sites ≤ 2^(60*logWidth r n)) (cf : cells ≤ 2^k)
    (hg : 0 < inputBlockWidth r n (Fintype.card (Cube D)) d) (short : inputBlockWidth r n (Fintype.card (Cube D)) d ≤ ell)
    (pw : copies*inputBlockWidth r n (Fintype.card (Cube D)) d < 2^(60*logWidth r n))
    (extend : 60*logWidth r n ≤ packetWidth) (room : 15*(S.publicProgramFactor^T*initialMass (D:=D) n r d copies headerFactor) < 2^(60*logWidth r n))
    (hook : Compiled.HookRoom S T (60*logWidth r n) (initialMass (D:=D) n r d copies headerFactor))
    (q : (packHistory (plan.frozenLeaf G order position W tag sites edges ports table x) plan.compiled.machine.epoch T).Index)

local notation3 (prettyPrint := false) "s₁" => ((packHistory seed₀ (compiled).machine.epoch T).term q).val
local notation3 (prettyPrint := false) "N₀" => (flattenPack T (s₁).pack).layout
local notation3 (prettyPrint := false) "code₁" => ((compiled).machine.nativeCode seed₀ base x rfl widths ord fit q).val
local notation3 (prettyPrint := false) "input₁" => Retained.branch aug (broadcastOrder (fan S) widths ord T) fit x code₁
local notation3 (prettyPrint := false) "prior₁" => (compiled).machine.terminalPrivatePrograms names number seed₀ old₀ q
local notation "offs" => flatOffset (compiledOffset S (d+1)) T
local notation "g₁" => inputBlockWidth r n axes d
local notation3 (prettyPrint := false) "p₁" => (⟨R,r,actual.program.length+rTime,ell,g₁,tiles⟩ : FieldExport.Params)
local notation3 (prettyPrint := false) "hp₁" => (⟨hg,short,gridRoom actual Fintype.card_pos⟩ : (p₁).Valid)
local notation3 (prettyPrint := false) "h₁" => attachedHosts actual Fintype.card_pos count N₀
local notation3 (prettyPrint := false) "lane₁" => groupedLane actual tiles Fintype.card_pos ((fan S)^T) copies count
local notation3 (prettyPrint := false) "edge₁" => mergedEdges p₁ hp₁ (s₁).rows.edge
local notation3 (prettyPrint := false) "port₁" => (finProdFinEquiv : FreeBlock R tiles ≃ Fin ((R+1)*tiles)).toEmbedding
local notation3 (prettyPrint := false) "oldPort" => Flat.portRows T (privatePorts S key T)
local notation3 (prettyPrint := false) "finalN" => finalLayout p₁ h₁
local notation3 (prettyPrint := false) "cells₁" => fun v => cellNumber (reduceMove (EnrichedOuter.depth S (d+1) T) ((s₁).route.origin v))
local notation3 (prettyPrint := false) "F₀" => TerminalCells.fields (Move := allowedMoves (Cube D) S.budget) (q := axes)
  (d := EnrichedOuter.depth S (d+1) T) (E := (boundaryShape S (d+1) T).edges) vf cf (@groupRow ((fan S)^T) tiles offs)
  (fun _ => copies*g₁)
local notation3 (prettyPrint := false) "route₁" => Retained.Terminal.route (X := σ) (reserve := reserve) epochFormat
local notation3 (prettyPrint := false) "ext₁" => Retained.Terminal.width (X := σ) (reserve := reserve) epochFormat true
local notation3 (prettyPrint := false) "source₁" => withSewnFields (boundFrame (factorEnum D) cellNumber cf route₁ ext₁)
local notation3 (prettyPrint := false) "F₁" => FieldExport.fields F₀ p₁ (attachedName offs copies)
local notation3 (prettyPrint := false) "source₂" => stagedSource F₁ source₁
local notation3 (prettyPrint := false) "F₂" => Fields.widenWidths (stagedFields F₁) extend (Sum.inr false)
local notation3 (prettyPrint := false) "hist₁" => stagedHistory (Sewn.terminalHistory epochFormat (F₀).sites
  (Grid.physicalOperands actual Fintype.card_pos count hg short F₀ (attachedName offs copies) FinalTies.routePresent))
local notation3 (prettyPrint := false) "saved₁" => (Retained.Terminal.saved epochFormat).eval input₁
local notation3 (prettyPrint := false) "rawState" => sewnPrograms N₀ lane₁ (h₁).bundle (fun _ : FreeBlock R tiles => g₁)
    (freeLane hg (gridRoom actual Fintype.card_pos)) (h₁).groupOwner ((h₁).groupAligned hg (gridRoom actual Fintype.card_pos))
    (s₁).rows.edge oldPort edge₁ port₁ prior₁
local notation3 (prettyPrint := false) "scp" => (epochFormat).schema.append
  (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*tiles) w)

open private oldWire staged_old from OAI.Fused.W0109p1
open private profilePaths_eq from OAI.Fused.B0358

variable (hardwareTemplate : SignedTaskArena.Layout) (desc : ℕ) (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (cellPos : 0 < cells) (ownerFits : k ≤ packetWidth)
local notation "H₁" => boundaryShape S (d+1) T
local notation "J₁" => (fan S)^T*tiles
local notation "live₁" => (R+1)*tiles
local notation3 (prettyPrint := false) "dir₁" => freeDirectory R r (actual.program.length+rTime) ell tiles g₁ J₁ desc
local notation "actualShape" => (⟨(H₁).sites,(H₁).edges+(p₁).slots⟩ : Shape)
local notation3 (prettyPrint := false) "publicDir" => {(dir₁) with sites := tiles, entries := J₁}
local notation3 (prettyPrint := false) "boxes₁" => scheduledBoxes publicDir rfl number sitePos
local notation3 (prettyPrint := false) "old₁" => (originalPins sitePos offs : Fin J₁ → Fin (H₁).sites)
local notation3 (prettyPrint := false) "roles₁" => (⟨(s₁).rows.site,edge₁⟩ : Rows actualShape finalN)
local notation3 (prettyPrint := false) "channels" => (groupedGridRows G axes d order position copies).edge
local notation "groups" => Equiv.toEmbedding (Equiv.refl (Fin tiles))
local notation3 (prettyPrint := false) "body₁" => fun j : Fin J₁ => W.seedStored position tag sites edges ports channels groups
  (order (finProdFinEquiv.symm j).2)
local notation3 (prettyPrint := false) "occupied₁" => fun i => oldWire (FinalTies.sewnPresent p₁ FinalTies.routePresent i)
local notation3 (prettyPrint := false) "keep₁" => Retained.Terminal.saved (X := σ) (reserve := reserve) epochFormat

local notation3 (prettyPrint := false) "task₁" => hardwareTemplate.withNetwork cells ((H₁).edges+(p₁).slots)
variable {qbits tagCap : ℕ} (gadgets digits : ℕ)
    (ctrlFit : ∀ i : Fin 37, (hardwareTemplate.withNetwork cells ((boundaryShape S (d+1) T).edges+
      4*(R+1)*(GridHosts.tileCount (Fintype.card (Cube D)) d))).controls i.val < 2^packetWidth)
local notation3 (prettyPrint := false) "ctrl₁" => fun i : Fin 37 => (⟨(task₁).controls i.val,ctrlFit i⟩ : Fin (2^packetWidth))
local notation3 (prettyPrint := false) "dataArena" => (task₁).cube.cellBank
local notation3 (prettyPrint := false) "dataStride" => (task₁).cube.cellStride
local notation3 (prettyPrint := false) "dataGap" => (task₁).p.privateGap
local notation3 (prettyPrint := false) "hosts₁" => originalDescriptionRows plan.compiled.machine seed₀ q dir₁ rfl order
local notation3 (prettyPrint := false) "livePorts" => Function.Embedding.refl (Fin (R+1) × Fin tiles)

local notation3 (prettyPrint := false) "final₁" => FinalTies.tieSchema ((H₁).edges+(p₁).slots) live₁ packetWidth
local notation3 (prettyPrint := false) "priv₁" => FinalReports.Spare.priv (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J₁)
local notation3 (prettyPrint := false) "reports₁" => FinalReports.Spare.reports (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J₁)
local notation3 (prettyPrint := false) "signed₁" => SignedFields.liveFrame F₂ boxes₁ old₁ dataArena dataStride dataGap desc gadgets digits
local notation3 (prettyPrint := false) "feeds₁" => Terminal.feeds (s:=actualShape) F₂ occupied₁ (fun _ => true) boxes₁ hist₁ signed₁ (.inr true)
variable (hs : ∀ j, (((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).tags j).length≤tagCap) (hf : ∀ j, ((FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth).tags j).length≤tagCap)
    (keyFits : 60*logWidth r n≤qbits) (sitesFit : (boundaryShape S (d+1) T).sites<2^qbits)
    (keysFit : cells+1<2^k) (sw : ∀ j, ((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).width j≤packetWidth)
local notation3 (prettyPrint := false) "tpl₁" => template scp final₁ boxes₁ hs hf priv₁ reports₁
local notation3 (prettyPrint := false) "ptr₁" => (fun i : Fin J₁ => Sum.inl (Sum.inr i) : Fin J₁ → (tpl₁).Fields)
variable (pad : (roster (boundaryShape S (d+1) T).sites ((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))) (FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth)).length<2^qbits)
    (dest hdr : ℕ)
local notation3 (prettyPrint := false) "at₁" => Retained.packetBase dest ((H₁).edges+(p₁).slots) cells J₁ live₁ 37
local notation3 (prettyPrint := false) "packet₁" => (feeds₁).ordered scp final₁ boxes₁ hs hf priv₁ reports₁ keyFits keyFits sitesFit
  (Nat.lt_trans (Nat.lt_succ_self cells) keysFit) sw (fun _ => le_rfl) (fun _ => Fin.last cells) ptr₁ pad at₁ hdr
local notation3 (prettyPrint := false) "out₁" => frozenPacketEmitter (reserve := reserve) S G order position σ actual
  count cellNumber vf cf hg short extend (dir₁) number sitePos ownerFits dataArena dataStride dataGap desc gadgets digits ctrl₁
  hs hf keyFits sitesFit keysFit sw pad dest hdr
local notation3 (prettyPrint := false) "read₁" => Sum.elim ((source₂).eval input₁) saved₁
local notation3 (prettyPrint := false) "cell₁" => TerminalTable.cell F₂ cellPos ((source₂).eval input₁)
local notation3 (prettyPrint := false) "bit₁" => TerminalTable.bitStart F₂ ((source₂).eval input₁)
local notation3 (prettyPrint := false) "box₁" => TerminalTable.boxStart F₂ boxes₁ cellPos ((source₂).eval input₁)
local notation3 (prettyPrint := false) "args₁₀" => (feeds₁).arguments read₁
local notation3 (prettyPrint := false) "directory₁" => directory scp final₁ boxes₁ hs hf priv₁ reports₁
  args₁₀ ((hist₁).eval read₁) ((feeds₁).binding.eval read₁) cell₁ bit₁ box₁
local notation3 (prettyPrint := false) "field₁" => fun (i : Fin (roster (H₁).sites scp final₁).length) =>
  scalarArgs (cap := tagCap) scp final₁ ((hist₁).eval read₁) ((feeds₁).binding.eval read₁) bit₁ box₁ ((roster (H₁).sites scp final₁).get i)

variable (bankLayout : CellBanks.Layout) (bundleBits : ℕ) (shapes : Fin ((fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d) → BottomReports.BundleSort.Shape)
local notation3 (prettyPrint := false) "banks" => ({bankLayout with cells := cells} : CellBanks.Layout)
local notation3 (prettyPrint := false) "bankValid" => VPVNP.VerifierNetwork.Frame.initial (fun _ : Unit => Sum.inr true)
local notation3 (prettyPrint := false) "bankSource" => BottomReports.BundleSort.source cells bundleBits
  (BottomReports.BundleSort.geometryHeaders F₂ old₁ desc (BottomReports.BundleSort.bankConfig banks dataGap bankValid) shapes)
local notation3 (prettyPrint := false) "packetSize" => signedGridOutputCount ((H₁).edges+4*(R+1)*tiles) cells J₁ live₁
  37 (Total (tpl₁).publicDepth (tpl₁).chunkDepth)
local notation3 (prettyPrint := false) "fullSize" => packetSize+(2^bundleBits+2^bundleBits)
local notation3 (prettyPrint := false) "fullEmit" => frozenPacketWithBundles (reserve := reserve) S G order position σ actual
  count cellNumber vf cf hg short extend (dir₁) number sitePos ownerFits dataArena dataStride dataGap desc gadgets digits ctrl₁ hs hf
  keyFits sitesFit keysFit sw pad dest hdr bankLayout bundleBits shapes

variable {scalar : Type} [Fintype scalar] {supplement : scalar → K} {characteristic lenPred candidate : ℕ}
    {order₂ : Fin (lenPred+1) × Bool ≃ Fin (2*(lenPred+1))}
    {field : CommonField e supplement characteristic lenPred candidate order₂} {chart : AdvisedBranch field}
    [Fact field.p.Prime] [Algebra (ZMod field.p) chart.E] {mult tally wordBits pinWidth pc routines spare sortExp : ℕ}
    (reader : ChosenReader chart (R+1) r mult tally wordBits pinWidth)
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc 64 32 routines)
    (data : SiteData R r 64 32 wordBits spare) (fitSite : fitsWith physical 64 32 r wordBits spare R ell n sortExp)
    (valuation entry totals : Fin (R+1) → ℕ) (old : Fin (R+1) → Fin 81 → Word wordBits)
    (wireLayout : Routing.WireLayout (R+1) r ell) (ceiling : ℕ)
    (bootStripe : GeometryAdvice.Stripe) (bootBits : Fin (R+1) → List Bool)
    (descriptors : Fin ((fan S)^T*(GridHosts.tileCount (Fintype.card (Cube D)) d)) → Fin desc → Bool)
    {cubeAxes symbols cap claimsDim : ℕ} (rawHeader : JointHeader.PositiveFields reserve cubeAxes symbols cap (R+1) claimsDim tally)
local notation "pinCount" => (pairedTableParameters (lenPred+1) candidate+2)*pinWidth
local notation3 (prettyPrint := false) "early" => reader.startupArenaWith (n:=n) (reg:=64) physical spare ell wireLayout.header
local notation3 (prettyPrint := false) "fresh" => (early).next+7*(dir₁).candidates
local notation3 (prettyPrint := false) "order₁" => broadcastOrder (fan S) widths ord T
local notation3 (prettyPrint := false) "tab" => reservedGeometryTable aug order₁ fit fullEmit x ceiling
local notation3 (prettyPrint := false) "off" => (early).literal/4
local notation3 (prettyPrint := false) "stripeWidth" => GeometryAdviceRate.stripeWidth
  (GeometryOutput.packetCount reserve (Table.size tab) fullSize packetWidth*wordBits) r
local notation3 (prettyPrint := false) "stripe" => Allocation.stripe fresh reserve (Table.size tab) fullSize packetWidth off stripeWidth
local notation3 (prettyPrint := false) "ext" => fun u : Fin (R+1) =>
  Allocation.fields (old u) fresh reserve (Table.size tab) fullSize packetWidth off stripeWidth
local notation3 (prettyPrint := false) "place" => fun u : Fin (R+1) =>
  ReaderPlacement.inArena early (valuation u) (entry u) (totals u) (ext u)
local notation3 (prettyPrint := false) "geomBits" => fun _ : Fin (R+1) => GeometryAdvice.serialized (GeometryAdvice.packet («w» := wordBits)
  fresh (Allocation.packed fresh reserve (Table.size tab) fullSize packetWidth wordBits) tab
  (fun i => (early).broadcastBase+1+Fin.val i))
local notation3 (prettyPrint := false) "site" => reader.startupSitesWith physical P data place fitSite (dir₁) bootStripe stripe
  bootBits geomBits descriptors wireLayout.header
local notation3 (prettyPrint := false) "linkWiring" => wiringWith physical P site pinCount ell n sortExp fitSite


open CellMacro.Generator RoutingISA.CompactMachine
variable (gen : Fragment CellMacro.Generator.IO) (operandBase : Arg → Word wordBits) (previous : Fin 81 → Word wordBits)
    (raw team subtotalWidth bufferExtent : ℕ)
local notation3 (prettyPrint := false) "mac₀" => install gen n (TeamSiteEvents.macros («w»:=wordBits) (siteLibrary gen) (nativeClock n))
local notation3 (prettyPrint := false) "slot₁" => adviceOffsetWith physical r 32 64 wordBits n
local notation3 (prettyPrint := false) "args₁" => fun z : Fin (R+1) => (early).unitAddresses slot₁ (reader.packetAt (place z))
local notation3 (prettyPrint := false) "portB" => bases dest (task₁).cube.cables cells J₁
local notation3 (prettyPrint := false) "placeB" => privateLayout (early).frame dest (task₁).cube.cables cells J₁ desc dataGap
local notation3 (prettyPrint := false) "ctlB" => controlsBase dest (task₁).cube.cables cells J₁ live₁

local notation "loaded₁" => S.publicProgramFactor^T*initialMass (D:=D) n r d copies headerFactor
local notation "birth₁" => max 2 (max copies (seedBoxCapacity n r axes d (Fintype.card (Direction axes))))
local notation "coefficient₁" => (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
local notation "scalar₁" => max (15*loaded₁) (H₁).sites +
    max (max birth₁ (coefficient₁*(loaded₁+1))) (max 1 (15*loaded₁))+1

include pw room hook in
set_option maxHeartbeats 64000000 in
/-- On a positive shared input bearing the original history code, the concrete
emitted cell and bundle packet drives the real directory publication. The
chosen trace, stored descriptions, receiver keys and all physical controls
refer to the same initial verifier and the same returned pin. -/
theorem frozen_chosen_publication {slope power coeff : ℕ}
    (digitsChoice : digits=packetWidth) (capChoice : tagCap=ProgramSchemas.signedTagCapacity (e:=e))
    (inputBounds : Diagonal.SignedPacketInputBounds S (d+1) T cells live₁ w packetWidth slope power coeff gadgets fmt publicDir rfl number)
    (numerals : Diagonal.FrozenPacketNumerals e number gadgets hdr packetWidth scalar₁ loaded₁)
    (installedGrid : (seed₀).val.pack.layout = (wiredGrid actual axes d order position).groupedRepeat
      (fun _ : Fin tiles => GridHosts.inputBlockWidth r n axes d) order copies)
    (packetAddress : Allocation.stop fresh reserve ceiling fullSize packetWidth packetWidth<2^packetWidth)
    (gateFit : (geometryTable aug order₁ fit fullEmit x).size≤ceiling)
    (geometryDest : Allocation.dest fresh reserve ceiling fullSize packetWidth=dest)
    (lenFits : rawHeader.bits.length=wireLayout.header) (wire : HeaderExterior wireLayout rawHeader.bits)
    (u : Fin (R+1)) (pin : Fin pinCount → Bool)
    (regions : JointRoom (dir₁) (freeStartWith physical r 32 64 wordBits n) spare bootStripe stripe)
    (copiesFit : reader.packetBitCount≤r) (wfit : packetWidth≤wordBits)
    (endFits : Allocation.stop fresh reserve ceiling fullSize packetWidth wordBits<2^wordBits) (encoded : code₁=rawHeader.profile)
    (hardwareLit : actual.program.length+rTime=(early).literal)
    (node : BootedPinStart gen linkWiring (site).publicWords (site).registers args₁ pin wire.val u)
    (guess : Fin ((linkWiring).pinLayout u (args₁ u).ibase (args₁ u).hbase (args₁ u).starbase).guessWidth → Bool)
    (pubEq : (site).publicWords u=((early).operands u slot₁ (reader.packetAt (place u))).bank
      (core (withDemandBase ((task₁).routeBank (early).frame operandBase) (early).next) dest (task₁).cube.cables cells))
    (installed : (reader.packetAt (place u)).extension=signedProfileExtension task₁ previous (dir₁) dest (task₁).cube.cables cells
      raw team subtotalWidth fresh reserve ceiling fullSize packetWidth off stripeWidth)
    (room₀ : (task₁).cube.stop<2^wordBits) (cellsFit : cells≤2^wordBits)
    (span : (early).next+7*(dir₁).candidates≤dest) (rawRoom : (early).next+7*(dir₁).candidates≤(task₁).cube.header.header)
    (rs : r≤tiles) (posR : 0<r) (positiveTail : 0<(actual.program.length+rTime)/2)
    (tail : J₁*desc≤(R+1)*r*((actual.program.length+rTime)/2))
    (localRoom : ∀ c,suppliedSize finalN cells₁ c+dataGap+(∑ j,if cells₁ (hosts₁ j)=c then desc else 0)≤(task₁).cube.cellStride)
    (globalRoom : ∀ c,suppliedSize finalN cells₁ c+dataGap+J₁*desc≤bufferExtent)
    (ctl : ctlB+8<2^wordBits)
    (wordRoom : Directory.ISA.wordBound (Directory.ISA.placementBound (dir₁) (placeB).raw (portB).livePairs bufferExtent)<2^wordBits) :
    let op := reader.siteOperandsWith physical P data place fitSite wireLayout.header u
    let pk := reader.packetAt (place u)
    let pub := (site).publicWords u
    let fs := (linkWiring).processorFields u pin wire.val op.layout.ibase op.layout.hbase op.layout.starbase
    let bc := (linkWiring).transferFrame u wireLayout.header op.broadcastBase
    let initial := RAMMemory.initialMemory fs.header.length (TeamTapeInputEmit.headerWord wordBits fs.header)
    let timeBound := jointBudget pk.bits.length wordBits+bc.readTicks+2+
      ((pinSetup.slots+17*op.layout.count+1)+GeometryAdviceRate.ticks ceiling reserve fullSize packetWidth wordBits)
    let arg := adviceOffsetWith physical r 32 64 wordBits n
    ∃ pf : Pins.ProcessorFields ((early).operands u arg pk).layout, HEq pf fs ∧
      ProfilePaths (withStartup pinGeometry) op.layout.guessWidth pub mac₀ ((site).registers u) initial True timeBound dest
        (emittedWords aug order₁ fit fullEmit x code₁) (BootResidence (F:=pf) early u arg pk bc op.advice pub mac₀
          rawHeader.bits initial ((site).registers u)) ∧
      ∃ ret : Returns (withStartup pinGeometry) pub mac₀ ((site).registers u) initial,
        ret.val.1.flatMap TeamRAM.Event.choices=List.ofFn guess ∧ traceCost ret.val.1≤timeBound ∧
        BootResidence (F:=pf) early u arg pk bc op.advice pub mac₀ rawHeader.bits initial ((site).registers u) guess ret.val.2.2 ∧
        (∀ i : Fin 37, readings ret.val.2.2 (ctlB+i.val)=(task₁).controls i.val) ∧
        PublishedPin task₁ dir₁ finalN cells₁ edge₁ port₁ hosts₁ livePorts early u arg pk dest dataGap bc rawHeader.bits pf
          pub mac₀ guess (node.pins guess).val.2.1 (node.pins guess).val.2.2 ret.val.2.1 ret.val.2.2
          (node.used+traceCost (node.pins guess).val.1) (traceCost ret.val.1) ∧
        let ram := readings ret.val.2.2
        Image F₂ ((s₁).rows.site ∘ hosts₁) (port₁ ∘ livePorts ∘ finProdFinEquiv.symm)
          ((source₂).eval input₁) dest ram ∧
          Published directory₁ (tpl₁).publicDepth (tpl₁).chunkDepth at₁ hdr ptr₁ ((tpl₁).arguments args₁₀ field₁) ram ∧
          (∀ i : Fin (2^bundleBits+2^bundleBits), ram (dest+packetSize+i.val) = value (fun h =>
            (CellPacketGeometry.geometry bankSource).eval ((source₂).eval input₁) (.inl (i,h)))) ∧
          ∀ c : Fin cells,
            ((directory₁).privateWires c.castSucc = FinalCell.privateBits finalN (fun v => (cells₁ v).val) (fun v => (rawState v).program) c.val ∧
             (directory₁).reports c.castSucc = DiagonalTallyCellReports.countFields
               (FinalCell.countBase finalN (fun v => (cells₁ v).val) (fun v => (rawState v).program) c.val) gadgets digits) ∧
            ∀ slot pb db eb scratch burst bytes,
              ((directory₁).placed c.castSucc hdr slot body₁ pb db eb scratch burst bytes).directory =
                FinalCell.directory (fun i => (cell₁ i).val) finalN (fun v => (cells₁ v).val) (s₁).rows.site edge₁ port₁
                  (fun v => (rawState v).program) c.val ((directory₁).reports c.castSucc) := by
  intro op pk pub fs bc initial timeBound arg
  obtain ⟨sizeFit,countRoom,wide,boxRoom,rowRoom,capRoom,three,known,reportRows,vectors,
    limit,limitRoom,bounds,bufferRoom,descRoom,headerRoom⟩ :=
    plan.frozen_packet_operands G order position W tag sites edges ports table x wr hm seeds number widths ord fit
      actual count cellNumber vf cf hg short pw extend room hook q dir₁ sitePos cellPos
      dataArena dataStride dataGap desc gadgets digits hs hf dest hdr
      digitsChoice capChoice rfl inputBounds numerals installedGrid fresh ceiling bundleBits geometryDest packetAddress
  obtain ⟨_,_,read⟩ := plan.frozen_chosen_packet G order position W tag sites edges ports table x wr hm seeds number
    widths ord fit actual count cellNumber vf cf hg short pw extend room hook q dir₁ sitePos cellPos ownerFits
    dataArena dataStride dataGap desc gadgets digits ctrl₁ hs hf keyFits sitesFit keysFit sw pad dest hdr bankLayout
    bundleBits shapes reader physical P data fitSite valuation entry totals old wireLayout ceiling bootStripe bootBits
    descriptors rawHeader sizeFit countRoom wide boxRoom rowRoom capRoom three known reportRows vectors limit limitRoom
    bounds bufferRoom descRoom headerRoom gateFit geometryDest lenFits wire u pin mac₀ ((site).registers u)
    regions copiesFit wfit endFits encoded
  obtain ⟨pf,sameF,atSite⟩ := reader.frozen_profile_chosen_paths_physical physical P data fitSite valuation entry totals old
    wireLayout plan G order position W tag sites edges ports table x wr hm widths ord fit fullEmit dir₁ ceiling
    bootStripe bootBits descriptors rawHeader gateFit lenFits wire u pin mac₀ ((site).registers u)
    regions copiesFit wfit endFits q encoded
  have all := profilePaths_eq atSite Iff.rfl rfl geometryDest rfl
  obtain ⟨ceilFit,one⟩ := before_publication_room (gap := 7*(dir₁).candidates) (reserve := reserve)
    (gates := ceiling) (outputs := fullSize) (bits := packetWidth) early endFits
  have positive := header_positive rawHeader lenFits
  have actualOps := reader.siteOperands_arenaWith physical P data fitSite valuation entry totals ext wireLayout u
  have opFits := (reader.arena_fitsWith physical P data fitSite valuation entry totals ext wireLayout u positive
    copiesFit ceilFit).1
  have ready := (congrArg (fun a : PacketOperands => a.Fits wordBits) actualOps).mp opFits
  obtain ⟨ret,spelling,cost,resident,controlsAt,published⟩ := plan.frozen_profile_publication G order position W tag sites
    edges ports table x wr hm seeds number widths ord fit actual count cellNumber vf cf hg short pw extend room hook q
    hardwareTemplate desc node early u arg pk rawHeader.bits pf op.advice operandBase previous dest dataGap bufferExtent
    raw team subtotalWidth fresh reserve ceiling fullSize packetWidth off stripeWidth guess sitePos sizeFit all
    (fun ret => ⟨(read ret).1,(read ret).2.1⟩) pubEq installed ready room₀ one ownerFits wfit cellPos cellsFit span
    rawRoom rfl rfl hardwareLit rfl rs posR positiveTail tail localRoom globalRoom ctl wordRoom rfl lenFits
    (SignedTaskArena.Layout.consumer_words task₁).2.1
  have actualImage := plan.frozen_routing_image G order position W tag sites edges ports table x q dir₁ sitePos F₂
    ((source₂).eval input₁) dest (readings ret.val.2.2) (read ret).1
  exact ⟨pf,sameF,all,ret,spelling,cost,resident,controlsAt,published,actualImage,(read ret).2.2⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedOpeningReadback
section
/-! # From the issued opener to the actual selected report source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP
open VPVNP.ParseGrammar EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pins link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local notation3 (prettyPrint := false) "axes" => Fintype.card (Cube D)
local notation3 (prettyPrint := false) "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local notation3 (prettyPrint := false) "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
local notation3 (prettyPrint := false) "C" => plan.compiled
local notation3 (prettyPrint := false) "mass" => initialMass (D:=D) (k+1) r d copies header
local notation3 (prettyPrint := false) "budget" => boundaryBudget S mass
local notation3 (prettyPrint := false) "word₀" => 60*logWidth r (k+1)
local notation3 (prettyPrint := false) "seedBlock" => GridHosts.inputBlockWidth r (k+1) axes d
local notation3 (prettyPrint := false) "seedCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation3 (prettyPrint := false) "desc" => seedDescriptionWidth (k+1) r axes d (header*logWidth r (k+1)) (BottomGridBank.bodyBudget seedCap)

variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation3 (prettyPrint := false) "baseProg" => Boundary.wiredSeedStatePrograms S W position code sites edges ports copies table words
local notation3 (prettyPrint := false) "source" => EnrichedTape.base (Gadget := Gadget) p fit W position leaf rfl
local notation3 (prettyPrint := false) "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "M" => (C).machine
local notation3 (prettyPrint := false) "rows" => (C).privateSiteRows key seeds
local notation3 (prettyPrint := false) "oldPorts" => privatePorts S key
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
local notation3 (prettyPrint := false) "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local notation3 (prettyPrint := false) "net" => EnrichedTape.network (pins := pins) p fit position free count M leaf rfl q
local notation3 (prettyPrint := false) "host" => ((Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2))).symm.toEmbedding.trans
  (enrichedOuterHosts M leaf q).site)
local notation3 (prettyPrint := false) "lastProgs" => (C).machine.terminalPrivatePrograms rows (num ∘ pos) leaf baseProg q
local notation3 (prettyPrint := false) "programs" => enrichedSewnPrograms G₁ axes d order position count M leaf rfl (Flat.portRows T (oldPorts T))
  hp q lastProgs
local notation3 (prettyPrint := false) "slabs" => fun j : Fin ((fan S)^T) × (Fin axes → Deck (d+2)) => W.seedSlab position code sites edges ports j.2
local notation3 (prettyPrint := false) "hidden" => W.bottomChoicesEquiv position edges slabs (fun _ => rfl)

open BorderVNP.Cube (TableEntry)
open BorderVNP.Cube.Physical Packing.CellAddresses Packing.BottomReports
open BorderVNP.Packing.RoutingOutputs.NativeDemands
open RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open DiagonalTallyAllocation DiagonalTallyCellReports ReportDirectory

variable {F : Type} [Field F] (cube : FixedCube F) (α ξ : ℝ)
    (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)

variable (parameters : RoutingISA.SignedTaskArena.Parameters)
local notation3 (prettyPrint := false) "gap" => parameters.privateGap
local notation3 (prettyPrint := false) "deliveries" => freeDirectory R r ((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))
  link tiles seedBlock ((fan S)^T*tiles) desc
local notation3 (prettyPrint := false) "cell" => fun v : (net).Site => number (reduceMove (depth S (d+1) T) ((lastState).route.origin v))
local notation3 (prettyPrint := false) "edge" => FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp (lastState).rows.edge
local notation3 (prettyPrint := false) "port" => (finProdFinEquiv.toEmbedding : FreeBlock R tiles ↪ Fin ((R+1)*tiles))
local notation3 (prettyPrint := false) "original" => originalDescriptionRows M leaf q deliveries rfl order
local notation3 (prettyPrint := false) "live" => (Equiv.refl (FreeBlock R tiles)).toEmbedding
local notation3 (prettyPrint := false) "packed" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap q
local notation3 (prettyPrint := false) "allRows" => calibrated G₀ lit order position W code sites edges ports table words good
local notation3 (prettyPrint := false) "rowBudget" => (allRows).choose_spec q number edge port gap
local notation3 (prettyPrint := false) "demandRows" => RoutingOutputs.NativeDemands.rows net cell edge port deliveries original live gap
local notation3 (prettyPrint := false) "recv" => RoutingOutputs.NativeDemands.receiver net cell edge port deliveries original live gap (allRows).choose
local notation3 (prettyPrint := false) "weight" => fun z : Fin (demandRows).length => (demandRows)[z.val].width

local notation3 (prettyPrint := false) "B" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap

variable (arenaBase profileBits : ℕ)
local notation3 (prettyPrint := false) "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "task" => (SignedTaskArena.Layout.mk arena (cube.cubeID e) parameters)
local notation3 (prettyPrint := false) "home" => fun j : Fin (deliveries).entries => (B).cell (original j)
local notation3 (prettyPrint := false) "charges" => placedSize net (B).programs
local notation3 (prettyPrint := false) "supply" =>
  fun c : ℕ => suppliedSize net (fun v => ((B).cell v).val) c
local notation3 (prettyPrint := false) "wire" => fun c : ℕ =>
  guessedSize net (fun v => ((B).cell v).val) c+siteSize net (fun v => ((B).cell v).val) c charges
local notation3 (prettyPrint := false) "sourceSlot" => fun j : Fin (deliveries).entries =>
  (arena).cellBank+(home j).val*(arena).cellStride+
    (RoutingOutputs.NativeDemands.destination net cell edge port deliveries original live gap (.inl j)).2
local notation3 (prettyPrint := false) "boxStart" => fun j : Fin (deliveries).entries =>
  siteBase net (B).cell (home j) (B).siteID charges (Subtype.mk (original j) rfl)
local notation3 (prettyPrint := false) "bundleIdx" => descriptionOrder (leaf).val.pack ((fan S)^T) tiles (deliveries).entries rfl order
local notation3 (prettyPrint := false) "ch" => (groupedGridRows G₀ axes d order position copies).edge
local notation3 (prettyPrint := false) "gp" => (Equiv.refl (Fin tiles)).toEmbedding
local notation3 (prettyPrint := false) "bundle" => fun j : Fin (deliveries).entries =>
  W.seedUseBundle position code sites edges ports ch gp ((bundleIdx j).2) (sourceSlot j) (boxStart j) copies (fun _ => false)

open BorderVNP.Cube RoutingISA.Transmission Routing TeamContraction.JointHeader
open VPVNP.BurstRAM Packing.CellAddressCircuit GeometryFrameEncoding
open scoped BigOperators
attribute [local irreducible] Nat.clog UniversalMachine.programPrefix TeamTapeInput.digits VPVNP.BurstRAM.wordBits
set_option autoImplicit false

local notation3 (prettyPrint := false) "decl(" w ")" => Prod.mk
  (Fin.ofNat ((arena).n+1) (readCode ((arena).n+1) (w).1))
  (fun (a : Sym2 (Fin (arena).header.d)) (j : Fin ((arena).n+1)) =>
    readCode ((arena).header.cap+1) ((w).2 a j))
local notation3 (prettyPrint := false) "reportEdgeEq" =>
  (plan.signedReportArena_cables p fit W position code sites edges ports table words good seeds free count
    pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits).symm
local notation3 (prettyPrint := false) "hdr" => fun j : Fin (deliveries).entries =>
  W.seedUseHeader position ((bundleIdx j).2) (sourceSlot j) (boxStart j) copies
local notation3 (prettyPrint := false) "stored" => fun j : Fin (deliveries).entries =>
  W.seedStored position code sites edges ports ch gp ((bundleIdx j).2)
local notation3 (prettyPrint := false) "nativeFactors" => fun j : Fin (deliveries).entries =>
  W.nativeFactors position code sites edges ports ((bundleIdx j).2)

open FiniteEvaluator Packing.RoutingOutputs BorderVNP.Cube.Physical.NativeAssignments

local notation3 (prettyPrint := false) "issuedLabels" => plan.issuedReportLabels p fit W position code sites edges
  ports table words good free count hp q cube α ξ calibrated lit hd number parameters
local notation3 (prettyPrint := false) "issuedPacking" => plan.issuedReportPacking p fit W position code sites edges
  ports table words good free count hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits
local notation3 (prettyPrint := false) "hardwareSlot" => packedSlotEmbedding net cell (NativeDemands.cableOrder net cell edge)
  issuedLabels (arena).header.blocks ((arena).h*(arena).b) issuedPacking
local notation3 (prettyPrint := false) "physicalHeader" => fun j : Fin (deliveries).entries =>
  (W.frozenBundleShapes position ((fan S)^T) copies j).header (sourceSlot j) (boxStart j)

set_option maxHeartbeats 12500000 in
/-- The genuine control returns in the ordinal and header conventions of
the issued machine give the opening predicate on the selected report source. -/
theorem issuedReportOpeningOfReadback {mw dictionary X : ℕ}
    {pub ep : Fin (R+1) → Arg → Word mw} {mac em : Fin (R+1) → TeamOpcode.Macros mw 8}
    {reg er : Fin (R+1) → Bank mw} {mem out : Fin (R+1) → Memory mw}
    {pp lp : ℕ → ℕ × ℕ} {representative : ℕ → Fin (R+1)} {group : Fin (arena).header.d → Fin (R+1)}
    {initialBase receiving : ℕ} {pinSites : Fin (R+1) → Pins.Layout}
    {inputFields : (u : Fin (R+1)) → Pins.ProcessorFields (pinSites u)}
    {broadcastFrame : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool}
    {I : Type*} [Fintype I] {resides : I → Fin cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    (raw : Broadcast (arena).n (arena).header.d (arena).header.cap)
    (site : ∀ u, CandidateSite (X:=X) arena deliveries pp lp raw representative (decl(raw)) group initialBase receiving
      (pinSites u) (inputFields u) (broadcastFrame u) (guess u) (pub u) (mac u) (reg u) (mem u)
      resides keyID sizes net cell recv weight)
    (origin : ℕ) (sample : Routed (b:=cube.b) (s:=cube.width) (B).owners) :
    let ptr := bases origin (arena).cables cells (deliveries).entries
    let ctl := controlsBase origin (arena).cables cells (deliveries).entries ((deliveries).teams*(deliveries).sites)
    let prog := fun u : Fin (R+1) => (task).openInputs u.val initialBase ptr.ends ctl ptr.livePairs
      ((deliveries).teams*(deliveries).sites) (deliveries).entries dictionary home physicalHeader
    (OpenSuffix.ControlFamily prog ep em er out (RoutedPins net cell (B).owners hardwareSlot sample) ∧
      ∀ u,FrozenControlReadback task (prog u) u.val initialBase (ep u 0).val ctl ptr.ends ptr.livePairs
        ((deliveries).teams*(deliveries).sites) (deliveries).entries ((deliveries).directory pp lp).length mw
        (fun c => suppliedSize net cell c) (readings (site u).receipt.history.dataInput) (readings (out u))) →
    CandidateReportOpening net task cell recv weight raw site (fun _ => origin) (fun v => ((B).programs v).program)
      home hdr stored nativeFactors (B).slot (b:=dictionary) (ep:=ep) (em:=em) (er:=er) (out:=out) sample := by
  intro ptr ctl prog heard
  have mark : physicalHeader=hdr := funext fun j =>
    plan.issuedOpeningHeader p fit W position code sites edges ports table words good seeds free count pos num hp q
      cube α ξ calibrated lit hd number parameters arenaBase profileBits rfl j
  have slots : hardwareSlot=(B).slot := plan.issuedReportSlot p fit W position code sites edges ports
    table words good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits
    issuedPacking
  apply candidateReportOpening_of_readback net task cell recv weight raw site (fun _ => origin)
    (fun v => ((B).programs v).program) home hdr stored nativeFactors (B).slot sample origin (fun _ => rfl)
    ((deliveries).directory pp lp).length
  dsimp only [prog] at heard
  rw [mark,slots] at heard
  exact heard

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOwnerBaseOnFundedPackets
section
/-! # Owner tables on the native calls of the actual funded packets -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (privateSize : TeamScales.width n (1/2) ≤ burst)

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
    (roster : SourceRoster core d symbols) (taskBase : ℕ)

variable (routed : decoder.RosterRoutes limit burst privateSize core roster taskBase)

variable {Keys Slots : Hist → Type} {cells : Hist → ℕ}
    (directory : (h : Hist) → CellPacketGeometry.SiteWords.Directory (Keys h) (Slots h) (cells h+1))

local notation3 (prettyPrint := false) "parsedFields" => PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool)
  (fun h : Hist => (core h).Route symbols) (CoreDirectory.Proposals core roster.charts roster.rows)
local notation3 (prettyPrint := false) "barePrefix" => (x : {ext // PositiveExterior G args pin w ext}) ×
  ((u : Fin (R+1)) → (B x u).start.Prefix id)
local notation3 (prettyPrint := false) "nativeAt(" z ")" => (u : Fin (R+1)) →
  PinStart.SparseSource id (fun t => (B ((z).1) t).start) ((z).2 u)

local notation3 (prettyPrint := false) "routeAt" => (fun h : Hist => (core h).Route symbols)
local notation3 (prettyPrint := false) "reportAt" => CoreDirectory.Proposals core roster.charts roster.rows
private abbrev nativeDomain {X : Sort*} {Y : X → Sort*} (_ : (x : X) → Y x) := X

local notation3 (prettyPrint := false) "launchedPackets" =>
  decoder.suppliedPacketsAtRoute limit burst privateSize core roster taskBase routed directory

local notation3 (prettyPrint := false) "truePlacements" =>
  (fun (f : parsedFields) (z : barePrefix) (ns : nativeAt(z)) =>
    (u : Fin (R+1)) → SavedSparsePlacement (directory f.2.1) (ns u).logicalAt)

local notation3 (prettyPrint := false) "next(" calls ")" => (fun z u => @SelectedCalls.next _ _ _ calls z u)
local notation3 (prettyPrint := false) "team(" calls ")" => supportedTeam id B limit burst privateSize (next(calls))
local notation3 (prettyPrint := false) "prep(" calls ")" =>
  (decoder.supported limit burst privateSize (next(calls)) routeAt reportAt routed).val


local notation3 (prettyPrint := false) "actualCalls(" funds ")" =>
  NativeCalls id B limit burst privateSize ((launchedPackets funds).2)

/-- The public base and owner rows on the actual calls that use the second
component of the complete funded packet submission. -/
noncomputable def PreparedHistoryDecoder.ownerBaseOnFundedPackets (funded : nativeDomain launchedPackets)
    (calls : actualCalls(funded)) :
    {a : parsedFields → Fin (R+1) → ℕ //
      PreparedOwned.OwnerTablesAt (team(calls)) (prep(calls)) (fun h => (core h).cells) roster.team a} :=
  decoder.ownerBaseAtRoutes limit burst privateSize core roster taskBase routed
    truePlacements (launchedPackets funded).1 calls

/-- Every field and every receiving team uses the very pre-call base of the
original reader on which the funded inputs were observed. -/
theorem PreparedHistoryDecoder.ownerBaseOnFundedPackets_address (funded : nativeDomain launchedPackets)
    (calls : actualCalls(funded)) (f : parsedFields) (u : Fin (R+1)) :
    (decoder.ownerBaseOnFundedPackets limit burst privateSize core roster taskBase routed directory funded calls).val f u
      = taskBase := rfl



end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end
