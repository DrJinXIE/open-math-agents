-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0170
import OAI.Fused.W0056
import OAI.Fused.W0169
import OAI.Fused.B0370x0
import OAI.Fused.W0152
import OAI.Fused.W0167
import OAI.Fused.W0149
import OAI.Fused.W0164
import OAI.Fused.W0153
import OAI.Fused.W0142
import OAI.Fused.W0155
import OAI.Fused.W0106
import OAI.Fused.W0131

-- SOURCE OAI.Computability.BorderVNP.PackedFrozenOriginalGeometryData
section
/-! # All original directory operands on one frozen history -/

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
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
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
local notation3 (prettyPrint := false) "old₀" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geom
local notation3 "fmt" => Boundary.seedFormat G order position copies
local notation3 "source" => plan.frozenStart G order position σ

local notation3 (prettyPrint := false) "seed₀" => plan.frozenLeaf G order position W tag sites edges ports table x

variable (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < m)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ)

local notation3 "compiled" => plan.compiled
local notation3 (prettyPrint := false) "steps" => (compiled).tapeSteps fmt header key wr hm
local notation3 (prettyPrint := false) "names" => (compiled).privateSiteRows key seeds


variable {reserve : ℕ} (widths : ℕ → ℕ)
    (ord : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) j ≃ Fin (widths j))
    (fit : broadcastWidth (fan S) widths T ≤ reserve)

local notation3 (prettyPrint := false) "epochFormat" => ProgramSchemas.epoch S (d+1) w fmt T
local notation3 (prettyPrint := false) "aug" => compile steps T le_rfl (repeatLeaf (fan S) source T)
local notation3 (prettyPrint := false) "base" => (plan.execute G order position σ).choose


variable {R rTime rPins ell rInner : ℕ} {Wire : Type}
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

open private oldWire from OAI.Fused.W0109p1
variable (dir : Directory.Layout) (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (cellPos : 0 < cells)
local notation "H₁" => boundaryShape S (d+1) T
local notation "J₁" => (fan S)^T*tiles
local notation "live₁" => (R+1)*tiles
local notation "actualShape" => (⟨(H₁).sites,(H₁).edges+(p₁).slots⟩ : Shape)
local notation3 (prettyPrint := false) "publicDir" => {dir with sites := tiles, entries := J₁}
local notation3 (prettyPrint := false) "boxes₁" => scheduledBoxes publicDir rfl number sitePos
local notation3 (prettyPrint := false) "old₁" => (originalPins sitePos offs : Fin J₁ → Fin (H₁).sites)
local notation3 (prettyPrint := false) "occupied₁" => fun i => oldWire (FinalTies.sewnPresent p₁ FinalTies.routePresent i)
variable {tagCap : ℕ} (arena stride gap desc gadgets digits : ℕ)
local notation3 (prettyPrint := false) "final₁" => FinalTies.tieSchema ((H₁).edges+(p₁).slots) live₁ packetWidth
local notation3 (prettyPrint := false) "priv₁" => FinalReports.Spare.priv (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J₁)
local notation3 (prettyPrint := false) "reports₁" => FinalReports.Spare.reports (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J₁)
local notation3 (prettyPrint := false) "signed₁" => SignedFields.liveFrame F₂ boxes₁ old₁ arena stride gap desc gadgets digits
local notation3 (prettyPrint := false) "feeds₁" => Terminal.feeds (s:=actualShape) F₂ occupied₁ (fun _ => true) boxes₁ hist₁ signed₁ (.inr true)
variable (hs : ∀ j, (((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).tags j).length≤tagCap) (hf : ∀ j, ((FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth).tags j).length≤tagCap)
local notation3 (prettyPrint := false) "read₁" => Sum.elim ((source₂).eval input₁) saved₁
local notation3 (prettyPrint := false) "cell₁" => TerminalTable.cell F₂ cellPos ((source₂).eval input₁)
local notation3 (prettyPrint := false) "bit₁" => TerminalTable.bitStart F₂ ((source₂).eval input₁)
local notation3 (prettyPrint := false) "box₁" => TerminalTable.boxStart F₂ boxes₁ cellPos ((source₂).eval input₁)
local notation3 (prettyPrint := false) "args₁" => (feeds₁).arguments read₁
local notation3 (prettyPrint := false) "directory₁" => directory scp final₁ boxes₁ hs hf priv₁ reports₁
  args₁ ((hist₁).eval read₁) ((feeds₁).binding.eval read₁) cell₁ bit₁ box₁

local notation3 (prettyPrint := false) "original" => originalDescriptionRows (compiled).machine seed₀ q publicDir rfl order

local notation3 (prettyPrint := false) "entry₁" => (original).trans (s₁).rows.site
local notation3 (prettyPrint := false) "known₁" => historyRoster S (d+1) number (fun _ => []) T

/-- The historical and final schemas, their original embedded anchor rows,
and the previously returned address and geometry fields of this history. -/
noncomputable def issuedOriginalGeometry : CellPacketGeometry.History.OriginalGeometry J₁ cells where
  nr := (H₁).sites
  cap := tagCap
  oldWidth := _
  tieWidth := _
  OldAT := _
  OldBT := _
  TieAT := _
  TieBT := _
  Scope := _
  oldSchema := scp
  tieSchema := final₁
  inputEntry := entry₁
  known := known₁
  oldCap := hs
  tieCap := hf
  privateArgs := priv₁
  reportArgs := reports₁
  geometryArg := args₁
  oldPins := (hist₁).eval read₁
  tiePins := (feeds₁).binding.eval read₁
  originCell := cell₁
  oldOff := bit₁
  oldBox := box₁

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenOriginalDirectoryTransport
section
/-! # Transporting evidence on the original cell directory -/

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
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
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
local notation3 (prettyPrint := false) "old₀" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geom
local notation3 "fmt" => Boundary.seedFormat G order position copies
local notation3 "source" => plan.frozenStart G order position σ

local notation3 (prettyPrint := false) "seed₀" => plan.frozenLeaf G order position W tag sites edges ports table x

variable (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < m)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ)

local notation3 "compiled" => plan.compiled
local notation3 (prettyPrint := false) "steps" => (compiled).tapeSteps fmt header key wr hm
local notation3 (prettyPrint := false) "names" => (compiled).privateSiteRows key seeds


variable {reserve : ℕ} (widths : ℕ → ℕ)
    (ord : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) j ≃ Fin (widths j))
    (fit : broadcastWidth (fan S) widths T ≤ reserve)

local notation3 (prettyPrint := false) "epochFormat" => ProgramSchemas.epoch S (d+1) w fmt T
local notation3 (prettyPrint := false) "aug" => compile steps T le_rfl (repeatLeaf (fan S) source T)
local notation3 (prettyPrint := false) "base" => (plan.execute G order position σ).choose


variable {R rTime rPins ell rInner : ℕ} {Wire : Type}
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

open private oldWire from OAI.Fused.W0109p1
variable (dir : Directory.Layout) (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (cellPos : 0 < cells)
local notation "H₁" => boundaryShape S (d+1) T
local notation "J₁" => (fan S)^T*tiles
local notation "live₁" => (R+1)*tiles
local notation "actualShape" => (⟨(H₁).sites,(H₁).edges+(p₁).slots⟩ : Shape)
local notation3 (prettyPrint := false) "publicDir" => {dir with sites := tiles, entries := J₁}
local notation3 (prettyPrint := false) "boxes₁" => scheduledBoxes publicDir rfl number sitePos
local notation3 (prettyPrint := false) "old₁" => (originalPins sitePos offs : Fin J₁ → Fin (H₁).sites)
local notation3 (prettyPrint := false) "occupied₁" => fun i => oldWire (FinalTies.sewnPresent p₁ FinalTies.routePresent i)
variable {tagCap : ℕ} (arena stride gap desc gadgets digits : ℕ)
local notation3 (prettyPrint := false) "final₁" => FinalTies.tieSchema ((H₁).edges+(p₁).slots) live₁ packetWidth
local notation3 (prettyPrint := false) "priv₁" => FinalReports.Spare.priv (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J₁)
local notation3 (prettyPrint := false) "reports₁" => FinalReports.Spare.reports (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J₁)
local notation3 (prettyPrint := false) "signed₁" => SignedFields.liveFrame F₂ boxes₁ old₁ arena stride gap desc gadgets digits
local notation3 (prettyPrint := false) "feeds₁" => Terminal.feeds (s:=actualShape) F₂ occupied₁ (fun _ => true) boxes₁ hist₁ signed₁ (.inr true)
variable (hs : ∀ j, (((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).tags j).length≤tagCap) (hf : ∀ j, ((FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth).tags j).length≤tagCap)
local notation3 (prettyPrint := false) "read₁" => Sum.elim ((source₂).eval input₁) saved₁
local notation3 (prettyPrint := false) "cell₁" => TerminalTable.cell F₂ cellPos ((source₂).eval input₁)
local notation3 (prettyPrint := false) "bit₁" => TerminalTable.bitStart F₂ ((source₂).eval input₁)
local notation3 (prettyPrint := false) "box₁" => TerminalTable.boxStart F₂ boxes₁ cellPos ((source₂).eval input₁)
local notation3 (prettyPrint := false) "args₁" => (feeds₁).arguments read₁
local notation3 (prettyPrint := false) "directory₁" => directory scp final₁ boxes₁ hs hf priv₁ reports₁
  args₁ ((hist₁).eval read₁) ((feeds₁).binding.eval read₁) cell₁ bit₁ box₁

local notation3 (prettyPrint := false) "original" => originalDescriptionRows (compiled).machine seed₀ q publicDir rfl order

local notation3 (prettyPrint := false) "entry₁" => (original).trans (s₁).rows.site
local notation3 (prettyPrint := false) "known₁" => historyRoster S (d+1) number (fun _ => []) T


local notation3 (prettyPrint := false) "originalGeometry₁" => plan.issuedOriginalGeometry G order position W tag sites edges ports table x
  wr hm number widths ord fit actual count cellNumber vf cf hg short extend q dir sitePos cellPos
  arena stride gap desc gadgets digits hs hf
local notation3 (prettyPrint := false) "norm[" orig "]" => plan.originalIssuedDirectory G order position W tag sites edges
  ports table x wr hm number widths ord fit actual count cellNumber vf cf hg short extend q dir sitePos cellPos
  arena stride gap desc gadgets digits hs hf orig

attribute [local irreducible] roster directory List.length

set_option backward.isDefEq.respectTransparency true in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 6500000 in
/-- A property of the cell directory on the original geometric history is
equivalent to the same property after normalizing the emitted anchor rows.
The property may use the arity of either roster. -/
theorem original_directory_transport
    (originals : boxes₁ = originalBoxes entry₁ known₁)
    (P : ∀ {k : ℕ}, SiteWords.Directory (Fin k) (Fin J₁) (cells+1) → Prop) :
    (P (originalGeometry₁).directory ↔ P (norm[originals]).val) ∧
      (P (originalGeometry₁).directory ↔ P directory₁) := by
  have normalized : P (originalGeometry₁).directory ↔ P (norm[originals]).val := by
    dsimp only [issuedOriginalGeometry, OriginalGeometry.directory, originalIssuedDirectory]
    exact Iff.rfl
  refine ⟨normalized,normalized.trans ?_⟩
  exact (congrArg (fun d => P d) (norm[originals]).property.symm).to_iff

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryFrozenChosenPaths
section
/-! # Returning choices and native packet memory on an encoded frozen history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput DiagonalResidueRAM
open VPVNP BurstRAM RAMTape TeamContraction TeamContraction.ProcessorSlots VerifierNetwork
open RoutingISA RoutingISA.Pins GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit
open Shortening Adaptive Packing Epoch.Round RoutingISA.Evaluator
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter PublicCapacity
open Cover Packing.Inherited Packing.Inherited.FrozenTape PackedHistoryCircuit.Normalized.SelectedSchedule
open ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar BorderVNP.Cube
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

/-- The ordinary startup operand layout is the very one used by the packet
allocator. Transporting the layout also transports the pin-memory assertion
for the same returned path. -/
private theorem allocatedPaths {w d k time dest count : ℕ}
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (p : ReferencePacket w d)
    (op : PacketOperands) (same : op = a.operands u slot p) (F : Pins.ProcessorFields op.layout)
    (f : BroadcastFrame) (hdr : List Bool) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (bank : Bank w) (mem : Memory w) (words : Fin count → ℕ)
    (paths : ProfilePaths (Evaluator.withStartup pinGeometry) k pub mac bank mem True time dest words
      (fun guess after => ∃ trace z saved, Runs pub mac JointHeader.bootHeader bank mem trace z saved ∧
        JointHeader.BootHeaderState F f op.advice p pub hdr z saved ∧
        ∀ j < a.next, after j = Pins.preparedMemory op.layout (Pins.extendGuess guess) saved op.layout.count j)) :
    ∃ fields : Pins.ProcessorFields (a.operands u slot p).layout,
      HEq fields F ∧ ProfilePaths (Evaluator.withStartup pinGeometry) k pub mac bank mem True time dest words
        (BootResidence (F := fields) a u slot p f op.advice pub mac hdr mem bank) := by
  subst op
  exact ⟨F,HEq.rfl,paths⟩

variable {K : Type} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally W pinWidth pc reg routines a link n e : ℕ}
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
variable (reader : ChosenReader chart (teams+1) r multBits tally W pinWidth)
variable (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc reg 32 routines)
variable (S : SiteData teams r reg 32 W a) (fit : fitsWith physical reg 32 r W a teams link n e)
variable (valuation entry totals : Fin (teams+1) → ℕ) (old : Fin (teams+1) → Fin 81 → Word W)
variable (L : Routing.WireLayout (teams+1) r link)
variable [NeZero dim] {sched : Normalized.SiteSchedule paid} {depth rounds copies headerFactor Q : ℕ}
    (plan : SelectedSchedule.SeedPlan sched n r depth rounds copies headerFactor Q)
    {time p₀ seedLink inner : ℕ} {Edge : Type} [Fintype Edge] (G₀ : Wiring teams r time p₀ seedLink inner n Edge)
    (tileOrder : Fin (ExternalSew.GridHosts.tileCount (Fintype.card (Epoch.Cube dim)) depth) ≃
      (Fin (Fintype.card (Epoch.Cube dim)) → Cover.Deck (depth+2)))
    (position : (Fin (Fintype.card (Epoch.Cube dim)) → Cover.Deck (depth+2)) →
      {v : EuclideanSpace ℝ (Fin dim) // ‖v‖ ≤ 1})
    {X : Type} [Fintype X] {g : ℕ} {len : Fin n} {state : Fin g}
    (witness : DeckGrid.WiredWitness G₀ len dim (Fintype.card (Epoch.Cube dim)) depth tileOrder state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (siteID : (witness.routedFine position).Site ↪ Fin ns) (edgeID : (witness.routedFine position).Edge ↪ Fin ne)
    (portID : Fin r × Fin (publicWidth G₀) ↪ Fin np)
    (tableData : (DeckGrid.seedBundle G₀ (Fintype.card (Epoch.Cube dim)) depth tileOrder position copies).Tables K)
    (x : X → Bool)
    (wr : SelectedSchedule.WidthRanges sched (depth+1) rounds (60*TeamScales.logWidth r n)) (hm : 0<labels)
    {reserve o b : ℕ} (widths : ℕ → ℕ)
    (order : ∀ j, EnrichedOuter.Machine.Guess sched (depth+1) (fun _ _ => 60*TeamScales.logWidth r n) j ≃ Fin (widths j))
    (fits : broadcastWidth (fan sched) widths rounds ≤ reserve)
    (emit : Frame ((X ⊕ Fin reserve) ⊕ ProgramSchemas.outerPins sched (depth+1) (60*TeamScales.logWidth r n)
      (Boundary.seedFormat G₀ tileOrder position copies) rounds) (Fin o × Fin b))

local notation3 (prettyPrint := false) "M" => plan.compiled.machine
local notation3 (prettyPrint := false) "bottom" => (plan.execute G₀ tileOrder position X).choose
local notation3 (prettyPrint := false) "leaf" => plan.frozenLeaf G₀ tileOrder position witness tag siteID edgeID portID tableData x
local notation3 (prettyPrint := false) "source" => plan.frozenStart G₀ tileOrder position X
local notation3 (prettyPrint := false) "fmt" => Boundary.seedFormat G₀ tileOrder position copies
local notation "hdrPorts" => WorkWords.grouped (CoverScale.sites (Epoch.Cube dim) (depth+1))
  (copies*ExternalSew.GridHosts.inputBlockWidth r n (Fintype.card (Epoch.Cube dim)) depth)
local notation "key" => Equiv.toEmbedding (finCongr (SelectedSchedule.seedPortCount (D:=dim) depth))
local notation3 (prettyPrint := false) "aug" => plan.compiled.tapeSteps fmt hdrPorts key wr hm
local notation3 (prettyPrint := false) "history" => PackedHistoryCircuit.compile aug rounds le_rfl (repeatLeaf (fan sched) source rounds)
local notation "slots" => broadcastOrder (fan sched) widths order rounds
local notation3 (prettyPrint := false) "nativeCode" => plan.compiled.machine.nativeCode leaf bottom x rfl widths order fits
variable (D : Packing.Directory.Layout)
local notation "arena" => reader.startupArenaWith (n:=n) (reg:=reg) physical a link L.header
local notation "fresh" => StartupArena.next arena + 7*D.candidates
variable (gateCeiling : ℕ)
local notation "table" => reservedGeometryTable history slots fits emit x gateCeiling
local notation "off" => StartupArena.literal arena/4
local notation "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size table) o b*W) r
local notation "st" => Allocation.stripe fresh reserve (Table.size table) o b off ell
local notation "extWords" => fun u : Fin (teams+1) => Allocation.fields (old u) fresh reserve (Table.size table) o b off ell
local notation "place" => fun u : Fin (teams+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extWords u)
local notation "geometryBits" => fun _ : Fin (teams+1) => GeometryAdvice.serialized (GeometryAdvice.packet (w := W)
  fresh (Allocation.packed fresh reserve (Table.size table) o b W) table (fun i => StartupArena.broadcastBase arena+1+Fin.val i))
variable (boot : GeometryAdvice.Stripe) (bootBits : Fin (teams+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)
local notation "start" => freeStartWith physical r 32 reg W n
local notation "sites" => reader.startupSitesWith physical P S place fit D boot st bootBits geometryBits strings L.header
variable {axes groups cap claimsDim : ℕ} (physicalHeader : JointHeader.PositiveFields reserve axes groups cap (teams+1) claimsDim tally)
local notation "hdr" => JointHeader.PositiveFields.bits physicalHeader
local notation "word" => JointHeader.PositiveFields.profile physicalHeader

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2800000 in
/-- For an encoded original history the signed geometry prefix returns on
every private pin choice. Its actual emitted words and resident boot memory
are available together at the same return, in the chosen packet allocator. -/
theorem ChosenReader.frozen_profile_chosen_paths_physical
    (gateFit : (geometryTable history slots fits emit x).size ≤ gateCeiling) (length : (hdr).length = L.header)
    (wire : HeaderExterior L hdr) (u : Fin (teams+1))
    (pin : Fin indexWidth → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (regions : JointRoom D start a boot st) (copiesFit : reader.packetBitCount ≤ r) (width : b ≤ W)
    (endFits : Allocation.stop fresh reserve gateCeiling o b W < 2^W)
    (hist : (packHistory leaf plan.compiled.machine.epoch rounds).Index) (writes : (nativeCode hist).val = word) :
    let T := sites
    let B := reader.siteOperandsWith physical P S place fit L.header u
    let refPacket := reader.packetAt (place u)
    let pub := T.publicWords u
    let G := wiringWith physical P T indexWidth link n e fit
    let F := G.processorFields u pin wire.val B.layout.ibase B.layout.hbase B.layout.starbase
    let f := G.transferFrame u L.header B.broadcastBase
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
    let time := jointBudget refPacket.bits.length W+f.readTicks+2+((pinSetup.slots+17*B.layout.count+1)+
      GeometryAdviceRate.ticks gateCeiling reserve o b W)
    let dest := Allocation.dest fresh reserve gateCeiling o b
    let slot := adviceOffsetWith physical r 32 reg W n
    ∃ fields : Pins.ProcessorFields ((arena).operands u slot refPacket).layout,
      HEq fields F ∧ ProfilePaths (Evaluator.withStartup pinGeometry) B.layout.guessWidth pub mac bank initial True time dest
        (emittedWords history slots fits emit x (nativeCode hist).val)
        (BootResidence (F := fields) arena u slot refPacket f B.advice pub mac hdr initial bank) := by
  intro T B refPacket pub G F f initial time dest slot
  have original := reader.siteOperands_arenaWith physical P S fit valuation entry totals extWords L u
  obtain ⟨paths,eff⟩ := (reader.frozen_profile_positive_sites physical P S fit valuation entry totals old L plan
    G₀ tileOrder position witness tag siteID edgeID portID tableData x wr hm widths order fits emit D gateCeiling
    boot bootBits strings physicalHeader gateFit length wire u pin mac bank regions copiesFit width endFits).2 hist writes
  apply allocatedPaths arena u slot refPacket B original F f hdr pub mac bank initial
  constructor
  · exact iff_true_intro ⟨paths (fun _ => false)⟩
  · intro _
    refine ⟨paths,fun g => ⟨(eff g).1,(eff g).2.1,(eff g).2.2.1,fun i => ?_⟩⟩
    have read := plan.compiled.machine.projected_emittedWords leaf bottom x rfl widths order fits aug source emit
      (q := hist) rfl i
    rw [writes] at read
    rw [writes]
    exact ((eff g).2.2.2.2.2.2 i).trans read.symm
  · intro z g same
    obtain ⟨v,rfl⟩ := paths.surjective z
    obtain rfl : v=g := List.ofFn_injective ((eff v).1.symm.trans same)
    exact (eff v).2.2.2.1

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2800000 in
/-- Enumerate the native returns of the encoded history in the allocated pin layout. -/
theorem ChosenReader.frozen_profile_chosen_paths
    (gateFit : (geometryTable history slots fits emit x).size ≤ gateCeiling) (length : (hdr).length = L.header)
    (wire : HeaderExterior L hdr) (u : Fin (teams+1))
    (pin : Fin indexWidth → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (regions : JointRoom D start a boot st) (copiesFit : reader.packetBitCount ≤ r) (width : b ≤ W)
    (endFits : Allocation.stop fresh reserve gateCeiling o b W < 2^W)
    (hist : (packHistory leaf plan.compiled.machine.epoch rounds).Index) (writes : (nativeCode hist).val = word) :
    let T := sites
    let B := reader.siteOperandsWith physical P S place fit L.header u
    let refPacket := reader.packetAt (place u)
    let pub := T.publicWords u
    let G := wiringWith physical P T indexWidth link n e fit
    let F := G.processorFields u pin wire.val B.layout.ibase B.layout.hbase B.layout.starbase
    let f := G.transferFrame u L.header B.broadcastBase
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
    let time := jointBudget refPacket.bits.length W+f.readTicks+2+((pinSetup.slots+17*B.layout.count+1)+
      GeometryAdviceRate.ticks gateCeiling reserve o b W)
    let dest := Allocation.dest fresh reserve gateCeiling o b
    let slot := adviceOffsetWith physical r 32 reg W n
    ∃ fields : Pins.ProcessorFields ((arena).operands u slot refPacket).layout,
      ProfilePaths (Evaluator.withStartup pinGeometry) B.layout.guessWidth pub mac bank initial True time dest
        (emittedWords history slots fits emit x (nativeCode hist).val)
        (BootResidence (F := fields) arena u slot refPacket f B.advice pub mac hdr initial bank) := by
  obtain ⟨fields,_,paths⟩ := reader.frozen_profile_chosen_paths_physical physical P S fit valuation entry totals old L plan
    G₀ tileOrder position witness tag siteID edgeID portID tableData x wr hm widths order fits emit D gateCeiling
    boot bootBits strings physicalHeader gateFit length wire u pin mac bank regions copiesFit width endFits hist writes
  exact ⟨fields,paths⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryFrozenHeaderSelection
section
/-! # Physical selection of one history across arbitrary signed declarations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput DiagonalResidueRAM
open VPVNP BurstRAM RAMTape TeamContraction TeamContraction.ProcessorSlots VerifierNetwork
open RoutingISA RoutingISA.Pins GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit
open Shortening Adaptive Packing Epoch.Round RoutingISA.Evaluator
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter PublicCapacity
open Cover Packing.Inherited Packing.Inherited.FrozenTape PackedHistoryCircuit.Normalized.SelectedSchedule
open ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar BorderVNP.Cube
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {K : Type} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally W pinWidth pc reg routines a link n e : ℕ}
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
variable (reader : ChosenReader chart (teams+1) r multBits tally W pinWidth)
variable (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc reg 32 routines)
variable (S : SiteData teams r reg 32 W a) (fit : fitsWith physical reg 32 r W a teams link n e)
variable (valuation entry totals : Fin (teams+1) → ℕ) (old : Fin (teams+1) → Fin 81 → Word W)
variable (L : Routing.WireLayout (teams+1) r link)
variable [NeZero dim] {sched : Normalized.SiteSchedule paid} {depth rounds copies headerFactor Q : ℕ}
    (plan : SelectedSchedule.SeedPlan sched n r depth rounds copies headerFactor Q)
    {time p₀ seedLink inner : ℕ} {Edge : Type} [Fintype Edge] (G₀ : Wiring teams r time p₀ seedLink inner n Edge)
    (tileOrder : Fin (ExternalSew.GridHosts.tileCount (Fintype.card (Epoch.Cube dim)) depth) ≃
      (Fin (Fintype.card (Epoch.Cube dim)) → Cover.Deck (depth+2)))
    (position : (Fin (Fintype.card (Epoch.Cube dim)) → Cover.Deck (depth+2)) →
      {v : EuclideanSpace ℝ (Fin dim) // ‖v‖ ≤ 1})
    {X : Type} [Fintype X] {g : ℕ} {len : Fin n} {state : Fin g}
    (witness : DeckGrid.WiredWitness G₀ len dim (Fintype.card (Epoch.Cube dim)) depth tileOrder state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (siteID : (witness.routedFine position).Site ↪ Fin ns) (edgeID : (witness.routedFine position).Edge ↪ Fin ne)
    (portID : Fin r × Fin (publicWidth G₀) ↪ Fin np)
    (tableData : (DeckGrid.seedBundle G₀ (Fintype.card (Epoch.Cube dim)) depth tileOrder position copies).Tables K)
    (x : X → Bool)
    (wr : SelectedSchedule.WidthRanges sched (depth+1) rounds (60*TeamScales.logWidth r n)) (hm : 0<labels)
    {reserve o b : ℕ} (widths : ℕ → ℕ)
    (order : ∀ j, EnrichedOuter.Machine.Guess sched (depth+1) (fun _ _ => 60*TeamScales.logWidth r n) j ≃ Fin (widths j))
    (fits : broadcastWidth (fan sched) widths rounds ≤ reserve)
    (emit : Frame ((X ⊕ Fin reserve) ⊕ ProgramSchemas.outerPins sched (depth+1) (60*TeamScales.logWidth r n)
      (Boundary.seedFormat G₀ tileOrder position copies) rounds) (Fin o × Fin b))

local notation3 (prettyPrint := false) "M" => plan.compiled.machine
local notation3 (prettyPrint := false) "bottom" => (plan.execute G₀ tileOrder position X).choose
local notation3 (prettyPrint := false) "leaf" => plan.frozenLeaf G₀ tileOrder position witness tag siteID edgeID portID tableData x
local notation3 (prettyPrint := false) "source" => plan.frozenStart G₀ tileOrder position X
local notation3 (prettyPrint := false) "fmt" => Boundary.seedFormat G₀ tileOrder position copies
local notation "hdrPorts" => WorkWords.grouped (CoverScale.sites (Epoch.Cube dim) (depth+1))
  (copies*ExternalSew.GridHosts.inputBlockWidth r n (Fintype.card (Epoch.Cube dim)) depth)
local notation "key" => Equiv.toEmbedding (finCongr (SelectedSchedule.seedPortCount (D:=dim) depth))
local notation3 (prettyPrint := false) "aug" => plan.compiled.tapeSteps fmt hdrPorts key wr hm
local notation3 (prettyPrint := false) "history" => PackedHistoryCircuit.compile aug rounds le_rfl (repeatLeaf (fan sched) source rounds)
local notation "slots" => broadcastOrder (fan sched) widths order rounds
local notation3 (prettyPrint := false) "nativeCode" => plan.compiled.machine.nativeCode leaf bottom x rfl widths order fits
variable (D : Packing.Directory.Layout)
local notation "arena" => reader.startupArenaWith (n:=n) (reg:=reg) physical a link L.header
local notation "fresh" => StartupArena.next arena + 7*D.candidates
variable (gateCeiling : ℕ)
local notation "table" => reservedGeometryTable history slots fits emit x gateCeiling
local notation "off" => StartupArena.literal arena/4
local notation "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size table) o b*W) r
local notation "st" => Allocation.stripe fresh reserve (Table.size table) o b off ell
local notation "extWords" => fun u : Fin (teams+1) => Allocation.fields (old u) fresh reserve (Table.size table) o b off ell
local notation "place" => fun u : Fin (teams+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extWords u)
local notation "geometryBits" => fun _ : Fin (teams+1) => GeometryAdvice.serialized (GeometryAdvice.packet (w := W)
  fresh (Allocation.packed fresh reserve (Table.size table) o b W) table (fun i => StartupArena.broadcastBase arena+1+Fin.val i))
variable (boot : GeometryAdvice.Stripe) (bootBits : Fin (teams+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)
local notation "start" => freeStartWith physical r 32 reg W n
local notation "sites" => reader.startupSitesWith physical P S place fit D boot st bootBits geometryBits strings L.header
variable {axes groups cap claimsDim : ℕ} (physicalHeader : JointHeader.PositiveFields reserve axes groups cap (teams+1) claimsDim tally)
local notation "hdr" => JointHeader.PositiveFields.bits physicalHeader
local notation "word" => JointHeader.PositiveFields.profile physicalHeader


set_option maxRecDepth 8000 in
set_option maxHeartbeats 3600000 in
/-- One returning physical site determines the unique frozen history. Every
site on every positive declaration with the same profile then enumerates its
own pin choices and reads the same history's packet, with its own saved boot
fields and initial memory. -/
theorem ChosenReader.frozen_profile_header_selection
    (gateFit : (geometryTable history slots fits emit x).size ≤ gateCeiling) (length : (hdr).length = L.header)
    (regions : JointRoom D start a boot st) (copiesFit : reader.packetBitCount ≤ r) (width : b ≤ W)
    (endFits : Allocation.stop fresh reserve gateCeiling o b W < 2^W)
    (first : HeaderExterior L hdr) (team : Fin (teams+1)) (initialPin : Fin indexWidth → Bool)
    (ops : TeamOpcode.Macros W 8) (registers : Bank W) :
    let T := sites
    let G := wiringWith physical P T indexWidth link n e fit
    let op := reader.siteOperandsWith physical P S place fit L.header team
    let firstFields := G.processorFields team initialPin first.val op.layout.ibase op.layout.hbase op.layout.starbase
    let firstMem := RAMMemory.initialMemory firstFields.header.length (TeamTapeInputEmit.headerWord W firstFields.header)
    Nonempty (Returns (Evaluator.withStartup pinGeometry) (T.publicWords team) ops registers firstMem) ↔
      ∃! hist : (packHistory leaf plan.compiled.machine.epoch rounds).Index,
        (nativeCode hist).val=word ∧
        ∀ (p : JointHeader.PositiveFields reserve axes groups cap (teams+1) claimsDim tally),
          p.profile=word → ∀ (wire : HeaderExterior L p.bits) (u : Fin (teams+1))
            (pin : Fin indexWidth → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W),
          let B := reader.siteOperandsWith physical P S place fit L.header u
          let pk := reader.packetAt (place u)
          let pub := T.publicWords u
          let F := G.processorFields u pin wire.val B.layout.ibase B.layout.hbase B.layout.starbase
          let f := G.transferFrame u L.header B.broadcastBase
          let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
          let time := jointBudget pk.bits.length W+f.readTicks+2+((pinSetup.slots+17*B.layout.count+1)+
            GeometryAdviceRate.ticks gateCeiling reserve o b W)
          let dest := Allocation.dest fresh reserve gateCeiling o b
          let slot := adviceOffsetWith physical r 32 reg W n
          ∃ fields : Pins.ProcessorFields ((arena).operands u slot pk).layout, HEq fields F ∧
            ProfilePaths (Evaluator.withStartup pinGeometry) B.layout.guessWidth pub mac bank initial True time dest
              (emittedWords history slots fits emit x (nativeCode hist).val)
              (BootResidence (F:=fields) arena u slot pk f B.advice pub mac p.bits initial bank) := by
  intro T G op firstFields firstMem
  constructor
  · intro returned
    have read := reader.frozen_profile_positive_sites physical P S fit valuation entry totals old L plan G₀ tileOrder
      position witness tag siteID edgeID portID tableData x wr hm widths order fits emit D gateCeiling boot bootBits
      strings physicalHeader gateFit length first team initialPin ops registers regions copiesFit width endFits
    obtain ⟨hist,decoded,unique⟩ := read.1.mp returned
    refine ⟨hist,⟨decoded,?_⟩,fun other evidence => unique other evidence.1⟩
    intro p same wire u pin mac bank
    have copied := p.bits_length.trans (physicalHeader.bits_length.symm.trans length)
    exact reader.frozen_profile_chosen_paths_physical physical P S fit valuation entry totals old L plan G₀ tileOrder
      position witness tag siteID edgeID portID tableData x wr hm widths order fits emit D gateCeiling boot bootBits
      strings p gateFit copied wire u pin mac bank regions copiesFit width endFits hist (decoded.trans same.symm)
  · rintro ⟨hist,⟨_,paths⟩,_⟩
    obtain ⟨_,_,observed⟩ := paths physicalHeader rfl first team initialPin ops registers
    exact observed.passes.mpr trivial

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenReportReaders
section
/-! # The signed report readers of the selected geometric history -/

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
    (parameters : RoutingISA.SignedTaskArena.Parameters)
    (param : PairedParameters k s ≃ Fin parameters.parameters)
    (scalar : Gadget ≃ Fin parameters.report.gadgets)
    {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
local notation3 (prettyPrint := false) "code" => param.toEmbedding.trans Fin.valEmbedding
local notation3 (prettyPrint := false) "num" => scalar.toEmbedding.trans Fin.valEmbedding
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
    (pos : e.Entry → Gadget)
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation3 (prettyPrint := false) "M" => (C).machine
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
local notation3 (prettyPrint := false) "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local notation3 (prettyPrint := false) "net" => EnrichedTape.network (pins := pins) p fit position free count M leaf rfl q
local notation3 (prettyPrint := false) "host" => ((Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2))).symm.toEmbedding.trans
  (enrichedOuterHosts M leaf q).site)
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

local notation3 (prettyPrint := false) "B" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap

variable (arenaBase profileBits : ℕ)
local notation3 (prettyPrint := false) "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "task" => (SignedTaskArena.Layout.mk arena (cube.cubeID e) parameters)
variable (frame origin : ℕ)
local notation3 (prettyPrint := false) "chart" =>
  reportLayout (task).before (task).after frame
    (RoutingOutputs.controlsBase origin (arena).cables cells (deliveries).entries ((R+1)*tiles))
    parameters.parameters parameters.siteWidth parameters.bodyCap (arena).stop
local notation3 (prettyPrint := false) "home" => fun j : Fin (deliveries).entries => (B).cell (original j)
local notation3 (prettyPrint := false) "charges" => placedSize net (B).programs
local notation3 (prettyPrint := false) "sourceSlot" => fun j : Fin (deliveries).entries =>
  (arena).cellBank+(home j).val*(arena).cellStride+
    (RoutingOutputs.NativeDemands.destination net cell edge port deliveries original live gap (.inl j)).2
local notation3 (prettyPrint := false) "boxStart" => fun j : Fin (deliveries).entries =>
  siteBase net (B).cell (home j) (B).siteID charges (Subtype.mk (original j) rfl)
local notation3 (prettyPrint := false) "bundleIdx" =>
  (descriptionOrder (leaf).val.pack ((fan S)^T) tiles (deliveries).entries rfl order).trans
    (Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2)))
local notation3 (prettyPrint := false) "ch" => (groupedGridRows G₀ axes d order position copies).edge
local notation3 (prettyPrint := false) "gp" => (Equiv.refl (Fin tiles)).toEmbedding


open BorderVNP.Cube.Physical.NativeLedger EnrichedTape
attribute [local instance] WiredWitness.reportDeckEq

/-- The nested row-major team indices of this same signed execution. -/
noncomputable local instance frozenLedgerTeams {q₀ m₀ t₀ : ℕ} : Fintype (Port q₀ (Fin m₀ × Unit) t₀) :=
  Replay.batchFinite q₀ (Fin m₀ × Unit) t₀

local notation3 (prettyPrint := false) "coreRows" => fun c : Fin (B).cells =>
  (BundleDirectory.sourceRows home c.val).map (fun j => W.seedCoreBundle position code sites edges ports
    (bundleIdx j).2 (sourceSlot j) (boxStart j) copies)
local notation3 (prettyPrint := false) "rr(" v ")" => plan.signedReceivedRows p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits (fun _ => frame)
  (fun _ => origin) (v).val
variable (pin : Ports (fun _ : FreeBlock R (GridHosts.tileCount (Fintype.card (Cube D)) d) =>
    GridHosts.inputBlockWidth r (k+1) (Fintype.card (Cube D)) d))
    (tape : Fin (R+1) → ℕ → Bool) (start : Fin (R+1) → ℕ) (cursor : Fin (R+1) → ReportCursor)
local notation3 (prettyPrint := false) "sourceCell(" v "," raw "," j ")" => (rr(v)).assignedAt net (B).cell (B).siteID
  (B).edgeID (B).portID (B).programs (B).owners (B).slot pin (B).owner coreRows (v).val raw (j).1 (j).2
local notation3 (prettyPrint := false) "atReport(" v "," v0 ")" => (rr(v)).reportedWithTape tape start v0
local notation3 (prettyPrint := false) "stages(" v "," raw "," c ")" => CellAddresses.bank net (B).cell c charges
  (privateWires net (B).cell charges c ((raw) c)) (privateStaging net (B).cell charges c ((raw) c))
  (pathSupply net (B).cell (B).edgeID (B).portID (B).owners (B).slot pin (v).val c)
local notation3 (prettyPrint := false) "currentPath(" v "," raw ")" => rawPath net (B).cell (B).edgeID (B).programs (B).owners (v).val raw
local notation3 (prettyPrint := false) "stageWidth" => plan.signedCore_widths p fit W position code sites edges ports
  table words good seeds free count pos num hp q cube α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "assignment(" v "," raw ")" => extractBottom net (B).cell (B).siteID charges (B).owners
  slabs (fun _ => copies) (fun _ j => retainedLocation net (B).programs host slabs (fun _ => copies) stageWidth j) (v).val raw
local notation3 (prettyPrint := false) "traced(" v "," raw ")" =>
  EnrichedTape.tags p fit W position free count M leaf rfl y hy pos hp.block q (hidden (assignment(v,raw)))
local notation3 (prettyPrint := false) "numTags(" v "," raw ")" => numberTables param scalar (traced(v,raw)).tags
local notation3 (prettyPrint := false) "numWords(" v "," raw ")" => (traced(v,raw)).words.number
  (SewnTape.teamNumber (fan S) T copies R count) param scalar
local notation3 (prettyPrint := false) "members(" v ")" => (t : Fin (R+1)) × Fin ((rr(v)).cells t).length

/-- Every published report cell was visited by the actual owner on this returned path. -/
theorem signedReportVisitOwner (v : (B).Route cube.width) (raw : (B).Bank) (j : members(v)) :
    pathCellOwner (packed).label ((B).owners v.val.1) (currentPath(v,raw)) ((rr(v)).order j)=j.1 :=
  plan.signedReceivedRows_owner p fit W position code sites edges ports table words good seeds free count pos num hp q
    cube α ξ calibrated lit hd number parameters arenaBase profileBits (fun _ => frame) (fun _ => origin) v.val j.1 j.2

local notation3 (prettyPrint := false) "visitOwner(" v "," raw ")" => plan.signedReportVisitOwner p fit W position
  parameters param scalar sites edges ports table words good seeds free count pos hp q cube α ξ calibrated lit hd number
  arenaBase profileBits frame origin v raw
/-- The complete operand readers on the actual frozen packet, at its real returned team and cell order. -/
noncomputable abbrev signedReportReaderAt (v : (B).Route cube.width) (raw : (B).Bank) (t : Fin (R+1)) :=
  (rr(v)).pathReportReaders (N := net) («cell» := (B).cell) (l := chart) («B» := Nat.clog 2 (r*(2*k+1)+1))
    (B).slot (numTags(v,raw)) pin (numWords(v,raw)) (packed).label ((B).owners v.val.1) (currentPath(v,raw))
    (visitOwner(v,raw)) tape start t

local notation3 (prettyPrint := false) "growth" => plan.signedCore_wellFormed p fit W position code sites edges ports
  table words good seeds free count pos num hp q cube α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "tagAgreement" => plan.signedCore_model p fit W position code sites edges ports
  table words good seeds free count y hy pos num hp q cube α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "recordsAt(" v "," raw ")" => fun j : Fin (deliveries).entries =>
  CellSparse.lookup (stages(v,raw,home j) ++ (atReport(v,home j)).bits)

local notation3 (prettyPrint := false) "assignedSources(" v "," raw ")" => fun j : members(v) => sourceCell(v,raw,j)
local notation3 (prettyPrint := false) "frozenBase(" v "," raw ")" => (rr(v)).reportSourceBank
  (assignedSources(v,raw)) home
local notation3 (prettyPrint := false) "retained(" banks ")" => W.retainedBundle (copies:=copies) position bundleIdx
  code sites edges ports ch gp sourceSlot boxStart banks

/-- Appending the reported tally preserves the chosen parameter digit from each original work slab. -/
private theorem signedLedgerBank (v : (B).Route cube.width) (raw : (B).Bank) (j : Fin (deliveries).entries) :
    retained(recordsAt(v,raw)) j = retained(frozenBase(v,raw)) j := by
  let dir := B
  let rc := rr(v)
  let src := fun j : members(v) => sourceCell(v,raw,j)
  let cores := coreRows
  let out := rc.reportedWithTape tape start
  let pre := fun c : Fin dir.cells => stages(v,raw,c)
  let primal := fun j : Fin (deliveries).entries => CellSparse.lookup (pre (home j))
  let actual := recordsAt(v,raw)
  have bankEq : rc.reportSourceBank src home = primal :=
    funext (rc.sourceBank_assignedAt net dir.cell dir.siteID dir.edgeID dir.portID dir.programs dir.owners dir.slot
      pin dir.owner cores v.val raw home)
  change retained(actual) j = retained(rc.reportSourceBank src home) j
  rw [bankEq]
  exact W.retainedBundle_host_bank_append position bundleIdx code sites edges ports ch gp sourceSlot boxStart
      net dir.cell dir.siteID dir.programs host stageWidth (fun c => privateWires net dir.cell charges c (raw c))
      (fun c => privateStaging net dir.cell charges c (raw c))
      (pathSupply net dir.cell dir.edgeID dir.portID dir.owners dir.slot pin v.val) (fun _ => rfl)
      (fun c => (out c).bits) j

/-- The physical size fields span the private word and supplied boundary of exactly this staged cell. -/
private theorem signedLedgerExtent (v : (B).Route cube.width) (raw : (B).Bank) (j : members(v)) :
    (((rr(v)).cells j.1).get j.2).privateWires+(((rr(v)).cells j.1).get j.2).supplied =
      (sourceCell(v,raw,j)).privateWires+(sourceCell(v,raw,j)).boundary.length :=
  (B).received_extent (rr(v)) pin coreRows (v,raw) j.1 j.2
    (plan.signedReceivedRows_widths p fit W position code sites edges ports table words good seeds free
      count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits (fun _ => frame)
      (fun _ => origin) v.val j.1 j.2)

local notation3 (prettyPrint := false) "lengthsAt(" v "," raw ")" => signedLedgerExtent plan p fit W position
  parameters param scalar sites edges ports table words good seeds free count pos hp q cube α ξ calibrated lit hd number
  arenaBase profileBits frame origin pin v raw
local notation3 (prettyPrint := false) "sameAt(" v "," raw ")" => signedLedgerBank plan p fit W position
  parameters param scalar sites edges ports table words good seeds free count pos hp q cube α ξ calibrated lit hd number
  arenaBase profileBits frame origin pin tape start v raw

/-- Reconstruct each original birth receipt on its actual augmented bank, then carry the observed digits
through the compiled path to the numbered power occurrences. -/
private theorem signedObservedPowers {w₀ order₀ : ℕ} (v : (B).Route cube.width) (raw : (B).Bank)
    (pass : ∀ j : members(v), (sourceCell(v,raw,j)).Passing w₀ order₀)
    (ret : ∀ j : members(v), ∃ time, (sourceCell(v,raw,j)).Returns w₀ order₀ (atReport(v,(rr(v)).order j)) time)
    : EnrichedTape.SeedReportObserved (l:=chart) p fit W position free count M leaf rfl y hy pos hp.block q
      (hidden (assignment(v,raw))) (B).slot (currentPath(v,raw)) pin bundleIdx param sites edges ports ch gp
      sourceSlot boxStart (recordsAt(v,raw)) := by
  let dir := B
  let rc := rr(v)
  let src := fun j : members(v) => sourceCell(v,raw,j)
  let cores := coreRows
  let out := rc.reportedWithTape tape start
  let pre := fun c : Fin dir.cells => stages(v,raw,c)
  let primal := fun j : Fin (deliveries).entries => CellSparse.lookup (pre (home j))
  let actual := recordsAt(v,raw)
  let stored := plan.signedReceivedRows_bundles p fit W position code sites edges ports table words good seeds free
    count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits (fun _ => frame) (fun _ => origin) v.val
  have bankEq : rc.reportSourceBank src home = primal :=
    funext (rc.sourceBank_assignedAt net dir.cell dir.siteID dir.edgeID dir.portID dir.programs dir.owners dir.slot
      pin dir.owner cores v.val raw home)
  have grouped := W.returned_seed_rows position bundleIdx code sites edges ports ch gp sourceSlot boxStart rc tape start
    src (fun _ => rfl) pass ret home (fun _ _ => false) (fun _ => rfl) (fun j => stored j.1 j.2)
  rw [bankEq] at grouped
  let baseDir := fun c : Fin dir.cells => FinalCell.directory dir.owner net (fun x => (dir.cell x).val)
    dir.siteID dir.edgeID dir.portID (fun x => (dir.programs x).program) c.val (rc.countReports net dir.cell dir.programs c)
  have checked (c : Fin dir.cells) := rc.returnedCertificate_assignedAt net dir.cell dir.siteID dir.edgeID dir.portID
    dir.programs dir.owners dir.slot pin dir.owner cores v.val raw tape start pass ret c
  have originalCore := dir.corePassed_of_received rc pin cores (v,raw) host slabs (fun _ => copies) stageWidth num
    (fun z => (EnrichedTape.tags p fit W position free count M leaf rfl y hy pos hp.block q (hidden z)).tags)
    tagAgreement (fun x => (growth x).1) (fun x => (growth x).2.1) (fun x => (growth x).2.2.1) pass
  have observations := frozenSigned_reportSource p fit W position code sites edges ports table C words good seeds
    free count y hy pos num hp q dir.cell dir.siteID dir.owners dir.slot pin v.val raw bundleIdx sourceSlot boxStart out
    baseDir originalCore grouped (dir.returnedBank_extent rc pin cores (v,raw) tape start (lengthsAt(v,raw)))
    (fun _ => rfl) (fun c => ⟨_,checked c⟩)
  exact (C).frozenNumberedSeedObserved (l:=chart) p fit W position sites edges ports table
    words good seeds (num ∘ pos) free count y hy pos hp q (hidden (assignment(v,raw))) dir.slot (currentPath(v,raw))
    pin param bundleIdx sourceSlot boxStart actual observations

include cursor in
/-- The augmented private checker, the ordered report writer, and the
selected owner's tally supply these readers on one and the same native path. -/
noncomputable def signedReportReaders {w₀ order₀ : ℕ} (v : (B).Route cube.width) (raw : (B).Bank)
    (pass : ∀ j : members(v), (sourceCell(v,raw,j)).Passing w₀ order₀)
    (ret : ∀ j : members(v), ∃ time, (sourceCell(v,raw,j)).Returns w₀ order₀ (atReport(v,(rr(v)).order j)) time)
    (t : Fin (R+1)) :
    plan.signedReportReaderAt p fit W position parameters param scalar sites edges ports table words good seeds
      free count y hy pos hp q cube α ξ calibrated lit hd number arenaBase profileBits frame origin pin tape start v raw t := by
  let rc := rr(v)
  exact EnrichedTape.recoveredTermReaders (l:=chart) p fit W position free count M leaf rfl y hy pos hp.block q
    B (packed).label v raw pin rc param scalar bundleIdx sites edges ports ch gp sourceSlot boxStart
    (fun _ _ => false) host stageWidth (fun x => (growth x).1) (fun x => (growth x).2.1)
    (fun x => (growth x).2.2.1) tape start cursor tagAgreement pass ret (lengthsAt(v,raw))
    (fun j => plan.signedReceivedRows_bundles p fit W position code sites edges ports table words good seeds free
      count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits
      (fun _ => frame) (fun _ => origin) v.val j.1 j.2) (visitOwner(v,raw)) (recordsAt(v,raw)) (sameAt(v,raw))
    (signedObservedPowers plan p fit W position parameters param scalar sites edges ports table words good seeds
      free count y hy pos hp q cube α ξ calibrated lit hd number arenaBase profileBits frame origin pin tape start
      v raw pass ret) t

local notation3 (prettyPrint := false) "batchCells(" v "," raw ")" =>
  (rr(v)).assigned net (B).cell (B).siteID (B).edgeID (B).portID (B).programs (B).owners (B).slot pin (B).owner
    coreRows (v).val raw
local notation3 (prettyPrint := false) "returnedProposal(" v "," raw "," pass ")" =>
  ((rr(v)).physicalReportEquiv net (B).cell (B).siteID (B).edgeID (B).portID (B).programs (B).owners (B).slot pin
    (B).owner coreRows (v).val raw (rr(v)).cells (fun _ => rfl)).symm
    (DiagonalTallyCellReports.canonicalReports (batchCells(v,raw)) pass)

include cursor in
/-- On the canonical inverse, the only hypothesis is that the decoded batch
passed. Its actual native report tape supplies each individual returning cell. -/
noncomputable def signedCanonicalReportReaders {w₀ order₀ : ℕ} (v : (B).Route cube.width) (raw : (B).Bank)
    (pass : ∀ u c, c ∈ batchCells(v,raw) u → c.Passing w₀ order₀) (t : Fin (R+1)) :
    plan.signedReportReaderAt p fit W position parameters param scalar sites edges ports table words good seeds
      free count y hy pos hp q cube α ξ calibrated lit hd number arenaBase profileBits frame origin pin
      ((rr(v)).sourceReportStream (returnedProposal(v,raw,pass))) (fun _ => 0) v raw t := by
  let rc := rr(v)
  have passes := rc.assignedAt_passing net (B).cell (B).siteID (B).edgeID (B).portID (B).programs (B).owners (B).slot
    pin (B).owner coreRows v.val raw pass
  have returns := rc.canonical_individual_returns net (B).cell (B).siteID (B).edgeID (B).portID (B).programs (B).owners
    (B).slot pin (B).owner coreRows v.val raw pass
  exact plan.signedReportReaders p fit W position parameters param scalar sites edges ports table words good seeds
    free count y hy pos hp q cube α ξ calibrated lit hd number arenaBase profileBits frame origin pin
    (rc.sourceReportStream (returnedProposal(v,raw,pass))) (fun _ => 0) cursor v raw passes returns t

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedReturnedFinish
section
/-! # The canonical positive finish on a selected original signed assignment -/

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
    (parameters : RoutingISA.SignedTaskArena.Parameters)
    (param : PairedParameters k s ≃ Fin parameters.parameters)
    (scalar : Gadget ≃ Fin parameters.report.gadgets)
    {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
local notation3 (prettyPrint := false) "code" => param.toEmbedding.trans Fin.valEmbedding
local notation3 (prettyPrint := false) "num" => scalar.toEmbedding.trans Fin.valEmbedding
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
    (pos : e.Entry → Gadget)
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation3 (prettyPrint := false) "M" => (C).machine
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
local notation3 (prettyPrint := false) "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local notation3 (prettyPrint := false) "net" => EnrichedTape.network (pins := pins) p fit position free count M leaf rfl q
local notation3 (prettyPrint := false) "host" => ((Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2))).symm.toEmbedding.trans
  (enrichedOuterHosts M leaf q).site)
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

local notation3 (prettyPrint := false) "B" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap

variable (arenaBase profileBits : ℕ)
local notation3 (prettyPrint := false) "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "task" => (SignedTaskArena.Layout.mk arena (cube.cubeID e) parameters)
variable (frame origin : ℕ)
local notation3 (prettyPrint := false) "chart" =>
  reportLayout (task).before (task).after frame
    (RoutingOutputs.controlsBase origin (arena).cables cells (deliveries).entries ((R+1)*tiles))
    parameters.parameters parameters.siteWidth parameters.bodyCap (arena).stop
local notation3 (prettyPrint := false) "home" => fun j : Fin (deliveries).entries => (B).cell (original j)
local notation3 (prettyPrint := false) "charges" => placedSize net (B).programs
local notation3 (prettyPrint := false) "sourceSlot" => fun j : Fin (deliveries).entries =>
  (arena).cellBank+(home j).val*(arena).cellStride+
    (RoutingOutputs.NativeDemands.destination net cell edge port deliveries original live gap (.inl j)).2
local notation3 (prettyPrint := false) "boxStart" => fun j : Fin (deliveries).entries =>
  siteBase net (B).cell (home j) (B).siteID charges (Subtype.mk (original j) rfl)
local notation3 (prettyPrint := false) "bundleIdx" =>
  (descriptionOrder (leaf).val.pack ((fan S)^T) tiles (deliveries).entries rfl order).trans
    (Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2)))


open BorderVNP.Cube.Physical.NativeLedger EnrichedTape
attribute [local instance] WiredWitness.reportDeckEq

attribute [local instance] frozenLedgerTeams

local notation3 (prettyPrint := false) "coreRows" => fun c : Fin (B).cells =>
  (BundleDirectory.sourceRows home c.val).map (fun j => W.seedCoreBundle position code sites edges ports
    (bundleIdx j).2 (sourceSlot j) (boxStart j) copies)
local notation3 (prettyPrint := false) "rr(" v ")" => plan.signedReceivedRows p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits (fun _ => frame)
  (fun _ => origin) (v).val
variable (pin : Ports (fun _ : FreeBlock R (GridHosts.tileCount (Fintype.card (Cube D)) d) =>
    GridHosts.inputBlockWidth r (k+1) (Fintype.card (Cube D)) d))
    (cursor : Fin (R+1) → ReportCursor)
local notation3 (prettyPrint := false) "currentPath(" v "," raw ")" => rawPath net (B).cell (B).edgeID (B).programs (B).owners (v).val raw
local notation3 (prettyPrint := false) "stageWidth" => plan.signedCore_widths p fit W position code sites edges ports
  table words good seeds free count pos num hp q cube α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "assignment(" v "," raw ")" => extractBottom net (B).cell (B).siteID charges (B).owners
  slabs (fun _ => copies) (fun _ j => retainedLocation net (B).programs host slabs (fun _ => copies) stageWidth j) (v).val raw
local notation3 (prettyPrint := false) "traced(" v "," raw ")" =>
  EnrichedTape.tags p fit W position free count M leaf rfl y hy pos hp.block q (hidden (assignment(v,raw)))
local notation3 (prettyPrint := false) "numTags(" v "," raw ")" => numberTables param scalar (traced(v,raw)).tags
local notation3 (prettyPrint := false) "numWords(" v "," raw ")" => (traced(v,raw)).words.number
  (SewnTape.teamNumber (fan S) T copies R count) param scalar

local notation3 (prettyPrint := false) "visitOwner(" v "," raw ")" => plan.signedReportVisitOwner p fit W position
  parameters param scalar sites edges ports table words good seeds free count pos hp q cube α ξ calibrated lit hd number
  arenaBase profileBits frame origin v raw
local notation3 (prettyPrint := false) "batchCells(" v "," raw ")" =>
  (rr(v)).assigned net (B).cell (B).siteID (B).edgeID (B).portID (B).programs (B).owners (B).slot pin (B).owner
    coreRows (v).val raw

open RoutingISA.Evaluator TeamContraction.JointHeader CompactMachine CellMacro.Generator DiagonalTallyCellReports
open VPVNP.BurstRAM

local notation3 (prettyPrint := false) "ctl" =>
  RoutingOutputs.controlsBase origin (arena).cables cells (deliveries).entries ((R+1)*tiles)
local notation3 (prettyPrint := false) "chartAt" f =>
  DiagonalTallyAllocation.reportLayout (task).before (task).after f ctl parameters.parameters
    parameters.siteWidth parameters.bodyCap (arena).stop
local notation3 (prettyPrint := false) "srcEquiv(" v "," raw ")" =>
  (rr(v)).physicalReportEquiv net (B).cell (B).siteID (B).edgeID (B).portID (B).programs (B).owners
    (B).slot pin (B).owner coreRows (v).val raw (rr(v)).cells (fun _ => rfl)
local notation3 (prettyPrint := false) "counts(" v "," raw "," gid ")" =>
  physicalRow (B).slot (numTags(v,raw)) pin
    (fun (_ : BorderVNP.Cube.Packet (task).cube.n (task).cube.header.d (task).cube.header.blocks) => gid)
    (numWords(v,raw)) (packed).label ((B).owners (v).val.1) (currentPath(v,raw))

include cursor in
/-- The canonical reports of the checked selected source provide every
semantic operand at every proposed subtotal. The finite tapes in the prefix
runs are the actual inverse proposals in their physical owner order. -/
theorem signedReceived_returnedFinish
    {clockWidth inputNumber reserve₀ groups₀ cap₀ tallyWidth : ℕ} {gen : Fragment IO}
    (v : (B).Route cube.width) (raw : (B).Bank)
    (X : UncheckedCandidate (task).id gen inputNumber clockWidth (R+1) (task).dim tallyWidth)
    (hdr : PositiveFields reserve₀ (task).cube.n groups₀ cap₀ (R+1) (task).dim tallyWidth)
    (common : X.layout=fun _ => chart) (assigned : HEq X.assigned (batchCells(v,raw)))
    (startup : Fin (R+1) → TeamContraction.ProcessorSlots.StartupArena)
    (gid : TableEntry (task).cube.n (task).cube.b (task).cube.h (task).cube.K (task).cube.s →
      Fin parameters.report.gadgets)
    (pubFrame : ∀ (ok : ∀ u c,c∈X.assigned u → c.Passing clockWidth inputNumber)
      (cc : Fin ((R+1)*(task).dim*tallyWidth) → Bool) (t : Fin (R+1)),
      frame=((X.team (canonicalReports X.assigned ok) cc t).pub 0).val)
    (runs : ∀ (ok : ∀ u c,c∈X.assigned u → c.Passing clockWidth inputNumber) cc t,
      let reports := canonicalReports X.assigned ok
      let team := X.team reports cc t
      let pr := (X.candidate reports cc).1 t
      let layout := congrArg (fun f => chartAt f) (pubFrame ok cc t)
      let src := (srcEquiv(v,raw)).symm (reportsOfSameRows common assigned reports)
      let tapes := fun u => (reportAssignmentEquiv ((rr(v)).cells u)).symm (src u)
      PrefixFinishRun task team pr ctl parameters.siteWidth parameters.bodyCap gid ((B).owners v.val.1)
        (currentPath(v,raw)) ((rr(v)).atLayout layout) t ((rr(v)).tapesAtLayout layout tapes)
        (startup t) (hdr.withSubtotals cc))
    (numbered : Fin (R+1) → Fin (task).dim → ℕ) (sameCounts : counts(v,raw,gid)=numbered)
    (bound : ∀ t i,numbered t i<2^clockWidth) : X.ReturnedFinish hdr numbered (fun _ => task) startup := by
  refine returnedFinish_of_canonicalReaders task X hdr (B).slot (numTags(v,raw)) pin gid (numWords(v,raw))
    (packed).label ((B).owners v.val.1) (currentPath(v,raw)) ctl parameters.siteWidth parameters.bodyCap
    startup frame (rr(v)) (fun native => (srcEquiv(v,raw)).symm (reportsOfSameRows common assigned native))
    (visitOwner(v,raw)) pubFrame runs ?_ numbered sameCounts bound
  intro ok t
  have pass := passing_of_same_rows common.symm assigned.symm ok
  let readAt (r₀ : NativeReports (batchCells(v,raw))) :=
    (rr(v)).pathReportReaders (N := net) («cell» := (B).cell) («B» := Nat.clog 2 (r*(2*k+1)+1))
      (B).slot (numTags(v,raw)) pin (numWords(v,raw)) (packed).label ((B).owners v.val.1)
      (currentPath(v,raw)) (visitOwner(v,raw)) ((rr(v)).sourceReportStream ((srcEquiv(v,raw)).symm r₀))
      (fun _ => 0) t
  have read : readAt (canonicalReports (batchCells(v,raw)) pass) :=
    plan.signedCanonicalReportReaders p fit W position parameters param scalar sites edges ports table words
      good seeds free count y hy pos hp q cube α ξ calibrated lit hd number arenaBase profileBits frame origin
      pin cursor v raw pass t
  exact Eq.mpr (congrArg readAt (canonicalReports_sameRows common assigned ok)) read

/-- The typed raw runs on the one original received directory, with the
actual frame, proposal inverse, and full finite tape of each processor. -/
noncomputable abbrev signedReceivedPrefixRuns
    {clockWidth inputNumber reserve₀ groups₀ cap₀ tallyWidth : ℕ} {gen : Fragment IO}
    (v : (B).Route cube.width) (raw : (B).Bank)
    (X : UncheckedCandidate (task).id gen inputNumber clockWidth (R+1) (task).dim tallyWidth)
    (hdr : PositiveFields reserve₀ (task).cube.n groups₀ cap₀ (R+1) (task).dim tallyWidth)
    (common : X.layout=fun _ => chart) (assigned : HEq X.assigned (batchCells(v,raw)))
    (startup : Fin (R+1) → TeamContraction.ProcessorSlots.StartupArena)
    (gid : TableEntry (task).cube.n (task).cube.b (task).cube.h (task).cube.K (task).cube.s →
      Fin parameters.report.gadgets)
    (pubFrame : ∀ (ok : ∀ u c,c∈X.assigned u → c.Passing clockWidth inputNumber)
      (cc : Fin ((R+1)*(task).dim*tallyWidth) → Bool) (t : Fin (R+1)),
      frame=((X.team (canonicalReports X.assigned ok) cc t).pub 0).val) :=
  ∀ (ok : ∀ u c,c∈X.assigned u → c.Passing clockWidth inputNumber) cc t,
      let reports := canonicalReports X.assigned ok
      let team := X.team reports cc t
      let pr := (X.candidate reports cc).1 t
      let layout := congrArg (fun f => chartAt f) (pubFrame ok cc t)
      let src := (srcEquiv(v,raw)).symm (reportsOfSameRows common assigned reports)
      let tapes := fun u => (reportAssignmentEquiv ((rr(v)).cells u)).symm (src u)
      PrefixFinishRun task team pr ctl parameters.siteWidth parameters.bodyCap gid ((B).owners v.val.1)
        (currentPath(v,raw)) ((rr(v)).atLayout layout) t ((rr(v)).tapesAtLayout layout tapes)
        (startup t) (hdr.withSubtotals cc)

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end
