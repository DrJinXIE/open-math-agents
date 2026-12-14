-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0112
import OAI.Fused.W0152
import OAI.Fused.W0133
import OAI.Fused.W0135
import OAI.Fused.W0126
import OAI.Fused.W0132
import OAI.Fused.W0122
import OAI.Fused.W0144
import OAI.Fused.W0125
import OAI.Fused.W0136
import OAI.Fused.W0077
import OAI.Fused.W0075
import OAI.Fused.W0094
import OAI.Fused.W0088
import OAI.Fused.W0098
import OAI.Fused.B0321x1
import OAI.Fused.W0120
import OAI.Fused.W0131
import OAI.Fused.W0114
import OAI.Computability.BorderVNP.PackedTableBoundSites
import OAI.Fused.W0013
import OAI.Fused.B0336
import OAI.Fused.W0079
import OAI.Fused.W0141
import OAI.Fused.W0156
import OAI.Fused.B0305x1
import OAI.Fused.W0024
import OAI.Fused.B0339
import OAI.Fused.B0382x1
import OAI.Fused.W0044

-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNativeSeedInterface
section
/-! # The measured chronological history of one physical seed plan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.WorkWords Packing.Inherited.FrozenTape
open Diagonal Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire
open TeamScales Filter EnrichedOuter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
local notation "axes" => Fintype.card (Cube D)

/-- The numeric native budget on the physical finite grid. The same chosen
plan and its same stages work for every actual public wiring, coordinate
order and bottom circuit. -/
def SeedPlan.TapeWithin {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < m) : Prop :=
  let w := 60*logWidth r n
  let V := CoverScale.sites (Cube D) (d+1)
  let hdr := grouped V (copies*GridHosts.inputBlockWidth r n axes d)
  let port := (finCongr (seedPortCount (D:=D) d)).toEmbedding
  ∀ {teams time pins link inner : ℕ} {Edge : Type} (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2)))
    (position : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] (f : Frame σ (Boundary.Pins S (d+1) (boundary S (d+1)) w 0)), f.size ≤ 2 →
    let fmt := Boundary.seedFormat G order position copies
    let source := Boundary.seedTapeFrame S plan G order position f
    ((Q*(compile (plan.compiled.tapeSteps fmt hdr port wr hm) T le_rfl (repeatLeaf (fan S) source T)).size+
      Fintype.card (Slot (fan S) (Machine.Guess S (d+1) (fun _ _ => w)) T) : ℕ) : ℝ) < r*(n:ℝ)^(92/100:ℝ)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNativeSeed
section
/-! # The actual grouped verifier grid and its complete chronological history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.WorkWords Packing.Inherited.FrozenTape
open Diagonal Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire
open TeamScales Filter EnrichedOuter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
local notation "axes" => Fintype.card (Cube D)

/-- One calibrated seed processor performs the full sparse immutable-record
computation, the two work scans, geometry, and all guesses within the strict
public exponent. Its cutoffs precede the arity, wiring and private witnesses. -/
theorem eventually_native_seed (hm : 0 < m) {a x : ℕ} (scales : EpochScales S a x)
    (physical : ∀ d ≥ S.floor, S.FitsLevels d ∧ S.HasLeaves d ∧ S.RunsEnriched.{1,0} d)
    (headerFactor Q : ℕ) :
    ∃ A a₀ B b J j : ℕ, ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      let d := CoverScale.initialDepth (Cube D) r n-1
      let T := epochs scales.τ n
      let copies := TeamScales.width n scales.α
      ∃ plan : SeedPlan S n r d T copies headerFactor Q, ∃ wr : WidthRanges S (d+1) T (60*logWidth r n),
        Machine.LocalSizes (r:=r) (n:=n) A a₀ B b J j plan.compiled.machine ∧ plan.TapeWithin S wr hm := by
  obtain ⟨A,a₀,B,b,J,j,u,hu,plans⟩ := eventually_measured_seed S hm scales physical headerFactor Q
  obtain ⟨v,hv,work⟩ := Compiled.eventually_native_budget S hm scales A a₀ B b J j 2 (5+64000*66^3) 3 Q
  refine ⟨A,a₀,B,b,J,j,min u v,lt_min hu hv,?_⟩
  filter_upwards [plans,work,eventually_native_bottom_range S scales,eventually_ranges S scales (fun _ => 0) (fun _ => 0),
    eventually_ge_atTop 1] with n chosen all rows range hn
  intro r hr room d T copies
  let start := CoverScale.initialDepth (Cube D) r n
  let L := logWidth r n
  have depth : d+1=start := by
    have pos : 1 ≤ start := Nat.succ_pos _
    change start-1+1=start
    omega
  have stretch (z : ℝ) (le : min u v ≤ z) : (r:ℝ)≤2^((n:ℝ)^z) := room.trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) le))
  obtain ⟨plan,sizes⟩ := chosen r hr (stretch u (min_le_left ..))
  have wr : WidthRanges S (d+1) T (60*L) := by rw [depth]; exact WidthRanges.of_ranges S (range r hr).2
  refine ⟨plan,wr,sizes,?_⟩
  intro teams time pins link inner Edge G order position σ fs f small fmt source
  have init := rows r hr
  dsimp only at init
  rw [←show d+1 = CoverScale.initialDepth (Cube D) r n from depth] at init
  have bound := all r hr (stretch v (min_le_right ..))
  dsimp only at bound
  rw [←show d+1 = CoverScale.initialDepth (Cube D) r n from depth] at bound
  exact bound plan.deep plan.compiled sizes fmt (Boundary.seedFormat_rows G order position copies) _ _ wr source
    (Boundary.seedTapeFrame_rowWork S plan G order position f small init.2 init.1)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenPacketEmitterCharge
section
/-! # Cost of the fixed signed emitter before every private verifier input -/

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
open Packing.CellAddresses Packing.CellAddressPhysical Packing.RoutingOutputs CellSparse.Packet
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator ParseBatchSort
attribute [local instance] portFintype
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {n r d T copies : ℕ}
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (σ : Type) [Fintype σ] {reserve : ℕ}
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d

local notation "w" => 60*logWidth r n
local notation "sh" => boundaryShape S (d+1) T
local notation "fmt" => Boundary.seedFormat G order position copies
local notation3 (prettyPrint := false) "epochFmt" => ProgramSchemas.epoch S (d+1) w fmt T
local notation "offs" => flatOffset (compiledOffset S (d+1)) T
local notation "J" => (fan S)^T * tiles
local notation "g₁" => inputBlockWidth r n axes d
variable {R rTime rPins ell rInner : ℕ} {Wire : Type}
    (actual : Wiring R r rTime rPins ell rInner n Wire) (count : (fan S)^T*copies=R+1)
    {cells k packetWidth : ℕ} (cellNumber : (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin cells)
    (vf : (boundaryShape S (d+1) T).sites ≤ 2^(60*logWidth r n)) (cf : cells ≤ 2^k)
    (hg : 0 < inputBlockWidth r n (Fintype.card (Cube D)) d) (short : inputBlockWidth r n (Fintype.card (Cube D)) d ≤ ell)
    (extend : 60*logWidth r n ≤ packetWidth)
    (dir : Directory.Layout) (number : e.Entry → ℕ) (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (ownerFits : k ≤ packetWidth)
local notation3 (prettyPrint := false) "publicDir" => {dir with sites := tiles, entries := J}
local notation3 (prettyPrint := false) "boxes₁" => scheduledBoxes publicDir rfl number sitePos
local notation3 (prettyPrint := false) "old₁" => (originalPins sitePos offs : Fin J → Fin (sh).sites)
local notation3 (prettyPrint := false) "schema₁" => (epochFmt).schema.append (Sewn.schema (2*(sh).edges+6*(R+1)*tiles) w)
local notation3 (prettyPrint := false) "final₁" => FinalTies.tieSchema ((sh).edges+4*(R+1)*tiles) ((R+1)*tiles) packetWidth

variable {qbits tagCap control : ℕ} (arena stride gap desc gadgets digits : ℕ) (controls : Fin control → Fin (2^packetWidth))
    (hs : ∀ j, (((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).tags j).length≤tagCap) (hf : ∀ j, ((FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth).tags j).length≤tagCap)
    (keyFits : 60*logWidth r n≤qbits) (sitesFit : (boundaryShape S (d+1) T).sites<2^qbits)
    (keysFit : cells+1<2^k) (sw : ∀ j, ((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).width j≤packetWidth)
    (pad : (roster (boundaryShape S (d+1) T).sites ((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))) (FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth)).length<2^qbits) (dest hdr : ℕ)

local notation3 (prettyPrint := false) "priv₁" => FinalReports.Spare.priv (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J)
local notation3 (prettyPrint := false) "reports₁" => FinalReports.Spare.reports (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J)
local notation3 (prettyPrint := false) "tpl₁" => template schema₁ final₁ boxes₁ hs hf priv₁ reports₁

open private oldWire from OAI.Fused.W0109p1

local notation3 (prettyPrint := false) "rep₀" => FinalReports.Spare.reports (C:=cells) (g:=gadgets)
  (digits:=digits) (E:=Fin J)
local notation3 (prettyPrint := false) "priv₀" => FinalReports.Spare.priv (C:=cells) (g:=gadgets)
  (digits:=digits) (E:=Fin J)
local notation3 (prettyPrint := false) "tpl₀" => template schema₁ final₁ boxes₁ hs hf priv₀ rep₀
local notation3 (prettyPrint := false) "packet₀" => frozenPacketEmitter (reserve:=reserve) S G order position σ
  actual count cellNumber vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits
  controls hs hf keyFits sitesFit keysFit sw pad dest hdr
local notation "liveCount" => (R+1)*tiles
local notation3 (prettyPrint := false) "written" => signedGridOutputCount ((sh).edges+4*(R+1)*tiles)
  cells J liveCount control (Total (tpl₀).publicDepth (tpl₀).chunkDepth)

omit [Fintype Edge] in
/-- The fixed signed emitter and all bits of its native output satisfy the
reservation charge, with the real original descriptor slots, spare cell,
absolute directory marks and widened source. The native clock is independent
of the later chart or any potentially malformed profile word. -/
theorem frozenPacketEmitter_charge (E A controlsCap : ℕ) (hpos : 1 ≤ logWidth r n)
    (nv : packetWidth = (logWidth r n)^(E+2))
    (keyRoom : Cover.AddressCircuit.keyWidth axes (EnrichedOuter.depth S (d+1) T+1) ≤ packetWidth)
    (logs : Nat.clog 2 (routingRows sh cells J liveCount) ≤ packetWidth)
    (qFit : qbits ≤ packetWidth) (wp : (tpl₀).publicDepth ≤ packetWidth)
    (wd : (tpl₀).chunkDepth ≤ packetWidth) (wb : (tpl₀).recordDepth ≤ packetWidth)
    (wh : Nat.clog 2 ((roster (sh).sites schema₁ final₁).length+(cells+1)) ≤ packetWidth)
    (wl : Nat.clog 2 (((sh).sites+1)+(roster (sh).sites schema₁ final₁).length) ≤ packetWidth)
    (volume : sourceVolume schema₁ final₁ boxes₁ rep₀ ≤
      A*routingRows sh cells J liveCount*(logWidth r n)^(max 2 (E+2)))
    (controlsFit : control ≤ controlsCap) :
    (packet₀).size+written*packetWidth ≤
      (8*(11920000+16008100*A+controlsCap))*routingRows sh cells J liveCount*(logWidth r n)^(4*(E+2)) := by
  exact signedGridEmitter_charge (X := σ) (reserve := reserve) (Move := allowedMoves (Cube D) S.budget)
    actual (show 0 < tiles from Fintype.card_pos) count hg short sh (factorEnum D) cellNumber cf epochFmt id
    vf (@groupRow ((fan S)^T) tiles offs) (fun _ => copies*g₁) (attachedName offs copies) FinalTies.routePresent
    extend ownerFits old₁ controls boxes₁ arena stride gap desc gadgets digits
    (fun i => oldWire (FinalTies.sewnPresent (fieldSewParams actual axes d) FinalTies.routePresent i))
    (fun _ => true) (.inr true) hs hf keyFits sitesFit (Nat.lt_trans (Nat.lt_succ_self cells) keysFit)
    sw (fun _ => le_rfl) (fun _ => Fin.last cells) (fun j => .inl (.inr j)) pad
    (Retained.packetBase dest ((sh).edges+4*(R+1)*tiles) cells J liveCount control) hdr
    (logWidth r n) E A controlsCap hpos nv keyRoom logs qFit wp wd wb wh wl volume controlsFit

local notation3 (prettyPrint := false) "pre" => TerminalCells.fields (Move := allowedMoves (Cube D) S.budget) (q := axes)
  (d := EnrichedOuter.depth S (d+1) T) (E := (sh).edges) vf cf (@groupRow ((fan S)^T) tiles offs) (fun _ => copies*g₁)
local notation3 (prettyPrint := false) "raw" => FieldExport.fields pre (fieldSewParams actual axes d) (attachedName offs copies)
local notation3 (prettyPrint := false) "route₀" => Retained.Terminal.route (X := σ) (reserve := reserve) epochFmt
local notation3 (prettyPrint := false) "extent₀" => Retained.Terminal.width (X := σ) (reserve := reserve) epochFmt true
local notation3 (prettyPrint := false) "primary" => withSewnFields (boundFrame (factorEnum D) cellNumber cf route₀ extent₀)
local notation3 (prettyPrint := false) "signedSource" => stagedSource raw primary
local notation3 (prettyPrint := false) "signedFields" => Fields.widenWidths (stagedFields raw) extend (Sum.inr false)

variable (bankLayout : CellBanks.Layout)
    (shapes : Fin ((fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d) → BottomReports.BundleSort.Shape)
local notation3 (prettyPrint := false) "banks" => ({ bankLayout with cells := cells } : CellBanks.Layout)
local notation3 (prettyPrint := false) "valid" => VPVNP.VerifierNetwork.Frame.initial (fun _ : Unit => Sum.inr true)
local notation3 (prettyPrint := false) "headers" => BottomReports.BundleSort.headerBanks banks signedFields (BottomReports.BundleSort.markedDepth cells J) old₁
  desc gap shapes valid


local notation3 (prettyPrint := false) "fullPacket" => frozenPacketWithBundles (reserve:=reserve) S G order position σ
  actual count cellNumber vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits
  controls hs hf keyFits sitesFit keysFit sw pad dest hdr bankLayout (BottomReports.BundleSort.markedDepth cells J) shapes

omit [Fintype Edge] in
/-- All gates and physical output bits of the actual signed terminal also
pay for its two marked-sort banks. The gate bound includes a further execution
of the staged source when the banks are appended to the first output frame. -/
theorem frozenPacketWithBundles_charge (E A controlsCap : ℕ) (hpos : 1 ≤ logWidth r n)
    (nv : packetWidth = (logWidth r n)^(E+2))
    (keyRoom : Cover.AddressCircuit.keyWidth axes (EnrichedOuter.depth S (d+1) T+1) ≤ packetWidth)
    (logs : Nat.clog 2 (routingRows sh cells J liveCount) ≤ packetWidth)
    (qFit : qbits ≤ packetWidth) (wp : (tpl₀).publicDepth ≤ packetWidth)
    (wd : (tpl₀).chunkDepth ≤ packetWidth) (wb : (tpl₀).recordDepth ≤ packetWidth)
    (wh : Nat.clog 2 ((roster (sh).sites schema₁ final₁).length+(cells+1)) ≤ packetWidth)
    (wl : Nat.clog 2 (((sh).sites+1)+(roster (sh).sites schema₁ final₁).length) ≤ packetWidth)
    (volume : sourceVolume schema₁ final₁ boxes₁ rep₀ ≤
      A*routingRows sh cells J liveCount*(logWidth r n)^(max 2 (E+2)))
    (controlsFit : control ≤ controlsCap) :
    let b := BottomReports.BundleSort.markedDepth cells J
    let o := written+(2^b+2^b)
    (fullPacket).size+o*packetWidth ≤
      (8*(11920000+1500000+16008100*A+controlsCap))*routingRows sh cells J liveCount*(logWidth r n)^(4*(E+2)) := by
  intro b o
  let rows := routingRows sh cells J liveCount
  have prefixCost := frozenPacketEmitter_charge (reserve:=reserve) S G order position σ actual count cellNumber vf cf
    hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits controls hs hf keyFits sitesFit keysFit sw
    pad dest hdr E A controlsCap hpos nv keyRoom logs qFit wp wd wb wh wl volume controlsFit
  have rowCap : 1+CellAddressCircuit.count (sh).sites ((sh).edges+(fieldSewParams actual axes d).slots) liveCount cells+J+liveCount ≤ rows := by
    dsimp only [rows,routingRows,fieldSewParams,Params.slots]
    rw [Nat.mul_assoc 4]
  have smallRows : 1+CellAddressCircuit.count (sh).sites ((sh).edges+(fieldSewParams actual axes d).slots) liveCount cells ≤ rows :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans rowCap)
  have sourceCost := direct_staged_cost (X:=σ) (reserve:=reserve) (Move:=allowedMoves (Cube D) S.budget)
    (factorEnum D) cellNumber cf epochFmt (fieldSewParams actual axes d) vf (@groupRow ((fan S)^T) tiles offs)
    (fun _ => copies*g₁) (attachedName offs copies) smallRows keyRoom ownerFits extend logs
  exact Retained.appendBundle_charge packet₀ signedSource banks signedFields old₁ desc gap shapes (Sum.inr true)
    hpos nv rowCap ⟨extend,ownerFits,logs⟩ prefixCost sourceCost

open Diagonal GeometryAdviceRate

variable {headerFactor multQ : ℕ} (plan : SeedPlan S n r d T copies headerFactor multQ)
    (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < m)
    (widths : ℕ → ℕ)
    (ord : ∀ i, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) i ≃ Fin (widths i))

local notation "head" => grouped (CoverScale.sites (Cube D) (d+1)) (copies*g₁)
local notation3 (prettyPrint := false) "key₀" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "source₀" => plan.frozenStart G order position σ
local notation3 (prettyPrint := false) "top" => compile (plan.compiled.tapeSteps fmt head key₀ wr hm) T le_rfl
  (repeatLeaf (fan S) source₀ T)
local notation3 (prettyPrint := false) "ord₀" => broadcastOrder (fan S) widths ord T
local notation3 (prettyPrint := false) "target" => frozenPacketWithBundles (reserve:=profileReserve r n) S G order position σ
  actual count cellNumber vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits
  controls hs hf keyFits sitesFit keysFit sw pad dest hdr bankLayout (BottomReports.BundleSort.markedDepth cells J) shapes

/-- Lower and run the full named signed geometry program, with its selected
augmented chronological history, on the very same bounded physical table
used to compute its own absolute addresses. Both original-bundle banks,
the cell packet, the public profile and the delivery scan enter the clock. -/
theorem frozenPacketWithBundles_clock (E A controlsCap : ℕ) (hpos : 1 ≤ logWidth r n)
    (nv : packetWidth = (logWidth r n)^(E+2)) (qpos : 1 ≤ multQ) (paid : plan.TapeWithin S wr hm)
    (keyRoom : Cover.AddressCircuit.keyWidth axes (EnrichedOuter.depth S (d+1) T+1) ≤ packetWidth)
    (logs : Nat.clog 2 (routingRows sh cells J liveCount) ≤ packetWidth)
    (qFit : qbits ≤ packetWidth) (wp : (tpl₀).publicDepth ≤ packetWidth)
    (wd : (tpl₀).chunkDepth ≤ packetWidth) (wb : (tpl₀).recordDepth ≤ packetWidth)
    (wh : Nat.clog 2 ((roster (sh).sites schema₁ final₁).length+(cells+1)) ≤ packetWidth)
    (wl : Nat.clog 2 (((sh).sites+1)+(roster (sh).sites schema₁ final₁).length) ≤ packetWidth)
    (volume : sourceVolume schema₁ final₁ boxes₁ rep₀ ≤
      A*routingRows sh cells J liveCount*(logWidth r n)^(max 2 (E+2)))
    (controlsFit : control ≤ controlsCap)
    (window : NativeGeometryWindow (8*(11920000+1500000+16008100*A+controlsCap)) (4*(E+2))
      n r packetWidth (R+1) tiles J (routingRows sh cells J liveCount)) (x : σ → Bool) :
    NativeGeometryReceipt (8*(11920000+1500000+16008100*A+controlsCap)) (4*(E+2)) n r packetWidth
      (R+1) tiles J top ord₀ (plan.profile_order_fits widths ord) target x := by
  let base := (plan.execute G order position σ).choose
  have measured := paid G order position base (plan.execute G order position σ).choose_spec.1
  have cardinal : Fintype.card (SeedSlot S n r d T) = broadcastWidth (fan S) widths T :=
    (Fintype.card_congr ord₀).trans (Fintype.card_fin _)
  change ((multQ*(top).size + Fintype.card (SeedSlot S n r d T) : ℕ) : ℝ) <
    r*(n:ℝ)^(92/100:ℝ) at measured
  rw [cardinal] at measured
  have packet := frozenPacketWithBundles_charge (reserve:=profileReserve r n) S G order position σ actual count cellNumber
    vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits controls hs hf keyFits
    sitesFit keysFit sw pad dest hdr bankLayout shapes E A controlsCap hpos nv keyRoom logs qFit wp wd wb wh wl volume controlsFit
  have size₀ : (top).size ≤ multQ*(top).size := Nat.le_mul_of_pos_left _ qpos
  have word : 1 ≤ packetWidth := nv.symm ▸ Nat.pow_pos hpos
  exact window top ord₀ (plan.profile_order_fits widths ord) target x word measured.le
    ((Nat.add_assoc ..).le.trans (Nat.add_le_add size₀ packet))

/-- Install the literal, descriptor directory, allocated byte lanes and true
branch time of the concrete scheduled packet. All serialized output words,
including the two marked-sort banks, refer to the same lowered table. -/
theorem frozenPacketWithBundles_startup (E A : ℕ) (hpos : 1 ≤ logWidth r n)
    (nv : packetWidth = (logWidth r n)^(E+2)) (qpos : 1 ≤ multQ) (paid : plan.TapeWithin S wr hm)
    (tagFormat : tagCap=ProgramSchemas.signedTagCapacity (e:=e)) (digitFormat : digits=packetWidth)
    (qFit : qbits ≤ packetWidth)
    (inputs : SignedPacketInputBounds S (d+1) T cells liveCount w packetWidth (logWidth r n) E A gadgets
      fmt publicDir rfl number)
    (controlsFit : control ≤ 37)
    (window : NativeGeometryWindow (8*(11920000+1500000+16008100*A+37)) (4*(E+2))
      n r packetWidth (R+1) tiles J (routingRows sh cells J liveCount)) (x : σ → Bool)
    {K₀ : Type} [Field K₀] (cube : FixedCube K₀) (φ : K₀ →+* K) (char : ℕ)
    {extra degree Q a₀ b₀ j : ℕ} {scale : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{0} scale (E+1) degree Q a₀ b₀ j) (adv : ℕ → ℕ) (c adDeg factor : ℕ)
    (rEq : r=stretch b.ρ n) (wordEq : packetWidth=b.physical.word n)
    (install : SignedReaderInstallAt (aux:=φ ∘ cube.table) (q:=char) cube b (cube.signedSiteProgram e)
      adv c adDeg factor (4*(E+2)) (8*(11920000+1500000+16008100*A+37)) n) :
    let ceiling := geometryGateCeiling (8*(11920000+1500000+16008100*A+37)) (4*(E+2)) r n
    let program := geometryTable top ord₀ (plan.profile_order_fits widths ord) target x
    let bits := BottomReports.BundleSort.markedDepth cells J
    SignedTableStartupAt (aux:=φ ∘ cube.table) (q:=char) cube b (cube.signedSiteProgram e) adv c adDeg factor n
      program.size (program.reserve ceiling).size ceiling (written+(2^bits+2^bits)) packetWidth desc := by
  subst r packetWidth
  subst digits tagCap
  have selected := inputs sitePos
  dsimp only at selected
  rw [← Nat.mul_assoc 6 (R+1) tiles, ← Nat.mul_assoc 4 (R+1) tiles] at selected
  obtain ⟨volume,room,_,_,hs₁,hf₁,_,_,_,wp,wd,wb,wh,wl⟩ := selected
  have keyRoom := room.2.1
  have logs := room.2.2.1
  have receipt := frozenPacketWithBundles_clock S G order position σ actual count cellNumber
    vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets (b.physical.word n) controls hs hf
    keyFits sitesFit keysFit sw pad dest hdr bankLayout shapes plan wr hm widths ord E A 37 hpos nv
    qpos paid keyRoom logs qFit wp wd wb wh wl volume controlsFit window x
  have wp₀ : 1 ≤ b.physical.word n := nv.symm ▸ Nat.pow_pos hpos
  intro ceiling program bits
  unfold SignedTableStartupAt
  intro r W R₁ ξ link₁ lit start sites T₁ entries reserve cap₁ input first free l size₁ order₁ common chart _ _ reader small
  exact install.startup cube _ _ _ _ x wp₀ desc receipt chart reader small

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedSeedSchedule
section
/-! # A common calibration for the signed grid, sparse private calls and live field reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Epoch Packing TeamScales RoutingISA PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule VPVNP

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] (G : PaidIdentity F D m)

/-- The complete initial payload on this same physical grid fits the
half-power budget used to bound all scalar multiplicities in the reader. -/
theorem JointSchedule.eventually_signed_seed_mass {S : SiteSchedule G} {a extra E deg Q A B j : ℕ}
    {scales : EpochScales S a extra} (b : JointSchedule scales E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      1+initialMass (D:=D) n r (CoverScale.initialDepth (Cube D) r n-1) (width n scales.α) header ≤
        TeamScales.width n (1/2:ℝ) := by
  filter_upwards [b.eventually_programSeedStorage header,eventually_ge_atTop 1] with n paid hn
  let r := stretch b.ρ n
  let d := CoverScale.initialDepth (Cube D) r n-1
  let mass := initialMass (D:=D) n r d (width n scales.α) header
  let T := epochs scales.τ n
  have pos : 0 < S.publicProgramFactor^T := Nat.pow_pos (by
    unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor Epoch.Round.epochRecordFactor
    positivity)
  have old : mass ≤ S.publicProgramFactor^T*mass := Nat.le_mul_of_pos_left _ pos
  have fit : 7*(S.publicProgramFactor^T*mass) ≤ TeamScales.width n (1/5:ℝ) := paid.2.1
  have nonzero : 0 < mass := by
    have base (a b c : ℕ) : 0 < a+12+b+c := by omega
    exact base _ _ _
  have widen : TeamScales.width n (1/5:ℝ) ≤ TeamScales.width n (1/2:ℝ) :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num))
  change 1+mass ≤ TeamScales.width n (1/2:ℝ)
  omega

/-- The actual grouped verifier before its private literals, coefficients and
raw input pins are filled. The start depth and copy count are chosen by the same
scales as the native processor. -/
def SignedSeedAt {S : SiteSchedule G} {a extra : ℕ} (scales : EpochScales S a extra)
    (hm : 0 < m) (header Q A a₀ B b₀ J j n r : ℕ) : Prop :=
  let d := CoverScale.initialDepth (Cube D) r n-1
  let T := epochs scales.τ n
  let copies := width n scales.α
  let w := 60*logWidth r n
  let mass := initialMass (D := D) n r d copies header
  ∃ plan : SeedPlan S n r d T copies header Q, ∃ wr : WidthRanges S (d+1) T w,
    EnrichedOuter.Machine.LocalSizes (r := r) (n := n) A a₀ B b₀ J j plan.compiled.machine ∧
    plan.TapeWithin S wr hm ∧ 2*(S.publicProgramFactor^T*mass) < 2^w ∧ Compiled.HookRoom S T w mass ∧
    1+mass ≤ TeamScales.width n (1/2:ℝ)

/-- Select the shortening, actual sparse interpreter and two stretch exponents
once. At every subsequent reader charge, one length threshold supplies the wired
seed, measured public compiler, sparse private clock, all numerical tally fields,
and the checked signed startup for every chart in the stated characteristic. -/
theorem exists_signed_seed_schedule (φ : K →+* F) (q : ℕ) (hm : 0 < m) (minimum : ℕ) :
    ∃ cube : FixedCube K, minimum ≤ cube.h*cube.b ∧
    ∃ S : SiteSchedule G, (∀ z ≥ S.floor, S.FitsLevels z ∧ S.HasLeaves z ∧ S.RunsEnriched.{1} z) ∧
    ∀ extra : ℕ, ∃ scales : EpochScales S (cube.pred+1) extra, ∃ C p : ℕ,
    ∀ header E d Q A T B j H R k phaseDegree routeK fixed finishCost readerCost : ℕ, ∃ A₀ a₀ B₀ b₀ J₀ j₀ : ℕ, ∀ limit : ℝ, 0 < limit →
    ∃ b : JointSchedule.{0} scales (E+1) (max d p) Q A B j, b.ω ≤ limit ∧
      ∀ (cut : ℕ) (f : ℕ → ℕ), PolynomiallyBounded f → ∀ c t : ℕ, ∀ᶠ n : ℕ in atTop,
        let r := stretch b.ρ n
        let time := scales.signedWindows phaseDegree routeK fixed finishCost readerCost n r
        LengthBudget b cut n ∧ selectedReceiptAt.{0,1} S scales C p n r ∧
        SignedSeedAt G scales hm header Q A₀ a₀ B₀ b₀ J₀ j₀ n r ∧ PrivateCellBudgetAt A T B j H R k n r ∧
        SparseExterior.PrivateCallsAt A T B j H R k n r ∧
        ReaderTallyInputsAt cube b n ∧ SignedSitesAt G cube b φ q f c t n ∧
        time.core+time.before+time.argumentsCalls+time.finish+time.reader ≤ ticks ((scales.τ:ℝ)/5) r n := by
  obtain ⟨cube,width,S,physical,choose⟩ := exists_selected_physical_schedule K G hm minimum
  refine ⟨cube,width,S,physical,?_⟩
  intro extra
  obtain ⟨scales,C,p,batches⟩ := choose extra
  refine ⟨scales,C,p,?_⟩
  intro header E d Q A T B j H R k phaseDegree routeK fixed finishCost readerCost
  obtain ⟨A₀,a₀,B₀,b₀,J₀,j₀,v,hv,seeds⟩ := eventually_native_seed S hm scales physical header Q
  refine ⟨A₀,a₀,B₀,b₀,J₀,j₀,?_⟩
  intro limit pos
  obtain ⟨z,hz,hooks⟩ := eventually_calibrated_hook_word_room S scales (Nat.succ_pos _) header
  obtain ⟨y,hy,phases⟩ := scales.signed_clock_range phaseDegree routeK fixed finishCost readerCost (Nat.succ_pos _)
  obtain ⟨u,hu,calls⟩ := SparseExterior.eventually_private_cell A T B j H R k
  have hp : AdmissibleRange u (SparseExterior.PrivateCallsAt A T B j H R k) := by
    filter_upwards [calls] with n all
    intro r hr small M E w p U
    exact all r M E w p U hr small
  obtain ⟨b,cap,_,_,lengths⟩ := batches E d Q A T B j H R k (min limit (min u (min v (min z y))))
    (lt_min pos (lt_min hu (lt_min hv (lt_min hz hy))))
  have bounds : b.ω ≤ limit ∧ b.ω ≤ u ∧ b.ω ≤ v ∧ b.ω ≤ z ∧ b.ω ≤ y := by
    simpa only [le_min_iff] using cap
  obtain ⟨lim,process,seed,hookFit,phaseFit⟩ := bounds
  refine ⟨b,lim,?_⟩
  intro cut f hf c t
  have call := (hp.shrink process).stretched b.rho_omega.le
  have windows := (phases.shrink phaseFit).stretched b.rho_omega.le
  obtain ⟨N,native⟩ := eventually_atTop.1 (b.eventually_fixed_signed_sites G cube φ q f hf c t)
  filter_upwards [lengths cut,seeds,hooks,b.eventually_inheritedWidthInputs header,b.eventually_signed_seed_mass G header,call,
    b.eventually_reader_tally_inputs cube,windows,eventually_ge_atTop (N+1)] with n measured init hook widths mass driver digits times hn
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let r := stretch b.ρ (l+1)
  have grow (a : ℝ) (ha : b.ω ≤ a) : (r : ℝ) ≤ 2^(((l+1 : ℕ):ℝ)^a) := by
    apply (Nat.floor_le (by positivity : 0 ≤ (2 : ℝ)^(((l+1 : ℕ):ℝ)^b.ρ))).trans
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos l) (b.rho_omega.le.trans ha))
  obtain ⟨plan,wr,localSize,tape⟩ := init r (stretch_one ..) (grow v seed)
  let depth := CoverScale.initialDepth (Cube D) r (l+1)-1
  have hd : depth+1 = CoverScale.initialDepth (Fin (Fintype.card (Cube D))) r (l+1) := by
    simp [depth,CoverScale.initialDepth,CoverScale.factor,CoverScale.sites]
  have address := hook r (stretch_one ..) (grow z hookFit) depth hd
  exact ⟨measured.1,measured.2.1,⟨plan,wr,localSize,tape,widths.2,(fun t ht i => (address t ht i).1),mass⟩,
    measured.2.2,driver,digits,native l (by omega),times⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalChosenSignedCalendar
section
/-! # Common choice of the physical signed verifier, packet, and native time budget -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Branch Crossing Cover Epoch Packing DeckGrid PackedHistoryCircuit RoutingISA VPVNP
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule EnrichedOuter TeamScales
open Packing.Inherited FrozenTape ExternalSew TeamContraction TeamContraction.JointHeader TeamContraction.ProcessorSlots
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open RoutingISA.SignedTaskArena _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {G : PaidIdentity F D m}
    {S : SiteSchedule G} (cube : FixedCube K) {extra E deg Q a₀ b₀ j : ℕ}
    {scales : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} scales (E+1) deg Q a₀ b₀ j)
    (φ : K →+* F) (q : ℕ) (adv : ℕ → ℕ)

/-- The selected physical geometry ceiling, signed packet installation and per-directory emissions at one length. -/
def CalendarOutputAt (c k factor A n : ℕ) : Prop :=
  let g := Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
  let r := stretch b.ρ n
  let d := CoverScale.initialDepth (Cube D) r n-1
  let tiles := GridHosts.tileCount (Fintype.card (Epoch.Cube D)) d
  let T := epochs scales.τ n
  let cells := CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T)
  let copies := TeamScales.width n scales.α
  let R := b.physical.teamsPred n
  NativeGeometryWindow (8*(11920000+1500000+16008100*A+37)) (4*(E+2)) n r
    (b.physical.word n) (R+1) tiles ((fan S)^T*tiles)
    (routingRows (boundaryShape S (d+1) T) cells ((fan S)^T*tiles) ((R+1)*tiles)) ∧
  SignedReaderInstallAt (aux:=φ ∘ cube.table) (q:=q) cube b (cube.signedSiteProgram G) adv c k factor
    (4*(E+2)) (8*(11920000+1500000+16008100*A+37)) n ∧
  ∀ {teams time pins link inner : ℕ} {Edge : Type} (wiring : Wiring teams r time pins link inner n Edge)
    (order : Fin tiles ≃ (Fin (Fintype.card (Epoch.Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Epoch.Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (desc : ℕ) (number : G.Entry → ℕ),
    let dir := b.signedStartupDirectory n desc
    let physical : Directory.Layout := {dir with sites := tiles, entries := (fan S)^T*tiles}
    physical = dir ∧ SignedPacketInputBounds S (d+1) T cells ((R+1)*tiles) (60*logWidth r n) (b.physical.word n)
      (logWidth r n) E A g (Boundary.seedFormat wiring order position copies) physical rfl number

/-- A positive common header has a canonical zero-traffic layout on exactly the same physical links. -/
def CalendarBlankAt (c k n : ℕ) : Prop :=
  let r := stretch b.ρ n
  let R := b.physical.teamsPred n
  let T := adv (adviceScale b.σ b.ρ n)
  let symbols := alphabet scales.α n
  let X := (R+1)*exterior ((scales.τ:ℝ)/5) r n
  let blocks := blocksFor X (cube.h*cube.b) (symbols^(cube.pred+1))
  let cap := declarationCap cube.pred symbols blocks cube.b cube.h cube.width
  let reserve := SeedPlan.profileReserve r n
  let tally := b.physical.tally n
  ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {C : CommonField G (φ ∘ cube.table) q l size ord} (chart : AdvisedBranch C)
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    (reader : ChosenReader chart (R+1) r (b.physical.multBits n) tally (b.physical.word n) (T+6)),
    reader.charge ≤ c*(T+1)^k →
    let dim := pairedTableParameters (l+1) size+Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
    let len := PositiveFields.width reserve cube.pred symbols cap (R+1) dim tally
    ∃ blank : Routing.WireLayout (R+1) r (b.physical.link n),
      blank.header = len ∧ 0<blank.header ∧ blank.width=(fun _ _ => 0) ∧
      ∀ (later : Routing.WireLayout (R+1) r (b.physical.link n)) (same : later.header=blank.header)
        (bits : List Bool) (old : bits.length=blank.header),
        exterior blank bits old (fun _ _ _ => false) =
          exterior later bits (old.trans same.symm) (fun _ _ _ => false)

/-- The complete addressed signed task for every charged chart on this length. -/
def CalendarTaskAt (c k headerFactor C power n : ℕ) : Prop :=
  ∀ l, n=l+1 →
  let r := stretch b.ρ n
  let R := b.physical.teamsPred n
  let W := b.physical.word n
  let link := b.physical.link n
  let lit := literal scales.α n
  let start := CoverScale.initialDepth (Epoch.Cube D) r n
  let V := CoverScale.sites (Epoch.Cube D) start
  let T := epochs scales.τ n
  let entries := (epochCopies S)^T*V
  let reserve := SeedPlan.profileReserve r n
  let symbols := alphabet scales.α n
  let X := (R+1)*exterior ((scales.τ:ℝ)/5) r n
  let cap := declarationCap cube.pred symbols (blocksFor X (cube.h*cube.b) (symbols^(cube.pred+1)))
    cube.b cube.h cube.width
  let lim := adv (adviceScale b.σ b.ρ n)
  ∀ {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField G (φ ∘ cube.table) q l size ord} (chart : AdvisedBranch common)
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (R+1) r W W W (lim+6)), reader.charge≤c*(lim+1)^k →
    let par := pairedTableParameters (l+1) size
    let scalars := Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
    let len := PositiveFields.width reserve cube.pred symbols cap (R+1) (par+scalars) W
    let initial : StartupArena := ⟨R+1,r,lit,link,len,reader.packetBitCount⟩
    let query := Fintype.card (Board.Physical par (lim+6) W (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
    let guesses := Fintype.card (Guess (Fin par) reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))
    ∀ (desc ceiling outputs field : ℕ) (dirs : GeometryDirectories), 1≤field →
      GeometryAdviceRate.packetWords ceiling reserve outputs field*W ≤ r*width n (95/100:ℝ) →
      let dir := freeDirectory R r lit link V (blockWidth (r*n) V) entries desc
      let task := b.frozenSignedTask cube n l size headerFactor initial dir reserve ceiling outputs field dirs
      let raw := rawAddress initial reserve cube.pred symbols cap
      task.ScalarRoom W query guesses reader.gates (C*(r*n+1)^power) ∧
        task.endAddress W query guesses reader.gates < 2^W ∧
        initial.next ≤ task.cube.header.header ∧ raw+(R+1)*(par+scalars)*W = initial.ibase ∧
        initial.frame+30 < 2^W ∧ initial.ibase+(par+2)*(lim+6) ≤ task.tallyBits ∧
        initial.hbase+(par+2)*(lim+6) ≤ task.tallyBits ∧
        initial.dense+(6+3*reader.gates+query)*W ≤ task.tallyBits

/-- All five phase budgets with coefficients from the actual fixed signed program. -/
noncomputable def EpochScales.chosenSignedWindows (scales : EpochScales S (cube.pred+1) extra)
    (E n r : ℕ) :=
  let selector := Cube.Tally.selectorWidth cube.pred cube.copies cube.h
  let routeK := 512*(cube.pred+1+selector+1)
  let fixed := (CubeConstants.install (cube.cubeID G)).slots
  let args := Cube.Tally.argumentWidth cube.pred cube.b cube.h cube.copies cube.width
  let finish := Evaluator.ScheduleClock.cubeCoefficient cube.pred cube.b cube.h cube.copies cube.width args
  let read := Cube.TeamRowClock.physicalCoefficient cube.pred cube.b cube.h cube.copies cube.width
  scales.signedWindows (E+2) routeK fixed finish read n r

/-- At an admitted length all the phase, field-reader, packet, sparse-burst,
and frozen-site estimates refer to this same scheduled batch. -/
structure SignedCalendarAt (cube : FixedCube K) {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1))
    (φ : K →+* F) (q : ℕ) (hm : 0 < m) (header C A₀ a B₀ b₁ J j outputCoeff addr pow cut : ℕ)
    (adv : ℕ → ℕ) (c k factor n : ℕ) : Prop where
  /-- Cut, initial capacity, and primitive table bounds at this length. -/
  length : LengthBudget b cut n
  /-- Checked sparse geometry frames and their measured total work. -/
  receipt : selectedReceiptAt.{0,1} S scales C p n (stretch b.ρ n)
  /-- One true augmented seed machine with its measured phase sizes and public tape bound. -/
  seed : SignedSeedAt G scales hm header Q A₀ a B₀ b₁ J j n (stretch b.ρ n)
  /-- Private cell validator on original received inputs. -/
  privateCell : PrivateCellBudgetAt 3076 (tableLimit G) (breadth+10) (sourcePower+1) (16*(G.count+1)) 1 (E+2) n (stretch b.ρ n)
  /-- The greatest genuine paid-or-cube scalar index fits the checked
  digit bound of the private validator. -/
  sourceDigits : let g := Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
    (g-1).size+1 ≤ breadth*(logWidth (stretch b.ρ n) n+1)^sourcePower
  /-- Every cell's reported multiplicity consumes one full hardware word. -/
  reportDigits : b.physical.word n ≤ (logWidth (stretch b.ρ n) n+1)^(E+2)
  /-- Measured copy lengths and sparse private interpreter steps. -/
  sparse : SparseExterior.PrivateCallsAt 3076 (tableLimit G) (breadth+10) (sourcePower+1) (16*(G.count+1)) 1 (E+2) n (stretch b.ρ n)
  /-- Curve and integer multiplicities fit the real tape fields. -/
  tally : ReaderTallyInputsAt cube b n
  /-- Real signed program and its timed reference packet on the fixed geometry. -/
  sites : SignedSitesAt G cube b φ q adv c k n
  /-- The five numerical charges together lie inside the timed simulator. -/
  time : let r := stretch b.ρ n
    let win := scales.chosenSignedWindows cube E n r
    win.core+win.before+win.argumentsCalls+win.finish+win.reader ≤ ticks ((scales.τ:ℝ)/5) r n
  /-- Charged frozen output, installed reader, and true word bounds on every original roster. -/
  output : CalendarOutputAt cube b φ q adv c k factor outputCoeff n
  /-- An initial zero-traffic layout for the true positive header and every later routed word. -/
  blank : CalendarBlankAt cube b φ q adv c k n
  /-- Signed address space and common raw header on the physical task. -/
  task : CalendarTaskAt cube b φ q adv c k header addr pow n

/-- Select the cube, shortening, fixed-source bounds and stretched batch before
any polynomial advice bound, field reader, candidate or pin assignment. Afterwards
one length threshold obtains every physical estimate for that characteristic. -/
theorem exists_chosen_signed_calendar (G : PaidIdentity F D m) (φ : K →+* F) (q : ℕ) [CharP F q]
    (hm : 0 < m) (minimum : ℕ) :
    ringChar F = q ∧
    ∃ cube : FixedCube K, minimum ≤ cube.h*cube.b ∧
    ∃ S : SiteSchedule G, (∀ z ≥ S.floor, S.FitsLevels z ∧ S.HasLeaves z ∧ S.RunsEnriched.{1} z) ∧
    ∀ extra : ℕ, ∃ scales : EpochScales S (cube.pred+1) extra, ∃ C p : ℕ,
    ∀ E : ℕ, ∃ outputCoeff : ℕ, ∀ headerExtra Qextra sourceDigitCoeff sourceDigitPower : ℕ,
    let header := 8+headerExtra
    let Q := Qextra+1
    let g := Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
    let breadth := max ((g-1).size+1) sourceDigitCoeff
    ∃ A₀ a B₀ b₁ J j : ℕ, ∀ limit : ℝ, 0 < limit →
    ∃ b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourceDigitPower+1),
      b.ω ≤ limit ∧ ∀ cut : ℕ, ∀ adv : ℕ → ℕ, PolynomiallyBounded adv → ∀ c k factor : ℕ,
      ∃ addr pow : ℕ, ∀ᶠ n : ℕ in atTop,
        SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₁ J j outputCoeff addr pow cut adv c k factor n := by
  refine ⟨ringChar.eq F q,?_⟩
  obtain ⟨cube,width,S,physical,select⟩ := exists_signed_seed_schedule G φ q hm minimum
  refine ⟨cube,width,S,physical,?_⟩
  intro extra
  obtain ⟨scales,C,p,choose⟩ := select extra
  refine ⟨scales,C,p,?_⟩
  intro E
  obtain ⟨outputCoeff,outputs⟩ := scales.exists_charged_signed_output cube φ q E
  refine ⟨outputCoeff,?_⟩
  intro headerExtra Qextra sourceDigitCoeff sourceDigitPower header Q g breadth
  let sel := Cube.Tally.selectorWidth cube.pred cube.copies cube.h
  let routeK := 512*(cube.pred+1+sel+1)
  let fixed := (CubeConstants.install (cube.cubeID G)).slots
  let packet := Cube.Tally.argumentWidth cube.pred cube.b cube.h cube.copies cube.width
  let finish := Evaluator.ScheduleClock.cubeCoefficient cube.pred cube.b cube.h cube.copies cube.width packet
  let read := Cube.TeamRowClock.physicalCoefficient cube.pred cube.b cube.h cube.copies cube.width
  obtain ⟨A₀,a,B₀,b₁,J,j,batch⟩ := choose header E (5*(E+2)) Q 3076 (tableLimit G) (breadth+10)
    (sourceDigitPower+1) (16*(G.count+1)) 1 (E+2) (E+2) routeK fixed finish read
  refine ⟨A₀,a,B₀,b₁,J,j,?_⟩
  intro limit positive
  obtain ⟨b,cap,all⟩ := batch limit positive
  refine ⟨b,cap,?_⟩
  intro cut adv poly c k factor
  obtain ⟨addr,pow,tasks⟩ := b.eventually_frozen_signed_task cube φ q adv poly c k header
  refine ⟨addr,pow,?_⟩
  have output := outputs b (le_max_left ..) adv poly c k factor
  have blank := b.eventually_blank_signed_layout (aux := φ ∘ cube.table) (q := q) cube adv poly c k
  filter_upwards [all cut adv poly c k,output,blank,tasks] with n bounds emit free fits
  let r := stretch b.ρ n
  have digits : (g-1).size+1 ≤ breadth*(logWidth r n+1)^sourceDigitPower :=
    (le_max_left _ _).trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _))
  have report : b.physical.word n ≤ (logWidth r n+1)^(E+2) :=
    Nat.pow_le_pow_left (Nat.le_succ (logWidth r n)) _
  refine ⟨bounds.1,bounds.2.1,bounds.2.2.1,bounds.2.2.2.1,digits,report,bounds.2.2.2.2.1,
    bounds.2.2.2.2.2.1,bounds.2.2.2.2.2.2.1,bounds.2.2.2.2.2.2.2,emit,free,?_⟩
  exact fun l hn => fits l hn ⟨bounds.2.2.1.choose⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFixedSignedWitness
section
/-! # The signed query network before the actual later literals and field advice -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Packing Packing.DeckGrid Cover TeamScales TeamContraction ProcessorSlots
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar MvPolynomial
open RoutingISA RoutingISA.Evaluator CellEntries PackedHistoryCircuit.Normalized
open FieldProcessor (Scale freeWidth)
open scoped BigOperators Classical

/-- A single named verifier reads all later literal data of this native site
table on its original registered interior and exterior wiring. -/
def PrewiredSignedQuery {pc : ℕ} (D k size R r w ec a pins link axes depth : ℕ)
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc 64 32 8)
    (fit : fitsWith physical 64 32 r w a R link (k+1) ec)
    (order : Fin (Fintype.card (Fin axes → Deck (depth+2))) ≃ (Fin axes → Deck (depth+2))) : Prop :=
    ∃ witness : WiredWitness
      (tapeTemplate (R := R) (r := r) (link := link) (k := k) (regs := 64) (w := w) (e := ec) (width := w+1)
        (a := setupWidth (w+1) (k+1)+(prefixCapacity r 32 64 w (k+1)+1+a)) physical fit pins)
      (Fin.last k) D axes depth order (0 : ParseTable.State (Fin (k+1) × Bool) size),
    ∀ (position : (Fin axes → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
      (L Gadget : Type) [CommRing L] (values : Gadget → L)
      (data : SiteData R r 64 32 w a) (team : Fin (R+1)) (pin : Fin pins → Bool)
      (ext : Exterior R r link → Bool),
      let installed := wiringWith physical P data pins link (k+1) ec fit
      (∑ z : witness.Hidden position, (witness.seedGrid position).value
        (fun v wires x => interpret values (witness.seedTags position z v wires x))
        (fun t _ => publicBits installed team pin ext t)) =
      MvPolynomial.map (Int.castRingHom L) (∑ int : Wires.Edge r 64 w ec (w+1) → Bool,
        ∏ t, labelQuery (Fin.last k) (0 : ParseTable.State (Fin (k+1) × Bool) size) (installed.word pin ext int team t))

set_option maxHeartbeats 1400000 in
/-- Polynomially many requested coefficient slots can be wired before
any literal or pin choice on this actual program. -/
theorem prewiredSignedQuery {pc : ℕ} (D k size R r w ec a pins link axes depth : ℕ)
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc 64 32 8)
    (fit : fitsWith physical 64 32 r w a R link (k+1) ec)
    (order : Fin (Fintype.card (Fin axes → Deck (depth+2))) ≃ (Fin axes → Deck (depth+2)))
    (hr : (k+1+size+2)^24 ≤ r) : PrewiredSignedQuery D k size R r w ec a pins link axes depth physical P fit order := by
  obtain ⟨witness⟩ := exists_tapeWitness (R := R) (r := r) (link := link) (k := k)
    (regs := 64) (w := w) (e := ec) (width := w+1) (D := D) (pins := pins)
    (a := setupWidth (w+1) (k+1)+(prefixCapacity r 32 64 w (k+1)+1+a)) physical fit order size hr
  refine ⟨witness,?_⟩
  intro position L Gadget _ values data team pin ext
  exact WiredWitness.tape_seed_value (D := D) (q := axes) (depth := depth) (R := R) (r := r)
    (pins := pins) (link := link) (k := k) (regs := 64) (w := w) (e := ec) (width := w+1)
    (a := setupWidth (w+1) (k+1)+(prefixCapacity r 32 64 w (k+1)+1+a))
    (order := order) (s := size) (Gadget := Gadget) (E := L)
    physical fit witness position values (data.enrichedFree physical P (k+1) ec link) team pin ext

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {G : PaidIdentity F D m}
    (cube : FixedCube K) {S : SiteSchedule G} {extra E d Q A B j : ℕ}
    {scales : EpochScales S (cube.pred+1) extra} (b : JointSchedule scales (E+1) d Q A B j)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1400000 in
/-- Choose the named private verifier for the actual signed table, sorter and
selected team geometry before the field-specific reader packet, the machine's
literal contents, or either pin is known. All those later choices use its
original site names, routed fine assignments and degree-component query. -/
theorem LengthBudget.fixed_signed_query {cut k : ℕ} (bound : LengthBudget b cut (k+1))
    (axes depth pins : ℕ) (order : Fin (Fintype.card (Fin axes → Deck (depth+2))) ≃ (Fin axes → Deck (depth+2))) :
    let n := k+1
    let r := stretch b.ρ n
    let size := stretch b.σ n
    let R := b.physical.teamsPred n
    let w := b.physical.word n
    let ξ := (scales.τ:ℝ)/5
    let link := TeamScales.link ξ (R+1) n
    let ec := Wires.sortExponent (block ξ n)
    let eval := signedBody (cube.cubeID G)
    let P := (withStartup eval).program
    let physical := cube.signedSiteProgram G
    let a := freeWidth physical scales.α 32 64 r w n
    ∀ geo : Scale physical ((withStartup eval).slots+1) 64 32 scales.α ξ r n R w ec,
    PrewiredSignedQuery D k size R r w ec a pins link axes depth physical P geo.fits order := by
  intro n r size R w ξ link ec eval P physical a geo
  exact prewiredSignedQuery D k size R r w ec a pins link axes depth physical P geo.fits order bound.replication

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarPostRate
section
/-! # The two signed post-call bounds used at an admitted calendar length -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open VPVNP TeamScales Filter DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins RoutingISA.SignedTaskArena
open scoped Classical

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} (cube : FixedCube K) {extra E dlog Q A B j : ℕ}
    {scales : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} scales (E+1) dlog Q A B j)
    (φ : K →+* F) (q : ℕ) (adv : ℕ → ℕ) (c charge : ℕ)

/-- The original parameter exponent slots and the complete positive reader fit
one batch at this length, simultaneously for every admissible chart. -/
def CalendarPostRateAt (n : ℕ) : Prop :=
  ∀ l, n=l+1 →
    let r := stretch b.ρ n
    let teams := b.physical.teamsPred n+1
    let w := b.physical.word n
    let limit := adv (adviceScale b.σ b.ρ n)
    ∀ {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
      {common : CommonField paid (φ ∘ cube.table) q l size ord} (chart : AdvisedBranch common)
      [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
      (reader : ChosenReader chart teams r w w w (limit+6)), reader.charge≤c*(limit+1)^charge →
      let par := pairedTableParameters (l+1) size
      let scalars := Fintype.card (paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
      teams*(par*Nat.clog 2 (r*(2*l+1)+1))≤r ∧
        512*(teams+1)*(par+scalars+1)*(w+1)+(7+reader.charge)≤r

/-- The uniform post-call estimates of the signed scheduler impose a single
length cutoff before the finite-field reader or its positive prefix is chosen. -/
theorem JointSchedule.eventually_calendar_post_rate (growth : PolynomiallyBounded adv) :
    ∀ᶠ n : ℕ in atTop, CalendarPostRateAt cube b φ q adv c charge n := by
  filter_upwards [b.eventually_startup_post_rates (aux:=φ ∘ cube.table) (q:=q) cube adv growth c charge] with n fits
  intro l index r teams w limit size ord common chart _ _ reader charged par scalars
  exact fits l index chart reader charged 0 0 0 0 0 0 0 0 0 0 (cube.cubeID paid) ⟨0,0,0,0,0⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNativeInnerProjection
section
/-! # Geometry and guard projection for the selected inner steps

The same histogram bits pass to the named node after forgetting the
immutable tape and width columns. This holds for arbitrary child tables and
arbitrary profile words, including profiles rejected by a child or parent.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows
open Packing Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords NamedKernel Physical
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, src.Node last high V E w k i}
variable (r : src.NamedRun last high V E w cap keep hk nodes) (base : Format)
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
variable (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val) (Fintype.card
    (ProgramSchemas.Seeds src last high i)))
variable (edgeRect : ∀ i : Fin b, E (i.val+1) = edgeCapacity e (k*E i.val) (Fintype.card
    (ProgramSchemas.Seeds src last high i)))
variable (fits : ∀ i : Fin b, V (i.val+1) ≤ 2^w) (hm : 0 < m)
local notation3 (prettyPrint := false) "fmt" j => ProgramSchemas.inner src last high k E np w base j
local notation3 (prettyPrint := false) "geo" j => src.StatePins last high V E w j
local notation3 (prettyPrint := false) "pins" j => Format.Output (fmt j) (geo j) (V j) w w
local notation3 (prettyPrint := false) "guesses" => Pin (Cube D) (fun i => (src.pattern i).bins.Bin)
  (src.asPath.depth last high) e.count (fun _ => w)

private theorem cast_geometry {F G : Format} (same : F = G) {X : Type} {v w : ℕ} (z : X) :
    cast (congrArg (fun S : Format => S.Output X v w w) same) (.inl (.inl z)) = .inl (.inl z) := by
  cases same
  rfl

private theorem scheduled_projection {k v v' w : ℕ} {A B X Y : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    (prior next actual : Format) (same : next = actual) (pin : Y → B)
    (kernel : Frame ((Fin k × prior.Output A v w w) ⊕ Y) (actual.Output X v' w w ⊕ Unit))
    (node : Frame ((Fin k × A) ⊕ Y) (X ⊕ Unit))
    (hnode : ∀ (y : Fin k → prior.Output A v w w → Bool) (g : Y → Bool),
      (∀ z : X, kernel.eval (Sum.elim (fun z => y z.1 z.2) g) (.inl (.inl (.inl z))) =
        node.eval (Sum.elim (fun z => y z.1 (.inl (.inl z.2))) g) (.inl z)) ∧
      kernel.eval (Sum.elim (fun z => y z.1 z.2) g) (.inr ()) =
        node.eval (Sum.elim (fun z => y z.1 (.inl (.inl z.2))) g) (.inr ()))
    (x : (Fin k × prior.Output A v w w) ⊕ B → Bool) (result : X ⊕ Unit) :
    let back := cast (congrArg (fun F : Format => F.Output X v' w w) same)
    (scheduled kernel pin back).eval x (Sum.map (fun z => .inl (.inl z)) id result) =
    (scheduled node pin id).eval (x ∘ Sum.map (Prod.map id (fun z => .inl (.inl z))) id) result := by
  intro back
  let y := fun (a : Fin k) (z : prior.Output A v w w) => x (.inl (a,z))
  let g := fun z : B => x (.inr z)
  let child := fun z : Fin k × A => y z.1 (.inl (.inl z.2))
  have aug := scheduled_eval kernel pin back (fun z : Fin k × prior.Output A v w w => y z.1 z.2) g
  have orig := scheduled_eval node pin id child g
  have xsplit : Sum.elim (fun z : Fin k × prior.Output A v w w => y z.1 z.2) g = x := by funext z; cases z <;> rfl
  have plain : Sum.elim child g = x ∘ Sum.map (Prod.map id (fun z : A => .inl (.inl z))) id := by
    funext z; cases z <;> rfl
  rw [xsplit] at aug
  rw [plain] at orig
  rw [aug, orig]
  cases result with
  | inl z =>
    change kernel.eval _ (.inl (back (.inl (.inl z)))) = node.eval _ (.inl z)
    rw [show back (.inl (.inl z)) = .inl (.inl z) from cast_geometry same z]
    exact (hnode y (g ∘ pin)).1 z
  | inr z =>
    cases z
    exact (hnode y (g ∘ pin)).2

/-- Both geometry and the validity bit of a scheduled inner tape node agree
with the original named kernel for every assignment of its child and count pins. -/
theorem steps_project : StepsProject (fun _ z => .inl (.inl z))
    (steps r base header leaf rect edgeRect fits hm) (src.namedKernels last high V E w nodes) := by
  intro j hj x result
  let i : Fin b := ⟨j,hj⟩
  exact scheduled_projection (fmt j) (fmt (j+1)) _ (ProgramSchemas.inner_next src last high k E np w base i)
    (pinEquiv (I := Cube D) (B := fun t => (src.pattern t).bins.Bin)
      (depth := src.asPath.depth last high) (e := e) (fun _ => w) i)
    (node r i (fmt j) header leaf rect edgeRect fits hm) (nodes i)
    (fun y g => ⟨node_geometry r i (fmt j) header leaf rect edgeRect fits hm y g,
      node_guard r i (fmt j) header leaf rect edgeRect fits hm y g⟩) x result

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Inherited WorkWords FrozenTape ProgramSchemas EnrichedOuter SourcePath.NamedRun
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

private theorem resize_project {k b a c : ℕ} (h : a=c) (W : ℕ → ℕ → Type) {V G : ℕ → Type}
    [∀ p i, Fintype (W p i)] [∀ i, Fintype (V i)] [∀ i, Fintype (G i)]
    (pick : ∀ p i, V i → W p i) {f : Steps k b (W a) G} {plain : Steps k b V G}
    (project : StepsProject (pick a) f plain) :
    StepsProject (pick c) (resizeSteps h W G f) plain := by
  subst c
  exact project

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} (R : Compiled bits deep budget cap w)
    (base : Format) (header : WorkWords.Ports (CoverScale.sites (Cube D) start))
    (leaf : P ↪ Fin (CoverScale.sites (Cube D) start)) (wr : WidthRanges S start T w) (hm : 0 < m)
    (t : ℕ) (ht : t<T)
local notation3 (prettyPrint := false) "high" => S.high (offset S start t)
local notation3 (prettyPrint := false) "beginFmt" => installed S start w t (epoch S start w base t)
local notation3 (prettyPrint := false) "geo" j => S.source.StatePins S.last high (fun i => (before S start t i).sites)
  (fun i => (before S start t i).edges) w j
local notation3 (prettyPrint := false) "fmt(" p "," j ")" => inner S.source S.last high S.fanIn (fun i => (before S start t i).edges) p w beginFmt j
local notation3 (prettyPrint := false) "state(" p "," j ")" => (fmt(p,j)).Output (geo j) (before S start t j).sites w w

/-- The inner tape stages of the selected machine preserve the original
geometric states and guard on every histogram assignment, through the actual
transport to the public port numbering. -/
theorem stageSteps_project :
    StepsProject (fun _ z => .inl (.inl z)) (R.stageSteps base header leaf wr hm t ht)
      (R.machine t ht).step := by
  exact resize_project (input_port_count (S := S) (start := start) t) (fun p j => state(p,j))
    (fun _ _ z => .inl (.inl z))
    (NativeTape.steps_project (R.atLevel t ht).program beginFmt (header.outer S start t) (privatePorts S leaf t)
      (width_rectangle S deep ht) (tapeEdgeRectangle S deep ht) (wr.successor t ht) hm)

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNativeProjection
section
/-! # Projection of every frozen-tape history onto its original geometric history

The statement ranges over all profile digits, including invalid count words.
It identifies the accepted word with the very same code of the original
dependent history and projects every returned geometric bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Inherited WorkWords FrozenTape ProgramSchemas EnrichedOuter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} (R : Compiled bits deep budget cap w)
    (base : Format) (header : WorkWords.Ports (CoverScale.sites (Cube D) start))
    (leaf : P ↪ Fin (CoverScale.sites (Cube D) start)) (wr : WidthRanges S start T w) (hm : 0 < m)

/-- Every augmented outer step evaluates to its original state and flag on
the public geometry pins, on every possible child and histogram assignment. -/
theorem tapeSteps_project :
    StepsProject (fun _ z => .inl (.inl z)) (R.tapeSteps base header leaf wr hm) R.machine.steps := by
  intro t ht xg result
  exact R.tapeStep_project base t ht (prepHeader (S:=S) t header) (wr.initial t ht)
    (R.stageSteps base header leaf wr hm t ht) (R.stageSteps_project base header leaf wr hm t ht) xg result


variable {σ : Type} [Fintype σ] (init : Frame σ (outerPins S start w base 0))
    (source : Frame σ (Boundary.Pins S start (boundaryShape S start) w 0))
    (x : σ → Bool) (same : init.eval x ∘ (fun z => .inl (.inl z)) = source.eval x)
include same

/-- For the complete real compiled tree the projection covers both returned
geometry and the bank flag, even for guesses failing at an internal node. -/
theorem tapeCompile_project (g : Slot (fan S) (Machine.Guess S start (fun _ _ => w)) T → Bool) :
    output (R.tapeSteps base header leaf wr hm) T le_rfl (repeatLeaf (fan S) init T) x g ∘ (fun z => .inl (.inl z)) = output R.machine.steps T le_rfl (repeatLeaf (fan S) source T) x g ∧
      flag (R.tapeSteps base header leaf wr hm) T le_rfl (repeatLeaf (fan S) init T) x g = flag R.machine.steps T le_rfl (repeatLeaf (fan S) source T) x g :=
  (R.tapeSteps_project base header leaf wr hm).repeatLeaf T le_rfl init source x x same g

variable (bottom : Admissible (Boundary.Good (S:=S) (start:=start) (bits:=bits)
    (shape:=boundaryShape S start) (w:=w) budget) 0) (seedRead : source.eval x = bottom.val.words)
variable {reserve : ℕ} (widths : ℕ → ℕ) (order : ∀ j, Machine.Guess S start (fun _ _ => w) j ≃ Fin (widths j)) (fit : broadcastWidth (fan S) widths T ≤ reserve)

/-- Every padded word accepted by the augmented machine is the unique original
dependent history code. All unused positions obey the original zero-padding rule. -/
theorem tapeCode_valid (profile : Fin reserve → Bool) :
    validProfile (broadcastOrder (fan S) widths order T) fit (fun g => flag (R.tapeSteps base header leaf wr hm) T le_rfl (repeatLeaf (fan S) init T) x g = true) profile ↔
      ∃! q : (packHistory bottom R.machine.epoch T).Index, (R.machine.nativeCode bottom source x seedRead widths order fit q).val = profile := by
  have eqn : (fun g => flag (R.tapeSteps base header leaf wr hm) T le_rfl (repeatLeaf (fan S) init T) x g = true) = (fun g => flag R.machine.steps T le_rfl (repeatLeaf (fan S) source T) x g = true) := by
    funext g
    rw [(R.tapeCompile_project base header leaf wr hm init source x same g).2]
  exact (congrArg (fun test => validProfile (broadcastOrder (fan S) widths order T) fit test profile) eqn).to_iff.trans
    (R.machine.nativeCode_valid bottom source x seedRead widths order fit profile)

/-- Decoding the original code in the augmented machine returns the exact
same state of that history, with its stored routes, directory and padding. -/
theorem tapeCode_geometry (q : (packHistory bottom R.machine.epoch T).Index) :
    output (R.tapeSteps base header leaf wr hm) T le_rfl (repeatLeaf (fan S) init T) x (readProfile (broadcastOrder (fan S) widths order T) fit (R.machine.nativeCode bottom source x seedRead widths order fit q).val) ∘ (fun z => .inl (.inl z)) =
      ((packHistory bottom R.machine.epoch T).term q).val.words :=
  (R.tapeCompile_project base header leaf wr hm init source x same _).1.trans
    (R.machine.nativeCode_state bottom source x seedRead widths order fit q)

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenProfileTable
section
/-! # Canonical histories and returned words of the fixed-address frozen table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape
open Diagonal Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire
open VPVNP VPVNP.ParseGrammar EnrichedOuter TeamScales VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

attribute [local instance] portFintype
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000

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

local notation "w" => 60*logWidth r n
local notation3 (prettyPrint := false) "fmt" => Boundary.seedFormat G order position copies
local notation3 (prettyPrint := false) "source" => plan.frozenStart G order position σ
local notation3 (prettyPrint := false) "geo" => (plan.execute G order position σ).choose
local notation3 (prettyPrint := false) "seed" => plan.frozenLeaf G order position W tag sites edges ports table x
local notation "header" => WorkWords.grouped (CoverScale.sites (Cube D) (d+1))
  (copies*GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d)
local notation "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))

variable (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < «m»)
    {reserve outs field : ℕ} (widths : ℕ → ℕ)
    (slots : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) j ≃ Fin (widths j))
    (fits : broadcastWidth (fan S) widths T ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ ProgramSchemas.outerPins S (d+1) (60*logWidth r n)
      (Boundary.seedFormat G order position copies) T) (Fin outs × Fin field))
local notation3 (prettyPrint := false) "M" => plan.compiled.machine
local notation3 (prettyPrint := false) "steps" => plan.compiled.tapeSteps fmt header key wr hm
local notation3 (prettyPrint := false) "hist" => compile steps T le_rfl (repeatLeaf (fan S) source T)
local notation3 (prettyPrint := false) "ord" => broadcastOrder (fan S) widths slots T
local notation3 (prettyPrint := false) "code" => (M).nativeCode seed geo x rfl widths slots fits
local notation3 (prettyPrint := false) "tab" ceiling => reservedGeometryTable hist ord fits emit x ceiling

/-- The physical fixed-address table accepts exactly one original history code.
Quantification includes every unused broadcast bit and every failed inner guard. -/
theorem frozenProfile_valid (ceiling : ℕ) (word : Fin reserve → Bool) :
    GeometryOutput.validBit (tab ceiling) (Sum.elim word Fin.elim0)=true ↔
      ∃! q : (packHistory seed (M).epoch T).Index, (code q).val=word := by
  have same := Boundary.seedTapeFrame_geometry S plan G order position geo x
  exact ((reserved_semantics hist ord fits emit x ceiling word).1).trans
    (plan.compiled.tapeCode_valid fmt header key wr hm source geo x same seed rfl widths slots fits word)

/-- On the unique accepted history, the interpreter reads the emitter on the
complete augmented terminal state for that very history. This includes all
immutable rows, private array widths and returned sparse public fields. -/
theorem frozenProfile_words (ceiling : ℕ) (q : (packHistory seed (M).epoch T).Index) :
    nativeTableWords (tab ceiling) (code q).val = fun i => ParseBatchSort.value (fun j =>
      emit.eval (Sum.elim (Sum.elim x (code q).val)
        (output steps T le_rfl (repeatLeaf (fan S) source T) x ((M).packBits seed T le_rfl q))) (i,j)) := by
  have words := (reserved_semantics hist ord fits emit x ceiling (code q).val).2
  unfold emittedWords at words
  rw [(M).nativeCode_readProfile seed geo x rfl widths slots fits q] at words
  exact words

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryFrozenPositiveSites
section
/-! # The complete frozen profile validator on raw positive signed exteriors -/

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

set_option maxRecDepth 6500 in
set_option maxHeartbeats 3200000 in
/-- The augmented geometry program accepts precisely the original public history codes,
even on an arbitrary assignment of the other exterior wires. All its physical
pin guesses, retained boot operands and terminal RAM rows belong to the same
history as the one decoded from the common header. -/
theorem ChosenReader.frozen_profile_positive_sites
    (gateFit : (geometryTable history slots fits emit x).size ≤ gateCeiling) (length : (hdr).length = L.header)
    (wire : HeaderExterior L hdr) (u : Fin (teams+1))
    (pin : Fin indexWidth → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (regions : JointRoom D start a boot st) (copiesFit : reader.packetBitCount ≤ r) (width : b ≤ W)
    (endFits : Allocation.stop fresh reserve gateCeiling o b W < 2^W) :
    let T := sites
    let B := reader.siteOperandsWith physical P S place fit L.header u
    let p := reader.packetAt (place u)
    let pub := T.publicWords u
    let G := wiringWith physical P T indexWidth link n e fit
    let exterior := wire.val
    let F := G.processorFields u pin exterior B.layout.ibase B.layout.hbase B.layout.starbase
    let f := G.transferFrame u L.header B.broadcastBase
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
    let returned := Returns (Evaluator.withStartup pinGeometry) pub mac bank initial
    let time := jointBudget p.bits.length W+f.readTicks+2+((pinSetup.slots+17*B.layout.count+1)+
      GeometryAdviceRate.ticks gateCeiling reserve o b W)
    let dest := Allocation.dest fresh reserve gateCeiling o b
    (Nonempty returned ↔ ∃! q, (nativeCode q).val = word) ∧
    ∀ q, (nativeCode q).val = word → ∃ paths : (Fin B.layout.guessWidth → Bool) ≃ returned, ∀ guess,
      let out := paths guess
      let mem := out.val.2.2
      out.val.1.flatMap TeamRAM.Event.choices = List.ofFn guess ∧ traceCost out.val.1 ≤ time ∧ signedWeight out.val.1 = 1 ∧
      (∃ trace z saved, Runs pub mac JointHeader.bootHeader bank initial trace z saved ∧
        JointHeader.BootHeaderState F f B.advice p pub hdr z saved ∧
        ∀ i < (arena).next, mem i = Pins.preparedMemory B.layout (Pins.extendGuess guess) saved B.layout.count i) ∧
      JointHeader.FlatAt mem f.dst hdr ∧
      (∃ passed, (nativeCode).symm ⟨profileRAM mem f.dst,passed⟩ = q) ∧
      ∀ i, readings mem (dest+i.val) = ParseBatchSort.value (fun j => emit.eval
        (Sum.elim (Sum.elim x word) (output aug rounds le_rfl (repeatLeaf (fan sched) source rounds) x (plan.compiled.machine.packBits leaf rounds le_rfl q))) (i,j)) := by
  intro T B refPacket pub G exterior F f initial returned time dest
  let decl := DeclarationBits.spelling physicalHeader.cube
  let encoded := JointHeader.padded (JointHeader.evaluation (List.ofFn word++decl) tally physicalHeader.rawCounts) 0
  have spelling : hdr = encoded := physicalHeader.bits_eq_emitted
  have encLen : encoded.length = L.header := spelling ▸ length
  have common : ∀ t, (L.exteriorEquiv wire.val).broadcast t = JointHeader.headerBits encoded encLen := by
    intro t
    have h : JointHeader.observed L wire.val t = encoded := (wire.property t).trans spelling
    have he := JointHeader.observed_bits L wire.val t
    have same {l₁ l₂ : List Bool} {h₁ : l₁.length = L.header} {h₂ : l₂.length = L.header} (eqn : l₁=l₂) :
        JointHeader.headerBits l₁ h₁ = JointHeader.headerBits l₂ h₂ := by cases eqn; rfl
    exact he.symm.trans (same h)
  have result := reader.projected_profile_startupReservedCommonWith physical P S fit valuation entry totals old L
    M leaf bottom x rfl widths order fits (fun _ z => .inl (.inl z)) aug
    (plan.compiled.tapeSteps_project fmt hdrPorts key wr hm) source
    (Boundary.seedTapeFrame_geometry sched plan G₀ tileOrder position bottom x) emit D gateCeiling boot bootBits strings
    word decl tally 0 physicalHeader.rawCounts gateFit encLen wire.val common u pin mac bank regions copiesFit width endFits
  exact spelling.symm ▸ result

end Diagonal

end BorderVNP
end Computability
end OAI
end
