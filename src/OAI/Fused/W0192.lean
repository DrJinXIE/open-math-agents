-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0182
import OAI.Fused.W0136
import OAI.Fused.W0169
import OAI.Fused.W0145
import OAI.Fused.W0157
import OAI.Computability.BorderVNP.DiagonalSelectedRouteTable
import OAI.Fused.W0135
import OAI.Fused.W0183
import OAI.Fused.W0130
import OAI.Fused.W0143
import OAI.Fused.W0066

-- SOURCE OAI.Computability.BorderVNP.PackedLocatedFrozenEmission
section
/-! # The actual signed emitter and addresses of the located public gate table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork TerminalCells GridHosts
open CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.LiveWords CellSparse.Packet
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator GeometryAdvice GeometryFrameEncoding GeometryAdviceRate
open RoutingISA.Transmission TeamContraction.ProcessorSlots
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

/-- The native source of the measured static table, including the two original
bundle banks and the physical task that supplies the 37 control words. -/
structure LocatedFrozenEmission (reserve word : ℕ) (state : Type) [Fintype state] where
  /-- Number of words in the emitted cell-packet payload. -/
  packetWords : ℕ
  /-- Number of index bits used by each stable sort bank. -/
  indexBits : ℕ
  /-- Total output arity of the augmented emitter. -/
  outputs : ℕ
  /-- First destination of the native result. -/
  destination : ℕ
  /-- Physical pointers to the marker and payload arrays. -/
  directories : SignedTaskArena.GeometryDirectories
  /-- The signed receiver and its controls for the specified output addresses. -/
  task : SignedTaskArena.Layout
  /-- The terminal Boolean program whose bits form the emitted words. -/
  emitter : Frame ((Unit ⊕ Fin reserve) ⊕ state) (Fin outputs × Fin word)

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {n r d T copies head Q : ℕ} (plan : SeedPlan S n r d T copies head Q)
    {R time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {g : ℕ} {len : Fin n} {state : Fin g} (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (cube : FixedCube K) {extra E degree qa aa bb jj : ℕ} {scale : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{0} scale (E+1) degree qa aa bb jj) (initial : StartupArena) (l size A : ℕ)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "J" => (fan S)^T*tiles
local notation "live" => (R+1)*tiles
local notation "short" => 60*logWidth r n
local notation "w" => b.physical.word n
local notation "cells" => CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T)
local notation3 (prettyPrint := false) "sh" => boundaryShape S (d+1) T
local notation3 (prettyPrint := false) "cables" => (sh).edges+4*(R+1)*tiles
local notation "desc" => seedDescriptionWidth n r axes d (head*logWidth r n)
  (BottomGridBank.bodyBudget (seedBoxCapacity n r axes d (Fintype.card (Direction axes))))
local notation3 (prettyPrint := false) "dir" => freeDirectory R r (G.program.length+time) link tiles
  (GridHosts.inputBlockWidth r n axes d) J desc
local notation "profileCap" => profileReserve r n
local notation "ceiling" => geometryGateCeiling (8*(11920000+1500000+16008100*A+37)) (4*(E+2)) r n
local notation "hooks" => Fintype.card (e.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
local notation3 (prettyPrint := false) "num" => fun z : e.Entry => cube.scalarNumber e (.inl z)
local notation3 (prettyPrint := false) "fmt" => Boundary.seedFormat G order position copies
local notation3 (prettyPrint := false) "epochFmt" => ProgramSchemas.epoch S (d+1) short fmt T
local notation3 (prettyPrint := false) "prep" => (epochFmt).schema.append (Sewn.schema (2*(sh).edges+6*(R+1)*tiles) short)
local notation3 (prettyPrint := false) "lastTape" => FinalTies.tieSchema cables live w

variable (count : (fan S)^T*copies=R+1)
    (hg : 0 < GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d)
    (shortLink : GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d ≤ link)
    (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (inputs : SignedPacketInputBounds S (d+1) T (CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T))
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n) (b.physical.word n) (logWidth r n) E A
      (Fintype.card (e.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      (Boundary.seedFormat G order position copies)
      {freeDirectory R r (G.program.length+time) link (GridHosts.tileCount (Fintype.card (Cube D)) d)
        (GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d) ((fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d)
        (seedDescriptionWidth n r (Fintype.card (Cube D)) d (head*logWidth r n)
        (BottomGridBank.bodyBudget (seedBoxCapacity n r (Fintype.card (Cube D)) d
          (Fintype.card (Direction (Fintype.card (Cube D))))))) with
        sites := GridHosts.tileCount (Fintype.card (Cube D)) d, entries := (fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d}
      rfl (fun z : e.Entry => cube.scalarNumber e (.inl z)))

/-- Form the complete packet source on the chosen static tape. The late literal is
an explicit argument so its program can be identified with the original tape. -/
noncomputable def locatedFrozenEmission {latePins lateInner : ℕ} {Late : Type}
    (late : Wiring R r time latePins link lateInner n Late) :
    LocatedFrozenEmission profileCap w (ProgramSchemas.outerPins S (d+1) short fmt T) := by
  classical
  let shape := inputs sitePos
  dsimp only at shape
  rw [←Nat.mul_assoc 6 (R+1) tiles,←Nat.mul_assoc 4 (R+1) tiles] at shape
  let hs := shape.2.2.2.2.choose
  let hf := shape.2.2.2.2.choose_spec.choose
  let dims := shape.2.2.2.2.choose_spec.choose_spec
  let room := shape.2.1
  let boxes := scheduledBoxes (dir) rfl (num) sitePos
  let tpl := template (prep) (lastTape) boxes hs hf
    (FinalReports.Spare.priv (C:=cells) (g:=hooks) (digits:=w) (E:=Fin J))
    (FinalReports.Spare.reports (C:=cells) (g:=hooks) (digits:=w) (E:=Fin J))
  let marked := BottomReports.BundleSort.markedDepth cells J
  let o := signedGridOutputCount cables cells J live 37 (Total tpl.publicDepth tpl.chunkDepth)+(2^marked+2^marked)
  let origin := Allocation.dest (initial.next+7*(dir).candidates) profileCap ceiling o w
  let dirs := frozenPacketDirectories tpl origin cables J live marked
  let task := b.frozenSignedTask cube n l size head initial (dir) profileCap ceiling o w dirs
  let ctrl : Fin 37 → Fin (2^w) := fun i => Fin.ofNat _ (task.controls i.val)
  let banks := task.cube.cellWriter initial.frame (RoutingOutputs.controlsBase origin cables cells J live) 0
  let owners := Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1))
  let emit := frozenPacketWithBundles (reserve:=profileCap) S G order position Unit late count owners
    room.2.2.2.2.2 (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self cells) room.2.2.2.2.1)) hg shortLink room.2.2.2.1
    (dir) (num) sitePos room.2.2.2.1 task.cube.cellBank task.cube.cellStride task.p.privateGap desc hooks w
    ctrl hs hf room.2.2.2.1 dims.1 room.2.2.2.2.1 shape.2.2.1 dims.2.2.1 origin (head*logWidth r n)
    banks marked (W.frozenBundleShapes position ((fan S)^T) copies)
  exact ⟨Total tpl.publicDepth tpl.chunkDepth,marked,o,origin,dirs,task,emit⟩

local notation3 (prettyPrint := false) "emission" late => locatedFrozenEmission G order position W cube b initial l size A
  count hg shortLink sitePos inputs late

/-- Late source and target gates coincide on arbitrary literal and interior data
for the same template program, including both sorted banks. -/
theorem locatedFrozenEmission_program {latePins lateInner : ℕ} {Late : Type}
    (late : Wiring R r time latePins link lateInner n Late) (same : late.program=G.program) :
    (emission late).emitter=(emission G).emitter := by
  unfold locatedFrozenEmission
  dsimp only
  apply frozenPacketWithBundles_congr_program
  exact same

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedLocatedEmitterOperands
section
/-! # Recovering every static operand of the located complete signed emission -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork TerminalCells GridHosts
open CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.LiveWords CellSparse.Packet
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator GeometryAdvice GeometryFrameEncoding GeometryAdviceRate
open RoutingISA.Transmission TeamContraction.ProcessorSlots
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {n r d T copies head Q : ℕ} (plan : SeedPlan S n r d T copies head Q)
    {R time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {g : ℕ} {len : Fin n} {state : Fin g} (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (cube : FixedCube K) {extra E degree qa aa bb jj : ℕ} {scale : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{0} scale (E+1) degree qa aa bb jj) (initial : StartupArena) (l size A : ℕ)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "J" => (fan S)^T*tiles
local notation "live" => (R+1)*tiles
local notation "short" => 60*logWidth r n
local notation "w" => b.physical.word n
local notation "cells" => CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T)
local notation3 (prettyPrint := false) "sh" => boundaryShape S (d+1) T
local notation3 (prettyPrint := false) "cables" => (sh).edges+4*(R+1)*tiles
local notation "desc" => seedDescriptionWidth n r axes d (head*logWidth r n)
  (BottomGridBank.bodyBudget (seedBoxCapacity n r axes d (Fintype.card (Direction axes))))
local notation3 (prettyPrint := false) "dir" => freeDirectory R r (G.program.length+time) link tiles
  (GridHosts.inputBlockWidth r n axes d) J desc
local notation "profileCap" => profileReserve r n
local notation "ceiling" => geometryGateCeiling (8*(11920000+1500000+16008100*A+37)) (4*(E+2)) r n
local notation "hooks" => Fintype.card (e.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
local notation3 (prettyPrint := false) "num" => fun z : e.Entry => cube.scalarNumber e (.inl z)
local notation3 (prettyPrint := false) "fmt" => Boundary.seedFormat G order position copies
local notation3 (prettyPrint := false) "epochFmt" => ProgramSchemas.epoch S (d+1) short fmt T
local notation3 (prettyPrint := false) "prep" => (epochFmt).schema.append (Sewn.schema (2*(sh).edges+6*(R+1)*tiles) short)
local notation3 (prettyPrint := false) "lastTape" => FinalTies.tieSchema cables live w

variable (count : (fan S)^T*copies=R+1)
    (hg : 0 < GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d)
    (shortLink : GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d ≤ link)
    (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (inputs : SignedPacketInputBounds S (d+1) T (CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T))
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n) (b.physical.word n) (logWidth r n) E A
      (Fintype.card (e.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      (Boundary.seedFormat G order position copies)
      {freeDirectory R r (G.program.length+time) link (GridHosts.tileCount (Fintype.card (Cube D)) d)
        (GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d) ((fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d)
        (seedDescriptionWidth n r (Fintype.card (Cube D)) d (head*logWidth r n)
        (BottomGridBank.bodyBudget (seedBoxCapacity n r (Fintype.card (Cube D)) d
          (Fintype.card (Direction (Fintype.card (Cube D))))))) with
        sites := GridHosts.tileCount (Fintype.card (Cube D)) d, entries := (fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d}
      rfl (fun z : e.Entry => cube.scalarNumber e (.inl z)))


local notation3 (prettyPrint := false) "emission" late => locatedFrozenEmission G order position W cube b initial l size A
  count hg shortLink sitePos inputs late

set_option maxHeartbeats 5200000 in
/-- Recover the packet operands of the charged emission. The tags, sparse
row widths, real control values and both physical banks have the exact
arguments used by the per-history terminal and directory theorems. -/
theorem locatedFrozenEmission_operands {latePins lateInner : ℕ} {Late : Type}
    (late : Wiring R r time latePins link lateInner n Late) :
    ∃ (vf : (sh).sites≤2^short) (cellsFit : cells+1<2^short) (extend : short≤w)
      (hs : ∀ j, ((prep).tags j).length≤ProgramSchemas.signedTagCapacity (e:=e))
      (hf : ∀ j, ((lastTape).tags j).length≤ProgramSchemas.signedTagCapacity (e:=e))
      (sitesFit : (sh).sites<2^w) (sw : ∀ j, (prep).width j≤w)
      (pad : (roster (sh).sites (prep) (lastTape)).length<2^w),
      let z := emission late
      let boxes := scheduledBoxes (dir) rfl (num) sitePos
      let tpl := template (prep) (lastTape) boxes hs hf
        (FinalReports.Spare.priv (C:=cells) (g:=hooks) (digits:=w) (E:=Fin J))
        (FinalReports.Spare.reports (C:=cells) (g:=hooks) (digits:=w) (E:=Fin J))
      let marked := BottomReports.BundleSort.markedDepth cells J
      let coreWords := Total tpl.publicDepth tpl.chunkDepth
      let ctrl : Fin 37 → Fin (2^w) := fun i => Fin.ofNat _ (z.task.controls i.val)
      let banks := z.task.cube.cellWriter initial.frame (RoutingOutputs.controlsBase z.destination cables cells J live) 0
      let owners := Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1))
      z.packetWords=coreWords ∧ z.indexBits=marked ∧
        z.outputs=signedGridOutputCount cables cells J live 37 coreWords+(2^marked+2^marked) ∧
        z.directories=frozenPacketDirectories tpl z.destination cables J live marked ∧
        HEq z.emitter (frozenPacketWithBundles (reserve:=profileCap) S G order position Unit late count owners vf
          (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self cells) cellsFit)) hg shortLink extend (dir) (num) sitePos extend
          z.task.cube.cellBank z.task.cube.cellStride z.task.p.privateGap desc hooks w ctrl hs hf extend sitesFit
          cellsFit sw pad z.destination (head*logWidth r n) banks marked (W.frozenBundleShapes position ((fan S)^T) copies)) := by
  classical
  let shape := inputs sitePos
  dsimp only at shape
  rw [←Nat.mul_assoc 6 (R+1) tiles,←Nat.mul_assoc 4 (R+1) tiles] at shape
  let hs := shape.2.2.2.2.choose
  let hf := shape.2.2.2.2.choose_spec.choose
  let dims := shape.2.2.2.2.choose_spec.choose_spec
  let room := shape.2.1
  exact ⟨room.2.2.2.2.2,room.2.2.2.2.1,room.2.2.2.1,hs,hf,dims.1,shape.2.2.1,dims.2.2.1,rfl,rfl,rfl,rfl,HEq.rfl⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedLocatedBundleAddresses
section
/-! # Address the two original-bundle arrays in a located signed table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork TerminalCells GridHosts
open CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.LiveWords CellSparse.Packet
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator GeometryAdvice GeometryFrameEncoding GeometryAdviceRate
open RoutingISA.Transmission TeamContraction.ProcessorSlots
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {n r d T copies head Q : ℕ} (plan : SeedPlan S n r d T copies head Q)
    {R time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {g : ℕ} {len : Fin n} {state : Fin g} (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (cube : FixedCube K) {extra E degree qa aa bb jj : ℕ} {scale : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{0} scale (E+1) degree qa aa bb jj) (initial : StartupArena) (l size A : ℕ)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "J" => (fan S)^T*tiles
local notation "live" => (R+1)*tiles
local notation "short" => 60*logWidth r n
local notation "w" => b.physical.word n
local notation "cells" => CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T)
local notation3 (prettyPrint := false) "sh" => boundaryShape S (d+1) T
local notation3 (prettyPrint := false) "cables" => (sh).edges+4*(R+1)*tiles
local notation "desc" => seedDescriptionWidth n r axes d (head*logWidth r n)
  (BottomGridBank.bodyBudget (seedBoxCapacity n r axes d (Fintype.card (Direction axes))))
local notation3 (prettyPrint := false) "dir" => freeDirectory R r (G.program.length+time) link tiles
  (GridHosts.inputBlockWidth r n axes d) J desc
local notation "profileCap" => profileReserve r n
local notation "ceiling" => geometryGateCeiling (8*(11920000+1500000+16008100*A+37)) (4*(E+2)) r n
local notation "hooks" => Fintype.card (e.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
local notation3 (prettyPrint := false) "num" => fun z : e.Entry => cube.scalarNumber e (.inl z)
local notation3 (prettyPrint := false) "fmt" => Boundary.seedFormat G order position copies
local notation3 (prettyPrint := false) "epochFmt" => ProgramSchemas.epoch S (d+1) short fmt T
local notation3 (prettyPrint := false) "prep" => (epochFmt).schema.append (Sewn.schema (2*(sh).edges+6*(R+1)*tiles) short)
local notation3 (prettyPrint := false) "lastTape" => FinalTies.tieSchema cables live w

variable (count : (fan S)^T*copies=R+1)
    (hg : 0 < GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d)
    (shortLink : GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d ≤ link)
    (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (inputs : SignedPacketInputBounds S (d+1) T (CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T))
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n) (b.physical.word n) (logWidth r n) E A
      (Fintype.card (e.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      (Boundary.seedFormat G order position copies)
      {freeDirectory R r (G.program.length+time) link (GridHosts.tileCount (Fintype.card (Cube D)) d)
        (GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d) ((fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d)
        (seedDescriptionWidth n r (Fintype.card (Cube D)) d (head*logWidth r n)
        (BottomGridBank.bodyBudget (seedBoxCapacity n r (Fintype.card (Cube D)) d
          (Fintype.card (Direction (Fintype.card (Cube D))))))) with
        sites := GridHosts.tileCount (Fintype.card (Cube D)) d, entries := (fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d}
      rfl (fun z : e.Entry => cube.scalarNumber e (.inl z)))


local notation3 (prettyPrint := false) "emission" late => locatedFrozenEmission G order position W cube b initial l size A
  count hg shortLink sitePos inputs late

set_option maxHeartbeats 8500000 in
/-- The dense signed packet starts at the true output destination. Both
original-bundle banks immediately follow it in the task's own directory,
with one full marked row for each padded sorter slot. -/
theorem locatedFrozenEmission_bundle_columns {latePins lateInner : ℕ} {Late : Type}
    (late : Wiring R r time latePins link lateInner n Late) :
    let z := emission late
    let ordinary := signedGridOutputCount cables cells J live 37 z.packetWords
    let depth := BottomReports.BundleSort.markedDepth cells J
    z.outputs=ordinary+(2^depth+2^depth) ∧ z.directories.bundlePayload=z.destination+ordinary ∧
      z.directories.bundleInverse=z.destination+ordinary+2^depth := by
  intro z ordinary depth
  obtain ⟨vf,cf,extend,hs,hf,sitesFit,sw,pad,core,indexBits,full,dirs,_⟩ :=
    locatedFrozenEmission_operands G order position W cube b initial l size A count hg shortLink sitePos inputs late
  let boxes := scheduledBoxes (dir) rfl (num) sitePos
  let tpl := template (prep) (lastTape) boxes hs hf
    (FinalReports.Spare.priv (C:=cells) (g:=hooks) (digits:=w) (E:=Fin J))
    (FinalReports.Spare.reports (C:=cells) (g:=hooks) (digits:=w) (E:=Fin J))
  have room := (frozenPacketDirectories_locations tpl z.destination cables J live depth).2.2.2
  change z.packetWords=Total tpl.publicDepth tpl.chunkDepth at core
  change z.directories=frozenPacketDirectories tpl z.destination cables J live depth at dirs
  dsimp only [ordinary]
  rw [core,dirs]
  exact ⟨full,room.1,room.2⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedLocatedFrozenSemantics
section
/-! # Semantics and native output words of the table at its physical addresses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork TerminalCells GridHosts
open CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.LiveWords CellSparse.Packet
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator GeometryAdvice GeometryFrameEncoding GeometryAdviceRate
open RoutingISA.Transmission TeamContraction.ProcessorSlots
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {n r d T copies head Q : ℕ} (plan : SeedPlan S n r d T copies head Q)
    {R time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {g : ℕ} {len : Fin n} {state : Fin g} (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (cube : FixedCube K) {extra E degree qa aa bb jj : ℕ} {scale : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{0} scale (E+1) degree qa aa bb jj) (initial : StartupArena) (l size A : ℕ)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "J" => (fan S)^T*tiles
local notation "live" => (R+1)*tiles
local notation "short" => 60*logWidth r n
local notation "w" => b.physical.word n
local notation "cells" => CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T)
local notation3 (prettyPrint := false) "sh" => boundaryShape S (d+1) T
local notation3 (prettyPrint := false) "cables" => (sh).edges+4*(R+1)*tiles
local notation "desc" => seedDescriptionWidth n r axes d (head*logWidth r n)
  (BottomGridBank.bodyBudget (seedBoxCapacity n r axes d (Fintype.card (Direction axes))))
local notation3 (prettyPrint := false) "dir" => freeDirectory R r (G.program.length+time) link tiles
  (GridHosts.inputBlockWidth r n axes d) J desc
local notation "profileCap" => profileReserve r n
local notation "ceiling" => geometryGateCeiling (8*(11920000+1500000+16008100*A+37)) (4*(E+2)) r n
local notation "hooks" => Fintype.card (e.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
local notation3 (prettyPrint := false) "num" => fun z : e.Entry => cube.scalarNumber e (.inl z)
local notation3 (prettyPrint := false) "fmt" => Boundary.seedFormat G order position copies
local notation3 (prettyPrint := false) "epochFmt" => ProgramSchemas.epoch S (d+1) short fmt T
local notation3 (prettyPrint := false) "prep" => (epochFmt).schema.append (Sewn.schema (2*(sh).edges+6*(R+1)*tiles) short)
local notation3 (prettyPrint := false) "lastTape" => FinalTies.tieSchema cables live w

variable (count : (fan S)^T*copies=R+1)
    (hg : 0 < GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d)
    (shortLink : GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d ≤ link)
    (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (inputs : SignedPacketInputBounds S (d+1) T (CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T))
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n) (b.physical.word n) (logWidth r n) E A
      (Fintype.card (e.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      (Boundary.seedFormat G order position copies)
      {freeDirectory R r (G.program.length+time) link (GridHosts.tileCount (Fintype.card (Cube D)) d)
        (GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d) ((fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d)
        (seedDescriptionWidth n r (Fintype.card (Cube D)) d (head*logWidth r n)
        (BottomGridBank.bodyBudget (seedBoxCapacity n r (Fintype.card (Cube D)) d
          (Fintype.card (Direction (Fintype.card (Cube D))))))) with
        sites := GridHosts.tileCount (Fintype.card (Cube D)) d, entries := (fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d}
      rfl (fun z : e.Entry => cube.scalarNumber e (.inl z)))

variable (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < «m») (paid : plan.TapeWithin S wr hm)
    (qpos : 1≤Q) (hpos : 1≤logWidth r n) (wordEq : b.physical.word n=(logWidth r n)^(E+2))
    (window : NativeGeometryWindow (8*(11920000+1500000+16008100*A+37)) (4*(E+2)) n r (b.physical.word n) (R+1)
      (GridHosts.tileCount (Fintype.card (Cube D)) d) ((fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d)
      (routingRows (boundaryShape S (d+1) T) (CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T))
        ((fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d) ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)))
    (φ : K →+* F) (q : ℕ) (adv : ℕ → ℕ) (c k factor : ℕ) (batch : r=stretch b.ρ n)
    (install : SignedReaderInstallAt (aux:=φ ∘ cube.table) (q:=q) cube b (cube.signedSiteProgram e) adv c k factor
      (4*(E+2)) (8*(11920000+1500000+16008100*A+37)) n)

local notation3 (prettyPrint := false) "located₁" => plan.locatedFrozenTable G order position W cube b initial l size A
  wr hm paid count qpos hpos wordEq hg shortLink sitePos inputs window φ q adv c k factor batch install
local notation3 (prettyPrint := false) "packet₁" late => locatedFrozenEmission G order position W cube b initial l size A
  count hg shortLink sitePos inputs late
local notation3 (prettyPrint := false) "width₁" => fun i => Fintype.card (Machine.Guess S (d+1) (fun _ _ => short) i)
local notation3 (prettyPrint := false) "slots₁" => fun i => Fintype.equivFin (Machine.Guess S (d+1) (fun _ _ => short) i)
local notation3 (prettyPrint := false) "input₁" => fun _ : Unit => false
local notation3 (prettyPrint := false) "base₁" => plan.frozenStart G order position Unit
local notation3 (prettyPrint := false) "header₁" => WorkWords.grouped (CoverScale.sites (Cube D) (d+1))
  (copies*GridHosts.inputBlockWidth r n axes d)
local notation3 (prettyPrint := false) "key₁" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "steps₁" => plan.compiled.tapeSteps fmt header₁ key₁ wr hm
local notation3 (prettyPrint := false) "hist₁" => compile steps₁ T le_rfl (repeatLeaf (fan S) base₁ T)
local notation3 (prettyPrint := false) "order₁" => broadcastOrder (fan S) width₁ slots₁ T
local notation3 (prettyPrint := false) "fit₁" => plan.profile_order_fits width₁ slots₁

/-- The public startup, directory pointers, physical task and gate lowering
are those of the original signed emitter before any live pin is supplied. -/
theorem locatedFrozenTable_source :
    (located₁).outputs=(packet₁ G).outputs ∧ (located₁).directories=(packet₁ G).directories ∧
      (packet₁ G).destination=Allocation.dest (initial.next+7*(dir).candidates) profileCap ceiling (located₁).outputs w ∧
      (packet₁ G).task=b.frozenSignedTask cube n l size head initial (dir) profileCap ceiling (located₁).outputs w
        (located₁).directories ∧
      (located₁).raw=geometryTable hist₁ order₁ fit₁ (packet₁ G).emitter input₁ := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

variable (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables F)
local notation3 (prettyPrint := false) "seed₁" => plan.frozenLeaf G order position W tag sites edges ports table input₁
local notation3 (prettyPrint := false) "geo₁" => (plan.execute G order position Unit).choose
local notation3 (prettyPrint := false) "code₁" => plan.compiled.machine.nativeCode seed₁ geo₁ input₁ rfl width₁ slots₁ fit₁

set_option maxHeartbeats 5000000 in
/-- Characterize all raw inputs of the actual installed table by the unique
original history, including every unused bit and each rejected profile. -/
theorem locatedFrozenTable_valid (raw : Fin (profileReserve r n) → Bool) :
    GeometryOutput.validBit ((located₁).raw.reserve ceiling) (Sum.elim raw Fin.elim0)=true ↔
      ∃! h : (packHistory seed₁ plan.compiled.machine.epoch T).Index,(code₁ h).val=raw := by
  exact plan.frozenProfile_valid G order position W tag sites edges ports table input₁ wr hm width₁ slots₁ fit₁
    (packet₁ G).emitter ceiling raw

set_option maxHeartbeats 6000000 in
/-- Read every actual output of the located table on an original history.
The same equality holds after installing the late literal into the template. -/
theorem locatedFrozenTable_words {latePins lateInner : ℕ} {Late : Type} (late : Wiring R r time latePins link lateInner n Late)
    (same : late.program=G.program) (h : (packHistory seed₁ plan.compiled.machine.epoch T).Index) :
    nativeTableWords ((located₁).raw.reserve ceiling) (code₁ h).val=fun i =>
      ParseBatchSort.value (fun j => (packet₁ late).emitter.eval (Sum.elim (Sum.elim input₁ (code₁ h).val)
        (output steps₁ T le_rfl (repeatLeaf (fan S) base₁ T) input₁ (plan.compiled.machine.packBits seed₁ T le_rfl h))) (i,j)) := by
  rw [locatedFrozenEmission_program G order position W cube b initial l size A count hg shortLink sitePos inputs late same]
  exact plan.frozenProfile_words G order position W tag sites edges ports table input₁ wr hm width₁ slots₁ fit₁
    (packet₁ G).emitter ceiling h

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedLocatedFrozenRoutingShape
section
/-! # The output shape of the located signed gate table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork TerminalCells GridHosts
open CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.LiveWords CellSparse.Packet
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator GeometryAdvice GeometryFrameEncoding GeometryAdviceRate
open RoutingISA.Transmission TeamContraction.ProcessorSlots
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {n r d T copies head Q : ℕ} (plan : SeedPlan S n r d T copies head Q)
    {R time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {g : ℕ} {len : Fin n} {state : Fin g} (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (cube : FixedCube K) {extra E degree qa aa bb jj : ℕ} {scale : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{0} scale (E+1) degree qa aa bb jj) (initial : StartupArena) (l size A : ℕ)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "J" => (fan S)^T*tiles
local notation "live" => (R+1)*tiles
local notation "short" => 60*logWidth r n
local notation "w" => b.physical.word n
local notation "cells" => CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T)
local notation3 (prettyPrint := false) "sh" => boundaryShape S (d+1) T
local notation3 (prettyPrint := false) "cables" => (sh).edges+4*(R+1)*tiles
local notation "desc" => seedDescriptionWidth n r axes d (head*logWidth r n)
  (BottomGridBank.bodyBudget (seedBoxCapacity n r axes d (Fintype.card (Direction axes))))
local notation3 (prettyPrint := false) "dir" => freeDirectory R r (G.program.length+time) link tiles
  (GridHosts.inputBlockWidth r n axes d) J desc
local notation "hooks" => Fintype.card (e.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
local notation3 (prettyPrint := false) "num" => fun z : e.Entry => cube.scalarNumber e (.inl z)
local notation3 (prettyPrint := false) "fmt" => Boundary.seedFormat G order position copies
/-- The installed gate table publishes the full routing prefix, all 37 controls,
the term-dependent packet capacity and both padded original-bundle arrays. -/
theorem locatedFrozenTable_output_shape
    (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < m) (paid : plan.TapeWithin S wr hm)
    (count : (fan S)^T*copies=R+1) (qpos : 1 ≤ Q) (hpos : 1 ≤ logWidth r n)
    (wordEq : b.physical.word n = (logWidth r n)^(E+2))
    (hg : 0 < GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d)
    (shortLink : GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d ≤ link)
    (sitePos : 0 < (sh).sites)
    (inputs : SignedPacketInputBounds S (d+1) T cells live short w (logWidth r n) E A hooks fmt
      {dir with sites := tiles,entries := J} rfl num)
    (window : NativeGeometryWindow (8*(11920000+1500000+16008100*A+37)) (4*(E+2)) n r w (R+1) tiles J
      (routingRows sh cells J live))
    (φ : K →+* F) (q : ℕ) (adv : ℕ → ℕ) (c k factor : ℕ) (batch : r = stretch b.ρ n)
    (install : SignedReaderInstallAt (aux:=φ ∘ cube.table) (q:=q) cube b (cube.signedSiteProgram e)
      adv c k factor (4*(E+2)) (8*(11920000+1500000+16008100*A+37)) n) :
    let t := plan.locatedFrozenTable G order position W cube b initial l size A wr hm paid count qpos hpos
      wordEq hg shortLink sitePos inputs window φ q adv c k factor batch install
    let depth := BottomReports.BundleSort.markedDepth cells J
    ∃ pack, t.outputs = signedGridOutputCount cables cells J live 37 pack+(2^depth+2^depth) := by
  exact ⟨_,rfl⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalLocatedFrozenRouting
section
/-! # Routing the located signed table on the chosen schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP Filter Branch Crossing Cover Packing TeamScales ExternalSew
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule EnrichedOuter
open TeamContraction TeamContraction.JointHeader TeamContraction.ProcessorSlots RoutingISA
open GeometryAdvice GeometryAdviceRate _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m}
    {S : SiteSchedule e} (cube : FixedCube K) {extra E deg Q A B j : ℕ}
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) deg Q A B j)
    (φ : K →+* F) (q : ℕ) (adv : ℕ → ℕ) (c k n : ℕ)

local notation "r" => stretch b.ρ n
local notation "R" => b.physical.teamsPred n
local notation "W" => b.physical.word n
local notation "ξ" => (s.τ:ℝ)/5
local notation "X" => exterior ξ r n
local notation "lim" => adv (adviceScale b.σ b.ρ n)
local notation "reserve" => SeedPlan.profileReserve r n
local notation "start" => CoverScale.initialDepth (Epoch.Cube D) r n
local notation "T" => epochs s.τ n
local notation "V" => CoverScale.sites (Epoch.Cube D) start
local notation "symbols" => alphabet s.α n
local notation "cap" => declarationCap cube.pred symbols (blocksFor ((R+1)*X : ℕ)
  (cube.h*cube.b) (symbols^(cube.pred+1))) cube.b cube.h cube.width
local notation "entries" => _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width

/-- At this batch the original sewn paths and the concrete located table use the same
per-link exterior budget. Table allocation precedes both the live placement and route rows. -/
structure LocatedFrozenRoutingAt : Prop where
  /-- Every history on a selected signed plan uses the calibrated crossing width. -/
  sewn : ∀ header work, ∀ plan : SeedPlan S n r (start-1) T (width n s.α) header work,
    ∃ count : (fan S)^T*width n s.α=R+1, plan.SewnWidths count (b.physical.link n) X (1/2)
  /-- The actual reserved table and the task built from its directory accept every ordered route table. -/
  table : ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField e (φ ∘ cube.table) q l size ord} (chart : AdvisedBranch common)
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (R+1) r (b.physical.multBits n) (b.physical.tally n) W (lim+6)),
    reader.charge≤c*(lim+1)^k →
    let len := PositiveFields.width reserve cube.pred symbols cap (R+1)
      (pairedTableParameters (l+1) size+Fintype.card (e.Entry ⊕ entries)) (b.physical.tally n)
    let initial : StartupArena := ⟨R+1,r,literal s.α n,b.physical.link n,len,reader.packetBitCount⟩
    ∀ (header desc ceiling factor tiles origins : ℕ)
      (t : SeedPlan.LocatedFrozenTable reserve W ceiling n r (R+1) tiles origins (fun raw o =>
        SignedTableStartupAt (aux:=φ ∘ cube.table) (q:=q) cube b (cube.signedSiteProgram e)
          adv c k factor n raw ceiling ceiling o W desc)),
    let gates := (t.raw.reserve ceiling).size
    let dir := b.signedStartupDirectory n desc
    let task := b.frozenSignedTask cube n l size header initial dir reserve ceiling t.outputs W t.directories
    SelectedRawWriterRoom task.cube dir W X initial.next reserve gates t.outputs W ∧
      RouteTableInputs task.cube dir s.α ξ n W initial.frame (b.physical.link n)

/-- The original packet's startup receipt supplies the reader copy bound. Its measured serialization
pays the selected row table and checked raw writer on the very same frozen task. -/
theorem JointSchedule.eventually_located_frozen_routing (poly : PolynomiallyBounded adv) :
    ∀ᶠ n : ℕ in atTop, LocatedFrozenRoutingAt cube b φ q adv c k n := by
  filter_upwards [b.eventually_signedSewnWidths (1/2) (by norm_num),
    b.eventually_common_route_header (aux:=φ ∘ cube.table) (q:=q) cube adv poly c k,
    b.eventually_signed_free_table cube,b.eventually_cube_startup_workspace cube,
    b.eventually_selected_raw_writer_room cube,b.eventually_word_capacity 1 0,eventually_ge_atTop 1]
    with n sewn headerFits route workspace raw words hn
  refine ⟨sewn,?_⟩
  intro l size ord common chart _ _ reader cost len initial head desc ceiling factor tiles origins
    t gates dir task
  let batch := stretch b.ρ n
  let word := b.physical.word n
  let profile := SeedPlan.profileReserve batch n
  let traffic := exterior ((s.τ:ℝ)/5) batch n
  have lenFit := (headerFits.2 chart reader cost).2.1
  have copied := (t.startup chart reader cost).2.2.1
  have packet : packetWords ceiling profile t.outputs word*word ≤ batch*width n (95/100:ℝ) :=
    (Nat.le_add_left ..).trans t.packet_bound
  have positive : 1 ≤ word := by
    have h := words.2.2.1
    by_contra! bad
    have zero : word = 0 := by omega
    change 1*(batch*n+1)^0 < 2^word at h
    simp [zero] at h
  have hr := stretch_one b.ρ n
  have hα : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have literal_le : literal s.α n ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n)
      (show 1-(s.α:ℝ)/3 ≤ 1 by linarith)).trans_eq (Real.rpow_one _))
  have high := workspace dir len reader.packetBitCount (batch*n) profile ceiling t.outputs word lenFit copied
    (Nat.mul_pos hr hn) (Nat.mul_le_mul_left batch literal_le) le_rfl rfl rfl rfl (le_refl _) rfl rfl positive packet
  change SelectedRawWriterRoom task.cube dir word traffic initial.next profile (t.raw.reserve ceiling).size t.outputs word ∧ _
  rw [t.reserved_size]
  exact ⟨raw desc initial.next profile ceiling t.outputs word high.2.1,
    route desc len reader.packetBitCount profile ceiling t.outputs word lenFit copied positive packet⟩

variable {cube b φ q adv c k n}

/-- Instantiating the physical startup and the true grid directory by their
registered equalities preserves both admissions on the same gate instructions. -/
theorem LocatedFrozenRoutingAt.table_at (h : LocatedFrozenRoutingAt cube b φ q adv c k n) :
    ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField e (φ ∘ cube.table) q l size ord} (chart : AdvisedBranch common)
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (R+1) r (b.physical.multBits n) (b.physical.tally n) W (lim+6)),
    reader.charge≤c*(lim+1)^k →
    let len := PositiveFields.width reserve cube.pred symbols cap (R+1)
      (pairedTableParameters (l+1) size+Fintype.card (e.Entry ⊕ entries)) (b.physical.tally n)
    let canonical : StartupArena := ⟨R+1,r,literal s.α n,b.physical.link n,len,reader.packetBitCount⟩
    ∀ (header desc ceiling factor tiles origins : ℕ)
      (t : SeedPlan.LocatedFrozenTable reserve W ceiling n r (R+1) tiles origins (fun raw o =>
        SignedTableStartupAt (aux:=φ ∘ cube.table) (q:=q) cube b (cube.signedSiteProgram e)
          adv c k factor n raw ceiling ceiling o W desc)),
    ∀ (initial : StartupArena) (dir : Directory.Layout) (link : ℕ),
    initial = canonical → dir = b.signedStartupDirectory n desc → link = b.physical.link n →
    let gates := (t.raw.reserve ceiling).size
    let task := b.frozenSignedTask cube n l size header initial dir reserve ceiling t.outputs W t.directories
    SelectedRawWriterRoom task.cube dir W X initial.next reserve gates t.outputs W ∧
      RouteTableInputs task.cube dir s.α ξ n W initial.frame link := by
  intro l size ord common chart _ _ reader cost len canonical header desc ceiling factor tiles origins
    t initial dir link initialEq dirEq linkEq
  subst initial dir link
  exact h.table chart reader cost header desc ceiling factor tiles origins t

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenChosenPacket
section
/-! # Cell and bundle output at a genuine return of the chosen signed program -/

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
set_option maxHeartbeats 12800000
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
variable (pad : (roster (boundaryShape S (d+1) T).sites ((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))) (FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth)).length<2^qbits)
    (dest hdr : ℕ)
local notation3 (prettyPrint := false) "at₁" => Retained.packetBase dest ((H₁).edges+(p₁).slots) cells J₁ live₁ control
local notation3 (prettyPrint := false) "packet₁" => (feeds₁).ordered scp final₁ boxes₁ hs hf priv₁ reports₁ keyFits keyFits sitesFit
  (Nat.lt_trans (Nat.lt_succ_self cells) keysFit) sw (fun _ => le_rfl) (fun _ => Fin.last cells) ptr₁ pad at₁ hdr
local notation3 (prettyPrint := false) "out₁" => frozenPacketEmitter (reserve := reserve) S G order position σ actual
  count cellNumber vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits controls
  hs hf keyFits sitesFit keysFit sw pad dest hdr
local notation3 (prettyPrint := false) "read₁" => Sum.elim ((source₂).eval input₁) saved₁
local notation3 (prettyPrint := false) "cell₁" => TerminalTable.cell F₂ cellPos ((source₂).eval input₁)
local notation3 (prettyPrint := false) "bit₁" => TerminalTable.bitStart F₂ ((source₂).eval input₁)
local notation3 (prettyPrint := false) "box₁" => TerminalTable.boxStart F₂ boxes₁ cellPos ((source₂).eval input₁)
local notation3 (prettyPrint := false) "args₁" => (feeds₁).arguments read₁
local notation3 (prettyPrint := false) "directory₁" => directory scp final₁ boxes₁ hs hf priv₁ reports₁
  args₁ ((hist₁).eval read₁) ((feeds₁).binding.eval read₁) cell₁ bit₁ box₁
local notation3 (prettyPrint := false) "field₁" => fun (i : Fin (roster (H₁).sites scp final₁).length) =>
  scalarArgs (cap := tagCap) scp final₁ ((hist₁).eval read₁) ((feeds₁).binding.eval read₁) bit₁ box₁ ((roster (H₁).sites scp final₁).get i)

variable (bankLayout : CellBanks.Layout) (bundleBits : ℕ) (shapes : Fin ((fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d) → BottomReports.BundleSort.Shape)
local notation3 (prettyPrint := false) "banks" => ({bankLayout with cells := cells} : CellBanks.Layout)
local notation3 (prettyPrint := false) "bankValid" => VPVNP.VerifierNetwork.Frame.initial (fun _ : Unit => Sum.inr true)
local notation3 (prettyPrint := false) "bankSource" => BottomReports.BundleSort.source cells bundleBits
  (BottomReports.BundleSort.geometryHeaders F₂ old₁ desc (BottomReports.BundleSort.bankConfig banks gap bankValid) shapes)
local notation3 (prettyPrint := false) "packetSize" => signedGridOutputCount ((H₁).edges+4*(R+1)*tiles) cells J₁ live₁
  control (Total (tpl₁).publicDepth (tpl₁).chunkDepth)
local notation3 (prettyPrint := false) "fullSize" => packetSize+(2^bundleBits+2^bundleBits)
local notation3 (prettyPrint := false) "fullEmit" => frozenPacketWithBundles (reserve := reserve) S G order position σ actual
  count cellNumber vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits controls hs hf
  keyFits sitesFit keysFit sw pad dest hdr bankLayout bundleBits shapes

variable {scalar : Type} [Fintype scalar] {supplement : scalar → K} {characteristic lenPred candidate : ℕ}
    {order₂ : Fin (lenPred+1) × Bool ≃ Fin (2*(lenPred+1))}
    {field : CommonField e supplement characteristic lenPred candidate order₂} {chart : AdvisedBranch field}
    [Fact field.p.Prime] [Algebra (ZMod field.p) chart.E] {mult tally wordBits pinWidth pc regs routines spare sortExp : ℕ}
    (reader : ChosenReader chart (R+1) r mult tally wordBits pinWidth)
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc regs 32 routines)
    (data : SiteData R r regs 32 wordBits spare) (fitSite : fitsWith physical regs 32 r wordBits spare R ell n sortExp)
    (valuation entry totals : Fin (R+1) → ℕ) (old : Fin (R+1) → Fin 81 → Word wordBits)
    (wireLayout : Routing.WireLayout (R+1) r ell) (ceiling : ℕ)
    (bootStripe : GeometryAdvice.Stripe) (bootBits : Fin (R+1) → List Bool)
    (descriptors : Fin dir.entries → Fin dir.description → Bool)
    {cubeAxes symbols cap claimsDim : ℕ} (rawHeader : JointHeader.PositiveFields reserve cubeAxes symbols cap (R+1) claimsDim tally)
local notation "pinCount" => (pairedTableParameters (lenPred+1) candidate+2)*pinWidth
local notation3 (prettyPrint := false) "early" => reader.startupArenaWith (n:=n) (reg:=regs) physical spare ell wireLayout.header
local notation3 (prettyPrint := false) "fresh" => (early).next+7*dir.candidates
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
local notation3 (prettyPrint := false) "site" => reader.startupSitesWith physical P data place fitSite dir bootStripe stripe
  bootBits geomBits descriptors wireLayout.header
local notation3 (prettyPrint := false) "linkWiring" => wiringWith physical P site pinCount ell n sortExp fitSite

include pw room hook in
/-- Every return from the selected program on this shared header publishes the
real cell packet, routing and sorted bundle banks for exactly its original history. -/
theorem frozen_chosen_packet
    (sizeFit : ∀ c, guessedSize finalN cells₁ c+siteSize finalN cells₁ c (fun v => (rawState v).program.size)
      +suppliedSize finalN cells₁ c < 2^packetWidth)
    (countRoom : ∀ c, guessedSize finalN cells₁ c+siteSize finalN cells₁ c (fun v => (rawState v).program.size)
      +suppliedSize finalN cells₁ c+gadgets*digits ≤ 2^packetWidth)
    (wide : 2^(tpl₁).recordDepth≤2^(packetWidth+k))
    (boxRoom : (∑ i, (boxes₁ i).length)<2^packetWidth)
    (rowRoom : (scp).rows.length+(final₁).rows.length<2^packetWidth)
    (capRoom : tagCap<2^packetWidth) (three : 3<2^packetWidth)
    (known : ∀ i t, t∈boxWords (boxes₁ i) → t<2^packetWidth)
    (reportRows : ∀ c, (reports₁ c).length<2^packetWidth)
    (vectors : ∀ c r, r∈reports₁ c → r.length<2^packetWidth)
    (limit : Fin cells → ℕ) (limitRoom : ∀ c, limit c<2^packetWidth)
    (bounds : ∀ c : Fin cells, ∀ r ∈ (FinalCell.directory (fun i => (cell₁ i).val) finalN (fun v => (cells₁ v).val)
      (s₁).rows.site edge₁ port₁ (fun v => (rawState v).program) c.val ((directory₁).reports c.castSucc)).records,
      RecordFields r (limit c))
    (bufferRoom : at₁+2^(tpl₁).publicDepth<2^packetWidth) (descRoom : 2^(tpl₁).chunkDepth≤2^packetWidth) (headerRoom : hdr<2^packetWidth)
    (gateFit : (geometryTable aug order₁ fit fullEmit x).size≤ceiling)
    (geometryDest : Allocation.dest fresh reserve ceiling fullSize packetWidth=dest)
    (lenFits : rawHeader.bits.length=wireLayout.header) (wire : HeaderExterior wireLayout rawHeader.bits)
    (u : Fin (R+1)) (pin : Fin pinCount → Bool) (mac : TeamOpcode.Macros wordBits 8) (bank : RoutingISA.Bank wordBits)
    (regions : JointRoom dir (freeStartWith physical r 32 regs wordBits n) spare bootStripe stripe)
    (copiesFit : reader.packetBitCount≤r) (wfit : packetWidth≤wordBits)
    (endFits : Allocation.stop fresh reserve ceiling fullSize packetWidth wordBits<2^wordBits) (encoded : code₁=rawHeader.profile) :
    let op := reader.siteOperandsWith physical P data place fitSite wireLayout.header u
    let pk := reader.packetAt (place u)
    let pub := (site).publicWords u
    let fs := (linkWiring).processorFields u pin wire.val op.layout.ibase op.layout.hbase op.layout.starbase
    let bc := (linkWiring).transferFrame u wireLayout.header op.broadcastBase
    let initial := RAMMemory.initialMemory fs.header.length (TeamTapeInputEmit.headerWord wordBits fs.header)
    let timeBound := jointBudget pk.bits.length wordBits+bc.readTicks+2+
      ((pinSetup.slots+17*op.layout.count+1)+GeometryAdviceRate.ticks ceiling reserve fullSize packetWidth wordBits)
    let arg := adviceOffsetWith physical r 32 regs wordBits n
    ∃ pf : Pins.ProcessorFields ((early).operands u arg pk).layout,
      ProfilePaths (withStartup pinGeometry) op.layout.guessWidth pub mac bank initial True timeBound dest
        (emittedWords aug order₁ fit fullEmit x code₁) (BootResidence (F:=pf) early u arg pk bc op.advice pub mac
          rawHeader.bits initial bank) ∧
      ∀ ret : Returns (withStartup pinGeometry) pub mac bank initial, let ram := readings ret.val.2.2
        Image F₂ old₁ id ((source₂).eval input₁) dest ram ∧
          (∀ i : Fin control, ram (controlsBase dest ((H₁).edges+(p₁).slots) cells J₁ live₁+i.val)=(controls i).val) ∧
          Published directory₁ (tpl₁).publicDepth (tpl₁).chunkDepth at₁ hdr ptr₁ ((tpl₁).arguments args₁ field₁) ram ∧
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
  obtain ⟨pf,all⟩ := reader.frozen_profile_chosen_paths physical P data fitSite valuation entry totals old wireLayout
    plan G order position W tag sites edges ports table x wr hm widths ord fit fullEmit dir ceiling bootStripe bootBits
    descriptors rawHeader gateFit lenFits wire u pin mac bank regions copiesFit wfit endFits q encoded
  have moved := profilePaths_eq all Iff.rfl rfl geometryDest rfl
  refine ⟨pf,moved,?_⟩
  intro ret ram
  have split := ProfilePaths.split_headerBanks aug order₁ fit x code₁ out₁ source₂ banks F₂ old₁ desc gap shapes bankValid moved
  obtain ⟨img,controlsAt,published,content⟩ := plan.frozen_prepared_packet G order position W tag sites edges ports
    table x wr hm seeds number widths ord fit actual count cellNumber vf cf hg short pw extend room hook q dir
    sitePos cellPos ownerFits arena stride gap desc gadgets digits controls hs hf keyFits sitesFit keysFit sw pad dest hdr
    sizeFit countRoom wide boxRoom rowRoom capRoom three known reportRows vectors limit limitRoom bounds bufferRoom
    descRoom headerRoom wfit split.1 ret
  exact ⟨img,controlsAt,published,split.2 ret,content⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenChosenBootCells
section
/-! # The signed boot's attained placements on the original frozen history -/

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
set_option maxHeartbeats 12800000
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
variable (pad : (roster (boundaryShape S (d+1) T).sites ((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))) (FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth)).length<2^qbits)
    (dest hdr : ℕ)
local notation3 (prettyPrint := false) "at₁" => Retained.packetBase dest ((H₁).edges+(p₁).slots) cells J₁ live₁ control
local notation3 (prettyPrint := false) "packet₁" => (feeds₁).ordered scp final₁ boxes₁ hs hf priv₁ reports₁ keyFits keyFits sitesFit
  (Nat.lt_trans (Nat.lt_succ_self cells) keysFit) sw (fun _ => le_rfl) (fun _ => Fin.last cells) ptr₁ pad at₁ hdr
local notation3 (prettyPrint := false) "out₁" => frozenPacketEmitter (reserve := reserve) S G order position σ actual
  count cellNumber vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits controls
  hs hf keyFits sitesFit keysFit sw pad dest hdr
local notation3 (prettyPrint := false) "read₁" => Sum.elim ((source₂).eval input₁) saved₁
local notation3 (prettyPrint := false) "cell₁" => TerminalTable.cell F₂ cellPos ((source₂).eval input₁)
local notation3 (prettyPrint := false) "bit₁" => TerminalTable.bitStart F₂ ((source₂).eval input₁)
local notation3 (prettyPrint := false) "box₁" => TerminalTable.boxStart F₂ boxes₁ cellPos ((source₂).eval input₁)
local notation3 (prettyPrint := false) "args₁" => (feeds₁).arguments read₁
local notation3 (prettyPrint := false) "directory₁" => directory scp final₁ boxes₁ hs hf priv₁ reports₁
  args₁ ((hist₁).eval read₁) ((feeds₁).binding.eval read₁) cell₁ bit₁ box₁
local notation3 (prettyPrint := false) "field₁" => fun (i : Fin (roster (H₁).sites scp final₁).length) =>
  scalarArgs (cap := tagCap) scp final₁ ((hist₁).eval read₁) ((feeds₁).binding.eval read₁) bit₁ box₁ ((roster (H₁).sites scp final₁).get i)

variable (bankLayout : CellBanks.Layout) (bundleBits : ℕ) (shapes : Fin ((fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d) → BottomReports.BundleSort.Shape)
local notation3 (prettyPrint := false) "banks" => ({bankLayout with cells := cells} : CellBanks.Layout)
local notation3 (prettyPrint := false) "bankValid" => VPVNP.VerifierNetwork.Frame.initial (fun _ : Unit => Sum.inr true)
local notation3 (prettyPrint := false) "bankSource" => BottomReports.BundleSort.source cells bundleBits
  (BottomReports.BundleSort.geometryHeaders F₂ old₁ desc (BottomReports.BundleSort.bankConfig banks gap bankValid) shapes)
local notation3 (prettyPrint := false) "packetSize" => signedGridOutputCount ((H₁).edges+4*(R+1)*tiles) cells J₁ live₁
  control (Total (tpl₁).publicDepth (tpl₁).chunkDepth)
local notation3 (prettyPrint := false) "fullSize" => packetSize+(2^bundleBits+2^bundleBits)
local notation3 (prettyPrint := false) "fullEmit" => frozenPacketWithBundles (reserve := reserve) S G order position σ actual
  count cellNumber vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits controls hs hf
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
    (descriptors : Fin dir.entries → Fin dir.description → Bool)
    {cubeAxes symbols cap claimsDim : ℕ} (rawHeader : JointHeader.PositiveFields reserve cubeAxes symbols cap (R+1) claimsDim tally)
local notation "pinCount" => (pairedTableParameters (lenPred+1) candidate+2)*pinWidth
local notation3 (prettyPrint := false) "early" => reader.startupArenaWith (n:=n) (reg:=64) physical spare ell wireLayout.header
local notation3 (prettyPrint := false) "fresh" => (early).next+7*dir.candidates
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
local notation3 (prettyPrint := false) "site" => reader.startupSitesWith physical P data place fitSite dir bootStripe stripe
  bootBits geomBits descriptors wireLayout.header
local notation3 (prettyPrint := false) "linkWiring" => wiringWith physical P site pinCount ell n sortExp fitSite

open CellSparse.Packet.Source RoutingISA.CellPacket

include pw room hook in

/-- Read the selected original history's full cell descriptions on the very
memory returned by this pin and geometry run. Both physical marker ranges
and all original final-cell fields refer to this one reached RAM state. -/
theorem frozen_chosen_boot_cells
    (sizeFit : ∀ c, guessedSize finalN cells₁ c+siteSize finalN cells₁ c (fun v => (rawState v).program.size)
      +suppliedSize finalN cells₁ c < 2^packetWidth)
    (countRoom : ∀ c, guessedSize finalN cells₁ c+siteSize finalN cells₁ c (fun v => (rawState v).program.size)
      +suppliedSize finalN cells₁ c+gadgets*digits ≤ 2^packetWidth)
    (wide : 2^(tpl₁).recordDepth≤2^(packetWidth+k))
    (boxRoom : (∑ i, (boxes₁ i).length)<2^packetWidth)
    (rowRoom : (scp).rows.length+(final₁).rows.length<2^packetWidth)
    (capRoom : tagCap<2^packetWidth) (three : 3<2^packetWidth)
    (known : ∀ i t, t∈boxWords (boxes₁ i) → t<2^packetWidth)
    (reportRows : ∀ c, (reports₁ c).length<2^packetWidth)
    (vectors : ∀ c r, r∈reports₁ c → r.length<2^packetWidth)
    (limit : Fin cells → ℕ) (limitRoom : ∀ c, limit c<2^packetWidth)
    (bounds : ∀ c : Fin cells, ∀ r ∈ (FinalCell.directory (fun i => (cell₁ i).val) finalN (fun v => (cells₁ v).val)
      (s₁).rows.site edge₁ port₁ (fun v => (rawState v).program) c.val ((directory₁).reports c.castSucc)).records,
      RecordFields r (limit c))
    (bufferRoom : at₁+2^(tpl₁).publicDepth<2^packetWidth) (descRoom : 2^(tpl₁).chunkDepth≤2^packetWidth) (headerRoom : hdr<2^packetWidth)
    (gateFit : (geometryTable aug order₁ fit fullEmit x).size≤ceiling)
    (geometryDest : Allocation.dest fresh reserve ceiling fullSize packetWidth=dest)
    (lenFits : rawHeader.bits.length=wireLayout.header) (wire : HeaderExterior wireLayout rawHeader.bits)
    (u : Fin (R+1)) (pin : Fin pinCount → Bool)
    (regions : JointRoom dir (freeStartWith physical r 32 64 wordBits n) spare bootStripe stripe)
    (copiesFit : reader.packetBitCount≤r) (wfit : packetWidth≤wordBits)
    (endFits : Allocation.stop fresh reserve ceiling fullSize packetWidth wordBits<2^wordBits) (encoded : code₁=rawHeader.profile)
    (slot : Fin J₁ → ℕ) (points : ∀ j, (tpl₁).arguments args₁ field₁ (ptr₁ j)=slot j)
    (eb sc bu : Fin (cells+1) → ℕ) (bytes : Fin (cells+1) → List Bool) :
    let gen := SparseExterior.driver
    let mac := RoutingISA.CompactMachine.install gen n
      (TeamSiteEvents.macros («w»:=wordBits) (RoutingISA.CompactMachine.siteLibrary gen) (RoutingISA.CompactMachine.nativeClock n))
    let bank := (site).registers u
    let op := reader.siteOperandsWith physical P data place fitSite wireLayout.header u
    let pk := reader.packetAt (place u)
    let pub := (site).publicWords u
    let fs := (linkWiring).processorFields u pin wire.val op.layout.ibase op.layout.hbase op.layout.starbase
    let bc := (linkWiring).transferFrame u wireLayout.header op.broadcastBase
    let initial := RAMMemory.initialMemory fs.header.length (TeamTapeInputEmit.headerWord wordBits fs.header)
    let timeBound := jointBudget pk.bits.length wordBits+bc.readTicks+2+
      ((pinSetup.slots+17*op.layout.count+1)+GeometryAdviceRate.ticks ceiling reserve fullSize packetWidth wordBits)
    let arg := adviceOffsetWith physical r 32 64 wordBits n
    let ua := fun v : Fin (R+1) => (early).unitAddresses arg (reader.packetAt (place v))
    ∀ (B : BootedPinStart gen linkWiring (site).publicWords (site).registers ua pin wire.val u)
      (g : Fin B.start.guessWidth → Bool)
      (ret : Returns GeometryAdvice.reconstruct pub mac (B.pins g).val.2.1 (B.pins g).val.2.2),
    ∃ pf : Pins.ProcessorFields ((early).operands u arg pk).layout,
      let ram := readings ret.val.2.2
      BootResidence (F:=pf) early u arg pk bc op.advice pub mac rawHeader.bits initial bank g ret.val.2.2 ∧
      B.used+traceCost (B.pins g).val.1+traceCost ret.val.1≤timeBound ∧
      Published directory₁ (tpl₁).publicDepth (tpl₁).chunkDepth at₁ hdr ptr₁ ((tpl₁).arguments args₁ field₁) ram ∧
      ∃ hf : cells+1+(directory₁).words.length+(cells+1)≤2^(tpl₁).publicDepth,
      ∃ hdesc : cells+1+(Schema.coords ((directory₁).referenceRows ptr₁).length).length+(cells+1)≤2^(tpl₁).chunkDepth,
        let pl := atRanges (dest:=at₁) (H:=hdr) directory₁ ptr₁ hf hdesc ram slot body₁ eb sc bu bytes
        RoutingISA.TypedBatch.SourceShape pl directory₁ ∧
        (∀ c, CellMemory (pl c) ((pl c).publicBase+((RoutingISA.CellPacket.Supplement.prefixParts (pl c)).flatMap Part.publicBuffer).length)
          (descriptorBank at₁ (tpl₁).publicDepth+ram (descriptorBank at₁ (tpl₁).publicDepth+(2^(tpl₁).chunkDepth+(Markers.stop hdesc c).val))) ram) ∧
        ∀ c : Fin cells, (Terminal.placeAt pl c.val).privateWires=externalBase finalN (fun v => (cells₁ v).val) c.val
          (fun v => (rawState v).program.size) ∧
          (Terminal.placeAt pl c.val).reports=DiagonalTallyCellReports.countFields
            (FinalCell.countBase finalN (fun v => (cells₁ v).val) (fun v => (rawState v).program) c.val) gadgets digits ∧
          (Terminal.placeAt pl c.val).directory=FinalCell.directory (fun i => (cell₁ i).val) finalN (fun v => (cells₁ v).val)
            (s₁).rows.site edge₁ port₁ (fun v => (rawState v).program) c.val ((directory₁).reports c.castSucc) := by
  intro gen mac bank op pk pub fs bc initial timeBound arg ua B g ret
  obtain ⟨pf,paths,all⟩ := plan.frozen_chosen_packet G order position W tag sites edges ports table x wr hm seeds number
    widths ord fit actual count cellNumber vf cf hg short pw extend room hook q dir sitePos cellPos ownerFits arena stride gap
    desc gadgets digits controls hs hf keyFits sitesFit keysFit sw pad dest hdr bankLayout bundleBits shapes reader physical P
    data fitSite valuation entry totals old wireLayout ceiling bootStripe bootBits descriptors rawHeader sizeFit countRoom wide
    boxRoom rowRoom capRoom three known reportRows vectors limit limitRoom bounds bufferRoom descRoom headerRoom gateFit
    geometryDest lenFits wire u pin mac bank regions copiesFit wfit endFits encoded
  refine ⟨pf,?_⟩
  exact B.publishedCellFields directory₁ ptr₁ ((tpl₁).arguments args₁ field₁) slot body₁ eb sc bu bytes
    finalN (fun v => (cells₁ v).val) (fun v => (rawState v).program) paths points _ _
    (fun run => ⟨(all run).2.2.1,(all run).2.2.2.2⟩) g ret

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end
