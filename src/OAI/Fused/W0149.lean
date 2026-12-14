-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0135
import OAI.Fused.W0103
import OAI.Fused.W0126
import OAI.Fused.W0130
import OAI.Fused.W0134
import OAI.Fused.W0132
import OAI.Fused.W0112
import OAI.Fused.W0075
import OAI.Fused.W0079
import OAI.Fused.W0076
import OAI.Fused.W0038
import OAI.Fused.W0057
import OAI.Fused.W0106
import OAI.Fused.W0118
import OAI.Fused.W0090

-- SOURCE OAI.Computability.BorderVNP.DiagonalReceivedCoreSound
section
/-! # Soundness on every physically assigned row before the private call -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited CellMacro.Generator
open RoutingISA.Evaluator DiagonalTallyCellReports
open scoped Classical

variable {D C ns ne np n d blocks b h K s T dim digits word input : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (bottom : Fin C → List Bundle)
    (v : PinnedRaw (s:=s) N cell state owners slot)
    {id : TableEntry n b h K s → ℕ} {gen : Fragment IO} (A : UncheckedCandidate id gen input word T dim digits)
    (R : ReceivedRows A.layout C)
    (same : A.assigned = R.assigned N cell siteID edgeID portID state owners slot ports owner bottom v.1.val v.2)
    (stored : ∀ x, owner (siteID x)=(cell x).val)
    (schema : ∀ x, (state x).program.Schema) (locality : ∀ x, (state x).birth.Local)
    (relative : ∀ x, (state x).program.RelativeBoxes) (sign : ∀ x, (state x).program.SignFree)

include same stored schema locality relative sign in
/-- A nonzero product on arbitrary proposed report/tally fields forces every
original signed directory to have passed. Only the actual received-cell order
is required, and the hypothesis holds before the local reports have been
screened. Both endpoint padding tests come from the stored routed assignment. -/
theorem ReceivedRows.guarded_of_privateWeight (r : NativeReports A.assigned) (claim : Fin (T*dim*digits) → Bool)
    (weight : (A.joined r claim (A.candidate r claim).1).privateWeight (A.candidate r claim).2 ≠ 0) :
    GuardedCores N cell siteID edgeID portID state owners slot ports owner (R.countReports N cell state) v.1.val v.2 := by
  have rows : OriginalRows N cell siteID edgeID portID state owners slot ports owner (R.countReports N cell state)
      v.1.val v.2 A.assigned := by
    rw [same]
    exact OriginalRows.ofReceived R N cell siteID edgeID portID state owners slot ports owner bottom v.1.val v.2 sign
  exact OriginalRows.guarded_of_nonzero N cell siteID edgeID portID state owners slot ports owner
    (R.countReports N cell state) v.1.val v.2 A.assigned rows stored (fun x => (state x).size) schema
    (fun x => (state x).retention.locality (locality x)) relative
    (A.joined r claim (A.candidate r claim).1) (A.candidate r claim).2 r (A.image r claim)
    ((routedPins_iff N cell edgeID state owners slot v.1.val v.2).mp v.1.property) weight

section

variable {N} {teamsPred : ℕ} (B : CoreDirectory N n d blocks b h K teamsPred)
    (pin : Ports bits) (reportedOwner : Fin B.siteRows → ℕ) (originalBundles : Fin B.cells → List Bundle)
    (physical : ∀ x, reportedOwner (B.siteID x) = (B.cell x).val)
    (legal : ∀ x, (B.programs x).birth.Local ∧ (B.programs x).program.Schema ∧
      (B.programs x).program.RelativeBoxes ∧ (B.programs x).program.SignFree)

include physical in
/-- The normalized source guard and the received guard have identical
acceptance on every proposed private bank, before checking its report. -/
theorem CoreDirectory.guard_iff_received (v : B.Route s × B.Bank) (reports : Fin B.cells → List (List ℕ)) :
    B.Guard pin v ↔ GuardedCores N B.cell B.siteID B.edgeID B.portID B.programs B.owners B.slot
      pin reportedOwner reports v.1.val v.2 :=
  guardedCores_congr_occupied N B.cell B.siteID B.edgeID B.portID B.programs B.owners B.slot pin
    B.owner reportedOwner (fun x => (B.owner_site x).trans (physical x).symm)
    (fun _ => []) reports v.1.val v.2

include physical legal in
/-- A native nonzero product on the physically received rows forces the
fixed source guard, even if an empty published owner row was malformed or
the visiting team's count-field addresses depended on its chosen schedule. -/
theorem CoreDirectory.receivedSound (v : B.Route s × B.Bank)
    (A : UncheckedCandidate id gen input word (teamsPred+1) dim digits)
    (R : ReceivedRows A.layout B.cells)
    (same : A.assigned = R.assigned N B.cell B.siteID B.edgeID B.portID B.programs B.owners B.slot
      pin reportedOwner originalBundles v.1.val v.2)
    (r : NativeReports A.assigned) (claim : Fin ((teamsPred+1)*dim*digits) → Bool)
    (weight : (A.joined r claim (A.candidate r claim).1).privateWeight (A.candidate r claim).2 ≠ 0) : B.Guard pin v := by
  have actual := R.guarded_of_privateWeight N B.cell B.siteID B.edgeID B.portID B.programs B.owners B.slot pin
    reportedOwner originalBundles v A same physical (fun x => (legal x).2.1) (fun x => (legal x).1)
    (fun x => (legal x).2.2.1) (fun x => (legal x).2.2.2) r claim weight
  exact (B.guard_iff_received pin reportedOwner physical v (R.countReports N B.cell B.programs)).mpr actual

end

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReceivedCoreTerminal
section
/-! # The published cell directory and the source used by the signed path decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing Packing.Inherited CellSparse DiagonalTallyCellReports RoutingISA
open CellPacketGeometry CellPacketGeometry.SiteWords CellPacketGeometry.History CellSparse.Packet
open RoutingISA.CompactMachine SparseExterior

variable {D n d blocks b h K teams slots : ℕ} {P Orig : Type} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} (B : CoreDirectory N n d blocks b h K teams)
    (geometry : SiteWords.Directory (Fin slots) Orig (B.cells+1)) (fs : Orig → List Factor)
    (header : ℕ) (places : Fin (B.cells+1) → CellPacket.Placed Orig)
    (shape : TypedBatch.SourceShape places geometry) (parsedOwner publishedOwner : Fin B.siteRows → ℕ)
    (occupied : ∀ v, parsedOwner (B.siteID v)=publishedOwner (B.siteID v))
    (layout : ReportLayout) (c : Fin B.cells)

local notation3 (prettyPrint := false) "sites" => fun v => (B.programs v).program
local notation3 (prettyPrint := false) "home" => fun v => (B.cell v).val
local notation3 (prettyPrint := false) "counts" => countFields (FinalCell.countBase N home sites c.val) layout.gadgets layout.countWidth

include shape occupied
/-- Private wiring and the whole sorted sparse directory of a genuine cell of
the returned placement. The floor between the used cells and the spare row is
the same one used by the native ownership scan. -/
theorem CoreDirectory.placedAtReceivedCell
    (body : (places c.castSucc).factors = fs)
    (wires : geometry.privateWires c.castSucc = FinalCell.privateBits N home sites c.val)
    (reported : geometry.reports c.castSucc = counts)
    (published : ((geometry.placed c.castSucc header (fun _ => 0) fs 0 0 0 0 0 []).directory) =
      FinalCell.directory publishedOwner N home B.siteID B.edgeID B.portID sites c.val (geometry.reports c.castSucc))
    : (places c.castSucc).directory = FinalCell.directory parsedOwner N home B.siteID B.edgeID B.portID sites c.val counts ∧
      (places c.castSucc).privateWires=FinalCell.privateBits N home sites c.val := by
  let placed := places c.castSucc
  have emitted : placed.directory=(geometry.placed c.castSucc header (fun _ => 0) fs 0 0 0 0 0 []).directory := by
    change CellSparse.Directory.mk (placed.boxes.map (Source.factors placed.factors)) placed.rows placed.reports =
      CellSparse.Directory.mk ((geometry.cellBoxes c.castSucc).map (Source.factors fs)) (geometry.cellRecords c.castSucc)
        (geometry.reports c.castSucc)
    simp only [placed,shape.boxes,shape.records,shape.reports,body]
  have merged := emitted.trans published
  rw [reported] at merged
  have owners := FinalCell.directory_congr_occupied N home B.siteID B.edgeID B.portID sites
    parsedOwner publishedOwner occupied c.val counts
  exact ⟨merged.trans owners.symm,(shape.privateWires c.castSucc).trans wires⟩

/-- Read a real cell of the published terminal (before the spare row) on its
native allocation. Only occupied site ordinals affect the directory; guessed
subtotal and use bits can be arbitrary. -/
theorem CoreDirectory.logicalReceivedCell
    (body : (places c.castSucc).factors = fs)
    (wires : geometry.privateWires c.castSucc = FinalCell.privateBits N home sites c.val)
    (reported : geometry.reports c.castSucc = counts)
    (published : ((geometry.placed c.castSucc header (fun _ => 0) fs 0 0 0 0 0 []).directory) =
      FinalCell.directory publishedOwner N home B.siteID B.edgeID B.portID sites c.val (geometry.reports c.castSucc))
    (report : ReportCell layout) (cursor : LocalReportCursor) (field : Field) (supply : List Bool)
    (bytes : field.values=supply++report.bits) :
    logicalCell (places c.castSucc) (bindingRows report.bundles cursor) field =
      FinalCell.withWiring (FinalCell.cellInput N home B.siteID B.edgeID B.portID parsedOwner sites c.val
        layout.gadgets layout.countWidth (supply++report.bits)) (bindingRows report.bundles cursor) := by
  obtain ⟨live,pw⟩ := B.placedAtReceivedCell geometry fs header places shape parsedOwner publishedOwner occupied layout c
    body wires reported published
  change CellInput.mk (BottomReports.appendRows (places c.castSucc).directory _) (places c.castSucc).privateWires field.values = _
  rw [live,pw,bytes]
  rfl

end Cube.Physical.NativeAssignments

namespace Cube.Physical.NativeAssignments

open Crossing Packing Packing.Inherited CellSparse DiagonalTallyCellReports RoutingISA
open CellPacketGeometry CellPacketGeometry.SiteWords CellPacketGeometry.History CellPacketGeometry.History.Native
open CellSparse.Packet CellSparse.Packet.Source RoutingISA.CellPacket

variable {D n d blocks b h K teams slots : ℕ} {P Orig E : Type} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} (B : CoreDirectory N n d blocks b h K teams)

/-- A true native geometry publication yields one common pair of marker tables
for all owned cells. For every genuine cell the directory and width agree with
the signed core used by the path decoder, on this same reached memory. -/
theorem CoreDirectory.nativePublishedRows
    (geometry : SiteWords.Directory (Fin slots) Orig (B.cells+1)) {p chunk dest header : ℕ}
    (ptr : Orig → E) (args : E → ℕ) (ram : ℕ → ℕ) (publication : Published geometry p chunk dest header ptr args ram)
    (slot : Orig → ℕ) (fs : Orig → List Factor) (ext scratch burst : Fin (B.cells+1) → ℕ)
    (bytes : Fin (B.cells+1) → List Bool) (address : ∀ i, args (ptr i)=slot i)
    (parsedOwner publishedOwner : Fin B.siteRows → ℕ)
    (occupied : ∀ v, parsedOwner (B.siteID v)=publishedOwner (B.siteID v))
    (layout : ReportLayout)
    (returned : ∀ c : Fin B.cells,
      (geometry.privateWires c.castSucc=FinalCell.privateBits N (fun v => (B.cell v).val) (fun v => (B.programs v).program) c.val ∧
        geometry.reports c.castSucc=countFields (FinalCell.countBase N (fun v => (B.cell v).val)
          (fun v => (B.programs v).program) c.val) layout.gadgets layout.countWidth) ∧
      ∀ addr pb db eb sc bu bs, (geometry.placed c.castSucc header addr fs pb db eb sc bu bs).directory =
        FinalCell.directory publishedOwner N (fun v => (B.cell v).val) B.siteID B.edgeID B.portID
          (fun v => (B.programs v).program) c.val (geometry.reports c.castSucc)) :
    ∃ hf : B.cells+1+geometry.words.length+(B.cells+1)≤2^p,
    ∃ hs : B.cells+1+(Schema.coords (geometry.referenceRows ptr).length).length+(B.cells+1)≤2^chunk,
      let places := atRanges (dest := dest) (H := header) geometry ptr hf hs ram slot fs ext scratch burst bytes
      (∀ c, CellMemory (places c) ((places c).publicBase+((Supplement.prefixParts (places c)).flatMap Part.publicBuffer).length)
        (descriptorBank dest p+ram (descriptorBank dest p+(2^chunk+(Markers.stop hs c).val))) ram) ∧
      ∀ c : Fin B.cells,
        (places c.castSucc).directory = FinalCell.directory parsedOwner N (fun v => (B.cell v).val) B.siteID B.edgeID B.portID
          (fun v => (B.programs v).program) c.val (countFields
            (FinalCell.countBase N (fun v => (B.cell v).val) (fun v => (B.programs v).program) c.val) layout.gadgets layout.countWidth) ∧
        (places c.castSucc).privateWires = FinalCell.privateBits N (fun v => (B.cell v).val) (fun v => (B.programs v).program) c.val := by
  obtain ⟨hf,hs,shape,mem⟩ := publication.places geometry ptr ram slot fs ext scratch burst bytes address
  refine ⟨hf,hs,mem,fun c => ?_⟩
  exact B.placedAtReceivedCell geometry fs header _ shape parsedOwner publishedOwner occupied layout c rfl
    (returned c).1.1 (returned c).1.2 ((returned c).2 (fun _ => 0) 0 0 0 0 0 [])

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPublishedCallPlacement
section
/-! # Actual sparse placement at every selected global ordinal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing Packing.Inherited CellSparse DiagonalTallyCellReports RoutingISA
open CellPacketGeometry CellPacketGeometry.SiteWords CellPacketGeometry.History CellPacketGeometry.History.Native
open CellSparse.Packet CellSparse.Packet.Source RoutingISA.CellPacket

variable {D n d blocks b h K teams slots : ℕ} {P Orig E : Type} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} (B : CoreDirectory N n d blocks b h K teams)

/-- Read the returned directory at exactly the total global lookup used by the
sparse producer. The published start and stop markers supplied by the native
geometry are the addresses of the same placed packet. -/
theorem CoreDirectory.nativeCallPlacement
    (geometry : SiteWords.Directory (Fin slots) Orig (B.cells+1)) {p chunk dest header : ℕ}
    (ptr : Orig → E) (args : E → ℕ) (ram : ℕ → ℕ) (publication : Published geometry p chunk dest header ptr args ram)
    (slot : Orig → ℕ) (fs : Orig → List Factor) (ext scratch burst : Fin (B.cells+1) → ℕ)
    (bytes : Fin (B.cells+1) → List Bool) (address : ∀ i, args (ptr i)=slot i)
    (parsedOwner publishedOwner : Fin B.siteRows → ℕ)
    (occupied : ∀ v, parsedOwner (B.siteID v)=publishedOwner (B.siteID v))
    (layout : ReportLayout)
    (returned : ∀ c : Fin B.cells,
      (geometry.privateWires c.castSucc=FinalCell.privateBits N (fun v => (B.cell v).val) (fun v => (B.programs v).program) c.val ∧
        geometry.reports c.castSucc=countFields (FinalCell.countBase N (fun v => (B.cell v).val)
          (fun v => (B.programs v).program) c.val) layout.gadgets layout.countWidth) ∧
      ∀ addr pb db eb sc bu bs, (geometry.placed c.castSucc header addr fs pb db eb sc bu bs).directory =
        FinalCell.directory publishedOwner N (fun v => (B.cell v).val) B.siteID B.edgeID B.portID
          (fun v => (B.programs v).program) c.val (geometry.reports c.castSucc))
    (hf : B.cells+1+geometry.words.length+(B.cells+1)≤2^p)
    (hs : B.cells+1+(Schema.coords (geometry.referenceRows ptr).length).length+(B.cells+1)≤2^chunk)
    (c : Fin B.cells) :
    let rows := atRanges (dest:=dest) (H:=header) geometry ptr hf hs ram slot fs ext scratch burst bytes
    let pl := Terminal.placeAt rows c.val
    CellMemory pl (pl.publicBase+((Supplement.prefixParts pl).flatMap Part.publicBuffer).length)
        (descriptorBank dest p+ram (descriptorBank dest p+(2^chunk+(Markers.stop hs c.castSucc).val))) ram ∧
    pl.directory=FinalCell.directory parsedOwner N (fun v => (B.cell v).val) B.siteID B.edgeID B.portID
      (fun v => (B.programs v).program) c.val (countFields
        (FinalCell.countBase N (fun v => (B.cell v).val) (fun v => (B.programs v).program) c.val)
        layout.gadgets layout.countWidth) ∧
    pl.privateWires=FinalCell.privateBits N (fun v => (B.cell v).val) (fun v => (B.programs v).program) c.val := by
  intro rows pl
  obtain ⟨_,_,read,shape⟩ := B.nativePublishedRows geometry ptr args ram publication slot fs ext scratch burst bytes
    address parsedOwner publishedOwner occupied layout returned
  have same : pl = rows c.castSucc := congrArg rows (Fin.ext (Nat.min_eq_left c.isLt.le))
  rw [same]
  exact ⟨read _,shape c⟩

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedReceivedScale
section
/-! # Joint size of signed reports, compact compiler operands and actual sewn rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover BorderVNP.Epoch Packing Packing.DeckGrid Packing.Inherited Packing.PhysicalEpochs TeamScales Filter
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- The scalar cap for the full signed directory, after adding its actual
zero and equality intervals to the complete named history. -/
def signedMarkedLimit (copies initialCap coefficient mass : ℕ) :=
  max (max 2 (max copies initialCap)) (max (coefficient*(mass+1)) (max 1 (15*mass)))

/-- The joint source range used by the physically prepared report array. -/
structure SignedReceivedScale (M ext w gadgets mass low Z digitBound : ℕ) : Prop where
  program : 1042*mass ≤ M
  publicWord : 0 < w
  wordFit : w ≤ M
  digitFit : M < 2^w
  gadgetsFit : gadgets ≤ M+1
  space : 3*M+gadgets*w ≤ ext
  digits : w ≤ digitBound
  marked : 3*M+Z ≤ 4*(M+ext+1)^3
  relative : low ≤ 4*(M+ext+1)^3

set_option maxHeartbeats 1000000 in
/-- The physical word width, private checker, actual tilted grid and shared
subtotal layout work at one length threshold before any chart or wire assignment. -/
theorem JointSchedule.eventually_signed_received_scale (b : JointSchedule s (E+1) deg Q A B j)
    (header gadgets : ℕ) (large : E+2 ≤ deg) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let axes := Fintype.card (Cube D)
      let K₀ := seedBoxCapacity n r axes d (Fintype.card (Direction axes))
      let copies := TeamScales.width n s.α
      let mass := S.publicProgramFactor^epochs s.τ n*initialMass (D:=D) n r d copies header
      let C₀ := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
      SignedReceivedScale (TeamScales.width n (1/5)) (TeamScales.width n (1/4)) (b.physical.word n) gadgets
        mass (max (tableLimit e) (max 8 K₀)) (signedMarkedLimit copies K₀ C₀ mass) ((logWidth r n+1)^(E+2)) := by
  let C₀ := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
  let g := max gadgets (max 8 (tableLimit e))
  filter_upwards [b.eventually_signed_program_mass header 1042,b.eventually_signed_report_room g C₀ large] with n charge room
  intro r d axes K₀ copies mass C
  let M := TeamScales.width n (1/5)
  let ext := TeamScales.width n (1/4)
  let w := b.physical.word n
  have hm : mass≤M := (Nat.le_mul_of_pos_left _ (by decide : 0<1042)).trans charge
  have positive : 0 < S.publicProgramFactor := by
    unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor Epoch.Round.epochRecordFactor
    positivity
  have init : initialMass (D:=D) n r d copies header ≤ mass := Nat.le_mul_of_pos_left _ (Nat.pow_pos positive)
  have seed := SeedPlan.seedScalar_le_mass (D:=D) (n:=n) (r:=r) (d:=d) (copies:=copies) (headerFactor:=header)
  change max 2 (max copies (max K₀ (2*copies*K₀))) ≤ _ at seed
  have src : max 2 (max copies K₀) ≤ M :=
    (max_le_max_left _ (max_le_max_left _ (le_max_left ..))).trans (seed.trans (init.trans hm))
  obtain ⟨hw,word,digit,fit,space,digits,marked⟩ := room
  have gadgetsFit : gadgets≤g := le_max_left ..
  have columns : max 8 (tableLimit e) ≤ g := le_max_right ..
  refine ⟨charge,hw,word,digit,gadgetsFit.trans fit,?_,digits,?_,?_⟩
  · exact (Nat.add_le_add_left (Nat.mul_le_mul_right w gadgetsFit) _).trans space
  · exact marked mass (max 2 (max copies K₀)) (signedMarkedLimit copies K₀ C mass) hm src le_rfl
  · change max (tableLimit e) (max 8 K₀) ≤ 4*(M+ext+1)^3
    have basis : M+1 ≤ 4*(M+ext+1)^3 := by nlinarith [Nat.zero_le (M^2*ext),Nat.zero_le (M*ext^2)]
    omega

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalGridReportRoom
section
/-! # Length bounds for every marked report on the chosen signed grid -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace Diagonal

open Filter Crossing Branch TeamScales PackedHistoryCircuit.Normalized
open scoped Classical

universe u

section
variable {F : Type*} [Field F] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {a extra E d Q A B j : ℕ} {s : EpochScales S a extra}

/-- One cutoff fits all numbered grammar marks and all their binary places.
It depends only on the chosen schedule, before the chart, its reader or a route
has been selected. -/
theorem JointSchedule.eventually_gridMarkWidths (b : JointSchedule.{u} s (E+1) d Q A B j) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let w := b.physical.word n
      pairedTableParameters n (stretch b.σ n) ≤ 2^w ∧ 1 ≤ r ∧ logWidth r n ≤ w := by
  filter_upwards [b.eventually_lengths 0,b.eventually_word_capacity 288 7,eventually_ge_atTop 1] with n lengths words hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let r := stretch b.ρ (k+1)
  let size := stretch b.σ (k+1)
  let h := pairedTableParameters (k+1) size
  have hr : 1 ≤ r := stretch_one ..
  have sizeLe : size ≤ r := by
    have power := Nat.le_self_pow (by decide : (24:ℕ) ≠ 0) (k+1+size+2)
    exact (show size ≤ k+1+size+2 by omega).trans (power.trans lengths.replication)
  have degree := assigned_degree_polynomial 1 r k size hr (by omega)
    (sizeLe.trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos k)).trans (Nat.le_succ _)))
  have bits : 0 < 2^Nat.clog 2 (r*(2*k+1)+1)-1 := by
    have cap := Nat.le_pow_clog (by decide : 1 < 2) (r*(2*k+1)+1)
    have pos : 0 < r*(2*k+1) := Nat.mul_pos hr (Nat.succ_pos (2*k))
    omega
  have capped : h ≤ batchDegree 1 h r k := by
    simpa only [batchDegree,one_mul] using Nat.le_mul_of_pos_right h bits
  exact ⟨(capped.trans (degree.trans_lt words.2.2.1).le),hr,words.1⟩

end

open Cover Epoch Packing Packing.DeckGrid Packing.Inherited
open PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E d Q A B j : ℕ}
    (cube : FixedCube K) {scales : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{0} scales (E+1) d Q A B j) (header n : ℕ)

/-- Space and digit widths of the actual receipt directory on the selected
batch, with its original deck depth, copies and chronological compiler mass. -/
abbrev GridReportScaleAt : Prop :=
  let r := stretch b.ρ n
  let depth := CoverScale.initialDepth (Epoch.Cube D) r n-1
  let axes := Fintype.card (Epoch.Cube D)
  let capacity := seedBoxCapacity n r axes depth (Fintype.card (Direction axes))
  let copies := TeamScales.width n scales.α
  let mass := S.publicProgramFactor^epochs scales.τ n*initialMass (D:=D) n r depth copies header
  let coefficient := (birthWordCoefficient G+8)*(BankCharges.bound G+1)*(S.populationFactor+2)
  let gadgets := Fintype.card (G.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
  SignedReceivedScale (TeamScales.width n (1/5)) (TeamScales.width n (1/4)) (b.physical.word n) gadgets mass
    (max (tableLimit G) (max 8 capacity)) (signedMarkedLimit copies capacity coefficient mass)
    ((logWidth r n+1)^(E+2))

/-- On the same scheduled lengths, the enlarged phase degree bounds the true
received reports before any reader, table, route or assignment is chosen. -/
theorem JointSchedule.eventually_gridReportScale :
    ∀ᶠ n : ℕ in atTop, E+2 ≤ d → GridReportScaleAt cube b header n := by
  by_cases h : E+2 ≤ d
  · filter_upwards [b.eventually_signed_received_scale header
      (Fintype.card (G.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)) h] with n fits
    exact fun _ => fits
  · exact Filter.Eventually.of_forall (fun _ good => (h good).elim)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReceivedReportUseReadback
section
/-! # The checked source bundles on the actual all-team report tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open DiagonalTallyCellReports Packing.BottomReports Packing.BundleDirectory CellSparse
open private tapeCells_get from OAI.Fused.W0076

variable {T C n w : ℕ} {l : ReportLayout} (R : ReceivedRows (fun _ : Fin T => l) C)
    (tape : Fin T → ℕ → Bool) (start : Fin T → ℕ)

/-- The count and use stream at a published global ordinal begins after every
earlier cell of its team. The same formula applies to each proposed report tape. -/
theorem reportedWithTape_at (t : Fin T) (i : Fin (R.cells t).length) :
    R.reportedWithTape tape start (R.order ⟨t,i⟩) =
      ((R.cells t).get i).withTape (tape t) (start t+(((R.cells t).take i.val).map ReportCell.tailWidth).sum) := by
  let get (j : (t : Fin T) × Fin (R.cells t).length) := (tapeCells (tape j.1) (start j.1) (R.cells j.1)).get
    (Fin.cast (tapeCells_length ..).symm j.2)
  exact (congrArg get (R.order.symm_apply_apply ⟨t,i⟩)).trans (tapeCells_get (tape t) (start t) (R.cells t) i)

variable (assigned : ((t : Fin T) × Fin (R.cells t).length) → AssignedCell l)
    (same : ∀ j,(assigned j).report=(R.cells j.1).get j.2)
    (passes : ∀ j,(assigned j).Passing w n)
    (returns : ∀ j, ∃ ret, (assigned j).Returns w n (R.reportedWithTape tape start (R.order j)) ret)
    {J : ℕ} (host : Fin J → Fin C) (bundles : Fin J → Bundle) (body : Fin J → List Factor)
    (before : Fin J → ℕ → Bool)
    (placed : ∀ j, (assigned j).bundles=(sourceRows host (R.order j).val).map bundles)
    (published : ∀ j,(assigned j).report.bundles=(sourceRows host (R.order j).val).map fun t =>
        physicalBundle (bundles t).header (body t) (bundles t).factors (before t))

/-- The source's chosen private bank is the one of its actual final host. -/
def reportSourceBank (j : Fin J) : ℕ → Bool :=
  lookup (assigned (R.order.symm (host j))).pre

include same passes returns placed published in
/-- Every returned native report lists exactly the source bundles of its
global cell, in their stable order and with flags read from the actual private
assignments. In particular the result is independent of the initial placeholder
values in the immutable source directory. -/
theorem reportedWithTape_bundles (c : Fin C) :
    (R.reportedWithTape tape start c).bundles = (sourceRows host c.val).map fun t =>
      physicalBundle (bundles t).header (body t) (bundles t).factors (R.reportSourceBank assigned host t) := by
  obtain ⟨j,rfl⟩ := R.order.surjective c
  let offset := start j.1+(((R.cells j.1).take j.2.val).map ReportCell.tailWidth).sum
  have row : R.reportedWithTape tape start (R.order j)=(assigned j).report.withTape (tape j.1) offset := by
    rw [same]
    exact R.reportedWithTape_at tape start j.1 j.2
  obtain ⟨ret,run⟩ := returns j
  rw [row] at run ⊢
  have phys := (assigned j).returned_bundles (passes j) (sourceRows host (R.order j).val)
    bundles body before (placed j) (published j) (tape j.1) offset ret run
  refine phys.trans (List.map_congr_left fun t ht => ?_)
  have owner : host t=R.order j := Fin.ext (mem_sourceRows.mp ht)
  simp only [reportSourceBank,owner,Equiv.symm_apply_apply]

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReceivedReportGuard
section
/-! # The initial source guard and bit extent of an actual received cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited CellSparse DiagonalTallyCellReports
open scoped Classical

variable {D n d blocks b h K R symbols w order : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
  {N : Network D P bits} (B : CoreDirectory N n d blocks b h K R) {chart : Fin (R+1) → ReportLayout}
  (rc : ReceivedRows chart B.cells) {l : ReportLayout} (rows : ReceivedRows (fun _ : Fin (R+1) => l) B.cells)
  (pin : Ports bits) (bundles : Fin B.cells → List Bundle)
  (v : B.Route symbols × B.Bank)

local notation3 (prettyPrint := false) "assigned" => rc.assignedAt N B.cell B.siteID B.edgeID B.portID B.programs
  B.owners B.slot pin B.owner bundles v.1.val v.2

/-- Every passing received cell satisfies its original guard on the actual private
bank. Together with both routed endpoint checks this gives the source guard. -/
theorem CoreDirectory.guard_of_received_passing
    (pass : ∀ j : (t : Fin (R+1)) × Fin (rc.cells t).length, (assigned j.1 j.2).Passing w order) :
    B.Guard pin v := by
  apply (B.guard_iff_received pin B.owner B.owner_site v (rc.countReports N B.cell B.programs)).mpr
  refine ⟨(routedPins_iff N B.cell B.edgeID B.programs B.owners B.slot v.1.val v.2).mp v.1.property,?_⟩
  intro c
  obtain ⟨j,rfl⟩ := rc.order.surjective c
  obtain ⟨t,i⟩ := j
  refine ⟨(assigned t i).observations,?_⟩
  have observed := (pass ⟨t,i⟩).seen []
  simp only [List.append_nil] at observed
  rw [rc.assignedAt_directory,rc.assignedAt_pre] at observed
  exact observed

/-- The private and supplied widths stored in the published row account for the
entire pre-report bit vector, including the immutable staging words. -/
theorem CoreDirectory.received_extent (t : Fin (R+1)) (i : Fin (rc.cells t).length)
    (widths : let c := (rc.order ⟨t,i⟩).val
      let row := (rc.cells t).get i
      row.supplied = suppliedSize N (fun x => (B.cell x).val) c ∧
        row.privateWires = guessedSize N (fun x => (B.cell x).val) c +
          siteSize N (fun x => (B.cell x).val) c (placedSize N B.programs)) :
    ((rc.cells t).get i).privateWires+((rc.cells t).get i).supplied =
      (assigned t i).privateWires+(assigned t i).boundary.length := by
  rw [widths.1,widths.2]
  simp only [ReceivedRows.assignedAt, FinalCell.assignedReport, FinalCell.privateBits, List.length_ofFn]

open Site.Programs Diagonal.CellEntries

/-- On the passing received rows, the native staged bank itself supplies
the complete path guards for the given model of its site programs. -/
theorem CoreDirectory.corePassed_of_received {J Param Gadget : Type} (host : J ↪ N.Site) (slabs : J → Slab)
    (mult : J → ℕ) (widths : ∀ j, (B.programs (host j)).birth.work = mult j*(slabs j).stride)
    (number : Gadget ↪ ℕ) (tags : BottomChoices slabs mult → N.Tables (Entry Param Gadget))
    (model : ∀ z, TagModels N B.edgeID B.portID B.programs (tags z) number
      (carryPred host (birthPredicate slabs mult z)))
    (birthLocal : ∀ x, (B.programs x).birth.Local) (schema : ∀ x, (B.programs x).program.Schema)
    (relative : ∀ x, (B.programs x).program.RelativeBoxes)
    (pass : ∀ j : (t : Fin (R+1)) × Fin (rc.cells t).length, (assigned j.1 j.2).Passing w order) :
    CorePassed N B.cell B.siteID B.edgeID B.portID B.programs host slabs mult widths
      B.owners B.slot pin number tags model v.1.val v.2 := by
  exact (guardedCores_iff N B.cell B.siteID B.edgeID B.portID B.programs host slabs mult widths B.owners
    B.slot pin number tags model B.owner (fun _ => []) B.owner_site birthLocal schema relative v.1.val v.2).mp
    (B.guard_of_received_passing rc pin bundles v pass)

section CommonChart

local notation3 (prettyPrint := false) "sourceAt" => rows.assignedAt N B.cell B.siteID B.edgeID B.portID B.programs
  B.owners B.slot pin B.owner bundles v.1.val v.2
local notation3 (prettyPrint := false) "originalSize" => placedSize N B.programs
local notation3 (prettyPrint := false) "originalBank" c => bank N B.cell c originalSize
  (privateWires N B.cell originalSize c (v.2 c)) (privateStaging N B.cell originalSize c (v.2 c))
  (pathSupply N B.cell B.edgeID B.portID B.owners B.slot pin v.1.val c)

/-- Loading the report tape preserves every private and supplied bit extent
at the exact global numeral of its published team-local row. -/
theorem CoreDirectory.returnedBank_extent
    (tape : Fin (R+1) → ℕ → Bool) (start : Fin (R+1) → ℕ)
    (extent : ∀ j : (t : Fin (R+1)) × Fin (rows.cells t).length,
      ((rows.cells j.1).get j.2).privateWires+((rows.cells j.1).get j.2).supplied =
        (sourceAt j.1 j.2).privateWires+(sourceAt j.1 j.2).boundary.length) (c : Fin B.cells) :
    (originalBank c).length = (rows.reportedWithTape tape start c).privateWires +
      (rows.reportedWithTape tape start c).supplied := by
  obtain ⟨⟨t,i⟩,rfl⟩ := rows.order.surjective c
  have pre := rows.assignedAt_pre N B.cell B.siteID B.edgeID B.portID B.programs B.owners B.slot
    pin B.owner bundles v.1.val v.2 t i
  rw [←pre, rows.reportedWithTape_at]
  have len : (sourceAt t i).pre.length=(sourceAt t i).privateWires+(sourceAt t i).boundary.length := by
    simp only [AssignedCell.pre,List.length_append,List.length_ofFn]
  exact len.trans (extent ⟨t,i⟩).symm

end CommonChart

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalWiredReturnedReportRows
section
/-! # The checked retained source bundles of the prewired named verifier -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes BottomReports Cover TeamContraction GridPlacement
open Diagonal.CellEntries Diagonal.ExternalSew DiagonalTallyCellReports Inherited
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open BorderVNP.Cube.Physical.NativeAssignments
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {N leaves : ℕ} (origin : Fin N ≃ Fin leaves × (Fin q → Deck (depth+2)))
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin s) (edges : (W.routedFine position).Edge ↪ Fin m)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa)
    {copies : ℕ} (slot base : Fin N → ℕ)

attribute [local instance] reportDeckEq
variable {l : ReportLayout} {C T w n₀ : ℕ} (rows : ReceivedRows (fun _ : Fin T => l) C)
    (tape : Fin T → ℕ → Bool) (start : Fin T → ℕ)
    (assigned : ((t : Fin T) × Fin (rows.cells t).length) → AssignedCell l)
    (same : ∀ j,(assigned j).report=(rows.cells j.1).get j.2) (passes : ∀ j,(assigned j).Passing w n₀)
    (returns : ∀ j, ∃ ret,(assigned j).Returns w n₀ (rows.reportedWithTape tape start (rows.order j)) ret)
    (home : Fin N → Fin C) (prior : Fin N → ℕ → Bool)
local notation3 (prettyPrint := false) "cores" => fun i => W.seedCoreBundle position code sites edges ports
  (origin i).2 (slot i) (base i) copies
local notation3 (prettyPrint := false) "payloads" => fun i => W.seedStored position code sites edges ports channels groups (origin i).2

include same passes returns in
/-- For any returned report tape, the complete chronological source list
used by the numbered operand theorem is the actual retained bundle array
read on those same private bits. It carries the original stable source ordinals. -/
theorem returned_seed_rows
    (inventory : ∀ j,(assigned j).bundles=(BundleDirectory.sourceRows home (rows.order j).val).map cores)
    (stored : ∀ j,(assigned j).report.bundles=(BundleDirectory.sourceRows home (rows.order j).val).map
      (W.retainedBundle (copies := copies) position origin code sites edges ports channels groups slot base prior))
    (c : Fin C) :
    (rows.reportedWithTape tape start c).bundles=(BundleDirectory.sourceRows home c.val).map
      (W.retainedBundle (copies := copies) position origin code sites edges ports channels groups slot base
        (rows.reportSourceBank assigned home)) :=
  rows.reportedWithTape_bundles tape start assigned same passes returns home cores payloads prior inventory stored c

end Packing.DeckGrid.WiredWitness

namespace Cube.Physical.NativeAssignments.ReceivedRows

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited CellSparse DiagonalTallyCellReports
open scoped Classical
variable {D C ns ne np n d blocks b h K s T : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} {l : ReportLayout} (R : ReceivedRows (fun _ : Fin T => l) C)
    (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (bottom : Fin C → List Bundle)
    (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)

local notation3 (prettyPrint := false) "key" => (fun v => (cell v).val)
local notation3 (prettyPrint := false) "progs" => (fun v => (state v).program)
local notation3 (prettyPrint := false) "size" => placedSize N state
local notation3 (prettyPrint := false) "guessed" c => privateWires N cell size c (raw c)
local notation3 (prettyPrint := false) "staged" c => privateStaging N cell size c (raw c)
local notation3 (prettyPrint := false) "supplied" c => pathSupply N cell edgeID portID owners slot ports q c
local notation3 (prettyPrint := false) "originalBank" c => bank N cell c size (guessed c) (staged c) (supplied c)


/-- The bank in which the reported seed uses are looked up is exactly the
received private staging, wire, and supplied endpoint vector of the seed's
current host cell on this same complete routed assignment. -/
theorem sourceBank_assignedAt {J : ℕ} (home : Fin J → Fin C) (j : Fin J) :
    R.reportSourceBank (fun i => R.assignedAt N cell siteID edgeID portID state owners slot ports owner bottom q raw i.1 i.2) home j =
      lookup (originalBank (home j)) := by
  let i := R.order.symm (home j)
  have read := R.assignedAt_pre N cell siteID edgeID portID state owners slot ports owner bottom q raw i.1 i.2
  have hc : R.order i=home j := R.order.apply_symm_apply _
  refine congrArg lookup (read.trans ?_)
  exact congrArg (fun c => originalBank c) hc

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReceivedCanonicalGuard
section
/-! # The returning owned cell's full augmented guard on its global row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open DiagonalTallyCellReports Packing.BottomReports CellSparse
open scoped Classical

variable {T C w n : ℕ} {l : ReportLayout} (R : ReceivedRows (fun _ : Fin T => l) C)
    (tape : Fin T → ℕ → Bool) (start : Fin T → ℕ)
    (assigned : ((t : Fin T) × Fin (R.cells t).length) → AssignedCell l)
    (same : ∀ j,(assigned j).report=(R.cells j.1).get j.2)
    (passes : ∀ j,(assigned j).Passing w n)
    (returns : ∀ j, ∃ ret,(assigned j).Returns w n (R.reportedWithTape tape start (R.order j)) ret)

include same passes returns in
/-- The actual returning cell has preserved its private and supplied extents.
Its complete supplemented directory sees its original observations on the full
returned bank, before the lead processor reads the tally. -/
theorem returnedCertificate (c : Fin C) :
    let j := R.order.symm c
    let s := assigned j
    let out := R.reportedWithTape tape start c
    out.privateWires=s.report.privateWires ∧ out.supplied=s.report.supplied ∧
    (appendRows s.initial (supplements (s.pre.length+l.gadgets*l.countWidth) s.bundles)).guardedObservations
      (lookup (s.pre++out.bits))=some s.observations := by
  obtain ⟨j,rfl⟩ := R.order.surjective c
  simp only [Equiv.symm_apply_apply]
  let s := assigned j
  let atBit := start j.1+(((R.cells j.1).take j.2.val).map ReportCell.tailWidth).sum
  have atRow : R.reportedWithTape tape start (R.order j)=s.report.withTape (tape j.1) atBit := by
    rw [same]
    exact R.reportedWithTape_at tape start j.1 j.2
  obtain ⟨ret,run⟩ := returns j
  rw [atRow] at run ⊢
  have actual := (passes j).canonical_augmented (s.report.withTape (tape j.1) atBit)
  obtain ⟨_,classify⟩ := s.native w n (passes j)
  have spelling := ((classify (tape j.1) atBit ret).mp run).1
  refine ⟨rfl,rfl,actual ?_ spelling⟩
  change ((tapeBundles (tape j.1) _ s.report.bundles).map ReportBundle.useCount).sum=(s.bundles.map Bundle.useBits).sum
  rw [tapeBundles_useCount]
  exact (passes j).uses

end Cube.Physical.NativeAssignments.ReceivedRows

namespace Cube.Physical.NativeAssignments.ReceivedRows

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited CellSparse DiagonalTallyCellReports
open scoped Classical
variable {D C ns ne np n d blocks b h K s T : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} {l : ReportLayout} (R : ReceivedRows (fun _ : Fin T => l) C)
    (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (bottom : Fin C → List Bundle)
    (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)

local notation3 (prettyPrint := false) "key" => (fun v => (cell v).val)
local notation3 (prettyPrint := false) "progs" => (fun v => (state v).program)
local notation3 (prettyPrint := false) "size" => placedSize N state
local notation3 (prettyPrint := false) "guessed" c => privateWires N cell size c (raw c)
local notation3 (prettyPrint := false) "staged" c => privateStaging N cell size c (raw c)
local notation3 (prettyPrint := false) "supplied" c => pathSupply N cell edgeID portID owners slot ports q c
local notation3 (prettyPrint := false) "originalBank" c => bank N cell c size (guessed c) (staged c) (supplied c)


local notation3 (prettyPrint := false) "src" => fun j : (u : Fin T) × Fin (R.cells u).length =>
  R.assignedAt N cell siteID edgeID portID state owners slot ports owner bottom q raw j.1 j.2
local notation3 (prettyPrint := false) "initial" c => FinalCell.directory owner N key siteID edgeID portID progs (Fin.val c)
  (R.countReports N cell state c)

/-- The actual physical cell ordinal reads its full accepted augmented guard on
the original staged assignment and the ordered bits returned to that ordinal. -/
theorem returnedCertificate_assignedAt {w order : ℕ} (tape : Fin T → ℕ → Bool) (start : Fin T → ℕ)
    (passes : ∀ j,(src j).Passing w order)
    (returns : ∀ j, ∃ ret,(src j).Returns w order (R.reportedWithTape tape start (R.order j)) ret)
    (c : Fin C) :
    let out := R.reportedWithTape tape start c
    (appendRows (initial c) (supplements ((originalBank c).length+l.gadgets*l.countWidth) (bottom c))).guardedObservations
      (lookup ((originalBank c)++out.bits))=some (src (R.order.symm c)).observations := by
  intro out
  let i := R.order.symm c
  let s := src i
  have atCell : R.order ⟨i.1,i.2⟩=c := R.order.apply_symm_apply c
  have p : s.pre=(originalBank c) :=
    (R.assignedAt_pre N cell siteID edgeID portID state owners slot ports owner bottom q raw i.1 i.2).trans
      (congrArg (fun u => originalBank u) atCell)
  have d : s.initial=(initial c) :=
    (R.assignedAt_directory N cell siteID edgeID portID state owners slot ports owner bottom q raw i.1 i.2).trans
      (congrArg (fun u => initial u) atCell)
  have rows : s.bundles=bottom c := congrArg bottom atCell
  have receipt := (R.returnedCertificate tape start src (fun _ => rfl) passes returns c).2.2
  change (appendRows s.initial (supplements (s.pre.length+l.gadgets*l.countWidth) s.bundles)).guardedObservations
    (lookup (s.pre++out.bits)) = some s.observations at receipt
  rw [d,p,rows] at receipt
  exact receipt

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEnrichedReturnedReaders
section
/-! # Signed operand readers for the actual exterior-sewn source history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance returnedReportTeams {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j


open Inherited BorderVNP.Cube.Physical DiagonalTallyCellReports ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open GridPlacement CellSparse GridBoxes BottomReports
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

variable (q : (packHistory bottom M.epoch T).Index)
    (z : Fin ((EnrichedOuter.fan S)^T) → Fin copies → W.Hidden position)
    {cn cd blocks cb ch ck cs : ℕ} {C : ℕ}
    {cell : (network p fit position free count M bottom installed q).Site → Fin C}
    (slot : LiveBit (network p fit position free count M bottom installed q) cell ↪ Slot cn cd blocks (ch*cb))
    (path : Physical.Path (network p fit position free count M bottom installed q) cell cn cd blocks cb ch ck cs)
    (bank : Ports (fun _ : FreeBlock R (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth))


variable {N : ℕ} (origin : Fin N ≃ Fin ((EnrichedOuter.fan S)^T) × (Fin axes → Deck (gridDepth+2)))
    (label : Fin C → Label (cn+1) cd) (owners : Fin cd → Fin (R+1))
    {l : ReportLayout} (param : PairedParameters k s ≃ Fin l.parameters) (scalar : Gadget ≃ Fin l.gadgets)

local notation "fan₀" => EnrichedOuter.fan S
local notation "tag₀" => tags p fit W position free count M bottom installed y hy pos hg q z
local notation "batch₀" => SewnTape.teamNumber fan₀ T copies R count

open NativeLedger

set_option quotPrecheck false
attribute [local instance] WiredWitness.reportDeckEq

local notation "ntags" => numberTables param scalar (tag₀).tags
local notation "nwords" => (tag₀).words.number batch₀ param scalar
local notation "powner" => pathCellOwner label owners path
local notation "host" => originalReportCell (cell := cell) p fit position free count M bottom installed q origin
local notation "weightOwner" => fun u => powner (host (W.weightRow position origin u))
local notation "readOwner" => routedPowerOwner ntags nwords label owners path
local notation "code" => param.toEmbedding.trans Fin.valEmbedding
local notation "Weight" => WeightSites (k+1) _ r (Fin.last k)

variable {ns ne np qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : (Fin r × Fin (publicWidth (tapeTemplate p fit pins))) ↪ Fin np)
    (channels : ((Fin axes → Deck (gridDepth+2)) × Direction axes) ↪ Fin qe)
    (groups : Fin (tileCount axes gridDepth) ↪ Fin qa)
    (boxSlot offset : Fin N → ℕ) (physical : Fin N → ℕ → Bool)
local notation "start₀" => W.retainedReportStart position origin
local notation "bundle₀" => W.retainedBundle (copies := copies) position origin code sites edges ports channels groups boxSlot offset physical

open NativeAssignments
variable (rc : ReceivedRows (fun _ : Fin (R+1) => l) C) (tape : Fin (R+1) → ℕ → Bool)
    (start : Fin (R+1) → ℕ) (cursor : Fin (R+1) → ReportCursor)
local notation3 (prettyPrint := false) "reports" => rc.reportedWithTape tape start
local notation3 (prettyPrint := false) "observed" => SeedReportObserved p fit W position free count M bottom installed y hy pos hg q z
  slot path bank origin param sites edges ports channels groups boxSlot offset physical
local notation3 (prettyPrint := false) "readReport" => ReportCellReaders slot ntags bank path reports

/-- Construct all six operand conditions of the native finish from the accepted
cell readouts and the original named verifier's actual chronological source list. -/
noncomputable def numberedReportReaders
    (hosts : ∀ j : (t : Fin (R+1)) × Fin (rc.cells t).length,powner (rc.order j)=j.1)
    (grouped : ∀ c,(reports c).bundles=(BundleDirectory.sourceRows host c.val).map bundle₀)
    (seen : observed) (counts : readReport) (t : Fin (R+1)) :
    let o := rc.ledgerOrder ntags nwords label owners path hosts t
    ReportReaders slot ntags bank nwords label owners path t (Orders.withNativeVertices ntags nwords label owners path t o) reports := by
  let chosen (u : Fin (R+1)) := Orders.withNativeVertices ntags nwords label owners path u
    (rc.ledgerOrder ntags nwords label owners path hosts u)
  let bits := numberedPathUseRead p fit W position free count M bottom installed y hy pos hg q z
    (cell:=cell) path origin label owners param scalar sites edges ports channels groups boxSlot offset physical reports grouped chosen cursor
  let source := numberedSeedReportSource p fit W position free count M bottom installed y hy pos hg q z
    (cell:=cell) path origin label owners param scalar sites edges ports channels groups boxSlot offset physical t (chosen t) reports grouped
  exact ⟨bits,counts.cells,source,numberedPathUseRead_bit p fit W position free count M bottom installed y hy pos hg q z
      slot path bank origin label owners param scalar sites edges ports channels groups boxSlot offset physical reports grouped chosen cursor seen,
    numberedPathUseRead_pair p fit W position free count M bottom installed y hy pos hg q z slot path bank origin
      label owners param scalar sites edges ports channels groups boxSlot offset physical reports grouped chosen cursor seen t,
    counts.siteID,counts.fields,counts.digits⟩

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRetainedBankExtension
section
/-! # Reading retained report bundles before and after a native return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes BottomReports Cover TeamContraction GridPlacement
open Diagonal.CellEntries Diagonal.ExternalSew DiagonalTallyCellReports Inherited
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open BorderVNP.Cube.Physical.NativeAssignments CellAddresses
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {N leaves : ℕ} (origin : Fin N ≃ Fin leaves × (Fin q → Deck (depth+2)))
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin s) (edges : (W.routedFine position).Edge ↪ Fin m)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa)
    {copies : ℕ} (slot base : Fin N → ℕ)

attribute [local instance] reportDeckEq

variable {D' C ns : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (net : Network D' P bits) (cell : net.Site → Fin C) (siteID : net.Site ↪ Fin ns) (programs : Site.Programs net)
    (host : Fin leaves × (Fin q → Deck (depth+2)) ↪ net.Site)
    (width : ∀ z, (programs (host z)).birth.work=copies*(W.seedSlab position code sites edges ports z.2).stride)

local notation3 (prettyPrint := false) "size" => placedSize net programs
local notation3 (prettyPrint := false) "home" j => cell (host (origin j))
include width in
/-- Every selected operand lies inside the retained work slab in its true host's native
private bank. Appending the complete returned report preserves the whole source bundle. -/
theorem retainedBundle_host_bank_append (guessed : ∀ c, Fin (guessedSize net cell c) → Bool)
    (staged : ∀ c, Fin (siteSize net cell c (placedSize net programs)) → Bool)
    (supplied : ∀ c, Fin (suppliedSize net cell c) → Bool)
    (address : ∀ j, base j=siteBase net cell (home j) siteID size ⟨host (origin j),rfl⟩)
    (tail : Fin C → List Bool) (j : Fin N) :
    W.retainedBundle (copies:=copies) position origin code sites edges ports channels groups slot base
      (fun i => lookup ((CellAddresses.bank net cell (home i) (placedSize net programs)
        (guessed (home i)) (staged (home i)) (supplied (home i)))++tail (home i))) j =
    W.retainedBundle (copies:=copies) position origin code sites edges ports channels groups slot base
      (fun i => lookup (CellAddresses.bank net cell (home i) (placedSize net programs)
        (guessed (home i)) (staged (home i)) (supplied (home i)))) j := by
  apply W.seedUseBundle_append
  rw [address j]
  let x := host (origin j)
  have privateLength : copies*(W.seedSlab position code sites edges ports (origin j).2).stride ≤ size x := by
    rw [←width (origin j)]
    exact (programs x).retention.work_le.trans (Nat.le_add_right _ _)
  have room := siteBase_fits net cell (home j) siteID size ⟨x,rfl⟩
  let c₀ := cell x
  have bankLength : guessedSize net cell c₀+siteSize net cell c₀ size ≤
      (CellAddresses.bank net cell c₀ (placedSize net programs) (guessed c₀) (staged c₀) (supplied c₀)).length := by
    simp only [CellAddresses.bank,List.length_append,List.length_ofFn]
    omega
  exact (Nat.add_le_add_left privateLength _).trans (room.trans bankLength)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end
