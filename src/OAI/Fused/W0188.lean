-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0173
import OAI.Fused.W0177
import OAI.Fused.W0151
import OAI.Fused.W0147
import OAI.Fused.W0164
import OAI.Fused.W0174
import OAI.Fused.B0374x1
import OAI.Fused.W0125
import OAI.Fused.W0170
import OAI.Fused.W0161
import OAI.Fused.W0185
import OAI.Fused.W0057
import OAI.Fused.W0012

-- SOURCE OAI.Computability.BorderVNP.DiagonalAdmittedOwnedSourceState
section
/-! # Original ownership states in the admitted supported route decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine SignedPrep Routing JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter DiagonalTallyCellReports

set_option autoImplicit false
set_option maxRecDepth 8500


variable {R r t d link inner n w reserve dim width : ℕ} {Edge Hist : Type} (gen : Fragment IO)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link) (args : Fin (R+1) → UnitAddresses)
    (fixed : Block (R+1)) (positive : 0<w) (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (sa : SignedTaskArena.Layout)
variable
    (hdr : L.header=PositiveFields.width reserve sa.cube.n sa.cube.header.d
      (declarationCap sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.s) (R+1) dim width)
    (code : Hist ↪ (Fin reserve → Bool))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)
    (owners : Hist → (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks → Selector sa.cube.n sa.cube.K sa.cube.h) → Fin sa.cube.header.d → Fin (R+1))
    (source : (h : Hist) → SourceReports sa.cube (owners h))

local notation "I" => Fin d → Bool
local notation "Claim" => Fin ((R+1)*dim*width) → Bool
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation3 (prettyPrint := false) "digits" => fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl
local notation3 (prettyPrint := false) "routes" => fun h : Hist =>
  {v : Routed (b:=sa.cube.b) (s:=sa.cube.s) (owners h) // (source h).pins v}
local notation3 (prettyPrint := false) "proposals" => fun (_ : I) (h : Hist) (v : routes h) =>
  (source h).actual v.val

variable (allowed : (Fin d → Bool) → Hist → (Fin ((R+1)*dim*width) → Bool) → RawBroadcast sa.cube → Prop)
    (template : (Fin d → Bool) → Hist → (Fin ((R+1)*dim*width) → Bool) → DiagonalTallyPacketEmit.Frame)
    (entries : (Fin d → Bool) → Hist → (Fin ((R+1)*dim*width) → Bool) → ℕ)
    (frames : ∀ i h c, AdmittedPinnedFrames G args pin L fixed positive size base fit sa.cube hdr (fun x u => (B x u).start) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) sa.id
      (owners h) (source h) i (code h) c (allowed i h c) (template i h c) (entries i h c))
    (checked : ∀ i h c v, ParsedPreCall G args pin L fixed positive size base fit hdr (fun x u => (B x u).start) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) sa.id i
      ⟨code h,v,c⟩ → LocalRow.declarationInRange v ∧ allowed i h c v)
    (honest : ∀ i h c (v : Routed (b:=sa.cube.b) (s:=sa.cube.s) (owners h)), allowed i h c (routeBroadcast sa.cube (owners h) v).val)

local notation3 (prettyPrint := false) "registered" => admittedReportRoutes gen G pub reg pin L args fixed positive
  size base fit sa.cube sa.id hdr code B owners source allowed template entries frames checked honest

variable (decoder : PreparedHistoryDecoder gen sa.id G pub reg pin L hdr code args fixed positive size base fit B)
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (x : {ext // PositiveExterior G args pin w ext ∧ PinStart.preCallSupport (fun y v => (B y v).start) sa.id ext}) (u : Fin (R+1)),
      let node := B ⟨x.val,x.property.1⟩ u
      PositiveContinuation sa.id gen n (pub u) (TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n))
        node.start.bank node.memory node.pins node.used limit)

open _root_.OAI.Computability.BorderVNP.Cube.Physical.NativeLedger

/-- Read the entire ownership stage of an already fixed supported prefix. -/
noncomputable def jointOwnedStateAt {R n w axes boxes lanes copies symbols : ℕ} {X : Type} {gen : Fragment IO}
    {id : TableEntry axes boxes lanes copies symbols → ℕ}
    (T : X → Fin (R+1) → PositiveTeam id gen n w) (z : JointBeforeCells T) (u : Fin (R+1)) :
    (Arg → Word w) × List (TeamRAM.Event w) × Bank w × Memory w :=
  ((T z.1 u).pub,(prefixVisits (T z.1 u) (z.2 u)).owned.val)

local notation3 (prettyPrint := false) "T" => supportedTeam sa.id B limit burst room next

set_option maxHeartbeats 450000 in
private theorem ownedOnRoute
    (routed : ∀ i h c, (Σ v : RawBroadcast sa.cube,
      ParsedPreCall G args pin L fixed positive size base fit hdr U ib hb sb digits sa.id i ⟨code h,v,c⟩) ≃
      Σ v : routes h, proposals i h v)
    (i : I) (h : Hist) (v : routes h) (c : Claim) (reports : proposals i h v) (u : Fin (R+1)) :
    jointOwnedStateAt T ((decoder.supported limit burst room next routes proposals routed).val.symm ⟨i,h,v,c,reports⟩) u =
      pinnedOwnedStateAt G args pin L fixed positive size base fit sa hdr U ib hb sb digits i (code h) c
        ((routed i h c).symm ⟨v,reports⟩) u := by
  let observe (p : Σ M : PinStart gen n w, M.Prefix sa.id) := (p.1.pub,(p.1.visited p.2).owned.val)
  exact congrArg observe (PreparedHistoryDecoder.supported_restored_pair gen sa.id G pub reg pin L hdr code args fixed
    positive size base fit B decoder limit burst room next routes proposals routed i h v c reports u)

set_option maxHeartbeats 850000 in
/-- Each registered decoder tuple runs on the supported team's own public
words. Its complete ownership return is precisely the one reconstructed by
the admitted frame from that same tuple's routed report. -/
theorem PreparedHistoryDecoder.admitted_ownedSourceState (i : I) (h : Hist) (v : routes h) (c : Claim)
    (reports : proposals i h v) (u : Fin (R+1)) :
    jointOwnedStateAt T ((decoder.supported limit burst room next routes proposals registered).val.symm ⟨i,h,v,c,reports⟩) u =
      (frames i h c).sourceOwnedState G args pin L fixed positive size base fit sa hdr U ib hb sb digits
        (owners h) (source h) i (code h) c (allowed i h c) (template i h c) (entries i h c) (honest i h c) v reports u := by
  have restore := ownedOnRoute gen G pub reg pin L args fixed positive size base fit sa hdr code B owners source decoder
    limit burst room next registered i h v c reports u
  have native := (frames i h c).pinned_ownedSourceState G args pin L fixed positive size base fit sa hdr U ib hb sb digits
    (owners h) (source h) i (code h) c (allowed i h c) (template i h c) (entries i h c)
    (checked i h c) (honest i h c) v reports u
  let routed := (frames i h c).preparations G args pin L fixed positive size base fit sa.cube hdr U ib hb sb digits
    sa.id (owners h) (source h) i (code h) c (allowed i h c) (template i h c) (entries i h c) (checked i h c) (honest i h c)
  have equal : registered i h c = routed := rfl
  let observe (E : (Σ v : RawBroadcast sa.cube,
      ParsedPreCall G args pin L fixed positive size base fit hdr U ib hb sb digits sa.id i
        ⟨code h,v,c⟩) ≃ Σ v : routes h, proposals i h v) :=
    pinnedOwnedStateAt G args pin L fixed positive size base fit sa hdr U ib hb sb digits i (code h) c (E.symm ⟨v,reports⟩) u
  with_reducible exact restore.trans ((congrArg observe equal).trans native)

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalAdmittedOriginalRegistrations
section
/-! # Evaluating all issued original-prefix registrations on the admitted route decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine SignedPrep Routing JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter DiagonalTallyCellReports

set_option autoImplicit false
set_option maxRecDepth 8500


variable {R r t d link inner n w reserve dim width : ℕ} {Edge Hist : Type} (gen : Fragment IO)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link) (args : Fin (R+1) → UnitAddresses)
    (fixed : Block (R+1)) (positive : 0<w) (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (sa : SignedTaskArena.Layout)
variable
    (hdr : L.header=PositiveFields.width reserve sa.cube.n sa.cube.header.d
      (declarationCap sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.s) (R+1) dim width)
    (code : Hist ↪ (Fin reserve → Bool))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)
    (owners : Hist → (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks → Selector sa.cube.n sa.cube.K sa.cube.h) → Fin sa.cube.header.d → Fin (R+1))
    (source : (h : Hist) → SourceReports sa.cube (owners h))

local notation "I" => Fin d → Bool
local notation "Claim" => Fin ((R+1)*dim*width) → Bool
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation3 (prettyPrint := false) "digits" => fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl
local notation3 (prettyPrint := false) "routes" => fun h : Hist =>
  {v : Routed (b:=sa.cube.b) (s:=sa.cube.s) (owners h) // (source h).pins v}
local notation3 (prettyPrint := false) "proposals" => fun (_ : I) (h : Hist) (v : routes h) =>
  (source h).actual v.val

variable (allowed : (Fin d → Bool) → Hist → (Fin ((R+1)*dim*width) → Bool) → RawBroadcast sa.cube → Prop)
    (template : (Fin d → Bool) → Hist → (Fin ((R+1)*dim*width) → Bool) → DiagonalTallyPacketEmit.Frame)
    (entries : (Fin d → Bool) → Hist → (Fin ((R+1)*dim*width) → Bool) → ℕ)
    (frames : ∀ i h c, AdmittedPinnedFrames G args pin L fixed positive size base fit sa.cube hdr (fun x u => (B x u).start) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) sa.id
      (owners h) (source h) i (code h) c (allowed i h c) (template i h c) (entries i h c))
    (checked : ∀ i h c v, ParsedPreCall G args pin L fixed positive size base fit hdr (fun x u => (B x u).start) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) sa.id i
      ⟨code h,v,c⟩ → LocalRow.declarationInRange v ∧ allowed i h c v)
    (honest : ∀ i h c (v : Routed (b:=sa.cube.b) (s:=sa.cube.s) (owners h)), allowed i h c (routeBroadcast sa.cube (owners h) v).val)

local notation3 (prettyPrint := false) "registered" => admittedReportRoutes gen G pub reg pin L args fixed positive
  size base fit sa.cube sa.id hdr code B owners source allowed template entries frames checked honest

variable (decoder : PreparedHistoryDecoder gen sa.id G pub reg pin L hdr code args fixed positive size base fit B)
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (x : {ext // PositiveExterior G args pin w ext ∧ PinStart.preCallSupport (fun y v => (B y v).start) sa.id ext}) (u : Fin (R+1)),
      let node := B ⟨x.val,x.property.1⟩ u
      PositiveContinuation sa.id gen n (pub u) (TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n))
        node.start.bank node.memory node.pins node.used limit)

open _root_.OAI.Computability.BorderVNP.Cube.Physical.NativeLedger

local notation3 (prettyPrint := false) "T" => supportedTeam sa.id B limit burst room next


local notation3 (prettyPrint := false) "restore" => (decoder.supported limit burst room next routes proposals registered).val
local notation3 (prettyPrint := false) "atReturn(" i "," h "," v "," cc "," src "," u ")" =>
  (frames i h cc).sourceOwnedState G args pin L fixed positive size base fit sa hdr U ib hb sb digits
    (owners h) (source h) i (code h) cc (allowed i h cc) (template i h cc) (entries i h cc)
    (honest i h cc) v src u

set_option maxHeartbeats 800000 in
/-- Each chosen frame evaluates its registered native continuation on every
report proposal and all subtotal words. Its ownership state is the one read
on the original supported decoder, including the register bank, RAM and
ordered trace. -/
theorem PreparedHistoryDecoder.admitted_originalPrefixRuns
    (i : I) (h : Hist) (v : routes h)
    (result : proposals i h v → Claim → Fin (R+1) → Prop)
    (issued : ∀ (src : proposals i h v) (cc : Claim) (u : Fin (R+1)),
      let start := (restore).symm ⟨i,h,v,cc,src⟩
      let team := T start.1 u
      RegisteredOriginalPrefix (team.pub,(prefixVisits team (start.2 u)).owned.val)
        atReturn(i,h,v,cc,src,u) (result src cc u)) :
    ∀ (src : proposals i h v) (cc : Claim) (u : Fin (R+1)), result src cc u := by
  intro src cc u
  exact (issued src cc u).atSource (decoder.admitted_ownedSourceState gen G pub reg pin L args fixed positive
    size base fit sa hdr code B owners source allowed template entries frames checked honest limit burst room
    next i h v cc src u)

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalAdmittedOriginalRunsAtStart
section
/-! # Original report registrations at the actual restored start -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine SignedPrep Routing JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter DiagonalTallyCellReports

set_option autoImplicit false
set_option maxRecDepth 8500


variable {R r t d link inner n w reserve dim width : ℕ} {Edge Hist : Type} (gen : Fragment IO)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link) (args : Fin (R+1) → UnitAddresses)
    (fixed : Block (R+1)) (positive : 0<w) (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (sa : SignedTaskArena.Layout)
variable
    (hdr : L.header=PositiveFields.width reserve sa.cube.n sa.cube.header.d
      (declarationCap sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.s) (R+1) dim width)
    (code : Hist ↪ (Fin reserve → Bool))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)
    (owners : Hist → (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks → Selector sa.cube.n sa.cube.K sa.cube.h) → Fin sa.cube.header.d → Fin (R+1))
    (source : (h : Hist) → SourceReports sa.cube (owners h))

local notation "I" => Fin d → Bool
local notation "Claim" => Fin ((R+1)*dim*width) → Bool
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation3 (prettyPrint := false) "digits" => fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl
local notation3 (prettyPrint := false) "routes" => fun h : Hist =>
  {v : Routed (b:=sa.cube.b) (s:=sa.cube.s) (owners h) // (source h).pins v}
local notation3 (prettyPrint := false) "proposals" => fun (_ : I) (h : Hist) (v : routes h) =>
  (source h).actual v.val

variable (allowed : (Fin d → Bool) → Hist → (Fin ((R+1)*dim*width) → Bool) → RawBroadcast sa.cube → Prop)
    (template : (Fin d → Bool) → Hist → (Fin ((R+1)*dim*width) → Bool) → DiagonalTallyPacketEmit.Frame)
    (entries : (Fin d → Bool) → Hist → (Fin ((R+1)*dim*width) → Bool) → ℕ)
    (frames : ∀ i h c, AdmittedPinnedFrames G args pin L fixed positive size base fit sa.cube hdr (fun x u => (B x u).start) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) sa.id
      (owners h) (source h) i (code h) c (allowed i h c) (template i h c) (entries i h c))
    (checked : ∀ i h c v, ParsedPreCall G args pin L fixed positive size base fit hdr (fun x u => (B x u).start) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) sa.id i
      ⟨code h,v,c⟩ → LocalRow.declarationInRange v ∧ allowed i h c v)
    (honest : ∀ i h c (v : Routed (b:=sa.cube.b) (s:=sa.cube.s) (owners h)), allowed i h c (routeBroadcast sa.cube (owners h) v).val)

local notation3 (prettyPrint := false) "registered" => admittedReportRoutes gen G pub reg pin L args fixed positive
  size base fit sa.cube sa.id hdr code B owners source allowed template entries frames checked honest

variable (decoder : PreparedHistoryDecoder gen sa.id G pub reg pin L hdr code args fixed positive size base fit B)
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (x : {ext // PositiveExterior G args pin w ext ∧ PinStart.preCallSupport (fun y v => (B y v).start) sa.id ext}) (u : Fin (R+1)),
      let node := B ⟨x.val,x.property.1⟩ u
      PositiveContinuation sa.id gen n (pub u) (TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n))
        node.start.bank node.memory node.pins node.used limit)

open _root_.OAI.Computability.BorderVNP.Cube.Physical.NativeLedger

local notation3 (prettyPrint := false) "T" => supportedTeam sa.id B limit burst room next


local notation3 (prettyPrint := false) "restore" => (decoder.supported limit burst room next routes proposals registered).val

local notation3 (prettyPrint := false) "atReturn(" i "," h "," v "," cc "," src "," u ")" =>
  (frames i h cc).sourceOwnedState G args pin L fixed positive size base fit sa hdr U ib hb sb digits
    (owners h) (source h) i (code h) cc (allowed i h cc) (template i h cc) (entries i h cc)
    (honest i h cc) v src u

set_option maxHeartbeats 800000 in
/-- The remaining report and roster checks run on exactly the start restored
by the decoder. Supplying this start to the local finish also retains its
complete positive continuation when the report layout is reindexed. -/
theorem PreparedHistoryDecoder.admittedRunsOnStart (i : I) (h : Hist) (v : routes h)
    (result : proposals i h v → Claim → JointBeforeCells T → Fin (R+1) → Prop)
    (issued : ∀ (src : proposals i h v) (cc : Claim) (u : Fin (R+1)),
      let start := (restore).symm ⟨i,h,v,cc,src⟩
      let team := T start.1 u
      RegisteredOriginalPrefix (team.pub,(prefixVisits team (start.2 u)).owned.val)
        atReturn(i,h,v,cc,src,u) (result src cc start u)) :
    ∀ (src : proposals i h v) (cc : Claim) (u : Fin (R+1)),
      result src cc ((restore).symm ⟨i,h,v,cc,src⟩) u := by
  intro src cc u
  exact (issued src cc u).atSource (decoder.admitted_ownedSourceState gen G pub reg pin L args fixed positive
    size base fit sa hdr code B owners source allowed template entries frames checked honest limit burst room
    next i h v cc src u)

/-- The original owned run yields the true continuation on every selected
report word and subtotal once its local registrations are supplied. -/
structure OriginalReportRule where
  /-- All physical reports and their issued continuations on this source. -/
  registrations : Prop
  /-- The native positive-prefix runs on the restored source tuples. -/
  runs : Prop
  /-- Decode each registration at its actual positive start. -/
  apply : registrations → runs

/-- Recover the original run for each report family, subtotal and team at its own prepared source. -/
noncomputable def PreparedHistoryDecoder.originalReportRule (i : I) (h : Hist) (v : routes h)
    (result : proposals i h v → Claim → JointBeforeCells T → Fin (R+1) → Prop) : OriginalReportRule where
  registrations := ∀ (src : proposals i h v) (cc : Claim) (u : Fin (R+1)),
    let start := (restore).symm ⟨i,h,v,cc,src⟩
    let team := T start.1 u
    RegisteredOriginalPrefix (team.pub,(prefixVisits team (start.2 u)).owned.val)
      atReturn(i,h,v,cc,src,u) (result src cc start u)
  runs := ∀ (src : proposals i h v) (cc : Claim) (u : Fin (R+1)),
    result src cc ((restore).symm ⟨i,h,v,cc,src⟩) u
  apply := decoder.admittedRunsOnStart gen G pub reg pin L args fixed positive size base fit sa hdr code B owners
    source allowed template entries frames checked honest limit burst room next i h v result

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenCandidateReportsOnReplay
section
/-! # Coordinates of the selected report continuation on a replayed signed frame -/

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

/-- The private report continuation on the selected signed public history.
Its field operands and sparse cable map both use the allocated cable rectangle.
The count is the native demand-directory length before the distinct-pair records. -/
noncomputable abbrev signedCandidateReportsOnReplay
    {mw cb lb polyWord dictionary outputs X : ℕ} {σ : Type} [Fintype σ]
    {L : WireLayout (R+1) r link} {broadcastHeader : List Bool} {pin : Fin pins → Bool}
    {pub : HeaderExterior L broadcastHeader → Fin (R+1) → Arg → Word mw}
    {mac : HeaderExterior L broadcastHeader → Fin (R+1) → TeamOpcode.Macros mw 8}
    {reg : HeaderExterior L broadcastHeader → Fin (R+1) → Bank mw}
    {mem : HeaderExterior L broadcastHeader → Fin (R+1) → Memory mw}
    {pp lp : ℕ → ℕ × ℕ} {representative : ℕ → Fin (R+1)}
    {group : Fin (arena).header.d → Fin (R+1)} {initialBase receiving : ℕ}
    {pinSites : Fin (R+1) → Pins.Layout}
    {inputFields : HeaderExterior L broadcastHeader → (u : Fin (R+1)) → Pins.ProcessorFields (pinSites u)}
    {broadcastFrame : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool}
    {I : Type*} [Fintype I] {resides : I → Fin cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    (fixed : Block (R+1)) (raw : Broadcast (arena).n (arena).header.d (arena).header.cap)
    (site : ∀ z u, CandidateSite (X:=X) arena deliveries pp lp raw representative (decl(raw)) group initialBase receiving
      (pinSites u) (inputFields z u) (broadcastFrame u) (guess u) (pub z u) (mac z u) (reg z u) (mem z u)
      resides keyID sizes net cell recv weight)
    (frame : PreparationFrame G₁ L arena (decl(raw)) broadcastHeader pin pub mac reg mem)
    (origin : Fin (R+1) → ℕ)
    (geom : Fields (B).siteRows (B).edgeRows (B).portRows cells cb lb polyWord σ)
    (input : HeaderExterior L broadcastHeader → Fin (R+1) → σ → Bool) : Prop :=
  frame.CandidateReportsOnReplay (b:=dictionary) («gap»:=parameters.privateGap) (outputs:=outputs)
    fixed task net cell recv weight raw hd site ((task).lookupFrame 0) (demandRows).length origin
    (fun v => ((B).programs v).program) (B).siteID ((B).edgeID.trans (finCongr reportEdgeEq).toEmbedding)
    (B).portID (geom.castRect rfl reportEdgeEq) input (fun j => original j)
    (fun i => live (finProdFinEquiv.symm i)) home hdr stored nativeFactors (B).slot

set_option maxHeartbeats 3600000 in
/-- On the selected directory the checked report replay supplies precisely
the continuation after ownership. The scanner population contains the native
demands, and the frozen original bundles are read at the common public frame. -/
theorem signedCandidateReports_afterOwned
    {mw cb lb polyWord dictionary outputs X : ℕ} {σ : Type} [Fintype σ]
    {L : WireLayout (R+1) r link} {broadcastHeader : List Bool} {pin : Fin pins → Bool}
    {pub : HeaderExterior L broadcastHeader → Fin (R+1) → Arg → Word mw}
    {mac : HeaderExterior L broadcastHeader → Fin (R+1) → TeamOpcode.Macros mw 8}
    {reg : HeaderExterior L broadcastHeader → Fin (R+1) → Bank mw}
    {mem : HeaderExterior L broadcastHeader → Fin (R+1) → Memory mw}
    {pp lp : ℕ → ℕ × ℕ} {representative : ℕ → Fin (R+1)}
    {group : Fin (arena).header.d → Fin (R+1)} {initialBase receiving : ℕ}
    {pinSites : Fin (R+1) → Pins.Layout}
    {inputFields : HeaderExterior L broadcastHeader → (u : Fin (R+1)) → Pins.ProcessorFields (pinSites u)}
    {broadcastFrame : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool}
    {I : Type*} [Fintype I] {resides : I → Fin cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    (fixed : Block (R+1)) (raw : Broadcast (arena).n (arena).header.d (arena).header.cap)
    (site : ∀ z u, CandidateSite (X:=X) arena deliveries pp lp raw representative (decl(raw)) group initialBase receiving
      (pinSites u) (inputFields z u) (broadcastFrame u) (guess u) (pub z u) (mac z u) (reg z u) (mem z u)
      resides keyID sizes net cell recv weight)
    (frame : PreparationFrame G₁ L arena (decl(raw)) broadcastHeader pin pub mac reg mem)
    (origin : Fin (R+1) → ℕ)
    (geom : Fields (B).siteRows (B).edgeRows (B).portRows cells cb lb polyWord σ)
    (input : HeaderExterior L broadcastHeader → Fin (R+1) → σ → Bool)
    (reached : plan.signedCandidateReportsOnReplay (dictionary:=dictionary) (outputs:=outputs)
      p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ calibrated
      lit hd number parameters arenaBase profileBits fixed raw site frame origin geom input) :
    frame.AfterOwned task fixed (packed).label recv weight ((task).lookupFrame 0) (demandRows).length
      (plan.signedReportSources p fit W position code sites edges ports table words good seeds free count pos num hp
        q cube α ξ calibrated lit hd number parameters arenaBase profileBits (fun _ => initialBase) origin) := by
  exact frame.afterOwnedFromSites (b:=dictionary) («gap»:=parameters.privateGap) (outputs:=outputs)
    fixed task net cell recv weight raw hd site ((task).lookupFrame 0) (demandRows).length origin
    (fun v => ((B).programs v).program) (B).siteID ((B).edgeID.trans (finCongr reportEdgeEq).toEmbedding)
    (B).portID (geom.castRect rfl reportEdgeEq) input (fun j => original j)
    (fun i => live (finProdFinEquiv.symm i)) home hdr stored nativeFactors (B).slot reached

/-- A single independent report observation at the selected source numbering. -/
noncomputable abbrev signedCandidateReportTest
    {mw cb lb polyWord dictionary outputs X : ℕ} {σ : Type} [Fintype σ]
    {L : WireLayout (R+1) r link} {broadcastHeader : List Bool} {pin : Fin pins → Bool}
    {pub : HeaderExterior L broadcastHeader → Fin (R+1) → Arg → Word mw}
    {mac : HeaderExterior L broadcastHeader → Fin (R+1) → TeamOpcode.Macros mw 8}
    {reg : HeaderExterior L broadcastHeader → Fin (R+1) → Bank mw}
    {mem : HeaderExterior L broadcastHeader → Fin (R+1) → Memory mw}
    {pp lp : ℕ → ℕ × ℕ} {representative : ℕ → Fin (R+1)}
    {group : Fin (arena).header.d → Fin (R+1)} {initialBase receiving : ℕ}
    {pinSites : Fin (R+1) → Pins.Layout}
    {inputFields : HeaderExterior L broadcastHeader → (u : Fin (R+1)) → Pins.ProcessorFields (pinSites u)}
    {broadcastFrame : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool}
    {I : Type*} [Fintype I] {resides : I → Fin cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    (fixed : Block (R+1)) (raw : Broadcast (arena).n (arena).header.d (arena).header.cap)
    (site : ∀ z u, CandidateSite (X:=X) arena deliveries pp lp raw representative (decl(raw)) group initialBase receiving
      (pinSites u) (inputFields z u) (broadcastFrame u) (guess u) (pub z u) (mac z u) (reg z u) (mem z u)
      resides keyID sizes net cell recv weight)
    (frame : PreparationFrame G₁ L arena (decl(raw)) broadcastHeader pin pub mac reg mem)
    (origin : Fin (R+1) → ℕ)
    (geom : Fields (B).siteRows (B).edgeRows (B).portRows cells cb lb polyWord σ)
    (input : HeaderExterior L broadcastHeader → Fin (R+1) → σ → Bool) (stage : TeamContraction.CandidateReportStage) : Prop :=
  frame.ReportTest (b:=dictionary) («gap»:=parameters.privateGap) (outputs:=outputs)
    fixed task net cell recv weight raw hd site ((task).lookupFrame 0) (demandRows).length origin
    (fun v => ((B).programs v).program) (B).siteID ((B).edgeID.trans (finCongr reportEdgeEq).toEmbedding)
    (B).portID (geom.castRect rfl reportEdgeEq) input (fun j => original j)
    (fun i => live (finProdFinEquiv.symm i)) home hdr stored nativeFactors (B).slot stage

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedCandidateReportsOnReplay
section
/-! # The selected source report predicate on its native field and input -/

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

variable {SeedInput : Type} [Fintype SeedInput] (x : SeedInput → Bool)
local notation3 (prettyPrint := false) "words" => ((plan.execute G₀ order position SeedInput).choose).eval x
local notation3 (prettyPrint := false) "good" => (plan.frozenLeaf G₀ order position W code sites edges ports table x).property
variable (seeds : ∀ h, ∀ i : Fin S.rounds,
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
    (q : (packHistory (plan.frozenLeaf (tapeTemplate p fit pins) order position W code sites edges ports table x)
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
/-- The retained report predicate at this actual issued history, including its
selected physical geometry input and the true report-writer family. -/
noncomputable abbrev frozenCandidateReportsOnReplay
    {mw : ℕ}
    (origin : Fin (R+1) → ℕ)
    (wr : WidthRanges S (d+1) T (60*logWidth r (k+1))) (hm : 0 < «m»)
    {reserve : ℕ} (widths : ℕ → ℕ)
    (ord : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r (k+1)) j ≃ Fin (widths j))
    (bf : broadcastWidth (fan S) widths T ≤ reserve)
    (vf : (boundaryShape S (d+1) T).sites ≤ 2^(60*logWidth r (k+1)))
    {cellBits : ℕ} (cf : cells ≤ 2^cellBits) (extend : 60*logWidth r (k+1) ≤ «mw»)
    {X : ℕ}
    {L : WireLayout (R+1) r link} {broadcastHeader : List Bool} {pin : Fin pins → Bool}
    {pub : HeaderExterior L broadcastHeader → Fin (R+1) → Arg → Word mw}
    {mac : HeaderExterior L broadcastHeader → Fin (R+1) → TeamOpcode.Macros mw 8}
    {reg : HeaderExterior L broadcastHeader → Fin (R+1) → Bank mw}
    {mem : HeaderExterior L broadcastHeader → Fin (R+1) → Memory mw}
    {pp lp : ℕ → ℕ × ℕ} {representative : ℕ → Fin (R+1)}
    {group : Fin (arena).header.d → Fin (R+1)} {initialBase receiving : ℕ}
    {pinSites : Fin (R+1) → Pins.Layout}
    {inputFields : HeaderExterior L broadcastHeader → (u : Fin (R+1)) → Pins.ProcessorFields (pinSites u)}
    {broadcastFrame : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool}
    {I : Type*} [Fintype I] {resides : I → Fin cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    (fixed : Block (R+1)) (raw : Broadcast (arena).n (arena).header.d (arena).header.cap)
    (site : ∀ z u, CandidateSite (X:=X) arena deliveries pp lp raw representative (decl(raw)) group initialBase receiving
      (pinSites u) (inputFields z u) (broadcastFrame u) (guess u) (pub z u) (mac z u) (reg z u) (mem z u)
      resides keyID sizes net cell recv weight)
    (frame : PreparationFrame G₁ L arena (decl(raw)) broadcastHeader pin pub mac reg mem) : Prop :=
  let data := plan.frozenIssuedReportGeometry G₀ order position W code sites edges ports table x wr hm
    widths ord bf G₁ number vf cf extend q
  plan.signedCandidateReportsOnReplay (dictionary:=Packing.BottomReports.BundleSort.markedDepth cells (deliveries).entries) (outputs:=0) p fit W position code sites edges
    ports table words good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase
    profileBits fixed raw site frame origin data.1 (fun _ _ => data.2)

/-- The certificate retained on this frame supplies the report continuation
on the same original source. -/
noncomputable abbrev frozenCandidateReportsAfterOwned
    {mw : ℕ}
    (origin : Fin (R+1) → ℕ)
    (wr : WidthRanges S (d+1) T (60*logWidth r (k+1))) (hm : 0 < «m»)
    {reserve : ℕ} (widths : ℕ → ℕ)
    (ord : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r (k+1)) j ≃ Fin (widths j))
    (bf : broadcastWidth (fan S) widths T ≤ reserve)
    (vf : (boundaryShape S (d+1) T).sites ≤ 2^(60*logWidth r (k+1)))
    {cellBits : ℕ} (cf : cells ≤ 2^cellBits) (extend : 60*logWidth r (k+1) ≤ «mw»)
    {X : ℕ}
    {L : WireLayout (R+1) r link} {broadcastHeader : List Bool} {pin : Fin pins → Bool}
    {pub : HeaderExterior L broadcastHeader → Fin (R+1) → Arg → Word mw}
    {mac : HeaderExterior L broadcastHeader → Fin (R+1) → TeamOpcode.Macros mw 8}
    {reg : HeaderExterior L broadcastHeader → Fin (R+1) → Bank mw}
    {mem : HeaderExterior L broadcastHeader → Fin (R+1) → Memory mw}
    {pp lp : ℕ → ℕ × ℕ} {representative : ℕ → Fin (R+1)}
    {group : Fin (arena).header.d → Fin (R+1)} {initialBase receiving : ℕ}
    {pinSites : Fin (R+1) → Pins.Layout}
    {inputFields : HeaderExterior L broadcastHeader → (u : Fin (R+1)) → Pins.ProcessorFields (pinSites u)}
    {broadcastFrame : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool}
    {I : Type*} [Fintype I] {resides : I → Fin cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    (fixed : Block (R+1)) (raw : Broadcast (arena).n (arena).header.d (arena).header.cap)
    (site : ∀ z u, CandidateSite (X:=X) arena deliveries pp lp raw representative (decl(raw)) group initialBase receiving
      (pinSites u) (inputFields z u) (broadcastFrame u) (guess u) (pub z u) (mac z u) (reg z u) (mem z u)
      resides keyID sizes net cell recv weight)
    (frame : PreparationFrame G₁ L arena (decl(raw)) broadcastHeader pin pub mac reg mem) :=
  let data := plan.frozenIssuedReportGeometry G₀ order position W code sites edges ports table x wr hm
    widths ord bf G₁ number vf cf extend q
  plan.signedCandidateReports_afterOwned (dictionary:=Packing.BottomReports.BundleSort.markedDepth cells (deliveries).entries)
    (outputs:=0) p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits fixed raw site frame origin data.1 (fun _ _ => data.2)

/-- The indicated constituent of the issued report continuation on the original history. -/
noncomputable abbrev frozenCandidateReportTest
    {mw : ℕ}
    (origin : Fin (R+1) → ℕ)
    (wr : WidthRanges S (d+1) T (60*logWidth r (k+1))) (hm : 0 < «m»)
    {reserve : ℕ} (widths : ℕ → ℕ)
    (ord : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r (k+1)) j ≃ Fin (widths j))
    (bf : broadcastWidth (fan S) widths T ≤ reserve)
    (vf : (boundaryShape S (d+1) T).sites ≤ 2^(60*logWidth r (k+1)))
    {cellBits : ℕ} (cf : cells ≤ 2^cellBits) (extend : 60*logWidth r (k+1) ≤ «mw»)
    {X : ℕ}
    {L : WireLayout (R+1) r link} {broadcastHeader : List Bool} {pin : Fin pins → Bool}
    {pub : HeaderExterior L broadcastHeader → Fin (R+1) → Arg → Word mw}
    {mac : HeaderExterior L broadcastHeader → Fin (R+1) → TeamOpcode.Macros mw 8}
    {reg : HeaderExterior L broadcastHeader → Fin (R+1) → Bank mw}
    {mem : HeaderExterior L broadcastHeader → Fin (R+1) → Memory mw}
    {pp lp : ℕ → ℕ × ℕ} {representative : ℕ → Fin (R+1)}
    {group : Fin (arena).header.d → Fin (R+1)} {initialBase receiving : ℕ}
    {pinSites : Fin (R+1) → Pins.Layout}
    {inputFields : HeaderExterior L broadcastHeader → (u : Fin (R+1)) → Pins.ProcessorFields (pinSites u)}
    {broadcastFrame : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool}
    {I : Type*} [Fintype I] {resides : I → Fin cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    (fixed : Block (R+1)) (raw : Broadcast (arena).n (arena).header.d (arena).header.cap)
    (site : ∀ z u, CandidateSite (X:=X) arena deliveries pp lp raw representative (decl(raw)) group initialBase receiving
      (pinSites u) (inputFields z u) (broadcastFrame u) (guess u) (pub z u) (mac z u) (reg z u) (mem z u)
      resides keyID sizes net cell recv weight)
    (frame : PreparationFrame G₁ L arena (decl(raw)) broadcastHeader pin pub mac reg mem) (stage : TeamContraction.CandidateReportStage) : Prop :=
  let data := plan.frozenIssuedReportGeometry G₀ order position W code sites edges ports table x wr hm
    widths ord bf G₁ number vf cf extend q
  plan.signedCandidateReportTest (dictionary:=Packing.BottomReports.BundleSort.markedDepth cells (deliveries).entries) (outputs:=0) p fit W position code sites edges
    ports table words good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase
    profileBits fixed raw site frame origin data.1 (fun _ _ => data.2) stage

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedRegisteredPrefixRuns
section
/-! # Original prefix runs for every source on the selected admitted report routes -/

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
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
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
variable (arenaBase profileBits : ℕ)
local notation3 (prettyPrint := false) "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "task" => (SignedTaskArena.Layout.mk arena (cube.cubeID e) parameters)
variable (frameBase outputBase : ℕ) (physicalFrames : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "charts" => fun u : Fin (R+1) =>
  reportLayout (task).before (task).after (physicalFrames u)
    (RoutingOutputs.controlsBase ((fun _ : Fin (R+1) => outputBase) u) (arena).cables cells (deliveries).entries ((R+1)*tiles))
    parameters.parameters parameters.siteWidth parameters.bodyCap (arena).stop

open VPVNP.BurstRAM TeamContraction.ProcessorSlots Routing CellMacro.Generator RoutingISA.CompactMachine
local notation3 (prettyPrint := false) "Hist" => (packHistory leaf plan.compiled.machine.epoch T).Index
local notation3 (prettyPrint := false) "core(" h ")" => plan.signedCoreDirectory (R := R) (r := r) (pins := pins) (link := link) (k := k) (d := d) (a := a) (regs := regs) (rw := rw) (ec := ec) (width := width) (s := s) (copies := copies) (T := T) (header := header) (work := work) p fit W position code
  sites edges ports table words good seeds free count pos num hp h cube α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "rsrc(" h ")" => plan.signedReportSources (R := R) (r := r) (pins := pins) (link := link) (k := k) (d := d) (a := a) (regs := regs) (rw := rw) (ec := ec) (width := width) (s := s) (copies := copies) (T := T) (header := header) (work := work) p fit W position code
  sites edges ports table words good seeds free count pos num hp h cube α ξ calibrated lit hd number parameters
  arenaBase profileBits physicalFrames (fun _ : Fin (R+1) => outputBase)
local notation3 (prettyPrint := false) "rowsAt(" fs "," h "," v ")" => plan.signedReceivedRows (R := R) (r := r) (pins := pins) (link := link) (k := k) (d := d) (a := a) (regs := regs) (rw := rw) (ec := ec) (width := width) (s := s) (copies := copies) (T := T) (header := header) (work := work) p fit W position code
  sites edges ports table words good seeds free count pos num hp h cube α ξ calibrated lit hd number parameters
  arenaBase profileBits (fs) (fun _ : Fin (R+1) => outputBase) v
local notation3 (prettyPrint := false) "recv(" h "," v ")" => plan.signedReceivedRows (R := R) (r := r) (pins := pins) (link := link) (k := k) (d := d) (a := a) (regs := regs) (rw := rw) (ec := ec) (width := width) (s := s) (copies := copies) (T := T) (header := header) (work := work) p fit W position code
  sites edges ports table words good seeds free count pos num hp h cube α ξ calibrated lit hd number parameters
  arenaBase profileBits physicalFrames (fun _ : Fin (R+1) => outputBase) v
local notation3 (prettyPrint := false) "routes" => fun h : Hist => (core(h)).Route cube.width
local notation3 (prettyPrint := false) "proposals" => fun (_ : Fin pins → Bool) (h : Hist) (v : (core(h)).Route cube.width) =>
  (u : Fin (R+1)) → ReportAssignments ((recv(h,v.val)).cells u)

variable {clockWidth tallyWidth : ℕ} (pub : Fin (R+1) → Arg → Word clockWidth)
    (reg : Fin (R+1) → Bank clockWidth) (args : Fin (R+1) → UnitAddresses) (readerPin : Fin pins → Bool)
    (layout : WireLayout (R+1) r link) (fixed : Block (R+1)) (hw : 0<clockWidth)
    (agreeWidth : ∀ u, (args u).header = layout.header) (base : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "claims" => Fin ((R+1)*(parameters.parameters+parameters.report.gadgets)*tallyWidth) → Bool

/-- The common selected arena used by the report and startup indices. -/
private noncomputable abbrev reportArena := arena

/-- The history index of this installed epoch plan. -/
private noncomputable abbrev reportHist := Hist

variable (hdr : layout.header=JointHeader.PositiveFields.width profileBits cube.pred (BorderVNP.Cube.alphabet α (k+1))
      (declarationCap cube.pred (BorderVNP.Cube.alphabet α (k+1))
        (blocksFor (((R+1)*exterior ξ r (k+1)) : ℕ) (cube.h*cube.b) ((BorderVNP.Cube.alphabet α (k+1))^(cube.pred+1)))
        cube.b cube.h cube.width) (R+1) (parameters.parameters+parameters.report.gadgets) tallyWidth)
    (room : ∀ u, ((SewnTape.wiring p fit free pins).transferFrame u (args u).header (args u).dst).Fits clockWidth (base u))
    (enc : (reportHist (pins:=pins) (order:=order) plan p fit position table words good) ↪ (Fin profileBits → Bool))
    (B₀ : (z : {ext // PositiveExterior (SewnTape.wiring p fit free pins) args readerPin clockWidth ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver (SewnTape.wiring p fit free pins) pub reg args readerPin z.val u)
local notation3 (prettyPrint := false) "U" => fun z u => (B₀ z u).start
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation3 (prettyPrint := false) "rawPins" => Fin pins → Bool

variable (allowed : (Fin pins → Bool) → (reportHist (pins:=pins) (order:=order) plan p fit position table words good) →
      (Fin ((R+1)*(parameters.parameters+parameters.report.gadgets)*tallyWidth) → Bool) → RawBroadcast
      (reportArena (S:=S) (R:=R) (r:=r) (link:=link) (k:=k) (d:=d) (a:=a) (T:=T) (header:=header) (cells:=cells)
        p cube α ξ arenaBase profileBits) → Prop)
    (template : (Fin pins → Bool) → (reportHist (pins:=pins) (order:=order) plan p fit position table words good) →
      (Fin ((R+1)*(parameters.parameters+parameters.report.gadgets)*tallyWidth) → Bool) → DiagonalTallyPacketEmit.Frame)
    (entries : (Fin pins → Bool) → (reportHist (pins:=pins) (order:=order) plan p fit position table words good) →
      (Fin ((R+1)*(parameters.parameters+parameters.report.gadgets)*tallyWidth) → Bool) → ℕ)
    (frames :
      let ar := reportArena (S:=S) (R:=R) (r:=r) (link:=link) (k:=k) (d:=d) (a:=a) (T:=T) (header:=header) (cells:=cells)
        p cube α ξ arenaBase profileBits
      ∀ i h c, AdmittedPinnedFrames (SewnTape.wiring p fit free pins) args readerPin layout fixed hw agreeWidth base room ar hdr
        (fun z u => (B₀ z u).start) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase)
      (fun _ _ => rfl) (cube.cubeID e)
        (plan.signedCoreDirectory (R:=R) (r:=r) (pins:=pins) (link:=link)
          (k:=k) (d:=d) (a:=a) (regs:=regs) (rw:=rw) (ec:=ec) (width:=width) (s:=s) (copies:=copies)
          (T:=T) (header:=header) (work:=work) p fit W position code sites edges ports table
          words good seeds free count pos num hp h cube α ξ calibrated lit hd number parameters.privateGap).owners
        (plan.signedReportSources (R:=R) (r:=r) (pins:=pins) (link:=link)
          (k:=k) (d:=d) (a:=a) (regs:=regs) (rw:=rw) (ec:=ec) (width:=width) (s:=s) (copies:=copies)
          (T:=T) (header:=header) (work:=work) p fit W position code sites edges ports table
          words good seeds free count pos num hp h cube α ξ calibrated lit hd number parameters
          arenaBase profileBits physicalFrames (fun _ : Fin (R+1) => outputBase)) i (enc h) c (allowed i h c)
        (template i h c) (entries i h c))
    (checked : ∀ i h c v, ParsedPreCall (SewnTape.wiring p fit free pins) args readerPin layout fixed hw agreeWidth base room hdr
        (fun z u => (B₀ z u).start) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase)
      (fun _ _ => rfl) (cube.cubeID e) i ⟨enc h,v,c⟩ → LocalRow.declarationInRange v ∧ allowed i h c v)
    (honest :
      let ar := reportArena (S:=S) (R:=R) (r:=r) (link:=link) (k:=k) (d:=d) (a:=a) (T:=T) (header:=header) (cells:=cells)
        p cube α ξ arenaBase profileBits
      ∀ i h c,
        let owners := (plan.signedCoreDirectory (R:=R) (r:=r) (pins:=pins) (link:=link)
          (k:=k) (d:=d) (a:=a) (regs:=regs) (rw:=rw) (ec:=ec) (width:=width) (s:=s) (copies:=copies)
          (T:=T) (header:=header) (work:=work) p fit W position code sites edges ports table
          words good seeds free count pos num hp h cube α ξ calibrated lit hd number parameters.privateGap).owners
        ∀ v : Routed (b:=cube.b) (s:=cube.width) owners, allowed i h c (routeBroadcast ar owners v).val)
    (decoder : BootedPinStart.PreparedHistoryDecoder SparseExterior.driver (cube.cubeID e) (SewnTape.wiring p fit free pins) pub reg readerPin layout
      hdr enc args fixed hw agreeWidth base room B₀)
open _root_.OAI.Computability.BorderVNP.Cube.Physical.NativeLedger _root_.OAI.Computability.BorderVNP.Cube.Physical
open TeamContraction.ProcessorSlots.BootedPinStart

variable (limit burst : ℕ) (privateRoom : TeamScales.width (k+1) (1/2) ≤ burst)
    (next : ∀ (z : {ext // PositiveExterior (SewnTape.wiring p fit free pins) args readerPin clockWidth ext ∧
        PinStart.preCallSupport (fun x team => (B₀ x team).start) (cube.cubeID e) ext})
      (u : Fin (R+1)), let node := B₀ ⟨z.val,z.property.1⟩ u
      PositiveContinuation (cube.cubeID e) SparseExterior.driver (k+1) (pub u)
        (TeamSiteEvents.macros (w:=clockWidth) (siteLibrary SparseExterior.driver) (nativeClock (k+1)))
        node.start.bank node.memory node.pins node.used limit)
local notation3 (prettyPrint := false) "teams" => BootedPinStart.supportedTeam (cube.cubeID e) B₀ limit burst privateRoom next
local notation3 (prettyPrint := false) "sourceRoutes" => fun hist : Hist =>
  {v : Routed (b:=cube.b) (s:=cube.width) (core(hist)).owners // (rsrc(hist)).pins v}
local notation3 (prettyPrint := false) "control" =>
  RoutingOutputs.controlsBase outputBase (arena).cables cells (deliveries).entries ((R+1)*tiles)
variable (gid : _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width → Fin parameters.report.gadgets)
    {reserve groups cap : ℕ} (headerData : JointHeader.PositiveFields reserve cube.pred groups cap (R+1)
      (parameters.parameters+parameters.report.gadgets) tallyWidth) (startup : Fin (R+1) → StartupArena)
variable (alignment : physicalFrames = fun _ => frameBase)

set_option maxRecDepth 12000
set_option maxHeartbeats 2600000
/-- Each locally registered chosen-frame prefix yields the complete family of
original runs required at this term: every original report word, every subtotal
and every team, with the hidden cable bank of this same term. -/
noncomputable def signedRegisteredOriginalPrefixRunsAtFrames (i : rawPins) (h : Hist) (v : (core(h)).Route cube.width × (core(h)).Bank) : OriginalReportRule :=
  let padded : (rsrc(h)).pins v.1.val :=
    (plan.signedReportSources_pins p fit W position code sites edges ports table words good seeds free count
      pos num hp h cube α ξ calibrated lit hd number parameters arenaBase profileBits physicalFrames
      (fun _ => outputBase) v.1.val).mpr v.1.property
  let nativeRoute : sourceRoutes h := ⟨v.1.val,padded⟩
  decoder.originalReportRule SparseExterior.driver G₁ pub reg readerPin layout args fixed hw
    agreeWidth base room task hdr enc B₀ (fun hist => (core(hist)).owners) (fun hist => rsrc(hist)) allowed
    template entries frames checked honest limit burst privateRoom next i h nativeRoute
    (plan.originalAtRestoredFrames p fit W position code sites edges ports table words good seeds free
      count pos num hp cube α ξ calibrated lit hd number parameters arenaBase profileBits frameBase outputBase
      physicalFrames pub reg args readerPin B₀ limit burst privateRoom next gid headerData startup alignment h v)


end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedOpeningHeader
section
/-! # The emitted original header in the selected native cable coordinates -/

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
/-- The six fields read by the native owner test use the original report's
absolute private slot and site base, even in the resized cable directory. -/
theorem issuedOpeningHeader {hardwareCables : ℕ} (he : (B).edgeRows=hardwareCables) (j : Fin (deliveries).entries) :
    (W.frozenBundleShapes position ((fan S)^T) copies j).header
      ((arena).cellBank+(cell (original j)).val*(arena).cellStride+
        (RoutingOutputs.NativeDemands.destination net cell ((B).edgeID.trans (finCongr he).toEmbedding)
          (B).portID deliveries original live gap (.inl j)).2)
      (siteBase net cell (cell (original j)) (B).siteID charges ⟨original j,rfl⟩) = hdr j := by
  have dest := congrArg (fun f => (f (.inl j)).2)
    (RoutingOutputs.NativeDemands.destination_cast_cables net cell (B).edgeID he
      (B).portID deliveries original live gap)
  rw [dest]
  rfl

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end
