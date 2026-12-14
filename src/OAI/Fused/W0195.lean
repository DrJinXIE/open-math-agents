-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0175
import OAI.Fused.W0179
import OAI.Fused.W0173
import OAI.Fused.W0151
import OAI.Fused.W0164
import OAI.Fused.W0161
import OAI.Fused.W0181
import OAI.Fused.W0184
import OAI.Fused.W0153
import OAI.Fused.W0097
import OAI.Fused.W0158
import OAI.Fused.W0092
import OAI.Fused.W0086
import OAI.Fused.W0148
import OAI.Fused.W0012

-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalReportedOwners
section
/-! The cells of the original returned candidate read their registered owners after sparse emission. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Lean Meta Elab Term

/-- Specialize the sparse owner read to the publication and the opening of a single returned
candidate. The two projections jointly identify all the native circuit and program parameters. -/
private def returnedOwnerRead (levels : List Level) (inputs : Array Expr) : TermElabM Expr := do
  let method := Lean.mkConst ``CandidateReportPublication.proposedOwnersOnReturn levels
  forallTelescope (← inferType method) fun args _ => do
    let names ← args.mapM fun arg => arg.fvarId!.getUserName
    let mut values : Std.HashMap FVarId Expr := {}
    for (key, projection) in [(`K, ``ReturnedCandidateReports.toPublication),
        (`opening, ``ReturnedCandidateReports.toOpening)] do
      let some i := names.idxOf? key | throwError "missing original owner-read input {key}"
      let projected := mkAppN (Lean.mkConst projection levels) inputs
      let pattern ← inferType args[i]!
      let observed ← inferType projected
      for (formal, actual) in pattern.getAppArgs.zip observed.getAppArgs do
        if formal.isFVar then values := values.insert formal.fvarId! actual
      values := values.insert args[i]!.fvarId! projected
    let some stop := names.idxOf? `ownerAt | throwError "missing the registered owner's word"
    let native ← (args.extract 0 stop).mapM fun arg => do
      let some value := values.get? arg.fvarId! |
        throwError "missing the original owner-read parameter {← arg.fvarId!.getUserName}"
      return value
    return mkAppN method native

open Lean.Elab.Command in
run_cmd liftTermElabM do
  let prior ← getConstInfo ``ReturnedCandidateReports.toOpening
  let levels := prior.levelParams.map Level.param
  let proof ← forallTelescope prior.type fun inputs _ => do
    mkLambdaFVars inputs (← returnedOwnerRead levels inputs)
  let name := `OAI.Computability.BorderVNP.RoutingISA.Evaluator.SignedPrep.ReturnedCandidateReports.ownersOnOriginalReturn
  addDecl (.thmDecl { name, levelParams := prior.levelParams, type := ← inferType proof, value := proof })
  addDocStringCore name "Every emitted row of the returned candidate reads its registered routed owner, using the publication and opening of that same return."

/-- Read the original native coordinates directly from the returned candidate's dependent type. -/
elab "originalReportedOwners% " obtained:term:max registered:term:max : term => do
  let actual ← elabTerm obtained none
  let some report ← whnfUntil (← inferType actual) ``ReturnedCandidateReports |
    throwError "expected the original returned candidate reports"
  let method := Lean.mkConst ``ReturnedCandidateReports.ownersOnOriginalReturn report.getAppFn.constLevels!
  let read := mkAppN method (report.getAppArgs.push actual)
  return mkApp read (← elabTerm registered none)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalOwnersAtEmission
section
/-! # Reading a returned cell's owner on its sparse emission -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Lean Meta Elab Term DiagonalTallyCellReports

/-- Read the original reported owners at the supplied sparse emission. The
prepared report determines its layout, ordered rows, cursor and description.
The allocation names the physical bank, and the emission carries both its
fit proof and its cell-count proof. -/
elab (name := originalOwnersAtEmission) "originalOwnersAtEmission% "
    actual:term:max registered:term:max team:term:max advance:term:max report:term:max
    seed:term:max allocation:term:max emission:term:max : term => do
  let owners ← elabTerm (← `(originalReportedOwners% $actual $registered)) none
  let u ← elabTerm team none
  let controls ← elabTerm advance none
  let reports ← elabTerm report none
  let prepared ← elabTerm seed none
  let allocated ← elabTerm allocation none
  let emitted ← elabTerm emission none
  let some input ← whnfUntil (← inferType prepared) ``PreparedReportInput |
    throwErrorAt seed "expected the input of the prepared report"
  let #[_, layout, _, _, rows, cursor, description] := input.getAppArgs |
    throwErrorAt seed "expected the source layout and ordered cells"
  let some bank ← whnfUntil (← inferType allocated) ``ReportAllocation |
    throwErrorAt allocation "expected the allocation of the report's receiving bank"
  let #[_, _, banks, _, _, _] := bank.getAppArgs |
    throwErrorAt allocation "expected the bank of the allocated report"
  let some source ← whnfUntil (← inferType emitted) ``FragmentRows.SparseEmission |
    throwErrorAt emission "expected the sparse emission on the returned cells"
  let data := source.getAppArgs
  let bankAt ← mkEqRefl (← mkProjection banks `bankStart)
  return mkAppN owners #[u, controls, reports, layout, rows, cursor, banks,
    description, prepared, allocated, bankAt, data[data.size-2]!, data.back!, emitted]

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalRegisteredSourceCut
section
/-! # Keeping a registered source prefix while reindexing its report frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart.jointReportCutAt

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator SignedPrep CellMacro.Generator
open _root_.OAI.Computability.BorderVNP.Cube Physical.NativeAssignments Physical.NativeLedger DiagonalTallyCellReports

/-- The registered decoder's report observation retains the original native
prefix when the report roster is rewritten along the uniform frame equality. -/
theorem sourceOnFrames {R n w axes b h K s C : ℕ} {X Frames : Type} {gen : Fragment IO}
    {id : TableEntry axes b h K s → ℕ} {teams : X → Fin (R+1) → PositiveTeam id gen n w}
    {z : JointBeforeCells teams} {u : Fin (R+1)} {shape : Frames → Fin (R+1) → ReportLayout}
    (directory : (f : Frames) → ReceivedRows (shape f) C) {physical uniform : Frames}
    (alignment : physical=uniform) {l l' : ReportLayout} (common : shape uniform=fun _ => l) (active : l=l')
    (src : ∀ k, ReportAssignments ((directory physical).cells k))
    (real : jointReportCutAt teams z u (src u)) :
    let rr := directory uniform
    let proposed := cast (congrArg (fun f => (k : Fin (R+1)) → ReportAssignments ((directory f).cells k)) alignment) src
    ∃ cur desc, Nonempty (ReportArgumentCut (prefixVisits (teams z.1 u) (z.2 u)).reports
      ((rr.onCommonChart common).assignmentsAtLayout active (rr.onCommonProposal common proposed) u) cur desc) := by
  obtain ⟨cur,desc,cut⟩ := real
  exact ⟨cur,desc,ReceivedRows.sourceCutOnFrames directory alignment common active src u
    (prefixVisits (teams z.1 u) (z.2 u)).reports cut.some⟩


/-- The report return on the original team, indexed by its physical and selected frame families. -/
def FrameObservation {R n w axes b h K s C : ℕ} {X Frames : Type} {gen : Fragment IO}
    {id : TableEntry axes b h K s → ℕ} {teams : X → Fin (R+1) → PositiveTeam id gen n w}
    {z : JointBeforeCells teams} {u : Fin (R+1)} {shape : Frames → Fin (R+1) → ReportLayout}
    (directory : (f : Frames) → ReceivedRows (shape f) C) {physical uniform : Frames}
    (alignment : physical=uniform) {l l' : ReportLayout} (common : shape uniform=fun _ => l) (active : l=l')
    (src : ∀ k, ReportAssignments ((directory physical).cells k))
 : Prop :=
    let rr := directory uniform
    let proposed := cast (congrArg (fun f => (k : Fin (R+1)) → ReportAssignments ((directory f).cells k)) alignment) src
    ∃ cur desc, Nonempty (ReportArgumentCut (prefixVisits (teams z.1 u) (z.2 u)).reports
      ((rr.onCommonChart common).assignmentsAtLayout active (rr.onCommonProposal common proposed) u) cur desc)

/-- The registered physical scanner provides the observed return at both frame indices. -/
theorem frameObservation {R n w axes b h K s C : ℕ} {X Frames : Type} {gen : Fragment IO}
    {id : TableEntry axes b h K s → ℕ} {teams : X → Fin (R+1) → PositiveTeam id gen n w}
    {z : JointBeforeCells teams} {u : Fin (R+1)} {shape : Frames → Fin (R+1) → ReportLayout}
    (directory : (f : Frames) → ReceivedRows (shape f) C) {physical uniform : Frames}
    (alignment : physical=uniform) {l l' : ReportLayout} (common : shape uniform=fun _ => l) (active : l=l')
    (src : ∀ k, ReportAssignments ((directory physical).cells k))
    (real : jointReportCutAt teams z u (src u)) :
    FrameObservation (teams:=teams) (z:=z) (u:=u) directory alignment common active src :=
  sourceOnFrames directory alignment common active src real

end TeamContraction.ProcessorSlots.BootedPinStart.jointReportCutAt

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedAdmittedFrameObservation
section
/-! # The original scanner and argument cut on the admitted supported route -/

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
local notation3 (prettyPrint := false) "registered" =>
  BootedPinStart.admittedReportRoutes SparseExterior.driver G₁ pub reg readerPin layout args fixed hw
    agreeWidth base room arena (cube.cubeID e) hdr enc B₀ (fun hist => (core(hist)).owners) (fun hist => rsrc(hist))
    allowed template entries frames checked honest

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
local notation3 (prettyPrint := false) "restore" => (decoder.supported limit burst privateRoom next routes proposals registered).val

local notation3 (prettyPrint := false) "chartAt(" fr ")" => reportLayout (task).before (task).after fr
  (RoutingOutputs.controlsBase outputBase (arena).cables cells (deliveries).entries ((R+1)*tiles))
  parameters.parameters parameters.siteWidth parameters.bodyCap (arena).stop
local notation3 (prettyPrint := false) "chartsAt(" fs ")" => fun (u : Fin (R+1)) => chartAt(fs u)
local notation3 (prettyPrint := false) "receipts(" h "," v "," fs ")" => rowsAt(fs,h,(v).val)
variable (alignment : physicalFrames = fun _ => frameBase)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- The admitted decoder preserves the actual report cut of every team on its
chosen input. The proposal is first transported to the common allocation and
then read at that same team's physical header word. -/
noncomputable def signedAdmittedCutAtOriginalFrame (i : rawPins) (h : Hist) (v : (core(h)).Route cube.width) (cc : claims)
    (src : proposals i h v) (u : Fin (R+1)) :=
  let found := BootedPinStart.PreparedHistoryDecoder.admitted_reportCut SparseExterior.driver G₁ pub reg readerPin
    layout args fixed hw agreeWidth base room arena (cube.cubeID e) hdr enc B₀
    (fun hist => (core(hist)).owners) (fun hist => rsrc(hist)) allowed template entries frames checked honest decoder
    limit burst privateRoom next i h v cc src u
  PLift.up <| BootedPinStart.jointReportCutAt.frameObservation (u:=u) (shape:=fun fs => chartsAt(fs))
    (fun fs => receipts(h,v,fs)) alignment rfl (congrArg (fun fr => chartAt(fr)) (congrFun alignment u).symm)
    src found

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedReportSourceSlots
section
/-! # The selected wired witness and the true source RAM of its signed report prefix -/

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

variable {D m : ℕ} [NeZero D] {K Gadget : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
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
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation3 (prettyPrint := false) "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "M" => (C).machine
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
local notation3 (prettyPrint := false) "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local notation3 (prettyPrint := false) "net" => EnrichedTape.network (pins := pins) p fit position free count M leaf rfl q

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
local notation3 (prettyPrint := false) "B" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap

variable (arenaBase profileBits : ℕ)
local notation3 (prettyPrint := false) "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "task" => (SignedTaskArena.Layout.mk arena (cube.cubeID e) parameters)
variable (frame origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "charts" => fun u : Fin (R+1) =>
  reportLayout (task).before (task).after (frame u)
    (RoutingOutputs.controlsBase (origin u) (arena).cables cells (deliveries).entries ((R+1)*tiles))
    parameters.parameters parameters.siteWidth parameters.bodyCap (arena).stop

open VPVNP.BurstRAM RoutingISA.Transmission BorderVNP.Routing CellMacro.Generator
open FiniteEvaluator Cube.HostAddress Cube.Scatter Cube.NativeIntervals
open Packing.CellAddressCircuit Packing.CellAddressPhysical RoutingOutputs Packing.Directory
open Diagonal.ExternalSew.Fragments CompactMachine
open Cube.Tally Cube.Scatter.Assignment DiagonalTallyPacketEmit
open TeamContraction.JointHeader

local notation3 (prettyPrint := false) "allRows" => calibrated G₀ lit order position W code sites edges ports table words good
local notation3 (prettyPrint := false) "nativeRows" => NativeDemands.rows net cell edge port deliveries original live gap
local notation3 (prettyPrint := false) "receiver" => NativeDemands.receiver net cell edge port deliveries original live gap (allRows).choose
local notation3 (prettyPrint := false) "weights" => fun j : Fin (nativeRows).length => (nativeRows)[j.val].width
local notation3 (prettyPrint := false) "publicCodes" =>
  meanPackedLabel net cell receiver weights (List.finRange cells) cube.pred (BorderVNP.Cube.alphabet α (k+1)) hd
local notation3 (prettyPrint := false) "privateRows" => NativeDemands.privatePair net cell edge port deliveries original live gap
local notation3 (prettyPrint := false) "liveRows" => NativeDemands.livePair net cell edge port deliveries original live gap
local notation3 (prettyPrint := false) "rosterOf" =>
  plan.signedReceivedRows p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits frame origin

/-- The sparse cable rank of the selected history and the allocated hardware census
agree after converting the enumerated bottom tiles to the cover's site count. -/
theorem issuedReportCableCount : (B).edgeRows=(arena).cables := by
  change _+4*(R+1)*tiles = _+4*((R+1)*CoverScale.sites (Cube D) (d+1))
  rw [seedPortCount d,Nat.mul_assoc]

omit [NeZero D] in
/-- All free bits of this selected wired witness fit in its bottom-grid blocks. -/
theorem issuedReportFreeRoom :
    r*(2*((G₁).program.length+(TeamContraction.cutWidth (k+1)+a))+R*link)≤tiles*seedBlock := by
  have source : 2*((G₁).program.length+(TeamContraction.cutWidth (k+1)+a))+R*link≤k+1 := by
    change 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+R*link≤k+1
    exact (Nat.le_add_right _ _).trans fit
  exact (Nat.mul_le_mul_left r source).trans ((ceilDiv_le_iff_le_mul (show 0<tiles by exact Fintype.card_pos)).mp le_rfl)

/-- The actual report's supplied-count column is bounded by the original description
slot on the selected signed wire history, including its reserved gap. -/
theorem issuedPrivateAfter (out : ℕ → ℕ) (base : ℕ)
    (counts : ∀ c : Fin cells,out (base+c.val)=suppliedSize net (B).cell c) (j : Fin (deliveries).entries) :
    out (base+(privateRows j.val).1)+gap≤(privateRows j.val).2 :=
  private_after_returned_supply net cell edge port deliveries original live gap out base counts j

/-- Every canonical live entry, including one in an unused packet bin, reads the true
supplied owner and the offset in this selected history's emitted physical directory. -/
theorem issuedLivePlacement {levels ownerWidth word machineWord : ℕ} {σ : Type} [Fintype σ]
    (fields : Fields (B).siteRows (B).edgeRows (B).portRows cells levels ownerWidth word σ)
    (x : σ → Bool) (before after : ℕ → ℕ) (head base : ℕ)
    (geom : Packing.CellAddressPhysical.Represents net cell (placedSize net (B).programs) (B).siteID edge port fields x)
    (ids : ∀ c,(fields.cells c).val=c.val)
    (wordRoom : ∀ c,guessedSize net cell c+siteSize net cell c (placedSize net (B).programs)+suppliedSize net cell c<2^word)
    (image : Image fields ((B).siteID ∘ original) (port ∘ finProdFinEquiv.symm) x base before)
    (run : (privateLayout head base (arena).cables cells (deliveries).entries desc gap).Image before (deliveries).entries after)
    (room : (privateLayout head base (arena).cables cells (deliveries).entries desc gap).Fits machineWord before) :
    LivePlacement net cell edge port liveRows := by
  have census := plan.issuedReportCableCount p fit W position code sites edges ports table words good seeds free count pos num hp q
    cube α ξ calibrated lit hd number parameters arenaBase profileBits
  rw [←census] at run room
  exact canonical_live_placement (r:=r) (w:=(G₁).program.length+(TeamContraction.cutWidth (k+1)+a)) (link:=link)
    net cell edge port original gap (placedSize net (B).programs) (B).siteID fields x geom ids wordRoom head base before after image run room

/-- The team decoder for the original selected history is the greedy group owner that the
native chooser computes at these very signed delivery widths. -/
theorem issuedReportOwnerMap :
    (B).owners=greedyOwner (blocks:=(arena).header.blocks) (K:=cube.copies) (h:=cube.h)
      R cube.b cube.width publicCodes receiver weights := by
  unfold signedCoreDirectory checkedDirectory
  rfl

/-- The emitted selected cube and the returned packet family use exactly the same directed
crossing-bit injection, down to the coordinate within each padded bank. -/
theorem issuedReportSlot
    (bound : ∀ j, load (cablePair (NativeDemands.cableOrder net cell edge) (crossSrc net cell) (crossDst net cell) publicCodes)
      (crossWidth net cell ∘ (NativeDemands.cableOrder net cell edge).symm) j ≤ (arena).header.blocks*(cube.h*cube.b)) :
    packedSlotEmbedding net cell (NativeDemands.cableOrder net cell edge) publicCodes (arena).header.blocks
      (cube.h*cube.b) bound = (B).slot := by
  exact checkedDirectory_host_slot (r:=R) net cell (lastState).rows.site edge port (B).programs deliveries original live gap
    (allRows).choose cube hd ((allRows).choose_spec q number edge port gap) bound

/-- The chosen finite roster of this history places every compact ordinal at
the team given by its own participating signed selector. -/
theorem issuedReportRosterOwner (v : Routed (b:=cube.b) (s:=cube.width) (B).owners)
    (u : Fin (R+1)) (i : Fin (((rosterOf) v).cells u).length) :
    (B).owners v.1 (publicCodes (((rosterOf) v).order ⟨u,i⟩) (chosen cube.b cube.width v.1))=u := by
  exact routedReceivedRows_owner arena (B).owners (packed).label _ _ _ _ _ v u i

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedHostSource
section
/-! # Source RAM on the selected wired history before fitting any argument -/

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

variable {D m : ℕ} [NeZero D] {K Gadget : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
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
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation3 (prettyPrint := false) "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "M" => (C).machine
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
local notation3 (prettyPrint := false) "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local notation3 (prettyPrint := false) "net" => EnrichedTape.network (pins := pins) p fit position free count M leaf rfl q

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
local notation3 (prettyPrint := false) "B" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap

variable (arenaBase profileBits : ℕ)
local notation3 (prettyPrint := false) "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "task" => (SignedTaskArena.Layout.mk arena (cube.cubeID e) parameters)
variable (frame origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "charts" => fun u : Fin (R+1) =>
  reportLayout (task).before (task).after (frame u)
    (RoutingOutputs.controlsBase (origin u) (arena).cables cells (deliveries).entries ((R+1)*tiles))
    parameters.parameters parameters.siteWidth parameters.bodyCap (arena).stop

open VPVNP.BurstRAM RoutingISA.Transmission BorderVNP.Routing CellMacro.Generator
open FiniteEvaluator Cube.HostAddress Cube.Scatter Cube.NativeIntervals
open Packing.CellAddressCircuit Packing.CellAddressPhysical RoutingOutputs Packing.Directory
open Diagonal.ExternalSew.Fragments CompactMachine
open Cube.Tally Cube.Scatter.Assignment DiagonalTallyPacketEmit
open TeamContraction.JointHeader

local notation3 (prettyPrint := false) "allRows" => calibrated G₀ lit order position W code sites edges ports table words good
local notation3 (prettyPrint := false) "privateRows" => NativeDemands.privatePair net cell edge port deliveries original live gap
local notation3 (prettyPrint := false) "liveRows" => NativeDemands.livePair net cell edge port deliveries original live gap
local notation3 (prettyPrint := false) "rosterOf" =>
  plan.signedReceivedRows p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits frame origin

local notation3 (prettyPrint := false) "sizes" => placedSize net (B).programs
local notation3 (prettyPrint := false) "rowsBudget" => (allRows).choose_spec q number edge port gap

set_option maxHeartbeats 8500000 in
/-- The selected network and its original compact roster read the authentic endpoints
and literals after the native host has copied the signed packet and singleton banks. -/
theorem issuedHostSource
    {x : Exterior R r link → Bool} {route : WireLayout (R+1) r link} {in₀ : Fin pins → Bool}
    {hist : Fin (R+1) → TeamHistory rw} {ib hb sb : Fin (R+1) → ℕ} {owner : ℕ → Fin (R+1)}
    {g : BorderVNP.Cube.SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    {decl : LengthDeclaration cube.pred (BorderVNP.Cube.alphabet α (k+1))}
    {group : Fin (BorderVNP.Cube.alphabet α (k+1)) → Fin (R+1)}
    {template : DiagonalTallyPacketEmit.Frame} {id : TableEntry cube.pred cube.b cube.h cube.copies cube.width → ℕ}
    {recordCount : ℕ} (owned : BorderVNP.Cube.TeamRows.Returns (Fin (R+1)) arena rw)
    {delivery : ReturnedDelivery G₁ in₀ x route deliveries privateRows liveRows owner (arena).cellBank (arena).cellStride
      hist (fun u => (G₁).pinLayout u (ib u) (hb u) (sb u))}
    (writer : SharedWriters delivery g src)
    (symbols : SymbolFrame g (src anchor) (arena).header.blocks cube.copies cube.h decl group)
    (handoff : OwnedHandoff delivery g src arena decl group template id recordCount owned)
    (matched : Matching arena (B).owners decl (delivery.receivedRows g group))
    (observed : ObservedOwned arena decl group owned (B).owners (delivery.receivedRows g group) matched.val)
    {levels ownerWidth fieldWord : ℕ} {σ : Type} [Fintype σ]
    (fields : Fields (B).siteRows (B).edgeRows (B).portRows cells levels ownerWidth fieldWord σ)
    (choice : Fin (R+1) → σ → Bool)
    (geometry : ∀ u, Packing.CellAddressPhysical.Represents net cell sizes (B).siteID edge port fields (choice u))
    (codes : ∀ c,(fields.cells c).val=c.val)
    (wordsFit : ∀ c, guessedSize net cell c+siteSize net cell c sizes+suppliedSize net cell c<2^fieldWord)
    (hk : ownerWidth≤fieldWord) (wordFit : fieldWord≤rw)
    (sourceFrame liveBase : ℕ) (before placed : Fin (R+1) → Memory rw)
    (image : ∀ u, Image fields ((B).siteID ∘ original) (port ∘ finProdFinEquiv.symm)
      (choice u) liveBase (readings (before u)))
    (slotted : ∀ u,(privateLayout ((hist u).pub 0).val liveBase (arena).cables cells (deliveries).entries
      (deliveries).description gap).Image (readings (before u)) (deliveries).entries (readings (placed u)))
    (fits : ∀ u,(privateLayout ((hist u).pub 0).val liveBase (arena).cables cells (deliveries).entries
      (deliveries).description gap).Fits rw (readings (before u)))
    (headerReads : ∀ u,Header ((hist u).pub 0).val liveBase (arena).cables cells (deliveries).entries
      (readings (before u)))
    (reserve : sourceFrame+7*(deliveries).candidates≤liveBase) (endGeo : liveBase+5*(arena).cables≤(arena).header.header)
    (geoFit : liveBase<2^rw) (teamsFit : R+1≤2^rw) (processors : r≤2^rw) (fieldsFit : (deliveries).fields≤2^rw)
    (literalFit : (deliveries).literal<2^rw) (cellsFit : cells≤2^rw) (strideFit : (arena).cellStride≤2^rw)
    (capacity : ∀ c,suppliedSize net cell c+gap+(∑ j,if cell (original j)=c then (deliveries).description else 0)≤(arena).cellStride)
    {I : Type} [Fintype I] {sc : I → Fin cells} {sid : I ↪ ℕ} {sw : I → ℕ}
    (bf : Fin (R+1) → BroadcastFrame) (processor : ∀ u,Pins.ProcessorFields ((G₁).pinLayout u (ib u) (hb u) (sb u)))
    {guess : Fin (R+1) → ℕ → Bool}
    (source : ∀ u,ProfileRouteInputs (processor u) (bf u) (hist u).pub (guess u)
      (ISA.publish (placed u) ((hist u).pub 0).val sourceFrame ((deliveries).directory privateRows liveRows)))
    (team : ∀ u,(bf u).team=u.val)
    (write : ∀ u,SlottedWriter arena deliveries privateRows liveRows ((G₁).pinLayout u (ib u) (hb u) (sb u))
      (hist u).pub (placed u) sourceFrame sc sid sw)
    {initialHeader : Fin (R+1) → Fin 81 → Word rw} {fresh gates outputs bits off ell ctl X : ℕ}
    {dataBits : Fin (R+1) → List Bool} {claims : Fin (R+1) → List (List Bool)} {padding : Fin (R+1) → ℕ}
    {raw : Broadcast cube.pred (BorderVNP.Cube.alphabet α (k+1)) (arena).header.cap}
    (rawInput : ∀ u,PinnedRawInput (ar:=arena) (D:=deliveries) (pp:=privateRows) (lp:=liveRows)
      (pub:=(hist u).pub) (slotted:=placed u) (base:=sourceFrame) (bf u) (initialHeader u) fresh gates outputs
      bits off ell ctl (dataBits u) (claims u) (padding u) raw R X)
    (decoded : (Fin.ofNat (cube.pred+1) (readCode (cube.pred+1) raw.1),
      fun pair j => readCode ((arena).header.cap+1) (raw.2 pair j))=decl)
    {writerReg : Fin (R+1) → Bank rw}
    (issued : ∀ u, HeaderWriterReceipt arena deliveries privateRows liveRows owner decl group
      ((G₁).pinLayout u (ib u) (hb u) (sb u)) (bf u) (hist u).pub (hist u).macros (writerReg u)
      (ISA.publish (placed u) ((hist u).pub 0).val sourceFrame ((deliveries).directory privateRows liveRows)))
    (sharedRead : ∀ u,src u=readings (issued u).history.sharedInput)
    (input : Fin pins → Bool)
    (subst : ∀ u,Pins.SubstitutionAt ((G₁).pinLayout u (ib u) (hb u) (sb u)) (Pins.extendGuess input) (hist u).initial)
    (sections : Fin (R+1) → OpenSuffix.Inputs)
    {pre : Fin (R+1) → BeforeTasks}
    (opened : ∀ u, OpenSuffix.Placement (sections u) (task).cube (pre u) (owned.pub u 0).val (readings (owned.output u))) :
    let freeRoom := issuedReportFreeRoom (D:=D) (pins:=pins) (d:=d) p fit free
    SourceWords net (B).cell (B).edgeID (B).portID hp.block freeRoom liveRows (arena).cellBank (arena).cellStride
      (freeBits G₁ input) (routedEnds net (B).cell (B).owners (B).slot matched.val)
      (fun c => OpenSuffix.hostImage (owned.pub (((rosterOf) matched.val).order.symm c).1 0).val
        (readings (owned.output (((rosterOf) matched.val).order.symm c).1))) := by
  intro freeRoom
  have positive : 0<cells := (Nat.zero_le _).trans_lt (number (fun _ => Classical.arbitrary _)).isLt
  exact writer.matching_host_in_chart (R:=R) (r:=r) (G:=G₁) (H:=hist) (D:=D) (V:=tiles)
    (wordSize:=seedBlock) (entries:=(fan S)^T*tiles) («desc»:=desc) (w:=rw)
    (d:=levels) (k:=ownerWidth) (b:=fieldWord) (ne:=(B).edgeRows) (np:=(B).portRows)
    (volume:=((R+1)*exterior ξ r (k+1) : ℕ)) («mass»:=TeamScales.width (k+1) (1/4))
    task net cell sizes (B).siteID edge port fields choice original
    (allRows).choose sourceFrame liveBase gap before placed hd owned symbols handoff (B).owners matched observed geometry codes wordsFit hk
    wordFit positive image slotted fits headerReads reserve endGeo geoFit teamsFit processors fieldsFit literalFit cellsFit
    strideFit capacity bf processor source team write rawInput decoded
    (fun u => ⟨writerReg u,(issued u).endReg,(issued u).events,(issued u).out,(issued u).history,
      (issued u).done.emission.demand,sharedRead u⟩) rowsBudget cube.block_pos rfl hp.block freeRoom
    input subst ((rosterOf) matched.val) sections (.inr (plan.issuedReportRosterOwner p fit W position code sites edges ports table words good seeds free count pos num hp q
      cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin matched.val))
    opened
    (plan.issuedReportCableCount p fit W position code sites edges ports table words good seeds free count pos num hp q
      cube α ξ calibrated lit hd number parameters arenaBase profileBits)
    (B).slot (plan.issuedReportOwnerMap p fit W position code sites edges ports table words good seeds free count pos num hp q
      cube α ξ calibrated lit hd number parameters arenaBase profileBits)
    (plan.issuedReportSlot p fit W position code sites edges ports table words good seeds free count pos num hp q
      cube α ξ calibrated lit hd number parameters arenaBase profileBits)

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedOneReportSource
section
/-! # A physical report for one team on the selected wired history -/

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

variable {D m : ℕ} [NeZero D] {K Gadget : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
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
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation3 (prettyPrint := false) "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "M" => (C).machine
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
local notation3 (prettyPrint := false) "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local notation3 (prettyPrint := false) "net" => EnrichedTape.network (pins := pins) p fit position free count M leaf rfl q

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
local notation3 (prettyPrint := false) "B" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap

variable (arenaBase profileBits : ℕ)
local notation3 (prettyPrint := false) "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "task" => (SignedTaskArena.Layout.mk arena (cube.cubeID e) parameters)
variable (frame origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "charts" => fun u : Fin (R+1) =>
  reportLayout (task).before (task).after (frame u)
    (RoutingOutputs.controlsBase (origin u) (arena).cables cells (deliveries).entries ((R+1)*tiles))
    parameters.parameters parameters.siteWidth parameters.bodyCap (arena).stop

open VPVNP.BurstRAM RoutingISA.Transmission BorderVNP.Routing CellMacro.Generator
open FiniteEvaluator Cube.HostAddress Cube.Scatter Cube.NativeIntervals
open Packing.CellAddressCircuit Packing.CellAddressPhysical RoutingOutputs Packing.Directory
open Diagonal.ExternalSew.Fragments CompactMachine
open Cube.Tally Cube.Scatter.Assignment DiagonalTallyPacketEmit
open TeamContraction.JointHeader

local notation3 (prettyPrint := false) "privateRows" => NativeDemands.privatePair net cell edge port deliveries original live gap
local notation3 (prettyPrint := false) "liveRows" => NativeDemands.livePair net cell edge port deliveries original live gap
local notation3 (prettyPrint := false) "rosterOf" =>
  plan.signedReceivedRows p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits frame origin

local notation3 (prettyPrint := false) "sizes" => placedSize net (B).programs

set_option maxHeartbeats 8500000 in
/-- The selected team reads its own physical report. All other teams supply their
actual host copies without making a local report choice or fitting an argument. -/
theorem issuedSourceOneReport
    {x : Exterior R r link → Bool} {route : WireLayout (R+1) r link} {in₀ : Fin pins → Bool}
    {hist : Fin (R+1) → TeamHistory rw} {ib hb sb : Fin (R+1) → ℕ} {owner : ℕ → Fin (R+1)}
    {g : BorderVNP.Cube.SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    {decl : LengthDeclaration cube.pred (BorderVNP.Cube.alphabet α (k+1))}
    {group : Fin (BorderVNP.Cube.alphabet α (k+1)) → Fin (R+1)}
    {template : DiagonalTallyPacketEmit.Frame} {id : TableEntry cube.pred cube.b cube.h cube.copies cube.width → ℕ}
    {recordCount : ℕ} (owned : BorderVNP.Cube.TeamRows.Returns (Fin (R+1)) arena rw)
    (uTeam : Fin (R+1))
    (cut : ReportsThrough (owned.pub uTeam) (owned.macros uTeam) (owned.finalRegs uTeam) (owned.output uTeam))
    {delivery : ReturnedDelivery G₁ in₀ x route deliveries privateRows liveRows owner (arena).cellBank (arena).cellStride
      hist (fun u => (G₁).pinLayout u (ib u) (hb u) (sb u))}
    (writer : SharedWriters delivery g src)
    (symbols : SymbolFrame g (src anchor) (arena).header.blocks cube.copies cube.h decl group)
    (handoff : OwnedHandoff delivery g src arena decl group template id recordCount owned)
    (matched : Matching arena (B).owners decl (delivery.receivedRows g group))
    (observed : ObservedOwned arena decl group owned (B).owners (delivery.receivedRows g group) matched.val)
    {levels ownerWidth fieldWord : ℕ} {σ : Type} [Fintype σ]
    (fields : Fields (B).siteRows (B).edgeRows (B).portRows cells levels ownerWidth fieldWord σ)
    (choice : Fin (R+1) → σ → Bool)
    (geometry : ∀ u, Packing.CellAddressPhysical.Represents net cell sizes (B).siteID edge port fields (choice u))
    (codes : ∀ c,(fields.cells c).val=c.val)
    (wordsFit : ∀ c, guessedSize net cell c+siteSize net cell c sizes+suppliedSize net cell c<2^fieldWord)
    (hk : ownerWidth≤fieldWord) (wordFit : fieldWord≤rw)
    (sourceFrame liveBase : ℕ) (before placed : Fin (R+1) → Memory rw)
    (image : ∀ u, Image fields ((B).siteID ∘ original) (port ∘ finProdFinEquiv.symm)
      (choice u) liveBase (readings (before u)))
    (slotted : ∀ u,(privateLayout ((hist u).pub 0).val liveBase (arena).cables cells (deliveries).entries
      (deliveries).description gap).Image (readings (before u)) (deliveries).entries (readings (placed u)))
    (fits : ∀ u,(privateLayout ((hist u).pub 0).val liveBase (arena).cables cells (deliveries).entries
      (deliveries).description gap).Fits rw (readings (before u)))
    (headerReads : ∀ u,Header ((hist u).pub 0).val liveBase (arena).cables cells (deliveries).entries
      (readings (before u)))
    (reserve : sourceFrame+7*(deliveries).candidates≤liveBase) (endGeo : liveBase+5*(arena).cables≤(arena).header.header)
    (geoFit : liveBase<2^rw) (teamsFit : R+1≤2^rw) (processors : r≤2^rw) (fieldsFit : (deliveries).fields≤2^rw)
    (literalFit : (deliveries).literal<2^rw) (cellsFit : cells≤2^rw) (strideFit : (arena).cellStride≤2^rw)
    (capacity : ∀ c,suppliedSize net cell c+gap+(∑ j,if cell (original j)=c then (deliveries).description else 0)≤(arena).cellStride)
    {I : Type} [Fintype I] {sc : I → Fin cells} {sid : I ↪ ℕ} {sw : I → ℕ}
    (bf : Fin (R+1) → BroadcastFrame) (processor : ∀ u,Pins.ProcessorFields ((G₁).pinLayout u (ib u) (hb u) (sb u)))
    {guess : Fin (R+1) → ℕ → Bool}
    (source : ∀ u,ProfileRouteInputs (processor u) (bf u) (hist u).pub (guess u)
      (ISA.publish (placed u) ((hist u).pub 0).val sourceFrame ((deliveries).directory privateRows liveRows)))
    (team : ∀ u,(bf u).team=u.val)
    (write : ∀ u,SlottedWriter arena deliveries privateRows liveRows ((G₁).pinLayout u (ib u) (hb u) (sb u))
      (hist u).pub (placed u) sourceFrame sc sid sw)
    {initialHeader : Fin (R+1) → Fin 81 → Word rw} {fresh gates outputs bits off ell ctl X : ℕ}
    {dataBits : Fin (R+1) → List Bool} {claims : Fin (R+1) → List (List Bool)} {padding : Fin (R+1) → ℕ}
    {raw : Broadcast cube.pred (BorderVNP.Cube.alphabet α (k+1)) (arena).header.cap}
    (rawInput : ∀ u,PinnedRawInput (ar:=arena) (D:=deliveries) (pp:=privateRows) (lp:=liveRows)
      (pub:=(hist u).pub) (slotted:=placed u) (base:=sourceFrame) (bf u) (initialHeader u) fresh gates outputs
      bits off ell ctl (dataBits u) (claims u) (padding u) raw R X)
    (decoded : (Fin.ofNat (cube.pred+1) (readCode (cube.pred+1) raw.1),
      fun pair j => readCode ((arena).header.cap+1) (raw.2 pair j))=decl)
    {writerReg : Fin (R+1) → Bank rw}
    (issued : ∀ u, HeaderWriterReceipt arena deliveries privateRows liveRows owner decl group
      ((G₁).pinLayout u (ib u) (hb u) (sb u)) (bf u) (hist u).pub (hist u).macros (writerReg u)
      (ISA.publish (placed u) ((hist u).pub 0).val sourceFrame ((deliveries).directory privateRows liveRows)))
    (sharedRead : ∀ u,src u=readings (issued u).history.sharedInput)
    (input : Fin pins → Bool)
    (subst : ∀ u,Pins.SubstitutionAt ((G₁).pinLayout u (ib u) (hb u) (sb u)) (Pins.extendGuess input) (hist u).initial)
    (sections : Fin (R+1) → OpenSuffix.Inputs)
    {post : AfterTasks} {pre : Fin (R+1) → BeforeTasks}
    {banks : CellBanks.Layout} {cursor : ReportCursor} {description : ℕ}
    (ready : ∀ u, OpenSuffix.Ready (sections u) (owned.pub u 0).val (readings (owned.output u)) rw)
    (opened : ∀ u, OpenSuffix.Placement (sections u) (task).cube (pre u) (owned.pub u 0).val (readings (owned.output u)))
    (alloc : ReportAllocation (pre uTeam) post banks (charts uTeam) (((rosterOf) matched.val).cells uTeam) cursor)
    (seed : PreparedReportInput (owned.pub uTeam) cut.controls.val.2.2 (((rosterOf) matched.val).cells uTeam)
      cursor description)
    (bankStart : banks.bankStart=(arena).cellBank) (stride : banks.stride=(arena).cellStride) :
    let freeRoom := issuedReportFreeRoom (D:=D) (pins:=pins) (d:=d) p fit free
    ∃ memories : Fin (R+1) → Memory rw, memories uTeam=cut.reports.val.2.2 ∧
      (∀ t, t≠uTeam → readings (memories t)=OpenSuffix.hostImage (owned.pub t 0).val (readings (owned.output t))) ∧
      SourceWords net (B).cell (B).edgeID (B).portID hp.block freeRoom liveRows (arena).cellBank (arena).cellStride
        (freeBits G₁ input) (routedEnds net (B).cell (B).owners (B).slot matched.val)
        (fun c => readings (memories (((rosterOf) matched.val).order.symm c).1)) := by
  intro freeRoom
  have imageSource := plan.issuedHostSource p fit W position code sites edges ports table words good seeds free count
    pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin owned writer
    symbols handoff matched observed fields choice geometry codes wordsFit hk wordFit sourceFrame liveBase before
    placed image slotted fits headerReads reserve endGeo geoFit teamsFit processors fieldsFit literalFit cellsFit
    strideFit capacity bf processor source team write rawInput decoded issued sharedRead input subst sections opened
  have widths := plan.signedReceivedRows_widths p fit W position code sites edges ports table words good seeds free count
    pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin matched.val
  exact ((rosterOf) matched.val).sourceWords_one_report net (B).cell (B).edgeID (B).portID hp.block freeRoom liveRows
    (arena).cellBank (arena).cellStride (freeBits G₁ input) (routedEnds net (B).cell (B).owners (B).slot matched.val)
    arena sections uTeam cut (live_pair_slots net (B).cell (B).edgeID (B).portID original gap) ready
    (opened uTeam) alloc seed bankStart stride (fun i => (widths uTeam i).1.trans ((Packing.FinalReports.bank_sizes
      net (B).cell (fun v => ((B).programs v).program) (((rosterOf) matched.val).order ⟨uTeam,i⟩)).2.2)) imageSource

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedHostReportReadout
section
/-! # Read one selected report from an authenticated original host image -/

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

variable {D m : ℕ} [NeZero D] {K Gadget : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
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
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation3 (prettyPrint := false) "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "M" => (C).machine
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
local notation3 (prettyPrint := false) "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local notation3 (prettyPrint := false) "net" => EnrichedTape.network (pins := pins) p fit position free count M leaf rfl q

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
local notation3 (prettyPrint := false) "B" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap

variable (arenaBase profileBits : ℕ)
local notation3 (prettyPrint := false) "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "task" => (SignedTaskArena.Layout.mk arena (cube.cubeID e) parameters)
variable (frame origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "charts" => fun u : Fin (R+1) =>
  reportLayout (task).before (task).after (frame u)
    (RoutingOutputs.controlsBase (origin u) (arena).cables cells (deliveries).entries ((R+1)*tiles))
    parameters.parameters parameters.siteWidth parameters.bodyCap (arena).stop

open VPVNP.BurstRAM RoutingISA.Transmission BorderVNP.Routing CellMacro.Generator
open FiniteEvaluator Cube.HostAddress Cube.Scatter Cube.NativeIntervals
open Packing.CellAddressCircuit Packing.CellAddressPhysical RoutingOutputs Packing.Directory
open Diagonal.ExternalSew.Fragments CompactMachine
open Cube.Tally Cube.Scatter.Assignment DiagonalTallyPacketEmit
open TeamContraction.JointHeader

local notation3 (prettyPrint := false) "privateRows" => NativeDemands.privatePair net cell edge port deliveries original live gap
local notation3 (prettyPrint := false) "liveRows" => NativeDemands.livePair net cell edge port deliveries original live gap
local notation3 (prettyPrint := false) "rosterOf" =>
  plan.signedReceivedRows p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits frame origin

local notation3 (prettyPrint := false) "sizes" => placedSize net (B).programs

local notation3 (prettyPrint := false) "packed" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap q

/-- A global cell is read on the same original selector that names its
team in the candidate's packet directory. -/
theorem reportHostTeam (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (c : Fin cells) :
    (((rosterOf) v).order.symm c).1=
      (B).owners v.1 ((packed).label c (BorderVNP.Cube.Physical.chosen cube.b cube.width v.1)) := by
  obtain ⟨⟨u,j⟩,rfl⟩ := ((rosterOf) v).order.surjective c
  rw [Equiv.symm_apply_apply]
  exact (plan.issuedReportRosterOwner p fit W position code sites edges ports table words good seeds free count
    pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v u j).symm

local notation3 (prettyPrint := false) "reader(" v ")" =>
  fun c : Fin cells => (B).owners v.1 ((packed).label c (BorderVNP.Cube.Physical.chosen cube.b cube.width v.1))

set_option maxHeartbeats 8500000 in
/-- On the selected W chart the reported team can be changed independently
while retaining an already verified physical joint host source and the same routed selector. -/
theorem liftHostSourceOneReport (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (input : Fin pins → Bool)
    (owned : BorderVNP.Cube.TeamRows.Returns (Fin (R+1)) arena rw) (u : Fin (R+1))
    (cut : ReportsThrough (owned.pub u) (owned.macros u) (owned.finalRegs u) (owned.output u))
    (sections : Fin (R+1) → OpenSuffix.Inputs) {before : BeforeTasks} {after : AfterTasks} {banks : CellBanks.Layout}
    {cursor : ReportCursor} {description : ℕ}
    (ready : ∀ t, OpenSuffix.Ready (sections t) (owned.pub t 0).val (readings (owned.output t)) rw)
    (opened : OpenSuffix.Placement (sections u) (task).cube before (owned.pub u 0).val (readings (owned.output u)))
    (alloc : ReportAllocation before after banks (charts u) (((rosterOf) v).cells u) cursor)
    (seed : PreparedReportInput (owned.pub u) cut.controls.val.2.2 (((rosterOf) v).cells u) cursor description)
    (start : banks.bankStart=(arena).cellBank) (distance : banks.stride=(arena).cellStride)
    (host : SourceWords net (B).cell (B).edgeID (B).portID hp.block
      (issuedReportFreeRoom (D:=D) (pins:=pins) (d:=d) p fit free) liveRows (arena).cellBank (arena).cellStride
      (freeBits G₁ input) (routedEnds net (B).cell (B).owners (B).slot v)
      (fun c => OpenSuffix.hostImage (owned.pub (reader(v) c) 0).val (readings (owned.output (reader(v) c))))) :
    ∃ memories : Fin (R+1) → Memory rw, memories u=cut.reports.val.2.2 ∧
      (∀ t, t≠u → readings (memories t)=OpenSuffix.hostImage (owned.pub t 0).val (readings (owned.output t))) ∧
      SourceWords net (B).cell (B).edgeID (B).portID hp.block
        (issuedReportFreeRoom (D:=D) (pins:=pins) (d:=d) p fit free) liveRows (arena).cellBank (arena).cellStride
        (freeBits G₁ input) (routedEnds net (B).cell (B).owners (B).slot v)
        (fun c => readings (memories (reader(v) c))) := by
  have widths := plan.signedReceivedRows_widths p fit W position code sites edges ports table words good seeds free count
    pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v
  have indices := plan.reportHostTeam p fit W position code sites edges ports table words good seeds free count
    pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v
  let home := fun t => OpenSuffix.hostImage (owned.pub t 0).val (readings (owned.output t))
  have source := host.reindexOwners home (fun c => (indices c).symm)
  obtain ⟨memories,atTeam,other,readback⟩ := ((rosterOf) v).sourceWords_one_report net (B).cell (B).edgeID (B).portID hp.block
    (issuedReportFreeRoom (D:=D) (pins:=pins) (d:=d) p fit free) liveRows (arena).cellBank (arena).cellStride
    (freeBits G₁ input) (routedEnds net (B).cell (B).owners (B).slot v) arena sections u cut
    (live_pair_slots net (B).cell (B).edgeID (B).portID original gap) ready opened alloc seed start distance
    (fun i => (widths u i).1.trans ((Packing.FinalReports.bank_sizes net (B).cell (fun t => ((B).programs t).program)
      (((rosterOf) v).order ⟨u,i⟩)).2.2)) source
  exact ⟨memories,atTeam,other,readback.reindexOwners (fun t => readings (memories t)) indices⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedReportPacking
section
/-! # The original signed history fits in its rounded physical cable blocks -/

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

variable {D m : ℕ} [NeZero D] {K Gadget : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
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
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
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

open BorderVNP.Cube (TableEntry)
open BorderVNP.Cube.Physical Packing.CellAddresses Packing.BottomReports
open BorderVNP.Packing.RoutingOutputs.NativeDemands
open RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep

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
variable (arenaBase profileBits : ℕ)
local notation3 (prettyPrint := false) "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
open Packing.CellAddressCircuit Packing.CellAddressPhysical RoutingOutputs Packing.Directory

local notation3 (prettyPrint := false) "allRows" => calibrated G₀ lit order position W code sites edges ports table words good
local notation3 (prettyPrint := false) "nativeRows" => NativeDemands.rows net cell edge port deliveries original live gap
local notation3 (prettyPrint := false) "receiver" => NativeDemands.receiver net cell edge port deliveries original live gap (allRows).choose
local notation3 (prettyPrint := false) "weights" => fun j : Fin (nativeRows).length => (nativeRows)[j.val].width
local notation3 (prettyPrint := false) "publicCodes" =>
  meanPackedLabel net cell receiver weights (List.finRange cells) cube.pred (BorderVNP.Cube.alphabet α (k+1)) hd

/-- The cell labels printed for the original history, using the widths
and receivers of its own delivered records. -/
noncomputable def issuedReportLabels : Fin cells → BorderVNP.Cube.Label (cube.pred+1) (BorderVNP.Cube.alphabet α (k+1)) :=
  publicCodes

local notation3 (prettyPrint := false) "labels" => plan.issuedReportLabels p fit W position code sites edges ports
  table words good free count hp q cube α ξ calibrated lit hd number parameters

/-- For each directed pair of chosen cell labels, the actual crossing widths
in sparse cable order fit in the allocated report blocks at this history. -/
theorem issuedReportPacking (j : BorderVNP.Cube.Label (cube.pred+1) (BorderVNP.Cube.alphabet α (k+1)) ×
    BorderVNP.Cube.Label (cube.pred+1) (BorderVNP.Cube.alphabet α (k+1))) :
    load (cablePair (NativeDemands.cableOrder net cell edge) (crossSrc net cell) (crossDst net cell) labels)
      (crossWidth net cell ∘ (NativeDemands.cableOrder net cell edge).symm) j ≤ (arena).header.blocks*(cube.h*cube.b) := by
  let capacity := (allRows).choose_spec q number edge port gap
  exact load_le_blocks (NativeDemands.cableOrder net cell edge) (crossSrc net cell) (crossDst net cell)
    (crossWidth net cell) publicCodes (fun e => e.property) ((Nat.cast_nonneg _).trans capacity.dataVolume)
    cube.block_pos (pow_pos hd _) (meanPackedLoads net cell receiver weights (List.finRange cells)
      (List.nodup_finRange cells) (by ext; simp) cube.pred (BorderVNP.Cube.alphabet α (k+1)) hd capacity).1 j

local notation3 (prettyPrint := false) "issuedB" => plan.signedCoreDirectory p fit W position code sites edges ports table
  words good seeds free count pos num hp q cube α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "cableCensus" =>
  (plan.signedReportArena_cables p fit W position code sites edges ports table words good seeds free count
    pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits).symm

/-- The physical opening of the selected sparse cable table uses the issued
slot of each crossing bit. Its owner labels are computed on the hardware's
own transported row and receiver tables. -/
theorem issuedOpeningSlots :
    let hardware := (issuedB).edgeID.trans (finCongr cableCensus).toEmbedding
    let rows := NativeDemands.rows net (issuedB).cell hardware (issuedB).portID deliveries original live gap
    let recv := NativeDemands.receiver net (issuedB).cell hardware (issuedB).portID deliveries original live gap
      (allRows).choose
    let label := meanPackedLabel net (issuedB).cell recv (fun i : Fin rows.length => rows[i.val].width)
      (List.finRange cells) cube.pred (BorderVNP.Cube.alphabet α (k+1)) hd
    let ord := NativeDemands.cableOrder net (issuedB).cell hardware
    ∃ pack : ∀ g, load (cablePair ord (crossSrc net (issuedB).cell) (crossDst net (issuedB).cell) label)
        (crossWidth net (issuedB).cell ∘ ord.symm) g ≤ (arena).header.blocks*(cube.h*cube.b),
      packedSlotEmbedding net (issuedB).cell ord label (arena).header.blocks (cube.h*cube.b) pack = (issuedB).slot := by
  let pack := plan.issuedReportPacking p fit W position code sites edges ports table words good free count hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits
  exact NativeDemands.existsOpenedSlot_cast_cables net cell edge cableCensus port deliveries original live gap
    (allRows).choose cube.pred (BorderVNP.Cube.alphabet α (k+1)) hd (arena).header.blocks (cube.h*cube.b)
    (issuedB).slot pack (plan.issuedReportSlot p fit W position code sites edges ports table words good seeds free count
      pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits pack)

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end
