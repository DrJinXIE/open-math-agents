-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0189
import OAI.Fused.W0191
import OAI.Fused.W0157
import OAI.Fused.W0033
import OAI.Fused.W0038
import OAI.Fused.W0193
import OAI.Fused.W0196
import OAI.Fused.W0188
import OAI.Fused.W0197

-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedSourceReadIssuance
section
/-! # Issuing the original selected prefix from its reported physical reads -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Evaluator RoutingISA.Transmission RoutingISA.Evaluator.SignedPrep
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment JointHeader PackedHistoryCircuit LocalRow Crossing
open DiagonalTallyPacketEmit FiniteEvaluator
open scoped BigOperators

variable {R r t d link inner n w volume : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (skeleton : WireLayout (R+1) r link) (header : List Bool) (task : SignedTaskArena.Layout)
    (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)
    (frame receivingBase : ℕ) (owner : ℕ → Fin (R+1)) (word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
    (pub : HeaderExterior skeleton header → Fin (R+1) → Arg → Word w)
    (mac : HeaderExterior skeleton header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior skeleton header → Fin (R+1) → Bank w) (mem : HeaderExterior skeleton header → Fin (R+1) → Memory w)
    {I : Type*} [Fintype I] (host : I → Fin task.cube.cells) (key : I ↪ ℕ) (sizes : I → ℕ)
    {dim : ℕ} {P A : Type} {bits : P → ℕ} [Fintype A] [Fintype P] (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells)
    (recv : A → Fin task.cube.cells) (amount : A → ℕ)

variable (positive : 0<task.cube.header.d)
open MotifBase MeanChoice GroupWeights
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open Diagonal.ExternalSew.Fragments
open Packing.BottomReports DiagonalTallyCellReports DiagonalTallyAllocation ReportDirectory
open RoutingISA.CompactMachine CellMacro.Generator ProcessorSlots JointHeader Physical.NativeLedger
open FiniteEvaluator Physical.NativeAssignments SignedTaskArena Packing.Inherited Packing.Inherited.Placement
local notation3 (prettyPrint := false) "label" => meanPackedLabel N cell recv amount (List.finRange task.cube.cells)
  task.cube.n task.cube.header.d positive

set_option quotPrecheck false
local notation "ar" => task.cube
local notation3 (prettyPrint := false) "decl" => Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) word.1))
  (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "grp" => declaredTeam ar decl label recv amount R
local notation3 (prettyPrint := false) "own" => greedyOwner R task.cube.b task.cube.s label recv amount
local notation "count" => (D.directory pp lp).length
local notation "total" => count+task.cube.header.d.choose 2
local notation "X" => HeaderExterior skeleton header
local notation3 (prettyPrint := false) "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation3 (prettyPrint := false) "BF" u => G.transferFrame u skeleton.header (dst u)

variable (wire : WireLayout (R+1) r link) (same : wire.header=skeleton.header)
local notation3 (prettyPrint := false) "back" => (HeaderExterior.changeLayout skeleton wire same header).symm


set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

local notation3 (prettyPrint := false) "atSite(" x "," u ")" => CandidateSite («X»:=volume) ar D pp lp word owner decl grp frame receivingBase
    (PL u) (G.processorFields u pin (Subtype.val x) (ib u) (hb u) (sb u)) (BF u) (guess u) (pub x u) (mac x u)
    (reg x u) (mem x u) host key sizes N cell recv amount

open RoutingISA.SignedTaskArena Physical.NativeLedger RoutingISA.Evaluator.SignedPrep
open DiagonalTallyCellReports

variable (arena : StartupArena)
    (headerData : PositiveFields task.cube.header.profile task.cube.n task.cube.header.d task.cube.header.cap
      task.cube.teams task.dim w) (claim : Fin (task.cube.teams*task.dim*w) → Bool)
    (previous : Fin 81 → VPVNP.BurstRAM.Word w) (origin fresh geomGates outputs field off ell literalCtl : ℕ)
    (fixed : Routing.Block (R+1))
    (F : PreparationFrame G wire task.cube (Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) word.1)) (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (word.2 p j))) header pin (pub ∘ (HeaderExterior.changeLayout skeleton wire same header).symm) (mac ∘ (HeaderExterior.changeLayout skeleton wire same header).symm) (reg ∘ (HeaderExterior.changeLayout skeleton wire same header).symm) (mem ∘ (HeaderExterior.changeLayout skeleton wire same header).symm))
    (origins : Fin (R+1) → ℕ)
    {cb lb widthO outCount ns np : ℕ} {σ : Type} [Fintype σ] (progState : N.Site → Packing.Inherited.Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin np)
    (geom : Fields ns task.cube.cables np task.cube.cells cb lb widthO σ)
    (geometryInput : HeaderExterior wire header → Fin (R+1) → σ → Bool)
    (original : Fin D.entries → N.Site) (live : Fin (D.teams*D.sites) → P)
    (reportHost : Fin D.entries → Fin task.cube.cells) (hdr : Fin D.entries → BundleHeader)
    (body factors : Fin D.entries → List CellSparse.Factor) {b gap : ℕ}
    (slot : LiveBit N cell ↪ Slot task.cube.n task.cube.header.d task.cube.header.blocks (task.cube.h*task.cube.b))

local notation3 (prettyPrint := false) "frozen" => fun j : Fin D.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false)
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origins u) task.cube.cables task.cube.cells D.entries (D.teams*D.sites)
local notation3 (prettyPrint := false) "report(" x "," u ")" => reportLayout task.before task.after x (ctl(u)) task.p.parameters task.p.siteWidth task.p.bodyCap task.cube.stop
local notation3 (prettyPrint := false) "source" => routedSourceReports task.cube N cell own slot label
  (fun u => report(frame,u)) reportHost frozen (fun c => suppliedSize N (fun v => (cell v).val) c)
  (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((progState v).size)))

variable (builders : F.Builders fixed task.id (greedyOwner R task.cube.b task.cube.s (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive) recv amount)) (agree : F.SourceAgreement fixed (routedSourceReports task.cube N cell (greedyOwner R task.cube.b task.cube.s (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive) recv amount) slot (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive)
    (fun u : Fin (R+1) => reportLayout task.before task.after frame (controlsBase (origins u) task.cube.cables task.cube.cells D.entries (D.teams*D.sites)) task.p.parameters task.p.siteWidth task.p.bodyCap task.cube.stop) reportHost (fun j : Fin D.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false))
    (fun c => suppliedSize N (fun v => (cell v).val) c) (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((progState v).size)))) builders)
  (q : {v : Declared task.cube (greedyOwner R task.cube.b task.cube.s (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive) recv amount) (Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) word.1)) (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (word.2 p j))) // (routedSourceReports task.cube N cell (greedyOwner R task.cube.b task.cube.s (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive) recv amount) slot (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive)
    (fun u : Fin (R+1) => reportLayout task.before task.after frame (controlsBase (origins u) task.cube.cables task.cube.cells D.entries (D.teams*D.sites)) task.p.parameters task.p.siteWidth task.p.bodyCap task.cube.stop) reportHost (fun j : Fin D.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false))
    (fun c => suppliedSize N (fun v => (cell v).val) c) (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((progState v).size)))).pins v.val}) (reports : (routedSourceReports task.cube N cell (greedyOwner R task.cube.b task.cube.s (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive) recv amount) slot (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d positive)
    (fun u : Fin (R+1) => reportLayout task.before task.after frame (controlsBase (origins u) task.cube.cables task.cube.cells D.entries (D.teams*D.sites)) task.p.parameters task.p.siteWidth task.p.bodyCap task.cube.stop) reportHost (fun j : Fin D.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false))
    (fun c => suppliedSize N (fun v => (cell v).val) c) (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((progState v).size)))).actual q.val.val)

local notation3 (prettyPrint := false) "packet" => headerData.withSubtotals claim
local notation3 (prettyPrint := false) "rawBase" => rawAddress arena task.cube.header.profile task.cube.n
  task.cube.header.d task.cube.header.cap
local notation3 (prettyPrint := false) "old(" u ")" => routingExtension (task.extension rawBase (Fin.val u) w previous)
  D origin task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "payload" => declaredWords ar own decl q.val
local notation3 (prettyPrint := false) "replayed" => F.replay fixed payload
local notation3 (prettyPrint := false) "full" => (F.sourceEquiv fixed source builders agree).symm ⟨q,reports⟩
local notation3 (prettyPrint := false) "vis" => fun u => (visitsEquiv task.id ((pub ∘ back) full.1 u)
  ((mac ∘ back) full.1 u) ((reg ∘ back) full.1 u) ((mem ∘ back) full.1 u)).symm (full.2 u)
variable (T : PositiveTeam task.id SparseExterior.driver n w) (pr : T.Prefix)
local notation3 (prettyPrint := false) "orig" => prefixVisits T pr
local notation3 (prettyPrint := false) "fr" => (T.pub 0).val
local notation3 (prettyPrint := false) "tables(" u ")" => bases (origins u) task.cube.cables task.cube.cells D.entries
local notation3 (prettyPrint := false) "frameCast(" u "," h ")" => congrArg (fun v => report(v,u)) h
local notation3 (prettyPrint := false) "ownedBy(" eqn ")" => (finCongr eqn) ∘ own q.val.val.1
local notation3 (prettyPrint := false) "observedPath(" programs "," hidden ")" => rawPath N cell edgeID programs own q.val.val hidden

set_option maxRecDepth 9000
set_option maxHeartbeats 4000000


/-- Issue the original prefix using the returned bank, memory and both actual
costs at the selected site. The frame's site table and writer projection are
the same ones carrying its checked sparse reports. -/
theorem PreparationFrame.SelectedLookupSites.issueSourcePrefixAtFrameOfReads
    {evidence : ∀ x : HeaderExterior skeleton header, (u : Fin (R+1)) → atSite(x,u) → Prop}
    (chosen : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase
      owner word pub mac reg mem host key sizes N cell label recv amount wire same evidence)
    (snapshots : ∀ x u, ∃ (after : RoutingISA.Bank w) (memory : Memory w) (before elapsed : ℕ),
      (chosen.site x u).OnReturn old(u) fresh geomGates outputs field off ell literalCtl (List.ofFn (packet).profile)
        (DiagonalTallyRAM.broadcast w (packet).rawCounts) 0 after memory before elapsed)
    (reached : F.CandidateReportsOnReplay (G:=G) (L:=wire) (header:=header) (pin:=pin) (d:=D) (pp:=pp) (lp:=lp)
      (pub:=pub ∘ back) (mac:=mac ∘ back) (reg:=reg ∘ back) (mem:=mem ∘ back)
      (initialBase:=frame) (receiving:=receivingBase) (pins:=fun j => PL j)
      (fields:=fun y j => G.processorFields j pin (back y).val (ib j) (hb j) (sb j))
      (bf:=fun j => BF j) (guess:=guess) (resides:=host) (key:=key) (sizes:=sizes)
      (representative:=owner) (group:=grp) (b:=b) (gap:=gap) (outputs:=outCount) fixed task N cell recv amount word
      positive (fun x u => chosen.site (back x) u) (task.lookupFrame 0) (D.directory pp lp).length origins
      progState siteID edgeID portID geom geometryInput original live reportHost hdr body factors slot)
    (cube : word=(packet).cube) (valid : declarationInRange word) (baseRoom : frame=arena.frame)
    (values : CubeConstants.valueBound task.id<2^w) (cubeRoom : task.cube.ReplayRoom w frame)
    (u : Fin (R+1)) (teamCount : task.cube.teams=R+1)
    (dest : dst u=arena.broadcastBase)
    (programs : Site.Programs N)
    (hidden : (c : Fin task.cube.cells) → Fin (externalBase N cell c (placedSize N programs)) → Bool)
    (gid : TableEntry task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s → Fin task.p.report.gadgets)
    (ids : ∀ e,task.id e=(gid e).val)
    (atFrame : frame=fr) (r : ReceivedRows (fun _ : Fin task.cube.teams => report(frame,u)) task.cube.cells)
    (proposed : ∀ k, ReportAssignments (r.cells k))
    (axis : Fin (task.cube.n+1))
    (allocated :
      ReportAllocation task.before task.after (task.cube.cellWriter fr (ctl(u)) axis) (report(fr,u))
        ((r.atLayout (frameCast(u,atFrame))).cells (finCongr teamCount.symm u)) task.after.reportCursor ∧
      ∀ c ∈ (r.atLayout (frameCast(u,atFrame))).cells (finCongr teamCount.symm u),
        ∀ b∈c.bundles, ∀ g∈b.positions, g.parameter<2^w ∧ g.place<w)
    (query guesses gates : ℕ)
    (addresses : task.FinishAddresses (arena) (ctl(u)) task.cube.header.profile task.cube.n task.cube.header.d
      task.cube.header.cap w w query guesses gates)
    (returned : ∃ cur descriptor, Nonempty (ReportArgumentCut (orig).reports
      ((r.assignmentsAtLayout (frameCast(u,atFrame)) proposed) (finCongr teamCount.symm u)) cur descriptor))
    (roster : let parts := (ScheduleClock.argumentVisitsEquiv T.pub (install SparseExterior.driver n T.routines)
      (orig).reports.val.2.1 (orig).reports.val.2.2).symm (orig).arguments
      ∃ (Orig : Type) (patch : ℕ → CellPacket.Placed Orig) (locations : ℕ → ℕ) (extras : ℕ → List CellSparse.Record)
        (geometryInput : ScheduleClock.SparseCallInput T.pub parts.2.1.val.2.2),
        ScheduleClock.ProducedRoster task (task.controlRows u.val fr (tables(u)).ends (ctl(u)) (tables(u)).livePairs
          (D.teams*D.sites)) (readings parts.1.val.2.2) patch locations extras geometryInput)
    (cap : D.candidates ≤ task.cube.maxRows)
    (issued : (Arg → Word w) × List (TeamRAM.Event w) × RoutingISA.Bank w × Memory w)
    (identified : issued=F.sourceOwnedAt fixed source builders agree q reports u) :
    RegisteredOriginalPrefix (T.pub,(orig).owned.val) issued
      (OriginalPrefixRun task headerData gid (ownedBy(teamCount.symm)) (observedPath(programs,hidden)) frame (ctl(u))
      task.p.siteWidth task.p.bodyCap (fun _ => arena) r (finCongr teamCount.symm u) T pr proposed claim) := by
  let Snapshot := (RoutingISA.Bank w × Memory w) × ℕ × ℕ
  let snap (_ : HeaderExterior skeleton header) (_ : Fin (R+1)) (a : Snapshot) := a.1
  let charge (_ : HeaderExterior skeleton header) (_ : Fin (R+1)) (a : Snapshot) := a.2
  let tail (x : HeaderExterior skeleton header) (u : Fin (R+1)) (_ : atSite(x,u)) (_ : Snapshot) := True
  let copied : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase
      owner word pub mac reg mem host key sizes N cell label recv amount wire same (fun x u site =>
        ∃ trace : Snapshot, site.OnReturn old(u) fresh geomGates outputs field off ell literalCtl (List.ofFn (packet).profile)
          (DiagonalTallyRAM.broadcast w (packet).rawCounts) 0 (snap x u trace).1 (snap x u trace).2
          (charge x u trace).1 (charge x u trace).2 ∧ tail x u site trace) := by
    refine ⟨chosen.site,?_,chosen.projection⟩
    intro x u
    obtain ⟨after,memory,before,elapsed,trace⟩ := snapshots x u
    exact ⟨((after,memory),before,elapsed),trace,True.intro⟩
  exact PreparationFrame.SelectedLookupSites.issueSourcePrefixAtFrame G skeleton header task D pp lp pin guess
    dst ib hb sb frame receivingBase owner word pub mac reg mem host key sizes N cell recv amount positive
    wire same arena headerData claim previous origin fresh geomGates outputs field off ell literalCtl fixed F
    origins progState siteID edgeID portID geom geometryInput original live reportHost hdr body factors slot
    builders agree q reports T pr snap charge tail copied reached cube valid baseRoom values cubeRoom u teamCount
    dest programs hidden gid ids atFrame r proposed axis allocated query guesses gates addresses returned roster cap
    issued identified

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalSnapshotPlannerTerm
section
/-! # Reading a selected return at the planner layout -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term TeamContraction RoutingISA.Evaluator.SignedPrep

/-- Transport the old extension word (field 35) through the installed layout
equality. Every other field, including the final four witnesses, comes from the
same return. -/
private def snapshotAtPlanner (wanted observed returned plannerEq : Expr) : MetaM Expr := do
  let fields := observed.getAppArgs
  unless observed.isAppOfArity ``CandidateSite.OnReturn 50 do
    throwError "expected the original physical return"

  let mut goal := wanted
  let mut constructors := #[]
  for witness in fields.extract 46 50 do
    let some ex ← whnfUntil goal ``Exists | throwError "expected four physical snapshot witnesses"
    let #[type,predicate] := ex.getAppArgs | throwError "unexpected snapshot existential"
    constructors := constructors.push (mkApp3 (mkConst ``Exists.intro ex.getAppFn.constLevels!) type predicate witness)
    goal := predicate.beta #[witness]

  let some target ← whnfUntil goal ``CandidateSite.OnReturn | throwError "expected the planner return"
  let anchor ← mkFreshExprMVar (mkConst ``True)
  let old := fields[35]!
  let change ← anchor.mvarId!.rewrite old plannerEq
  unless change.mvarIds.isEmpty do throwError "expected a fully applied layout equality"
  let family ← withLocalDeclD `old (← inferType old) fun word =>
    mkLambdaFVars #[word] (mkAppN observed.getAppFn (fields.set! 35 word))
  let same ← mkCongrArg family change.eqProof
  if target.hasMVar then
    unless ← isDefEq (mkAppN observed.getAppFn (fields.set! 35 change.eNew)) target do
      throwError "the rewritten return does not identify the planner snapshot"
  let transported := mkApp4 (mkConst ``Eq.mp [.zero]) observed target same returned
  return constructors.foldr (fun ctor proof => mkApp ctor proof) transported

/-- Given selected lookup sites and the calendar's layout equality, supply the
actual register bank, memory, and two costs required by their planner snapshot. -/
elab "actualSnapshotWithPlannerEq% " chosen:term:max ", " alignment:term:max : term <= wanted => do
  let chosen ← elabTerm chosen none
  let plannerEq ← elabTerm alignment none
  let some sites ← whnfUntil (← inferType chosen) ``PreparationFrame.SelectedLookupSites
    | throwError "expected the selected lookup sites"
  let evidence := sites.getAppArgs.back!
  forallBoundedTelescope wanted (some 2) fun point goal => do
    unless point.size == 2 do throwError "expected an exterior and a team"
    let site := mkAppN (mkProj ``PreparationFrame.SelectedLookupSites 0 chosen) point
    let attained := mkAppN (mkProj ``PreparationFrame.SelectedLookupSites 1 chosen) point
    let some ex ← whnfUntil (mkAppN evidence (point.push site)) ``Exists
      | throwError "expected the trace attained at the selected site"
    let #[traceType,predicate] := ex.getAppArgs | throwError "unexpected attained trace"
    let levels := ex.getAppFn.constLevels!
    withLetDecl `attained ex attained fun found => do
      let witness := mkApp3 (mkConst ``Classical.choose levels) traceType predicate found
      withLetDecl `trace traceType witness fun trace => do
        let some both ← whnfUntil (predicate.beta #[trace]) ``And
          | throwError "expected the selected return and its accompanying observations"
        let #[first,rest] := both.getAppArgs | throwError "unexpected trace observations"
        let some observed ← whnfUntil first ``CandidateSite.OnReturn | throwError "expected the attained physical return"
        let facts := mkApp3 (mkConst ``Classical.choose_spec levels) traceType predicate found
        let returned := mkApp3 (mkConst ``And.left) first rest facts
        let result ← snapshotAtPlanner goal observed returned plannerEq
        mkLambdaFVars point (← mkLetFVars #[found,trace] result (generalizeNondepLet := false))

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalActualNativeSourceIssuanceTerm
section
/-! # Issuance from a returned native source

The selected lookup, replay, source equality and private return carry the
coordinates of the issuer. Read the coordinates from those records together
so that the returned bank, memory and two costs belong to the same trace.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term TeamContraction PackedHistoryCircuit
open RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep

private abbrev SourceArguments := Std.HashMap FVarId Expr

private def headed (term : Expr) (name : Name) : MetaM Expr := do
  let some result ← whnfUntil term name | throwError "expected {name} in the native issuance"
  return result

/-- Match the parameters of two applications of the same declaration. Some
parameters, such as the report label, are computed expressions and are read
from their own record instead. -/
private def readArguments (known : SourceArguments) (pattern actual : Expr)
    (head : Name) : MetaM SourceArguments := do
  let formals := (← headed pattern head).getAppArgs
  let values := (← headed actual head).getAppArgs
  unless formals.size == values.size do throwError "incompatible {head} applications"
  let mut result := known
  for (formal,value) in formals.zip values do
    if formal.isFVar && !result.contains formal.fvarId! then
      result := result.insert formal.fvarId! value
  return result

private def findArgument (args : Array Expr) (name : Name) : MetaM Expr := do
  let some field ← args.findM? fun x => return (← x.fvarId!.getUserName) == name
    | throwError "unknown native issuance parameter {name}"
  return field

private def atParameter (application : Expr) (field : Name) : MetaM Expr := do
  let args := application.getAppArgs
  forallTelescope (← inferType application.getAppFn) fun formals _ => do
    let some i ← formals.findIdxM? fun x => return (← x.fvarId!.getUserName) == field
      | throwError "unknown {field} in {application.getAppFn.constName?}"
    unless i < args.size do throwError "unsaturated native source record"
    return args[i]!

/-- The nine words shared across the lookups occur in the site's attained
snapshot. The original extension contains the previous word bank and the
geometry destination. -/
private def setupWords (lookup : Expr) : MetaM (Array (Name × Expr)) := do
  let evidence := lookup.getAppArgs.back!
  forallBoundedTelescope (← inferType evidence) (some 3) fun site _ => do
    let reached ← headed (mkAppN evidence site) ``Exists
    withLocalDeclD `trace reached.getAppArgs[0]! fun trace => do
      let seen ← headed (mkApp reached.getAppArgs[1]! trace) ``And
      let snapshot ← headed seen.getAppArgs[0]! ``CandidateSite.OnReturn
      let old ← headed (← atParameter snapshot `old) ``routingExtension
      let extension ← headed (← atParameter old `old) ``RoutingISA.SignedTaskArena.Layout.extension
      let mut words := #[(`previous, extension.getAppArgs.back!), (`origin, ← atParameter old `origin)]
      for (parameter,source) in #[(`fresh,`fresh), (`geomGates,`gates), (`outputs,`outputs),
          (`field,`width), (`off,`off), (`ell,`ell), (`literalCtl,`controls)] do
        words := words.push (parameter, ← atParameter snapshot source)
      let bound := (site.push trace).map (·.fvarId!)
      for (_,word) in words do
        let free := (collectFVars {} word).fvarSet
        if bound.any (fun x => free.contains x) then throwError "a setup word varies across the selected sites"
      return words

private def checkedWord (lookup : Expr) : MetaM Expr := do
  let word ← atParameter lookup `word
  let value ← withReducible <| whnfHeadPred word fun e =>
    pure (match e with | .proj ``Subtype 0 _ => false | _ => !e.isAppOf ``Subtype.val)
  match value with
  | .proj ``Subtype 0 checked => return mkProj ``Subtype 1 checked
  | e =>
    unless e.isAppOfArity ``Subtype.val 3 do throwError "expected the value of the checked declaration"
    return mkProj ``Subtype 1 e.getAppArgs.back!

/-- Supply the native original-prefix issuer at its actual registered target.
The arguments are the selected site, its checked replay, the original source
identity, its report observation, the funded roster, the seven numerical
issuance facts, the finite axis, the returned frame equality and the planner
layout equality. The claim and proposed reports come from the goal. -/
elab "exactNativeSourceIssuance% " site:term:max ", " replay:term:max ", " source:term:max ", "
    observed:term:max ", " funded:term:max ", " numbers:term:max ", " coordinate:term:max ", "
    atFrame:term:max ", " layout:term:max : term <= wanted => do
  let chosen ← elabTerm site none
  let reached ← elabTerm replay none
  let identity ← elabTerm source none
  let observation ← elabTerm observed none
  let roster ← elabTerm funded none
  let facts ← elabTerm numbers none
  let axis ← elabTerm coordinate none
  let frame ← elabTerm atFrame none
  let selected ← headed (← inferType chosen) ``PreparationFrame.SelectedLookupSites
  let registered ← headed wanted ``RegisteredOriginalPrefix
  let returnType ← headed registered.getAppArgs.back! ``Cube.Physical.NativeLedger.OriginalPrefixRun
  let numerical := fun (i : Nat) =>
    let tail := (List.range i).foldl (fun term _ => mkProj ``And 1 term) facts
    if i < 6 then mkProj ``And 0 tail else tail
  let addresses := numerical 2
  let allocated := numerical 0
  let marks := numerical 1
  let marked := mkApp4 (mkConst ``And.intro) (← inferType allocated) (← inferType marks) allocated marks
  let issuerName := ``PreparationFrame.SelectedLookupSites.issueSourcePrefixAtFrameOfReads
  let info ← getConstInfo issuerName
  let level :: _ := selected.getAppFn.constLevels! | throwError "missing the selected-site universe"
  let issuerType := info.type.instantiateLevelParams info.levelParams [level]
  let ordered ← forallTelescope issuerType fun parameters target => do
    let formal := findArgument parameters
    let mut known : SourceArguments := {}
    for (parameter,actual,head) in #[
        (`chosen,chosen,``PreparationFrame.SelectedLookupSites),
        (`reached,reached,``PreparationFrame.CandidateReportsOnReplay),
        (`addresses,addresses,``RoutingISA.SignedTaskArena.Layout.FinishAddresses)] do
      known ← readArguments known (← inferType (← formal parameter)) (← inferType actual) head
    let left ← headed (← inferType (← formal `identified)) ``Eq
    let right ← headed (← inferType identity) ``Eq
    known ← readArguments known left right ``Eq
    known ← readArguments known left.getAppArgs.back! right.getAppArgs.back! ``PreparationFrame.sourceOwnedAt
    let goal ← headed target ``RegisteredOriginalPrefix
    let original ← headed goal.getAppArgs.back! ``Cube.Physical.NativeLedger.OriginalPrefixRun
    known ← readArguments known original returnType ``Cube.Physical.NativeLedger.OriginalPrefixRun
    known ← readArguments known (← atParameter original `a) (← atParameter returnType `a)
      ``Cube.Physical.NativeAssignments.rawPath
    let explicit := (← setupWords selected) ++ #[
      (`chosen,chosen), (`reached,reached), (`identified,identity), (`returned,observation),
      (`roster,roster), (`axis,axis), (`atFrame,frame), (`valid,← checkedWord selected),
      (`addresses,addresses), (`allocated,marked), (`values,numerical 3), (`cubeRoom,numerical 4),
      (`cap,numerical 5), (`ids,numerical 6)]
    for (key,val) in explicit do known := known.insert (← formal key).fvarId! val
    parameters.mapM fun param => do
      return (← param.fvarId!.getUserName, known[param.fvarId!]?)
  -- Elaborate the caller's snapshot in the original local context.
  let mut args := #[]
  let mut remaining := issuerType
  for (name,value) in ordered do
    let arg ← match value with
    | some term => pure term
    | none =>
      let domain := remaining.bindingDomain!.instantiateRev args
      if name == `snapshots then
        elabTermEnsuringType (← `(actualSnapshotWithPlannerEq% $site, $layout)) domain
      else if #[`cube,`baseRoom,`teamCount,`dest].contains name then
        let eqn ← headed domain ``Eq
        mkEqRefl eqn.getAppArgs[1]!
      else throwError "missing native issuance parameter {name}"
    args := args.push arg
    remaining := remaining.bindingBody!
  return mkAppN (mkConst issuerName [level]) args

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarSourceCellMarks
section
/-! # Original marked report operands on the selected calendar's word size -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding RoutingISA.Pins VPVNP.BurstRAM RoutingISA.CompactMachine TeamSite
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 7000
set_option maxHeartbeats 1900000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

local notation "r₁" => stretch b.ρ (l+1)
local notation "size₁" => stretch b.σ (l+1)
local notation "R₁" => b.physical.teamsPred (l+1)
local notation "w₁" => b.physical.word (l+1)
local notation "ξ₁" => (scales.τ:ℝ)/5
local notation "ℓ₁" => TeamScales.link (ξ₁) (R₁+1) (l+1)
local notation "ec₁" => Wires.sortExponent (block (ξ₁) (l+1))
local notation "budget₁" => adv (adviceScale b.σ b.ρ (l+1))
local notation "pins₁" => (pairedTableParameters (l+1) (size₁)+2)*(budget₁+6)
local notation "d₁" => CoverScale.initialDepth (Cube D) (r₁) (l+1)-1
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes (d₁)
local notation3 (prettyPrint := false) "geo₁" => cal.sites.choose
local notation3 (prettyPrint := false) "prog₁" => cube.signedSiteProgram paid
local notation "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)
local notation "extra₁" => setupWidth (w₁+1) (l+1)+(prefixCapacity (r₁) 32 64 (w₁) (l+1)+1+a₁)
local notation3 (prettyPrint := false) "tape₁" => tapeTemplate (R:=R₁) (r:=r₁) (link:=ℓ₁) (regs:=64) (w:=w₁)
  (e:=ec₁) (width:=w₁+1) (k:=l) (a:=extra₁) (prog₁) (geo₁).fits (pins₁)

variable (grid : LocatedSignedGridAt cube b header (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local notation "T₁" => epochs scales.τ (l+1)
local notation "copies₁" => TeamScales.width (l+1) scales.α

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

open Packing.BottomReports DiagonalTallyCellReports

local notation3 (prettyPrint := false) "trueTask" => cal.frozenTask grid qpos position chart reader chargeFit

include grid qpos chart reader chargeFit in
/-- Every parameter and every shift in the original source bundles is
addressable on the selected physical machine. This holds on arbitrary
retained banks, including the report rows of an unsuccessful proposal. -/
theorem SignedCalendarAt.frozenSourceCells_marks
    {bundles sites edges ports chans bins cells : ℕ}
    (original : Fin bundles ≃ Fin ((fan S)^T₁) × (Fin axes → Deck (d₁+2)))
    (siteID : (cal.frozenWitness.routedFine position).Site ↪ Fin sites)
    (edgeID : (cal.frozenWitness.routedFine position).Edge ↪ Fin edges)
    (portID : Fin r₁ × Fin (publicWidth tape₁) ↪ Fin ports)
    (channels : ((Fin axes → Deck (d₁+2)) × Direction axes) ↪ Fin chans)
    (groups : Fin tiles ↪ Fin bins) (slot base : Fin bundles → ℕ) (bank : Fin bundles → ℕ → Bool)
    (L : ReportLayout) (home : Fin bundles → Fin cells) (team : ℕ)
    (owner external supply privateWidth : ℕ → ℕ) (digits : ℕ → Fin L.gadgets → Fin L.countWidth → Bool) :
    let payload := cal.frozenWitness.retainedBundle (copies:=copies₁) position original
      (ParseTable.signedLiteralCode (s:=size₁) ord) siteID edgeID portID channels groups slot base bank
    ∀ row∈ReportDirectory.sourceCells L home payload team owner external supply privateWidth digits,
      ∀ bundle∈row.bundles, ∀ mark∈bundle.positions, mark.parameter<2^w₁ ∧ mark.place<w₁ := by
  intro payload
  apply ReportDirectory.sourceCells_marks
  have high := (cal.frozenTask_room grid qpos position chart reader chargeFit).2.1
  have dim := ((trueTask).finish_word_room high).2.1
  have labels : Branch.pairedTableParameters (l+1) size₁ ≤ 2^w₁ := (Nat.le_add_right ..).trans dim.le
  have width : logWidth r₁ (l+1) ≤ w₁ := Nat.le_self_pow (by omega : E+2≠0) _
  intro j
  exact cal.frozenWitness.seedReport_marks position (ParseTable.signedLiteralCode (s:=size₁) ord)
    siteID edgeID portID (original j).2 (stretch_one b.ρ (l+1)) width
    (fun s => (ParseTable.numberedLabelEquiv ord l size₁ s).isLt.trans_le labels)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedSubstantiatedRequest
section
/-! # The completion statement at a fixed original source and layout -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments BorderVNP.Cube
open Branch ResidueBox ResidueIndex ResiduePins
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
-- These local notations are also used in later section-variable types.
set_option hygiene false
set_option Elab.async false
set_option maxHeartbeats 2400000
attribute [local irreducible] Nat.clog
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K F : Type} [Field K] [Field F] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pin link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work) (cube : FixedCube F) (φ : F →+* K)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) {qchar : ℕ}
    {common : CommonField e (φ ∘ cube.table) qchar k s ord} (chart : AdvisedBranch common)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local notation3 (prettyPrint := false) "pins" => (pairedTableParameters (k+1) s+2)*pin
local notation3 (prettyPrint := false) "scalarIDs" => e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "code" => (ParseTable.numberedLabelEquiv ord k s).toEmbedding.trans Fin.valEmbedding
local notation3 (prettyPrint := false) "num" => (Fintype.equivFin (scalarIDs)).toEmbedding.trans Fin.valEmbedding
local notation3 (prettyPrint := false) "axes" => Fintype.card (Cube D)
local notation3 (prettyPrint := false) "tiles" => GridHosts.tileCount axes d
local notation3 (prettyPrint := false) "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d order position copies).Tables K)
local notation3 (prettyPrint := false) "M" => plan.compiled.machine
local notation3 (prettyPrint := false) "mass" => initialMass (D:=D) (k+1) r d copies header
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := 60*logWidth r (k+1)) (boundaryBudget S mass)
variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
local notation3 (prettyPrint := false) "Hist" => (packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).Index
variable (hp : (fieldSewParams (SewnTape.wiring p fit free ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d).Valid)
    (α ξ : ℝ) (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)
    (reportArena : RoutingISA.CubeArena.Layout) (dirs : RoutingISA.SignedTaskArena.GeometryDirectories)
    (bundles marked expBits reportWord headerSize body : ℕ)
local notation3 (prettyPrint := false) "params" => RoutingISA.SignedTaskArena.physicalParameters reportArena dirs
  (k+1) bundles marked (pairedTableParameters (k+1) s) expBits (Fintype.card (scalarIDs)) reportWord headerSize body
local notation3 (prettyPrint := false) "gap" => (params).privateGap

attribute [local instance] selectedBatchFinite

local notation3 (prettyPrint := false) "banks" => canonicalBank (G := G₁) hp.block (GridHosts.gridRoom G₁ Fintype.card_pos)
local notation3 (prettyPrint := false) "dir" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count Sum.inl num hp


open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CellMacro.Generator TeamContraction.JointHeader TeamContraction.ProcessorSlots
open BorderVNP.Epoch.Round

variable {extra phase deg Q scaleA scaleB scaleJ : ℕ} (scales : EpochScales S (cube.pred+1) extra)
    (b : JointSchedule.{0} scales (phase+1) deg Q scaleA scaleB scaleJ)
    (room : ReaderTallyInputsAt cube b (k+1)) (batchEq : r=stretch b.ρ (k+1)) (stateEq : s=stretch b.σ (k+1))
    (teamsEq : R=b.physical.teamsPred (k+1)) (alpha : α=scales.α) (fraction : ξ=(scales.τ:ℝ)/5)
    (fields : RecordData (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))
      d order position copies table words).pack.layout) {startCap : ℕ}
    (cover : (CoverScale.sites (Cube D) (d+1):ℝ) ≤ r*((k+1:ℕ):ℝ)^(9/10:ℝ))
    (small : 1+startCap ≤ TeamScales.width (k+1) (1/2:ℝ))
    (bound : PhysicalEpochs.SiteCap (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))
      d order position copies table words).route fields true startCap) (time : T≤epochs scales.τ (k+1))
    {reserve groups capacity : ℕ}
    {gen : CellMacro.Generator.Fragment IO}
    {digits : ℕ}
    (X : UncheckedCandidate (cube.cubeID e) gen (k+1) (b.physical.word (k+1)) (R+1)
      (pairedTableParameters (k+1) s + Fintype.card (e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      digits)
    (hdr : PositiveFields reserve cube.pred groups capacity (R+1)
      (pairedTableParameters (k+1) s + Fintype.card (e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      digits)
    (startup : Fin (R+1) → StartupArena)

variable (arenaBase profileBits : ℕ) (frame origin : ℕ)
local notation3 (prettyPrint := false) "charge" => S.publicProgramFactor^T*initialMass (D:=D) (k+1) r d copies header
local notation3 (prettyPrint := false) "seedCap" => DeckGrid.seedBoxCapacity (k+1) r axes d (Fintype.card (DeckGrid.Direction axes))
local notation3 (prettyPrint := false) "mark" => signedMarkedLimit copies seedCap
  ((birthWordCoefficient e+8)*(Packing.BankCharges.bound e+1)*(S.populationFactor+2)) charge
local notation3 (prettyPrint := false) "prRows" => 16*(e.count+1)
local notation3 (prettyPrint := false) "fifth" => TeamScales.width (k+1) (1/5)
local notation3 (prettyPrint := false) "fourth" => TeamScales.width (k+1) (1/4)
local notation3 (prettyPrint := false) "Bq" q => dir q cube α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "selectedCells" q => signedAssignedCells plan p fit W position code sites edges ports table words good seeds
  free count Sum.inl num hp q cube α ξ calibrated lit hd number params arenaBase profileBits (fun _ => frame) (fun _ => origin)

open Packing.DeckGrid Packing.RoutingOutputs.NativeDemands
local notation3 (prettyPrint := false) "seedBlock" => GridHosts.inputBlockWidth r (k+1) axes d
local notation3 (prettyPrint := false) "desc" => seedDescriptionWidth (k+1) r axes d (header*logWidth r (k+1)) (BottomGridBank.bodyBudget seedCap)
local notation3 (prettyPrint := false) "deliveries" => freeDirectory R r ((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))
  link tiles seedBlock ((fan S)^T*tiles) desc
local notation3 (prettyPrint := false) "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "theTask" => SignedTaskArena.Layout.mk arena (cube.cubeID e) params

variable (digitsEq : digits=b.physical.tally (k+1))
    (hm : 0 < m) (hr : 0 < r) (short : GridHosts.inputBlockWidth r (k+1) axes d ≤ link)
    (gpos : 0<(params).report.gadgets) (fits : ∀ z : e.Entry,(num (Sum.inl z))≤(params).report.gadgets-1)
    {cost breadth exponent steps : ℕ}
    (scale : SignedReceivedScale fifth fourth (params).report.countWidth (params).report.gadgets charge
      (max (tableLimit e) (max 8 seedCap)) mark (cost*(logWidth r (k+1)+1)^exponent))
    (scheduled : PrivateCellBudgetAt 3076 (tableLimit e) (breadth+10) (steps+1) prRows cost exponent (k+1) r)
    (idBound : ((params).report.gadgets-1).size+1≤breadth*(logWidth r (k+1)+1)^steps)
    (wordEq : (params).report.countWidth=b.physical.word (k+1))
    (raw : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) (q : Hist)
    (v : {v : (Bq q).Route cube.width × (Bq q).Bank // (Bq q).Guard (banks raw) v})
    (same : X.UsesRows ((selectedCells q) (banks raw) v.val (Bq q).owner))
    (pubFrame : ∀ (ok : ∀ u c,c∈X.assigned u → c.Passing (b.physical.word (k+1)) (k+1)) cc t,
      frame=((X.team (DiagonalTallyCellReports.canonicalReports X.assigned ok) cc t).pub 0).val)
    (installed : SignedTaskArena.Layout) (layoutEq : installed=theTask)

set_option hygiene true

local notation3 (prettyPrint := false) "completionAt" =>
  @signedSubstantiatedAtWidth D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work plan cube φ ord qchar common
  chart p fit order W position ns ne np sites edges ports table words good seeds free count hp α ξ calibrated
  lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body extra phase deg Q
  scaleA scaleB scaleJ scales b room batchEq stateEq teamsEq alpha fraction fields startCap cover small bound
  time reserve groups capacity gen digits X hdr startup arenaBase profileBits frame origin digitsEq hm hr short
  gpos fits cost breadth exponent steps scale scheduled idBound wordEq raw q v same pubFrame installed layoutEq

/-- The genuine subtotal run at these reports produces an original protected
completion with the recovered per-team rows and all monomial column sums. -/
def SubstantiatedRequest : Prop := type_of% (completionAt)

include room batchEq stateEq teamsEq alpha fraction fields startCap cover small bound time digitsEq hm hr short gpos
  fits cost breadth exponent steps scale scheduled idBound wordEq layoutEq in
/-- Apply the calibrated completion theorem after choosing its candidate,
native header, report assignment, and installed reader layout. -/
theorem substantiatedRequest :
    @SubstantiatedRequest D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work plan cube φ ord qchar common
  chart p fit order W position ns ne np sites edges ports table words good seeds free count hp α ξ calibrated
  lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body extra phase deg Q
  scaleA scaleB scaleJ scales b reserve groups capacity gen digits X hdr startup arenaBase profileBits frame
  origin raw q v same pubFrame installed :=
  completionAt

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedSubstantiatedSourceFacts
section
/-! # Completing an original source with its joint row and frame certificate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments BorderVNP.Cube
open Branch ResidueBox ResidueIndex ResiduePins
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
-- These local notations are also used in later section-variable types.
set_option hygiene false
set_option Elab.async false
set_option maxHeartbeats 2400000
attribute [local irreducible] Nat.clog
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K F : Type} [Field K] [Field F] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pin link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work) (cube : FixedCube F) (φ : F →+* K)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) {qchar : ℕ}
    {common : CommonField e (φ ∘ cube.table) qchar k s ord} (chart : AdvisedBranch common)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local notation3 (prettyPrint := false) "pins" => (pairedTableParameters (k+1) s+2)*pin
local notation3 (prettyPrint := false) "scalarIDs" => e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "code" => (ParseTable.numberedLabelEquiv ord k s).toEmbedding.trans Fin.valEmbedding
local notation3 (prettyPrint := false) "num" => (Fintype.equivFin (scalarIDs)).toEmbedding.trans Fin.valEmbedding
local notation3 (prettyPrint := false) "axes" => Fintype.card (Cube D)
local notation3 (prettyPrint := false) "tiles" => GridHosts.tileCount axes d
local notation3 (prettyPrint := false) "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d order position copies).Tables K)
local notation3 (prettyPrint := false) "M" => plan.compiled.machine
local notation3 (prettyPrint := false) "mass" => initialMass (D:=D) (k+1) r d copies header
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := 60*logWidth r (k+1)) (boundaryBudget S mass)
variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
local notation3 (prettyPrint := false) "Hist" => (packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).Index
variable (hp : (fieldSewParams (SewnTape.wiring p fit free ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d).Valid)
    (α ξ : ℝ) (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)
    (reportArena : RoutingISA.CubeArena.Layout) (dirs : RoutingISA.SignedTaskArena.GeometryDirectories)
    (bundles marked expBits reportWord headerSize body : ℕ)
local notation3 (prettyPrint := false) "params" => RoutingISA.SignedTaskArena.physicalParameters reportArena dirs
  (k+1) bundles marked (pairedTableParameters (k+1) s) expBits (Fintype.card (scalarIDs)) reportWord headerSize body
local notation3 (prettyPrint := false) "gap" => (params).privateGap

attribute [local instance] selectedBatchFinite

local notation3 (prettyPrint := false) "banks" => canonicalBank (G := G₁) hp.block (GridHosts.gridRoom G₁ Fintype.card_pos)
local notation3 (prettyPrint := false) "dir" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count Sum.inl num hp


open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CellMacro.Generator TeamContraction.JointHeader TeamContraction.ProcessorSlots
open BorderVNP.Epoch.Round

variable {extra phase deg Q scaleA scaleB scaleJ : ℕ} (scales : EpochScales S (cube.pred+1) extra)
    (b : JointSchedule.{0} scales (phase+1) deg Q scaleA scaleB scaleJ)
    (room : ReaderTallyInputsAt cube b (k+1)) (batchEq : r=stretch b.ρ (k+1)) (stateEq : s=stretch b.σ (k+1))
    (teamsEq : R=b.physical.teamsPred (k+1)) (alpha : α=scales.α) (fraction : ξ=(scales.τ:ℝ)/5)
    (fields : RecordData (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))
      d order position copies table words).pack.layout) {startCap : ℕ}
    (cover : (CoverScale.sites (Cube D) (d+1):ℝ) ≤ r*((k+1:ℕ):ℝ)^(9/10:ℝ))
    (small : 1+startCap ≤ TeamScales.width (k+1) (1/2:ℝ))
    (bound : PhysicalEpochs.SiteCap (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))
      d order position copies table words).route fields true startCap) (time : T≤epochs scales.τ (k+1))
    {reserve groups capacity : ℕ}
    {gen : CellMacro.Generator.Fragment IO}
    {digits : ℕ}
    (X : UncheckedCandidate (cube.cubeID e) gen (k+1) (b.physical.word (k+1)) (R+1)
      (pairedTableParameters (k+1) s + Fintype.card (e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      digits)
    (hdr : PositiveFields reserve cube.pred groups capacity (R+1)
      (pairedTableParameters (k+1) s + Fintype.card (e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      digits)
    (startup : Fin (R+1) → StartupArena)

variable (arenaBase profileBits : ℕ) (frame origin : ℕ)
local notation3 (prettyPrint := false) "charge" => S.publicProgramFactor^T*initialMass (D:=D) (k+1) r d copies header
local notation3 (prettyPrint := false) "seedCap" => DeckGrid.seedBoxCapacity (k+1) r axes d (Fintype.card (DeckGrid.Direction axes))
local notation3 (prettyPrint := false) "mark" => signedMarkedLimit copies seedCap
  ((birthWordCoefficient e+8)*(Packing.BankCharges.bound e+1)*(S.populationFactor+2)) charge
local notation3 (prettyPrint := false) "prRows" => 16*(e.count+1)
local notation3 (prettyPrint := false) "fifth" => TeamScales.width (k+1) (1/5)
local notation3 (prettyPrint := false) "fourth" => TeamScales.width (k+1) (1/4)
local notation3 (prettyPrint := false) "Bq" q => dir q cube α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "selectedCells" q => signedAssignedCells plan p fit W position code sites edges ports table words good seeds
  free count Sum.inl num hp q cube α ξ calibrated lit hd number params arenaBase profileBits (fun _ => frame) (fun _ => origin)

open Packing.DeckGrid Packing.RoutingOutputs.NativeDemands
local notation3 (prettyPrint := false) "seedBlock" => GridHosts.inputBlockWidth r (k+1) axes d
local notation3 (prettyPrint := false) "desc" => seedDescriptionWidth (k+1) r axes d (header*logWidth r (k+1)) (BottomGridBank.bodyBudget seedCap)
local notation3 (prettyPrint := false) "deliveries" => freeDirectory R r ((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))
  link tiles seedBlock ((fan S)^T*tiles) desc
local notation3 (prettyPrint := false) "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "theTask" => SignedTaskArena.Layout.mk arena (cube.cubeID e) params

variable (digitsEq : digits=b.physical.tally (k+1))
    (hm : 0 < m) (hr : 0 < r) (short : GridHosts.inputBlockWidth r (k+1) axes d ≤ link)
    (gpos : 0<(params).report.gadgets) (fits : ∀ z : e.Entry,(num (Sum.inl z))≤(params).report.gadgets-1)
    {cost breadth exponent steps : ℕ}
    (scale : SignedReceivedScale fifth fourth (params).report.countWidth (params).report.gadgets charge
      (max (tableLimit e) (max 8 seedCap)) mark (cost*(logWidth r (k+1)+1)^exponent))
    (scheduled : PrivateCellBudgetAt 3076 (tableLimit e) (breadth+10) (steps+1) prRows cost exponent (k+1) r)
    (idBound : ((params).report.gadgets-1).size+1≤breadth*(logWidth r (k+1)+1)^steps)
    (wordEq : (params).report.countWidth=b.physical.word (k+1))
    (raw : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) (q : Hist)
    (v : {v : (Bq q).Route cube.width × (Bq q).Bank // (Bq q).Guard (banks raw) v})
    (facts : X.UsesRows ((selectedCells q) (banks raw) v.val (Bq q).owner) ∧
      ∀ (ok : ∀ u c,c∈X.assigned u → c.Passing (b.physical.word (k+1)) (k+1)) cc t,
      frame=((X.team (DiagonalTallyCellReports.canonicalReports X.assigned ok) cc t).pub 0).val)
    (installed : SignedTaskArena.Layout) (layoutEq : installed=theTask)

set_option hygiene true

include room batchEq stateEq teamsEq alpha fraction fields startCap cover small bound time digitsEq hm hr short gpos
  fits cost breadth exponent steps scale scheduled idBound wordEq layoutEq in
/-- Use the received rows and canonical reader frame of the same candidate
to obtain its protected native completion. -/
theorem substantiatedRequestWithSourceFacts :
    @SubstantiatedRequest D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work plan cube φ ord qchar common
  chart p fit order W position ns ne np sites edges ports table words good seeds free count hp α ξ calibrated
  lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body extra phase deg Q
  scaleA scaleB scaleJ scales b reserve groups capacity gen digits X hdr startup arenaBase profileBits frame
  origin raw q v facts.1 facts.2 installed :=
  @substantiatedRequest D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work plan cube φ ord qchar common
  chart p fit order W position ns ne np sites edges ports table words good seeds free count hp α ξ calibrated
  lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body extra phase deg Q
  scaleA scaleB scaleJ scales b room batchEq stateEq teamsEq alpha fraction fields startCap cover small bound
  time reserve groups capacity gen digits X hdr startup arenaBase profileBits frame origin digitsEq hm hr short
  gpos fits cost breadth exponent steps scale scheduled idBound wordEq raw q v facts.1 facts.2 installed layoutEq

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedReplayReportCapacity
section
/-! # Capacity at the selected replay test before specializing the calendar -/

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

local notation3 (prettyPrint := false) "atReport(" f ")" => f
  (D:=D) (m:=m) (K:=K) (Gadget:=Gadget) (e:=e) (S:=S) (R:=R) (r:=r) (pins:=pins)
  (link:=link) (k:=k) (d:=d) (a:=a) (regs:=regs) (rw:=rw) (ec:=ec) (width:=width) (s:=s)
  (copies:=copies) (T:=T) (header:=header) (work:=work) (order:=order) (ns:=ns) (ne:=ne) (np:=np)
  (F:=F) (cells:=cells)
local notation3 (prettyPrint := false) "B" => atReport(signedCoreDirectory) plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap

variable (arenaBase profileBits : ℕ)
local notation3 (prettyPrint := false) "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "home" => fun j : Fin (deliveries).entries => (B).cell (original j)
local notation3 (prettyPrint := false) "charges" => placedSize net (B).programs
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

open Packing.BottomReports CellSparse DiagonalTallyCellReports
open scoped BigOperators
attribute [local irreducible] Nat.clog UniversalMachine.programPrefix TeamTapeInput.digits VPVNP.BurstRAM.wordBits
set_option autoImplicit false
local notation3 (prettyPrint := false) "hdr" => fun j : Fin (deliveries).entries =>
  W.seedUseHeader position ((bundleIdx j).2) (sourceSlot j) (boxStart j) copies
local notation3 (prettyPrint := false) "stored" => fun j : Fin (deliveries).entries =>
  W.seedStored position code sites edges ports ch gp ((bundleIdx j).2)
local notation3 (prettyPrint := false) "nativeFactors" => fun j : Fin (deliveries).entries =>
  W.nativeFactors position code sites edges ports ((bundleIdx j).2)

open RoutingISA.Transmission RoutingISA.LocalRow TeamContraction.JointHeader Routing VPVNP.BurstRAM CellAddressPhysical CellAddressCircuit
open BorderVNP.Cube
local notation3 (prettyPrint := false) "task" => SignedTaskArena.Layout.mk arena (cube.cubeID e) parameters
local notation3 (prettyPrint := false) "allRows" => calibrated G₀ lit order position W code sites edges ports table words good
local notation3 (prettyPrint := false) "demandRows" => RoutingOutputs.NativeDemands.rows net cell edge port deliveries original live gap
local notation3 (prettyPrint := false) "recv" => RoutingOutputs.NativeDemands.receiver net cell edge port deliveries original live gap (allRows).choose
local notation3 (prettyPrint := false) "weight" => fun i : Fin (demandRows).length => (demandRows)[i.val].width
local notation3 (prettyPrint := false) "decl(" w ")" => Prod.mk
  (Fin.ofNat ((arena).n+1) (readCode ((arena).n+1) (w).1))
  (fun (a : Sym2 (Fin (arena).header.d)) (i : Fin ((arena).n+1)) =>
    readCode ((arena).header.cap+1) ((w).2 a i))
local notation3 (prettyPrint := false) "reportEdgeEq" =>
  (atReport(signedReportArena_cables) plan p fit W position code sites edges ports table words good seeds free count
    pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits).symm
local notation3 (prettyPrint := false) "selected(" f ")" =>
  atReport(f) plan p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
      calibrated lit hd number parameters arenaBase profileBits

/-- The original selected capacity certificate discharges the capacity branch for
the common frame on all exteriors and all matching routed assignments. -/
theorem signedCandidateReportTest_capacity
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
    {extra exponent budgetExp dlog Q A B₀ depthIndex H reserve ceiling outCount field : ℕ}
    {scale : EpochScales S (cube.pred+1) extra}
    (sched : JointSchedule.{0} scale (exponent+1) dlog Q A B₀ depthIndex)
    (initial : TeamContraction.ProcessorSlots.StartupArena) (dirs : SignedTaskArena.GeometryDirectories)
    (length : r=stretch sched.ρ (k+1)) (chart : CoverScale.initialDepth (Cube D) r (k+1)=d+1)
    (history : T=epochs scale.τ (k+1)) (team : R=sched.physical.teamsPred (k+1))
    (sameParameters : parameters =
      (sched.frozenSignedTask cube (k+1) k s H initial deliveries reserve ceiling outCount field dirs).p)
    (hm : 0 < «m») (loads : plan.SewnCellLoads count link)
    (paid : FrozenIntervalBudget S (k+1) r d T copies header link mw budgetExp parameters)
    (dictionaryBound : ∀ t, num (pos t) ≤ parameters.report.gadgets-1)
    (inRange : declarationInRange raw)
    (geometryRep : ∀ z u, Packing.CellAddressPhysical.Represents net cell charges (B).siteID (B).edgeID (B).portID geom (input z u))
    (codes : ∀ c, (geom.cells c).val=c.val)
    (fieldWidths : ∀ c, guessedSize net cell c+siteSize net cell c charges+suppliedSize net cell c<2^polyWord)
    (wordFit : polyWord ≤ mw) (scanner : parameters.siteWidth ≤ mw ∧ parameters.siteWidth+parameters.bodyCap<2^mw)
    {query guesses gates : ℕ} (endFits : (task).endAddress mw query guesses gates<2^mw) :
    plan.signedCandidateReportTest (dictionary:=dictionary) (outputs:=outputs) p fit W position code sites edges
      ports table words good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase
      profileBits fixed raw site frame origin geom input .capacity := by
  intro z v
  exact ⟨SeedPlan.signedCandidateReportCapacity (D:=D) (m:=«m») (K:=K) (Gadget:=Gadget) (e:=e) (S:=S)
    (R:=R) (r:=r) (pins:=pins) (link:=link) (k:=k) (d:=d) (a:=a) (regs:=regs) (rw:=rw) (ec:=ec)
    (width:=width) (s:=s) (copies:=copies) (T:=T) (header:=header) (work:=work) (order:=order)
    (ns:=ns) (ne:=ne) (np:=np) (F:=F) (cells:=cells)
    (H:=H) (reserve:=reserve) (ceiling:=ceiling) (field:=field) (outputs:=outCount)
    plan p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits raw (site z) origin geom (input z) (fun _ _ _ => false)
    sched initial dirs length chart history team sameParameters hm loads paid dictionaryBound v inRange
    (geometryRep z) codes fieldWidths wordFit scanner endFits⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedFundedOwnedPrefix
section
/-! # The selected prefix with earned argument quota and authenticated original descriptions -/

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
set_option maxHeartbeats 4500000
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


local notation3 (prettyPrint := false) "received" =>
  plan.signedReceivedRows p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits frame origin
local notation3 (prettyPrint := false) "bottom" =>
  plan.signedCellBundles p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits
local notation3 (prettyPrint := false) "coreBundle" =>
  plan.signedReportCoreBundles p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits
local notation3 (prettyPrint := false) "body" => fun j : Fin (deliveries).entries =>
  W.seedStored position code sites edges ports ch gp (bundleIdx j).2

open BurstRAM CellDispatch CompactMachine SparseExterior CellMacro.Generator
open Site.Programs
local notation3 (prettyPrint := false) "keyN" => fun v => ((B).cell v).val
local notation3 (prettyPrint := false) "progs" => fun v => ((B).programs v).program




open CellPacketGeometry CellPacketGeometry.SiteWords CellPacketGeometry.History CellPacketGeometry.History.Native


open FragmentRows TypedTaskBuilder Evaluator.ScheduleClock SignedTaskArena
open CellSparse CellSparse.Packet CellSparse.Packet.Source CellPacket CellPacket.Supplement

open FiniteEvaluator
open Packing.InheritedBank Packing.BottomReports
local notation3 (prettyPrint := false) "charge" => S.publicProgramFactor^T*mass
local notation3 (prettyPrint := false) "mark" => signedMarkedLimit copies seedCap
  ((birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)) charge
local notation3 (prettyPrint := false) "prRows" => 16*(e.count+1)
local notation3 (prettyPrint := false) "fifth" => TeamScales.width (k+1) (1/5)
local notation3 (prettyPrint := false) "fourth" => TeamScales.width (k+1) (1/4)


set_option quotPrecheck false

/-- The returned owned report packet and retained placement use the actual
delivered site descriptions and the measured quota for the selected frozen
row/tail. No second patch or schedule image is chosen. -/
noncomputable def fundedOwnedPrefixPacket (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (u : Fin (R+1))
    (pin : Ports (fun _ : FreeBlock R tiles => seedBlock)) (owners published : Fin (B).siteRows → ℕ)
    (agree : ∀ o, owners ((B).siteID o)=published ((B).siteID o))
    (src : ∀ t,ReportAssignments ((received v).cells t))
    {tags hdr depth₀ depth₁ ctl offsets liveBase portCount : ℕ}
    (directory : SiteWords.Directory (Fin tags) (Fin (deliveries).entries) (cells+1))
    {Key : Type} (ptr : Fin (deliveries).entries → Key) (base : ℕ → ℕ)
    {cursor : ReportCursor}
    (U : Fin (R+1) → PinStart SparseExterior.driver (k+1) rw)
    (active : PinStart.JointPrefix (cube.cubeID e) U) :=
  let pub := (U u).pub
  let mac := CompactMachine.install SparseExterior.driver (k+1) (U u).routines
  let visit := PinStart.visits (cube.cubeID e) U (active u)
  let initial := visit.controls.val.2.2
  let report := visit.reports
  let parts := (Evaluator.ScheduleClock.argumentVisitsEquiv pub mac report.val.2.1 report.val.2.2).symm visit.arguments
  let head := readings pub 0
  let mem := readings report.val.2.2
  let f := FragmentRows.Layout.fromFrame head mem
  let scan := (task).controlRows u.val head offsets ctl liveBase portCount
  let top := descriptorBank (ctl+37) depth₀
  let span := (deliveries).description
  let inputSize := k+1
  let rl := charts u
  let reports := (received v).cells u
  let pubRoom := cells+1+directory.words.length+(cells+1) ≤ 2^depth₀
  let descRoom := cells+1+(Schema.coords (directory.referenceRows ptr).length).length+(cells+1) ≤ 2^depth₁
  let issuingTeam := fun c : Fin cells => (B).owners v.1
    ((packed).label c (BorderVNP.Cube.Physical.chosen cube.b cube.width v.1))
  fun {bound : ℕ} (axis : Fin ((task).cube.n+1))
    {args : Key → ℕ} (out : Published directory depth₀ depth₁ (ctl+37) hdr ptr args base)
    (addresses : ∀ i, args (ptr i)=(sourceSlot) i) (alloc : ReportAllocation (task).before (task).after ((task).cube.cellWriter head ctl axis) rl reports cursor)
    (seed : PreparedReportInput pub initial reports cursor span)
    (fragmentFit : (f).Fits rw mem) (pointer : mem (head+92)=ctl)
    (place : (task).SparsePlacement head ctl) (sparseGeometry : SparseGeometry (task) f offsets ctl)
    (cc : mem (head+11)=(task).cube.cells) {readerIn readerGuess readerGates : ℕ} (limit : (task).endAddress rw readerIn readerGuess readerGates<2^rw)
    (geometry : TaskSourceGeometry (task) head offsets ctl mem (some u.val))
    (fromControls : ∀ z, ctl+37 ≤ z → z<(task).cube.header.header → readings initial z=base z)
    (frameEq : (rl).frame=head)
    (sorted : (scan).sorted=top) (padded : (scan).padded=2^depth₁)
    (stops : (scan).stops=(task).cube.cells+1+(Schema.coords (directory.referenceRows ptr).length).length)
    (tableRoom : top+2*(2^depth₁) ≤ (task).cube.header.header)
    (ranks : ∀ j : Fin (2^depth₁), base (top+(2^depth₁+j.val))<2^depth₁)
    (ordered : DescriptorRanks ((task).cube.cells+1) (scan).stops depth₁ (scan).sorted base)
    {source : ℕ → ℕ} (controls : (scan).Room rw) (image : readings initial=(scan).published source)
    (numeric : ∀ i, (task).cube.cellBank ≤ (sourceSlot) i ∧ (sourceSlot) i+span ≤ (task).cube.stop)
    (boxRoom : ∀ i, hdr+(boxBody (body i)).length ≤ span) (widths : ∀ i, (boxBody (body i)).length<2^hdr)
    (hw : 0<rw) (hW : rw ≤ inputSize)
    (scratch : scratchWindow (inputSize) ≤ (task).p.scratchStride) (burst : burstWindow (inputSize) ≤ (task).p.burstStride)

    (emission : SparseEmission (task) f (report).val.2.2 fragmentFit cc.symm)
    (size : (scan).before (readings emission.output) (scan).cells=(reports).length)
    (ordinal : ∀ j : Fin (reports).length, (reports)[j].number=globalCell (scan).toLayout (readings emission.output) j.val)
    (beforeHeader : head+112 ≤ (task).cube.header.header) (headerWidth : (charts u).fieldWidth=hdr)
    (originals : ∀ c : Fin cells, ∀ j, Sum.inr j∈directory.cellBoxes c.castSucc → home j=c)
    (intervals : SiteIntervals ((received v).cells u) (deliveries).description (arena).cellStride)
    (fromHost : ∀ j : Fin (deliveries).entries,
      (∃ c∈(received v).cells u, c.number=(home j).val) →
      (bundle j).delivered (charts u) (deliveries).description (OpenSuffix.hostImage (pub 0).val (readings (visit).owned.val.2.2)) ∧
      (bundle j).SiteRoom (charts u) rw (deliveries).description)
    {data : ℕ → ℕ → Bool} (rows : (i : Fin ((scan).before (readings emission.output) (scan).cells)) →
      SparseCell (task) f (report).val.2.2 data i.val)
    (rowOrder : ∀ i, (rows i).number.val=globalCell (scan).toLayout (readings emission.output) i.val)
    (issued : ∀ j, (rows j).number=(received v).order ⟨u,Fin.cast size j⟩ ∧
      (rows j).tail=((src u).val.get (Fin.cast (src u).length.symm (Fin.cast size j))).bits)
    (sourceWidth : ∀ i, (readings (report).val.2.2) (((FragmentRows.Layout.fromFrame (readings pub 0) (readings (report).val.2.2))).supplied+(rows i).number.val)=suppliedSize net keyN (rows i).number.val)
    (hm : 0 < m) (hr : 0 < r) (short : seedBlock ≤ link) (gpos : 0 < parameters.report.gadgets)
    (ids : ∀ z, num (pos z) ≤ parameters.report.gadgets-1) (occupied : ∀ x, owners ((B).siteID x)=((B).cell x).val)
    {cost breadth exponent steps : ℕ}
    (scale : SignedReceivedScale fifth fourth parameters.report.countWidth parameters.report.gadgets charge
      (max (tableLimit e) (max 8 seedCap)) mark (cost*(logWidth r (k+1)+1)^exponent))
    (scheduled : PrivateCallsAt 3076 (tableLimit e) (breadth+10) (steps+1) prRows cost exponent (k+1) r)
    (digits : (parameters.report.gadgets-1).size+1 ≤ breadth*(logWidth r (k+1)+1)^steps)
    (atBank : emission.bank=(parts).1.val.2.1) (atMemory : emission.output=(parts).1.val.2.2)
    (outer : (scan).Fields mem) (word : mem (head+30)=rw)
    (callLimit : mem (head+14)=(task).before.limit) (taskAt : mem (head+89)=((task).tasks u.val head offsets ctl).tasks)
    (controlWords : ∀ i : Fin 37, mem (ctl+i.val)=(task).controls i.val)
    (returned : ∀ c : Fin cells,
      (directory.privateWires c.castSucc=FinalCell.privateBits net keyN progs c.val ∧
        directory.reports c.castSucc=countFields (FinalCell.countBase net keyN progs c.val) (charts u).gadgets
          (charts u).countWidth) ∧
      ∀ addr pb db eb scratch burst bytes, (directory.placed c.castSucc hdr addr body pb db eb scratch burst bytes).directory=
        FinalCell.directory published net keyN (B).siteID (B).edgeID (B).portID progs c.val (directory.reports c.castSucc))
    (fieldHeader : Fin (deliveries).entries → Packing.BottomReports.BundleHeader)
    (openRoom : (task).OpenRoom head offsets ctl liveBase portCount (deliveries).entries (2^bound) rw)
    (openPlace : FiniteEvaluator.OpenSuffix.Placement ((task).openInputs u.val head offsets ctl liveBase portCount
      (deliveries).entries bound home fieldHeader) (task).cube (task).before head (readings (visit).owned.val.2.2))
    (openReady : FiniteEvaluator.OpenSuffix.Ready ((task).openInputs u.val head offsets ctl liveBase portCount
      (deliveries).entries bound home fieldHeader) head (readings (visit).owned.val.2.2) rw)
    (ownedWord : ∀ c : Fin cells,readings (visit).owned.val.2.2 ((task).cube.hostDirectory+2*c.val)=(issuingTeam c).val)
    (restored : ∀ i : Fin ((received v).cells u).length, let c := (received v).order ⟨u,i⟩
      ((emission.globalCells (team:=u.val) (frame:=head) (offsets:=offsets) (ctl:=ctl) («live»:=liveBase)
        (ports:=portCount) rows c.val).field).values=List.ofFn
          (pathSupply net (B).cell (B).edgeID (B).portID (B).owners (B).slot pin v c)++
          ((src u).val.get (Fin.cast (src u).length.symm i)).bits) =>
  let stage := (task).openInputs u.val head offsets ctl liveBase portCount (deliveries).entries bound home fieldHeader
  let storedBodies := plan.issuedReportBodiesAt p fit W position code sites edges ports table words good seeds free count pos num
    hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v u (visit) stage openReady openPlace beforeHeader
    headerWidth alloc seed intervals fromHost directory originals emission size ordinal
  let budgets := plan.issuedReachedBudget p fit W position code sites edges ports table words good seeds free count pos num
    hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v u owners published agree src
    directory ptr base (report) out addresses alloc fragmentFit cc emission size rows rowOrder issued sourceWidth
    hm hr short gpos ids occupied scale scheduled digits hw hW returned
  let packet := plan.ownedPrefixPacket p fit W position code sites edges ports table words good seeds free count pos num hp q
    cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v u pin owners published agree src
    directory ptr base U active axis out addresses alloc seed fragmentFit pointer place sparseGeometry cc limit geometry fromControls
    frameEq sorted padded stops tableRoom ranks ordered controls image numeric boxRoom widths hw hW scratch burst emission
    size ordinal storedBodies rows rowOrder budgets atBank atMemory outer word callLimit taskAt controlWords returned
    fieldHeader openRoom openPlace openReady ownedWord restored
  Classical.indefiniteDescription _ packet

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end
