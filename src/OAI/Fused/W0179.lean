-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0165
import OAI.Fused.W0158
import OAI.Fused.W0167
import OAI.Fused.W0120
import OAI.Fused.W0169
import OAI.Fused.W0114
import OAI.Fused.W0131
import OAI.Fused.W0066
import OAI.Fused.W0044
import OAI.Fused.B0382x0
import OAI.Fused.W0155
import OAI.Fused.W0143

-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateBankReportTests
section
/-! # The retained report checks on the original calendar search -/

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
    {I : Type} [Fintype I] (host : I → Fin task.cube.cells) (key : I ↪ ℕ) (sizes : I → ℕ)
    {dim : ℕ} {P A : Type} {bits : P → ℕ} [Fintype A] (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells)
    (label : Fin task.cube.cells → Label (task.cube.n+1) task.cube.header.d) (recv : A → Fin task.cube.cells) (amount : A → ℕ)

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
variable {G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
  pub mac reg mem host key sizes N cell label recv amount wire same}

open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs Packing.BottomReports
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport
open BorderVNP.Cube.MeanChoice BorderVNP.Cube.Physical.NativeAssignments
variable [Fintype P] {origins : Fin (R+1) → ℕ}
    {state : N.Site → Packing.Inherited.Site} {cb lb polyWidth outputs ns np : ℕ} {σ : Type} [Fintype σ]
    {siteID : N.Site ↪ Fin ns} {edgeID : N.Edge ↪ Fin task.cube.cables} {portID : P ↪ Fin np}
    {geom : Fields ns task.cube.cables np task.cube.cells cb lb polyWidth σ} {inp : Fin (R+1) → σ → Bool}
    {original : Fin D.entries → N.Site} {live : Fin (D.teams*D.sites) → P} {home : Fin D.entries → Fin task.cube.cells}
    {hdr : Fin D.entries → BundleHeader} {body factors : Fin D.entries → List CellSparse.Factor}
    {bank : Fin (R+1) → Fin D.entries → ℕ → Bool} {dictionary gap : ℕ}
    {slot : LiveBit N cell ↪ Slot task.cube.n task.cube.header.d task.cube.header.blocks (task.cube.h*task.cube.b)}
    {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}

omit [Fintype P] in
/-- Use the original published geometry, native table and scalar words on the same
processor history as the owned scan. -/
theorem PreparationFrame.SelectedLookupSites.publication_onHistory
    {F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back)}
    {evidence : ∀ (x : X) (u : Fin (R+1)), atSite(x,u) → Prop}
    (chosen : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
      pub mac reg mem host key sizes N cell label recv amount wire same evidence)
    (x : HeaderExterior wire header) (H : Fin (R+1) → TeamHistory w) {tail : Fin (R+1) → Prop}
    (actual : ∀ u, (H u).pub=(pub ∘ back) x u ∧ (H u).macros=(mac ∘ back) x u ∧ tail u)
    (data : Nonempty (CandidateReportPublication N task cell recv amount word (chosen.returnedSite x) origins siteID portID geom original live
      (outputs:=outputs) (x:=inp) (b:=dictionary) (gap:=gap))) :
    Nonempty (CandidateReportPublication N task cell recv amount word (chosen.siteOnHistory x H actual) origins siteID portID geom original live
      (outputs:=outputs) (x:=inp) (b:=dictionary) (gap:=gap)) :=
  (chosen.siteOnHistory_iff x H actual (fun _ _ sites => Nonempty (CandidateReportPublication N task cell recv amount word sites origins siteID portID geom original live
      (outputs:=outputs) (x:=inp) (b:=dictionary) (gap:=gap)))).mpr data

omit [Fintype σ] in
/-- Use the public report and packet capacity bounds on the actual owned team. -/
theorem PreparationFrame.SelectedLookupSites.capacity_onHistory
    {F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back)}
    {evidence : ∀ (x : X) (u : Fin (R+1)), atSite(x,u) → Prop}
    (chosen : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
      pub mac reg mem host key sizes N cell label recv amount wire same evidence)
    (x : HeaderExterior wire header) (H : Fin (R+1) → TeamHistory w) {tail : Fin (R+1) → Prop}
    (actual : ∀ u, (H u).pub=(pub ∘ back) x u ∧ (H u).macros=(mac ∘ back) x u ∧ tail u)
    (data : Nonempty (CandidateReportCapacity N task cell recv amount word (chosen.returnedSite x) origins state siteID edgeID portID geom
      home hdr body factors bank slot (x:=inp) (gap:=gap))) :
    Nonempty (CandidateReportCapacity N task cell recv amount word (chosen.siteOnHistory x H actual) origins state siteID edgeID portID geom
      home hdr body factors bank slot (x:=inp) (gap:=gap)) :=
  (chosen.siteOnHistory_iff x H actual (fun _ _ sites => Nonempty (CandidateReportCapacity N task cell recv amount word sites origins state siteID edgeID portID geom
      home hdr body factors bank slot (x:=inp) (gap:=gap)))).mpr data

/-- Transfer the controls and their attained incoming RAM back from the observed
team registers to the registered lookup, with the same routed assignment. -/
theorem PreparationFrame.SelectedLookupSites.reportOpening_of_siteOnHistory
    {F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back)}
    {evidence : ∀ (x : X) (u : Fin (R+1)), atSite(x,u) → Prop}
    (chosen : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
      pub mac reg mem host key sizes N cell label recv amount wire same evidence)
    (x : HeaderExterior wire header) (H : Fin (R+1) → TeamHistory w) {tail : Fin (R+1) → Prop}
    (actual : ∀ u, (H u).pub=(pub ∘ back) x u ∧ (H u).macros=(mac ∘ back) x u ∧ tail u)
    {q : NativeAssignments.Routed (blocks:=task.cube.header.blocks) (K:=task.cube.K) (h:=task.cube.h)
      (b:=task.cube.b) (s:=task.cube.s) (greedyOwner R task.cube.b task.cube.s
        (meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d
          ((Nat.succ_pos 1).trans_le (chosen.returnedSite x 0).input.alphabet)) recv amount)}
    (data : CandidateReportOpening N task cell recv amount word (chosen.siteOnHistory x H actual) origins state home hdr body factors slot q
      (b:=dictionary) (ep:=ep) (em:=em) (er:=er) (out:=out)) :
    CandidateReportOpening N task cell recv amount word (chosen.returnedSite x) origins state home hdr body factors slot q
      (b:=dictionary) (ep:=ep) (em:=em) (er:=er) (out:=out) :=
  (chosen.siteOnHistory_iff x H actual (fun _ _ sites => CandidateReportOpening N task cell recv amount word sites origins state home hdr body factors slot q
      (b:=dictionary) (ep:=ep) (em:=em) (er:=er) (out:=out))).mp data

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedOpeningOnHistory
section
/-! # Return the observed opener to its original registered lookup -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open Lean Meta Elab Tactic
open RoutingISA.Evaluator.SignedPrep

private def openingIndices (model actual : Expr) : Array (FVarId × Expr) :=
  (model.getAppArgs.zip actual.getAppArgs).filterMap fun (argument, value) =>
    if argument.isFVar then some (argument.fvarId!, value) else none

private def observedTail (actual : Expr) : MetaM Expr := do
  forallBoundedTelescope (← inferType actual) (some 1) fun teams statement => do
    unless teams.size == 1 do throwError "expected one observation per team"
    let some publication ← whnfUntil statement ``And | throwError "missing the returned public words"
    let some macros ← whnfUntil publication.appArg! ``And | throwError "missing the returned macro table"
    mkLambdaFVars teams macros.appArg!

/-- Transfer the original opening goal to the same selected site on the observed
team history. The remaining goal is its opening on that specific history. -/
elab "applyOriginalReportOpening" chosen:term:max exterior:term:max history:term:max actual:term:max : tactic =>
  withMainContext do
    let caller ← getLCtx
    let instances ← getLocalInstances
    let lookup ← elabTerm chosen none
    let x ← elabTerm exterior none
    let h ← elabTerm history none
    let seen ← elabTerm actual none
    let tail ← observedTail seen
    let goal ← getMainGoal
    let some selected ← whnfUntil (← inferType lookup) ``PreparationFrame.SelectedLookupSites
      | throwErrorAt chosen "expected the selected sites of the original lookup"
    let some opening ← whnfUntil (← goal.getType) ``CandidateReportOpening
      | throwError "expected an opening at the original registered site"
    let rule ← mkConstWithLevelParams ``PreparationFrame.SelectedLookupSites.reportOpening_of_siteOnHistory
    forallTelescope (← inferType rule) fun params conclusion => do
      let mut indices := openingIndices conclusion opening
      for param in params do
        if (← param.fvarId!.getUserName) == `chosen then
          let some shape ← whnfUntil (← inferType param) ``PreparationFrame.SelectedLookupSites
            | throwError "missing the lookup in the opening rule"
          indices := indices ++ openingIndices shape selected
      let mut applyRule := rule
      let mut ty ← inferType rule
      for param in params do
        let name ← param.fvarId!.getUserName
        if name == `data then
          let data ← withLCtx caller instances (mkFreshExprSyntheticOpaqueMVar ty.bindingDomain!)
          goal.assign (mkApp applyRule data)
          replaceMainGoal [data.mvarId!]
          return
        let value ← match name with
          | `chosen => pure lookup
          | `x => pure x
          | `H => pure h
          | `tail => pure tail
          | `actual => pure seen
          | _ => do
            let some (_, value) := indices.find? (·.1 == param.fvarId!)
              | throwError "the registered lookup and opening do not determine {name}"
            pure value
        applyRule := mkApp applyRule value
        ty := ty.bindingBody!.instantiate1 value
      throwError "missing the observed opening in the transfer rule"

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedHistoryReportBanks
section
/-! # Transferring the returned publication and capacities to the observed team history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction
open Lean Meta Elab Term RoutingISA.Evaluator.SignedPrep

private def lookupAndReport (selected data : Expr) (report : Name) : MetaM (Expr × Expr) := do
  let some chosen ← whnfUntil (← inferType selected) ``PreparationFrame.SelectedLookupSites
    | throwError "expected the selected native lookup"
  let some inhabited ← whnfUntil (← inferType data) ``Nonempty
    | throwError "expected an attained report"
  let some reached ← whnfUntil inhabited.appArg! report | throwError "expected attained {report}"
  return (chosen, reached)

private def historyReportAt (method report : Name) (chosen exterior history observation data : Syntax) : TermElabM Expr := do
  let selected ← elabTerm chosen none
  let x ← elabTerm exterior none
  let H ← elabTerm history none
  let actual ← elabTerm observation none
  let claim ← elabTerm data none
  let (native, reported) ← lookupAndReport selected claim report
  let tail ← forallBoundedTelescope (← inferType actual) (some 1) fun teams facts => do
    unless teams.size == 1 do throwError "expected one observation per issued team"
    let some pair ← whnfUntil facts ``And | throwError "expected a public register observation"
    let some rest ← whnfUntil pair.appArg! ``And | throwError "expected an observed macro library and a tail"
    mkLambdaFVars teams rest.appArg!
  let sig ← getConstInfo method
  forallTelescope sig.type fun args _ => do
    let names ← args.mapM fun b => b.fvarId!.getUserName
    let some c := names.idxOf? `chosen | throwError "missing selected lookup in method"
    let some k := names.idxOf? `data | throwError "missing attained report in method"
    let (lookupPattern, reportPattern) ← lookupAndReport args[c]! args[k]! report
    let formal := lookupPattern.getAppArgs ++ reportPattern.getAppArgs
    let values := native.getAppArgs ++ reported.getAppArgs
    let explicit : List (Name × Expr) := [(`chosen,selected),(`x,x),(`H,H),(`tail,tail),(`actual,actual),(`data,claim)]
    let supplied ← args.mapM fun formalArg => do
      let key ← formalArg.fvarId!.getUserName
      if let some (_, value) := explicit.find? (·.1 == key) then return value
      let some j := formal.findIdx? (· == formalArg) | throwError "missing original {key} for {method}"
      return values[j]!
    let fromLookup := lookupPattern.getAppFn.constLevels!.zip native.getAppFn.constLevels!
    let fromReport := reportPattern.getAppFn.constLevels!.zip reported.getAppFn.constLevels!
    let levels ← sig.levelParams.mapM fun param => do
      let some (_, actual) := (fromLookup ++ fromReport).find? (fun (l,_) => l == .param param)
        | throwError "missing original universe {param} for {method}"
      return actual
    return mkAppN (Lean.mkConst method levels) supplied

/-- Transfer the original publication to these observed processor histories. -/
elab "originalPublicationOnActual% " chosen:term:max x:term:max history:term:max actual:term:max data:term:max : term =>
  historyReportAt ``PreparationFrame.SelectedLookupSites.publication_onHistory ``CandidateReportPublication
    chosen x history actual data

/-- Transfer the original capacity witness to these observed processor histories. -/
elab "originalCapacityOnActual% " chosen:term:max x:term:max history:term:max actual:term:max data:term:max : term =>
  historyReportAt ``PreparationFrame.SelectedLookupSites.capacity_onHistory ``CandidateReportCapacity
    chosen x history actual data

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedCandidateStages
section
/-! # Reading the reached stages of a selected original report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Physical MeanChoice GroupWeights LabelIndex Tally
open TeamContraction JointHeader LocalRow Transmission VPVNP.BurstRAM PackedHistoryCircuit
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open scoped Classical

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout} {fields : (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {f : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {owner : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
    (site : ∀ u, CandidateSite (X:=X) t.cube d pp lp raw owner
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receiving (pins u) (fields u) (f u) (guess u) (pub u) (mac u) (reg u) (mem u)
      resides keyID sizes N cell recv size)
    (origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "base(" u ")" => (pub u 0).val
local notation3 (prettyPrint := false) "tables(" u ")" => bases (origin u) t.cube.cables t.cube.cells d.entries
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local notation3 (prettyPrint := false) "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d ((Nat.succ_pos 1).trans_le (site 0).input.alphabet)
local notation3 (prettyPrint := false) "owns" => greedyOwner R t.cube.b t.cube.s label recv size
variable {cb lb polyWord outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields ns t.cube.cables np t.cube.cells cb lb polyWord σ) {x : Fin (R+1) → σ → Bool}
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) (bank : Fin (R+1) → Fin d.entries → ℕ → Bool)
    {b gap : ℕ} (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))
local notation3 (prettyPrint := false) "bodyAt(" u ")" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (bank u j)
local notation3 (prettyPrint := false) "frozen" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false)
local notation3 (prettyPrint := false) "key" => fun v : N.Site => (cell v).val
local notation3 (prettyPrint := false) "aux" => fun v : N.Site => Site.size (state v)
local notation3 (prettyPrint := false) "report(" u ")" => reportLayout t.before t.after (base(u)) (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation3 (prettyPrint := false) "source" => routedSourceReports t.cube N cell owns slot label (fun u => report(u))
  host frozen (fun c => suppliedSize N key c) (fun c => guessedSize N key c+siteSize N key c aux)
local notation3 (prettyPrint := false) "prog(" u ")" => t.openInputs (u).val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs
  (d.teams*d.sites) d.entries b host hdr
local notation3 (prettyPrint := false) "rows(" u ")" => t.controlRows (u).val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites)

variable {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}
    (counts : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)
local notation3 (prettyPrint := false) "ret(" u ")" => OpenSuffix.hostImage (base(u)) (readings (out u))
local notation3 (prettyPrint := false) "cs(" u ")" => directoryCells (t.bundleLayout (base(u)) (ctl(u)) d.entries)
  (rows(u)) (report(u)) host (bodyAt(u)) (grouped (t.bundleLayout (base(u)) (ctl(u)) d.entries) host (bodyAt(u)) (ret(u))) (counts u)
local notation3 (prettyPrint := false) "roster(" u "," c ")" => (Packing.BundleDirectory.sourceRows host (c).val).map (bodyAt(u))

variable {N t cell recv size raw site origin state siteID edgeID portID F original live
  host hdr body factors bank slot counts}

/-- Recover the full geometry and private placement from the actual returned
report, retaining its own register values and allocation addresses. -/
noncomputable def ReturnedCandidateReports.toPublication
    {q : NativeAssignments.Routed (blocks:=t.cube.header.blocks) (K:=t.cube.K) (h:=t.cube.h)
      (b:=t.cube.b) (s:=t.cube.s) owns}
    (C : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F original live
      host hdr body factors bank (b:=b) (gap:=gap) slot (ep:=ep) (em:=em) (er:=er) (out:=out)
      counts (outputs:=outputs) (x:=x) q) :
    CandidateReportPublication N t cell recv size raw site origin siteID portID F original live
      (outputs:=outputs) (x:=x) (b:=b) (gap:=gap) where
  old := C.old
  pin := C.pin
  subtotal := C.subtotal
  literal := C.literal
  address := C.address
  space := C.space
  image := C.image
  place := C.place
  low := C.low
  reserve := C.reserve
  rest := C.rest
  words := C.words

/-- Recover the capacity record at the same reported bank. Bounds for every
other routed roster come from the original source census. -/
noncomputable def ReturnedCandidateReports.toCapacity
    {q : NativeAssignments.Routed (blocks:=t.cube.header.blocks) (K:=t.cube.K) (h:=t.cube.h)
      (b:=t.cube.b) (s:=t.cube.s) owns}
    (C : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F original live
      host hdr body factors bank (b:=b) (gap:=gap) slot (ep:=ep) (em:=em) (er:=er) (out:=out)
      counts (outputs:=outputs) (x:=x) q)
    (allRows : ∀ (v : NativeAssignments.Routed (blocks:=t.cube.header.blocks) (K:=t.cube.K)
      (h:=t.cube.h) (b:=t.cube.b) (s:=t.cube.s) owns) (u : Fin (R+1)),
      SiteIntervals ((source).cells v u) d.description t.cube.cellStride ∧
        ∀ c∈(source).cells v u,c.privateWires+c.supplied+c.tailWidth<2^w) :
    CandidateReportCapacity N t cell recv size raw site origin state siteID edgeID portID F
      host hdr body factors bank slot (x:=x) (gap:=gap) where
  descFit := C.descFit
  paramFit := C.paramFit
  range := C.range
  net := C.net
  codes := C.codes
  widths := C.widths
  fit := C.fit
  allocation := C.allocation
  charge := C.charge
  supp := C.supp
  marked := C.marked
  uses := C.uses
  siteWidth := C.siteWidth
  bodyFit := C.bodyFit
  a := C.a
  k := C.k
  l := C.l
  endFit := C.endFit
  sourceRoom := allRows

/-- The original report records the public test on its exact owned return. -/
theorem ReturnedCandidateReports.toOpening
    {q : NativeAssignments.Routed (blocks:=t.cube.header.blocks) (K:=t.cube.K) (h:=t.cube.h)
      (b:=t.cube.b) (s:=t.cube.s) owns}
    (C : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F original live
      host hdr body factors bank (b:=b) (gap:=gap) slot (ep:=ep) (em:=em) (er:=er) (out:=out)
      counts (outputs:=outputs) (x:=x) q) :
    CandidateReportOpening N t cell recv size raw site origin state host hdr body factors slot q
      (b:=b) (ep:=ep) (em:=em) (er:=er) (out:=out) :=
  C.opened

/-- The delivered body and seed have the same bank, counts and routed owner
as the actual report inside the retained tuple. -/
theorem ReturnedCandidateReports.toDelivery
    {q : NativeAssignments.Routed (blocks:=t.cube.header.blocks) (K:=t.cube.K) (h:=t.cube.h)
      (b:=t.cube.b) (s:=t.cube.s) owns}
    (C : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F original live
      host hdr body factors bank (b:=b) (gap:=gap) slot (ep:=ep) (em:=em) (er:=er) (out:=out)
      counts (outputs:=outputs) (x:=x) q) :
    CandidateBundleDelivery N t cell recv size raw site origin state host hdr body factors bank slot counts q
      (out:=out) :=
  fun accepted u same => (C.returned accepted u same).1

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExactCandidateReportCut
section
/-! # A report proposal on the concrete common chart of a returned team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open VPVNP.BurstRAM DiagonalTallyCellReports RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep

variable {T C : ℕ} {charts : Fin T → ReportLayout} (R : ReceivedRows charts C)
    {l l' : ReportLayout}

/-- Regard the actual returned directory as a directory on the selected
common report layout. -/
def onCommonChart (common : charts=fun _ => l) : ReceivedRows (fun _ : Fin T => l) C := common ▸ R

/-- The original source assignment on each returned team after recognizing
its common report layout. -/
def onCommonProposal (common : charts=fun _ => l) (src : ∀ u, ReportAssignments (R.cells u)) :
    ∀ u, ReportAssignments ((R.onCommonChart common).cells u) := by
  subst charts
  exact src

/-- Both the chosen layout and the native frame equality preserve the tape
and the sparse continuation on the particular original report return. -/
theorem exactSourceCut (common : charts=fun _ => l) (localFrame : l=l')
    (src : ∀ u, ReportAssignments (R.cells u)) (u : Fin T) {w : ℕ} {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w} (actual : Returns prepareCellReports pub mac s m)
    {cur : ReportCursor} {desc : ℕ} (read : ReportArgumentCut actual (src u) cur desc) :
    Nonempty (ReportArgumentCut actual
      ((R.onCommonChart common).assignmentsAtLayout localFrame (R.onCommonProposal common src) u) cur desc) := by
  subst charts
  exact ⟨R.cutAtLayout localFrame src u actual read⟩

/-- Transport the proposal along an equality of physical frame families,
keeping the observed native return fixed, then identify the public frame
on which its original selected team actually runs. -/
theorem sourceCutOnFrames {Frames : Type*} {shape : Frames → Fin T → ReportLayout}
    (directory : (fs : Frames) → ReceivedRows (shape fs) C) {physical uniform : Frames}
    (alignment : physical=uniform) (common : shape uniform=fun _ => l) (active : l=l')
    (src : ∀ u, ReportAssignments ((directory physical).cells u)) (u : Fin T) {w : ℕ} {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w} (actual : Returns prepareCellReports pub mac s m)
    {cur : ReportCursor} {description : ℕ} (cut : ReportArgumentCut actual (src u) cur description) :
    let rr := directory uniform
    let proposed := cast (congrArg (fun fs => (t : Fin T) → ReportAssignments ((directory fs).cells t)) alignment) src
    Nonempty (ReportArgumentCut actual
      ((rr.onCommonChart common).assignmentsAtLayout active (rr.onCommonProposal common proposed) u) cur description) := by
  subst uniform
  exact (directory physical).exactSourceCut common active src u actual cut

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenSignedInstallation
section
/-! # The single signed geometry and private-data installation fixed before the input pins -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule EnrichedOuter
open Shortening Shortening.Adaptive Packing.Inherited
open BorderVNP.Epoch BorderVNP.Epoch.Round
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} [NeZero D] {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally rw pinWidth pc a link ec d : ℕ}
    (reader : ChosenReader chart (R+1) r mult tally rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
local notation "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)

local notation "axes" => Fintype.card (Epoch.Cube D)
variable {gridOrder : Fin (GridHosts.tileCount (Fintype.card (Epoch.Cube D)) d) ≃ (Fin (Fintype.card (Epoch.Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D (Fintype.card (Epoch.Cube D)) d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin (Fintype.card (Epoch.Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    {T copies headerFactor Q : ℕ} {schedule : PackedHistoryCircuit.Normalized.SiteSchedule paid}
    (plan : PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan schedule (k+1) r d T copies headerFactor Q)
    (valuation entry totals : Fin (R+1) → ℕ) (old : Fin (R+1) → Fin 81 → Word rw)
    (L : Routing.WireLayout (R+1) r link) (boot : Stripe) (bootBits : Fin (R+1) → List Bool)
    {σ : Type} [Fintype σ] (x : σ → Bool)
local notation3 (prettyPrint := false) "G₀" => tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw)
  (e:=ec) (width:=rw+1) (k:=k) (a:=tail) physical fit indexWidth
variable (bottomTable : (seedBundle (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec)
      (width:=rw+1) (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical
      fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fintype.card (Epoch.Cube D)) d gridOrder pos copies).Tables K)
    (wr : WidthRanges schedule (d+1) T (60*logWidth r (k+1))) (hm : 0 < «m»)
    (widths : ℕ → ℕ) (slots : ∀ j, Machine.Guess schedule (d+1) (fun _ _ => 60*logWidth r (k+1)) j ≃ Fin (widths j))
    {reserve o field : ℕ} (fits : broadcastWidth (fan schedule) widths T ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ Packing.Inherited.FrozenTape.ProgramSchemas.outerPins schedule (d+1)
      (60*logWidth r (k+1)) (Boundary.seedFormat (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw)
        (e:=ec) (width:=rw+1) (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical
        fit ((pairedTableParameters (k+1) s+2)*pinWidth)) gridOrder pos copies) T) (Fin o × Fin field))
    (U deg : ℕ)
local notation3 (prettyPrint := false) "tag" => ParseTable.signedLiteralCode (s:=s) ord
local notation "tiles" => GridHosts.tileCount (Fintype.card (Epoch.Cube D)) d
local notation "bundles" => (fan schedule)^T
local notation "blockSize" => GridHosts.inputBlockWidth r (k+1) axes d
local notation "dB" => seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))))
local notation3 (prettyPrint := false) "arena" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local notation3 (prettyPrint := false) "dir" => freeDirectory R r (arena).literal link tiles blockSize (bundles*tiles) dB
local notation3 (prettyPrint := false) "ringHeader" => WorkWords.grouped (CoverScale.sites (Epoch.Cube D) (d+1)) (copies*blockSize)
local notation "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "fmt" => Boundary.seedFormat G₀ gridOrder pos copies
local notation3 (prettyPrint := false) "input" => plan.frozenStart G₀ gridOrder pos σ
local notation3 (prettyPrint := false) "geo" => (plan.execute G₀ gridOrder pos σ).choose
local notation3 (prettyPrint := false) "seed" => plan.frozenLeaf G₀ gridOrder pos W tag sites edges ports bottomTable x
local notation3 (prettyPrint := false) "M" => plan.compiled.machine
local notation3 (prettyPrint := false) "steps" => plan.compiled.tapeSteps fmt ringHeader key wr hm
local notation3 (prettyPrint := false) "hist" => compile steps T le_rfl (repeatLeaf (fan schedule) input T)
local notation3 (prettyPrint := false) "nativeOrder" => broadcastOrder (fan schedule) widths slots T
local notation3 (prettyPrint := false) "ceiling" => geometryGateCeiling U deg r (k+1)
local notation3 (prettyPrint := false) "table" => reservedGeometryTable hist nativeOrder fits emit x ceiling
local notation3 (prettyPrint := false) "code" => (M).nativeCode seed geo x rfl widths slots fits
local notation3 (prettyPrint := false) "data" => reader.frozenSignedData physical P S fit W pos sites edges ports copies bundles
  headerFactor valuation entry totals old L table boot bootBits (7*(dir).candidates)

set_option maxHeartbeats 1800000 in
/-- The concrete table and source slots are fixed together before the live index,
raw common profile, substituted pin and exterior are assigned. The original
weighted polynomial query, complete public guard, fixed gate count and emitted
packet words hold on this single installation. -/
theorem ChosenReader.frozenInstallation (gateFit : (geometryTable hist nativeOrder fits emit x).size ≤ ceiling) :
    (table).size = ceiling ∧
    (∀ raw : Fin reserve → Bool, GeometryOutput.validBit table (Sum.elim raw Fin.elim0)=true ↔
      ∃! q : (packHistory seed (M).epoch T).Index, (code q).val=raw) ∧
    (∀ q : (packHistory seed (M).epoch T).Index, nativeTableWords table (code q).val = fun i =>
      ParseBatchSort.value (fun j => emit.eval (Sum.elim (Sum.elim x (code q).val)
        (output steps T le_rfl (repeatLeaf (fan schedule) input T) x ((M).packBits seed T le_rfl q))) (i,j))) ∧
    ∀ (F Gadget : Type) [CommRing F] (values : Gadget → F) (u : Fin (R+1)) (pin : Fin indexWidth → Bool)
      (wire : Exterior R r link → Bool),
      let installed := wiringWith physical P data indexWidth link (k+1) ec fit
      (∑ z : W.Hidden pos, (W.seedGrid pos).value
        (fun v b g => interpret values (W.seedTags pos z v b g)) (fun i _ => publicBits installed u pin wire i)) =
      MvPolynomial.map (Int.castRingHom F) (∑ inside : Wires.Edge r 64 rw ec (rw+1) → Bool,
        ∏ i, labelQuery (Fin.last k) (0 : ParseTable.State (Fin (k+1) × Bool) s) (installed.word pin wire inside u i)) := by
  refine ⟨(geometryTable hist nativeOrder fits emit x).reserve_size ceiling gateFit,?_,?_,?_⟩
  · exact plan.frozenProfile_valid G₀ gridOrder pos W tag sites edges ports bottomTable x wr hm widths slots fits emit ceiling
  · exact plan.frozenProfile_words G₀ gridOrder pos W tag sites edges ports bottomTable x wr hm widths slots fits emit ceiling
  · intro F Gadget _ values u pin wire
    exact reader.frozenSignedData_query physical P S fit W pos sites edges ports copies bundles headerFactor valuation
      entry totals old L table boot bootBits (7*(dir).candidates) values u pin wire

section InstalledBoot

open RoutingISA.Evaluator JointHeader BorderVNP.Cube RoutingISA.CompactMachine

variable (task : Fin (R+1) → SignedTaskArena.Layout) (rawBase teamBase totalBase : Fin (R+1) → ℕ)
    (cubeD cubeN cubeBlocks box lanes symbols : ℕ)

local notation3 (prettyPrint := false) "installedGap" => 7*(dir).candidates
local notation3 (prettyPrint := false) "fresh" => StartupArena.next arena+installedGap
local notation3 (prettyPrint := false) "off" => StartupArena.literal arena/4
local notation3 (prettyPrint := false) "ell" => GeometryAdviceRate.stripeWidth
  (GeometryOutput.packetCount reserve (Table.size table) o field*rw) r
local notation3 (prettyPrint := false) "st" => Allocation.stripe fresh reserve (Table.size table) o field off ell
local notation3 (prettyPrint := false) "signedOld" u => (task u).extension (rawBase u) (teamBase u) (totalBase u) (old u)
local notation3 (prettyPrint := false) "imageOld" => fun u : Fin (R+1) => CubeHeaderInstall.pinFields (signedOld u)
  (Allocation.stop fresh reserve (Table.size table) o field rw) cubeD (cubeN+1) (lanes*box) cubeBlocks reserve
  (Physical.declarationCap cubeN cubeD cubeBlocks box lanes symbols)
local notation3 (prettyPrint := false) "overlay₀" v => CubeHeaderInstall.jointFields v fresh reserve (Table.size table) o field
  off ell cubeD cubeN cubeBlocks box lanes symbols
local notation3 (prettyPrint := false) "signedExt" => fun u : Fin (R+1) => overlay₀ (signedOld u)
local notation3 (prettyPrint := false) "signedPlace" => fun u : Fin (R+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (signedExt u)
local notation3 (prettyPrint := false) "T₀" => reader.frozenSignedData physical P S fit W pos sites edges ports copies bundles
  headerFactor valuation entry totals imageOld L table boot bootBits installedGap
local notation3 (prettyPrint := false) "geomBits" => fun _ : Fin (R+1) =>
  GeometryAdvice.serialized (GeometryAdvice.packet (w:=rw) fresh (Allocation.packed fresh reserve (Table.size table) o field rw)
    table (fun i => StartupArena.broadcastBase arena+1+Fin.val i))
local notation3 (prettyPrint := false) "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord) sites edges ports
  copies bundles (headerFactor*logWidth r (k+1))
local notation3 (prettyPrint := false) "adOff" => adviceOffsetWith physical r 32 64 rw (k+1)
local notation3 (prettyPrint := false) "first" => freeStartWith physical r 32 64 rw (k+1)

set_option maxHeartbeats 2600000 in
/-- Select the physical boot for every live pin from one frozen installation.
The shortened public profile, original private W, all signed and cube fields,
and the reserved reference packet therefore agree on the same sewn wiring. -/
theorem ChosenReader.frozenInstallation_boots (fixed : Routing.Block (R+1))
    (regions : JointRoom dir first a boot st) (copyRoom : reader.packetBitCount ≤ r)
    (memFit : (arena).next < 2^rw) (hw : 0<rw) :
    let installed := T₀
    let sewn := SewnTape.wiring (regs:=64) (w:=rw) (ec:=ec) (width:=rw+1) physical fit
      (installed.enrichedFree physical P (k+1) ec link) indexWidth
    let packets := fun u : Fin (R+1) => reader.packetAt (signedPlace u)
    let args := fun u => (arena).unitAddresses adOff (packets u)
    let frame := fun u => sewn.transferFrame u (args u).header (args u).dst
    (∀ u, (args u).Fitted sewn u (packets u) (installed.publicWords u) adOff ∧
      packetUnitBudget (args u).advice.count rw (frame u)
        (sewn.pinLayout u (args u).ibase (args u).hbase (args u).starbase) ≤ installed.limit.val) →
    ∃ B : (pin : Fin indexWidth → Bool) → (x : {z // PositiveExterior sewn args pin rw z}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver sewn installed.publicWords installed.registers args pin x.val u,
    ∀ pin x u, let ad := args u
      let F := sewn.processorFields u pin x.val ad.ibase ad.hbase ad.starbase
      let pub := installed.publicWords u
      let hdr := observed L x.val fixed
      let mem := (B pin x u).memory
      (B pin x u).used ≤ installed.limit.val ∧ BootHeaderState F (frame u) ad.advice (packets u) pub hdr (B pin x u).out mem ∧
        JointImage dir first a boot st (bootBits u) (geomBits u) strings u.val F ∧
        LocalRow.BootPins pub (frame u) (signedExt u) hdr mem ∧
        ∀ j : Fin 81, mem ((pub 0).val+31+j.val) = (task u).extension (rawBase u) (teamBase u) (totalBase u)
          (overlay₀ (old u)) j := by
  intro installed sewn packets args frame ready
  let runs := reader.frozenSignedBoot physical P S fit W pos sites edges ports copies bundles headerFactor
    valuation entry totals old L table boot bootBits installedGap task rawBase teamBase totalBase cubeD cubeN cubeBlocks box
    lanes symbols fixed regions copyRoom memFit hw ready
  exact ⟨fun pin => (runs pin).choose,fun pin => (runs pin).choose_spec⟩

end InstalledBoot

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalDeployedFrozenBoots
section
/-! # Physical boot on the fully deployed signed site table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BigOperators

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r rw pinWidth pc a link ec axes d : ℕ}
    (reader : ChosenReader chart (R+1) r rw rw rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
local notation "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)

variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (L : Routing.WireLayout (R+1) r link) {reserve o field : ℕ}
    (t : Table (Fin reserve ⊕ Fin 0) o field) (task : SignedTaskArena.Layout) (exteriorBudget : ℕ)

local notation "tiles" => GridHosts.tileCount axes d
local notation "capacity" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "desc" => seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget capacity)
local notation3 (prettyPrint := false) "A₀" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local notation "dir" => freeDirectory R r (StartupArena.literal A₀) link tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) desc
local notation "gap" => 7*(Directory.Layout.candidates dir)
local notation "fresh" => StartupArena.next A₀+gap
local notation "origin" => Allocation.dest fresh reserve (Table.size t) o field
local notation "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth rw (paid.Entry ⊕ ι))
local notation "guesses" => Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
  (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
local notation3 (prettyPrint := false) "ordinary" => SignedTaskArena.withOrdinary S (fun _ => task) A₀
  (fun _ => origin) (fun _ => 0) (fun _ => query) (fun _ => guesses) (fun _ => reader.gates)
local notation3 (prettyPrint := false) "routed" => routingExtension (signedBudgetWords rw exteriorBudget)
  dir origin task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "places" u => reader.frozenTaskPlacement task A₀ u routed
local notation3 (prettyPrint := false) "pinned" u => CubeHeaderInstall.pinFields (places u).extension
  (Allocation.stop fresh reserve (Table.size t) o field rw) task.cube.header.d (task.cube.n+1)
  (task.cube.h*task.cube.b) task.cube.header.blocks reserve
  (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
local notation "first" => freeStartWith physical r 32 64 rw (k+1)


open RoutingISA.Evaluator JointHeader BorderVNP.Cube RoutingISA.CompactMachine

local notation3 (prettyPrint := false) "actual" => reader.deployedFrozenSites physical P S fit W pos sites edges ports copies bundles
  headerFactor L t task exteriorBudget
local notation3 (prettyPrint := false) "sewn" => SewnTape.wiring (regs:=64) (w:=rw) (ec:=ec) (width:=rw+1) physical fit
  ((actual).enrichedFree physical P (k+1) ec link) indexWidth
local notation3 (prettyPrint := false) "adOff" => adviceOffsetWith physical r 32 64 rw (k+1)
local notation3 (prettyPrint := false) "rawBase" => SignedTaskArena.rawAddress A₀ task.cube.header.profile task.cube.n
  task.cube.header.d task.cube.header.cap
local notation3 (prettyPrint := false) "off" => (A₀).literal/4
local notation3 (prettyPrint := false) "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
local notation3 (prettyPrint := false) "st" => Allocation.stripe fresh reserve (Table.size t) o field off ell
local notation3 (prettyPrint := false) "installed" u => Allocation.fields (pinned u) fresh reserve (Table.size t) o field off ell
local notation3 (prettyPrint := false) "loc" u => ReaderPlacement.inArena A₀ (places u).valuation (places u).entry (places u).totals (installed u)
local notation3 (prettyPrint := false) "pk" u => reader.packetAt (loc u)
local notation3 (prettyPrint := false) "args" => fun u : Fin (R+1) => (A₀).unitAddresses adOff (pk u)
local notation3 (prettyPrint := false) "geomBits" => GeometryAdvice.serialized (GeometryAdvice.packet (w:=rw) fresh
  (Allocation.packed fresh reserve (Table.size t) o field rw) t (fun i => (A₀).broadcastBase+1+Fin.val i))
local notation3 (prettyPrint := false) "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord) sites edges ports
  copies bundles (headerFactor*logWidth r (k+1))
local notation3 (prettyPrint := false) "frame" u => (sewn).transferFrame u L.header (A₀).broadcastBase
local notation3 (prettyPrint := false) "full" u => signedProfileExtension task (signedBudgetWords rw exteriorBudget) dir origin
  task.cube.cables task.cube.cells rawBase (Fin.val u) rw fresh reserve (Table.size t) o field off ell

/-- For all live indices, choose a physical boot on the deployed signed literal
before selecting any local continuation. The reference bits, signed guard budget,
original verifier rows and entire gate stripe are those of this same deployment. -/
theorem ChosenReader.deployedFrozenSites_boots (fixed : Routing.Block (R+1))
    (regions : JointRoom dir first a (signedBootStripe first) st) (copiesFit : reader.packetBitCount≤r)
    (memFit : (A₀).next<2^rw) (hw : 0<rw) (three : 2<R+1) (hdr : 0<L.header) (cap : L.header≤r*link)
    (clock : ∀ u, packetUnitBudget ((args) u).advice.count rw (frame u)
      ((sewn).pinLayout u ((args) u).ibase ((args) u).hbase ((args) u).starbase)≤S.limit.val) :
    (∀ u, ((args) u).Fitted sewn u (pk u) ((actual).publicWords u) adOff ∧
      (pk u).reference=(boxPinCodec (pairedTableParameters (k+1) s) reader.rankFits reader.boxFits).encode reader.star) ∧
    ∃ B : (pin : Fin indexWidth → Bool) → (x : {z // PositiveExterior sewn args pin rw z}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver sewn (actual).publicWords (actual).registers args pin x.val u,
    ∀ pin x u, let ad := (args) u
      let F := (sewn).processorFields u pin x.val ad.ibase ad.hbase ad.starbase
      let pub := (actual).publicWords u
      let header := observed L x.val fixed
      let m := (B pin x u).memory
      (B pin x u).used≤(actual).limit.val ∧ BootHeaderState F (frame u) ad.advice (pk u) pub header (B pin x u).out m ∧
        JointImage dir first a (signedBootStripe first) st [] geomBits strings u.val F ∧
        LocalRow.BootPins pub (frame u) (full u) header m ∧ ∀ j : Fin 81, m ((pub 0).val+31+j.val)=(full u) j := by
  have fitted (u : Fin (R+1)) : ((args) u).Fitted sewn u (pk u) ((actual).publicWords u) adOff := by
    change ((args) u).Fitted sewn u (pk u) ((reader.siteOperandsWith physical P ordinary (fun j => loc j)
      fit L.header u).bank ((ordinary).publicWords u)) adOff
    rw [reader.siteOperands_arenaWith physical P ordinary fit (fun j => (places j).valuation)
      (fun j => (places j).entry) (fun j => (places j).totals) (fun j => installed j) L u]
    exact fitted_programArena physical P actual fit L.header reader.packetBitCount u (pk u) ((ordinary).publicWords u)
      three hdr cap (reader.packetAt_length (loc u)).le copiesFit memFit
  refine ⟨fun u => ⟨fitted u,?_⟩,?_⟩
  · rfl
  let runs := reader.frozenSignedBoot physical P ordinary fit W pos sites edges ports copies bundles headerFactor
    (fun u => (places u).valuation) (fun u => (places u).entry) (fun u => (places u).totals) (fun _ => routed)
    L t (signedBootStripe first) (fun _ => []) gap (fun _ => task) (fun _ => rawBase) Fin.val (fun _ => rw)
    task.cube.header.d task.cube.n task.cube.header.blocks task.cube.b task.cube.h task.cube.s
    fixed regions copiesFit memFit hw (fun u => ⟨fitted u,clock u⟩)
  refine ⟨fun pin => (runs pin).choose,?_⟩
  intro pin x u ad F pub header m
  obtain ⟨paid,boot,real,cube,loaded⟩ := (runs pin).choose_spec x u
  have eqn : (installed u)=full u := by
    apply reader.deployedFrozenSites_fields
  refine ⟨paid,boot,real,eqn ▸ cube,?_⟩
  intro j
  exact (loaded j).trans ((congrFun (task.extension_joint rawBase u.val rw routed fresh reserve (Table.size t)
    o field off ell task.cube.header.d task.cube.n task.cube.header.blocks task.cube.b task.cube.h task.cube.s).symm j).trans
    (congrFun eqn j))

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalDeployedIssuedAddresses
section
/-! # Native reference addresses on the installed signed task -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Packing PackedHistoryCircuit VPVNP BurstRAM TeamContraction TeamContraction.ProcessorSlots
open RoutingISA RoutingISA.Pins RoutingISA.Transmission GeometryAdvice GeometryFrameEncoding
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins RoutingISA.Evaluator RoutingISA.CompactMachine
open RoutingISA.CellDispatch TeamSite
open scoped Classical

section Addresses

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E] {R r rw pinWidth : ℕ}
    (reader : ChosenReader chart (R+1) r rw rw rw pinWidth)

/-- Compute the actual reference and pin addresses once for a supplied
startup arena and signed task. The directory already carries the frozen
source counts and the gate stripe uses the actual reserved table size. -/
noncomputable def ChosenReader.deployedReferenceAddresses (area : StartupArena) (t : SignedTaskArena.Layout)
    (directory : Packing.Directory.Layout) (advice outside start profile gates outputs field : ℕ) :
    Fin (R+1) → UnitAddresses :=
  let origin := Allocation.dest start profile gates outputs field
  let route := routingExtension (signedBudgetWords rw outside) directory origin t.cube.cables t.cube.cells
  let stripe := GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount profile gates outputs field*rw) r
  fun u =>
    let placed := reader.frozenTaskPlacement t area u route
    let pinned := CubeHeaderInstall.pinFields placed.extension (Allocation.stop start profile gates outputs field rw)
      t.cube.header.d (t.cube.n+1) (t.cube.h*t.cube.b) t.cube.header.blocks profile
      (BorderVNP.Cube.Physical.declarationCap t.cube.n t.cube.header.d t.cube.header.blocks t.cube.b t.cube.h t.cube.s)
    let ext := Allocation.fields pinned start profile gates outputs field (area.literal/4) stripe
    area.unitAddresses advice (reader.packetAt (ReaderPlacement.inArena area placed.valuation placed.entry placed.totals ext))

end Addresses

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalDeployedSharedHeaderBoot
section
/-! # The chosen deployed boot on every exterior spelling the shared header -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BigOperators

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r rw pinWidth pc a link ec axes d : ℕ}
    (reader : ChosenReader chart (R+1) r rw rw rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
local notation "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)

variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (L : Routing.WireLayout (R+1) r link) {reserve o field : ℕ}
    (t : Table (Fin reserve ⊕ Fin 0) o field) (task : SignedTaskArena.Layout) (exteriorBudget : ℕ)

local notation "tiles" => GridHosts.tileCount axes d
local notation "capacity" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "desc" => seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget capacity)
local notation3 (prettyPrint := false) "A₀" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local notation "dir" => freeDirectory R r (StartupArena.literal A₀) link tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) desc
local notation "gap" => 7*(Directory.Layout.candidates dir)
local notation "fresh" => StartupArena.next A₀+gap
local notation "origin" => Allocation.dest fresh reserve (Table.size t) o field
local notation "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth rw (paid.Entry ⊕ ι))
local notation "guesses" => Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
  (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
local notation3 (prettyPrint := false) "ordinary" => SignedTaskArena.withOrdinary S (fun _ => task) A₀
  (fun _ => origin) (fun _ => 0) (fun _ => query) (fun _ => guesses) (fun _ => reader.gates)
local notation3 (prettyPrint := false) "routed" => routingExtension (signedBudgetWords rw exteriorBudget)
  dir origin task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "places" u => reader.frozenTaskPlacement task A₀ u routed
local notation3 (prettyPrint := false) "pinned" u => CubeHeaderInstall.pinFields (places u).extension
  (Allocation.stop fresh reserve (Table.size t) o field rw) task.cube.header.d (task.cube.n+1)
  (task.cube.h*task.cube.b) task.cube.header.blocks reserve
  (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
local notation "first" => freeStartWith physical r 32 64 rw (k+1)


open RoutingISA.Evaluator JointHeader BorderVNP.Cube RoutingISA.CompactMachine

local notation3 (prettyPrint := false) "actual" => reader.deployedFrozenSites physical P S fit W pos sites edges ports copies bundles
  headerFactor L t task exteriorBudget
local notation3 (prettyPrint := false) "sewn" => SewnTape.wiring (regs:=64) (w:=rw) (ec:=ec) (width:=rw+1) physical fit
  ((actual).enrichedFree physical P (k+1) ec link) indexWidth
local notation3 (prettyPrint := false) "adOff" => adviceOffsetWith physical r 32 64 rw (k+1)
local notation3 (prettyPrint := false) "rawBase" => SignedTaskArena.rawAddress A₀ task.cube.header.profile task.cube.n
  task.cube.header.d task.cube.header.cap
local notation3 (prettyPrint := false) "off" => (A₀).literal/4
local notation3 (prettyPrint := false) "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
local notation3 (prettyPrint := false) "st" => Allocation.stripe fresh reserve (Table.size t) o field off ell
local notation3 (prettyPrint := false) "installed" u => Allocation.fields (pinned u) fresh reserve (Table.size t) o field off ell
local notation3 (prettyPrint := false) "loc" u => ReaderPlacement.inArena A₀ (places u).valuation (places u).entry (places u).totals (installed u)
local notation3 (prettyPrint := false) "pk" u => reader.packetAt (loc u)
local notation3 (prettyPrint := false) "args" => fun u : Fin (R+1) => (A₀).unitAddresses adOff (pk u)
local notation3 (prettyPrint := false) "geomBits" => GeometryAdvice.serialized (GeometryAdvice.packet (w:=rw) fresh
  (Allocation.packed fresh reserve (Table.size t) o field rw) t (fun i => (A₀).broadcastBase+1+Fin.val i))
local notation3 (prettyPrint := false) "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord) sites edges ports
  copies bundles (headerFactor*logWidth r (k+1))
local notation3 (prettyPrint := false) "frame" u => (sewn).transferFrame u L.header (A₀).broadcastBase
local notation3 (prettyPrint := false) "full" u => signedProfileExtension task (signedBudgetWords rw exteriorBudget) dir origin
  task.cube.cables task.cube.cells rawBase (Fin.val u) rw fresh reserve (Table.size t) o field off ell

/-- A copied positive declaration supplies an input to the same deployed boot family
for every exterior wire assignment. Its physical receipt restores the supplied
header and every signed extension word at the actual team. -/
theorem ChosenReader.deployed_header_boot (fixed : Routing.Block (R+1))
    (regions : JointRoom dir first a (signedBootStripe first) st) (copiesFit : reader.packetBitCount≤r)
    (memFit : (A₀).next<2^rw) (hw : 0<rw) (three : 2<R+1) (hdr : 0<L.header) (cap : L.header≤r*link)
    (clock : ∀ u, packetUnitBudget ((args) u).advice.count rw (frame u)
      ((sewn).pinLayout u ((args) u).ibase ((args) u).hbase ((args) u).starbase)≤S.limit.val)
    (headerWidth : L.header = JointHeader.PositiveFields.width reserve task.cube.n task.cube.header.d
      task.cube.header.cap (R+1) task.dim rw)
    (pin : Fin indexWidth → Bool)
    (p : JointHeader.PositiveFields reserve task.cube.n task.cube.header.d task.cube.header.cap (R+1) task.dim rw)
    (wire : HeaderExterior L p.bits) :
    let chosen := reader.deployedFrozenSites_boots physical P S fit W pos sites edges ports copies bundles headerFactor
      L t task exteriorBudget fixed regions copiesFit memFit hw three hdr cap clock
    ∃ positive : PositiveExterior sewn args pin rw wire.val, ∀ u,
      let B := chosen.2.choose pin ⟨wire.val,positive⟩ u
      let ad := (args) u
      let F := (sewn).processorFields u pin wire.val ad.ibase ad.hbase ad.starbase
      let pub := (actual).publicWords u
      B.used≤(actual).limit.val ∧ BootHeaderState F (frame u) ad.advice (pk u) pub p.bits B.out B.memory ∧
        JointImage dir first a (signedBootStripe first) st [] geomBits strings u.val F ∧
        LocalRow.BootPins pub (frame u) (full u) p.bits B.memory ∧
        ∀ j : Fin 81, B.memory ((pub 0).val+31+j.val)=(full u) j := by
  intro chosen
  have positive := (positiveExterior_iff_fields sewn args pin L fixed hw (fun _ => rfl)
    (fun u => ((actual).publicWords u 0).val) (fun u => ((chosen.1 u).1).physical) headerWidth wire.val).mpr
    ⟨p,wire.property,fun other same => PositiveFields.bits_injective ((same fixed).symm.trans (wire.property fixed))⟩
  refine ⟨positive,?_⟩
  intro u B ad F pub
  obtain ⟨ticks,boot,image,pins,loaded⟩ := chosen.2.choose_spec pin ⟨wire.val,positive⟩ u
  have copied := wire.property fixed
  refine ⟨ticks,?_,image,?_,loaded⟩
  · exact (congrArg (fun received => BootHeaderState F (frame u) ad.advice (pk u) pub received B.out B.memory) copied).mp boot
  · exact (congrArg (fun received => LocalRow.BootPins pub (frame u) (full u) received B.memory) copied).mp pins

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedBareHeaderReceipts
section
/-! # The actual header-copy subtraces of the deployed signed reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BigOperators

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r rw pinWidth pc a link ec axes d : ℕ}
    (reader : ChosenReader chart (R+1) r rw rw rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
local notation "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)

variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (L : Routing.WireLayout (R+1) r link) {reserve o field : ℕ}
    (t : Table (Fin reserve ⊕ Fin 0) o field) (task : SignedTaskArena.Layout) (exteriorBudget : ℕ)

local notation "tiles" => GridHosts.tileCount axes d
local notation "capacity" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "desc" => seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget capacity)
local notation3 (prettyPrint := false) "A₀" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local notation "dir" => freeDirectory R r (StartupArena.literal A₀) link tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) desc
local notation "gap" => 7*(Directory.Layout.candidates dir)
local notation "fresh" => StartupArena.next A₀+gap
local notation "origin" => Allocation.dest fresh reserve (Table.size t) o field
local notation "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth rw (paid.Entry ⊕ ι))
local notation "guesses" => Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
  (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
local notation3 (prettyPrint := false) "ordinary" => SignedTaskArena.withOrdinary S (fun _ => task) A₀
  (fun _ => origin) (fun _ => 0) (fun _ => query) (fun _ => guesses) (fun _ => reader.gates)
local notation3 (prettyPrint := false) "routed" => routingExtension (signedBudgetWords rw exteriorBudget)
  dir origin task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "places" u => reader.frozenTaskPlacement task A₀ u routed
local notation3 (prettyPrint := false) "pinned" u => CubeHeaderInstall.pinFields (places u).extension
  (Allocation.stop fresh reserve (Table.size t) o field rw) task.cube.header.d (task.cube.n+1)
  (task.cube.h*task.cube.b) task.cube.header.blocks reserve
  (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
local notation "first" => freeStartWith physical r 32 64 rw (k+1)


open RoutingISA.Evaluator JointHeader BorderVNP.Cube RoutingISA.CompactMachine

local notation3 (prettyPrint := false) "actual" => reader.deployedFrozenSites physical P S fit W pos sites edges ports copies bundles
  headerFactor L t task exteriorBudget
local notation3 (prettyPrint := false) "sewn" => SewnTape.wiring (regs:=64) (w:=rw) (ec:=ec) (width:=rw+1) physical fit
  ((actual).enrichedFree physical P (k+1) ec link) indexWidth
local notation3 (prettyPrint := false) "adOff" => adviceOffsetWith physical r 32 64 rw (k+1)
local notation3 (prettyPrint := false) "rawBase" => SignedTaskArena.rawAddress A₀ task.cube.header.profile task.cube.n
  task.cube.header.d task.cube.header.cap
local notation3 (prettyPrint := false) "off" => (A₀).literal/4
local notation3 (prettyPrint := false) "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
local notation3 (prettyPrint := false) "st" => Allocation.stripe fresh reserve (Table.size t) o field off ell
local notation3 (prettyPrint := false) "installed" u => Allocation.fields (pinned u) fresh reserve (Table.size t) o field off ell
local notation3 (prettyPrint := false) "loc" u => ReaderPlacement.inArena A₀ (places u).valuation (places u).entry (places u).totals (installed u)
local notation3 (prettyPrint := false) "pk" u => reader.packetAt (loc u)
local notation3 (prettyPrint := false) "args" => fun u : Fin (R+1) => (A₀).unitAddresses adOff (pk u)
local notation3 (prettyPrint := false) "geomBits" => GeometryAdvice.serialized (GeometryAdvice.packet (w:=rw) fresh
  (Allocation.packed fresh reserve (Table.size t) o field rw) t (fun i => (A₀).broadcastBase+1+Fin.val i))
local notation3 (prettyPrint := false) "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord) sites edges ports
  copies bundles (headerFactor*logWidth r (k+1))
local notation3 (prettyPrint := false) "frame" u => (sewn).transferFrame u L.header (A₀).broadcastBase
local notation3 (prettyPrint := false) "full" u => signedProfileExtension task (signedBudgetWords rw exteriorBudget) dir origin
  task.cube.cables task.cube.cells rawBase (Fin.val u) rw fresh reserve (Table.size t) o field off ell

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4500000 in
/-- On every exterior with this copied header, split the real boot of each team at
the native read instruction. The startup frame, copied words and event lists all
belong to the same execution, before any routing or private calls. -/
theorem ChosenReader.deployed_header_receipts (fixed : Routing.Block (R+1))
    (regions : JointRoom dir first a (signedBootStripe first) st) (copiesFit : reader.packetBitCount≤r)
    (memFit : (A₀).next<2^rw) (hw : 0<rw) (three : 2<R+1) (hdr : 0<L.header) (cap : L.header≤r*link)
    (clock : ∀ u, packetUnitBudget ((args) u).advice.count rw (frame u)
      ((sewn).pinLayout u ((args) u).ibase ((args) u).hbase ((args) u).starbase)≤S.limit.val)
    (headerWidth : L.header = JointHeader.PositiveFields.width reserve task.cube.n task.cube.header.d
      task.cube.header.cap (R+1) task.dim rw)
    (pin : Fin indexWidth → Bool)
    (p : JointHeader.PositiveFields reserve task.cube.n task.cube.header.d task.cube.header.cap (R+1) task.dim rw)
    (wire : HeaderExterior L p.bits) :
    let chosen := reader.deployedFrozenSites_boots physical P S fit W pos sites edges ports copies bundles headerFactor
      L t task exteriorBudget fixed regions copiesFit memFit hw three hdr cap clock
    ∃ (positive : PositiveExterior sewn args pin rw wire.val) (h : ReturnedHeaders sewn pin wire.val L rw),
      h.ibase=(fun u => ((args) u).ibase) ∧ h.hbase=(fun u => ((args) u).hbase) ∧
      h.starbase=(fun u => ((args) u).starbase) ∧ h.dest=(fun u => ((args) u).dst) ∧
      ∀ u, let b := chosen.2.choose pin ⟨wire.val,positive⟩ u
        ∃ before : List (TeamRAM.Event rw), Runs ((actual).publicWords u)
          (TeamSiteEvents.macros (w:=rw) (siteLibrary SparseExterior.driver) (nativeClock (k+1))) unitStartup
          ((actual).registers u) (processorMemory ((sewn).processorFields u pin wire.val ((args) u).ibase
            ((args) u).hbase ((args) u).starbase) rw) before (h.regs u) (h.input u) ∧
          b.trace = before++(h.returned u).val.1 ∧
          (h.returned u).val.2=(b.out,b.memory) ∧ FlatAt (h.returned u).val.2.2 ((args) u).dst p.bits := by
  classical
  intro chosen
  obtain ⟨positive,truth⟩ := reader.deployed_header_boot physical P S fit W pos sites edges ports copies bundles headerFactor
    L t task exteriorBudget fixed regions copiesFit memFit hw three hdr cap clock headerWidth pin p wire
  let b := fun u => chosen.2.choose pin ⟨wire.val,positive⟩ u
  let mac := TeamSiteEvents.macros (w:=rw) (siteLibrary SparseExterior.driver) (nativeClock (k+1))
  have lane (u : Fin (R+1)) :
      ∃ (z : Bank rw) (m : Memory rw) (ret : Returns readBroadcast ((actual).publicWords u) mac z m),
        ((sewn).processorFields u pin wire.val ((args) u).ibase ((args) u).hbase ((args) u).starbase).ContainsInput m ∧
        (frame u).At (readings ((actual).publicWords u)) (readings m) ∧
        (∃ before : List (TeamRAM.Event rw), Runs ((actual).publicWords u) mac unitStartup ((actual).registers u)
          (processorMemory ((sewn).processorFields u pin wire.val ((args) u).ibase ((args) u).hbase
            ((args) u).starbase) rw) before z m ∧ (b u).trace=before++ret.val.1) ∧ ret.val.2=((b u).out,(b u).memory) := by
    obtain ⟨z,m,front,readEvents,chron,boot,copy⟩ := Runs.seq_iff.mp (b u).boot
    have fitted := (chosen.1 u).1
    obtain ⟨_,z',m',run,_,_,input,fields,_⟩ := jointPacket_run_coreWith physical P actual (fun u => pk u) link (k+1) ec
      fit u pin wire.val ((args) u).ibase ((args) u).hbase ((args) u).starbase ((actual).publicWords u) mac
      ((actual).registers u) (frame u) ((args) u).advice fitted.operands fitted.physical fitted.gather fitted.extended
      fitted.literalOffset fitted.packet fitted.reference
    obtain ⟨_,_,same⟩ := boot.unique_of_deterministic (by decide) run
    exact ⟨z,m,⟨(readEvents,(b u).out,(b u).memory),copy⟩,same.symm ▸ input,same.symm ▸ fields.broadcast,⟨front,boot,chron⟩,rfl⟩
  choose reg mem ret good resident front done using lane
  let h : ReturnedHeaders sewn pin wire.val L rw := ⟨(fun u => ((args) u).ibase),(fun u => ((args) u).hbase),
    (fun u => ((args) u).starbase),(fun u => ((args) u).dst),(actual).publicWords,(fun _ => mac),reg,mem,good,resident,
    (fun u => (chosen.1 u).1.physical),ret⟩
  refine ⟨positive,h,rfl,rfl,rfl,rfl,fun u => ?_⟩
  obtain ⟨ev,startup,time⟩ := front u
  refine ⟨ev,startup,time,done u,?_⟩
  change FlatAt (ret u).val.2.2 _ _
  rw [done u]
  exact (truth u).2.1.header

/-- The actual frozen operands put both pin arrays below the first cube header,
and the free directory uses the same literal and team dimensions as the sewn wiring. -/
theorem ChosenReader.deployed_route_bounds (room : (A₀).next+7*(dir).candidates≤task.cube.header.header) :
    (∀ u : Fin (R+1), (A₀).frame+13 < ((args) u).ibase ∧
      ((args) u).ibase+((sewn).pinLayout u ((args) u).ibase ((args) u).hbase ((args) u).starbase).count ≤
        task.cube.header.header) ∧
    (dir).processors=r ∧ (dir).literal=(sewn).program.length+(cutWidth (k+1)+
      (setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))) ∧ (dir).teams=R+1 := by
  refine ⟨?_,rfl,rfl,rfl⟩
  intro u
  change (A₀).frame+13<(A₀).ibase ∧ (A₀).ibase+(A₀).count≤task.cube.header.header
  have before : (A₀).ibase+(A₀).count≤(A₀).next := by
    unfold StartupArena.next StartupArena.hbase
    omega
  refine ⟨?_,by omega⟩
  unfold StartupArena.ibase StartupArena.broadcastBase StartupArena.dense
  omega

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalDeployedJointFront
section
/-! # Local front clocks of the native frozen boot dictionary -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BigOperators

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r rw pinWidth pc a link ec axes d : ℕ}
    (reader : ChosenReader chart (R+1) r rw rw rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
local notation3 (prettyPrint := false) "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
local notation3 (prettyPrint := false) "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)

variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (L : Routing.WireLayout (R+1) r link) {reserve o field : ℕ}
    (t : Table (Fin reserve ⊕ Fin 0) o field) (task : SignedTaskArena.Layout) (exteriorBudget : ℕ)

open Packing.RoutingOutputs CubeHeaderInstall
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.LabelIndex Cube.MeanChoice Crossing Packing CellAddresses
open CellAddressPhysical CellAddressCircuit RoutingISA.Evaluator LocalRow TeamContraction.JointHeader CompactMachine
open ScheduleClock CellMacro.Generator TeamContraction.ProcessorSlots.BootedPinStart

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 9500 in
/-- Charge every team of this prefix of the boot dictionary selected by running
the deployed signed site. The real row writers calibrate the common route. -/
theorem ChosenReader.deployed_joint_prefix_early :
    let tiles := GridHosts.tileCount axes d
    let capacity := seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
    let desc := seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget capacity)
    let A₀ := reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
    let dir := freeDirectory R r (StartupArena.literal A₀) link tiles
      (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) desc
    let gap := 7*(Directory.Layout.candidates dir)
    let fresh := StartupArena.next A₀+gap
    let origin := Allocation.dest fresh reserve (Table.size t) o field
    let routed := routingExtension (signedBudgetWords rw exteriorBudget)
      dir origin task.cube.cables task.cube.cells
    let places := fun u : Fin (R+1) => reader.frozenTaskPlacement task A₀ u routed
    let pinned := fun u : Fin (R+1) => CubeHeaderInstall.pinFields (places u).extension
      (Allocation.stop fresh reserve (Table.size t) o field rw) task.cube.header.d (task.cube.n+1)
      (task.cube.h*task.cube.b) task.cube.header.blocks reserve
      (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
    let off := StartupArena.literal A₀/4
    let ell := GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
    let sitePlace := fun u : Fin (R+1) => ReaderPlacement.inArena A₀
      (places u).valuation (places u).entry (places u).totals (Allocation.fields (pinned u) fresh reserve (Table.size t) o field off ell)
    let deployed := reader.deployedFrozenSites physical P S fit W pos sites edges ports
      copies bundles headerFactor L t task exteriorBudget
    let slot₀ := adviceOffsetWith physical r 32 64 rw (k+1)
    let packet₀ := fun u : Fin (R+1) => reader.packetAt (sitePlace u)
    let op₀ := fun u : Fin (R+1) => (A₀).operands u slot₀ (packet₀ u)
    let args := fun u : Fin (R+1) => (A₀).unitAddresses slot₀ (packet₀ u)
    let machine := wiringWith physical P deployed indexWidth link (k+1) ec fit
    let pub := (deployed).publicWords
    let registers := (deployed).registers
    let ar := task.cube
    let ctl := controlsBase origin (ar).cables (ar).cells (dir).entries ((dir).teams*(dir).sites)
    let tabs := bases origin (ar).cables (ar).cells (dir).entries
    ∀ (profile : List Bool) (claims : List (List Bool)) (pad : ℕ) (word : Broadcast (ar).n (ar).header.d (ar).header.cap)
    {dim nSites nPorts wordDepth portWidth bitWidth : ℕ} {Port σ : Type} [Fintype Port] [Fintype σ] {bits : Port → ℕ}
    (N : Network dim Port bits) (cell : N.Site → Fin (ar).cells) (amount : N.Site → ℕ)
    (siteID : N.Site ↪ Fin nSites) (edgeID : N.Edge ↪ Fin (ar).cables) (portID : Port ↪ Fin nPorts)
    (F : Fields nSites (ar).cables nPorts (ar).cells wordDepth portWidth bitWidth σ) {z : σ → Bool}
    (original : Fin (dir).entries ↪ N.Site) (live : (Fin (dir).teams × Fin (dir).sites) ↪ Port)
    (_liveWidth : ∀ l, bits (live l)=(dir).block) (_bounds : dir.DestinationBounds)
    (fixed : Routing.Block (R+1)),
    let first := freeStartWith physical r 32 64 rw (k+1)
    let stripe := Allocation.stripe fresh reserve t.size o field off ell
    let bf := fun i : Fin (R+1) => machine.transferFrame i (args i).header (args i).dst
    let loc := fun i : Fin (R+1) => machine.pinLayout i (args i).ibase (args i).hbase (args i).starbase
    ∀ (regions : JointRoom dir first a (signedBootStripe first) stripe)
      (copiesFit : reader.packetBitCount≤r) (memFit : A₀.next<2^rw) (hw : 0<rw) (three : 2<R+1)
      (hdr : 0<L.header) (cap : L.header≤r*link) (bootClock : ∀ u, packetUnitBudget (args u).advice.count rw
        (bf u) (loc u)≤S.limit.val) (col : Fin indexWidth → Bool) (extWire : {v // PositiveExterior machine args col rw v}),
      let selected := reader.deployedFrozenSites_boots physical P S fit W pos sites edges ports
        copies bundles headerFactor L t task exteriorBudget fixed regions copiesFit memFit hw three hdr cap bootClock
      let crew := selected.2.choose col extWire
      ∀ tuple : PinStart.JointPrefix task.id (fun i => (crew i).start),
      let rr := NativeDemands.rows N cell edgeID portID dir original live task.p.privateGap
      let cpu := fun i : Fin (R+1) => machine.processorFields i col extWire.val (args i).ibase (args i).hbase (args i).starbase
      let sub := fun i : Fin (R+1) => (tuple i).1
      let pinRun := fun i : Fin (R+1) => (crew i).pins (tuple i).1
      let used := fun i : Fin (R+1) => (crew i).used+traceCost (pinRun i).val.1
      let lib := fun i : Fin (R+1) => install SparseExterior.driver (k+1) (crew i).start.routines
      let init := fun i : Fin (R+1) => processorMemory (cpu i) rw
      let Full := fun i : Fin (R+1) => Returns (withStartup pinGeometry) (pub i) (lib i) (registers i) (init i)
      let header := padded (spelling (profile++DeclarationBits.spelling word) claims) pad
      let axis := Fin.ofNat (ar.n+1) (readCode (ar.n+1) word.1)
      let geoCost := GeometryAdviceRate.ticks t.size reserve o field rw
      let cost := fun i : Fin (R+1) => jointBudget (packet₀ i).bits.length rw+(bf i).readTicks+2+
        ((pinSetup.slots+17*(op₀ i).layout.count+1)+geoCost)
      let vst := fun i : Fin (R+1) => PinStart.visits task.id (fun j => (crew j).start) (tuple i)
      ∀ (_net : Represents N cell amount siteID edgeID portID F z) (_ids : ∀ c,(F.cells c).val=c.val)
    (_wireFit : ∀ c, guessedSize N cell c+siteSize N cell c amount+suppliedSize N cell c<2^bitWidth)
    (_hk : portWidth≤bitWidth) (_hb : bitWidth≤rw) (_positive : 0<ar.cells)
    (_privateTail : dir.entries*dir.description≤dir.teams*dir.processors*(dir.literal/2))
    (_shape : profile.length=reserve) (_length : header.length=L.header)
    (_ends : ctl+28≤ar.header.header)
    (_words : Directory.ISA.wordBound (Directory.ISA.placementBound dir tabs.privatePairs tabs.livePairs ar.cellStride)<2^rw)
    (_teamCount : ar.teams=R+1) (_processors : 0<r)
    (_guard : SelectedRawWriterRoom ar dir rw exteriorBudget A₀.next reserve t.size o field)
    (_sparse : ExternalSew.intercellWidth N cell≤2*dir.teams*exteriorBudget)
    {α ξ : ℝ} (_table : RouteTableInputs ar dir α ξ (k+1) rw A₀.frame link)
    (_fixedBudget : exteriorBudget=TeamScales.exterior ξ r (k+1))
    (_lit : A₀.literal≤TeamScales.literal α (k+1)) (_headerRoom : (L.header:ℝ)≤r*((k+1:ℕ):ℝ)^(24/25:ℝ))
    (_bound : CoreAt α ξ (k+1)) (budget : PhaseCharges)
    (_window : ∀ after : ℕ → ℕ, let lab := LabelIndex.layout A₀.frame after
      lab.cells=ar.cells → lab.cableCount=ar.cables → lab.deliveryCount=rr.length → lab.labels=ar.alphabet →
      2048*(exteriorBudget+(R+1+1)^3+(rr.length+ar.header.d.choose 2)+r+1)≤budget.core ∧
        geoCost+beforeDirectory (R+1) dir.sites dir.entries+
          rawScheduleTicks ar A₀.frame A₀.broadcastBase axis.val R rr.length after≤budget.before)
    (_decoded : ∀ i : Fin (R+1), ∃ (dest : ℕ) (values : Fin o → ℕ) (ret : (Full i)),
      ProfilePaths (withStartup pinGeometry) (crew i).start.guessWidth (pub i) (lib i) (registers i)
        (init i) True (cost i) dest values
        (BootResidence (F:=(cpu i)) A₀ i slot₀ (packet₀ i) (bf i) (args i).advice (pub i) (lib i)
          header (init i) (registers i)) ∧
      ret.val.1.flatMap TeamRAM.Event.choices=List.ofFn (sub i) ∧
      PublishedPin task dir N cell edgeID portID original live A₀ i slot₀ (packet₀ i) origin task.p.privateGap (bf i)
        header (cpu i) (pub i) (lib i) (sub i) (pinRun i).val.2.1 (pinRun i).val.2.2 ret.val.2.1 ret.val.2.2
          (used i) (traceCost ret.val.1) ∧
      Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) z origin (readings ret.val.2.2) ∧
      ∀ j : Fin 37, readings ret.val.2.2 (ctl+j.val)=task.controls j.val),
    ∀ u, (crew u).used+traceCost (pinRun u).val.1+traceCost (vst u).profile.val.1+
      traceCost (vst u).routing.val.1≤budget.core+budget.before := by
  intro tiles capacity desc A₀ dir gap fresh origin routed places pinned off ell sitePlace deployed
    slot₀ packet₀ op₀ args machine pub registers ar ctl tabs profile claims pad word dim nSites nPorts wordDepth portWidth
    bitWidth Port σ _ _ bits N cell amount siteID edgeID portID F z original live liveWidth bounds fixed first stripe bf loc
    regions copiesFit memFit hw three hdr cap bootClock col extWire selected crew tuple rr cpu sub pinRun used lib init
    Full header axis geoCost cost vst net ids wireFit hk hb positive privateTail shape length ends words teamCount
    processors guard sparse α ξ table fixedBudget lit headerRoom bound budget window decoded
  classical
  let query := Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth rw (paid.Entry ⊕ ι))
  let guesses := Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
  let ordinary := SignedTaskArena.withOrdinary S (fun _ => task) A₀
    (fun _ => origin) (fun _ => 0) (fun _ => query) (fun _ => guesses) (fun _ => reader.gates)
  let extensions := fun u : Fin (R+1) => Allocation.fields (pinned u) fresh reserve t.size o field off ell
  have fitted (i : Fin (R+1)) : (op₀ i).Fits rw := by
    have h := reader.arena_fitsWith physical P ordinary fit (fun v => (places v).valuation)
      (fun v => (places v).entry) (fun v => (places v).totals) extensions L i hdr copiesFit memFit
    have op := reader.siteOperands_arenaWith physical P ordinary fit (fun v => (places v).valuation)
      (fun v => (places v).entry) (fun v => (places v).totals) extensions L i
    exact (congrArg (fun b : PacketOperands => b.Fits rw) op).mp h.1
  have block : 0<dir.block := by
    change 0<blockWidth (r*(k+1)) tiles
    have vp : 0<tiles := Fintype.card_pos
    apply Nat.pos_of_ne_zero
    intro zero
    have volume := (ceilDiv_le_iff_le_mul vp).mp zero.le
    have volumePos := Nat.mul_pos processors (Nat.succ_pos k)
    simp at volume
    omega
  let raw := SignedTaskArena.rawAddress A₀ ar.header.profile ar.n ar.header.d ar.header.cap
  let rcv := NativeDemands.receiver N cell edgeID portID dir original live task.p.privateGap bounds
  choose dest values ret paths digits pubRun image controls using decoded
  have choice := fun u => reader.deployedFrozenSites_profile_charge physical P S fit W pos sites edges ports copies
    bundles headerFactor L t task exteriorBudget u col extWire.val (crew u) (paths u) (sub u) (ret u) (digits u)
  choose dictionary spells dictAt costFit using choice
  have received := fun u => reader.deployedFrozenSites_pin_writer physical P S fit W pos sites edges ports copies bundles
    headerFactor L t task exteriorBudget profile claims pad word N cell amount siteID edgeID portID F original live liveWidth
    bounds task.id crew tuple u net ids wireFit hk hb positive privateTail (pf:=cpu u) (ad:=(args u).advice) (dictionary u) (spells u) (ret u) (digits u)
    ((paths u).memory (ret u) (sub u) (digits u)) (pubRun u) (image u) (controls u)
    shape length (fitted u) ends words teamCount processors guard sparse table
  choose epoch published mid scan atEpoch atPub empty paid scanAt scanCost sources inputSize pointers slotted rawInput
    rowPlacement writer dims using fun u => (received u).2.2.2
  let writer₀ := (slotted 0).some
  have budgetFits : exteriorBudget<2^rw := by
    calc exteriorBudget ≤ 1000000*exteriorBudget := Nat.le_mul_of_pos_left _ (by decide)
         _ ≤ 1000000*exteriorBudget*(R+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos R)
         _ < 2^rw := guard.scaled
  have originFit (i : Fin (R+1)) : (pub i 0).val=A₀.frame := by
    have pubAt := (reader.deployedFrozenSites_publication physical P S fit W pos sites edges ports copies bundles
      headerFactor L t task exteriorBudget i budgetFits).1
    exact (congrArg Fin.val (congrFun pubAt 0)).trans ((op₀ i).frameBase_word _ (fitted i))
  have pinRoom (u : Fin (R+1)) : A₀.frame+13<(args u).ibase ∧ (args u).ibase+(loc u).count≤ar.header.header := by
    change A₀.frame+13<A₀.ibase ∧ A₀.hbase≤ar.header.header
    refine ⟨?_,(Nat.le_add_right _ A₀.count).trans ((Nat.le_add_right A₀.next _).trans writer₀.rawEnd)⟩
    unfold StartupArena.ibase StartupArena.broadcastBase StartupArena.dense
    omega
  have fitsClock (u : Fin (R+1)) := window (readings (scan u).val.2.2) (dims u).1 (dims u).2.1
    (dims u).2.2.1 (dims u).2.2.2
  let rowPriv := NativeDemands.privatePair N cell edgeID portID dir original live task.p.privateGap
  let rowLive := NativeDemands.livePair N cell edgeID portID dir original live task.p.privateGap
  let sizes := fun i : Fin rr.length => (rr[i.val]'i.isLt).width
  let label := meanPackedLabel N cell rcv sizes (List.finRange ar.cells) ar.n ar.header.d (Nat.zero_lt_of_lt guard.two)
  let previous := routingExtension (task.extension raw 0 rw (signedBudgetWords rw exteriorBudget)) dir origin ar.cables ar.cells
  have localClock : ∀ u, ProfileClock (ar:=ar) task.id crew tuple u L.header reader.packetBitCount geoCost
      (deliveryScanTicks dir.entries (R+1) dir.sites) (scan u).val.2 budget := joint_calibrated_clocks (ar:=ar) (G:=machine) (pub:=pub) (reg:=registers) (args:=args)
    (D:=dir) (pp:=rowPriv) (lp:=rowLive) (frame:=A₀.frame) (hdr:=L.header) (α:=α) (ξ:=ξ)
    (atWriter:=fun i => (scan i).val.2) task.id crew tuple word label rcv epoch published empty scanAt (fun i => (writer i).some)
    table originFit (fun _ => rfl) (fun i => pointers i _) sources inputSize pinRoom (fun i => (selected.1 i).1.physical)
    writer₀ (atPub 0) rfl rfl rfl lit headerRoom previous fresh t.size o field off ell ctl profile claims pad (fixedBudget ▸ rawInput 0)
    (received 0).2.1 (fixedBudget ▸ (received 0).2.2.1) (NativeDemands.receiver_val N cell edgeID portID dir original live task.p.privateGap bounds) processors (Nat.le_refl 2) block budget reader.packetBitCount
    geoCost bound (fixedBudget ▸ (fitsClock 0).1) (fun i => (fitsClock i).2)
  intro u
  have count := reader.packetAt_length (sitePlace u)
  have operands := reader.deployedFrozenSites_frontOperands physical P S fit W pos sites edges ports copies bundles headerFactor
    L t task exteriorBudget u
  apply localClock u (dictionary u) (scan u) operands.2.2.1 (operands.2.1.trans_eq count) copiesFit (spells u)
  · change traceCost ((dictionary u) (sub u)).val.1 ≤ jointBudget reader.packetBitCount rw+(bf u).readTicks+2+
        (pinSetup.slots+17*((bf u).processors*(bf u).literal)+1)+geoCost
    rw [dictAt u,←count]
    exact costFit u
  · rfl
  · exact scanCost u

end Diagonal

end BorderVNP
end Computability
end OAI
end
