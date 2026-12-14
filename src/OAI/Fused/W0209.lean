-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0203
import OAI.Fused.W0165
import OAI.Fused.W0176
import OAI.Fused.W0154
import OAI.Fused.W0204
import OAI.Fused.W0192
import OAI.Fused.W0191

-- SOURCE OAI.Computability.BorderVNP.DiagonalCheckedRouteReadback
section
/-! # Retaining the returned sites of a selected routing frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

/-- The physical sites witnessing the same checked inputs used by the route
decoder, together with their original reached report states. -/
structure CheckedRouteReadback {A : Type} {P : Prop} {Q : Sort*} (route : A → P → Q)
    (W : A → Sort*) (reached : (a : A) → W a → Prop) where
  /-- The actual frame family and validated public declarations. -/
  inputs : CheckedRouteInputs route
  /-- The concrete publication sites on those exact frames. -/
  sites : W inputs.sites
  /-- The readback property proved for those exact sites. -/
  returned : reached inputs.sites sites

/-- Choose the installed frames and their authentic sites simultaneously. -/
noncomputable def CheckedRouteReadback.ofReturns {A : Type} {P : Prop} {Q : Sort*}
    (route : A → P → Q) {W : A → Sort*} {reached : (a : A) → W a → Prop}
    (frames : ∃ a, ∃ sites : W a, reached a sites) (checks : P) : CheckedRouteReadback route W reached :=
  ⟨⟨frames.choose,checks⟩,frames.choose_spec.choose,frames.choose_spec.choose_spec⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCheckedReportOnRoute
section
/-! # The reached reports at a checked calendar declaration -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Elab Term

/-- The report conjunct of the actual selected frame at its admitted
declaration. Keep the observed route's proof on the same exterior. -/
elab "returnedReportOnRoute% " readback:term:max declaration:term:max
    admission:term:max route:term:max : term => do
  let found ← elabTerm readback none
  let publicWord ← elabTerm declaration none
  let accepts ← elabTerm admission none
  let selected ← elabTerm route none
  let event := mkApp2 (mkProj ``CheckedRouteReadback 2 found) publicWord (mkApp accepts selected)
  return mkProj ``And 0 event

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPinnedRouteReadback
section
/-! # A checked route with the exact chosen native publication at every admitted broadcast -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w reserve dim tally : ℕ} {Edge : Type}
    {G : Wiring R r t d link inner n Edge} {args : Fin (R+1) → UnitAddresses}
    {live : Fin d → Bool} {L : WireLayout (R+1) r link} {fixed : Block (R+1)}
    {hw : 0<w} {size : ∀ u, (args u).header=L.header} {base : Fin (R+1) → ℕ}
    {fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u)}
    {ar : CubeArena.Layout}
local notation "cap" => declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s
variable {width : L.header=PositiveFields.width reserve ar.n ar.header.d
      (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s) (R+1) dim tally}
    {gen : Fragment IO}
    {U : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w}
    {ib hb sb : Fin (R+1) → ℕ}
    {pinWidth : ∀ x u, (U x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    {S : SourceReports ar owners} {rawPin : Fin d → Bool}
    {profile : Fin reserve → Bool} {claim : Fin ((R+1)*dim*tally) → Bool}

local notation "Fields" => PositiveFields reserve ar.n ar.header.d cap (R+1) dim tally
local notation3 (prettyPrint := false) "p(" c ")" => (⟨profile,c,claim⟩ : Fields)
local notation3 (prettyPrint := false) "head" => fun c : RawBroadcast ar => (p(c)).bits
local notation "headers" => positiveExteriorFieldsEquiv G args live L fixed hw size base fit width
local notation3 (prettyPrint := false) "PF(" c "," wire "," same ")" =>
  pinnedBroadcastFrame G args live L fixed hw size base fit ar width U ib hb sb pinWidth rawPin profile claim c wire same
variable {allowed : RawBroadcast ar → Prop} {template : DiagonalTallyPacketEmit.Frame} {entries : ℕ}


set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

/-- A decoder supplied with its own per-broadcast native builders and its
successful public tests. Each returned publication and report cut belongs to
the frame selected once for that very broadcast. -/
noncomputable def checkedReadbackOfPinnedBuilders {Passed : Prop} {Result : Sort*}
    (route : AdmittedPinnedFrames G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners S
      rawPin profile claim allowed template entries → Passed → Result)
    {Publication : ∀ (c : CheckedBroadcast ar) (_ : allowed c.val) (wire : WireLayout (R+1) r link)
      (same : wire.header=L.header), PF(c.val,wire,same) → Type*}
    {K : ∀ (c : CheckedBroadcast ar) (ok : allowed c.val) (wire : WireLayout (R+1) r link)
      (same : wire.header=L.header) (F : PF(c.val,wire,same)), F.Builders fixed id owners →
        Publication c ok wire same F → Prop}
    (real : ∀ (c : CheckedBroadcast ar) (ok : allowed c.val),
      ∃ (wire : WireLayout (R+1) r link) (same : wire.header=L.header) (F : PF(c.val,wire,same))
        (B : F.Builders fixed id owners), F.SourceAgreement fixed S B ∧ F.ObservedBuilders fixed id owners template entries B ∧
          ∃ sites : Publication c ok wire same F, K c ok wire same F B sites) (checks : Passed) :
    Diagonal.CheckedRouteReadback route
      (fun chosen => ∀ (c : CheckedBroadcast ar) (ok : allowed c.val),
        Publication c ok (chosen.wire c.val) (chosen.extent c.val) (chosen.frame c ok))
      (fun chosen sites => ∀ (c : CheckedBroadcast ar) (ok : allowed c.val),
        K c ok (chosen.wire c.val) (chosen.extent c.val) (chosen.frame c ok) (chosen.builder c ok) (sites c ok) ∧
        (chosen.frame c ok).ReportCutsOn fixed S (chosen.builder c ok) (chosen.source c ok)) := by
  exact Diagonal.CheckedRouteReadback.ofReturns route
    (admittedPinnedFrames_with_publications G args live L fixed hw size base fit ar width U ib hb sb pinWidth
      id owners S rawPin profile claim allowed template entries Publication K real) checks

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCheckedReturnedSitesTerm
section
/-! # Recovering the native decoder operands from returned pinned builders -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CalendarReturnedSiteElab

open Lean Elab Term Meta

private def headed (expression : Expr) (head : Name) : MetaM Expr := do
  let some result ← whnfUntil expression head | throwError "expected {head} in returned builder"
  pure result

/-- Recover the two families occurring in the original returned witness,
with the same raw header, layout, extent, frame and builder binders. -/
private def returnedFamilies (source : Expr) : MetaM (Expr × Expr × Level) := do
  forallBoundedTelescope (← inferType source) (some 2) (whnfType := true) fun header claim => do
    unless header.size == 2 do throwError "expected a raw header and its admission"
    let rec collect (now : Expr) (binders : Array Expr) : List Name → MetaM (Expr × Expr × Level)
      | nm :: rest => do
        let quant ← headed now ``Exists
        withLocalDeclD nm quant.getAppArgs[0]! fun binder =>
          collect (mkApp quant.getAppArgs[1]! binder) (binders.push binder) rest
      | [] => do
        let sourceFacts ← headed now ``And
        let reports ← headed sourceFacts.getAppArgs[1]! ``And
        let result ← headed reports.getAppArgs[1]! ``Exists
        let siteType := result.getAppArgs[0]!
        if siteType.containsFVar (binders[3]!.fvarId!) then
          throwError "site type depends on a builder"
        let sites ← mkLambdaFVars (header ++ binders.extract 0 3) siteType
        let property ← mkLambdaFVars (header ++ binders) result.getAppArgs[1]!
        return (sites, property, result.getAppFn.constLevels!.head!)
    collect claim #[] [`wire,`extent,`physicalFrame,`builder]

/-- Reuse the arguments already present in the recorded decoder instead of
resolving its large dependently typed arena and programs a second time. -/
private def decoderInputs (route : Expr) : MetaM (NameMap Expr) := do
  forallBoundedTelescope (← inferType route) (some 2) (whnfType := true) fun bs result => do
    unless bs.size == 2 do throwError "the decoder does not take the returned frames and checks"
    let dom ← headed (← inferType bs[0]!) ``TeamContraction.AdmittedPinnedFrames
    let info ← getConstInfo ``TeamContraction.AdmittedPinnedFrames
    let mut supplied ← forallBoundedTelescope info.type (some dom.getAppNumArgs) fun formals _ => do
      let mut map : NameMap Expr := {}
      for binder in formals, value in dom.getAppArgs do
        map := map.insert (← binder.fvarId!.getUserName) value
      pure map
    supplied := supplied.insert `Passed (← inferType bs[1]!)
    if !bs.any (fun x => result.containsFVar x.fvarId!) then
      supplied := supplied.insert `Result result
    return supplied

/-- Assemble only the arguments recorded in the real route and chosen source. The
kernel checks the resulting ordinary application when it is used as a term. -/
private def positional (route real checks : Expr) : MetaM Expr := do
  let (sites, property, siteSort) ← returnedFamilies real
  let supplied : NameMap Expr := (← decoderInputs route) |>.insert `route route |>.insert `Publication sites
    |>.insert `K property |>.insert `real real |>.insert `checks checks
  let info ← getConstInfo ``TeamContraction.checkedReadbackOfPinnedBuilders
  let fn ← mkConstWithFreshMVarLevels info.name
  let mut ty := info.instantiateTypeLevelParams fn.constLevels!
  let mut args := #[]
  while ty.isForall do
    let .forallE name domain body _ := ty | unreachable!
    let some v := supplied.find? name | throwError "decoder missing formal parameter {name}"
    if name == `Result || name == `Publication then
      let .sort level := domain.getForallBody | throwError "unexpected universe binder {name}"
      let actual ← if name == `Result then getLevel v else pure siteSort
      unless ← isLevelDefEq level actual do
        throwError "universe mismatch on {name}: {level} versus {actual}"
    args := args.push v
    ty := body
  let fn ← instantiateMVars fn
  return mkAppN fn args

/-- Apply the checked readback theorem to the route, its returned sites and its header checks. -/
elab "checkedReturnedSites% " dec:term "," src:term "," chk:term : term => do
  let route ← elabTerm dec none
  let real ← elabTerm src none
  let checks ← elabTerm chk none
  synthesizeSyntheticMVarsNoPostponing
  positional route real checks

end Diagonal.CalendarReturnedSiteElab

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedSitesAtAdmission
section
/-! # The selected sites at a registered route's admitted declaration -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal
open Lean Elab Term

/-- Apply the site family in a checked route readback at the actual declaration
and its admission proof. Its dependent frame stays the one chosen by the readback. -/
elab "selectedSitesOnRoute% " checked:term:max declaration:term:max
    admission:term:max route:term:max : term => do
  let found ← elabTerm checked none
  let word ← elabTerm declaration none
  let honest ← elabTerm admission none
  let selected ← elabTerm route none
  return mkApp2 (mkProj ``CheckedRouteReadback 1 found) word (mkApp honest selected)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalCandidateFamilyTerm
section
/-! # Recovering the selected route's candidate on its original native visit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open RoutingISA.Evaluator TeamContraction

open Lean Meta Elab Term in
/-- Quantify the actual reported bank, digits and native visit at every original field. -/
elab (name := originalCandidateFamily) "originalCandidateFamily% " writers:term:max returnedSites:term:max
    admissions:term:max planner:term:max : term => do
  let native ← elabTerm writers none
  let lookup ← elabTerm returnedSites none
  let admitted ← elabTerm admissions none
  let task ← elabTerm planner none
  let .forallE _ fieldType _ _ ← whnf (← inferType native) |
    throwError "expected the native writer on each original calendar field"
  withLocalDeclD `f fieldType fun field => do
    let fields := mkProj ``Sigma 1 field
    let hist := mkProj ``Sigma 0 fields
    let entries := mkProj ``Sigma 1 fields
    let submitted := mkProj ``Subtype 0 (mkProj ``Sigma 0 entries)
    let claim := mkProj ``Prod 0 (mkProj ``Sigma 1 entries)
    let checked := mkApp3 lookup (mkProj ``Sigma 0 field) hist claim
    let honest := mkApp admitted hist
    let physical := mkProj ``And 0 (mkApp native field)
    let seen := mkProj ``And 0 physical
    let same := mkProj ``And 1 physical
    let t ← exprToSyntax task
    let route ← exprToSyntax submitted
    let raw ← elabTerm (← `(SignedPrep.routeBroadcast ($t).cube _ $route)) none
    synthesizeSyntheticMVarsNoPostponing
    let selected ← exprToSyntax (← instantiateMVars raw)
    let registered ← exprToSyntax checked
    let accepted ← exprToSyntax honest
    let witnessed ← exprToSyntax seen
    let attained ← exprToSyntax same
    let report ← elabTerm (← `(sourceCandidateAtVisit%
      (returnedReportOnRoute% $registered $selected $accepted $route) $witnessed $attained)) none
    let reportType ← inferType report
    let sameType ← inferType same
    let statement ← mkForallFVars #[field] (mkApp2 (mkConst ``And) reportType sameType)
    let both := mkAppN (mkConst ``And.intro) #[reportType,sameType,report,same]
    let certificate ← mkLambdaFVars #[field] both
    let propositions := mkSort .zero
    let identity := mkLambda `p .default propositions (.bvar 0)
    return mkAppN (mkConst ``PSigma.mk [.ofNat 1,.zero]) #[propositions,identity,statement,certificate]

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarRegisteredSiteOperator
section
/-! # Selecting the installed publication of an original issued field -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta TeamContraction TeamContraction.ProcessorSlots

/-- Read the next input type from a calibrated family of original fields or
their returned sites. -/
def SignedCalendarAt.nextIssuedInput (operator : Expr) : MetaM Expr := do
  let .forallE _ input _ _ ← whnf (← inferType operator)
    | throwError "expected a family on the original fields or their publication sites"
  return input

private def publicationArguments (siteType : Expr) : MetaM (Expr × Expr) := do
  let some site ← whnfUntil siteType ``PreparationFrame.SelectedLookupSites
    | throwError "expected the enrolled publication sites"
  let args := site.getAppArgs
  -- The preparation frame and its return predicate are the final site parameters.
  let frame := args[args.size-2]!
  unless frame.getAppFn.isConstOf ``AdmittedPinnedFrames.frame do
    throwError "expected the frame of the original admitted field"
  let params := frame.getAppArgs
  return (params[params.size-2]!, params.back!)

/-- Select the genuine returned site at an original field. The readback takes
the native pin, history and claim. The certificate takes the field and a site
on its enrolled frame. Both are specialized to the same calendar data. -/
def SignedCalendarAt.selectIssuedSite (readback certificate f : Expr) : MetaM Expr := do
  let (raw, granted) ← publicationArguments (← SignedCalendarAt.nextIssuedInput (mkApp certificate f))
  let records := mkProj ``Sigma 1 f
  let clauses := mkProj ``Sigma 1 records
  let checked := mkAppN readback #[mkProj ``Sigma 0 f, mkProj ``Sigma 0 records,
    mkProj ``Prod 0 (mkProj ``Sigma 1 clauses)]
  return mkApp2 (mkProj ``CheckedRouteReadback 1 checked) raw granted

/-- Apply an original-selection certificate to the arguments recorded by
`withCheckedRouteOperands`. The certificate takes the execution whose grid
appears in the route checks, followed by those same entries and checks. -/
def SignedCalendarAt.certifyOnCheckedCalendar (operation : Name) (inputs calibrated : Array Expr) :
    MetaM Expr := do
  let some executionIndex ← inputs.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `oper)
    | throwError "expected the operative frozen calendar"
  let route ← getConstInfo ``SignedCalendarAt.FrozenRouteChecks
  let gridIndex ← forallTelescope route.type fun args _ => do
    let some i ← args.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `grid)
      | throwError "expected the frozen grid on this route"
    return i
  return mkAppN (← mkConstWithLevelParams operation) (calibrated.set! gridIndex inputs[executionIndex]!)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarFrozenRouting
section
/-! # The routed arena and original crossings of the calendar deployment -/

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

local notation "n₁" => l+1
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
local notation3 (prettyPrint := false) "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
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
local notation "J₁" => (fan S)^T₁*tiles
local notation "description" => seedDescriptionWidth (l+1) (r₁) axes (d₁) (header*logWidth (r₁) (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁) (Fintype.card (Direction axes))))
local notation "cap₁" => SeedPlan.profileReserve (r₁) (l+1)
local notation "ceiling₁" => geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) (r₁) (l+1)
local notation3 (prettyPrint := false) "dir₁" => freeDirectory (R₁) (r₁)
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description

/-- The two-field routing directory of the signed program's frozen verifier. -/
noncomputable def SignedCalendarAt.frozenDirectory : Directory.Layout := dir₁

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)


local notation3 (prettyPrint := false) "layout₁" => cal.frozenLayout chart reader chargeFit
local notation3 (prettyPrint := false) "initial₁" => reader.startupArenaWith (n:=l+1) (reg:=64)
  (prog₁) (a₁) (ℓ₁) (layout₁).header
local notation3 (prettyPrint := false) "located₁" => cal.locatedGateTable grid qpos position (initial₁)
local notation "X₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)

open Packing.RoutingOutputs

/-- The actual reserved gate table and its two appended banks occupy this
calendar reader's startup arena. Its route table, controls, destination
directory and private descriptions all fit before placement or pin data. -/
theorem SignedCalendarAt.locatedGateTable_routing
    (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1)) :
    let ar := (cal.frozenTask grid qpos position chart reader chargeFit).cube
    let dir := cal.frozenDirectory
    let t := located₁
    let base := Allocation.dest ((initial₁).next+7*dir.candidates) cap₁ (t.raw.reserve ceiling₁).size t.outputs (w₁)
    let ptr := bases base ar.cables ar.cells dir.entries
    SelectedRawWriterRoom ar dir (w₁) (X₁) (initial₁).next cap₁ (t.raw.reserve ceiling₁).size t.outputs (w₁) ∧
      RouteTableInputs ar dir scales.α (ξ₁) (l+1) (w₁) (initial₁).frame (ℓ₁) ∧
      controlsBase base ar.cables ar.cells dir.entries (dir.teams*dir.sites)+37≤ar.header.header ∧
      Directory.ISA.wordBound (Directory.ISA.placementBound dir ptr.privatePairs ptr.livePairs ar.cellStride)<2^(w₁) ∧
      dir.entries*dir.description≤dir.teams*dir.processors*(dir.literal/2) := by
  intro ar dir t base ptr
  let sy := _root_.OAI.Computability.BorderVNP.Cube.alphabet scales.α (l+1)
  let blk := _root_.OAI.Computability.BorderVNP.Cube.Physical.blocksFor ((R₁+1)*(X₁) : ℕ) (cube.h*cube.b) (sy^(cube.pred+1))
  let cap := _root_.OAI.Computability.BorderVNP.Cube.Physical.declarationCap cube.pred sy blk cube.b cube.h cube.width
  let dim := pairedTableParameters (l+1) (size₁) +
    Fintype.card (paid.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
  let length := JointHeader.PositiveFields.width cap₁ cube.pred sy cap (R₁+1) dim (b.physical.tally (l+1))
  let init : StartupArena := ⟨R₁+1,r₁,literal scales.α (l+1),b.physical.link (l+1),length,reader.packetBitCount⟩
  have initEq : initial₁ = init := by
    have arena := reader.frozenTask_startupArena (geo₁) (ℓ₁) (layout₁).header
    conv_rhs at arena => rw [(cal.frozenLayout_fields chart reader chargeFit).1,← grid.link_eq]
    exact arena
  have dirEq : dir=b.signedStartupDirectory (l+1) description :=
    (grid.template_directory (pins₁) (geo₁)).2
  have both := routing.table_at chart reader chargeFit header description ceiling₁ factor tiles J₁ t
    (initial₁) dir (ℓ₁) initEq dirEq grid.link_eq.symm
  have guard : SelectedRawWriterRoom ar dir (w₁) (X₁) (initial₁).next cap₁ (t.raw.reserve ceiling₁).size t.outputs (w₁) := both.1
  have literalEq : dir.literal = literal scales.α (l+1) := (grid.template_directory (pins₁) (geo₁)).1
  have short : dir.description≤dir.literal := by
    rw [literalEq]
    exact grid.geometricStorage.2.2.2.1.trans (Nat.div_le_self _ _)
  have tail : dir.entries*dir.description≤dir.teams*dir.processors*(dir.literal/2) := by
    rw [literalEq]
    change J₁*description≤(R₁+1)*(r₁)*(literal scales.α (l+1)/2)
    rw [← grid.count,Nat.mul_comm ((fan S)^T₁) copies₁]
    exact grid.geometricStorage.2.2.2.2
  obtain ⟨pack,shape⟩ := cal.locatedGateTable_shape grid qpos position (initial₁)
  let cells := CoverScale.sites (Cube D) (EnrichedOuter.depth S ((d₁)+1) T₁)
  let cables := (boundaryShape S ((d₁)+1) T₁).edges+4*(R₁+1)*tiles
  let depth := BottomReports.BundleSort.markedDepth cells J₁
  have cellEq : ar.cells=cells := by
    change CoverScale.sites (Cube D) (EnrichedOuter.depth S _ T₁) = _
    dsimp only [cells]
    rw [grid.depth_eq]
  have cableEq : ar.cables=cables := by
    change (boundary S _ T₁).edges+4*((R₁+1)*CoverScale.sites (Cube D) _)=_
    dsimp only [cables]
    rw [grid.depth_eq,grid.tiles_eq,Nat.mul_assoc]
    rfl
  have outs : t.outputs=PackedHistoryCircuit.TerminalCells.signedGridOutputCount ar.cables ar.cells
      dir.entries (dir.teams*dir.sites) 37 pack+(2^depth+2^depth) := by
    rw [cableEq,cellEq]
    exact shape
  exact ⟨guard,both.2,(guard.located_writer_fields pack depth outs short).1,
    (guard.located_writer_fields pack depth outs short).2,tail⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarHistoryWidth
section
/-! # Exterior crossing widths on each original deployed history -/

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
    {schedule : PackedHistoryCircuit.Normalized.SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales schedule (cube.pred+1) extra}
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
local notation3 (prettyPrint := false) "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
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

local notation "X₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)

open CellEntries Shortening Shortening.Adaptive Epoch.Round
attribute [local instance] portFintype

local notation3 (prettyPrint := false) "P₁" => (withStartup (signedBody (cube.cubeID paid))).program
local notation3 (prettyPrint := false) "free₁" => (cal.frozenSites grid qpos position chart reader chargeFit).enrichedFree
  (prog₁) (P₁) (l+1) (ec₁) (ℓ₁)
local notation3 (prettyPrint := false) "seed" => cal.seed.choose
local notation3 (prettyPrint := false) "nameSite" => (Fintype.equivFin (cal.frozenWitness.routedFine position).Site).toEmbedding
local notation3 (prettyPrint := false) "nameEdge" => (Fintype.equivFin (cal.frozenWitness.routedFine position).Edge).toEmbedding
local notation3 (prettyPrint := false) "namePort" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "tag" => ParseTable.signedLiteralCode (s:=size₁) ord

/-- On each original packed term, count actual crossings after installing the frozen
site's literals. The very same numbered cell assignment fits the label-index scanner
in the task selected before the term. -/
theorem SignedCalendarAt.frozenSites_history_width
    (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1))
    (table : (seedBundle (tape₁) axes (d₁) (order₁) position copies₁).Tables F) :
    let dir := cal.frozenDirectory
    let ar := (cal.frozenTask grid qpos position chart reader chargeFit).cube
    let x := fun _ : Unit => false
    let bottom := (seed).frozenLeaf (tape₁) (order₁) position cal.frozenWitness tag nameSite nameEdge namePort table x
    let M := (seed).compiled.machine
    ∀ h : (packHistory bottom M.epoch T₁).Index,
    let N := EnrichedTape.network (e:=paid) (S:=schedule) (pins:=pins₁) (prog₁) (geo₁).fits position free₁ grid.count M bottom rfl h
    let st := ((packHistory bottom M.epoch T₁).term h).val
    let number := Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth (e:=paid) schedule ((d₁)+1) T₁+1))
    let cell := fun v : N.Site => number (reduceMove (EnrichedOuter.depth (e:=paid) schedule ((d₁)+1) T₁) (st.route.origin v))
    intercellWidth N cell ≤ 2*(R₁+1)*(X₁) ∧
      _root_.OAI.Computability.BorderVNP.Cube.LabelIndex.wordEnvelope ar.alphabet
        (intercellWidth N cell+dir.teams*((dir.fields+1)*(dir.processors*dir.literal))) < 2^(w₁) := by
  classical
  intro dir ar x bottom M h N st number cell
  have widths : (seed).SewnWidths grid.count (ℓ₁) (X₁) (1/2) :=
    (congrArg (fun link => (seed).SewnWidths grid.count link (X₁) (1/2)) grid.link_eq).mp
      (routing.sewn header Q (seed)).choose_spec
  have sparse := (seed).frozen_signed_intercell_width (prog₁) (geo₁).fits cal.frozenWitness position tag
    nameSite nameEdge namePort table x (free₁) grid.count widths h number
  have guard := (cal.locatedGateTable_routing grid qpos position chart reader chargeFit routing).1
  exact ⟨sparse.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide : 0<2))),
    (seed).frozen_signed_label_envelope (prog₁) (geo₁).fits cal.frozenWitness position tag nameSite nameEdge
      namePort table x (free₁) grid.count widths h number guard rfl⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarPublicationRoom
section
/-! # Address and size bounds for publication on the deployed signed calendar -/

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

local notation "n₁" => l+1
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
local notation3 (prettyPrint := false) "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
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
local notation "J₁" => (fan S)^T₁*tiles
local notation "description" => seedDescriptionWidth (l+1) (r₁) axes (d₁) (header*logWidth (r₁) (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁) (Fintype.card (Direction axes))))
local notation "cap₁" => SeedPlan.profileReserve (r₁) (l+1)
local notation "ceiling₁" => geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) (r₁) (l+1)
local notation3 (prettyPrint := false) "dir₁" => freeDirectory (R₁) (r₁)
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)


local notation3 (prettyPrint := false) "layout₁" => cal.frozenLayout chart reader chargeFit
local notation3 (prettyPrint := false) "initial₁" => reader.startupArenaWith (n:=l+1) (reg:=64)
  (prog₁) (a₁) (ℓ₁) (layout₁).header
local notation3 (prettyPrint := false) "located₁" => cal.locatedGateTable grid qpos position (initial₁)
local notation "X₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)

open Packing.RoutingOutputs


private theorem publicationFloor (origin cables cells entries ports : ℕ) :
    origin ≤ controlsBase origin cables cells entries ports := by
  dsimp only [controlsBase,bases]
  omega

private theorem publicationStop {stop extra w : ℕ} (fit : 1000000*(stop+extra)+2*stop<2^w) : stop<2^w := by omega

private theorem publicationWord {ctl hdr w : ℕ} (below : ctl+37 ≤ hdr) (fit : hdr<2^w) : ctl+8<2^w := by omega

/-- The actual signed evaluator can represent the exterior budget, the
whole cube, its private directory and all control addresses on this same
calendar. These bounds are chosen before either free pin or header. -/
theorem SignedCalendarAt.frozenPublicationRoom
    (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1)) :
    let ar := (cal.frozenTask grid qpos position chart reader chargeFit).cube
    let dir := cal.frozenDirectory
    let tab := located₁
    let fresh := (initial₁).next+7*dir.candidates
    let dest := Allocation.dest fresh cap₁ (tab.raw.reserve ceiling₁).size tab.outputs w₁
    let ctl := controlsBase dest ar.cables ar.cells dir.entries (dir.teams*dir.sites)
    X₁<2^w₁ ∧ ar.stop<2^w₁ ∧ ar.cells≤2^w₁ ∧ fresh≤dest ∧ fresh≤ar.header.header ∧
      ctl+8<2^w₁ ∧ r₁≤tiles ∧ 0<r₁ ∧ 0<dir.literal/2 ∧
      dir.entries*dir.description≤dir.teams*dir.processors*(dir.literal/2) ∧
      dir.description≤dir.literal ∧ ar.teams=R₁+1 := by
  intro ar dir tab fresh dest ctl
  obtain ⟨guard,_,controls,_,privateWords⟩ := cal.locatedGateTable_routing grid qpos position chart reader chargeFit routing
  have native := cal.frozenSourceRoom grid qpos position chart reader chargeFit
  have headerFit := (cal.frozenControlFormats grid qpos position chart reader chargeFit).2.2.1
  have scaled := guard.scaled
  have xFit : X₁ < 2^w₁ := by
    apply lt_of_le_of_lt _ scaled
    exact (Nat.le_mul_of_pos_left _ (by decide : 0<1000000)).trans (Nat.le_mul_of_pos_right _ (by exact Nat.succ_pos _))
  have stop : ar.stop < 2^w₁ := publicationStop guard.rawSpace
  have stride : 0 < ar.cellStride := Nat.succ_pos _
  have cellFit : ar.cells ≤ 2^w₁ := ((Nat.le_mul_of_pos_right _ stride).trans (Nat.le_add_left ..)).trans stop.le
  have start : fresh ≤ dest := by dsimp only [dest,Allocation.dest,Allocation.temp]; omega
  have ceiling : ctl + 37 ≤ ar.header.header := controls
  have floor := publicationFloor dest ar.cables ar.cells dir.entries (dir.teams*dir.sites)
  have low : fresh ≤ ar.header.header := start.trans (floor.trans ((Nat.le_add_right ctl 37).trans ceiling))
  have budget : ctl+8<2^w₁ := publicationWord ceiling headerFit
  obtain ⟨same,_,_,_,_,halfPos,_,_,half,_,_⟩ := native
  rw [same] at halfPos half
  exact ⟨xFit,stop,cellFit,start,low,budget,grid.processors_le_tiles,stretch_one b.ρ (l+1),
    halfPos,privateWords,half.trans (Nat.div_le_self ..),rfl⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarArgumentRoom
section
/-! # Word and address bounds of the issued argument directory -/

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

local notation "n₁" => l+1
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
local notation3 (prettyPrint := false) "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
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
local notation "J₁" => (fan S)^T₁*tiles
local notation "description" => seedDescriptionWidth (l+1) (r₁) axes (d₁) (header*logWidth (r₁) (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁) (Fintype.card (Direction axes))))
local notation "cap₁" => SeedPlan.profileReserve (r₁) (l+1)
local notation "ceiling₁" => geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) (r₁) (l+1)
local notation3 (prettyPrint := false) "dir₁" => freeDirectory (R₁) (r₁)
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)


local notation3 (prettyPrint := false) "layout₁" => cal.frozenLayout chart reader chargeFit
local notation3 (prettyPrint := false) "initial₁" => reader.startupArenaWith (n:=l+1) (reg:=64)
  (prog₁) (a₁) (ℓ₁) (layout₁).header
local notation3 (prettyPrint := false) "located₁" => cal.locatedGateTable grid qpos position (initial₁)
local notation "X₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)

open Packing.RoutingOutputs


/-- The native argument-window constructor's shape and word comparisons all
hold on the original chosen calendar. The bound uses the whole raw area,
so it applies uniformly to every permitted placement and received row. -/
theorem SignedCalendarAt.frozenArgumentPublicationRoom
    (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1)) :
    let ar := (cal.frozenTask grid qpos position chart reader chargeFit).cube
    let dir := cal.frozenDirectory
    let tab := located₁
    let fresh := (initial₁).next+7*dir.candidates
    let dest := Allocation.dest fresh cap₁ (tab.raw.reserve ceiling₁).size tab.outputs w₁
    fresh≤dest ∧ dest<2^w₁ ∧ dir.teams≤2^w₁ ∧ dir.processors≤2^w₁ ∧ dir.fields≤2^w₁ ∧
      dir.literal<2^w₁ ∧ ar.cells≤2^w₁ ∧ ar.cellStride≤2^w₁ ∧ dest+3*ar.cables≤ar.header.header ∧
      LocalRow.templateLimit ar.n ar.b ar.h ar.K ar.s<2^w₁ := by
  intro ar dir tab fresh dest
  obtain ⟨_,stop,cellFit,start,_,ctlFit,_,procPos,half,_,_,_⟩ :=
    cal.frozenPublicationRoom grid qpos position chart reader chargeFit routing
  obtain ⟨guard,table,control,_,_⟩ := cal.locatedGateTable_routing grid qpos position chart reader chargeFit routing
  let ctl := controlsBase dest ar.cables ar.cells dir.entries (dir.teams*dir.sites)
  have below : dest+3*ar.cables≤ctl := by dsimp only [ctl,controlsBase,bases]; omega
  have destFits : dest<2^w₁ := ((Nat.le_add_right dest _).trans (below.trans (Nat.le_add_right ctl 8))).trans_lt ctlFit
  have raw : 1000000*(ar.stop+3*(dir.teams*(dir.processors*dir.literal)))+2*ar.stop<2^w₁ := by
    simpa only [Nat.mul_assoc] using guard.rawSpace
  have tot : dir.teams*(dir.processors*dir.literal)<2^w₁ := by omega
  have aPos : 0<dir.teams := Nat.succ_pos _
  have bPos : 0<dir.processors := procPos
  have cPos : 0<dir.literal := half.trans_le (Nat.div_le_self dir.literal 2)
  have prod := Nat.le_mul_of_pos_left (dir.processors*dir.literal) aPos
  have teamFits := (Nat.le_mul_of_pos_right dir.teams (Nat.mul_pos bPos cPos)).trans_lt tot
  have procFits := (Nat.le_mul_of_pos_right dir.processors cPos).trans_lt (prod.trans_lt tot)
  have litFits := (Nat.le_mul_of_pos_left dir.literal bPos).trans_lt (prod.trans_lt tot)
  have two : 2 ≤ 2^w₁ := by have m := guard.million; omega
  have cpos : 0<ar.cells := by change 0<Fintype.card (_ → Deck _); exact Fintype.card_pos
  have cellsEnd : ar.cells*ar.cellStride ≤ ar.stop := Nat.le_add_left _ _
  have stride := (Nat.le_mul_of_pos_left _ cpos).trans (cellsEnd.trans stop.le)
  have frameSpace : (initial₁).frame+112≤ar.header.header := table.frameBefore
  exact ⟨start,destFits,teamFits.le,procFits.le,two,litFits,cellFit,stride,
    below.trans ((Nat.le_add_right ctl 37).trans control),(guard.replay _ frameSpace).fixedFit⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end
