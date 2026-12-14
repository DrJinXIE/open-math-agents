-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Computability.BorderVNP.DiagonalCalendarWriterPostChosenClock
import OAI.Fused.W0249a
import OAI.Fused.W0247

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarClockFromOriginalRequests
section
/-! # The chosen signed clock from native writer requests on the original report family -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta

set_option maxRecDepth 26000
set_option maxHeartbeats 25600000
set_option cleanup.letToHave false

/-- Instantiate the leading binders in the stored native family in a single substitution.
This preserves its actual request domain, including the physical route and clock. -/
private def onOriginalOperands (family : Expr) (operands : Array Expr) : MetaM Expr := do
  let mut tail := family
  for _ in operands do
    let .forallE _ _ body _ := tail.consumeMData | return ← instantiateForall family operands
    tail := body
  return tail.instantiateRev operands

/-- Retain the name of the original report family in the public replay operation. -/
private def nameOriginalReplay : Expr → Expr
  | .forallE n t body bi =>
    .forallE (if n.eraseMacroScopes == `reports then `replay else n) t (nameOriginalReplay body) bi
  | e => e

/-- Read the same grid, source tables, pin and entries as the actual report checker.
The final proposition and its proof use the same bound request. -/
private def clockOnOriginalRequests : MetaM (List Name × Expr × Expr) := do
  let route ← getConstInfo ``SignedCalendarAt.routeInputsOnOriginalReports
  let issuance ← mkConstWithLevelParams ``SignedCalendarAt.allIssuedPostsOfRequests
  let clock ← mkConstWithLevelParams ``SignedCalendarAt.frozenChosenClockOfWriterPost
  let .defnInfo native ← getConstInfo ``SignedCalendarAt.NominalIssuedPostMap
    | throwError "expected the native writer's original request family"
  let .defnInfo chosen ← getConstInfo ``SignedCalendarAt.WriterPostChosenClockRequest
    | throwError "expected the chosen clock request at the frozen pin"
  let routeType := nameOriginalReplay route.type
  forallBoundedTelescope routeType (some routeType.getForallArity) fun allInputs result => do
    unless result.isAppOf ``SignedCalendarAt.FrozenRouteChecks do
      throwError "expected the selected calendar's actual route checks"
    let actual := result.getAppArgs
    unless allInputs.size ≥ 3 && actual.size ≥ 6 do throwError "missing the original pin, history or proposal"
    let setup := actual.extract 0 (actual.size - 6)
    let values := actual[actual.size - 6]!
    let h := actual[actual.size - 5]!
    let originalEntries := actual[actual.size - 4]!
    let entries := originalEntries.etaExpandedStrict?.getD originalEntries
    let inputs := allInputs.extract 0 (allInputs.size - 3)
    let some oper ← inputs.findM? (fun x => do
      return (← x.fvarId!.getUserName).eraseMacroScopes == `oper)
      | throwError "missing the frozen execution"
    let checked := mkAppN (← mkConstWithLevelParams route.name) inputs
    let rate ← mkAppM ``FrozenExecutionAt.post #[oper]
    let nativeArgs := setup ++ #[values, h, entries, rate, checked]
    let implication ← onOriginalOperands native.value nativeArgs
    let .forallE _ request _ _ := implication.consumeMData
      | throwError "missing the charge on the native requests"
    let originalClock := (mkAppN chosen.value setup).headBeta
    unless originalClock.isAppOf ``PostInputTarget do throwError "expected the calibrated clock map"
    let target := (mkApp originalClock.getAppArgs.back! h).headBeta
    unless target.isAppOf ``SignedCalendarAt.FrozenClockAtPin do throwError "expected the original clock at the encoded pin"
    withLocalDeclD `requests request fun requests => do
      let post := mkApp (mkAppN issuance nativeArgs) requests
      let atPin := mkAppN clock (setup ++ #[oper, values, h, entries, checked, post])
      let params := inputs.push requests
      return (route.levelParams, ← mkForallFVars params target, ← mkLambdaFVars params atPin)

open Elab.Command in
set_option Elab.async false in
run_cmd liftTermElabM do
  let (levels, statement, proof) ← clockOnOriginalRequests
  let name := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.clockFromOriginalRequests
  addDecl (.thmDecl { name, levelParams := levels, type := statement, value := proof })
  addDocStringCore name "Every native writer request on the original replay supplies the chosen signed clock at its encoded pin."

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarReportProgramTerm
section
/-! # Assembling the native pin at its authenticated original report inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal
open Lean Meta

/-- The original packet, cost and registration operators have the same calendar indices. Some
of them additionally need the numerical header bound immediately before the table values. -/
private def reportArity (op : Expr) (stored : Bool) : MetaM Nat := do
  let simple := if stored then 53 else 52
  forallBoundedTelescope (← inferType op) (some simple) (whnfType:=true) fun xs _ => do
    unless xs.size == simple do throwError "the operator omits an original calendar coordinate"
    let last := (← xs.back!.fvarId!.getDecl).userName.eraseMacroScopes
    if stored then
      if last == `stored then return simple
      if last == `reports || last == `replay then return simple+1
    else
      if last == `reports || last == `replay then return simple
      if last == `h then return simple+1
    throwError "unexpected original report coordinate {last}"

/-- Construct the kernel term for one native execution. Its measured time comes from these
writer requests, its sparse calls from these sites, and its registered returns from the same
measured original source. With a stored argument, all three operators see the very same family.
Sharing the resulting telescope keeps the complete dependent result practical to export. -/
def SignedCalendarAt.checkedOriginalReportProgram (siteName requestName runName : Name)
    (stored : Bool) : MetaM Expr := do
  let site ← mkConstWithLevelParams siteName
  let request ← mkConstWithLevelParams requestName
  let run ← mkConstWithLevelParams runName
  let siteSize ← reportArity site stored
  let requestSize ← reportArity request stored
  let runSize ← reportArity run stored
  let size := max siteSize (max requestSize runSize)
  let donor := if siteSize == size then site else if requestSize == size then request else run
  forallBoundedTelescope (← inferType donor) (some size) (whnfType:=true) fun xs _ => do
    let simple := if stored then 53 else 52
    let ordinary ← if size == simple then pure xs else do
      let index := size - (if stored then 5 else 4)
      unless (← inferType xs[index]!).isAppOfArity ``Fact 1 do
        throwError "the calendar header bound is missing"
      pure (xs.extract 0 index ++ xs.extract (index+1) size)
    let common := if stored then ordinary.pop else ordinary
    let select (arity : Nat) := if arity == size then xs else ordinary
    let valid := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.routeInputsOnOriginalReports) common
    let calls := mkAppN site (select siteSize)
    let requests := mkAppN request (select requestSize)
    let clock := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.clockFromOriginalRequests)
      (common.push requests)
    let registered := mkAppN run ((select runSize).push clock)
    let wired := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.fundedExecutionAtReportedPost)
      (common.pop ++ #[valid,clock,calls,registered,requests])
    let ctx ← instantiateLCtxMVars (← getLCtx)
    let .ok result := Kernel.check (← getEnv) ctx wired
      | throwError "the original site, paid writer and source runs do not fit the selected pin"
    unless (← whnfUntil result ``ChosenReader.WiredPinExecution).isSome do
      throwError "expected a complete native wired execution"
    let (claim,program) := ShareCommon.shareCommon' (← mkForallFVars xs result, ← mkLambdaFVars xs wired)
    let level ← getLevel claim
    let sort := mkSort level
    return mkAppN (mkConst ``PSigma.mk [level.succ,level])
      #[sort,mkLambda `Result .default sort (mkBVar 0),claim,program]

end Diagonal

end BorderVNP
end Computability
end OAI
end
