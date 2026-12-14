-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0214
import OAI.Fused.W0232
import Lean.Util.CollectFVars

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarFundedReturnedFields
section
/-! # Funded sparse fields of the original calendar report -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace Diagonal
open Lean Meta
open VPVNP.BurstRAM TeamContraction.ProcessorSlots RoutingISA Evaluator SignedPrep DiagonalTallyCellReports

private def atHead (e : Expr) (n : Name) : MetaM Expr := do
  if e.isAppOf n then return e
  let some result ← whnfUntil e n | throwError "expected {n} while reading the returned native chart"
  return result

private def namedOperands (e : Expr) : MetaM (Array (Name × Expr)) := do
  let some n := e.getAppFn.constName? | throwError "expected a declared operand type"
  let mut t := (← getConstInfo n).type
  let mut fields := #[]
  for a in e.getAppArgs do
    fields := fields.push (t.bindingName!, a)
    t := t.bindingBody!.instantiate1 a
  return fields

private def fetch (fields : Array (Name × Expr)) (n : Name) : MetaM Expr := do
  let some x := fields.toList.lookup n | throwError "missing operand {n}; have {fields.map Prod.fst}"
  return x

private def pairAt (p : Expr) (i : Nat) : MetaM Expr := do
  let t ← whnf (← inferType p)
  let some n := t.getAppFn.constName? | throwError "expected a field pair"
  return mkProj n i p

/-- Use the original returned report, its true initial native state and its exact
report cursor from the chosen cut to fill the tested numerical compiler. -/
private def makeReturnedFields : MetaM Expr := do
  let .defnInfo raw ← getConstInfo ``SignedCalendarAt.frozenBareReportAssignments
    | throwError "expected the registered original report"
  lambdaTelescope raw.value fun xs _ => do
    let registry := mkAppN (← mkConstWithLevelParams raw.name) xs
    let some valueAt ← xs.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `values)
      | throwError "missing original source matrices"
    let values := xs[valueAt]!
    let static := xs.extract 0 valueAt
    let start := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenMarkedAssignedReportFields) static
    let first ← whnf (← inferType start)
    unless first.isForall && first.bindingName! == `funding do
      throwError "registered and funded calendar telescope disagree at {first.bindingName!}"
    let shape ← atHead (← inferType registry) ``BootedPinStart.BareAssignmentReturns
    let G ← fetch (← namedOperands shape) `G
    withLocalDeclD `funding first.bindingDomain! fun funding => do
      let family := mkProj ``PLift 0 registry
      forallBoundedTelescope (← inferType family) (some 2) fun fu _ => do
        let f := fu[0]!
        let u := fu[1]!
        let idx ← pairAt f 0
        let histField ← pairAt f 1
        let hist ← pairAt histField 0
        let routeField ← pairAt histField 1
        let rt ← pairAt routeField 0
        let proposed ← pairAt routeField 1
        let assignments ← pairAt proposed 1
        let present := mkAppN family fu
        let withDescription ← mkAppM ``Exists.choose_spec #[present]
        let receipt ← mkAppM ``Exists.choose_spec #[withDescription]
        let chosen ← mkAppM ``Classical.choice #[receipt]
        let exactArgs ← namedOperands (← atHead (← inferType chosen) ``ReportArgumentCut)
        let native := mkAppN start #[funding, values, hist, rt, u, assignments,
          ← fetch exactArgs `pub, ← fetch exactArgs `mac, ← fetch exactArgs `t,
          ← fetch exactArgs `v, ← fetch exactArgs `actual]
        let next ← whnf (← inferType native)
        unless next.isForall && next.bindingName! == `banks do
          throwError "expected the physical bank layout after the actual returned report"
        withLocalDeclD `banks next.bindingDomain! fun banks => do
          let pins ← mkAppM ``ExternalSew.freeBits #[G,idx]
          let paid := mkAppN native #[banks, ← fetch exactArgs `q,
            ← fetch exactArgs `description, chosen, pins]
          forallBoundedTelescope (← inferType paid) (some 2) fun binds _ => do
            unless binds.size == 2 do throwError "expected the marker memory and its evidence"
            let fields := mkProj ``PLift 0 (mkAppN paid binds)
            let cells ← mkLambdaFVars (fu ++ #[banks] ++ binds) fields
            let held ← mkAppM ``PLift.up #[cells]
            mkLambdaFVars (static ++ #[funding] ++ xs.extract valueAt xs.size) held

set_option maxRecDepth 14000
set_option maxHeartbeats 6000000
local elab "originalFundedFieldsType%" : term => do inferType (← makeReturnedFields)

/-- The sparse field readout on every original report, at its actual report cursor. -/
noncomputable abbrev SignedCalendarAt.OriginalFundedFieldsType : Type _ := originalFundedFieldsType%

/-- Use the actual original route and sampled report of each field and team to instantiate
the marked sparse compiler with its exact count and use data. -/
noncomputable def SignedCalendarAt.fundedReturnedFieldsAt : SignedCalendarAt.OriginalFundedFieldsType := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← makeReturnedFields)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalEmissionOrdinals
section
/-! # Original sparse field values and their global ordinals -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace Diagonal
open Lean Meta RoutingISA RoutingISA.FragmentRows

private inductive Component where
  | family
  | readType (result : Name)
  | readProof

/-- Read the conclusion from the original marked sparse emission at its actual
cell and clock. Check that no report-allocation or funding operand escapes
into the indexed mathematical result. -/
private def fromAssigned (part : Component) : MetaM Expr := do
  let .defnInfo shape ← getConstInfo ``SignedCalendarAt.OriginalFundedFieldsType
    | throwError "expected the signed original funded fields"
  forallTelescope shape.value fun outer pl => do
    let some packed ← whnfUntil pl ``PLift | throwError "expected the actual pointwise report compiler"
    forallTelescopeReducing packed.getAppArgs[0]! fun inner target => do
      let some assigned ← whnfUntil target ``SparseEmission.AssignedFields
        | throwError "expected checked assigned sparse fields"
      let source := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.fundedReturnedFieldsAt) outer
      let fields := mkAppN (mkProj ``PLift 0 source) inner
      let inspect ← mkConstWithLevelParams ``SparseEmission.AssignedFields.withOrdinals
      let read := mkAppN inspect (assigned.getAppArgs.push fields)
      let result ← inferType read
      let fixed ← outer.filterM (fun x => return (← x.fvarId!.getDecl).userName != `funding)
      let keys := #[`f,`u,`fit,`cc,`emission]
      let called ← inner.filterM (fun x => return keys.contains (← x.fvarId!.getDecl).userName)
      let names ← called.mapM (fun x => return (← x.fvarId!.getDecl).userName)
      unless names == keys do throwError "expected the real field, team and physical emission; obtained {names}"
      let binders := fixed ++ called
      let family ← mkLambdaFVars binders result
      if family.hasFVar then
        let free := (Lean.collectFVars {} family).fvarIds
        let escaped ← free.mapM fun x => return (← x.getDecl).userName
        throwError "assigned result still mentions discarded operands {escaped}"
      match part with
      | .family => return family
      | .readType n => mkForallFVars (outer ++ inner) (mkAppN (← mkConstWithLevelParams n) binders)
      | .readProof => mkLambdaFVars (outer ++ inner) read

set_option maxHeartbeats 5400000
set_option maxRecDepth 13000
local elab "originalEmissionOrdinalIndex%" : term => do inferType (← fromAssigned .family)

/-- Indices of an original calendar emission, including its actual field,
team, emitter fit and physical cell alignment. -/
noncomputable abbrev SignedCalendarAt.OriginalEmissionOrdinalIndex : Type _ := originalEmissionOrdinalIndex%

/-- The returned original cell sizes, sparse bytes, scheduled ordinals,
report tails, widths and physical field values, indexed by the true emission. -/
noncomputable def SignedCalendarAt.originalEmissionOrdinalResult : SignedCalendarAt.OriginalEmissionOrdinalIndex := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← fromAssigned .family)
    Lean.Elab.Tactic.replaceMainGoal []

local elab "fundedEmissionReadbackType%" : term => do
  fromAssigned (.readType ``SignedCalendarAt.originalEmissionOrdinalResult)

/-- Every completed marked compiler provides the numerical and ordinal result
on precisely its own original field, team and native emission. -/
abbrev SignedCalendarAt.FundedEmissionReadback : Prop := fundedEmissionReadbackType%

/-- Reading an actual returned field exposes the original roster order and
the complete sparse values without another source or execution. -/
theorem SignedCalendarAt.fundedReturnedOrdinalReadout : SignedCalendarAt.FundedEmissionReadback := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← fromAssigned .readProof)
    Lean.Elab.Tactic.replaceMainGoal []

/-- Use the native fragment emitter's own orientation of the cell equality.
The public fit and cell proofs are implicit and fixed by the last argument. -/
private def allOriginalEmissions : MetaM Expr := do
  let family ← getConstInfo ``SignedCalendarAt.originalEmissionOrdinalResult
  lambdaTelescope family.value! fun xs _ => do
    unless xs.size ≥ 5 do throwError "missing physical emission operands"
    let original := xs.extract 0 (xs.size-5)
    let fields := xs[xs.size-5]!
    let team := xs[xs.size-4]!
    let oldFit := xs[xs.size-3]!
    let some schema ← whnfUntil (← inferType xs.back!) ``SparseEmission
      | throwError "expected the actual sparse emission"
    let operands := schema.getAppArgs
    let align ← inferType operands.back!
    withLocalDecl `fit .implicit (← inferType oldFit) fun fit => do
      withLocalDecl `cc .implicit align fun cc => do
        let shape := mkAppN schema.getAppFn ((operands.extract 0 (operands.size-2)) ++ #[fit,cc])
        withLocalDeclD `e shape fun e => do
          let aligned ← mkEqSymm cc
          let result := mkAppN (← mkConstWithLevelParams family.name)
            (original ++ #[fields,team,fit,aligned,e])
          let statement ← mkForallFVars #[fields,team,fit,cc,e] result
          let index ← mkLambdaFVars original statement
          if index.hasFVar then throwError "an original fit or cell proof escaped"
          return index

local elab "allOriginalEmissionIndex%" : term => do inferType (← allOriginalEmissions)

/-- The calendar operands fixing the entire original emission roster. -/
noncomputable abbrev SignedCalendarAt.OriginalEmissionRosterIndex : Type _ := allOriginalEmissionIndex%

/-- The numerical values and order of all original sparse emissions. Applying
a proof to the issued field, team and emission recovers its native result. -/
noncomputable def SignedCalendarAt.AllOriginalEmissionOrdinals : SignedCalendarAt.OriginalEmissionRosterIndex := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← allOriginalEmissions)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI
end
