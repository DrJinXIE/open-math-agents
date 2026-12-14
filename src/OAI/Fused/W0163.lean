-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0148
import OAI.Fused.W0082
import OAI.Fused.B0371x1b
import OAI.Fused.W0043

-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedHostProgramTerm
section
/-! # Applying the calibrated host reader to its original native returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term PackedHistoryCircuit

private def issuedProgramApplication (reader source epochSource publication memory packet : Syntax)
    (publicBank : Option Syntax) : TermElabM Expr := do
  let reader ← mkProjection (← elabTerm reader none) `down
  let pin ← elabTerm source none
  let some call ← whnfUntil (← inferType pin) ``PublishedPin | throwError "expected the returned native pin"
  let epoch ← elabTerm epochSource none
  let published ← elabTerm publication none
  let equality ← elabTerm memory none
  let stored ← elabTerm packet none
  let some middle ← whnfUntil (← inferType equality) ``Eq | throwError "expected the middle RAM equality"
  let info ← getConstInfo ``PublishedPin
  let mut fields : NameMap Expr ← forallTelescope info.type fun parameters _ => do
    let mut fields : NameMap Expr := {}
    for parameter in parameters, value in call.getAppArgs do
      fields := fields.insert (← parameter.fvarId!.getUserName) value
    return fields
  fields := fields.insert `middle middle.getAppArgs[2]! |>.insert `pin pin |>.insert `epoch epoch
    |>.insert `published published |>.insert `epochMemory equality |>.insert `stored stored
  if let some bank := publicBank then fields := fields.insert `pub (← elabTerm bank none)
  forallTelescopeReducing (← inferType reader) fun parameters _ => do
    let mut result := reader
    for parameter in parameters do
      let binder ← parameter.fvarId!.getUserName
      let field := match binder with
        | `used => `usedPin
        | `cost => `profCost
        | `regs => `preRegs
        | `seen => `prePlace
        | name => name
      let some value := fields.find? field | throwError "missing native host parameter {field}"
      result := mkApp result value
      if binder == `stored then return result
    throwError "expected the complete host reader"

/-- Apply the host reader on the clock, registers and memory actually retained by this publication. -/
elab "issuedHostProgram% " reader:term:max pin:term:max epoch:term:max published:term:max
    memory:term:max packet:term:max : term =>
  issuedProgramApplication reader pin epoch published memory packet none

/-- Read these same returns with the public bank of the registered processor. -/
elab "issuedHostProgramOn% " reader:term:max bank:term:max pin:term:max epoch:term:max
    published:term:max memory:term:max packet:term:max : term =>
  issuedProgramApplication reader pin epoch published memory packet (some bank)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalFundedPlacementReturn
section
/-! # The original funded return at the two observed cable placements -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term RoutingISA.Evaluator RoutingISA.SignedTaskArena

/-- Put the original slotted writer and its signed report at the funded reader's
private and live placements using the cable-count equation in the same observation. -/
def fundedRowsWithRecordedSlots (reader cables writer report : Expr) : MetaM Expr := do
  let next ← whnf (← inferType reader)
  unless next.isForall && next.bindingName! == `slotted do
    throwError "expected the original funded slotted writer"
  let actual ← fundedNativeWriterAt cables writer next.bindingDomain!
  unless actual.isAppOf ``SlottedWriter.atEqualPlacements do
    throwError "expected the returned writer's private and live placement equality"
  let placements := actual.appArg!
  let retained ← mkAppM ``ReportWords.withEqualPlacements #[report, placements]
  return mkApp2 reader actual retained

/-- Finish an original sparse read with its actual observed cable rows, supplied
widths, bank addresses and mixed memories. Both private placement and signed
publication use the original edge index of that same funded field. -/
elab "fundedOriginalReportAtPlacements% " reader:term:max " at " "[" observations:term,* "]"
    " using " writer:term:max retained:term:max room:term:max : term => withoutErrToSorry do
  let fields ← observations.getElems.mapM fun t => elabTerm t none
  unless fields.size == 6 do throwError "expected the six original physical observations"
  let first ← exprToSyntax fields[0]!
  let wires ← elabTerm (← `(originalFundedCableRows% $first)) none
  let source := mkAppN (← elabTerm reader none) (fields.set! 0 wires)
  let slotted ← elabTerm writer none
  let words ← elabTerm retained none
  let some issued ← whnfUntil (← inferType slotted) ``SlottedWriter |
    throwErrorAt writer "expected the attained slotted writer"
  let #[_, _, _, _, _, pins, _, placed, base, inventory, enumeration, host, id, width] := issued.getAppArgs |
    throwErrorAt writer "unexpected original writer coordinates"
  let some saved ← whnfUntil (← inferType words) ``ReportWords |
    throwErrorAt retained "expected the returned signed report"
  let #[_, _, _, written, _, _] := saved.getAppArgs |
    throwErrorAt retained "unexpected signed report coordinates"
  let bank := mkAppN source #[base, placed, written, inventory, enumeration, host, id, width, pins]
  return mkApp (← fundedRowsWithRecordedSlots bank fields[0]! slotted words) (← elabTerm room none)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSlottedReturnedReport
section
/-! # The slotted row and the held report on one owner return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube SignedTaskArena Packing

/-- The earlier slotted writer and the retained report refer to the same
published memory once the owner return identifies the public registers. -/
def SlottedWriter.onReportReturn {w base : ℕ} {a : Layout} {d : Directory.Layout}
    {pp lp : ℕ → ℕ × ℕ} {pins : Pins.Layout} {pub active : Arg → Word w}
    {slotted output : Memory w} {I : Type*} [Fintype I]
    {cell : I → Fin a.cube.cells} {key : I ↪ ℕ} {width : I → ℕ}
    (writer : SlottedWriter a.cube d pp lp pins pub slotted base cell key width)
    (publicEq : active=pub)
    (stored : output=Directory.ISA.publish slotted (pub 0).val base (d.directory pp lp))
    {written result : ℕ → ℕ}
    (held : ReportWords a (active 0).val (readings output) written result true) :
    (SlottedWriter a.cube d pp lp pins active slotted base cell key width) ×'
      (ReportWords a (active 0).val (readings (Directory.ISA.publish slotted (active 0).val base (d.directory pp lp)))
        written result true) := by
  subst active
  subst output
  exact ⟨writer,held⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end
