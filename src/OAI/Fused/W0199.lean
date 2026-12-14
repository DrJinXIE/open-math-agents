-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0175
import OAI.Fused.W0158
import OAI.Fused.W0186
import OAI.Fused.W0190
import OAI.Fused.W0118
import OAI.Fused.W0187
import OAI.Fused.W0105
import OAI.Fused.W0176
import OAI.Fused.W0137

-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateIssuedEmission
section
/-! # The actual fragment emitter recovered from the checked writer and report -/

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
variable {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}
    (counts : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)

open CompactMachine CellMacro.Generator TeamContraction.JointHeader TeamContraction.ProcessorSlots
open SignedTaskArena Physical.NativeAssignments GeometryAdvice Evaluator.ScheduleClock

set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

variable {n : ℕ} (U : Fin (R+1) → PinStart SparseExterior.driver n w) (active : PinStart.JointPrefix t.id U)
    (u : Fin (R+1))

local notation3 (prettyPrint := false) "V" => PinStart.visits t.id U (active u)
local notation3 (prettyPrint := false) "mp" => (V).reports.val.2.2
local notation3 (prettyPrint := false) "core" => (U u).pub
local notation3 (prettyPrint := false) "code" => install SparseExterior.driver n (U u).routines
local notation3 (prettyPrint := false) "sc" => FragmentRows.Layout.fromFrame (core 0).val (readings mp)
local notation3 (prettyPrint := false) "steps" => (argumentVisitsEquiv core code (V).reports.val.2.1 mp).symm (V).arguments
local notation3 (prettyPrint := false) "up" => receiving+7*d.candidates
local notation3 (prettyPrint := false) "dst" => Allocation.dest up (site u).profile.length (site u).gates (site u).outputs (site u).width
local notation3 (prettyPrint := false) "dataRows" => (d.directory pp lp).length

/-- The reconstructed public candidate and its own report determine the
fragment emitter on the original joint prefix, even for arbitrary guessed
report bits. Its registers and RAM are the states consumed by the first
native argument return. -/
theorem ReturnedCandidateReports.issuedEmissionOnPrefix
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (actual : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F
      original live host hdr body factors bank (b:=b) (gap:=gap) slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) counts (outputs:=outputs) (x:=x) q)
    (pubAt : (ep u 0).val=(core 0).val) (owned : out u=(V).owned.val.2.2)
    (assigned : host=cell ∘ original) (fresh : (site u).fresh=up) (destination : origin u=dst)
    {suffix : ℕ} (complete : TerminalCells.signedGridOutputCount t.cube.cables t.cube.cells d.entries
      (d.teams*d.sites) 37 suffix ≤ (site u).outputs)
    (caps : Header (base(u)) (origin u) t.cube.cables t.cube.cells d.entries (readings (site u).geometry))
    {l : ReportLayout} {cs : List (ReportCell l)} {cur : ReportCursor} {bl : CellBanks.Layout} {description : ℕ}
    (seed : PreparedReportInput core (V).controls.val.2.2 cs cur description)
    (alloc : ReportAllocation t.before t.after bl l cs cur) (bankAt : bl.bankStart=t.cube.cellBank)
    (arena : StartupArena) {res axes groups cap width inputs guesses gates : ℕ}
    (bounds : t.FinishAddresses arena (ctl(u)) res axes groups cap width w inputs guesses gates)
    (head : (core 0).val=arena.frame) :
    IssuedReportFrame t core mp (tables(u)).ends (ctl(u)) dataRows ∧
    ∃ (fit : (sc).Fits w (readings mp)) (cells : t.fragments.cells=(sc).cells) (e : FragmentRows.SparseEmission t sc mp fit cells),
      e.bank=(steps).1.val.2.1 ∧ e.output=(steps).1.val.2.2 ∧ FragmentRows.SparseGeometry t sc (tables(u)).ends (ctl(u)) ∧
      ∀ i : Fin 37, readings mp (ctl(u)+i.val)=t.controls i.val := by
  have loaded := (site u).input
  rw [actual.literal u] at loaded
  have native := (site u).receipt.native_entry t (site u).placement (f u) (actual.old u) (origin u)
    t.cube.cables t.cube.cells actual.pin actual.subtotal (site u).fresh (site u).gates (site u).outputs
    (site u).width (site u).off (site u).ell (site u).control (site u).profile (site u).claims
    (site u).pad raw (site u).actual loaded
  rw [actual.address u] at native
  have opened := actual.opened.2 u
  rw [assigned,pubAt,owned] at opened
  have placed := actual.place u
  rw [(site u).origin] at placed caps native opened
  have reserve : t.cube.header.header=Allocation.stop up (site u).profile.length (site u).gates (site u).outputs (site u).width w := by
    rw [←fresh]
    exact congrArg CubeHeaderInstall.Inputs.header (site u).input.geometry
  have report := (site u).issuedFragmentRoom t (fun v => Site.size (state v)) siteID edgeID portID F
    (prof:=(site u).profile.length) (gates:=(site u).gates) (words:=(site u).outputs) (width:=(site u).width)
    (tail:=suffix) (gap:=gap) (bankBits:=b) (original:=original) (live:=live)
    u (V).controls (V).reports hdr (actual.net u) actual.codes actual.widths actual.allocation
    (by rw [←destination]; exact actual.image u)
    (by rw [←destination]; exact placed)
    (by rw [←destination]; exact caps)
    bounds.endFit reserve complete
    (by rw [←destination]; exact native)
    (by rw [←destination]; exact opened) seed alloc bankAt
  rw [←destination] at report
  have rowsFit := (Nat.le_add_right dataRows (t.cube.header.d.choose 2)).trans (site u).input.records
  refine ⟨report,?_⟩
  exact PinStart.issuedEmissionAtFrame t U active u (tables(u)).ends (ctl(u)) dataRows arena bounds head report rowsFit


/-- The host word on this very owned return is the original receiving owner
recorded by the matching site's public scheduler. -/
theorem ReturnedCandidateReports.fundedOwnerWord
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (actual : ReturnedCandidateReports N t cell recv size raw (site) origin state siteID edgeID portID F
      original live host hdr body factors bank (b:=b) (gap:=gap) slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) counts (outputs:=outputs) (x:=x) q)
    (owned : out u=(V).owned.val.2.2) :
    ∀ c : Fin t.cube.cells, readings (V).owned.val.2.2 (t.cube.hostDirectory+2*c.val)=(owner c.val).val := by
  have loaded := (site u).input
  rw [actual.literal u] at loaded
  have entry := (site u).receipt.native_entry t (site u).placement (f u) (actual.old u) (origin u)
    t.cube.cables t.cube.cells actual.pin actual.subtotal (site u).fresh (site u).gates (site u).outputs
    (site u).width (site u).off (site u).ell (site u).control (site u).profile (site u).claims
    (site u).pad raw (site u).actual loaded
  have kept := (actual.opened.2 u).retained
  intro c
  rw [←owned]
  exact (t.retainedOwner entry ⟨kept.primary,fun i hi s₁ s₂ =>
    (kept.lower i hi s₁ s₂).trans (entry.low i hi),kept.tables⟩ c).trans
      (congrArg Fin.val ((site u).receipt.owners c))

variable {N t cell recv size raw site origin state siteID edgeID portID F original live host hdr body factors bank slot counts}

/-- The reporter's own directory publication, before its native ownership
and report scans. The indexed certificate fixes which site published it. -/
noncomputable abbrev ReturnedCandidateReports.sourcePublication
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (_ : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F
      original live host hdr body factors bank (b:=b) (gap:=gap) slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) counts (outputs:=outputs) (x:=x) q)
    (team : Fin (R+1)) : Memory w := (site team).published.val.2.2

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalAttainedFragmentEmission
section
/-! # The sparse fragment emitter on the recorded native visit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Lean Meta Elab Term DiagonalTallyCellReports PackedHistoryCircuit
open private originalOwner from OAI.Fused.W0190

/-- Recover each implicit argument of the fragment emission from the recorded
candidate, the prepared native input and its allocation, and the address calibration. -/
elab (name := issuedFragmentOnRecordedVisit) "issuedFragmentOnRecordedVisit% " candidate:term:max atVisit:term:max worker:term:max
    fresh:term:max destination:term:max complete:term:max caps:term:max
    seed:term:max alloc:term:max bounds:term:max head:term:max : term => do
  let (starts,reached,n) ← originalOwner (← elabTerm atVisit none)
  let explicit ← #[candidate,worker,fresh,destination,complete,caps,seed,alloc,bounds,head].mapM fun t => elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  let explicit ← explicit.mapM instantiateMVars
  let explicitNames := #[`actual,`u,`fresh,`destination,`complete,`caps,`seed,`alloc,`bounds,`head]
  let method := ``ReturnedCandidateReports.issuedEmissionOnPrefix
  let source ← getConstInfo method
  forallTelescope source.type fun fields _ => do
    let mut evidence := explicitNames.zip explicit
    evidence := evidence ++ #[ (`n,n), (`U,starts), (`active,reached) ]
    let names ← fields.mapM fun field => field.fvarId!.getUserName
    let mut operands : Array (Expr × Expr) := #[]
    for (sourceParam,patternHead) in #[(`actual,``ReturnedCandidateReports),(`seed,``PreparedReportInput),
        (`alloc,``ReportAllocation),(`bounds,``SignedTaskArena.Layout.FinishAddresses)] do
      let some index := names.idxOf? sourceParam | throwError "missing native parameter {sourceParam}"
      let some observed := evidence.toList.lookup sourceParam | throwError "missing native report operand {sourceParam}"
      let some formal ← whnfUntil (← inferType fields[index]!) patternHead |
        throwError "unexpected signature for {sourceParam}"
      let some real ← whnfUntil (← inferType observed) patternHead |
        throwError "expected the recorded {patternHead}"
      operands := operands ++ formal.getAppArgs.zip real.getAppArgs
    let some countProof := evidence.toList.lookup `complete | throwError "missing output count"
    let countType ← inferType countProof
    let some inequality ← whnfUntil countType ``LE.le | throwError "expected native gate count inequality"
    let sides := inequality.getAppArgs
    let some gates ← whnfUntil sides[sides.size-2]! ``TerminalCells.signedGridOutputCount |
      throwError "missing the recorded output suffix"
    evidence := evidence.push (`suffix,gates.getAppArgs.back!)
    let mut args := #[]
    for i in [:fields.size] do
      let x := fields[i]!
      let name := names[i]!
      if let some value := evidence.toList.lookup name then
        args := args.push value
      else if [`pubAt,`owned,`assigned,`bankAt].contains name then
        let eqn := (← inferType x).replaceFVars (fields.extract 0 i) args
        let some eq ← whnfUntil eqn ``Eq | throwError "expected native equality {name}"
        let xs := eq.getAppArgs
        args := args.push (mkApp2 (mkConst ``Eq.refl eq.getAppFn.constLevels!) xs[0]! xs[1]!)
      else
        let some (_,recorded) := operands.find? (fun p => p.1 == x) |
          throwError "the returned native data did not provide {name}"
        args := args.push recorded
    let some c ← whnfUntil (← inferType explicit[0]!) ``ReturnedCandidateReports |
      throwError "expected authentic candidate reports"
    return ShareCommon.shareCommon (mkAppN (mkConst method c.getAppFn.constLevels!) args)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRegisteredReportGeometry
section
/-! # Network rows at the registered candidate's actual signed report return -/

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
variable {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}
    (counts : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)

open CompactMachine CellMacro.Generator TeamContraction.JointHeader TeamContraction.ProcessorSlots
open SignedTaskArena Physical.NativeAssignments GeometryAdvice Evaluator.ScheduleClock

set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

variable {n : ℕ} (U : Fin (R+1) → PinStart SparseExterior.driver n w) (active : PinStart.JointPrefix t.id U)
    (u : Fin (R+1))

local notation3 (prettyPrint := false) "V" => PinStart.visits t.id U (active u)
local notation3 (prettyPrint := false) "mp" => (V).reports.val.2.2
local notation3 (prettyPrint := false) "core" => (U u).pub
local notation3 (prettyPrint := false) "code" => install SparseExterior.driver n (U u).routines
local notation3 (prettyPrint := false) "sc" => FragmentRows.Layout.fromFrame (core 0).val (readings mp)
local notation3 (prettyPrint := false) "steps" => (argumentVisitsEquiv core code (V).reports.val.2.1 mp).symm (V).arguments
local notation3 (prettyPrint := false) "up" => receiving+7*d.candidates
local notation3 (prettyPrint := false) "dst" => Allocation.dest up (site u).profile.length (site u).gates (site u).outputs (site u).width
local notation3 (prettyPrint := false) "dataRows" => (d.directory pp lp).length


open Diagonal.ExternalSew.Fragments

/-- Read the original cable rows, supplied widths and assigned bank pointers
through the candidate's actual directory publication and native report. -/
theorem ReturnedCandidateReports.registeredReportGeometry
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (actual : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F
      original live host hdr body factors bank (b:=b) (gap:=gap) slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) counts (outputs:=outputs) (x:=x) q)
    (pubAt : (ep u 0).val=(core 0).val)
    (located : origin u=Allocation.dest (site u).fresh (site u).profile.length
      (site u).gates (site u).outputs (site u).width)
    {suffix : ℕ} (complete : TerminalCells.signedGridOutputCount t.cube.cables t.cube.cells d.entries
      (d.teams*d.sites) 37 suffix ≤ (site u).outputs)
    (caps : Header (base(u)) (origin u) t.cube.cables t.cube.cells d.entries (readings (site u).geometry))
    (words : SignedTaskArena.ReportWords t (core 0).val (readings (site u).published.val.2.2)
      (readings (site u).receipt.history.dataInput) (readings mp) true) :
    CableRows N cell edgeID portID (sc).host (readings mp) ∧
      (∀ c : Fin t.cube.cells, readings mp ((sc).supplied+c.val)=suppliedSize N cell c) ∧
      ∀ c : Fin t.cube.cells, readings mp ((sc).host.cells+2*c.val+1)=t.cube.cellBank+c.val*t.cube.cellStride := by
  let v := site u
  have entryInput := v.input
  rw [actual.literal u] at entryInput
  have entry := v.receipt.native_entry t v.placement (f u) (actual.old u) (origin u) t.cube.cables t.cube.cells
    actual.pin actual.subtotal v.fresh v.gates v.outputs v.width v.off v.ell v.control v.profile v.claims v.pad
    raw v.actual entryInput
  have opened := actual.opened.2 u
  have frameEq : base(u)=(core 0).val := opened.frame.symm.trans pubAt
  rw [←frameEq] at words ⊢
  let initial := readings v.published.val.2.2
  have kept : CubeAllocation.HostRetention t.cube (base(u)) initial (readings v.receipt.history.dataInput)
      (readings (out u)) := ⟨opened.retained.primary,fun j hj h₀ h₁ =>
        (opened.retained.lower j hj h₀ h₁).trans (entry.low j hj),opened.retained.tables⟩
  have publication : readings (Packing.Directory.ISA.publish v.middle (base(u)) receiving (d.directory pp lp))=initial := by
    dsimp only [initial]
    rw [v.actual]
  have retained : SignedTaskArena.ReportWords t (base(u))
      (readings (Packing.Directory.ISA.publish v.middle (base(u)) receiving (d.directory pp lp)))
      (readings v.receipt.history.dataInput) (readings mp) true := by
    rw [publication]
    exact words
  have header := published_routing_header pp lp (actual.place u) caps (actual.low u) (actual.reserve u)
  have hostPtr := (kept.open_frame 72 (by decide)).symm.trans opened.placement.pointer
  have stop : origin u+5*t.cube.cables+t.cube.cells≤t.cube.header.header := by
    have cap := congrArg (fun h => h.header) v.input.geometry
    change t.cube.header.header=Allocation.stop v.fresh v.profile.length v.gates v.outputs v.width w at cap
    rw [cap,located]
    dsimp only [v,Allocation.stop,Allocation.packed,Allocation.dense]
    dsimp only [TerminalCells.signedGridOutputCount,Packing.RoutingOutputs.count] at complete
    omega
  obtain ⟨_,_,assigned⟩ := entry.image
  exact retained.returnedGeometry t N cell (fun z => Site.size (state z)) siteID edgeID portID F d pp lp
    (actual.net u) actual.codes actual.widths (actual.image u) (actual.place u) (actual.low u)
    (actual.reserve u) stop header (by rw [publication]; exact hostPtr) assigned

/-- Specialize the registered writer's report-word receipt to the two opening
conditions on this candidate, at its original prefix and physical publication. -/
theorem ReturnedCandidateReports.registeredReportWordsAt
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (actual : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F
      original live host hdr body factors bank (b:=b) (gap:=gap) slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) counts (outputs:=outputs) (x:=x) q)
    (pubAt : (ep u 0).val=(core 0).val)
    (owned : out u=(V).owned.val.2.2)
    {middle : Memory w} {initial baseAddress : ℕ} {rows : List Packing.Directory.Row}
    (head : (core 0).val=initial)
    (onSite : (site u).published.val.2.2=Packing.Directory.ISA.publish middle initial baseAddress rows)
    (read : OpenSuffix.Ready (t.openInputs u.val (core 0).val (tables(u)).ends (ctl(u)) (tables(u)).livePairs
        (d.teams*d.sites) d.entries b host hdr) (core 0).val (readings (V).owned.val.2.2) w →
      OpenSuffix.Placement (t.openInputs u.val (core 0).val (tables(u)).ends (ctl(u)) (tables(u)).livePairs
        (d.teams*d.sites) d.entries b host hdr) t.cube t.before (core 0).val (readings (V).owned.val.2.2) →
      SignedTaskArena.ReportWords t (core 0).val
        (readings (Packing.Directory.ISA.publish middle (core 0).val baseAddress rows))
        (readings (site u).receipt.history.dataInput) (readings mp) true) :
    SignedTaskArena.ReportWords t (core 0).val (readings (site u).published.val.2.2)
      (readings (site u).receipt.history.dataInput) (readings mp) true := by
  have opened := actual.opened.2 u
  rw [pubAt,owned] at opened
  have onPrefix := onSite.trans (congrArg (fun frame => Packing.Directory.ISA.publish middle frame baseAddress rows) head.symm)
  apply (congrArg (fun memory : Memory w => SignedTaskArena.ReportWords t (core 0).val (readings memory)
    (readings (site u).receipt.history.dataInput) (readings mp) true) onPrefix).mpr
  exact read (by simpa only [opened.frame] using opened.ready)
    (by simpa only [opened.frame] using opened.placement)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRegisteredNativeReportGeometry
section
/-! # Cable rows and bank addresses on the original signed report

The native entry and its opening retain the original host tables through the actual
report return. They also supply the allocated packet on which the signed reporter runs.
-/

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
variable {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}
    (counts : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)

open CompactMachine CellMacro.Generator TeamContraction.JointHeader TeamContraction.ProcessorSlots
open SignedTaskArena Physical.NativeAssignments GeometryAdvice Evaluator.ScheduleClock

set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

variable {n : ℕ} (U : Fin (R+1) → PinStart SparseExterior.driver n w) (active : PinStart.JointPrefix t.id U)
    (u : Fin (R+1))

local notation3 (prettyPrint := false) "V" => PinStart.visits t.id U (active u)
local notation3 (prettyPrint := false) "mp" => (V).reports.val.2.2
local notation3 (prettyPrint := false) "core" => (U u).pub
local notation3 (prettyPrint := false) "sc" => FragmentRows.Layout.fromFrame (core 0).val (readings mp)


open Diagonal.ExternalSew.Fragments

/-- Read all three native geometry tables on the issuing processor's original report
return, using the retained host and the source allocation for that report. -/
theorem ReturnedCandidateReports.reportGeometryOnOriginalVisits
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (actual : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F
      original live host hdr body factors bank (b:=b) (gap:=gap) slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) counts (outputs:=outputs) (x:=x) q)
    (pubAt : (ep u 0).val=(core 0).val)
    (located : origin u=Allocation.dest (site u).fresh (site u).profile.length
      (site u).gates (site u).outputs (site u).width)
    {suffix : ℕ} (complete : TerminalCells.signedGridOutputCount t.cube.cables t.cube.cells d.entries
      (d.teams*d.sites) 37 suffix ≤ (site u).outputs)
    (caps : Header (base(u)) (origin u) t.cube.cables t.cube.cells d.entries (readings (site u).geometry))
    (owned : out u=(V).owned.val.2.2)
    {L : ReportLayout} {cs : List (ReportCell L)} {cursor : ReportCursor} {banks : CellBanks.Layout} {desc : ℕ}
    (seed : PreparedReportInput core (V).controls.val.2.2 cs cursor desc)
    (alloc : ReportAllocation t.before t.after banks L cs cursor) (bankAt : banks.bankStart=t.cube.cellBank) :
    CableRows N cell edgeID portID (sc).host (readings mp) ∧
      (∀ c : Fin t.cube.cells, readings mp ((sc).supplied+c.val)=suppliedSize N cell c) ∧
      ∀ c : Fin t.cube.cells, readings mp ((sc).host.cells+2*c.val+1)=t.cube.cellBank+c.val*t.cube.cellStride := by
  let v := site u
  have entryInput := v.input
  rw [actual.literal u] at entryInput
  have entry := v.receipt.native_entry t v.placement (f u) (actual.old u) (origin u) t.cube.cables t.cube.cells
    actual.pin actual.subtotal v.fresh v.gates v.outputs v.width v.off v.ell v.control v.profile v.claims v.pad
    raw v.actual entryInput
  have opened := actual.opened.2 u
  have frameEq : base(u)=(core 0).val := opened.frame.symm.trans pubAt
  have kept : CubeAllocation.HostRetention t.cube (base(u)) (readings v.published.val.2.2)
      (readings v.receipt.history.dataInput) (readings (out u)) :=
    ⟨opened.retained.primary,fun j hj h₀ h₁ => (opened.retained.lower j hj h₀ h₁).trans (entry.low j hj),
      opened.retained.tables⟩
  rw [frameEq,owned] at kept
  have ready := opened.ready
  have place := opened.placement
  rw [frameEq,owned] at ready place
  rw [pubAt] at ready
  have words := t.signed_report_words (team:=u.val) (offsets:=(tables(u)).ends) (ctl:=ctl(u))
    (live:=(tables(u)).livePairs) (ports:=d.teams*d.sites) (b:=b) host hdr
    (V).controls (V).reports seed kept ready place alloc bankAt
  exact @ReturnedCandidateReports.registeredReportGeometry (actual:=actual) (U:=U) (active:=active) (u:=u)
    (pubAt:=pubAt) (located:=located) (complete:=complete) (caps:=caps) (words:=words)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOwnerBaseAtRoutes
section
/-! # The owner tables on the issuer's exact route type -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (privateSize : TeamScales.width n (1/2) ≤ burst)

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
    (roster : SourceRoster core d symbols) (taskBase : ℕ)

variable (routed : decoder.RosterRoutes limit burst privateSize core roster taskBase)

/-- The owner-table operation with the preparation input expressed at the actual
receiver's named roster-route type. This is the same operation on the same routed
inverse, with its input type fixed before the calendar supplies the data. -/
noncomputable def PreparedHistoryDecoder.ownerBaseAtRoutes :
    decoder.OwnerBaseOperation limit burst privateSize core roster taskBase routed :=
  decoder.ownerBaseOperation limit burst privateSize core roster taskBase routed

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalAcquiredNativeSelection
section
/-! # Original tables and issued cells on a measured native call -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

universe u

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (privateSize : TeamScales.width n (1/2) ≤ burst)

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
    (roster : SourceRoster core d symbols) (taskBase : ℕ)

variable (routed : ∀ (i : Fin d → Bool) (h : Hist) (c : Fin ((R+1)*dim*tally) → Bool),
    (Σ p : Physical.Broadcast axes groups cap, ParsedPreCall G args pin L fixed hw size base fit headerWidth
      (fun x u => (B x u).start) (fun u => (args u).ibase) (fun u => (args u).hbase)
      (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code h,p,c⟩) ≃
      Σ v : (core h).Route symbols, CoreDirectory.Proposals core roster.charts roster.rows i h v)

local notation3 (prettyPrint := false) "parsedFields" => PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool)
  (fun h : Hist => (core h).Route symbols) (CoreDirectory.Proposals core roster.charts roster.rows)
local notation3 (prettyPrint := false) "barePrefix" => (x : {ext // PositiveExterior G args pin w ext}) ×
  ((u : Fin (R+1)) → (B x u).start.Prefix id)
local notation3 (prettyPrint := false) "nativeAt(" z ")" => (u : Fin (R+1)) →
  PinStart.SparseSource id (fun t => (B ((z).1) t).start) ((z).2 u)

local notation3 (prettyPrint := false) "routeAt" => (fun h : Hist => (core h).Route symbols)
local notation3 (prettyPrint := false) "reportAt" => CoreDirectory.Proposals core roster.charts roster.rows
local notation3 (prettyPrint := false) "front(" f ")" => routedBareTuple routed f
local notation3 (prettyPrint := false) "has(" f "," z "," inputs ")" =>
  PLift (∀ u : Fin (R+1), CoreDirectory.IssuedReceipt core roster.ports roster.site roster.bundles roster.charts roster.rows
    f u (pub u) (((Sigma.snd z) u).2.val.2.2) taskBase
    (roster.team (Sigma.fst (Sigma.snd f)) (Sigma.fst (Sigma.snd (Sigma.snd f)))) ((inputs u).logicalAt))

local notation3 (prettyPrint := false) "record(" saved ")" => (fun (g : parsedFields) (z : barePrefix) (ss : nativeAt(z)) =>
  has(g,z,ss) × saved g z ss)
local notation3 (prettyPrint := false) "native(" saved "," acquire ")" => decoder.issuedNativeFamily routed (record(saved)) acquire
local notation3 (prettyPrint := false) "next(" calls ")" => (fun z u => @SelectedCalls.next _ _ _ calls z u)
local notation3 (prettyPrint := false) "team(" calls ")" => supportedTeam id B limit burst privateSize (next(calls))
local notation3 (prettyPrint := false) "prep(" calls ")" =>
  (decoder.supported limit burst privateSize (next(calls)) routeAt reportAt routed).val

variable {decoder limit burst privateSize core roster taskBase routed}

/-- A single retained acquisition supplies the owner table and the genuine
issued cell records on exactly the decoder's measured continuation. -/
noncomputable def PreparedHistoryDecoder.partsOfOwnerAndHeld
    {saved : parsedFields → (z : barePrefix) → nativeAt(z) → Type*}
    (owner : decoder.OwnerBaseOperation limit burst privateSize core roster taskBase routed)
    (held : decoder.HeldIssuance limit burst privateSize core roster taskBase routed saved)
    (acquire : ∀ f : parsedFields, Σ ss : nativeAt(front(f)), has(f,front(f),ss) × saved f (front(f)) ss)
    (calls : NativeCalls id B limit burst privateSize (native(saved,acquire))) :
    let nsel := nativeNext id B limit burst privateSize (native(saved,acquire)) calls
    let actualTeam := supportedTeam id B limit burst privateSize nsel
    let actualPrep := (decoder.supported limit burst privateSize nsel routeAt reportAt routed).val
    (a : parsedFields → Fin (R+1) → ℕ) ×
      PLift (PreparedOwned.OwnerTablesAt actualTeam actualPrep (fun h => (core h).cells) roster.team a) ×
        ((f : parsedFields) → CoreDirectory.Issued core roster.ports roster.site roster.bundles roster.charts roster.rows
          actualTeam actualPrep f) := by
  let ownership := owner saved acquire calls
  exact ⟨ownership.val, ⟨ownership.property⟩, (held.acquire acquire).issuedTable.onCalls calls⟩

local notation3 (prettyPrint := false) "atTeam(" nsel ")" => supportedTeam id B limit burst privateSize nsel
local notation3 (prettyPrint := false) "atPrep(" nsel ")" =>
  (decoder.supported limit burst privateSize nsel routeAt reportAt routed).val

/-- Run the requested operation on one fixed, measured input, with every
owner row and every original issued cell drawn from that same input. -/
noncomputable def PreparedHistoryDecoder.applyNativeSelection
    {saved : parsedFields → (z : barePrefix) → nativeAt(z) → Type*}
    (owner : decoder.OwnerBaseOperation limit burst privateSize core roster taskBase routed)
    (held : decoder.HeldIssuance limit burst privateSize core roster taskBase routed saved)
    (family : (nsel : NativeNext id B limit) → (a : parsedFields → Fin (R+1) → ℕ) →
      PreparedOwned.OwnerTablesAt (atTeam(nsel)) (atPrep(nsel)) (fun h => (core h).cells) roster.team a →
      ((f : parsedFields) → CoreDirectory.Issued core roster.ports roster.site roster.bundles roster.charts
        roster.rows (atTeam(nsel)) (atPrep(nsel)) f) → Sort u)
    (handler : ∀ nsel a owners issued, family nsel a owners issued)
    (acquire : ∀ f : parsedFields, Σ ss : nativeAt(front(f)), has(f,front(f),ss) × saved f (front(f)) ss)
    (calls : NativeCalls id B limit burst privateSize (native(saved,acquire))) :=
  let parts := PreparedHistoryDecoder.partsOfOwnerAndHeld owner held acquire calls
  handler (nativeNext id B limit burst privateSize (native(saved,acquire)) calls)
    parts.1 parts.2.1.down parts.2.2

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalObservedDispatchReportRows
section
/-! # The source chart and issued reports at the observed frame address -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM ScheduleClock SignedTaskArena DiagonalTallyAllocation DiagonalTallyCellReports
open DiagonalTallyCellReports.ReportDirectory FiniteEvaluator FragmentRows TeamContraction
open BorderVNP.Cube Packing.RoutingOutputs Packing.BottomReports

variable {R sites ports w : ℕ} (t : SignedTaskArena.Layout) (u : Fin (R+1))
    (address head : ℕ) (home : Fin sites → Fin t.cube.cells)
local notation3 (prettyPrint := false) "tbl" => bases address t.cube.cables t.cube.cells sites
local notation3 (prettyPrint := false) "ctrl" => controlsBase address t.cube.cables t.cube.cells sites ports
local notation3 (prettyPrint := false) "chart" => reportLayout t.before t.after head ctrl
  t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation3 (prettyPrint := false) "rows" => t.controlRows u.val head (tbl).ends ctrl (tbl).livePairs ports

/-- The issued row scan prepares its genuine assignment and its canonical
source in the original control memory. Its supplement agrees with the
submitted report traversal at the same physical emitter. -/
abbrev DispatchReportRows (pub : Arg → Word w) (control : Memory w) (payload : Fin sites → ReportBundle)
    (digits : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)
    (axis : Fin (t.cube.n+1)) (description : ℕ) (prior after : ℕ → ℕ) (canonical : List (ReportCell chart)) : Prop :=
  let base := fun c => t.cube.cellBank+c*t.cube.cellStride
  let sup := fun c => prior ((tbl).ends+2*t.cube.cables+c)
  let size := fun c => prior ((tbl).livePairs+2*ports+c)
  let selected := sourceCells chart home payload u.val ((rows).owner after) base sup size digits
  let submitted := visitedReportRows rows after (sourceCell chart home payload base sup size digits)
  PreparedReportInput pub control selected t.after.reportCursor description ∧
    ReportAllocation t.before t.after (t.cube.cellWriter head ctrl axis) chart selected t.after.reportCursor ∧
    PreparedReportInput pub control canonical t.after.reportCursor description ∧
    ReportAllocation t.before t.after (t.cube.cellWriter head ctrl axis) chart canonical t.after.reportCursor ∧
    t.before.tailWidths=(chart).tailWidths ∧ seedExtras canonical t.after.reportCursor=seedExtras submitted t.after.reportCursor

variable {bound : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {regs : Bank w} {memory : Memory w}
    (V : Visits t.id pub mac regs memory) (hdr : Fin sites → BundleHeader)
    (body original : Fin sites → List CellSparse.Factor) (bank : Fin sites → ℕ → Bool)
    (digits : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)
    (axis : Fin (t.cube.n+1)) (description : ℕ)

local notation3 (prettyPrint := false) "payload" => fun j => physicalBundle (hdr j) (body j) (original j) (bank j)
local notation3 (prettyPrint := false) "empty" => fun j => physicalBundle (hdr j) (body j) (original j) (fun _ => false)
local notation3 (prettyPrint := false) "prog" =>
  t.openInputs u.val head (tbl).ends ctrl (tbl).livePairs ports sites bound home hdr
local notation3 (prettyPrint := false) "group" => t.bundleLayout head ctrl sites
local notation3 (prettyPrint := false) "owned" => readings V.owned.val.2.2
local notation3 (prettyPrint := false) "originals" => directoryCells group rows chart home empty
  (grouped group home empty (OpenSuffix.hostImage head owned)) (fun _ _ _ => false)
local notation3 (prettyPrint := false) "memory₀" => V.reports.val.2.2
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame (pub 0).val (readings memory₀)

set_option maxHeartbeats 1800000 in
/-- The true control entry identifies its original frame address with the
local program frame. This reindexes the entire six-part dispatch readback
together with the original source directory. -/
theorem Visits.reportsAtObservedFrame {prof initial written : ℕ → ℕ} {supplied : Fin t.cube.cells → ℕ}
    (entry : NativeEntry t.cube head ctrl axis R prof initial written)
    (opened : FrozenControlEntry t prog head (pub 0).val ctrl (tbl).ends w supplied written owned)
    (room : t.OpenRoom head (tbl).ends ctrl (tbl).livePairs ports sites (2^bound) w)
    (canonical : List (ReportCell chart))
    (prepared : (PreparedReportInput pub V.controls.val.2.2 originals t.after.reportCursor description ∧
      ReportAllocation t.before t.after (t.cube.cellWriter head ctrl axis) chart originals t.after.reportCursor) ∧
      SameReportCells originals canonical)
    {fit : (f).Fits w (readings memory₀)} {cells : t.fragments.cells=(f).cells}
    (emitted : SparseEmission t f memory₀ fit cells) (pointer : readings memory₀ ((pub 0).val+92)=ctrl) :
    DispatchReportRows t u (ports:=ports) address head home pub V.controls.val.2.2 payload digits axis description
      initial (readings emitted.output) canonical := by
  have atFrame := opened.frame
  subst head
  exact V.reportsAtReturnedBank t u address home hdr body original bank digits axis description entry opened room
    prepared.1 canonical prepared.2 emitted pointer

local notation3 (prettyPrint := false) "resolvedRows" => directoryCells group rows chart home payload
  (grouped group home payload (OpenSuffix.hostImage head owned)) digits

set_option maxHeartbeats 1800000 in
/-- The pointwise report tests on a selected lookup already prepare its own
bundle bank. The observed frame transports that very list to the emitter. -/
theorem Visits.reportsAtMatchingFrame {prof initial written : ℕ → ℕ} {supplied : Fin t.cube.cells → ℕ}
    (entry : NativeEntry t.cube head ctrl axis R prof initial written)
    (opened : FrozenControlEntry t prog head (pub 0).val ctrl (tbl).ends w supplied written owned)
    (room : t.OpenRoom head (tbl).ends ctrl (tbl).livePairs ports sites (2^bound) w)
    (canonical : List (ReportCell chart))
    (prepared : (PreparedReportInput pub V.controls.val.2.2 resolvedRows t.after.reportCursor description ∧
      ReportAllocation t.before t.after (t.cube.cellWriter head ctrl axis) chart resolvedRows t.after.reportCursor) ∧
      SameReportCells resolvedRows canonical)
    {fit : (f).Fits w (readings memory₀)} {cells : t.fragments.cells=(f).cells}
    (emitted : SparseEmission t f memory₀ fit cells) (pointer : readings memory₀ ((pub 0).val+92)=ctrl) :
    DispatchReportRows t u (ports:=ports) address head home pub V.controls.val.2.2 payload digits axis description
      initial (readings emitted.output) canonical := by
  have atFrame := opened.frame
  subst head
  exact V.reportsAtDispatch t u address home payload digits axis description entry opened room
    prepared.1.1 prepared.1.2 canonical prepared.2 emitted pointer

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalDispatchReportPhysicalFrame
section
/-! # Transport of the issued report reads to the processor's frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM SignedTaskArena DiagonalTallyAllocation DiagonalTallyCellReports
open DiagonalTallyCellReports.ReportDirectory FiniteEvaluator FragmentRows TeamContraction
open BorderVNP.Cube Packing.RoutingOutputs Packing.BottomReports

variable {R sites ports w : ℕ} {t : SignedTaskArena.Layout} {u : Fin (R+1)}
    {address base frame : ℕ} {home : Fin sites → Fin t.cube.cells}
local notation3 (prettyPrint := false) "tbl" => bases address t.cube.cables t.cube.cells sites
local notation3 (prettyPrint := false) "ctl" => controlsBase address t.cube.cables t.cube.cells sites ports
local notation3 (prettyPrint := false) "chart" => reportLayout t.before t.after base ctl
  t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop

/-- The original report chart types the row list. The processor scans, writes
and publishes its directory at the frame recorded by the opening run. -/
theorem DispatchReportRows.atPhysicalFrame
    {pub : Arg → Word w} {control middle : Memory w} {payload : Fin sites → ReportBundle}
    {digits : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool}
    {axis : Fin (t.cube.n+1)} {description receiving : ℕ} {directory : List Packing.Directory.Row}
    {after : ℕ → ℕ} {canonical : List (ReportCell chart)}
    (recorded : DispatchReportRows t u (ports:=ports) address base home pub control payload digits axis
      description (readings (Packing.Directory.ISA.publish middle base receiving directory)) after canonical)
    (frameEq : frame=base) :
    let prior := readings (Packing.Directory.ISA.publish middle frame receiving directory)
    let rows := t.controlRows u.val frame (tbl).ends ctl (tbl).livePairs ports
    let bank := fun c => t.cube.cellBank+c*t.cube.cellStride
    let supply := fun c => prior ((tbl).ends+2*t.cube.cables+c)
    let width := fun c => prior ((tbl).livePairs+2*ports+c)
    let selected := sourceCells chart home payload u.val (rows.owner after) bank supply width digits
    let submitted := visitedReportRows rows after (sourceCell chart home payload bank supply width digits)
    PreparedReportInput pub control selected t.after.reportCursor description ∧
      ReportAllocation t.before t.after (t.cube.cellWriter frame ctl axis) chart selected t.after.reportCursor ∧
      PreparedReportInput pub control canonical t.after.reportCursor description ∧
      ReportAllocation t.before t.after (t.cube.cellWriter frame ctl axis) chart canonical t.after.reportCursor ∧
      t.before.tailWidths=(chart).tailWidths ∧
      seedExtras canonical t.after.reportCursor=seedExtras submitted t.after.reportCursor := by
  subst frame
  exact recorded

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedDispatchOriginalRows
section
/-! # The report source and sampled roster on a registered candidate's own return -/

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
open CompactMachine
variable {n : ℕ} (U : Fin (R+1) → PinStart SparseExterior.driver n w)
    (active : PinStart.JointPrefix t.id U)
local notation3 (prettyPrint := false) "visit" u => PinStart.visits t.id U (active u)
variable {N t cell recv size raw site origin state siteID edgeID portID F original live host hdr body factors bank slot counts U active}
/-- All six issued-source report readbacks on the recorded calendar lookup's
own physical bank and digits, using its actual pin and returned emitter. -/
theorem ReturnedCandidateReports.reportsAtOwnDispatch
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (actual : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F
      original live host hdr body factors bank (b:=b) (gap:=gap) slot
      (ep:=fun z => (U z).pub) (em:=fun z => install SparseExterior.driver n (U z).routines)
      (er:=fun z => (visit z).owned.val.2.1) (out:=fun z => (visit z).owned.val.2.2) counts (outputs:=outputs) (x:=x) q)
    {u : Fin (R+1)}
    {fit : (FragmentRows.Layout.fromFrame ((U u).pub 0).val (readings (visit u).reports.val.2.2)).Fits w
      (readings (visit u).reports.val.2.2)}
    {cells : t.fragments.cells=(FragmentRows.Layout.fromFrame ((U u).pub 0).val (readings (visit u).reports.val.2.2)).cells}
    (emitted : FragmentRows.SparseEmission t _ (visit u).reports.val.2.2 fit cells)
    (pointer : readings (visit u).reports.val.2.2 (((U u).pub 0).val+92)=ctl(u)) :
    DispatchReportRows t u (ports:=d.teams*d.sites) (origin u) (base(u)) host (U u).pub
      (visit u).controls.val.2.2 (bodyAt(u)) (counts u)
      (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1)) d.description
      (readings (Packing.Directory.ISA.publish (site u).middle (base(u)) receiving (d.directory pp lp)))
      (readings emitted.output) ((source).cells q u) := by
  have initial := (site u).input
  rw [actual.literal u] at initial
  have entry := (site u).receipt.native_entry t (site u).placement (f u) (actual.old u) (origin u)
    t.cube.cables t.cube.cells actual.pin actual.subtotal (site u).fresh (site u).gates (site u).outputs
    (site u).width (site u).off (site u).ell (site u).control (site u).profile (site u).claims (site u).pad
    raw (site u).actual initial
  rw [actual.address u] at entry
  have stamped := (congrArg (fun m' : Memory w => NativeEntry t.cube (base(u)) (ctl(u))
    (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1)) R _ (readings m') _) (site u).actual).mp entry
  have prepared := ReturnedCandidateReports.preparedOriginalRows N t cell recv size raw site origin state
    siteID edgeID portID F original live host hdr body factors bank slot counts U active actual u
  exact (visit u).reportsAtMatchingFrame t u (origin u) (base(u)) host hdr body factors (bank u) (counts u)
    (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1)) d.description stamped (actual.opened.2 u)
    (actual.space u) ((source).cells q u) prepared emitted pointer

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalDispatchReportPacketCells
section
/-! # The complete original report scan on the labels of the signed packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM ScheduleClock SignedTaskArena DiagonalTallyAllocation DiagonalTallyCellReports
open DiagonalTallyCellReports.ReportDirectory FiniteEvaluator FragmentRows TeamContraction
open BorderVNP.Cube Physical Physical.NativeAssignments Packing.RoutingOutputs Packing.BottomReports

variable {R sites ports w : ℕ} {t : SignedTaskArena.Layout} {u : Fin (R+1)}
    {address base : ℕ} {home : Fin sites → Fin t.cube.cells}
local notation3 (prettyPrint := false) "ctrl" => controlsBase address t.cube.cables t.cube.cells sites ports
local notation3 (prettyPrint := false) "chart" => reportLayout t.before t.after base ctrl
  t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop

/-- Transport all prepared and allocated report cells together along equality of
the registered and resident owner words at every numeric cell address. -/
theorem DispatchReportRows.atOwnerWords {resident packet : ℕ → ℕ}
    {pub : Arg → Word w} {control : Memory w} {payload original : Fin sites → ReportBundle}
    {digits : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool}
    {axis : Fin (t.cube.n+1)} {description : ℕ} {prior after bank supply width : ℕ → ℕ}
    {samples : ℕ → Fin (chart).gadgets → Fin (chart).countWidth → Bool}
    (recorded : DispatchReportRows t u (ports:=ports) address base home pub control payload digits axis description
      prior after (sourceCells chart home original u.val resident bank supply width samples))
    (names : packet=resident) :
    DispatchReportRows t u (ports:=ports) address base home pub control payload digits axis description
      prior after (sourceCells chart home original u.val packet bank supply width samples) := by
  subst packet
  exact recorded


/-- Retain both preparations, allocations, tail widths and supplemental words
on the full list of original cells when the packet names its resident labels. -/
theorem DispatchReportRows.atPacketLabel
    {owner : (Packet t.cube.n t.cube.header.d t.cube.header.blocks → Selector t.cube.n t.cube.K t.cube.h) →
      Fin t.cube.header.d → Fin (R+1)}
    {resident packet : Fin t.cube.cells → Label (t.cube.n+1) t.cube.header.d}
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owner}
    {pub : Arg → Word w} {control : Memory w} {payload original : Fin sites → ReportBundle}
    {digits : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool}
    {axis : Fin (t.cube.n+1)} {description : ℕ} {prior after bank supply width : ℕ → ℕ}
    {samples : ℕ → Fin (chart).gadgets → Fin (chart).countWidth → Bool}
    (recorded : DispatchReportRows t u (ports:=ports) address base home pub control payload digits axis description
      prior after (sourceCells chart home original u.val (routedOwnerWord t.cube owner resident q) bank supply width samples))
    (names : packet=resident) :
    DispatchReportRows t u (ports:=ports) address base home pub control payload digits axis description
      prior after (sourceCells chart home original u.val (routedOwnerWord t.cube owner packet q) bank supply width samples) := by
  subst packet
  exact recorded

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalDispatchReportTerm
section
/-! # Dispatch rows of the original reported owner -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Lean Meta Elab Term
open private originalOwner from OAI.Fused.W0190

/-- The four remaining native arguments are the physical fit, fragment count,
emitter and control address read. -/
private def reportsFromAttainedTeam (candidate atVisit team : Expr) : MetaM Expr := do
  let (starts,active,length) ← originalOwner atVisit
  let some received ← whnfUntil (← inferType candidate) ``ReturnedCandidateReports |
    throwError "expected the report retained by the original owner"
  let method := ``ReturnedCandidateReports.reportsAtOwnDispatch
  let rule ← getConstInfo method
  forallTelescope rule.type fun params _ => do
    let names ← params.mapM fun p => p.fvarId!.getUserName
    let some source := names.idxOf? `actual | throwError "missing the original returned source"
    let some cut := names.idxOf? `fit | throwError "missing the issued report fit"
    unless names.extract cut names.size == #[`fit,`cells,`emitted,`pointer] do
      throwError "expected the original fit, fragment count, emitter and pointer"
    let some pattern ← whnfUntil (← inferType params[source]!) ``ReturnedCandidateReports |
      throwError "expected the formal returned candidate in the native rule"
    let recorded := received.getAppArgs
    let scheme := pattern.getAppArgs
    let native := [(`actual,candidate),(`U,starts),(`active,active),(`n,length),(`u,team)]
    let originalInputs ← (params.extract 0 cut).mapM fun param => do
      let name ← param.fvarId!.getUserName
      if let some value := native.lookup name then return value
      let some i := scheme.findIdx? (· == param) |
        throwError "missing retained candidate coordinate {name}"
      return recorded[i]!
    return mkAppN (mkConst method received.getAppFn.constLevels!) originalInputs

private def matchingSpines (head : Name) (a b : Expr) : MetaM (Array (Expr × Expr)) := do
  let some formal ← whnfUntil a head | throwError "missing method signature head {head}"
  let some actual ← whnfUntil b head | throwError "recorded proof has no {head} spine"
  unless formal.getAppNumArgs == actual.getAppNumArgs do throwError "different arity for {head}"
  return formal.getAppArgs.zip actual.getAppArgs

/-- Reuse the recorded row arguments and the actual sides of the equality.
The only nested operands come from sourceCells or the readings of publish. -/
private def dispatchMethod (method : Name) (rows eq : Expr) : MetaM Expr := do
  let f ← getConstInfo method
  unless f.levelParams.isEmpty do throwError "expected monomorphic report method"
  forallTelescope f.type fun args _ => do
    let cut := args.size-2
    let outer ← matchingSpines ``DispatchReportRows (← inferType args[cut]!) (← inferType rows)
    let equality ← matchingSpines ``Eq (← inferType args.back!) (← inferType eq)
    let mut inputs := outer ++ equality
    for head in [``DiagonalTallyCellReports.ReportDirectory.sourceCells, ``readings, ``Packing.Directory.ISA.publish] do
      if let some (formal,actual) := inputs.find? fun p => p.1.isAppOf head then
        inputs := inputs ++ (← matchingSpines head formal actual)
    let fixed ← (args.extract 0 cut).mapM fun v => do
      let some (_,e) := inputs.find? fun p => p.1==v
        | throwError "unaccounted report parameter {← v.fvarId!.getUserName}"
      pure e
    return mkAppN (mkConst method) (fixed ++ #[rows,eq])

/-- Both transformations of one complete physical row scan. -/
private def dispatchMethods (rows names frame : Expr) : MetaM (Expr × Expr) := do
  let first ← dispatchMethod ``DispatchReportRows.atOwnerWords rows names
  return (first, ← dispatchMethod ``DispatchReportRows.atPhysicalFrame first frame)

/-- Obtain the true returned report at each field and apply the native row
operations after its physical team, emitter and pointer have been fixed. -/
elab (name := originalDispatchReports) "originalDispatchReports% " writers:term:max retained:term:max : term => do
  let native ← elabTerm writers none
  let reports ← elabTerm retained none
  let .forallE _ fields _ _ ← whnf (← inferType native) |
    throwError "expected the original submitted field"
  withLocalDeclD `f fields fun field => do
    let found := mkApp reports field
    let received ← exprToSyntax found
    let actual ← elabTerm (← `(($received).1.choose_spec.choose_spec.some)) none
    let same := mkProj ``And 1 found
    let names := mkProj ``And 1 (mkProj ``And 1 (mkApp native field))
    let (starts,_,_) ← originalOwner same
    let .forallE _ teams _ _ ← whnf (← inferType starts) |
      throwError "expected native starts on the original teams"
    withLocalDeclD `u teams fun team => do
      let service ← reportsFromAttainedTeam actual same team
      let opened ← mkProjection actual `opened
      let frame ← mkProjection (mkApp (mkProj ``And 1 opened) team) `frame
      forallBoundedTelescope (← inferType service) (some 4) (whnfType:=true) fun inputs _ => do
        unless inputs.size==4 do throwError "expected the issuing fit, cells, emitter and pointer"
        let original := mkAppN service inputs
        let (_,physical) ← dispatchMethods original names frame
        let coordinates := #[field,team] ++ inputs
        let statement ← mkForallFVars coordinates (← inferType physical)
        let proof ← mkLambdaFVars coordinates physical
        let prop := mkSort .zero
        let identity := mkLambda `p .default prop (.bvar 0)
        return mkAppN (mkConst ``PSigma.mk [.ofNat 1,.zero]) #[prop,identity,statement,proof]

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end
