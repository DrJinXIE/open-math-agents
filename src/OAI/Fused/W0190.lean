-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0169
import OAI.Fused.W0178
import OAI.Fused.B0304a
import OAI.Fused.W0177
import OAI.Fused.W0176
import OAI.Fused.W0147

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarBoxHeaderRoom
section
/-! # The original signed box length fits its own header -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Cover Epoch Packing Packing.DeckGrid Crossing Branch PackedHistoryCircuit TeamScales GeometryAdviceRate
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube

private theorem description_fits_seed_header {D n r d copies header : ℕ}
    (hn : 1≤n) (hr : 1≤r) (replicated : 0<copies) (wide : 0<header)
    (budget : 1+initialMass (D:=D) n r d copies header ≤ TeamScales.width n (1/2)) :
    let axes := Fintype.card (Cube D)
    let cap := seedBoxCapacity n r axes d (Fintype.card (Direction axes))
    seedDescriptionWidth n r axes d (header*logWidth r n) (BottomGridBank.bodyBudget cap) < 2^(header*logWidth r n) := by
  intro axes cap
  let desc := seedDescriptionWidth n r axes d (header*logWidth r n) (BottomGridBank.bodyBudget cap)
  let term := 2*cap+desc+(2*Fintype.card (Direction axes)+1)*seedChannelWidth n r axes d
  have upper := Nat.le_mul_of_pos_left term replicated
  have packet : desc ≤ initialMass (D:=D) n r d copies header := by
    change desc ≤ seedPublicBase (Fintype.card (Direction axes))+12+810487*cap+copies*term
    have inside : desc≤term := by dsimp only [term]; omega
    omega
  have capped : TeamScales.width n (1/2) ≤ n := by
    unfold TeamScales.width
    apply Nat.floor_le_of_le
    have root := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤n by exact_mod_cast hn)
      (show (1/2:ℝ)≤1 by norm_num)
    simpa only [Real.rpow_one] using root
  have log := (GeometryAdviceRate.indexWidths hr hn).2.1
  have maximum := (Nat.le_pow_clog (by decide : 1<2) (n+1)).trans
    (Nat.pow_le_pow_right (by decide : 0<2) (log.trans (Nat.le_mul_of_pos_left _ wide)))
  change desc<_
  omega

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

include cal in
/-- The original seed reserves each entire description below the true
factor-header capacity, uniformly before selecting a history or a bundle. -/
theorem SignedCalendarAt.frozenDescription_headerRoom
    (grid : LocatedSignedGridAt cube b header (l+1)) [Fact (8≤header)] :
    let r := stretch b.ρ (l+1)
    let d := CoverScale.initialDepth (Cube D) r (l+1)-1
    let axes := Fintype.card (Cube D)
    let cap := seedBoxCapacity (l+1) r axes d (Fintype.card (Direction axes))
    seedDescriptionWidth (l+1) r axes d (header*logWidth r (l+1)) (BottomGridBank.bodyBudget cap) <
      2^(header*logWidth r (l+1)) := by
  have copies : 0<TeamScales.width (l+1) scales.α := by
    by_contra! empty
    have zero := Nat.eq_zero_of_le_zero empty
    have count := grid.count
    simp only [zero,Nat.mul_zero] at count
    omega
  exact description_fits_seed_header (D:=D) (Nat.succ_pos l) (stretch_one b.ρ (l+1)) copies
    (by have wide : 8≤header := Fact.out; omega) cal.seed.choose_spec.choose_spec.2.2.2.2

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedFundedGeometry
section
/-! # The native geometry of the actually returned and reported candidate -/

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
/-- The native control and report returns of this very candidate provide
all ten fields and address ranges of the sparse compiler, once its original
source's registered geometry packet is read. -/
theorem ReturnedCandidateReports.issuedGeometryAtOwnPacket
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (actual : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F
      original live host hdr body factors bank (b:=b) (gap:=gap) slot
      (ep:=fun z => (U z).pub) (em:=fun z => install SparseExterior.driver n (U z).routines)
      (er:=fun z => (visit z).owned.val.2.1) (out:=fun z => (visit z).owned.val.2.2) counts (outputs:=outputs) (x:=x) q)
    {u : Fin (R+1)}
    (packet : ReportTaskImage t d.entries (d.teams*d.sites) (base(u)) (origin u) w (readings (site u).geometry)) :
    IssuedGeometry t u.val ((U u).pub 0).val (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites) w
      (readings (site u).geometry)
      (grouped (t.bundleLayout (base(u)) (ctl(u)) d.entries) host (bodyAt(u))
        (OpenSuffix.hostImage (base(u)) (readings (visit u).owned.val.2.2)))
      (readings (visit u).controls.val.2.2) (readings (visit u).reports.val.2.2) := by
  have prepared := ReturnedCandidateReports.preparedOriginalRows N t cell recv size raw site origin state
    siteID edgeID portID F original live host hdr body factors bank slot counts U active actual u
  exact ReturnedCandidateReports.issuedGeometryFromPacket N t cell recv size raw site origin state
    siteID edgeID portID F original live host hdr body factors bank slot counts U active u actual rfl rfl
    prepared.1.2 prepared.1.1 rfl rfl packet

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedFundedOpen
section
/-! # Actual opening addresses and bounds of the funded report dispatch -/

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


/-- The native frame, opener, scan windows and final address all refer to
one original returned owned memory and its chosen reader allocation. -/
structure IssuedOpenOperands (task : SignedTaskArena.Layout)
    (team frame source offsets ctl live ports sites bits w inputs guesses gates : ℕ)
    (home : Fin sites → Fin task.cube.cells) (hdr : Fin sites → BundleHeader) (owned : ℕ → ℕ) : Prop where
  frameEq : source=frame
  beforeHeader : frame+112≤task.cube.header.header
  headerWidth : (reportLayout task.before task.after source ctl task.p.parameters
    task.p.siteWidth task.p.bodyCap task.cube.stop).fieldWidth=task.p.siteWidth
  limit : task.endAddress w inputs guesses gates<2^w
  openRoom : task.OpenRoom frame offsets ctl live ports sites (2^bits) w
  openPlace : OpenSuffix.Placement (task.openInputs team frame offsets ctl live ports sites bits home hdr)
    task.cube task.before frame owned
  openReady : OpenSuffix.Ready (task.openInputs team frame offsets ctl live ports sites bits home hdr) frame owned w
  scanRoom : (task.controlRows team frame offsets ctl live ports).Room w

private theorem openedOperands {task : SignedTaskArena.Layout}
    {team frame source offsets ctl live ports sites bits w inputs guesses gates : ℕ}
    {home : Fin sites → Fin task.cube.cells} {hdr : Fin sites → BundleHeader} {initial owned : ℕ → ℕ}
    {supplied : Fin task.cube.cells → ℕ}
    (opened : FrozenControlEntry task (task.openInputs team source offsets ctl live ports sites bits home hdr)
      source frame ctl offsets w supplied initial owned)
    (room : task.OpenRoom source offsets ctl live ports sites (2^bits) w)
    (limit : task.endAddress w inputs guesses gates<2^w) :
    IssuedOpenOperands task team frame source offsets ctl live ports sites bits w inputs guesses gates home hdr owned := by
  have atFrame := opened.frame
  subst frame
  exact ⟨rfl,opened.frameEnd.trans ((Nat.le_add_right ctl 37).trans room.controlEnd),rfl,
    limit,room,opened.placement,opened.ready,room.controls_fit team⟩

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
/-- The original registered lookup supplies the opener's ready state,
allocated operand ranges, native frame equality and full reader highwater. -/
theorem ReturnedCandidateReports.openOperandsAtOwnDispatch
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (actual : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F
      original live host hdr body factors bank (b:=b) (gap:=gap) slot
      (ep:=fun z => (U z).pub) (em:=fun z => install SparseExterior.driver n (U z).routines)
      (er:=fun z => (visit z).owned.val.2.1) (out:=fun z => (visit z).owned.val.2.2) counts (outputs:=outputs) (x:=x) q)
    {u : Fin (R+1)}
    : IssuedOpenOperands t u.val ((U u).pub 0).val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs
      (d.teams*d.sites) d.entries b w actual.a actual.k actual.l host hdr (readings (visit u).owned.val.2.2) :=
  openedOperands (actual.opened.2 u) (actual.space u) actual.endFit

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedOpenParameters
section
/-! # The header and dictionary width of the returned signed opener -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Lean Meta Elab Term

private def issuedOpenParameter (operand : Syntax) (parameter : Name) : TermElabM Expr := do
  let opened ← elabTerm operand none
  let some ty ← whnfUntil (← inferType opened) ``IssuedOpenOperands
    | throwErrorAt operand "expected the operands of the returned signed opener"
  let declaration ← getConstInfo ``IssuedOpenOperands
  forallTelescope declaration.type fun fields _ => do
    for field in fields, value in ty.getAppArgs do
      if (← field.fvarId!.getUserName) == parameter then
        return value
    throwError "missing parameter {parameter} of the returned signed opener"

/-- Read the actual original bundle-header function used by the opener's placement and readiness proofs. -/
elab "issuedOpenHeader%" opened:term : term => issuedOpenParameter opened `hdr

/-- Read the actual dictionary width whose power of two bounds the opener's room. -/
elab "issuedOpenBits%" opened:term : term => issuedOpenParameter opened `bits

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalAttainedReportOperands
section
/-! # Issued report operands on the attained physical owner -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep
open Lean Meta Elab Term CompactMachine

/-- Read the exact starts, active prefix and native input length carried in the
left hand side of the attained physical owner equality. -/
private def originalOwner (attained : Expr) : MetaM (Expr × Expr × Expr) := do
  let some equality ← whnfUntil (← inferType attained) ``Eq |
    throwError "expected the attained equality of owner histories"
  let some owned ← whnfUntil equality.getAppArgs[1]! ``PinStart.ownedVisits |
    throwError "expected the original physical visits on the left hand side"
  let arguments := owned.getAppArgs
  let signature ← getConstInfo ``PinStart.ownedVisits
  forallTelescope signature.type fun params _ => do
    let names ← params.mapM fun p => p.fvarId!.getUserName
    let some n := names.idxOf? `n | throwError "missing the original input length"
    unless names.back! == `p && names[names.size-2]! == `S do
      throwError "expected the original starts and their active prefix"
    return (arguments[arguments.size-2]!,arguments.back!,arguments[n]!)

/-- The family of native pin starts recorded on the left of the attained
owner equality. -/
elab (name := attainedStarts) "attainedStarts% " atVisit:term:max : term => do
  let (starts,_,_) ← originalOwner (← elabTerm atVisit none)
  return starts

/-- The joint prefix of those same native starts, before the team's
control and report returns. -/
elab (name := attainedPrefix) "attainedPrefix% " atVisit:term:max : term => do
  let (_,reached,_) ← originalOwner (← elabTerm atVisit none)
  return reached

/-- Fill the native report theorem using identical retained report fields and
the attained execution that supplies the program's owning visit. -/
private def atAttainedOwner (method : Name) (candidate atVisit team : Syntax)
    (additional : List (Name × Syntax)) : TermElabM Expr := do
  let actual ← elabTerm candidate none
  let (U,active,n) ← originalOwner (← elabTerm atVisit none)
  let u ← elabTerm team none
  let some received ← whnfUntil (← inferType actual) ``ReturnedCandidateReports |
    throwError "expected the original returned candidate reports"
  let observed := received.getAppArgs
  let supplied ← additional.mapM fun (name,term) => do return (name, ← elabTerm term none)
  let signature ← getConstInfo method
  forallTelescope signature.type fun params _ => do
    let names ← params.mapM fun x => x.fvarId!.getUserName
    let some c := names.idxOf? `actual | throwError "missing the original returned reports"
    let some pattern ← whnfUntil (← inferType params[c]!) ``ReturnedCandidateReports |
      throwError "expected the original returned report in this theorem"
    let formal := pattern.getAppArgs
    let explicit : List (Name × Expr) := [(`actual,actual),(`U,U),(`active,active),(`n,n),(`u,u)] ++ supplied
    let arguments ← params.mapM fun x => do
      let name ← x.fvarId!.getUserName
      if let some value := explicit.lookup name then return value
      let some pos := formal.findIdx? (· == x) | throwError "missing original proof parameter {name}"
      return observed[pos]!
    return mkAppN (mkConst method received.getAppFn.constLevels!) arguments

/-- Use the supplied geometry packet on the same retained candidate. -/
elab (name := issuedOnAttainedOwner) "issuedOnAttainedOwner% " C:term:max atVisit:term:max u:term:max packet:term:max : term =>
  atAttainedOwner ``ReturnedCandidateReports.issuedGeometryAtOwnPacket C atVisit u [(`packet,packet)]

/-- The open operands recorded on the owning team's physical dispatch. -/
elab (name := openedOnAttainedOwner) "openedOnAttainedOwner% " C:term:max atVisit:term:max u:term:max : term =>
  atAttainedOwner ``ReturnedCandidateReports.openOperandsAtOwnDispatch C atVisit u []

/-- Recover the prepared scanner, allocation and routed row agreement for the
same team at the control return of its attained owner prefix. -/
elab (name := preparedOnAttainedOwner) "preparedOnAttainedOwner% " C:term:max atVisit:term:max u:term:max : term =>
  atAttainedOwner ``ReturnedCandidateReports.preparedOriginalRows C atVisit u []

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end
