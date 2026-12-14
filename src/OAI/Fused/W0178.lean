-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0165
import OAI.Fused.W0158
import OAI.Fused.W0157
import OAI.Fused.W0162
import OAI.Fused.B0022
import OAI.Fused.W0167
import OAI.Fused.W0166
import OAI.Fused.W0038
import OAI.Fused.W0169
import OAI.Fused.W0149
import OAI.Fused.W0134
import OAI.Fused.W0151
import OAI.Fused.W0059
import OAI.Fused.W0072a
import OAI.Fused.W0112

-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalLookupHostTableTerm
section
/-! # Reading the host tables on the selected frame's own wire layout -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open Lean Meta Elab Term
open private reachedLookupProjection from OAI.Fused.W0165

/-- Use the selected frame's exact source and inventory parameters when reading its original host tables. -/
elab "originalLookupHostTables% " source:term:max : term =>
  reachedLookupProjection source ``PreparationFrame.SelectedLookupSites.onHistoryHostTables

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateOriginalDelivery
section
/-! # Reading the original delivery on an assigned native report row -/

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


open VPVNP Diagonal.Layout Routing RoutingISA.Transmission Packing TeamContraction.JointHeader
open BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment

variable {r time nPin link inner n : ℕ} {Edge : Type} {G : Wiring R r time nPin link inner n Edge}
    {pin : Fin nPin → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {arrivedDir : Directory.Layout} {actualPP actualLP : ℕ → ℕ × ℕ} {arrivedOwner : ℕ → Fin (R+1)}
    {start stride : ℕ} {H : Fin (R+1) → TeamHistory w} {layout : Fin (R+1) → Pins.Layout}
    {arrived : ReturnedDelivery G pin ext wire arrivedDir actualPP actualLP arrivedOwner start stride H layout}
    {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    {groups : Fin t.cube.header.d → Fin (R+1)} {decl : LengthDeclaration t.cube.n t.cube.header.d}
    {template : DiagonalTallyPacketEmit.Frame} {index : TableEntry t.cube.n t.cube.b t.cube.h t.cube.K t.cube.s → ℕ} {total : ℕ}

private theorem publishedMemory {w R : ℕ} {a : CubeArena.Layout} {frame ctl : ℕ} {axis : Fin (a.n+1)}
    {input written : ℕ → ℕ} {before after : Memory w}
    (entry : NativeEntry a frame ctl axis R input (readings before) written) (returned : before=after) :
    NativeEntry a frame ctl axis R input (readings after) written := returned ▸ entry

private theorem beforeControls (origin cables cells entries live : ℕ) :
    origin+5*cables≤controlsBase origin cables cells entries live+37 := by
  dsimp only [controlsBase,bases]
  omega

/-- The reference-frame receiver and the routed selector agree at each real
cell of a matching declaration. -/
theorem routedOwnerWord_declaredCell {a : CubeArena.Layout} (teams : ℕ) {A : Type} [Fintype A]
    (labels : Fin a.cells → Label (a.n+1) a.header.d) (recv : A → Fin a.cells) (cost : A → ℕ)
    (decl : LengthDeclaration a.n a.header.d)
    (q : NativeAssignments.Routed (blocks:=a.header.blocks) (K:=a.K) (h:=a.h) (b:=a.b) (s:=a.s)
      (greedyOwner teams a.b a.s labels recv cost))
    (matchDecl : Routed.trueDeclaration a.b a.s q.1=decl) (c : Fin a.cells) :
    routedOwnerWord a (greedyOwner teams a.b a.s labels recv cost) labels q c.val =
      (if h : c.val<a.cells then declaredTeam a decl labels recv cost teams (labels ⟨c.val,h⟩ decl.1) else 0).val := by
  rw [routedOwnerWord_at,dite_eq_left c.isLt]
  exact congrArg (fun d' : LengthDeclaration a.n a.header.d =>
    (TeamNative.owner teams (declarationWeight a.header.blocks a.b a.K a.h d' labels recv cost) (labels c d'.1).val).val)
    matchDecl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
/-- In a returned owned-group execution, the geometric addresses from the
publication and the actual pre-scatter words give the marked report read
by each visited row of this same assignment. -/
theorem candidateBundleDelivery_of_returned_originals
    (result : TeamRows.Returns (Fin (R+1)) t.cube w)
    (q : NativeAssignments.Routed (blocks:=t.cube.header.blocks) (K:=t.cube.K) (h:=t.cube.h) (b:=t.cube.b) (s:=t.cube.s) owns)
    (writer : SharedWriters arrived g src)
    (symbols : SymbolFrame g (src anchor) t.cube.header.blocks t.cube.K t.cube.h decl groups)
    (handoff : OwnedHandoff arrived g src t.cube decl groups template index total result)
    (observed : ObservedOwned t.cube decl groups result owns (arrived.receivedRows g groups) q)
    (actual : CandidateReportPublication N t cell recv size raw site origin siteID portID F original live
      (outputs:=outputs) (x:=x) (b:=b) (gap:=gap))
    (capacity : CandidateReportCapacity N t cell recv size raw site origin state siteID edgeID portID F host hdr
      body factors bank slot (x:=x) (gap:=gap))
    (opened : CandidateReportOpening N t cell recv size raw site origin state host hdr body factors slot
      (b:=b) (ep:=result.pub) (em:=result.macros) (er:=result.finalRegs) (out:=result.output) q)
    (address : host=cell ∘ original)
    (ownerAt : ∀ c : Fin t.cube.cells, routedOwnerWord t.cube owns label q c.val=(arrivedOwner c.val).val)
    (declared : ∀ u, Header (base(u)) (origin u) t.cube.cables t.cube.cells d.entries (readings (site u).geometry))
    (issued : ∀ u : Fin (R+1), OriginalReportDelivery t d N cell original arrivedOwner
      (fun v => (H v).history.val.2.2) (report(u)) (bodyAt(u))) :
    CandidateBundleDelivery N t cell recv size raw site origin state host hdr body factors bank slot counts q (out:=result.output) := by
  subst host
  intro _ u same
  have initial := (site u).input
  rw [actual.literal u] at initial
  have native := (site u).receipt.native_entry t (site u).placement (f u) (actual.old u) (origin u)
    t.cube.cables t.cube.cells actual.pin actual.subtotal (site u).fresh (site u).gates (site u).outputs
    (site u).width (site u).off (site u).ell (site u).control (site u).profile (site u).claims
    (site u).pad raw (site u).actual initial
  rw [actual.address u] at native
  have entry := publishedMemory native (site u).actual
  exact (issued u).hostImage u writer symbols handoff observed same ownerAt entry aux siteID edgeID portID F
    (opened.2 u) (capacity.net u) capacity.codes capacity.widths (declared u) (actual.image u)
    (actual.place u) (actual.low u) (actual.reserve u) ((beforeControls ..).trans (actual.space u).controlEnd)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedDeclaredOwnerRead
section
/-! # Reading a declared cell owner from its selected physical frame -/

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
    {dim : ℕ} {P : Type*} {A : Type} {bits : P → ℕ} [Fintype A] (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells)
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

/-- Select the actual native owner on the returned writer and then read its published
group at this cell in the matching declared broadcast. -/
theorem PreparationFrame.SelectedLookupSites.ownerOnDeclaredCell
    {F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back)}
    {evidence : ∀ (x : HeaderExterior skeleton header) (u : Fin (R+1)), atSite(x,u) → Prop}
    (selected : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase
      owner word pub mac reg mem host key sizes N cell label recv amount wire same evidence)
    (written : ∀ c : Fin (ar).cells, owner c.val =
      (if bound : c.val<(ar).cells then grp (label ⟨c.val,bound⟩ (decl).1) else 0))
    (q : NativeAssignments.Routed (blocks:=(ar).header.blocks) (K:=(ar).K) (h:=(ar).h) (b:=(ar).b) (s:=(ar).s) own)
    (broadcastMatch : Routed.trueDeclaration (ar).b (ar).s q.1=decl) (c : Fin (ar).cells) :
    routedOwnerWord ar own label q c.val=(selected.installedFrame.cellOwner c.val).val := by
  let stored := (congrFun selected.projection.owned c.val).trans (written c)
  exact (routedOwnerWord_declaredCell (a:=task.cube) (A:=A) R label recv amount decl q broadcastMatch c).trans
    (congrArg Fin.val stored.symm)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRegisteredDeclaredOwnerRead
section
/-! # Declared owner words at a supplied selected lookup

The selected lookup already fixes the network, enumerations, broadcast and
preparation frame. Apply the owner read with those same parameters and then
use the lookup's own writer projection to read the configured team.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open Lean Meta Elab Term RoutingISA.Evaluator.SignedPrep

private def declaredReadOnSelected (selected : Expr) (word : Option Syntax)
    (route declaration : Syntax) : TermElabM Expr := do
  let some record ← whnfUntil (← inferType selected) ``PreparationFrame.SelectedLookupSites |
    throwError "expected the selected lookup on its preparation frame"
  let lemmaInfo ← getConstInfo ``PreparationFrame.SelectedLookupSites.ownerOnDeclaredCell
  let levels := record.getAppFn.constLevels!.take lemmaInfo.levelParams.length
  let read := mkAppN (mkConst lemmaInfo.name levels) (record.getAppArgs.push selected)
  let storedType := (← whnf (← inferType read)).bindingDomain!
  let stored ← match word with
    | some witness => elabTermEnsuringType witness storedType
    | none => forallTelescope storedType fun cell equality => do
      let some (_, value, _) := equality.eq? | throwError "expected the declared team's stored owner word"
      mkLambdaFVars cell (← mkEqRefl value)
  let native ← elabTerm route none
  let advertised ← elabTerm declaration none
  return mkAppN read #[stored, native, advertised]

/-- Read the declared owner at every cell of the supplied route using the
configured native word or an explicit proof of its value. -/
syntax "selectedDeclaredOwner% " term:max " on " term:max " matching " term:max (ppSpace "given " term:max)? : term

elab_rules : term
  | `(selectedDeclaredOwner% $s on $q matching $d given $w) => withoutErrToSorry do
    declaredReadOnSelected (← elabTerm s none) (some w) q d
  | `(selectedDeclaredOwner% $s on $q matching $d) => withoutErrToSorry do
    declaredReadOnSelected (← elabTerm s none) none q d

/-- Read the receiving team's word through the projection of the same registered lookup.
The optional witness supplies the native owner at each cell. The calendar installs
this declared word definitionally. -/
syntax "registeredOwnerWords% " term:max " on " term:max " matching " term:max (ppSpace "given " term:max)? : term

macro_rules
  | `(registeredOwnerWords% $s on $q matching $d given $w) => do
    let owned := mkIdent `owned
    let projection := mkIdent `projection
    `(publishedOwnerRead% (selectedDeclaredOwner% $s on $q matching $d given $w)
        via (issuedField% $owned (issuedField% $projection $s)))
  | `(registeredOwnerWords% $s on $q matching $d) => do
    let owned := mkIdent `owned
    let projection := mkIdent `projection
    `(publishedOwnerRead% (selectedDeclaredOwner% $s on $q matching $d)
        via (issuedField% $owned (issuedField% $projection $s)))

open Lean.Elab.Command in
run_cmd liftTermElabM do
  let prior ← getConstInfo ``PreparationFrame.SelectedLookupSites.ownerOnDeclaredCell
  let proof ← forallTelescope prior.type fun inputs _ => do
    let (site, written, route, declaration) := (inputs[inputs.size-5]!, inputs[inputs.size-4]!,
      inputs[inputs.size-3]!, inputs[inputs.size-2]!)
    let s ← exprToSyntax site
    let w ← exprToSyntax written
    let q ← exprToSyntax route
    let d ← exprToSyntax declaration
    let read ← withoutErrToSorry <| elabTerm (← `(registeredOwnerWords% $s on $q matching $d given $w)) none
    mkLambdaFVars (inputs.extract 0 (inputs.size-1)) (← instantiateMVars read)
  let name := `OAI.Computability.BorderVNP.TeamContraction.PreparationFrame.SelectedLookupSites.publishedOwnerOnDeclaredCell
  addDecl (.thmDecl { name := name, levelParams := prior.levelParams, type := ← inferType proof, value := proof })
  addDocStringCore name "On each matching route, every cell reads the configured owner's receiving-team word through the writer of its own selected lookup."

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedLookupFrameFields
section
/-! # The frame and wire extent of the selected lookup -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open Lean Elab Term
open private reachedLookupProjection from OAI.Fused.W0165

/-- Read the installed frame with the same parameters and finite enumerations
as the selected lookup. -/
elab (name := originalLookupFrame) "originalLookupFrame% " source:term : term =>
  reachedLookupProjection source ``PreparationFrame.SelectedLookupSites.installedFrame

/-- Read the stored equality of header extents from the original wire. -/
elab (name := originalLookupHeader) "originalLookupHeader% " source:term : term =>
  reachedLookupProjection source ``PreparationFrame.SelectedLookupSites.installedHeader

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedLookupExterior
section
/-! # The issuing exterior of a returned site on the common wire -/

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
    {dim : ℕ} {P A : Type*} {bits : P → ℕ} [Fintype A] (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells)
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

/-- The original header exterior that supplies this returned site. -/
noncomputable abbrev PreparationFrame.SelectedLookupSites.issuingExterior
    {F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back)}
    {evidence : ∀ (x : X) (u : Fin (R+1)), atSite(x,u) → Prop}
    (_chosen : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
      pub mac reg mem host key sizes N cell label recv amount wire same evidence)
    (x : HeaderExterior wire header) : HeaderExterior skeleton header :=
  back x

/-- Both sides refer to the same physical candidate, including its native inventory. -/
theorem PreparationFrame.SelectedLookupSites.issuingExterior_site
    {F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back)}
    {evidence : ∀ (x : X) (u : Fin (R+1)), atSite(x,u) → Prop}
    (chosen : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
      pub mac reg mem host key sizes N cell label recv amount wire same evidence)
    (x : HeaderExterior wire header) (u : Fin (R+1)) :
    chosen.site (chosen.issuingExterior x) u = chosen.returnedSite x u := rfl

open Lean Meta Elab Term
open private reachedLookupProjection from OAI.Fused.W0165

/-- Read the original exterior using all parameters of this selected lookup. -/
elab "originalLookupExterior%" source:term:max exterior:term:max : term => do
  let original ← reachedLookupProjection source ``PreparationFrame.SelectedLookupSites.issuingExterior
  let .forallE _ domain _ _ ← whnfForall (← inferType original) | throwError "expected a map from the installed exterior"
  let x ← elabTerm exterior (some domain)
  pure (mkApp original x)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedLookupHistoryMethods
section
/-! # The issued history and its exact tail evidence -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open Lean Meta Elab Term
open private reachedLookupProjection from OAI.Fused.W0165

-- The last argument of each physical observation is the actual returned tail.
-- Capture it under its own team binder before assembling the method application.
private def onActualHistory (name : Name) (chosen exterior history actual : Syntax) : TermElabM Expr := do
  let method ← reachedLookupProjection chosen name
  let x ← elabTerm exterior none
  let h ← elabTerm history none
  let observed ← elabTerm actual none
  let tail ← forallBoundedTelescope (← inferType observed) (some 1) fun teams body => do
    unless teams.size == 1 do throwError "expected one observation per issued team"
    let some first ← whnfUntil body ``And | throwError "expected the recorded public argument"
    let some second ← whnfUntil first.appArg! ``And | throwError "expected the recorded macro library and remaining facts"
    mkLambdaFVars teams second.appArg!
  return mkAppN method #[x,h,tail,observed]

/-- Use the actual returned observation at the input exterior, retaining its last conjunct. -/
elab "originalSiteOnActual% " chosen:term:max exterior:term:max history:term:max actual:term:max : term =>
  onActualHistory ``PreparationFrame.SelectedLookupSites.siteOnHistory chosen exterior history actual

/-- Preserve the chronology on the same returned observation and team. -/
elab "originalStagesOnActual% " chosen:term:max exterior:term:max history:term:max actual:term:max : term =>
  onActualHistory ``PreparationFrame.SelectedLookupSites.siteOnHistory_stages chosen exterior history actual

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalStoredOriginalSourceOperands
section
/-! # Recovering the operands of a report collected at its original site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term RoutingISA.FragmentRows

private def originalFields (head : Name) (applied : Expr) : MetaM (NameMap Expr) := do
  let mut signature := (←getConstInfo head).type
  let mut fields : NameMap Expr := {}
  for v in applied.getAppArgs do
    let .forallE key _ rest _ := signature | throwError "unexpected original report metadata"
    fields := fields.insert key v
    signature := rest
  return fields

/-- Read the genuine original report's schema, emission, ownership and directory
from its funded subtype. The bank is the stored argument of its retained bundle.
The extra return value is the port enumeration stored on this same report. -/
def SignedCalendarAt.storedOriginalInputs (receipt : Expr) : MetaM (NameMap Expr × Expr) := do
  let d := mkProj ``Subtype 0 receipt
  let some model ← whnfUntil (←inferType d) ``EmittedReport | throwError "expected the emitted original report"
  let some native ← whnfUntil (←inferType (mkProj ``Subtype 1 receipt)) ``EmittedReport.FundedFacts |
    throwError "expected all saved facts of the same original report"
  let mut fields ← originalFields ``EmittedReport.FundedFacts native
  let schema ← originalFields ``EmittedReport model
  for key in [`E,`I,`P] do
    let some value := schema.find? key | throwError "missing original schema {key}"
    fields := fields.insert key value
  let some payload := fields.find? `payload | throwError "missing saved payload"
  let some retained ← whnfUntil payload ``Packing.DeckGrid.WiredWitness.retainedBundle |
    throwError "expected this history's retained report bundle"
  fields := fields.insert `bank retained.getAppArgs.back!
  let mut signature := (←getConstInfo ``EmittedReport).type
  for v in model.getAppArgs do
    let .forallE _ _ rest info := signature | throwError "unknown original report schema"
    if info.isInstImplicit then return (fields,v)
    signature := rest
  throwError "missing original port enumeration"

/-- Apply a field-and-team operation to a single received funded report. All
the intermediate arguments are read from that same report's type. -/
def SignedCalendarAt.payStoredOriginalReport (point receipt : Expr) : MetaM Expr := do
  let (native,port) ← storedOriginalInputs receipt
  let mut value := point
  let mut type ← inferType point
  for _ in [:45] do
    let .forallE name domain body info ← whnf type | throwError "expected the received original report"
    let key := name.eraseMacroScopes
    if key == `original then return mkApp value receipt
    let supplied := if info.isInstImplicit then some port else native.find? key
    let some x := supplied
      | if (←whnfUntil domain ``Subtype).isSome then return mkApp value receipt
        else throwError "the genuine original report has no {name} operand"
    value := mkApp value x
    type := body.instantiate1 x
  throwError "the stored original report is missing"

private def restoreOriginalSchema (point : Expr) : MetaM Expr := do
  let .forallE first _ _ _ ← whnf (←inferType point) | throwError "expected a report-paying operation"
  if first.eraseMacroScopes == `E then return point
  let applied ← if point.isFVar then pure ((←point.fvarId!.getDecl).value?.getD point) else pure point
  let args := applied.getAppArgs
  for n in [1:5] do
    if n ≤ args.size && (args.extract (args.size-n) args.size).all (fun x => x.getAppFn.isMVar) then
      let original := mkAppN applied.getAppFn (args.extract 0 (args.size - n))
      let .forallE key _ _ _ ← whnf (←inferType original) | continue
      if key.eraseMacroScopes == `E then return original
  throwError "expected the paying operation before its original report schema"

/-- Pay for the original case using the single received source at that field and team. -/
elab "payStoredOriginalReport% " point:term:max receipt:term:max : term => do
  let p ← if point.raw.isIdent then
    match (←getLCtx).findFromUserName? point.raw.getId with
    | some decl => pure decl.toExpr
    | none => elabTerm point none
  else elabTerm point none
  let original ← elabTerm receipt none
  SignedCalendarAt.payStoredOriginalReport (←restoreOriginalSchema p) original

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalStoredReportPacking
section
/-! # Storing the parameters of an original funded report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.SignedCalendarAt

open Lean Meta Elab Term

/-- Pack a single earned receipt at the field and team of the expected stored
family. The receipt itself is the last component, so its entire funding
predicate and the native call it issued remain attached to that report. -/
def packEarnedOriginalReportAt (receipt target : Expr) : MetaM Expr := do
  let (source, finitePort) ← storedOriginalInputs receipt
  let names := #[`E, `I, `P, `iP, `bank, `fit, `cells, `emission, `Seed, `seed, `native]
  let mut components : Array (Expr × Expr) := #[]
  let mut remaining := target
  for name in names do
    let some pair ← whnfUntil remaining ``PSigma
      | throwError "expected a dependent pair for the original report's {name}"
    let some value := (if name == `iP then some finitePort else source.find? name)
      | throwError "the funded report has no {name} parameter"
    components := components.push (pair, value)
    remaining := pair.appArg!.beta #[value]
  unless (← whnfUntil remaining ``Subtype).isSome do
    throwError "expected the complete original funded report after its source parameters"
  let mut packed := receipt
  for (pair, value) in components.reverse do
    packed := mkAppN (mkConst ``PSigma.mk pair.getAppFn.constLevels!) (pair.getAppArgs ++ #[value, packed])
  return packed

/-- Fill the expected original site from the single funding receipt which
carries its emission, retained bank, seed, and native call. -/
elab "packEarnedOriginalReportAt% " receipt:term:max : term <= target => do
  packEarnedOriginalReportAt (← elabTerm receipt none) target

end Diagonal.SignedCalendarAt

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalLocatedSignedGrid
section
/-! # The selected signed seed grid and the physical directory used by its frozen table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Epoch Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open Shortening.PublicCapacity EnrichedOuter ExternalSew TeamScales TeamContraction ProcessorSlots RoutingISA RoutingISA.Evaluator
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar FieldProcessor
open scoped Classical BorderVNP.Epoch.Cube

set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {G : PaidIdentity F D m}
    {S : SiteSchedule G} (cube : FixedCube K) {extra E deg Q A B j : ℕ}
    {scales : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} scales (E+1) deg Q A B j)
    (header n : ℕ)

local notation "batch" => stretch b.ρ n
local notation "axes" => Fintype.card (Epoch.Cube D)
local notation "start" => CoverScale.initialDepth (Epoch.Cube D) batch n
local notation "depth₀" => start-1
local notation "tileCount₀" => GridHosts.tileCount axes depth₀
local notation "tileBlock" => GridHosts.inputBlockWidth batch n axes depth₀
local notation "epochs₀" => epochs scales.τ n
local notation "copies₀" => width n scales.α
local notation "teams₀" => b.physical.teamsPred n
local notation "link₀" => b.physical.link n
local notation "word₀" => b.physical.word n
local notation "xi" => (scales.τ:ℝ)/5

/-- Public dimensions, source-storage ceilings and the two compatible
packet admissions on the same rounded signed grid, before any input pin. -/
structure LocatedSignedGridAt : Prop where
  /-- Reinsert the initial frozen-grid layer. -/
  depth_eq : depth₀+1 = start
  /-- The deck index enumerates precisely the initial sites. -/
  tiles_eq : tileCount₀ = CoverScale.sites (Epoch.Cube D) start
  /-- The replicated output teams fill the physical processor array. -/
  count : (fan S)^epochs₀*copies₀ = teams₀+1
  /-- Each input block has a physical address. -/
  block_pos : 0 < tileBlock
  /-- The unrounded input ports fit the chosen physical link. -/
  block_le : tileBlock ≤ link₀
  /-- At least one bit is available per public logarithm. -/
  log_pos : 1 ≤ logWidth batch n
  /-- Public word width is the phase-degree power used by the packet budget. -/
  word_eq : word₀ = (logWidth batch n)^(E+2)
  /-- The arithmetic link length agrees with the physical processor scale. -/
  link_eq : link₀ = TeamScales.link xi (teams₀+1) n
  /-- The final shape still contains a port of the initial grid. -/
  sites_pos : 0 < (boundaryShape S (depth₀+1) epochs₀).sites
  /-- The seed description and record fields fit the storage ceiling. -/
  geometricStorage : SeedStorage axes n batch depth₀ copies₀ epochs₀ (fan S) S.recordFactor header scales.α
  /-- The public seed program fits the same storage ceiling. -/
  programStorage : SeedStorage axes n batch depth₀ copies₀ epochs₀ (fan S) S.publicProgramFactor header scales.α
  /-- Original descriptor words, body capacities and the complete
  retransmitted literal volume fit the actual processor tail. -/
  literalRanges :
    let capacity := seedBoxCapacity n batch axes depth₀ (Fintype.card (Direction axes))
    let desc := seedDescriptionWidth n batch axes depth₀ (header*logWidth batch n) (BottomGridBank.bodyBudget capacity)
    let tail := literal scales.α n/2
    0<tail ∧ capacity≤n ∧ desc≤n ∧ desc≤tail ∧
      ((fan S)^epochs₀*tileCount₀)*desc≤(teams₀+1)*batch*tail
  /-- The native field, count vector and factor header fit on the actual
  paid/cube scalar numbering. The chosen hardware word extends the short
  chronology width in the packet input certificate. -/
  packetNumerals :
    let mass := S.publicProgramFactor^epochs₀*initialMass (D:=D) n batch depth₀ copies₀ header
    let birth := max 2 (max copies₀ (seedBoxCapacity n batch axes depth₀ (Fintype.card (Direction axes))))
    let coefficient := (birthWordCoefficient G+8)*(BankCharges.bound G+1)*(S.populationFactor+2)
    let scalar := max (15*mass) (boundary S (depth₀+1) epochs₀).sites +
      max (max birth (coefficient*(mass+1))) (max 1 (15*mass))+1
    let hooks := Fintype.card (G.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
    ∀ w ≥ 60*logWidth batch n,
      FrozenPacketNumerals G (fun z => cube.scalarNumber G (.inl z)) hooks (header*logWidth batch n) w scalar mass

  /-- The same label rows admit the boundary packets for this physical team count. -/
  packets : ∀ work, ∀ plan : SeedPlan S n batch depth₀ epochs₀ copies₀ header work,
    ∃ labels : plan.SignedLabelRows count link₀ (cube.pred+1) scales.α xi,
      plan.AdmitsSignedPackets cube scales.α xi count labels

  /-- The actual sewn private grid bounds every cell's supplied words. -/
  cellLoads : ∀ work, ∀ plan : SeedPlan S n batch depth₀ epochs₀ copies₀ header work,
    plan.SewnCellLoads count link₀
  /-- The real per-cell stride includes the original descriptors, supplied
  words, report gap and the final one-word sentinel. -/
  placementSpan :
    let bytes := seedDescriptionWidth n batch axes depth₀ (header*logWidth batch n)
      (BottomGridBank.bodyBudget (seedBoxCapacity n batch axes depth₀ (Fintype.card (Direction axes))))
    ∀ gap supplied, gap≤n^2 → supplied≤TeamScales.width n (1/5:ℝ) →
      supplied+gap+((fan S)^epochs₀*tileCount₀)*bytes≤3*(batch*n)^2+1

  /-- Each actual processor has a distinct slot among the initial grid tiles. -/
  processors_le_tiles : batch≤tileCount₀
  /-- The enlarged phase degree gives enough room for every actual report
  source, counted with the selected grid depth and copy multiplicity. -/
  issuedReportScale : E+2 ≤ deg → GridReportScaleAt cube b header n
  /-- The numbered grammar labels of this very batch fit its physical word. -/
  labelFit : Branch.pairedTableParameters n (stretch b.σ n) ≤ 2^word₀

/-- All of these equalities and admissions hold on the same sufficiently
large lengths. The final site bound follows directly from the original
port rectangle retained at every epoch. -/
theorem JointSchedule.eventually_located_signed_grid : ∀ᶠ n : ℕ in atTop, LocatedSignedGridAt cube b header n := by
  filter_upwards [b.eventually_signed_grid,b.eventually_signed_packet_admission cube header,
    b.eventually_geometricSeedStorage header,b.eventually_programSeedStorage header,b.eventually_seedLiteralRanges header,
    b.eventually_frozen_packet_numerals header (Fintype.card (G.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      (fun z => cube.scalarNumber G (.inl z)),b.eventually_signedSewnCellLoads header,
    b.eventually_frozen_supplied_directory header,b.eventually_frozen_grid_processors,eventually_ge_atTop 1,
    b.eventually_gridReportScale cube header,b.eventually_gridMarkWidths]
    with n grid admitted geom stored literalFit numerals loads placement procs hn report marks
  let r := stretch b.ρ n
  let h := CoverScale.initialDepth (Epoch.Cube D) r n
  let d := h-1
  have depth : d+1=h := Nat.sub_add_cancel (show 1≤h from Nat.succ_pos _)
  have tiles := (seedPortCount (D:=D) d).trans (congrArg (CoverScale.sites (Epoch.Cube D)) depth)
  have log : 1 ≤ logWidth r n := by
    rw [Shortening.PublicCapacity.public_logWidth]
    have hr : 1 ≤ r := stretch_one b.ρ n
    have pair : 1 ≤ n*r := Nat.mul_le_mul hn hr
    have two : 2 ≤ 2*n*r := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 pair
    exact (Nat.clog_mono_right 2 two).trans' (by decide)
  have physical := b.sizes hn
  have link := physical.2.1.trans (congrArg (fun R => TeamScales.link ((scales.τ:ℝ)/5) R n) physical.1.symm)
  have sites := (FrozenTape.ports_fit S (d+1)).1 (epochs scales.τ n)
  have live : 0 < (S.fanIn^S.rounds)^(epochs scales.τ n)*CoverScale.sites (Epoch.Cube D) (d+1) :=
    Nat.mul_pos (pow_pos (pow_pos S.positiveFanIn _) _) Fintype.card_pos
  refine ⟨depth,tiles,grid.1,grid.2.1,grid.2.2,log,physical.2.2.1,link,live.trans_le sites,geom,stored,literalFit,numerals,?_,?_,placement,procs,report,marks.1⟩
  · intro work plan
    obtain ⟨_,labels,packets⟩ := admitted work plan
    exact ⟨labels,packets⟩
  · intro work plan
    exact (loads work plan).choose_spec

variable {cube b header n}

/-- Every original power bit uses a shift below the word width of this grid. -/
theorem LocatedSignedGridAt.wordFit (grid : LocatedSignedGridAt cube b header n) :
    logWidth (stretch b.ρ n) n ≤ b.physical.word n := by
  rw [grid.word_eq]
  exact Nat.le_self_pow (by omega) _

/-- Physical sites, cable blocks and retained source bundles in the selected
directory on a wiring whose true program-plus-literal length is known. -/
theorem LocatedSignedGridAt.directory (grid : LocatedSignedGridAt cube b header n)
    {time pins ell inner : ℕ} {Edge : Type} (wiring : Wiring teams₀ batch time pins ell inner n Edge)
    (literalSize : wiring.program.length+time = literal scales.α n) (linkEq : ell=link₀) (desc : ℕ) :
    freeDirectory teams₀ batch (wiring.program.length+time) ell tileCount₀ tileBlock
      ((fan S)^epochs₀*tileCount₀) desc = b.signedStartupDirectory n desc := by
  unfold JointSchedule.signedStartupDirectory
  unfold GridHosts.inputBlockWidth
  rw [literalSize,linkEq,grid.tiles_eq]
  rfl

/-- The emitted packet inputs for the very directory read by the frozen
table, including its actual paid-scalar numbering. This instantiates the
calendar's directory bounds through the physical wiring identity. -/
theorem LocatedSignedGridAt.packet_inputs (grid : LocatedSignedGridAt cube b header n)
    (φ : K →+* F) (q : ℕ) (adv : ℕ → ℕ) (c k factor volume : ℕ)
    (checked : CalendarOutputAt cube b φ q adv c k factor volume n)
    {time pins ell inner : ℕ} {Edge : Type} (wiring : Wiring teams₀ batch time pins ell inner n Edge)
    (literalSize : wiring.program.length+time = literal scales.α n) (linkEq : ell=link₀)
    (order : Fin tileCount₀ ≃ (Fin axes → Deck (depth₀+2)))
    (position : (Fin axes → Deck (depth₀+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖≤1}) (desc : ℕ) :
    let sites := tileCount₀
    let origins := (fan S)^epochs₀*sites
    let dir := freeDirectory teams₀ batch (wiring.program.length+time) ell sites tileBlock origins desc
    let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S (depth₀+1) epochs₀)
    let g := Fintype.card (G.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
    SignedPacketInputBounds S (depth₀+1) epochs₀ cells ((teams₀+1)*sites) (60*logWidth batch n) word₀
      (logWidth batch n) E volume g (Boundary.seedFormat wiring order position copies₀)
      {dir with sites := sites,entries := origins} rfl (fun z => cube.scalarNumber G (.inl z)) := by
  intro sites origins dir cells g
  have eqn : dir=b.signedStartupDirectory n desc := grid.directory wiring literalSize linkEq desc
  rw [eqn]
  exact (checked.2.2 wiring order position desc (fun z => cube.scalarNumber G (.inl z))).2

/-- The actual zero-tail tape registered before the field literals has the
source program length, both cut fields, sorter setup and complete free field.
Its directory therefore uses the same description width, tile numbers, and
replicated entries as the one used for the signed startup. -/
theorem LocatedSignedGridAt.template_directory {k : ℕ} (grid : LocatedSignedGridAt cube b header (k+1))
    (pins : ℕ) :
    let n := k+1
    let r := stretch b.ρ n
    let d := CoverScale.initialDepth (Epoch.Cube D) r n-1
    let tiles := GridHosts.tileCount (Fintype.card (Epoch.Cube D)) d
    let blockSize := GridHosts.inputBlockWidth r n (Fintype.card (Epoch.Cube D)) d
    let T := epochs scales.τ n
    let R := b.physical.teamsPred n
    let w := b.physical.word n
    let ξ := (scales.τ:ℝ)/5
    let link := TeamScales.link ξ (R+1) n
    let ec := Wires.sortExponent (block ξ n)
    let eval := signedBody (cube.cubeID G)
    let physical := cube.signedSiteProgram G
    let len := freeWidth physical scales.α 32 64 r w n
    let tail := setupWidth (w+1) n+(prefixCapacity r 32 64 w n+1+len)
    let time := TeamContraction.cutWidth n+tail
    let cap := seedBoxCapacity n r (Fintype.card (Epoch.Cube D)) d
      (Fintype.card (DeckGrid.Direction (Fintype.card (Epoch.Cube D))))
    let desc := seedDescriptionWidth n r (Fintype.card (Epoch.Cube D)) d (header*logWidth r n) (BottomGridBank.bodyBudget cap)
    ∀ geo : Scale physical ((withStartup eval).slots+1) 64 32 scales.α ξ r n R w ec,
      let template := tapeTemplate (R:=R) (r:=r) (regs:=64) (w:=w) (e:=ec) (width:=w+1)
        (link:=link) (k:=k) (a:=tail) physical geo.fits pins
      template.program.length+time = literal scales.α n ∧
        freeDirectory R r (template.program.length+time) link tiles blockSize ((fan S)^T*tiles) desc =
          b.signedStartupDirectory n desc := by
  intro n r d tiles blockSize T R w ξ link ec eval physical len tail time cap desc geo template
  have length : template.program.length+time=literal scales.α n := geo.literalSize
  exact ⟨length,grid.directory template length grid.link_eq.symm desc⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalLocatedSignedSourceBounds
section
/-! # The actual original block and retained program fit the short frozen history words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Epoch Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open Shortening.PublicCapacity EnrichedOuter ExternalSew TeamScales TeamContraction ProcessorSlots RoutingISA RoutingISA.Evaluator
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar FieldProcessor
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K F : Type} [Field F] [Field K] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {cube : FixedCube K} {a E p Q A B j : ℕ} {s : EpochScales S (cube.pred+1) a}
    {b : JointSchedule.{0} s (E+1) p Q A B j} {n header : ℕ}

/-- Taking the numerical certificate at the short word bounds the entire loaded
program. It also bounds the original replicated block inside the actual base mass. -/
theorem LocatedSignedGridAt.source_bounds (grid : LocatedSignedGridAt cube b header n) :
    let r := stretch b.ρ n
    let d := CoverScale.initialDepth (Cube D) r n-1
    let copies := width n s.α
    let short := 60*logWidth r n
    let L := S.publicProgramFactor^epochs s.τ n*initialMass (D:=D) n r d copies header
    copies*GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d < 2^short ∧ 15*L < 2^short := by
  intro r d copies short L
  let axes := Fintype.card (Cube D)
  let deg := Fintype.card (Direction axes)
  let K₀ := seedBoxCapacity n r axes d deg
  let H := seedChannelWidth n r axes d
  let desc := seedDescriptionWidth n r axes d (header*logWidth r n) (BottomGridBank.bodyBudget K₀)
  have cap : GridHosts.inputBlockWidth r n axes d ≤ K₀ := by dsimp only [K₀,seedBoxCapacity]; omega
  have block : copies*GridHosts.inputBlockWidth r n axes d ≤ initialMass (D:=D) n r d copies header := by
    have h : GridHosts.inputBlockWidth r n axes d ≤ 2*K₀+desc+(2*deg+1)*H := by omega
    change _ ≤ seedPublicBase deg+12+810487*K₀+copies*(2*K₀+desc+(2*deg+1)*H)
    exact (Nat.mul_le_mul_left copies h).trans (Nat.le_add_left _ _)
  have positive : 0 < S.publicProgramFactor := by
    unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor Epoch.Round.epochRecordFactor
    positivity
  have loaded : initialMass (D:=D) n r d copies header ≤ L := Nat.le_mul_of_pos_left _ (Nat.pow_pos positive)
  have raw := (grid.packetNumerals short le_rfl).operands
  have lower (mass site scalar w : ℕ) (hr : max (15*mass) site+scalar+1<2^w) : 15*mass<2^w := by omega
  have room : 15*L < 2^short := lower L _ _ short raw
  exact ⟨block.trans_lt (loaded.trans_lt (by omega)),room⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end
