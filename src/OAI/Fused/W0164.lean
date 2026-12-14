-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0154
import OAI.Fused.W0134
import OAI.Fused.W0141
import OAI.Fused.W0012
import OAI.Computability.BorderVNP.PackedNativeDemandPlacement
import OAI.Fused.W0057
import OAI.Fused.W0153
import OAI.Fused.W0146
import OAI.Fused.W0101
import OAI.Fused.W0076
import OAI.Fused.W0075
import OAI.Fused.W0038
import OAI.Fused.W0124
import OAI.Fused.W0097
import OAI.Fused.W0033
import OAI.Fused.W0149
import OAI.Fused.W0150
import OAI.Fused.W0151
import OAI.Fused.W0140
import OAI.Fused.W0117

-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedCandidateWriterTerm
section
/-! # Applying the selected writer lookup to a concrete physical site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open Lean Meta Elab Term RoutingISA.Evaluator.SignedPrep

private def appliedParameters (e : Expr) (head : Name) : MetaM (Expr × NameMap Expr) := do
  let some app ← whnfUntil e head | throwError "expected {head} in the selected signed site"
  let info ← getConstInfo head
  let args := app.getAppArgs
  forallTelescope info.type fun binders _ => do
    let mut values : NameMap Expr := {}
    for binder in binders, arg in args do
      values := values.insert (← binder.fvarId!.getUserName) arg
    return (app, values)

private def parameter (args : NameMap Expr) (name : Name) : MetaM Expr := do
  let some value := args.find? name | throwError "missing parameter {name} in the selected signed site"
  return value

/-- Elaborate an application of the proved physical selection operation using the
parameter types of the original site. The result term is checked by the kernel. -/
elab "selectedCandidateWriterLookup%" task:term:max word:term:max label:term:max evidence:term:max result:term:max : term => do
  let task ← elabTerm task none
  let word ← elabTerm word none
  let label ← elabTerm label none
  let evidence ← elabTerm evidence none
  let result ← elabTerm result none
  forallBoundedTelescope (← inferType evidence) (some 3) fun binders _ => do
    unless binders.size == 3 do throwError "expected an exterior, a team and the reached signed site"
    let x := binders[0]!
    let u := binders[1]!
    let (siteApp, site) ← appliedParameters (← inferType binders[2]!) ``CandidateSite
    let (_, exterior) ← appliedParameters (← inferType x) ``HeaderExterior
    let (_, fields) ← appliedParameters (← parameter site `fields) ``Wiring.processorFields
    let (_, pins) ← appliedParameters (← parameter site `pins) ``Wiring.pinLayout
    let (_, transfer) ← appliedParameters (← parameter site `f) ``Wiring.transferFrame
    let mut args := site
    for name in [`R,`r,`t,`d,`link,`inner,`n,`Edge,`G,`pin] do
      args := args.insert name (← parameter fields name)
    args := args.insert `skeleton (← parameter exterior `L)
    args := args.insert `header (← parameter exterior `header)
    args := args.insert `volume (← parameter site `X)
    args := args.insert `dim (← parameter site `D₀)
    for (name, source) in [(`ib,`ibase),(`hb,`hbase),(`sb,`starbase)] do
      args := args.insert name (← mkLambdaFVars #[u] (← parameter pins source))
    args := args.insert `dst (← mkLambdaFVars #[u] (← parameter transfer `dst))
    args := args.insert `guess (← mkLambdaFVars #[u] (← parameter site `guess))
    for name in [`pub,`mac,`reg,`mem] do
      args := args.insert name (← mkLambdaFVars #[x,u] (← parameter site name))
    args := args.insert `task task |>.insert `word word |>.insert `label label
      |>.insert `evidence evidence |>.insert `result result
    let operation ← getConstInfo ``selectedLookupOfCandidateWriters
    let fn := Lean.mkConst operation.name siteApp.getAppFn.constLevels!
    forallTelescope operation.type fun params _ => do
      let actual ← params.mapM fun param => do
        let name ← param.fvarId!.getUserName
        if let some value := args.find? name then return value
        -- Instances for the site inventory and received row indices.
        let ty ← inferType param
        unless ty.isAppOf ``Fintype do throwError "missing selection argument {name}"
        let index ← ty.appArg!.fvarId!.getUserName
        if index == `I then
          -- CandidateSite carries the very instance used to enumerate its hosts.
          return siteApp.getAppArgs[22]!
        let α ← parameter site index
        synthInstance (mkApp (Lean.mkConst ``Fintype [← getDecLevel α]) α)
      return mkAppN fn actual

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedCandidateWriterLabel
section
/-! # The label entering a selected physical writer's declared team weights -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open Lean Elab Term Meta RoutingISA.Evaluator.SignedPrep Cube.Physical

private def writerArgument (e : Expr) (head : Name) (field : Name) : MetaM Expr := do
  let some app ← whnfUntil e head | throwError "expected {head}"
  let info ← getConstInfo head
  forallTelescope info.type fun fields _ => do
    let some i ← fields.findIdxM? fun v => return (← v.fvarId!.getUserName) == field
      | throwError "missing {field}"
    return app.getAppArgs[i]!

/-- Read the original label used to compute this actual site's team for a
declared group. The computed and expanded forms both contain the same label. -/
elab "physicalWriterLabel%" evidence:term:max : term => do
  let evidence ← elabTerm evidence none
  forallBoundedTelescope (← inferType evidence) (some 3) fun bs _ => do
    unless bs.size == 3 do throwError "expected an exterior, a team and its signed site"
    let group ← writerArgument (← inferType bs[2]!) ``CandidateSite `group
    if group.isAppOf ``declaredTeam then
      return ← writerArgument group ``declaredTeam `label
    lambdaTelescope (← whnf group) fun _ output => do
      let weights ← writerArgument output ``Cube.TeamNative.owner `ws
      writerArgument weights ``declarationWeight `label

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedCandidateWriterResult
section
/-! # The result type of the selected physical writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open Lean Meta Elab Term

private def lookupLevels : List Level := [Level.param `u_1, Level.param `u_2, Level.param `u_3]

local elab "selectedPhysicalTypeFamily%" : term => do
  let old := Lean.mkConst ``selectedLookupOfCandidateWriters lookupLevels
  forallTelescope (← inferType old) fun args result => mkLambdaFVars args result

/-- The returned sites on the very wire and frame selected by the positive
candidate writer. Its parameters are those of `selectedLookupOfCandidateWriters`. -/
noncomputable def selectedPhysicalWriterType.{u_1,u_2,u_3} := selectedPhysicalTypeFamily%

local elab "selectedPhysicalSignature%" : term => do
  let old := Lean.mkConst ``selectedLookupOfCandidateWriters lookupLevels
  let family := Lean.mkConst ``selectedPhysicalWriterType lookupLevels
  forallTelescope (← inferType old) fun args _ => mkForallFVars args (mkAppN family args)

/-- The original writer selection, with its dependent return type named before
specializing to a calendar. -/
noncomputable def selectedPhysicalWriter.{u_1,u_2,u_3} : selectedPhysicalSignature% :=
  @selectedLookupOfCandidateWriters.{u_1,u_2,u_3}

/-- Keep the selected result type as an application of the named type family
when the physical arguments are specialized. -/
elab "namedPhysicalLookup%" actual:term:max : term => do
  let old ← elabTerm actual none
  unless old.isAppOf ``selectedLookupOfCandidateWriters do throwError "expected the selected physical writer"
  return mkAppN (Lean.mkConst ``selectedPhysicalWriter old.getAppFn.constLevels!) old.getAppArgs

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedReportRows
section
/-! # The filled signed report directory on each history, before private claims -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open Packing.BundleDirectory

/-- A cell emitted by the stable original-bundle grouping contains exactly
its source bundles in ordinal order. -/
theorem sourceCells_bundles {C J : ℕ} (l : ReportLayout) (home : Fin J → Fin C)
    (payload : Fin J → ReportBundle) (team : ℕ) (who bank supply privateWidth : ℕ → ℕ)
    (digits : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (i : Fin (sourceCells l home payload team who bank supply privateWidth digits).length) :
    let r := (sourceCells l home payload team who bank supply privateWidth digits).get i
    r.bundles = (sourceRows home r.number).map payload := by
  intro r
  have hr : r ∈ sourceCells l home payload team who bank supply privateWidth digits := List.get_mem _ i
  obtain ⟨c,_,eq⟩ := List.mem_map.mp hr
  exact (congrArg (fun v : ReportCell l => v.bundles = (sourceRows home v.number).map payload) eq).mp rfl

/-- The reported widths on a compact cell come from that cell's global
supplied and private word counts. -/
theorem sourceCells_widths {C J : ℕ} (l : ReportLayout) (home : Fin J → Fin C)
    (payload : Fin J → ReportBundle) (team : ℕ) (who bank supply privateWidth : ℕ → ℕ)
    (digits : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (i : Fin (sourceCells l home payload team who bank supply privateWidth digits).length) :
    let r := (sourceCells l home payload team who bank supply privateWidth digits).get i
    r.supplied = supply r.number ∧ r.privateWires = privateWidth r.number := by
  intro r
  have hr : r ∈ sourceCells l home payload team who bank supply privateWidth digits := List.get_mem _ i
  obtain ⟨c,_,eq⟩ := List.mem_map.mp hr
  exact (congrArg (fun v : ReportCell l => v.supplied = supply v.number ∧ v.privateWires = privateWidth v.number) eq).mp ⟨rfl,rfl⟩

end DiagonalTallyCellReports.ReportDirectory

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
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation3 (prettyPrint := false) "baseProg" => Boundary.wiredSeedStatePrograms S W position code sites edges ports copies table words
local notation3 (prettyPrint := false) "source" => EnrichedTape.base (Gadget := Gadget) p fit W position leaf rfl
local notation3 (prettyPrint := false) "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "M" => (C).machine
local notation3 (prettyPrint := false) "rows" => (C).privateSiteRows key seeds
local notation3 (prettyPrint := false) "oldPorts" => privatePorts S key
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
local notation3 (prettyPrint := false) "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local notation3 (prettyPrint := false) "net" => EnrichedTape.network (pins := pins) p fit position free count M leaf rfl q
local notation3 (prettyPrint := false) "host" => ((Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2))).symm.toEmbedding.trans
  (enrichedOuterHosts M leaf q).site)
local notation3 (prettyPrint := false) "lastProgs" => (C).machine.terminalPrivatePrograms rows (num ∘ pos) leaf baseProg q
local notation3 (prettyPrint := false) "programs" => enrichedSewnPrograms G₁ axes d order position count M leaf rfl (Flat.portRows T (oldPorts T))
  hp q lastProgs
local notation3 (prettyPrint := false) "slabs" => fun j : Fin ((fan S)^T) × (Fin axes → Deck (d+2)) => W.seedSlab position code sites edges ports j.2
local notation3 (prettyPrint := false) "hidden" => W.bottomChoicesEquiv position edges slabs (fun _ => rfl)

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
local notation3 (prettyPrint := false) "allRows" => calibrated G₀ lit order position W code sites edges ports table words good
local notation3 (prettyPrint := false) "rowBudget" => (allRows).choose_spec q number edge port gap
local notation3 (prettyPrint := false) "demandRows" => RoutingOutputs.NativeDemands.rows net cell edge port deliveries original live gap
local notation3 (prettyPrint := false) "recv" => RoutingOutputs.NativeDemands.receiver net cell edge port deliveries original live gap (allRows).choose
local notation3 (prettyPrint := false) "weight" => fun z : Fin (demandRows).length => (demandRows)[z.val].width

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

/-- The physical allocation's cable rectangle equals the selected program's
sparse old-edge and sewn-edge directory on this history. -/
theorem signedReportArena_cables : (arena).cables = (B).edgeRows := by
  change (boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1)) =
    (boundary S (d+1) T).edges+4*(R+1)*tiles
  rw [←seedPortCount (D:=D) d,Nat.mul_assoc]

/-- The actual physical report address map on each team. -/
noncomputable abbrev signedNativeReportLayouts : Fin (R+1) → ReportLayout := charts

/-- The chosen selector assigns each cell to its selected physical group owner. -/
noncomputable abbrev signedGroupOwner (v : Routed (b:=cube.b) (s:=cube.width) (B).owners)
    (c : Fin cells) : Fin (R+1) :=
  (B).owners v.1 ((packed).label c (BorderVNP.Cube.Physical.chosen cube.b cube.width v.1))

/-- The actual reduced receiving cell of each original serialized bundle. -/
noncomputable abbrev signedReportHome (j : Fin (deliveries).entries) : Fin cells := home j

/-- The original opaque factor packet, with the numeric absolute address of
its sidecar and the relative offset of its birth work in the receiving cell. -/
noncomputable abbrev signedReportBundle (j : Fin (deliveries).entries) : ReportBundle := bundle j

/-- Each actual history of the seed plan fits the report reservation of the chosen
signed task. The canonical private row numbering determines the original tile; its
word offset, birth offset and cell number are those of this history's deployed bank. -/
theorem signedReportBundle_frozen_room {extra exponent dlog Q A B₀ depthIndex : ℕ}
    {scale : EpochScales S (cube.pred+1) extra}
    (sched : JointSchedule.{0} scale (exponent+1) dlog Q A B₀ depthIndex)
    (initial : TeamContraction.ProcessorSlots.StartupArena) (H reserve ceiling outputs field : ℕ)
    (dirs : SignedTaskArena.GeometryDirectories)
    (length : r=stretch sched.ρ (k+1))
    (chart : CoverScale.initialDepth (Cube D) r (k+1)=d+1)
    (history : T=epochs scale.τ (k+1)) (team : R=sched.physical.teamsPred (k+1)) :
    let sa := sched.frozenSignedTask cube (k+1) k s H initial deliveries reserve ceiling outputs field dirs
    (∀ c : Fin cells, supplementWords ((BundleDirectory.sourceRows home c.val).map bundle) ≤ sa.p.report.supplementStride) ∧
    (∀ j, (bundle j).positions.length ≤ sa.p.report.marked) ∧
    (∑ j, (bundle j).useCount) = sa.p.report.uses := by
  let orig := (bundleIdx).trans (Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2)))
  exact sched.frozenReportBundle_room cube (copies:=copies) W position orig code sites edges ports ch gp
    sourceSlot boxStart (fun _ _ => false) initial deliveries H reserve ceiling outputs field dirs length chart
    (by rw [history]; rfl) (count.trans (congrArg (·+1) team)) home

/-- The birth checker and report sidecar share one original row address,
source order, copy count, work range and native finite factor list. -/
noncomputable abbrev signedReportCoreBundles (j : Fin (deliveries).entries) : Packing.BottomReports.Bundle :=
  W.seedCoreBundle position code sites edges ports ((bundleIdx j).2) (sourceSlot j) (boxStart j) copies

/-- Opaque stored one-copy factor body of the original physical packet. -/
noncomputable abbrev signedReportBody (j : Fin (deliveries).entries) : List CellSparse.Factor :=
  W.seedStored position code sites edges ports ch gp (bundleIdx j).2

/-- The complete retained bundle list of a cell, in native original source order. -/
noncomputable abbrev signedCellBundles (c : Fin cells) : List Packing.BottomReports.Bundle :=
  (Packing.BundleDirectory.sourceRows home c.val).map
    (fun j => W.seedCoreBundle position code sites edges ports (bundleIdx j).2 (sourceSlot j) (boxStart j) copies)

/-- Every original physical bundle has a positive copy count and a nonempty
work stride, including a tile with no selected private source wires. -/
theorem signedReportOrigins_positive (hr : 0<r) (j : Fin (deliveries).entries) :
    0 < (bundle j).header.copies ∧ 0 < (bundle j).header.stride := by
  have copiesPos : 0 < copies := Nat.pos_of_ne_zero (fun h => by rw [h,Nat.mul_zero] at count; omega)
  have capPos := seedSiteCapacity_pos (Nat.succ_pos k) hr axes d
  change 0<copies ∧ 0<_ + seedSiteCapacity (k+1) r axes d
  exact ⟨copiesPos,Nat.add_pos_right _ capPos⟩

/-- All named source rows are genuine retained births of the terminal checker,
with the same physical private work base and sparse site number. -/
theorem signedReportRetainedBirths :
    RetainedBirths net (fun v => ((B).cell v).val) (fun v => ((B).programs v).program) (B).siteID original
      (fun j => W.seedCoreBundle position code sites edges ports (bundleIdx j).2 (sourceSlot j) (boxStart j) copies) := by
  let ix := ((bundleIdx).trans (Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2)))).toEmbedding
  apply signedSewn_retainedBirths W position code sites edges ports table C words good seeds key (num ∘ pos)
    G₁ count hp rfl q ix (fun v => ((B).cell v).val) (B).siteID sourceSlot boxStart
  intro j
  exact (FiniteEvaluator.Merged.CellKey.site net (B).cell Fin.valEmbedding (home j) (B).siteID
    (fun v => ((B).programs v).program) ⟨original j,rfl⟩).symm

/-- Every original report body is read at the retained vertex of its
original row-major bundle. Its source slot includes the reserved report gap. -/
noncomputable def signedReportSources : SourceReports arena (B).owners :=
  routedSourceReports arena net (B).cell (B).owners (B).slot (packed).label charts home bundle supply wire

local notation3 (prettyPrint := false) "sources" => plan.signedReportSources p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin

/-- The physical padding condition in the selected report source is the
same pair of endpoint tests that defines a reconstructed routed cube. -/
theorem signedReportSources_route :
    {v : Routed (b:=cube.b) (s:=cube.width) (B).owners // (sources).pins v} = (B).Route cube.width := rfl

/-- On a raw routed choice the report-source admission is exactly the
native pair of endpoint padding tests, before a report or cell bank is fixed. -/
theorem signedReportSources_pins (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) :
    (sources).pins v ↔ RoutedPins net (B).cell (B).owners (B).slot v := Iff.rfl

/-- Actual globally numbered signed report rows at the chosen selector. -/
noncomputable def signedReceivedRows (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) :
    ReceivedRows charts (B).cells :=
  routedReceivedRows arena (B).owners (packed).label charts home bundle supply wire v

local notation3 (prettyPrint := false) "received" => plan.signedReceivedRows p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin

/-- The reports sampled from the selected routed source index exactly
those same true cells, including empty cells and empty choices. -/
def signedReportAssignments (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) :
    (sources).actual v ≃ ((u : Fin (R+1)) → ReportAssignments ((received v).cells u)) := Equiv.refl _

/-- The global numerical row on every issued team-local cell, including
cells with no opaque originals. -/
theorem signedReceivedRows_number (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (u : Fin (R+1))
    (i : Fin ((received v).cells u).length) :
    (((received v).cells u).get i).number = ((received v).order ⟨u,i⟩).val := (received v).number u i

/-- The joined team's two source widths are the actual supplied lanes and
the actual private wire and program sizes at its retained global cell. -/
theorem signedReceivedRows_widths (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (u : Fin (R+1))
    (i : Fin ((received v).cells u).length) :
    let c := ((received v).order ⟨u,i⟩).val
    let row := ((received v).cells u).get i
    row.supplied = supply c ∧ row.privateWires = wire c := by
  intro c row
  have sz := sourceCells_widths (charts u) home bundle u.val (routedOwnerWord arena (B).owners (packed).label v)
    (fun c => (arena).cellBank+c*(arena).cellStride) supply wire (fun _ _ _ => false) i
  have eq : row.number = c := (received v).number u i
  exact ⟨sz.1.trans (congrArg supply eq),sz.2.trans (congrArg wire eq)⟩

/-- A cell's opaque sources occur in increasing original bundle ordinal. -/
theorem signedReceivedRows_bundles (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (u : Fin (R+1))
    (i : Fin ((received v).cells u).length) :
    (((received v).cells u).get i).bundles =
      (Packing.BundleDirectory.sourceRows home ((received v).order ⟨u,i⟩).val).map bundle := by
  rw [←(received v).number u i]
  exact sourceCells_bundles (charts u) home bundle u.val (routedOwnerWord arena (B).owners (packed).label v)
    (fun c => (arena).cellBank+c*(arena).cellStride) supply wire (fun _ _ _ => false) i

/-- The selected report source and the retained private checker count the
same marked-use digits on every team-local cell. -/
theorem signedReceivedRows_useCount (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (u : Fin (R+1))
    (i : Fin ((received v).cells u).length) :
    ((((received v).cells u).get i).bundles.map ReportBundle.useCount).sum =
      (((Packing.BundleDirectory.sourceRows home ((received v).order ⟨u,i⟩).val).map
        (fun j => W.seedCoreBundle position code sites edges ports (bundleIdx j).2 (sourceSlot j) (boxStart j) copies)).map
          Packing.BottomReports.Bundle.useBits).sum := by
  rw [plan.signedReceivedRows_bundles p fit W position code sites edges ports table words good seeds free count pos
    num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v u i]
  simp only [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  exact W.seedUseBundle_useBits position code sites edges ports ch gp (bundleIdx j).2 (sourceSlot j)
    (boxStart j) copies (fun _ => false)

/-- Ownership of each returned local cell in the numbered global directory. -/
theorem signedReceivedRows_owner (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (u : Fin (R+1))
    (i : Fin ((received v).cells u).length) :
    (B).owners v.1 ((packed).label ((received v).order ⟨u,i⟩) (BorderVNP.Cube.Physical.chosen cube.b cube.width v.1)) = u :=
  receivedSourceRows_owner _ _ _ _ _ _ _ _ _ _ u i

/-- Readback of each original's public origin in exactly the order of the
physical description pairs. -/
theorem signedReportSources_original (j : Fin (deliveries).entries) :
    original j = (enrichedOuterHosts M leaf q).site (bundleIdx j) := rfl

/-- Common reference bank of this attained signed history, in the same
cell and native port order as its report and packet sources. -/
noncomputable def signedReportReferenceBank :=
  RoutingOutputs.NativeDemands.referenceBank net cell edge port deliveries original live gap (fun _ => rfl)

/-- The original private row is in its actual report cell, and the report
reads its opaque body from that cell's bank at the reference displacement. -/
theorem signedReportBundle_referenceSlot (j : Fin (deliveries).entries) :
    let row := (deliveries).keyPlacement
      (RoutingOutputs.NativeDemands.privatePair net cell edge port deliveries original live gap)
      (RoutingOutputs.NativeDemands.livePair net cell edge port deliveries original live gap) (.inl j)
    row.1=(home j).val ∧
      (bundle j).header.siteSlot=(arena).cellBank+row.1*(arena).cellStride+row.2 := by
  intro row
  have placed := RoutingOutputs.NativeDemands.keyPair net cell edge port deliveries original live gap (.inl j)
  have own : row.1=(home j).val := congrArg Prod.fst placed
  have disp : row.2=(RoutingOutputs.NativeDemands.destination net cell edge port deliveries original live gap (.inl j)).2 :=
    congrArg Prod.snd placed
  exact ⟨own,congrArg₂ (fun c z => (arena).cellBank+c*(arena).cellStride+z) own.symm disp.symm⟩

/-- On an actual native placement the absolute opaque pointer, local work base and
four geometry fields are precisely those of the selected signed report source. -/
theorem signedReportBundle_geometryHeader {levels ownerWidth word machineWord : ℕ} {σ : Type} [Fintype σ]
    (fields : Packing.CellAddressCircuit.Fields (B).siteRows (B).edgeRows (B).portRows cells levels ownerWidth word σ)
    (x : σ → Bool) (u : Fin (R+1)) (before placed after : ℕ → ℕ)
    (physical : Packing.CellAddressPhysical.Represents net cell charges (B).siteID edge port fields x)
    (ids : ∀ c, (fields.cells c).val=c.val)
    (room : ∀ c, guessedSize net cell c+siteSize net cell c charges+suppliedSize net cell c<2^word)
    (route : RoutingOutputs.Image fields ((B).siteID ∘ original) (port ∘ live ∘ finProdFinEquiv.symm) x (origin u) before)
    (placedRows : (RoutingOutputs.privateLayout (frame u) (origin u) (B).edgeRows cells (deliveries).entries desc gap).Image
      before (deliveries).entries placed)
    (placementRoom : (RoutingOutputs.privateLayout (frame u) (origin u) (B).edgeRows cells (deliveries).entries desc gap).Fits
      machineWord before)
    (kept : ∀ j : Fin (deliveries).entries, let raw := (RoutingOutputs.bases (origin u) (B).edgeRows cells (deliveries).entries).privatePairs
      after (raw+2*j.val)=placed (raw+2*j.val) ∧ after (raw+2*j.val+1)=placed (raw+2*j.val+1))
    (hostWord : ∀ c : Fin cells, after ((arena).hostDirectory+2*c.val+1)=(arena).cellBank+c.val*(arena).cellStride)
    (j : Fin (deliveries).entries) :
    let sh := W.frozenBundleShapes position ((fan S)^T) copies j
    let l := RoutingOutputs.privateLayout (frame u) (origin u) (B).edgeRows cells (deliveries).entries desc gap
    geometryHeader (Retains.id net) (B).siteID fields (x:=x) l after (arena).hostDirectory original j
      sh.copies sh.fine sh.incoming sh.cap = (bundle j).header := by
  exact RoutingOutputs.NativeDemands.placed_bundle_header net cell charges (B).siteID edge port deliveries original live gap
    fields x physical ids room (frame u) (origin u) (arena).hostDirectory (arena).cellBank (arena).cellStride machineWord
    before placed after (W.frozenBundleShapes position ((fan S)^T) copies) (fun _ => rfl)
    route placedRows placementRoom kept hostWord j

/-- The opaque factor body and the sidecar positions read by the report
routine are exactly the ones in this original witness's transmitted description. -/
theorem signedReportBundle_sourcePayload (j : Fin (deliveries).entries) :
    (bundle j).factors=W.seedStored position code sites edges ports ch gp (order (finProdFinEquiv.symm j).2) ∧
    (bundle j).positions=W.seedPositions position code sites edges ports (order (finProdFinEquiv.symm j).2) := ⟨rfl,rfl⟩

/-- The declared minimum and cube capacity tested on this history's true
native receivers and original field widths, including zero-width entries. -/
def signedBroadcastAllowed (raw : RawBroadcast arena) : Prop :=
  broadcastAllowed R (TeamScales.exterior ξ r (k+1)) (packed).blocks cube.b cube.copies cube.h
    (packed).label recv weight raw

/-- Every routed assignment reconstructed on the selected signed directory
broadcasts an admissible header on the actual profile's calibrated row list. -/
theorem signedBroadcastAllowed_honest (admitted : plan.AdmitsSignedPackets cube α ξ count calibrated)
    (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) :
    broadcastAllowed R (TeamScales.exterior ξ r (k+1)) (packed).blocks cube.b cube.copies cube.h
      (packed).label recv weight (routeBroadcast arena (B).owners v).val := by
  exact admitted G₀ lit order position W code sites edges ports table words good hd hp q number gap v.1

/-- Width of the routing-table census installed by the signed owner scanner.
The data part is the native private and live demand list on this history.
Every unordered pair of distinct labels contributes one further slot. -/
noncomputable def signedNativeReportEntries : ℕ :=
  (demandRows).length+(BorderVNP.Cube.alphabet α (k+1)).choose 2

local notation3 (prettyPrint := false) "teamReportProposals" =>
  (v : (B).Route cube.width) × ((u : Fin (R+1)) → ReportAssignments ((received v.val).cells u))

/-- Reading the pinned route and the report from the chosen history gives the
original selection together with its actual ordered reports at every team. -/
noncomputable def signedPinnedReportProposals : (sources).Proposals ≃ teamReportProposals := by
  dsimp only [signedReportSources,signedReceivedRows,CoreDirectory.Route]
  exact routedReportProposals arena net (B).cell (B).owners (B).slot (packed).label charts home bundle supply wire

local notation3 (prettyPrint := false) "reportProposals" => plan.signedPinnedReportProposals p fit W position code sites edges ports
  table words good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin

/-- The inverse at a receiving team preserves the entire layout, cell list
and report assignment on that history. -/
theorem signedPinnedReportProposals_key (z : teamReportProposals) (u : Fin (R+1)) :
    let before := (reportProposals).symm z
    (⟨_,_,before.2 u⟩ : (l : ReportLayout) × (cs : List (ReportCell l)) × ReportAssignments cs) =
      ⟨_,_,z.2 u⟩ := by
  dsimp only [signedPinnedReportProposals]
  exact routedReportProposals_key arena net (B).cell (B).owners (B).slot (packed).label charts home bundle supply wire z u

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedReportMarkRoom
section
/-! # Physical word and shift bounds for the marked slots of selected signed reports -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar TeamScales
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p)

/-- Decoding a marked position identifies its original grammar label and a bit of
a bounded exponent. In particular the decoded place is a valid machine shift. -/
theorem sidecarPositions_markRoom (c : Fin q → Deck (depth+2)) (next : ℕ) {w : ℕ}
    (labels : ∀ a, code a < 2^w) (hr : 1 ≤ r) (width : logWidth r n ≤ w) :
    ∀ x ∈ W.sidecarPositions position code siteID edgeID portID c next, x.parameter < 2^w ∧ x.place < w := by
  intro x mem
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
  let a := W.sidecarEquiv position code siteID edgeID portID c next i
  have fields := W.sidecarEquiv_fields position code siteID edgeID portID c next i
  have bits : Nat.clog 2 (r*(2*d.val+1)+1) ≤ logWidth r n := by
    rw [Shortening.PublicCapacity.public_logWidth]
    apply Nat.clog_mono_right
    have h : 2*d.val+2 ≤ 2*n := by have := d.isLt; omega
    nlinarith [Nat.mul_le_mul_left r h]
  exact ⟨fields.1.trans_lt (labels a.val.1),fields.2.1.trans_lt (a.val.2.isLt.trans_le (bits.trans width))⟩

end Packing.DeckGrid.WiredWitness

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
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)

variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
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
variable (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (arenaBase profileBits : ℕ) (frame origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "code" => (ParseTable.numberedLabelEquiv ord k s).toEmbedding.trans Fin.valEmbedding
local notation3 (prettyPrint := false) "B" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters.privateGap
local notation3 (prettyPrint := false) "rc" => plan.signedReceivedRows p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin

/-- Every mark of every cell received by a selected team fits the physical word.
The parameter and shift bounds are uniform over all routes and all teams. -/
theorem signedReceivedRows_markRoom {w : ℕ} (labels : Branch.pairedTableParameters (k+1) s ≤ 2^w)
    (hr : 1 ≤ r) (width : logWidth r (k+1) ≤ w)
    (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (u : Fin (R+1)) :
    ∀ c ∈ (rc v).cells u, ∀ b ∈ c.bundles, ∀ x ∈ b.positions, x.parameter < 2^w ∧ x.place < w := by
  intro c hc b hb x hx
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hc
  rw [plan.signedReceivedRows_bundles p fit W position code sites edges ports table words
    good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v u i] at hb
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
  exact W.sidecarPositions_markRoom position code sites edges ports _ _
    (fun a => (ParseTable.numberedLabelEquiv ord k s a).isLt.trans_le labels) hr width x hx

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

namespace Diagonal

open Filter Crossing Branch TeamScales PackedHistoryCircuit.Normalized

universe u
variable {F : Type*} [Field F] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {a extra E d Q A B j : ℕ} {s : EpochScales S a extra}

/-- The selected marked reports all fit the word on this same large-length
range, before choosing any of their potential routed cells. -/
theorem JointSchedule.eventually_markRoom (b : JointSchedule.{u} s (E+1) d Q A B j) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let w := b.physical.word n
      pairedTableParameters n (stretch b.σ n) ≤ 2^w ∧ 1 ≤ r ∧ logWidth r n ≤ w :=
  b.eventually_gridMarkWidths

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedReportIntervals
section
/-! # Physical descriptor intervals and complete word bounds of the frozen source -/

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

open DiagonalTallyCellReports ReportDirectory
open BorderVNP.Cube.Physical.NativeAssignments
open CellMacro.Generator

/-- The selected task's typed original descriptor interval and the private-word
bound for every one of this team's true report candidates. The available bank
capacity can be supplied in the owner-quantified form of the joint calibration. -/
theorem signedReportIntervals (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (u : Fin (R+1))
    {J : Type} [Fintype J] (ix : J ↪ (net).Site) (boxes : J → Packing.BottomReports.Bundle) (ids : Fin cells → List J)
    (owner : Fin (B).siteRows → ℕ) {privateMax exteriorMax z high boundTable boundRows digits w : ℕ}
    (bound : ReceivedBounds (received v) net (B).cell (B).siteID owner (B).programs ix boxes ids
       privateMax exteriorMax z high boundTable boundRows digits)
    (hr : 1≤r) (hm : privateMax ≤ TeamScales.width (k+1) (1/5)) (he : exteriorMax ≤ TeamScales.width (k+1) (1/4))
    (word : 60*logWidth r (k+1) ≤ w) (reportGap : parameters.privateGap=(k+1)^2)
    (capacity : ℕ) (supplyLimit : ∀ c : Fin cells,suppliedSize net (B).cell c≤capacity)
    (storage : ∀ (f : Fin (deliveries).entries → Fin cells) (c : Fin cells) (g x : ℕ), g≤(k+1)^2 → x≤capacity →
      x+g+(∑ j, if f j=c then (deliveries).description else 0)≤3*(r*(k+1))^2+1) :
    SiteIntervals ((received v).cells u) (deliveries).description (arena).cellStride ∧
      ∀ c∈(received v).cells u, c.privateWires+c.supplied+c.tailWidth<2^w := by
  let rr := received v
  have wordAt (i : Fin (rr.cells u).length) :
      ((rr.cells u).get i).tailWidth ≤ parameters.privateGap ∧
      ((rr.cells u).get i).privateWires+((rr.cells u).get i).supplied+((rr.cells u).get i).tailWidth<2^w := by
    have sizes := plan.signedReceivedRows_widths p fit W position code sites edges ports table words good seeds free
      count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v u i
    rw [reportGap]
    exact bound.reportGap_word rr net (B).cell (B).siteID owner (B).programs ix boxes ids u i (Nat.succ_pos _) hr
      hm he word sizes.1 sizes.2
  have tail (c : ReportCell (charts u)) (h : c∈rr.cells u) : c.tailWidth≤parameters.privateGap := by
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
    exact (wordAt i).1
  constructor
  · apply source_description_intervals net (B).cell edge port deliveries original live parameters.privateGap (arena).cellBank
      (arena).cellStride (charts u) bundle (fun v => ((B).programs v).program) u.val
      (routedOwnerWord arena (B).owners (packed).label v) wire (fun _ _ _ => false) (fun _ => rfl) _ tail
    intro c
    have room := storage (fun _ => c) c parameters.privateGap (suppliedSize net (B).cell c) reportGap.le (supplyLimit c)
    change suppliedSize net (B).cell c+parameters.privateGap+(deliveries).entries*(deliveries).description ≤ 3*(r*(k+1))^2+1
    refine le_trans (Nat.add_le_add_left ?_ _) room
    apply le_of_eq
    calc
      _ = ∑ _j : Fin (deliveries).entries, (deliveries).description := by simp
      _ = _ := Finset.sum_congr rfl (fun _ _ => (ite_eq_left rfl).symm)
  · intro c hc
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hc
    exact (wordAt i).2

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateReturnedScan
section
/-! # The typed candidate on the actual returned directory scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP BurstRAM Crossing Packing RoutingISA RoutingISA.Transmission TeamContraction
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Tally LabelIndex PackedHistoryCircuit LocalRow

variable {w R dim X : ℕ} {Port I : Type*} [Fintype I] {bits : Port → ℕ}
    {ar : CubeArena.Layout} {dir : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {code : Code} {regs : Bank w} {ram : Memory w} {saved ret : Returns code pub mac regs ram}
    {pinRegs : Bank w} {pinMem : Memory w} {used frame base : ℕ}
    {host : I → Fin ar.cells} {key : I ↪ ℕ} {widths : I → ℕ} {old : Fin 81 → Word w}
    {fresh gates outputs field off ell ctl : ℕ} {profile : List Bool} {claims : List (List Bool)} {pad : ℕ}
    {word : Broadcast ar.n ar.header.d ar.header.cap} {N : Network dim Port bits}
    {cell : N.Site → Fin ar.cells} {recv : Fin (dir.directory pp lp).length → Fin ar.cells}
    {size : Fin (dir.directory pp lp).length → ℕ} {label : Fin ar.cells → Label (ar.n+1) ar.header.d}
    {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)} {owner : ℕ → Fin (R+1)}

/-- On an admitted broadcast the saved directory scan yields a native candidate
whose registers, RAM, and charge are those of the supplied geometry return. -/
theorem CandidateSite.of_returned_writer_scan
    (source : Diagonal.ReturnedWriterScan ar dir (dir.directory pp lp) pp lp fields f guess pub mac saved ret
      pinRegs pinMem used frame base host key widths old fresh gates outputs field off ell ctl profile claims pad
      word X N cell recv size label decl group owner)
    (origin : (pub 0).val=frame) (space : f.Fits w (pub 0).val) (valid : declarationInRange word)
    (allowed : broadcastAllowed R X ar.header.blocks ar.b ar.K ar.h label recv size word) :
    ∃ site : CandidateSite (X:=X) ar dir pp lp word owner decl group frame base pins fields f guess pub mac pinRegs pinMem
        host key widths N cell recv size,
      site.OnReturn old fresh gates outputs field off ell ctl profile claims pad ret.val.2.1 ret.val.2.2 used (traceCost ret.val.1) := by
  obtain ⟨rfl,checked⟩ := source
  exact CandidateSite.of_checked_scan old fresh gates outputs field off ell ctl profile claims pad _ _ used _
    origin space valid allowed checked

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateReturnedFields
section
/-! # The returned directory candidate on its installed processor fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP BurstRAM Crossing Packing RoutingISA RoutingISA.Transmission TeamContraction
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Tally LabelIndex PackedHistoryCircuit LocalRow

variable {w R dim X : ℕ} {Port I : Type*} [Fintype I] {bits : Port → ℕ}
    {ar : CubeArena.Layout} {dir : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {code : Code} {regs : Bank w} {ram : Memory w} {saved ret : Returns code pub mac regs ram}
    {pinRegs : Bank w} {pinMem : Memory w} {used frame base : ℕ}
    {host : I → Fin ar.cells} {key : I ↪ ℕ} {widths : I → ℕ} {old : Fin 81 → Word w}
    {fresh gates outputs field off ell ctl : ℕ} {profile : List Bool} {claims : List (List Bool)} {pad : ℕ}
    {word : Broadcast ar.n ar.header.d ar.header.cap} {N : Network dim Port bits}
    {cell : N.Site → Fin ar.cells} {recv : Fin (dir.directory pp lp).length → Fin ar.cells}
    {size : Fin (dir.directory pp lp).length → ℕ} {label : Fin ar.cells → Label (ar.n+1) ar.header.d}
    {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)} {owner : ℕ → Fin (R+1)}

/-- On an admitted word the selected scan gives a candidate for the actual
installed fields. Its register bank, RAM, charge and chronological evidence
all come from the supplied return. -/
theorem CandidateSite.of_returned_scan_fields
    (source : Diagonal.ReturnedWriterScan ar dir (dir.directory pp lp) pp lp fields f guess pub mac saved ret
      pinRegs pinMem used frame base host key widths old fresh gates outputs field off ell ctl profile claims pad
      word X N cell recv size label decl group owner)
    (origin : (pub 0).val=frame) (space : f.Fits w (pub 0).val) (valid : declarationInRange word)
    (allowed : broadcastAllowed R X ar.header.blocks ar.b ar.K ar.h label recv size word)
    {actualPins : Pins.Layout} (actualFields : Pins.ProcessorFields actualPins)
    (shape : pins=actualPins) (same : HEq fields actualFields)
    (traceFacts : Returns code pub mac regs ram → Prop) (evidence : traceFacts ret) :
    ∃ (r : Returns code pub mac regs ram) (site : CandidateSite (X:=X) ar dir pp lp word owner decl group
        frame base actualPins actualFields f guess pub mac pinRegs pinMem host key widths N cell recv size),
      site.OnReturn old fresh gates outputs field off ell ctl profile claims pad
        r.val.2.1 r.val.2.2 used (traceCost r.val.1) ∧ traceFacts r := by
  obtain ⟨site, observed⟩ := CandidateSite.of_returned_writer_scan source origin space valid allowed
  exact CandidateSite.reindex_fields_return (preRegs:=fun r : Returns code pub mac regs ram => r.val.2.1)
    (preMem:=fun r => r.val.2.2) (charged:=fun r => traceCost r.val.1) (physical:=traceFacts)
    actualFields shape same ⟨ret,site,observed,evidence⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateReturnedScanTerm
section
/-! # Applying the native candidate criteria to a physically returned scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Lean Meta Elab Term

/-- Supply the parameters of the existing admission theorem from the named
return proposition. Its two row functions also determine its row type. -/
private def returnedScanApplication (operation : Name) (proof : Syntax) : TermElabM Expr := do
  let proof ← elabTerm proof none
  let head := ``Diagonal.ReturnedWriterScan
  let some app ← whnfUntil (← inferType proof) head | throwError "expected the native returned writer scan"
  let args := app.getAppArgs
  let src ← getConstInfo head
  forallTelescope src.type fun binders _ => do
    let mut values : NameMap Expr := {}
    let mut inventory := none
    for binder in binders, arg in args do
      let decl ← binder.fvarId!.getDecl
      values := values.insert decl.userName arg
      if decl.binderInfo.isInstImplicit then inventory := some arg
    let some inventoryInstance := inventory | throwError "expected the scan's inventory instance"
    let info ← getConstInfo operation
    let fn := Lean.mkConst operation app.getAppFn.constLevels!
    forallTelescope info.type fun params _ => do
      let mut parameters := #[]
      for param in params do
        let decl ← param.fvarId!.getDecl
        if decl.userName == `source then return mkApp (mkAppN fn parameters) proof
        if decl.binderInfo.isInstImplicit then
          parameters := parameters.push inventoryInstance
        else
          let name := if decl.userName == `X then `exterior else decl.userName
          let some value := values.find? name | throwError "missing returned scan parameter {name}"
          parameters := parameters.push value
      throwError "expected the source argument of the scan admission theorem"

/-- The proved native admission function, specialized to the parameters of
this scan and applied to the scan itself. -/
elab "returnedScanAdmission%" proof:term:max : term =>
  returnedScanApplication ``CandidateSite.of_returned_writer_scan proof

/-- The proved admission and field-reindexing function, specialized to the
parameters of this returned scan. -/
elab "returnedScanFields%" proof:term:max : term =>
  returnedScanApplication ``CandidateSite.of_returned_scan_fields proof

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedDecodedPath
section
/-! # The canonical assigned term and native row of the selected signed core -/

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
set_option Elab.async false
set_option maxHeartbeats 2400000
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
local notation3 (prettyPrint := false) "Y" => chart.gadgets ∘ Sum.inl
local notation3 (prettyPrint := false) "Hist" => (packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).Index
variable (hp : (fieldSewParams (SewnTape.wiring p fit free ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d).Valid)
    (α ξ : ℝ) (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells) (gap : ℕ)

attribute [local instance] selectedBatchFinite

local notation3 (prettyPrint := false) "packets" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap
local notation3 (prettyPrint := false) "banks" => canonicalBank (G := G₁) hp.block (GridHosts.gridRoom G₁ Fintype.card_pos)
local notation3 (prettyPrint := false) "tags" => EnrichedTape.tags (Gadget := scalarIDs) p fit W position free count M leaf rfl
  Y chart.preserves_paid Sum.inl hp.block
local notation3 (prettyPrint := false) "dir" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count Sum.inl num hp
local notation3 (prettyPrint := false) "rawWidth" => Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool
local notation3 (prettyPrint := false) "put" => (Sum.inr : TableEntry cube.pred cube.b cube.h cube.copies cube.width → scalarIDs)

local notation3 (prettyPrint := false) "Term" => selectedSignedTerms plan cube φ ord chart p fit W position sites edges ports table
  words good free count hp α ξ calibrated lit hd number gap

local notation3 (prettyPrint := false) "decode" => selectedSignedDecode plan cube φ ord chart p fit W position sites edges ports table
  words good seeds free count hp α ξ calibrated lit hd number gap

/-- Retain the public history and decode precisely its guarded original
witness and routed cube term on the canonical substitution bank. -/
noncomputable def signedDecodedPath (raw : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) (q : Hist) :
    let B := dir q cube α ξ calibrated lit hd number gap
    {v : B.Route cube.width × B.Bank // B.Guard (banks raw) v} → Σ h : Hist, Term raw h :=
  fun v => ⟨q,decode raw q v⟩

/-- Native per-receiver counts of one canonical signed term. These include
every binary parameter position and each numbered paid or cube scalar. -/
noncomputable def signedTermCounts (raw : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool)
    (path : Σ h : Hist, Term raw h) : Fin (R+1) → Fin (pairedTableParameters (k+1) s + Fintype.card (scalarIDs)) → ℕ :=
  EnrichedTape.nativeRow (Gadget := scalarIDs) p fit W position free count M leaf rfl Y chart.preserves_paid
    Sum.inl hp.block packets put banks ord (Fintype.equivFin (scalarIDs)) raw path

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedTermTotals
section
/-! # Original polynomial columns of the canonical frozen term -/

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
set_option Elab.async false
set_option maxHeartbeats 2400000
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
local notation3 (prettyPrint := false) "Y" => chart.gadgets ∘ Sum.inl
local notation3 (prettyPrint := false) "Hist" => (packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).Index
variable (hp : (fieldSewParams (SewnTape.wiring p fit free ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d).Valid)
    (α ξ : ℝ) (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells) (gap : ℕ)

attribute [local instance] selectedBatchFinite

local notation3 (prettyPrint := false) "packets" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap
local notation3 (prettyPrint := false) "banks" => canonicalBank (G := G₁) hp.block (GridHosts.gridRoom G₁ Fintype.card_pos)
local notation3 (prettyPrint := false) "tags" => EnrichedTape.tags (Gadget := scalarIDs) p fit W position free count M leaf rfl
  Y chart.preserves_paid Sum.inl hp.block
local notation3 (prettyPrint := false) "dir" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count Sum.inl num hp
local notation3 (prettyPrint := false) "rawWidth" => Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool
local notation3 (prettyPrint := false) "put" => (Sum.inr : TableEntry cube.pred cube.b cube.h cube.copies cube.width → scalarIDs)

local notation3 (prettyPrint := false) "Term" => selectedSignedTerms plan cube φ ord chart p fit W position sites edges ports table
  words good free count hp α ξ calibrated lit hd number gap

local notation3 (prettyPrint := false) "nativeAssigned" => selectedSignedAssigned plan cube φ ord chart p fit W position
  sites edges ports table words good free count hp α ξ calibrated lit hd number gap

/-- The original numbered polynomial exponent at one scalar or parameter
column, summed in original batch order. -/
noncomputable def signedTermTotals (raw : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool)
    (path : Σ h : Hist, Term raw h) :
    Fin (pairedTableParameters (k+1) s + Fintype.card (scalarIDs)) → ℕ :=
  let t : Tally (Fin (R+1)) (Fin (pairedTableParameters (k+1) s)) scalarIDs (Nat.clog 2 (r*(2*k+1)+1)) := nativeAssigned raw path
  let t' := Tally.numberScalars t (Fintype.equivFin (scalarIDs))
  fun c => ∑ u : Fin (R+1),DiagonalTallyRAM.tallyRow (R:=R+1) (h:=pairedTableParameters (k+1) s)
    (u:=Fintype.card (scalarIDs)) (b:=Nat.clog 2 (r*(2*k+1)+1)) t' u c

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end
