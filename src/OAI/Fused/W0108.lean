-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0087
import OAI.Fused.B0321x1
import OAI.Fused.W0043
import OAI.Fused.W0081
import OAI.Fused.W0049
import OAI.Fused.W0078
import OAI.Fused.W0071
import OAI.Fused.B0365
import OAI.Computability.BorderVNP.PackedCompleteRouteSubdivision
import OAI.Computability.BorderVNP.PackedCompleteInnerHistory
import OAI.Fused.B0107x0
import OAI.Fused.W0086
import OAI.Computability.BorderVNP.DiagonalExternalSewFields
import OAI.Fused.B0377x1a
import OAI.Fused.W0085
import OAI.Fused.W0052a
import OAI.Computability.BorderVNP.PackedInheritedHookQuery
import OAI.Computability.BorderVNP.PackedInheritedHookCode
import OAI.Computability.BorderVNP.PackedFrozenRowCapacity
import OAI.Fused.B0315x3
import OAI.Fused.W0009
import OAI.Computability.BorderVNP.PackedSewnPhysicalOperands
import OAI.Fused.B0194x2

-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalFundedInputTerm
section
/-! # The implicit indices of the original funded reader -/

namespace OAI
namespace Computability
namespace BorderVNP

open Lean Meta Elab Term

namespace Diagonal.FundedNativeInputs

/-- The original declaration gives each operand a name, including parameters
which are implicit in the application at the paper's calendar. -/
private def operandFields (routine : Name) (termType : Expr) : MetaM (NameMap Expr × Option Expr) := do
  let some applied ← whnfUntil termType routine
    | throwError "expected a {routine} in the original funded source"
  forallTelescope (← inferType applied.getAppFn) fun binders _ => do
    let mut fields : NameMap Expr := {}
    let mut inst := none
    for binder in binders, a in applied.getAppArgs do
      let decl ← binder.fvarId!.getDecl
      if decl.binderInfo.isInstImplicit then inst := some a
      else fields := fields.insert decl.userName a
    return (fields,inst)

private def findField (fields : NameMap Expr) (key : Name) : MetaM Expr := do
  let some val := fields.find? key | throwError "missing original operand {key}"
  return val

private def copy (data field : NameMap Expr) (pairs : List (Name × Name)) : MetaM (NameMap Expr) := do
  let mut found := data
  for (dst, src) in pairs do found := found.insert dst (← findField field src)
  return found

private def beforeSum (arg : Expr) (offset : Nat) : MetaM Expr := do
  let args := arg.getAppArgs
  if arg.isAppOf ``HAdd.hAdd || arg.isAppOf ``Nat.add then
    unless ← isDefEq args.back! (mkNatLit offset) do throwError "unexpected schedule offset, expected +{offset}"
    return args[args.size-2]!
  let mut n := arg
  for _ in [:offset] do
    let some next ← whnfUntil n ``Nat.succ | throwError "missing schedule offset +{offset}"
    n := next.getAppArgs[0]!
  return n

private structure Inputs where
  values : NameMap Expr
  networkEnumeration : Expr
  writerEnumeration : Expr

/-- Read the hidden dimensions and recorded memories from these visible
physical arguments. The two distinct finite enumerations belong to the
network image and the writer for the actual returned slots. -/
private def fromEvidence (visible : NameMap Expr) : MetaM Inputs := do
  let typed (key : Name) := do inferType (← findField visible key)
  let (net,_) ← operandFields ``Packing.CellAddressPhysical.Represents (← typed `repNet)
  let (_,some enumNetwork) ← operandFields ``Packing.RoutingOutputs.Image (← typed `routingImage)
    | throwError "missing the enumeration of the original network image"
  let mut found ← copy {} net [(`actualPorts,`n),(`stencilAxes,`d),(`keys,`k),(`inputDigits,`w),(`σ,`σ)]
  let some less ← whnfUntil (← typed `limit) ``LT.lt | throwError "missing reader address inequality"
  let la := less.getAppArgs
  let (reader,_) ← operandFields ``RoutingISA.SignedTaskArena.Layout.endAddress la[la.size-2]!
  found ← copy found reader [(`readerIn,`u),(`readerGuess,`v),(`readerGates,`k)]
  let some eq ← whnfUntil (← typed `image) ``Eq | throwError "missing opened publication equality"
  let (publication,_) ← operandFields ``RoutingISA.CellControlRows.Layout.published eq.getAppArgs[2]!
  found := found.insert `source (← findField publication `mem)
  let rowBits ← forallBoundedTelescope (← typed `rows) (some 1) fun _ body => do
    let (row,_) ← operandFields ``RoutingISA.FragmentRows.SparseCell body
    findField row `data
  found := found.insert `data rowBits
  let (paid,_) ← operandFields ``RoutingISA.SparseExterior.PrivateCallsAt (← typed `scheduled)
  found ← copy found paid [(`cost,`R),(`exponent,`k)]
  found := found.insert `breadth (← beforeSum (← findField paid `B) 10)
  found := found.insert `steps (← beforeSum (← findField paid `j) 1)
  let (owner,_) ← operandFields ``TeamContraction.ObservedOwned (← typed `observed₀)
  found ← copy found owner [(`group₀,`group),(`family₀,`F),(`rowBits₀,`raw)]
  let (writer,some enumWriter) ← operandFields ``RoutingISA.Evaluator.SlottedWriter (← typed `writer)
    | throwError "missing the enumeration of the recorded slotted writer"
  found ← copy found writer [(`I,`I),(`atSite,`cell),(`sourceKey₀,`id),(`widths₀,`width),(`sourcePins,`pins)]
  let (keep,_) ← operandFields ``FiniteEvaluator.CubeAllocation.HostRetention (← typed `keep)
  found := found.insert `before (← findField keep `written)
  return ⟨found,enumNetwork,enumWriter⟩

private partial def fill (fn ty : Expr) (supplied : NameMap Syntax) (cached : NameMap Expr)
    (pos : List Syntax) (hidden : Inputs) (seenWriter : Bool := false)
    (data : Array Expr := #[]) : TermElabM Expr := do
  let .forallE key domain rest bi ← whnf ty | do
    unless pos.isEmpty && supplied.isEmpty do throwError "unused arguments at end of original funded reader"
    synthesizeSyntheticMVarsNoPostponing
    let native ← instantiateMVars (mkAppN fn data)
    if native.hasMVar then throwError "the original funded reader still has unresolved operands"
    return native
  let advance (value : Expr) (named : NameMap Syntax) (positions : List Syntax) :=
    fill fn (rest.instantiate1 value) named cached positions hidden (seenWriter || key == `I)
      (data.push value)
  if let some item := supplied.find? key then
    if let some known := cached.find? key then advance known (supplied.erase key) pos
    else advance (← elabTerm item domain) (supplied.erase key) pos
  else if bi.isInstImplicit then
    advance (if seenWriter then hidden.writerEnumeration else hidden.networkEnumeration) supplied pos
  else if !bi.isExplicit then
    advance (← findField hidden.values key) supplied pos
  else
    let item :: tail := pos | throwError "missing positional input {key} to the original funded reader"
    advance (← elabTerm item domain) supplied tail

/-- Elaborate the stated native funded reader, preserving every source operand.
Its two finite enumerations and other implicit indices are already present in
the typed public geometry, sparse scan, return observation and writer. -/
elab "originalFundedInputs%" call:term:max : term => do
  let mut app := call.raw
  while app.isOfKind ``Lean.Parser.Term.paren do app := app[1]
  unless app.isOfKind ``Lean.Parser.Term.app do throwErrorAt call "expected a funded reader application"
  let head ← elabTerm app[0] none
  let mut named : NameMap Syntax := {}
  let mut positions := #[]
  for item in app[1].getArgs do
    if item.isOfKind ``Lean.Parser.Term.namedArgument then
      let key := item[1].getId.eraseMacroScopes
      if named.contains key then throwErrorAt item "repeated funded reader input {key}"
      named := named.insert key item[3]
    else positions := positions.push item
  let mut visible : NameMap Expr := {}
  for key in [`repNet,`routingImage,`limit,`image,`rows,`scheduled,`observed₀,`writer,`keep] do
    let some item := named.find? key | throwErrorAt call "need the authentic {key} for this funded reader"
    let term ← elabTerm item none
    visible := visible.insert key term
  let hidden ← fromEvidence visible
  fill head (← inferType head) named visible positions.toList hidden

end Diagonal.FundedNativeInputs

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkPrepTransport
section
/-! # Reading installed subdivision work at the compiled epoch's named leaves -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

open Diagonal.ExternalSew Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.Inherited Packing.Inherited.WorkWords Shortening.PublicCapacity
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

private theorem subdivision_at_names {D d j V E np w : ℕ} {P K : Type} {σ : Type*} [Field K] [Fintype σ]
    {bits : P → ℕ} (fin outFin : Fintype P) {L δ : ℝ} {hδ : 0 < δ} {s : Shape}
    (z : PlacedPack D P bits K (Cube D) j) (init : InitialSites z L hδ)
    (p : Pack D P bits K) (r : SiteRoutes p (Cube D) d L) (hl : j = d)
    (hp : init.pack = p) (hr : HEq init.routes r) (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site)
    (dir : Directory z V E) (hv : V = (s.subdivide ⌈L/δ⌉₊).sites) (he : E = (s.subdivide ⌈L/δ⌉₊).edges)
    (hd : HEq dir (RouteRows.initialDirectory p r row dummy hδ))
    (old : @Site.Programs D P fin bits p.layout) (port : P ↪ Fin np)
    (prev : Frame σ (Fin s.sites × Fin w)) (x : σ → Bool)
    (hprev : Covers row.site (fun v => (old v).program.size) prev x) :
    let orig := congrArg Pack.layout hp.symm
    let saved := congrArg (fun q => q.pack.layout) init.realizes.symm
    let raw := RowTrace.sameRows orig row
    let new := raw.siteRoutes init.routes δ
    let prior := @samePrivatePrograms D P fin bits _ _ orig old
    let sub := @Subdivision.subdividePrivatePrograms D _ _ np P outFin bits init.pack.layout
      (init.routes.routes δ) raw.edge new.edge port (changePrivateInstance _ prior)
    let actual := @samePrivatePrograms D P outFin bits _ _ saved sub
    Covers dir.sites (fun v => (actual v).program.work)
      ((subdivision ⌈L/δ⌉₊ prev).select (fun a : Fin V × Fin w => (Fin.cast hv a.1,a.2))) x := by
  obtain rfl : outFin = fin := Subsingleton.elim _ _
  subst d; subst p; subst V; subst E
  obtain rfl := eq_of_heq hr
  rcases init with ⟨p,r,rfl⟩
  obtain rfl := eq_of_heq hd
  have h := @subdivision_covers σ _ s w D np P outFin bits p.layout (r.routes δ) row ⌈L/δ⌉₊ (Rows.route_interior_le r δ)
    port (changePrivateInstance p.layout old) prev x hprev
  constructor
  · intro v
    simp only [Frame.select_eval,Fin.cast_refl,id_eq]
    exact h.live v
  · intro a ha
    simpa only [Frame.select_eval,Fin.cast_refl,id_eq] using h.hole a ha

variable {D m start T t w : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {budget V E cap : ℕ → ℕ}
    {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)

/-- The subdividing work frame sends the prior extent to its actual retained site and zero to
every inserted relay or vacant row in the named leaf consumed by the first histogram. -/
theorem installedWork_covers (rows : A.epoch.F.SiteRows)
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout) (i : Fin (fan S))
    (hv : V 0 = ((shape t).subdivide ⌈S.budget/S.radius⌉₊).sites)
    {σ : Type*} [Fintype σ] (prev : Frame σ (Fin (shape t).sites × Fin w)) (x : σ → Bool)
    (hprev : Covers (c i).val.rows.site (fun v => (old i v).program.size) prev x) :
    Covers (((A.epoch.run c).flat i).val.names.sites)
      (fun v => (A.epoch.installedPrivatePrograms rows c old i v).program.work)
      ((subdivision ⌈S.budget/S.radius⌉₊ prev).select fun a : Fin (V 0) × Fin w => (Fin.cast hv a.1,a.2)) x := by
  let run := (A.returned c).run
  let dir := (run.flat i).val.names
  let raw := RouteRows.initialDirectory (c i).val.pack (routes deep ht c i) (c i).val.rows
    (c i).val.dummy S.radius_pos
  have names : HEq dir raw := by
    dsimp only [dir,run]
    rw [(A.returned c).leaves]
    exact (A.input c).names i
  exact subdivision_at_names (portFintype (P := P) (k := fan S) (b := t))
    (portFintype (P := Port (fan S) P t) (k := S.fanIn) (b := 0)) (run.flat i).val.placed
    (run.initialSites i) (c i).val.pack (routes deep ht c i) (S.start_level (offset S start t))
    (run.originalPack i) (run.originalRoutes i) (c i).val.rows (c i).val.dummy dir hv
    (A.input c).edgeWidth names (old i) (rows.ports 0) prev x hprev

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenTapePreTransport
section
/-! # The complete subdivision tape at the named input of the first inner node

The named directory, the routed leaf, and the inherited private program carry
separate equalities of their physical layout. This transport identifies their
true owner numbers and complete row lists with the raw subdivision writer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

open Diagonal.ExternalSew Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.Inherited Shortening.PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

private theorem tape_at_names {D d j V E np w : ℕ} {P K R B : Type} [Field K]
    {bits : P → ℕ} (fin outFin : Fintype P) {L δ : ℝ} {hδ : 0 < δ} {s : Shape}
    (z : PlacedPack D P bits K (Cube D) j) (init : InitialSites z L hδ)
    (p : Pack D P bits K) (r : SiteRoutes p (Cube D) d L) (hl : j = d)
    (hp : init.pack = p) (hr : HEq init.routes r) (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site)
    (dir : Directory z V E) (hv : V = (s.subdivide ⌈L/δ⌉₊).sites) (he : E = (s.subdivide ⌈L/δ⌉₊).edges)
    (hd : HEq dir (RouteRows.initialDirectory p r row dummy hδ))
    (old : @Site.Programs D P fin bits p.layout) (port : P ↪ Fin np)
    (tape : FrozenTape.Schema R B) (x : FrozenTape.Pins R B w → Bool)
    (rawImage : tape.Image x ((row.siteRoutes r δ).site.trans Fin.valEmbedding)
      (fun v => (@Subdivision.subdividePrivatePrograms D _ _ np P fin bits p.layout
        (r.routes δ) row.edge (row.siteRoutes r δ).edge port old v).program)) :
    let orig := congrArg Pack.layout hp.symm
    let saved := congrArg (fun q => q.pack.layout) init.realizes.symm
    let raw := RowTrace.sameRows orig row
    let new := raw.siteRoutes init.routes δ
    let prior := @samePrivatePrograms D P fin bits _ _ orig old
    let sub := @Subdivision.subdividePrivatePrograms D _ _ np P outFin bits init.pack.layout
      (init.routes.routes δ) raw.edge new.edge port (changePrivateInstance _ prior)
    let actual := @samePrivatePrograms D P outFin bits _ _ saved sub
    tape.Image x (dir.sites.trans Fin.valEmbedding) (fun v => (actual v).program) := by
  obtain rfl : outFin = fin := Subsingleton.elim _ _
  subst d; subst p; subst V; subst E
  obtain rfl := eq_of_heq hr
  rcases init with ⟨p,r,rfl⟩
  obtain rfl := eq_of_heq hd
  exact rawImage

variable {D m start T t w : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {budget V E cap : ℕ → ℕ}
    {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)

/-- The raw child image compiled from its true route is precisely the full private tape of
the named installed child passed to the next node. Both the physical keys and the rows are
transported through the compilation's stored equalities. -/
theorem installedTape_image (rows : A.epoch.F.SiteRows)
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout) (i : Fin (fan S))
    (hv : V 0 = ((shape t).subdivide ⌈S.budget/S.radius⌉₊).sites)
    {R B : Type} (tape : FrozenTape.Schema R B) (x : FrozenTape.Pins R B w → Bool)
    (rawImage : let p := (c i).val.pack
      let r := routes deep ht c i
      let row := (c i).val.rows
      let new := row.siteRoutes r S.radius
      tape.Image x (new.site.trans Fin.valEmbedding)
        (fun v => (Subdivision.subdividePrivatePrograms p.layout (r.routes S.radius) row.edge new.edge
          (rows.ports 0) (old i) v).program)) :
    tape.Image x (((A.epoch.run c).flat i).val.names.sites.trans Fin.valEmbedding)
      (fun v => (A.epoch.installedPrivatePrograms rows c old i v).program) := by
  let run := (A.returned c).run
  let dir := (run.flat i).val.names
  let raw := RouteRows.initialDirectory (c i).val.pack (routes deep ht c i) (c i).val.rows
    (c i).val.dummy S.radius_pos
  have names : HEq dir raw := by
    dsimp only [dir,run]
    rw [(A.returned c).leaves]
    exact (A.input c).names i
  exact tape_at_names (portFintype (P := P) (k := fan S) (b := t))
    (portFintype (P := Port (fan S) P t) (k := S.fanIn) (b := 0)) (run.flat i).val.placed
    (run.initialSites i) (c i).val.pack (routes deep ht c i) (S.start_level (offset S start t))
    (run.originalPack i) (run.originalRoutes i) (c i).val.rows (c i).val.dummy dir hv
    (A.input c).edgeWidth names (old i) (rows.ports 0) tape x rawImage

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCompleteBoundary
section
/-! # The actual crossing widths of every returned compiled boundary -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Adaptive PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}

namespace EnrichedOuter.Boundary

variable {t : ℕ} {shape : ℕ → Shape} {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T}
    {budget V E cap : ℕ → ℕ} {w : ℕ} {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (C : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)

/-- The node's input subdivision, each installed motion, and the selected terminal rounding
turn complete incoming routes into an exact outgoing charge mask on this particular histogram. -/
theorem Compilation.exactCrossings (hc : ∀ i, (c i).val.route.CoversCrossings)
    (q : (C.epoch.choice c).Index) : ((C.epoch.choice c).term q).val.route.ExactCrossings := by
  let run := C.epoch.run c
  have leaf (i : Fin (fan S)) : (run.flat i).val.placed.CoversCrossings := by
    let initial := run.initialSites i
    have pre : (routes deep ht c i).CoversCrossings :=
      SiteRoutes.CoversCrossings.reindex _ (hc i) _
    have charge : initial.routes.CoversCrossings :=
      SiteRoutes.CoversCrossings.of_heq (p := (c i).val.pack) (p' := initial.pack) (routes deep ht c i)
        initial.routes (S.start_level _) (run.originalPack i) (run.originalRoutes i) pre
    rw [show (run.flat i).val.placed = initial.routes.initialPlacedPack S.radius_pos from initial.realizes]
    exact initial.routes.initialPlaced_coversCrossings S.radius_pos charge
  have terminal := C.program.terminal_coversCrossings run.flat leaf q
  have mask : (run.output.out q).routes.flatten.ExactCrossings :=
    fun a => run.active_iff_crossing q terminal a
  let s := (run.output.out q).routes.flatten
  have transport {a z : ℕ} {p : Pack D (Port (fan S) P (t+1)) (width bits (fan S) (t+1)) K}
      (eqn : a = z) (r : SiteRoutes p (Cube D) a S.budget) (mask : r.ExactCrossings) :
      (reindexRoutes eqn r).ExactCrossings := by subst z; exact mask
  exact transport (levels S deep ht).2.1 s mask

end EnrichedOuter.Boundary

namespace SelectedSchedule

open EnrichedOuter

variable {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {w : ℕ}
    (C : Compiled bits deep budget cap w)
    (bottom : Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) 0)

/-- Every attained boundary of the selected named processor marks exactly its genuine
crossing cables when the original seed uses its physical nonlocal mask. -/
theorem Compiled.history_exactCrossings (seed : bottom.val.route.ExactCrossings) (j : ℕ)
    (q : (packHistory bottom C.machine.epoch j).Index) :
    ((packHistory bottom C.machine.epoch j).term q).val.route.ExactCrossings := by
  refine history_induction bottom C.machine.epoch (fun _ z => z.val.route.ExactCrossings) seed ?_ j q
  intro t c hc
  by_cases ht : t<T
  · rw [show C.machine.epoch t c = (C.atLevel t ht).epoch.choice c from dite_eq_left ht]
    exact (C.atLevel t ht).exactCrossings c (fun i a => (hc i a).2)
  · let empty : ProfileSum (Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
        (shape := boundaryShape S start) (w := w) budget) (t+1)) := ⟨Empty,inferInstance,Empty.elim⟩
    rw [show C.machine.epoch t c = empty from dite_eq_right ht]
    exact fun a => Empty.elim a

/-- The measured nonlocal width in the decay theorem counts every crossing of the actual
flattened terminal layout, exactly once per cable and with its full stored width. -/
theorem Compiled.history_intercellWidth (seed : bottom.val.route.ExactCrossings) (j : ℕ)
    (q : (packHistory bottom C.machine.epoch j).Index) :
    let z := ((packHistory bottom C.machine.epoch j).term q).val
    (Diagonal.ExternalSew.intercellWidth (flattenPack j z.pack).layout
      (fun v => reduceMove (depth S start j) (z.route.origin v)) : ℝ) = z.route.nonlocalWidth :=
  ((packHistory bottom C.machine.epoch j).term q).val.route.intercellWidth_eq (C.history_exactCrossings bottom seed j q)

end SelectedSchedule
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedNamedResultPresence
section
/-! # Occupied cable selectors of the actual named successor

A real zero-width cable still appears in the successor directory. Its
public presence bit is independent of every field-width selector.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicRelative Shortening.PublicParallel
open Shortening.StaticRows Shortening.CombiningStep Shortening.PublicEndpoints Packing Inherited CellAddressCircuit
open DirectoryCircuit Diagonal.ExternalSew.FieldExport
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

variable {D m b k np last high w : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e)
local notation3 (prettyPrint := false) "st" => r.program.stage i c
local notation3 (prettyPrint := false) "dir" => r.directory i c q
local notation3 (prettyPrint := false) "child" => fun z : Fin k × path.StatePins last high V E w i.val => (c z.1).val.words z.2
local notation3 (prettyPrint := false) "geom" => (nodes i).eval (Sum.elim child (NamedReceipt.word st (r.fits i c) q)) ∘ Sum.inl

local notation3 (prettyPrint := false) "seedN" => Fintype.card (Shortening.PublicDenseReceipt.Seed (path.pattern i).bins (path.asPath.depth last high (i.val+1)))

private theorem original_range {D s a lev : ℕ} {P K : Type} {bits : P → ℕ}
    (p saved : PlacedPack D P bits K (Cube D) lev) (rows : Directory p s a) (names : Directory saved s a)
    (stored : saved = p.dense rows.cables) (hn : HEq names rows.dense) :
    Set.range names.cables = Set.range rows.cables := by
  subst saved
  cases eq_of_heq hn
  exact densePublicRows_range p.pack.layout rows.cables

/-- The real presence output of the physical serializer distinguishes every
occupied arithmetic row, including live cables of width zero. -/
theorem resultOccupied (se : E (i.val+1) = edgeCapacity e (k*E i.val) seedN) (a : Fin (edgeCapacity e (k*E i.val) seedN)) :
    (geom) (Sum.inl (Fin.cast se.symm a) : path.StatePins last high V E w (i.val+1)) = true ↔ a ∈ Set.range (r.resultCableRows i c q) := by
  let row := Fin.cast se.symm a
  let saved := r.program.advance i c q
  let pin : path.StatePins last high V E w (i.val+1) := Sum.inl row
  have hw : (geom) pin = saved.val.words pin := congrFun (r.geometry_words i c q) pin
  have oldRange := original_range ((st).result e q) saved.val.placed dir saved.val.names
    (r.stored i c q) (r.saved_names i c q)
  change (geom) pin = true ↔ _
  rw [hw,saved.property.reads.present row,oldRange]
  have ids := (r.directorySeed_spec i c q).2
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,Fin.ext ((ids z).symm.trans (congrArg Fin.val hz))⟩
  · rintro ⟨z,rfl⟩
    exact ⟨z,Fin.ext (ids z)⟩

/-- The public occupancy selector in the same common frame names the exact
image of the unsorted successor cables. -/
theorem sharedResultOccupied (se : E (i.val+1) = edgeCapacity e (k*E i.val) seedN) {τ : Type}
    (select : (path.StatePins last high V E w (i.val+1) ⊕ Bool) → τ) (y : τ → Bool) (wires : y ∘ select = (constants _).eval geom)
    (a : Fin (edgeCapacity e (k*E i.val) seedN)) :
    y (select (.inl (Sum.inl (Fin.cast se.symm a) : path.StatePins last high V E w (i.val+1)))) = true ↔ a ∈ Set.range (r.resultCableRows i c q) := by
  let pin : path.StatePins last high V E w (i.val+1) := Sum.inl (Fin.cast se.symm a)
  have val := congrFun wires (Sum.inl pin)
  change y (select (Sum.inl pin)) = true ↔ _
  simp only [Function.comp_apply,constants_eval,Sum.elim_inl] at val
  exact (congrArg (· = true) val).to_iff.trans (r.resultOccupied i c q se a)

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnTileCost
section
/-! # The physical tile-fragment frame fits the sparse public circuit budget -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment.Tile

open CellAddressCircuit Inherited.FrozenTape
open private view_cubic from OAI.Fused.W0085

variable {σ τ γ : Type} [Fintype σ] [Fintype τ] [Fintype γ]
variable {s m p m' p' C C' d d' k k' w slots R W : ℕ}
variable (F : Fields s m p C d k w σ) (B : Fields s m' p' C' d' k' w τ)
    (oldPin : σ → γ) (newPin : τ → γ) (hd : d≤w) (zero : γ)
    (rows : Fin slots → Option (Item p m' p'))

/-- Both true endpoint scans and every reserved probe fit a single linear
row factor times a cubic in the public binary word bound. -/
theorem physicalFrame_cubic (oldCount : 1+count s m p s ≤ R) (newCount : 1+count s m' p' s ≤ R)
    (slotCount : slots≤R) (width : w≤W) (newWidth : d'≤W) (depth : Nat.clog 2 R ≤ W) :
    (physicalFrame F B oldPin newPin hd zero rows).size ≤ 6500*R*(W+1)^3 := by
  have before := view_cubic F oldCount ⟨hd.trans width,width,depth⟩
  have after := view_cubic B newCount ⟨newWidth,width,depth⟩
  have per : (2+4*w)*(16*w+22) ≤ 100*(W+1)^3 := by
    calc _ ≤ (2+4*W)*(16*W+22) := by gcongr
         _ ≤ _ := by nlinarith only [Nat.zero_le W,Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have tail : slots*(2+4*w)*(16*w+22) ≤ 100*R*(W+1)^3 :=
    ((Nat.mul_assoc _ _ _).le.trans (Nat.mul_le_mul slotCount per)).trans_eq (by ring)
  calc _ ≤ _ := physicalFrame_size F B oldPin newPin hd zero rows
       _ ≤ 3200*R*(W+1)^3 + 3200*R*(W+1)^3 + 100*R*(W+1)^3 :=
         Nat.add_le_add (Nat.add_le_add before after) tail
       _ = _ := by ring

/-- The six genuine probes per team and tile already fit in the true final
endpoint-directory capacity. -/
theorem physical_slot_capacity {teams tiles old n : ℕ}
    (newCount : 1+count s (old+4*teams*tiles) n s ≤ R) : 6*teams*tiles ≤ R := by
  unfold count at newCount
  rw [Nat.mul_assoc 4] at newCount
  rw [Nat.mul_assoc 6]
  omega

end Packing.SewnField.Fragment.Tile

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenFreshCost
section
/-! # Gate bound of all fresh frozen sections of one physical combining node -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Node

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals CellAddressCircuit
open InheritedProfile BankJoint VPVNP.VerifierNetwork PackedDeckScore
open private view_cubic from OAI.Fused.W0085
open private padded from OAI.Fused.B0370x0
open scoped Classical

variable {D m s old np n C C' d d' k k' w W : ℕ} [NeZero D] {K : Type*} [Field K]
  (e : PaidIdentity K D m) (first : Fin D × Bool) (hm : 0 < m)
  {A : Type} [Fintype A] (seed : A ↪ Fin n)
  {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] (carried : Frame σ (Pins R B d'))
  (F : Fields s old np C d k w σ) (newF : Fields (siteCapacity e s n) (edgeCapacity e old n) np C' d' k' w σ)
  (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w)) (counts : Frame σ (A × Option (Fin e.count) × Fin w))
  (work extent : Fin s → Fin w → σ) (occupied : Fin old → σ) (ports : Fin np → Bool)
  (successor : Fin (edgeCapacity e old n) → σ)

local notation3 "V" => siteCapacity e s n
local notation3 "E" => edgeCapacity e old n
local notation3 "hooks" => InheritedHook.Row old D
local notation3 "targets" => A × (Fin D × Bool)
local notation3 "ops" => adjustNodes e + BankCircuit.headerNodes D e.count m + PaidBox.nodeBound e + nodes e first

omit [NeZero D] in
/-- The fixed coefficient of the fresh gate cost, independent of the
geometric arrays and the supplied histogram. -/
noncomputable def freshCoefficient := 400000+mainRows e first+100*(ops+InheritedHook.nodes e)

include seed in
/-- Both seed emitters, with every immutable owner bit, physical incidence scan and
terminal query. Their cost is linear in the true sewn row count times a cubic word cost. -/
theorem fresh_cubic (hp : np ≤ s)
    (widths : d' ≤ W ∧ w ≤ W ∧ Nat.clog 2 (12*(V+E+1)) ≤ W) :
    (Fintype.card (Birth.Row e first A)*(1+d') + (counts.size+(Views.frame newF).size+6+
      Fintype.card A*(ops*(100*(w+1)^2)))) +
      (counts.size+queryCost (batchBits targets hooks) d' w+
        cut.size+(Views.frame newF).size+1+Fintype.card hooks*(InheritedHook.nodes e*(100*(w+1)^2))) ≤
    2*counts.size+cut.size+freshCoefficient e first*(V+E+1)*(W+1)^3 := by
  let vol := V+E+1
  let unit := vol*(W+1)^3
  have uv : 0 < vol := Nat.succ_pos _
  have uu : 0 < unit := Nat.mul_pos uv (by positivity)
  have geom := LayerRows.volume (s := s) (old := old) (np := np) (seeds := n) e hp
  have view := view_cubic (R := 12*vol) (W := W) newF (by omega) ⟨widths.1,widths.2.1,widths.2.2⟩
  have nA : Fintype.card A ≤ n := by simpa using Fintype.card_le_of_injective seed seed.injective
  have nt : 1 ≤ Fintype.card (TemplateSite e) := Fintype.card_pos
  have ts : D*2 ≤ Fintype.card (TemplateSite e) := by simp only [TemplateSite,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]; omega
  have seeds : Fintype.card A ≤ vol := nA.trans ((Nat.le_mul_of_pos_right n nt).trans (by dsimp [vol,siteCapacity]; omega))
  have target : Fintype.card targets ≤ V := by
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    exact (Nat.mul_le_mul nA ts).trans (Nat.le_add_left _ _)
  have hook : Fintype.card hooks ≤ E := by
    simp only [InheritedHook.Row,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,edgeCapacity_eq]
    nlinarith only [Nat.zero_le (D*old),Nat.zero_le old,Nat.zero_le (Fintype.card (TemplateEdge e)*n)]
  have qsum : Fintype.card targets + Fintype.card hooks ≤ vol := by dsimp [vol]; omega
  let b := batchBits targets hooks
  have hb : b ≤ W := (Nat.clog_mono_right 2 (qsum.trans (by omega : vol ≤ 12*vol))).trans widths.2.2
  have pow : 2^b ≤ 2*vol := padded qsum uv
  have range : b+d'+w+1 ≤ 3*(W+1) := by omega
  have query : queryCost b d' w ≤ 8100*unit := by
    apply (queryCost_le b d' w).trans
    exact (Nat.mul_le_mul pow (Nat.mul_le_mul_left 150 (Nat.pow_le_pow_left range 3))).trans_eq (by dsimp [unit]; ring)
  have cube : (w+1)^2 ≤ (W+1)^3 :=
    (Nat.pow_le_pow_left (Nat.succ_le_succ widths.2.1) 2).trans (Nat.pow_le_pow_right (by positivity) (by decide : 2≤3))
  have codeword : 1+d' ≤ (W+1)^3 :=
    (show 1+d' ≤ W+1 by omega).trans (by exact Nat.le_self_pow (by decide) _)
  have cap (N c : ℕ) (hN : N ≤ vol) : N*(c*(100*(w+1)^2)) ≤ (100*c)*unit := by
    exact (Nat.mul_le_mul hN (Nat.mul_le_mul_left c (Nat.mul_le_mul_left 100 cube))).trans_eq (by dsimp [unit]; ring)
  have owner : Fintype.card (Birth.Row e first A)*(1+d') ≤ mainRows e first*unit := by
    rw [main_card]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_right _ seeds) codeword).trans_eq (by dsimp [unit]; ring)
  have hookCost := cap _ (InheritedHook.nodes e) (hook.trans (by dsimp [vol]; omega))
  have mainCost := cap _ ops seeds
  have hview : (Views.frame newF).size ≤ 38400*unit := view.trans_eq (by dsimp [unit]; ring)
  have scaled : freshCoefficient e first*vol*(W+1)^3 =
      400000*unit+mainRows e first*unit+(100*ops)*unit+(100*InheritedHook.nodes e)*unit := by
    unfold freshCoefficient
    dsimp only [unit]
    ring
  change _ ≤ 2*counts.size+cut.size+freshCoefficient e first*vol*(W+1)^3
  rw [scaled]
  change queryCost (batchBits targets hooks) d' w ≤ 8100*unit at query
  omega

end Packing.Inherited.FrozenTape.Node

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNodeCost
section
/-! # Gate bound for the four physical row writers of a shortening node -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Node

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows CellAddressCircuit VPVNP.VerifierNetwork

variable {D m s old np n C C' d d' k k' w W : ℕ} [NeZero D] {K : Type*} [Field K]
variable (e : PaidIdentity K D m) (first : Fin D × Bool) (hm : 0 < m)
variable {A : Type} [Fintype A] (seed : A ↪ Fin n)
variable {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] (carried : Frame σ (Pins R B d'))
variable (oldF : Fields s old np C d k w σ)
variable (newF : Fields (siteCapacity e s n) (edgeCapacity e old n) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))
variable (counts : Frame σ (A × Option (Fin e.count) × Fin w))
variable (work extent : Fin s → Fin w → σ) (occupied : Fin old → σ) (ports : Fin np → Bool)
variable (successor : Fin (edgeCapacity e old n) → σ)

local notation3 "V" => siteCapacity e s n
local notation3 "E" => edgeCapacity e old n

/-- Coefficient for all newly written immutable commands, fixed by the paid identity and terminal. -/
noncomputable def nodeCoefficient := 240000+freshCoefficient e first

/-- The actual node writer charges the carried block once, two instances of each shared clip
and count circuit, and a cubic word factor for every sparse sewn site and cable slot. -/
theorem frame_cubic (portSlots : np ≤ s)
    (widths : d ≤ W ∧ d' ≤ W ∧ w ≤ W ∧ Nat.clog 2 (12*(V+E+1)) ≤ W) :
    (frame e first hm seed carried oldF newF cut counts work extent occupied ports successor).size ≤
      carried.size+2*cut.size+2*counts.size+nodeCoefficient e first*(V+E+1)*(W+1)^3 := by
  have inherited := LayerRows.budget_cubic oldF e newF cut work extent portSlots widths
  have born := fresh_cubic e first seed newF cut counts portSlots widths.2
  exact (frame_size e first hm seed carried oldF newF cut counts work extent occupied ports successor).trans
    ((Nat.add_le_add_left (Nat.add_le_add inherited born) _).trans_eq (by unfold nodeCoefficient; ring))

end Packing.Inherited.FrozenTape.Node

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnWireCost
section
/-! # Retained-wire fragment cost on the sparse pre-sewing and final rectangles -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.WireFragments

open CellAddressCircuit Inherited Inherited.FrozenTape Diagonal.ExternalSew.FieldExport
open private view_cubic from OAI.Fused.W0085
open scoped Classical

variable {s m n M N C k w : ℕ} {σ τ : Type} [Fintype σ] [Fintype τ]
variable (F : Fields s m n C w k w σ) (B : Fields s M N C w k w τ)
variable (old : σ → τ) (present : Fin m → σ) (retained : Fin m → Fin M)

/-- The two site-local scans and one fixed gate row per candidate endpoint
consume a linear number of rectangles times a cubic in the public word width. -/
theorem frame_cubic {R W : ℕ} (before : 1+count s m n s ≤ R) (after : 1+count s M N s ≤ R)
    (width : w ≤ W) (depth : Nat.clog 2 R ≤ W) :
    (frame F B old present retained).size ≤ 6800*R*(W+1)^3 := by
  have a := view_cubic F before ⟨width,width,depth⟩
  have b := view_cubic B after ⟨width,width,depth⟩
  have rows : 2*m ≤ R := by unfold count at before; omega
  have per : (2+4*w)*(60*w+20) ≤ 400*(W+1)^3 := by
    calc _ ≤ (2+4*W)*(60*W+20) := by gcongr
         _ ≤ _ := by nlinarith only [Nat.zero_le W,Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have total := frame_size F B old present retained
  have tail : (2*m)*(2+4*w)*(60*w+20) ≤ 400*R*(W+1)^3 :=
    ((Nat.mul_assoc _ _ _).le.trans (Nat.mul_le_mul rows per)).trans_eq (by ring)
  calc _ ≤ _ := total
       _ ≤ (3200*R*(W+1)^3)+(3200*R*(W+1)^3)+(400*R*(W+1)^3) :=
         Nat.add_le_add (Nat.add_le_add a b) tail
       _ = _ := by ring

end Packing.SewnField.WireFragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnPhysicalOperandCost
section
/-! # The gate and slot charge of both physical exterior operand passes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Fragment.Tile CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
set_option quotPrecheck false

variable {R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
local notation "g" => blockWidth (r*n) V
local notation "w₀" => G.program.length+t
open private tile_room from OAI.Fused.W0009
local notation "room" => tile_room G hV
local notation "params" => (⟨R,r,w₀,link,g,V⟩ : FieldExport.Params)

variable {σ : Type} [Fintype σ] {s C k w : ℕ} (F : Fields s old (groups*V) C w k w σ)
    (name : ℕ → ℕ → ℕ) (present : Fin old → σ)
local notation "B" => FieldExport.fields F params name
local notation "tileRows" => Fragment.Tile.slot count old hg small room

/-- Both the retained cable ends and all six candidate tile fragments fit in the single
post-sew physical row-count budget, including zero-width and unused slots. -/
theorem physicalOperands_slots {s old teams tiles n A : ℕ}
    (after : 1 + CellAddressCircuit.count s (old+4*teams*tiles) n s ≤ A) :
    2*old+6*teams*tiles ≤ A := by
  unfold CellAddressCircuit.count at after
  rw [Nat.mul_assoc 4] at after
  rw [Nat.mul_assoc 6]
  omega

/-- The entire raw source of the exterior emitter has linear row cost and a cubic word
factor, including all four true endpoint scans and all positive or padded row tests. -/
theorem physicalOperands_cubic {A W : ℕ}
    (before : 1+CellAddressCircuit.count s old (groups*V) s ≤ A)
    (after : 1+CellAddressCircuit.count s (old+4*(R+1)*V) ((R+1)*V) s ≤ A)
    (width : w ≤ W) (depth : Nat.clog 2 A ≤ W) :
    (physicalOperands G hV count hg small F name present).size ≤ 13300*A*(W+1)^3 := by
  have oldCost := WireFragments.frame_cubic F B Sum.inl present (WireFragments.retainedRow old (params).slots)
    before after width depth
  have newCost := Fragment.Tile.physicalFrame_cubic F B Sum.inl id le_rfl (.inr false) tileRows before after
    (Fragment.Tile.physical_slot_capacity after) width width depth
  rw [physicalOperands,Fragment.joinFrame_size]
  exact (Nat.add_le_add oldCost newCost).trans_eq (by ring)

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedEncodedCellSlabs
section
/-! # Bit readout under the native encoding of a finite cell number

The private and supplied arrays are the same ordered lists at the native
cell numeral and at the true finite owner. In particular the site slab read
at its public sparse row contains the same bits in both descriptions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing CellAddresses CellSparse
open scoped Classical
open private site from OAI.Fused.W0086

variable {D ns C : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → Fin C) (c : Fin C) (state : N.Site → Site)
variable (siteID : N.Site ↪ Fin ns)
local notation3 "key" => fun v => (cell v).val
local notation3 "size" => fun v => (state v).size
local notation3 "widths" => FinalReports.bank_sizes N cell state c

/-- The native list of private-wire bits, site staging and supplied bits is exactly
the finite owner's bank, in its original bit order. -/
theorem bank_nat (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c size) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) :
    bank N key c.val size (g ∘ Fin.cast widths.1) (a ∘ Fin.cast widths.2.1) (x ∘ Fin.cast widths.2.2) =
      bank N cell c size g a x := by
  have castWords {u v : ℕ} (h : u=v) (f : Fin v → Bool) : List.ofFn (f ∘ Fin.cast h)=List.ofFn f := by
    subst v
    rfl
  simp only [bank,castWords]

/-- The actual RAM read at a finite owner's sparse site rank agrees with the
read at its natural-number label, for the complete staged site word. -/
theorem siteWords_nat (a : Fin (siteSize N cell c size) → Bool) (v : {v : N.Site // cell v=c}) :
    siteWords N key c.val siteID size (a ∘ Fin.cast widths.2.1) ⟨v.val,congrArg Fin.val v.property⟩ =
      siteWords N cell c siteID size a v := by
  let g : Fin (guessedSize N cell c) → Bool := fun _ => false
  let x : Fin (suppliedSize N cell c) → Bool := fun _ => false
  let vv : {v : N.Site // key v=c.val} := ⟨v.val,congrArg Fin.val v.property⟩
  funext j
  have num := site_at N key c.val size siteID (g ∘ Fin.cast widths.1) (a ∘ Fin.cast widths.2.1)
    (x ∘ Fin.cast widths.2.2) vv j
  rw [bank_nat N cell c state g a x,site N cell c siteID state v] at num
  exact num.symm.trans (site_at N cell c size siteID g a x v j)

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI
end
