-- Local amalgamation of OpenAI/math sources. Original notices follow.
import OAI.Fused.W0154
import OAI.Fused.W0153
import OAI.Fused.W0152
import OAI.Fused.W0139
import OAI.Fused.W0155
import OAI.Fused.W0151
import OAI.Fused.W0160
import OAI.Fused.W0130

-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalHostSiblingArguments
section
/-! # Apply the signed host reader to an already selected frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open Lean Meta Elab Term

/-- Use the existing sites and their evidence on every exterior and team, with
the wire, header equality and frame of this particular selection. -/
elab "originalHostAtSibling%" reader:term:max sibling:term:max : term => do
  let worker ← elabTerm reader none
  let s ← elabTerm sibling none
  let family := ``PreparationFrame.SelectedLookupSites
  let some ty ← whnfUntil (← inferType s) family
    | throwErrorAt sibling "expected the registered sibling sites"
  forallTelescope (← getConstInfo family).type fun parameters _ => do
    let mut arguments : NameMap Expr := {}
    for parameter in parameters, value in ty.getAppArgs do
      arguments := arguments.insert (← parameter.fvarId!.getUserName) value
    let field (name : Name) : MetaM Expr := do
      let some value := arguments.find? name | throwError "missing {name} on the selected sibling"
      return value
    let evidence ← field `evidence
    let method (name : Name) := mkAppN (Lean.mkConst name ty.getAppFn.constLevels!) (ty.getAppArgs.push s)
    let sites := method ``PreparationFrame.SelectedLookupSites.site
    let attained := method ``PreparationFrame.SelectedLookupSites.attained
    let per ← forallBoundedTelescope (← inferType sites) (some 2) fun coordinates _ => do
      let site := mkAppN sites coordinates
      let α ← inferType site
      let .sort level ← whnf (← inferType α) | throwError "missing the candidate site's universe"
      let existsSite := mkAppN (Lean.mkConst ``Exists.intro [level])
        #[α,mkAppN evidence coordinates,site,mkAppN attained coordinates]
      mkLambdaFVars coordinates existsSite
    return mkAppN worker #[evidence,per,← field `wire,← field `same,← field `F,s]

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRecordedOriginalHostSourceTerm
section
/-! # The original report before reading host cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open Lean Meta Elab Term
open RoutingISA.Evaluator.SignedPrep

private def selectedReturn (sites exterior : Expr) : MetaM Expr := do
  let some selection ← whnfUntil (← inferType sites) ``PreparationFrame.SelectedLookupSites
    | throwError "expected the original selected frame and its sites"
  let stages := mkAppN (mkConst ``PreparationFrame.SelectedLookupSites.returnedSiteStages
    selection.getAppFn.constLevels!) (selection.getAppArgs ++ #[sites,exterior])
  forallBoundedTelescope (← inferType stages) (some 1) fun teams _ => do
    let observed := mkProj ``And 0 (mkAppN stages teams)
    let some existsSite ← whnfUntil (← inferType observed) ``Exists
      | throwError "missing the original reached site"
    let returned := mkAppN (mkConst ``Exists.choose_spec existsSite.getAppFn.constLevels!)
      (existsSite.getAppArgs.push observed)
    mkLambdaFVars teams (mkProj ``And 0 returned)

private def onReturnedTeams (reader returned : Expr) : MetaM Expr := do
  forallBoundedTelescope (← inferType returned) (some 1) fun teams property => do
    let some observed ← whnfUntil property ``CandidateSite.OnReturn
      | throwError "expected the complete native candidate return"
    let fields := observed.getAppArgs
    let start := fields.size-15
    -- The reader consumes the two charges before the final registers and RAM.
    let mut data := #[]
    for i in #[0,1,2,3,4,5,6,7,8,9,10,13,14,11,12] do
      let v := fields[start+i]!
      if 1 ≤ i && i ≤ 7 then
        if v.containsFVar teams[0]!.fvarId! then throwError "a common report word varies across teams"
        data := data.push v
      else data := data.push (← mkLambdaFVars teams v)
    return mkAppN reader (data.push returned)

/-- Apply the signed host reader to the same registered sites, their reported
exterior, the original writer operands, and the three reached report stages. -/
elab "applyOriginalHostOnReplay%" worker:term:max sites:term:max exterior:term:max
    "at" "[" values:term,* "]" : term => do
  let current ← elabTerm sites none
  let x ← elabTerm exterior none
  let read ← elabTerm (← `(originalHostAtSibling% $worker $sites)) none
  let inputs ← values.getElems.mapM fun v => elabTerm v none
  let returned ← selectedReturn current x
  onReturnedTeams (mkAppN read inputs) returned

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedPacketView
section
/-! # The exact packet underlying the concrete signed directory -/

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

variable {F : Type} [Field F] (cube : FixedCube F) (α ξ : ℝ)
    (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells) (gap : ℕ)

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

local notation3 (prettyPrint := false) "atSeed(" f ")" => f
  (D:=D) (m:=m) (K:=K) (Gadget:=Gadget) (e:=e) (S:=S) (R:=R) (r:=r) (pins:=pins)
  (link:=link) (k:=k) (d:=d) (a:=a) (regs:=regs) (rw:=rw) (ec:=ec) (width:=width) (s:=s)
  (copies:=copies) (T:=T) (header:=header) (work:=work) (order:=order) (ns:=ns) (ne:=ne) (np:=np)
  (F:=F) (cells:=cells)

local notation3 (prettyPrint := false) "B" => atSeed(signedCoreDirectory) plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap

attribute [local irreducible] UniversalMachine.programPrefix Nat.clog

/-- The signed packet in the original expansion has precisely the occupied
slots, labels and transported native owners of the selected directory. -/
theorem signedCore_packetView :
    (packed) = (B).packetView (packed).label (SewnTape.teamNumber (fan S) T copies R count) :=
  RoutingOutputs.NativeDemands.packet_eq_directoryView net cell (lastState).rows.site edge port programs deliveries
    original live gap (allRows).choose cube hd rowBudget (SewnTape.teamNumber (fan S) T copies R count)

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPinnedPacketRow
section
/-! # Physical subtotals of the original packet decoded by the signed private guard -/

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
local notation3 (prettyPrint := false) "M" => (C).machine
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
local notation3 (prettyPrint := false) "net" => EnrichedTape.network (pins := pins) p fit position free count M leaf rfl q
local notation3 (prettyPrint := false) "host" => ((Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2))).symm.toEmbedding.trans
  (enrichedOuterHosts M leaf q).site)
local notation3 (prettyPrint := false) "slabs" => fun j : Fin ((fan S)^T) × (Fin axes → Deck (d+2)) => W.seedSlab position code sites edges ports j.2
local notation3 (prettyPrint := false) "hidden" => W.bottomChoicesEquiv position edges slabs (fun _ => rfl)

open BorderVNP.Cube (TableEntry)
open BorderVNP.Cube.Physical Packing.CellAddresses Packing.BottomReports
open BorderVNP.Packing.RoutingOutputs.NativeDemands

variable {F : Type} [Field F] (cube : FixedCube F) (α ξ : ℝ)
    (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells) (gap : ℕ)

local notation3 (prettyPrint := false) "packed" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap q

local notation3 (prettyPrint := false) "atRowSeed(" f ")" => f
  (D:=D) (m:=m) (K:=K) (Gadget:=Gadget) (e:=e) (S:=S) (R:=R) (r:=r) (pins:=pins)
  (link:=link) (k:=k) (d:=d) (a:=a) (regs:=regs) (rw:=rw) (ec:=ec) (width:=width) (s:=s)
  (copies:=copies) (T:=T) (header:=header) (work:=work) (order:=order) (ns:=ns) (ne:=ne) (np:=np)
  (F:=F) (cells:=cells)

local notation3 (prettyPrint := false) "B" => atRowSeed(signedCoreDirectory) plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "terms" => EnrichedTape.tags p fit W position free count M leaf rfl y hy pos hp.block q

attribute [local instance] signedCoreBatchFinite
attribute [local irreducible] UniversalMachine.programPrefix Nat.clog

open BorderVNP.Cube BorderVNP.ParseTable

local notation3 (prettyPrint := false) "packets" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap
local notation3 (prettyPrint := false) "numbers" => SewnTape.teamNumber (fan S) T copies R count
local notation3 (prettyPrint := false) "widthAt" => atRowSeed(signedCore_widths) plan p fit W position code sites edges ports table
  words good seeds free count pos num hp q cube α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "recovered" => (B).recoveredRow (N := net) (s := cube.width)
  host slabs (fun _ => copies) widthAt hidden (fun z => terms z)


include y hy in
/-- Physical unary and scalar rows from the untouched bank and route. The
original polynomial's coefficient interpretation and numbering are explicit. -/
noncomputable def signedRawPacketRow {U : ℕ}
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (scalar : Gadget ≃ Fin U)
    (cubePos : TableEntry cube.pred cube.b cube.h cube.copies cube.width → Gadget)
    (bank : Ports (fun _ : FreeBlock R tiles => GridHosts.inputBlockWidth r (k+1) axes d))
    (v : (B).Route cube.width × (B).Bank) : Fin (R+1) → Fin (Branch.parameterCount (2*(k+1)) k s+U) → ℕ :=
  recovered bank cubePos (packed).label numbers (numberedLabelEquiv ord k s) scalar v

/-- The physical owner computes the source row of exactly the term selected by
the guarded interpreter. Both the hidden cable digits and the routed cube words
are read from this return, before summing over the processing teams. -/
theorem signedPinnedPaths_nativeRow {Pin : Type} {U : ℕ}
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (scalar : Gadget ≃ Fin U)
    (cubePos : TableEntry cube.pred cube.b cube.h cube.copies cube.width → Gadget)
    (pin : Pin → Ports (fun _ : FreeBlock R tiles => GridHosts.inputBlockWidth r (k+1) axes d))
    (i : Pin) (v : {u : (B).Route cube.width × (B).Bank // (B).Guard (pin i) u}) :
    let out := atRowSeed(signedPinnedPaths) plan p fit W position code sites edges ports table words good seeds free count y hy pos num
      hp q cube α ξ calibrated lit hd number gap cubePos (pin i) v
    recovered (pin i) cubePos (packed).label numbers (numberedLabelEquiv ord k s) scalar v.val =
      (packed).nativeRow (terms out.1) (pin i) cubePos out.2 numbers (numberedLabelEquiv ord k s) scalar := by
  intro out
  have info := atRowSeed(signedPinnedPaths_reads) plan p fit W position code sites edges ports table words good seeds free
    count y hy pos num hp q cube α ξ calibrated lit hd number gap cubePos (pin i) v
  have fibers := atRowSeed(signedCore_passing) plan p fit W position code sites edges ports table words good seeds free
    count y hy pos num hp q cube α ξ calibrated lit hd number gap out.1 cubePos (pin i)
  have place := atRowSeed(signedCore_packetView) plan p fit W position code sites edges ports table words good seeds free
    count pos num hp q cube α ξ calibrated lit hd number gap
  exact (B).recoveredRow_on_packet host slabs (fun _ => copies) widthAt hidden (fun z => terms z)
    (pin i) cubePos (packed).label numbers (numberedLabelEquiv ord k s) scalar v.val (packed) place
    out.1 out.2 fibers info

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedCorePacketOwners
section
/-! # The greedy packet owner on a selected signed history -/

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

variable {F : Type} [Field F] (cube : FixedCube F) (α ξ : ℝ)
    (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells) (gap : ℕ)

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

local notation3 (prettyPrint := false) "core" => plan.signedCoreDirectory (R := R) (r := r) (pins := pins) (link := link) (k := k) (d := d) (a := a) (regs := regs) (rw := rw) (ec := ec) (width := width) (s := s) (copies := copies) (T := T) (header := header) (work := work) p fit W position code
  sites edges ports table words good seeds free count pos num hp q cube α ξ calibrated lit hd number gap

/-- At any signed history, the owner read from its semantic core directory is the actual
greedy owner computed from the same packet labels, native receivers and row widths. -/
theorem signedCore_packetOwners :
    (core).owners = BorderVNP.Cube.Physical.greedyOwner R cube.b cube.width (packed).label recv weight := by
  exact RoutingOutputs.NativeDemands.checkedDirectory_packetOwners net cell (lastState).rows.site edge port programs
    deliveries original live gap (allRows).choose cube hd
    (SewnTape.teamNumber (fan S) T copies R count).symm rowBudget

/-- The same semantic owner table reads the mean label from the complete original
native cell roster before applying the greedy team assignment. -/
theorem signedCore_meanOwner :
    (core).owners = BorderVNP.Cube.Physical.greedyOwner R cube.b cube.width
      (meanPackedLabel net cell recv weight (List.finRange cells) cube.pred (BorderVNP.Cube.alphabet α (k+1)) hd)
      recv weight := rfl

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedWriterChecks
section
/-! # Range and capacity checks on the signed directory scan of a returning pin -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP BurstRAM RoutingISA RoutingISA.CompactMachine RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open RoutingISA.LocalRow PackedHistoryCircuit Packing Crossing _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {pub : Fin (R+1) → Arg → Word w}
    {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses} {ar : CubeArena.Layout}
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    {u : Fin (R+1)} (B : BootedPinStart SparseExterior.driver G pub reg args pin ext u)
local notation3 (prettyPrint := false) "lib" => install SparseExterior.driver n
  (TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n))
local notation3 (prettyPrint := false) "entry" => G.transferFrame u (args u).header (args u).dst
local notation3 (prettyPrint := false) "fields₀" => G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase
local notation3 (prettyPrint := false) "Full" => Returns (withStartup pinGeometry) (pub u) lib (reg u)
  (processorMemory fields₀ w)

variable {dir : Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {pins : Pins.Layout} {fields : Pins.ProcessorFields pins}
    {guess : ℕ → Bool} {pinRegs : Bank w} {pinMem : Memory w} {used frame base : ℕ}
    {I : Type*} [Fintype I] {host : I → Fin ar.cells} {key : I ↪ ℕ} {widths : I → ℕ}
    {old : Fin 81 → Word w} {fresh gates outputs bitWidth off ell controls : ℕ}
    {word : List Bool} {claims : List (List Bool)} {pad : ℕ} {raw : Broadcast ar.n ar.header.d ar.header.cap} {X : ℕ}
    {dim : ℕ} {Names : Type*} {bits : Names → ℕ} {N : Network dim Names bits} {tile : N.Site → Fin ar.cells}
    {recv : Fin (dir.directory pp lp).length → Fin ar.cells} {label : Fin ar.cells → Label (ar.n+1) ar.header.d}
    {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)} {owner : ℕ → Fin (R+1)}

local notation3 (prettyPrint := false) "rows" => dir.directory pp lp
local notation3 (prettyPrint := false) "sizes" => fun i : Fin (dir.directory pp lp).length => (dir.directory pp lp)[i.val].width

/-- The two native checks on the same scan that published the route rows and selected the writer. -/
theorem published_returned_scan_checks (g : Fin B.start.guessWidth → Bool)
    (profile : (Fin B.start.guessWidth → Bool) ≃ Full)
    (spelling : ∀ v, (profile v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v) {ret : Full}
    (source : Diagonal.ReturnedWriterScan ar dir rows pp lp fields entry guess (pub u) lib (profile g) ret
      pinRegs pinMem used frame base host key widths old fresh gates outputs bitWidth off ell controls word claims pad raw
      X N tile recv sizes label decl group owner) (hd : 0<ar.header.d)
    (code : B.start.Prefix id) (chosen : code.1=g) :
    declarationInRange raw ∧ broadcastAllowed R X ar.header.blocks ar.b ar.K ar.h
      (meanPackedLabel N tile recv sizes (List.finRange ar.cells) ar.n ar.header.d hd) recv sizes raw := by
  obtain ⟨_,epoch,published,mid,scan,_,stored,_,_,same,_,_,_,_,writer,pinned,placed,_⟩ := source
  exact published_native_broadcast_checks id B writer.some old fresh gates outputs bitWidth off ell controls word claims pad
    raw X pinned g profile spelling scan ((congrArg Prod.snd same).trans stored) N tile recv placed hd code chosen

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedWriterGuardTerm
section
/-! # Reading the two native guards from the observed signed writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term TeamContraction.ProcessorSlots

/-- Match the parameters observable directly in the boot and signed scan.
Larger computed expressions in these types are already specified by those
parameters, so the application needs no search for them. -/
private def scanFields (model actual : Expr) : Array (FVarId × Expr) :=
  (model.getAppArgs.zip actual.getAppArgs).filterMap fun (p,v) =>
    if p.isFVar then some (p.fvarId!,v) else none

private def writerHead (stated : Expr) (name : Name) : MetaM Expr := do
  let some head ← whnfUntil stated name | throwError "expected a physical {name}"
  return head

private def levelPairs (model actual : Expr) : List (Name × Level) :=
  (model.getAppFn.constLevels!.zip actual.getAppFn.constLevels!).filterMap fun (lhs,rhs) =>
    match lhs with
    | .param n => some (n,rhs)
    | _ => none

/-- Apply the two native guard checks using the indices carried by the
actual returned writer and its originating boot. The operands are the
entry identifier, boot, guess, profile, proof of its spelling, observed
scan, positive header width, returned prefix and agreement on the guess. -/
syntax (name := returnedWriterGuard) "returnedWriterGuard% " term:max term:max term:max term:max term:max term:max
  term:max term:max term:max : term

elab_rules : term
  | `(returnedWriterGuard% $id $boot $g $prof $spelling $observed $hd $pfx $chosen) => do
    let caller ← getLCtx
    let callerInstances ← getLocalInstances
    let explicitInput (arg : Syntax) (expected : Option Expr) : TermElabM Expr :=
      withLCtx caller callerInstances (elabTerm arg expected)
    let node ← explicitInput boot none
    let source ← explicitInput observed none
    let nodeType ← writerHead (← inferType node) ``BootedPinStart
    let sourceType ← writerHead (← inferType source) ``ReturnedWriterScan
    let decl ← getConstInfo ``BootedPinStart.published_returned_scan_checks
    forallTelescope decl.type fun ps _ => do
      let mut fields := #[]
      let mut universes := []
      for param in ps do
        let name ← param.fvarId!.getUserName
        if name == `B || name == `source then
          let actual := if name == `B then nodeType else sourceType
          let model ← writerHead (← inferType param) actual.getAppFn.constName?.get!
          fields := fields ++ scanFields model actual
          universes := levelPairs model actual ++ universes
      let levels ← decl.levelParams.mapM fun n => do
        let some (_,u) := universes.find? (·.1 == n)
          | throwError "the returned scan does not determine universe {n}"
        return u
      let mut op := Lean.mkConst decl.name levels
      let mut ty ← inferType op
      for param in ps do
        let name ← param.fvarId!.getUserName
        let dom := ty.bindingDomain!
        let value ← match name with
          | `B => pure node
          | `source => pure source
          | `id => explicitInput id none
          | `g => explicitInput g none
          | `profile => explicitInput prof none
          | `spelling => explicitInput spelling (some dom)
          | `hd => explicitInput hd none
          | `code => explicitInput pfx none
          | `chosen => explicitInput chosen none
          | _ => do
            let some (_,v) := fields.find? (·.1 == param.fvarId!)
              | throwError "the returned writer leaves input {name} undetermined"
            pure v
        op := mkApp op value
        ty := ty.bindingBody!.instantiate1 value
      return op

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPublishedReachedRows
section
/-! # Source packet markers and sparse cells on one signed typed return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock
open CellSparse CellSparse.Packet CellSparse.Packet.Source SiteWords CellPacket CellPacket.Supplement
open TypedTaskBuilder FragmentRows SignedTaskArena DiagonalTallyCellReports DiagonalTallyAllocation

variable {w n p d H description ctl offsets length : ℕ} {a : SignedTaskArena.Layout} {O E : Type}
    (G : SiteWords.Directory (Fin n) O (a.cube.cells+1)) (ptr : O → E) (base : ℕ → ℕ) (slot : O → ℕ)
    (fs : O → List Factor) {pub : Arg → Word w} {m : Memory w} {s : RoutingISA.Bank w} {mac : TeamOpcode.Macros w 8}
    {banks : CellBanks.Layout} {rl : ReportLayout} {reports : List (ReportCell rl)} {q : ReportCursor}
    (r : Returns prepareCellReports pub mac s m) {team live ports : ℕ}
set_option quotPrecheck false
local notation "head" => readings pub 0
local notation "mem" => readings r.val.2.2
local notation "f" => FragmentRows.Layout.fromFrame head mem
local notation "R" => a.controlRows team head offsets ctl live ports
local notation "top" => descriptorBank (ctl+37) p
local notation "pubRoom" => a.cube.cells+1+G.words.length+(a.cube.cells+1)≤2^p
local notation "descRoom" => a.cube.cells+1+(Schema.coords (G.referenceRows ptr).length).length+(a.cube.cells+1)≤2^d


set_option maxHeartbeats 1600000 in
/-- The original packet arrays, their selected sparse rows and the paid typed
source are recovered together on the actual compact builder RAM. -/
theorem Published.reached_report_fields {args : E → ℕ} (out : Published G p d (ctl+37) H ptr args base)
    (addresses : ∀ i, args (ptr i)=slot i) (alloc : ReportAllocation a.before a.after banks rl reports q)
    (seed : PreparedReportInput pub m reports q description)
    (fit : (f).Fits w mem) (pointer : mem (head+92)=ctl)
    (place : a.SparsePlacement head ctl) (gp : SparseGeometry a f offsets ctl)
    (cc : mem (head+11)=a.cube.cells) {u v k : ℕ} (limit : a.endAddress w u v k<2^w)
    (geometry : TaskSourceGeometry a head offsets ctl mem (some team))
    (fromControls : ∀ z, ctl+37≤z → z<a.cube.header.header → readings m z=base z)
    (physical : banks.bankStart=a.cube.cellBank) (frameEq : rl.frame=head)
    (sorted : (R).sorted=top) (padded : (R).padded=2^d)
    (stops : (R).stops=a.cube.cells+1+(Schema.coords (G.referenceRows ptr).length).length)
    (tableRoom : top+2*(2^d)≤a.cube.header.header)
    (ranks : ∀ j : Fin (2^d), base (top+(2^d+j.val))<2^d)
    (ordered : DescriptorRanks (a.cube.cells+1) (R).stops d (R).sorted base)
    {source : ℕ → ℕ} (controls : (R).Room w) (image : readings m=(R).published source)
    (fitBefore : a.before.limit<2^w)
    (numeric : ∀ i, a.cube.cellBank ≤ slot i ∧ slot i+description≤a.cube.stop)
    (body : ∀ i, H+(boxBody (fs i)).length≤description) (widths : ∀ i, (boxBody (fs i)).length<2^H)
    (reportsAt : ∀ c : Fin a.cube.cells, ∃ b, G.reports c.castSucc=countFields b a.before.bound.gadgets a.before.bound.countWidth)
    (hn : 1≤length) (hw : 0<w) (hW : w≤length)
    (scratch : scratchWindow length≤a.p.scratchStride) (burst : burstWindow length≤a.p.burstStride)

    (e : SparseEmission a f r.val.2.2 fit cc.symm)
    (size : (R).before (readings e.output) (R).cells=reports.length)
    (ordinal : ∀ j : Fin reports.length, reports[j].number=globalCell (R).toLayout (readings e.output) j.val)
    (bodiesAt : ∀ c : Fin a.cube.cells, (R).owner (readings e.output) c.val=(R).team →
      ∀ i, Sum.inr i∈G.cellBoxes c.castSucc → Delivered (description:=description) mem (slot i) H (fs i))
    {data : ℕ → ℕ → Bool} (rows : (i : Fin ((R).before (readings e.output) (R).cells)) →
      SparseCell a f r.val.2.2 data i.val)
    (rowOrder : ∀ i, (rows i).number.val=globalCell (R).toLayout (readings e.output) i.val)
    (paid : ∀ (hf : pubRoom) (hs : descRoom),
      let places := Terminal.placeAt (signedPlaces (ctl:=ctl) (H:=H) G ptr base slot fs (R) (readings e.output) hf hs)
      let fields := SparseEmission.globalCells (team:=team) (frame:=head) (offsets:=offsets) (ctl:=ctl)
        (live:=live) (ports:=ports) e rows
      ∀ c < (R).cells, (R).owner (readings e.output) c=(R).team →
        let logical := SparseExterior.logicalCell (places c) (seedExtras reports q c) (fields c).field
        (CompactFrame.pack w (Packet.input logical.directory logical.privateWires (fields c).field.bytes)).length ≤
          TeamScales.width length (1/2) ∧ logical.directory.ProfileWidths ∧ SparseExterior.clock w logical.directory
            logical.privateWires (fields c).field≤length^25)
    (next : Returns TypedTaskBuilder.program pub mac e.bank e.output)
    (built : readings next.val.2.2=(R).toLayout.published (readings e.output)) :
    ∃ (hf : pubRoom) (hs : descRoom),
      let pl := signedPlaces (ctl:=ctl) (H:=H) G ptr base slot fs (R) (readings e.output) hf hs
      TypedBatch.SourceShape pl G ∧
      ∃ patch : SparsePatch (w:=w) O (R) (readings e.output),
        patch.built=next.val.2.2 ∧ patch.placed=Terminal.placeAt pl ∧ patch.extra=seedExtras reports q ∧
        ReachedReportCells (n:=length) e patch rows description := by
  have fitDesc : descRoom := out.choose_spec.choose
  have marker : (R).stops+(a.cube.cells+1)≤2^d := stops ▸ fitDesc
  have rank := signed_fragment_descriptor_order alloc seed r e place gp base fromControls physical frameEq
    (R) rfl padded (by rw [sorted]; exact Nat.le_add_right ..)
    (by rwa [sorted,padded]) marker ordered
  obtain ⟨hf,hs,shaped,prepare⟩ := out.signed_reached_cells G ptr base slot fs addresses alloc seed r e place gp fromControls
    physical frameEq sorted padded stops tableRoom ranks controls image fitBefore size ordinal numeric body widths
    reportsAt bodiesAt hn hw hW scratch burst rank
  have taskRoom := e.task_room_owned (team:=team) pointer place geometry limit
  obtain ⟨patch,result,moved,_,extras,sourceRows⟩ := prepare next.val.2.2 built taskRoom
  exact ⟨hf,hs,shaped,patch,result,moved,extras,sourceRows data rows rowOrder (paid hf hs)⟩

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPublishedReportArgument
section
/-! # A signed argument preparation from a published packet and a bare report return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock
open CellSparse CellSparse.Packet CellSparse.Packet.Source SiteWords CellPacket CellPacket.Supplement
open TypedTaskBuilder FragmentRows SignedTaskArena DiagonalTallyCellReports DiagonalTallyAllocation

variable {w n p d H description ctl offsets length : ℕ} {a : SignedTaskArena.Layout} {O E : Type}
    (G : SiteWords.Directory (Fin n) O (a.cube.cells+1)) (ptr : O → E) (base : ℕ → ℕ) (slot : O → ℕ)
    (fs : O → List Factor) {pub : Arg → Word w} {m : Memory w} {s : RoutingISA.Bank w} {mac : TeamOpcode.Macros w 8}
    {banks : CellBanks.Layout} {rl : ReportLayout} {reports : List (ReportCell rl)} {q : ReportCursor}
    (r : Returns prepareCellReports pub mac s m) {team live ports : ℕ}
set_option quotPrecheck false
local notation "head" => readings pub 0
local notation "mem" => readings r.val.2.2
local notation "f" => FragmentRows.Layout.fromFrame head mem
local notation "R" => a.controlRows team head offsets ctl live ports
local notation "top" => descriptorBank (ctl+37) p
local notation "pubRoom" => a.cube.cells+1+G.words.length+(a.cube.cells+1)≤2^p
local notation "descRoom" => a.cube.cells+1+(Schema.coords (G.referenceRows ptr).length).length+(a.cube.cells+1)≤2^d

set_option maxHeartbeats 1600000 in
/-- Run the two deterministic producers, using the original ordered packet,
the delivered original boxes and the cell-budget bounds on the sampled report.
This constructs the entire argument input before any later native call. -/
theorem Published.owned_report_argument_input {args : E → ℕ} (out : Published G p d (ctl+37) H ptr args base)
    (addresses : ∀ i, args (ptr i)=slot i) (alloc : ReportAllocation a.before a.after banks rl reports q)
    (seed : PreparedReportInput pub m reports q description)
    (fit : (f).Fits w mem) (pointer : mem (head+92)=ctl) (words : ∀ j : Fin 37, mem (ctl+j.val)=a.controls j.val)
    (place : a.SparsePlacement head ctl) (gp : SparseGeometry a f offsets ctl)
    (cables : (f).host.count=a.cube.cables) (raw : mem (head+9)≤a.cube.maxRows)
    (cc : mem (head+11)=a.cube.cells) {u v k : ℕ} (limit : a.endAddress w u v k<2^w)
    (outer : (R).Fields mem) (word : mem (head+30)=w) (calls : mem (head+14)=a.before.limit)
    (tasks : mem (head+89)=(R).tasks) (geometry : TaskSourceGeometry a head offsets ctl mem (some team))
    (fromControls : ∀ z, ctl+37≤z → z<a.cube.header.header → readings m z=base z)
    (physical : banks.bankStart=a.cube.cellBank) (frameEq : rl.frame=head)
    (sorted : (R).sorted=top) (padded : (R).padded=2^d)
    (stops : (R).stops=a.cube.cells+1+(Schema.coords (G.referenceRows ptr).length).length)
    (tableRoom : top+2*(2^d)≤a.cube.header.header)
    (ranks : ∀ j : Fin (2^d), base (top+(2^d+j.val))<2^d)
    (ordered : DescriptorRanks (a.cube.cells+1) (R).stops d (R).sorted base)
    {source : ℕ → ℕ} (controls : (R).Room w) (image : readings m=(R).published source)
    (fitBefore : a.before.limit<2^w)
    (numeric : ∀ i, a.cube.cellBank ≤ slot i ∧ slot i+description≤a.cube.stop)
    (body : ∀ i, H+(boxBody (fs i)).length≤description) (widths : ∀ i, (boxBody (fs i)).length<2^H)
    (reportsAt : ∀ c : Fin a.cube.cells, ∃ b, G.reports c.castSucc=countFields b a.before.bound.gadgets a.before.bound.countWidth)
    (hn : 1≤length) (hw : 0<w) (hW : w≤length)
    (scratch : scratchWindow length≤a.p.scratchStride) (burst : burstWindow length≤a.p.burstStride)
    (returned : ∀ (e : SparseEmission a f r.val.2.2 fit cc.symm)
      (first : Returns emitBucket pub mac r.val.2.1 r.val.2.2),
      e.bank=first.val.2.1 → e.output=first.val.2.2 →
      let emitted := readings e.output
      (R).before emitted (R).cells=reports.length ∧
      (∀ j : Fin reports.length, reports[j].number=globalCell (R).toLayout emitted j.val) ∧
      (∀ c : Fin a.cube.cells, (R).owner emitted c.val=(R).team → ∀ i, Sum.inr i∈G.cellBoxes c.castSucc →
        Delivered (description:=description) mem (slot i) H (fs i)) ∧
      ∃ (data : ℕ → ℕ → Bool) (rows : (i : Fin ((R).before emitted (R).cells)) → SparseCell a f r.val.2.2 data i.val),
        (∀ i, (rows i).number.val=globalCell (R).toLayout emitted i.val) ∧
        ∀ (hf : pubRoom) (hs : descRoom),
          let places := Terminal.placeAt (signedPlaces (ctl:=ctl) (H:=H) G ptr base slot fs (R) emitted hf hs)
          let fields := SparseEmission.globalCells (team:=team) (frame:=head) (offsets:=offsets) (ctl:=ctl)
            (live:=live) (ports:=ports) e rows
          ∀ c < (R).cells, (R).owner emitted c=(R).team →
            let logical := SparseExterior.logicalCell (places c) (seedExtras reports q c) (fields c).field
            (CompactFrame.pack w (Packet.input logical.directory logical.privateWires (fields c).field.bytes)).length ≤
              TeamScales.width length (1/2) ∧ logical.directory.ProfileWidths ∧
                SparseExterior.clock w logical.directory logical.privateWires (fields c).field≤length^25) :
    Nonempty (SignedPrep.ArgumentInput pub mac r.val.2.1 r.val.2.2) := by
  apply SignedPrep.ArgumentInput.ofOwnedCells (Site:=O) (n:=length) pub mac r.val.2.1 r.val.2.2 a fit pointer words
    place gp cables raw cc limit outer word calls tasks geometry description
  intro first e hb hm next built
  obtain ⟨size,ordinal,bodiesAt,data,rows,rowOrder,paid⟩ := returned e first hb hm
  obtain ⟨_,_,_,patch,result,_,_,facts⟩ := out.reached_report_fields G ptr base slot fs r addresses alloc seed
    fit pointer place gp cc limit geometry fromControls physical frameEq sorted padded stops tableRoom ranks ordered
    controls image fitBefore numeric body widths reportsAt hn hw hW scratch burst e size ordinal bodiesAt rows rowOrder
    paid next built
  exact ⟨patch,result,data,rows,facts⟩

/-- An all-cell bound also supplies the native argument preparation. -/
theorem Published.report_argument_input {args : E → ℕ} (out : Published G p d (ctl+37) H ptr args base)
    (addresses : ∀ i, args (ptr i)=slot i) (alloc : ReportAllocation a.before a.after banks rl reports q)
    (seed : PreparedReportInput pub m reports q description)
    (fit : (f).Fits w mem) (pointer : mem (head+92)=ctl) (words : ∀ j : Fin 37, mem (ctl+j.val)=a.controls j.val)
    (place : a.SparsePlacement head ctl) (gp : SparseGeometry a f offsets ctl)
    (cables : (f).host.count=a.cube.cables) (raw : mem (head+9)≤a.cube.maxRows)
    (cc : mem (head+11)=a.cube.cells) {u v k : ℕ} (limit : a.endAddress w u v k<2^w)
    (outer : (R).Fields mem) (word : mem (head+30)=w) (calls : mem (head+14)=a.before.limit)
    (tasks : mem (head+89)=(R).tasks) (geometry : TaskSourceGeometry a head offsets ctl mem) :
    type_of% (out.owned_report_argument_input (length:=length) G ptr base slot fs r addresses alloc seed fit pointer words place gp
      cables raw cc limit outer word calls tasks (geometry.atTeam team)) :=
  out.owned_report_argument_input (length:=length) G ptr base slot fs r addresses alloc seed fit pointer words place gp
    cables raw cc limit outer word calls tasks (geometry.atTeam team)

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReportArgumentEmission
section
/-! # The physical arrays and paid calls of one issued sparse emission -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock
open CellSparse CellSparse.Packet CellSparse.Packet.Source SiteWords CellPacket CellPacket.Supplement
open TypedTaskBuilder FragmentRows SignedTaskArena DiagonalTallyCellReports DiagonalTallyAllocation

variable {w n p d H description ctl offsets length : ℕ} {a : SignedTaskArena.Layout} {O E : Type}
    (G : SiteWords.Directory (Fin n) O (a.cube.cells+1)) (ptr : O → E) (base : ℕ → ℕ) (slot : O → ℕ)
    (fs : O → List Factor) {pub : Arg → Word w} {m : Memory w} {s : RoutingISA.Bank w} {mac : TeamOpcode.Macros w 8}
    {rl : ReportLayout} (reports : List (ReportCell rl)) (q : ReportCursor)
    (r : Returns prepareCellReports pub mac s m) {team live ports : ℕ}
set_option quotPrecheck false
local notation "head" => readings pub 0
local notation "mem" => readings r.val.2.2
local notation "f" => FragmentRows.Layout.fromFrame head mem
local notation "R" => a.controlRows team head offsets ctl live ports
local notation "top" => descriptorBank (ctl+37) p
local notation "pubRoom" => a.cube.cells+1+G.words.length+(a.cube.cells+1)≤2^p
local notation "descRoom" => a.cube.cells+1+(Schema.coords (G.referenceRows ptr).length).length+(a.cube.cells+1)≤2^d


/-- The emitted count and row order, original delivered boxes and interpreted
sparse rows of an actual pre-argument report. The bounds cover every owned
cell in every valid realization of the two published directories. -/
def ReportArgumentEmission {fit : (f).Fits w mem} {cc : a.fragments.cells=(f).cells}
    (e : SparseEmission a f r.val.2.2 fit cc) : Prop :=
      let emitted := readings e.output
      (R).before emitted (R).cells=reports.length ∧
      (∀ j : Fin reports.length, reports[j].number=globalCell (R).toLayout emitted j.val) ∧
      (∀ c : Fin a.cube.cells, (R).owner emitted c.val=(R).team → ∀ i, Sum.inr i∈G.cellBoxes c.castSucc →
        Delivered (description:=description) mem (slot i) H (fs i)) ∧
      ∃ (data : ℕ → ℕ → Bool) (rows : (i : Fin ((R).before emitted (R).cells)) → SparseCell a f r.val.2.2 data i.val),
        (∀ i, (rows i).number.val=globalCell (R).toLayout emitted i.val) ∧
        ∀ (hf : pubRoom) (hs : descRoom),
          let places := Terminal.placeAt (signedPlaces (ctl:=ctl) (H:=H) G ptr base slot fs (R) emitted hf hs)
          let fields := SparseEmission.globalCells (team:=team) (frame:=head) (offsets:=offsets) (ctl:=ctl)
            (live:=live) (ports:=ports) e rows
          ∀ c < (R).cells, (R).owner emitted c=(R).team →
            let logical := SparseExterior.logicalCell (places c) (seedExtras reports q c) (fields c).field
            (CompactFrame.pack w (Packet.input logical.directory logical.privateWires (fields c).field.bytes)).length ≤
              TeamScales.width length (1/2) ∧ logical.directory.ProfileWidths ∧
                SparseExterior.clock w logical.directory logical.privateWires (fields c).field≤length^25

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedReportProviderTerm
section
/-! # Supplying the emission read on a returned calendar report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term

/-- Bind every state retained at the original scan, then apply the reached emitter
to the original twenty report inputs and the six inputs of its sparse return. -/
private def provideReturnedReport (required provider : Expr) : MetaM Expr := do
  let inputs := #[`operands, `histories, `delivery, `table, `records, `writer, `states, `substitution,
    `words, `route, `result, `handoff, `observed, `guard, `u, `same, `advance, `run, `seed, `alloc]
  let tailInputs := #[`emission, `firstRun, `firstBank, `firstMem]
  forallTelescopeReducing required fun retained _ => do
    let requested := inputs ++ tailInputs
    let mut locals : NameMap Expr := {}
    for x in retained do
      let name := (← x.fvarId!.getDecl).userName.eraseMacroScopes
      if requested.contains name then
        if locals.contains name then throwError "ambiguous returned report input {name}"
        locals := locals.insert name x
    let fetch (n : Name) : MetaM Expr := do
      let some x := locals.find? n | throwError "missing returned report input {n}"
      return x
    let prefixArgs ← inputs.mapM fetch
    let tailArgs ← tailInputs.mapM fetch
    let some sparse ← whnfUntil (← inferType tailArgs[0]!) ``RoutingISA.FragmentRows.SparseEmission |
      throwError "expected the original sparse emission"
    let indices := sparse.getAppArgs
    let fit := indices[indices.size-2]!
    let cells := indices.back!
    mkLambdaFVars retained (mkAppN provider (prefixArgs ++ #[fit, cells] ++ tailArgs))

/-- Complete a prepared report argument with the emitter already selected through
delivery. Its original sparse emission determines the fragment fit and cell count. -/
elab "finishOriginalReportArguments% " prepared:term:max " with " provider:term:max : term => do
  let prepared ← elabTerm prepared none
  let provider ← elabTerm provider none
  let completed ← provideReturnedReport (mkProj ``PSigma 0 prepared) provider
  return mkApp (mkProj ``PSigma 1 prepared) completed

end Diagonal

end BorderVNP
end Computability
end OAI
end
